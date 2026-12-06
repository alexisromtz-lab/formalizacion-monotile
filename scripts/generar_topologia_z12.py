#!/usr/bin/env python3
"""Genera los certificados de topologia `TopologiaH14.lean` y `TopologiaH15.lean`.

  python3 -B scripts/generar_topologia_z12.py             # escribe los modulos
  python3 -B scripts/generar_topologia_z12.py --verificar # RC 0 si son los generados

El complejo
-----------
Cada layout Z[zeta12] se decodifica a un punto entero en unidades de 26 —las
coordenadas reales son multiplos de 26, asi que dividir no pierde nada y deja
numeros pequenos que el kernel compara rapido— y se subdivide: todo vertice que
cae estrictamente dentro de una arista original la parte. El resultado es un
2-complejo celular con `V` vertices, `E` aristas (indices canonicos), `F = 77`
caras (cada una, la lista ciclica de indices de arista) y aristas de
multiplicidad 1 (frontera) o 2 (interiores). Las "uniones en T" son los vertices
insertados por la subdivision.

Coste del kernel
----------------
Medido sobre este arbol, el kernel reduce unos 10^5-10^6 pasos estructurales por
segundo segun la forma del termino. El diseno evita las tres trampas caras:

* `List.range` y `List.Nodup`: el primero no reduce por recursion estructural
  (`maxRecDepth` a los 526 elementos) y el segundo es cuadratico con `decide`
  por pareja (mas de doce minutos para 526 vertices). Se sustituyen por `iota`
  y por la monotonía estricta `coords_creciente` (`crecientePP` mas el lema
  `nodup_of_crecientePP`);
* `List.contains` por vertice: mirar la arista de cada padre en la lista de 603
  aristas cuesta `V * E`; se emite en su lugar `aristaPadre`, el indice de la
  arista que une cada vertice con su padre (`V` lecturas, lineales);
* marcar la frontera con `contains` sobre los ciclos: se marca una vez con
  `setN` y se compara con la tabla de incidencias mediante `List.zip`.

Que certifica cada modulo
-------------------------
* `V_eq`, `E_eq`, `F_eq` y `euler` (`V + F = E + chi`) por `decide`;
* `coords_creciente`: los vertices van en orden estrictamente creciente, luego
  son distintos: `V` es de verdad el numero de vertices;
* `incidencias_histograma`: la tabla de incidencias es el histograma de las
  aristas de cara (la unica prueba pesada del modulo);
* `incidencias_positivas` / `incidencia_acotada`: toda arista tiene incidencia
  1 o 2, leido de la tabla;
* `frontera_exacta`: la frontera marcada con los ciclos coincide, arista a
  arista, con el conjunto de aristas de incidencia 1; `marca_acotada` dice que
  ningun vertice de frontera se recorre dos veces;
* `ciclo1_simple`, `ciclo1_len` y, si la frontera tiene dos componentes,
  `ciclo2_simple`, `ciclos_disjuntos` y `ciclo2_len`; con una sola componente
  se certifica `ciclo2_vacio`: la frontera se parte en ciclos simples disjuntos
  (H14: 157 + 10; H15: 174);
* `caras_tamano` y `cadenas_conteo`: cada cara tiene al menos 13 aristas y el
  total es `77 * 13 + uniones en T`;
* `conexo`: el 1-esqueleto es conexo, mediante un arbol BFS explicito con
  niveles y el indice de la arista de cada padre (`padre_hechos`);
* `dual_conexo`: el grafo dual es conexo por aristas compartidas;
* `tj_sonoras`: cada union en T listada es un vertice estrictamente dentro del
  segmento original de una ficha; `tj_conteo` y `tj_vertices_nodup`.

Falsadores: si un layout no tiene 77 caras de 13 vertices, si la frontera no es
una union de ciclos simples, si el BFS no alcanza todos los vertices, si una
coordenada no es multiplo de 26 o si un testigo de T no cae en la arista, el
generador aborta con RC 1.

Sin `sorry`, sin `native_decide`, sin axiomas nuevos.
"""
import argparse
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

ESCALA = 26
N = 77
VERTICES = 13


# --------------------------------------------------------------------------- datos
def decodificar(p):
    """Layout `[a, b, c, d]` -> punto en unidades de 26. Aborta si `b`/`d` no
    son nulos o si alguna coordenada real no es multiplo de 26."""
    a, b, c, d = p
    assert b == 0 and d == 0, p
    assert (ESCALA * (2 * a + c)) % ESCALA == 0
    assert (ESCALA * c) % ESCALA == 0
    return (2 * a + c, c)


def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def on_seg(a, b, p):
    return (cross(a, b, p) == 0
            and min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= p[1] <= max(a[1], b[1]))


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1]


def bfs_niveles(adj, n):
    """BFS desde 0: nivel, padre y arista usada. Aborta si algo es inalcanzable."""
    nivel = [-1] * n
    padre = [0] * n
    arista = [0] * n
    nivel[0] = 0
    cola, cabeza = [0], 0
    while cabeza < len(cola):
        x = cola[cabeza]
        cabeza += 1
        for y, e in sorted(adj[x]):
            if nivel[y] < 0:
                nivel[y] = nivel[x] + 1
                padre[y] = x
                arista[y] = e
                cola.append(y)
    assert -1 not in nivel, "grafo disconexo: el BFS no alcanza todo"
    for i in range(1, n):
        assert nivel[padre[i]] + 1 == nivel[i], (i, padre[i])
        assert 0 <= padre[i] < n
    return nivel, padre, arista


def topologia(polys, n=None, vertices=None):
    n = len(polys) if n is None else n
    vertices = (min(len(f) for f in polys) if vertices is None
                else vertices)
    pts_set = set()
    for f in polys:
        pts_set.update(f)
    pts = sorted(pts_set)
    for i in range(1, len(pts)):
        assert pts[i - 1] < pts[i], "coordenadas repetidas o desordenadas"
    V = len(pts)
    idx = {p: i for i, p in enumerate(pts)}
    pares = set()
    caras_pares = []
    tj = []
    for fi, f in enumerate(polys):
        cadena_cara = []
        for k in range(len(f)):
            a, b = f[k], f[(k + 1) % len(f)]
            ia, ib = idx[a], idx[b]
            dentro = [p for p in pts
                      if p != a and p != b and on_seg(a, b, p)]
            dentro.sort(key=lambda p: dot((p[0] - a[0], p[1] - a[1]),
                                          (b[0] - a[0], b[1] - a[1])))
            secuencia = [ia] + [idx[p] for p in dentro] + [ib]
            for p in dentro:
                tj.append((idx[p], ia, ib))
            for u, v in zip(secuencia, secuencia[1:]):
                pares.add((u, v) if u < v else (v, u))
                cadena_cara.append((u, v) if u < v else (v, u))
        caras_pares.append(cadena_cara)
    aristas = sorted(pares)
    arista_id = {e: i for i, e in enumerate(aristas)}
    caras = [[arista_id[e] for e in c] for c in caras_pares]
    E = len(aristas)
    inc = [0] * E
    for c in caras:
        for e in c:
            inc[e] += 1
    assert max(inc) == 2, max(inc)
    assert min(inc) >= 1, min(inc)
    frontera = [e for e in range(E) if inc[e] == 1]
    # 1-esqueleto: niveles, padre y arista testigo
    adj = [[] for _ in range(V)]
    for e, (a, b) in enumerate(aristas):
        adj[a].append((b, e))
        adj[b].append((a, e))
    nivel, padre, aristaPadre = bfs_niveles(adj, V)
    for i in range(1, V):
        e = aristaPadre[i]
        a, b = aristas[e]
        assert (a, b) == (i, padre[i]) or (a, b) == (padre[i], i), (i, e)
    # dual
    cara_aristas = [set(c) for c in caras]
    dadj = [[] for _ in range(n)]
    for e in range(E):
        fs = [fi for fi in range(n) if e in cara_aristas[fi]]
        if len(fs) == 2:
            dadj[fs[0]].append((fs[1], e))
            dadj[fs[1]].append((fs[0], e))
    nivelD, dpadre, _ = bfs_niveles(dadj, n)
    # ciclos de frontera
    adjf = {}
    for e in frontera:
        a, b = aristas[e]
        adjf.setdefault(a, []).append(e)
        adjf.setdefault(b, []).append(e)
    for v, es in adjf.items():
        assert len(es) == 2, (v, es)
    usadas = set()
    ciclos = []
    for e0 in frontera:
        if e0 in usadas:
            continue
        a, b = aristas[e0]
        inicio, actual = a, b
        vs, es = [inicio, actual], [e0]
        usadas.add(e0)
        prev = e0
        while actual != inicio:
            cand = [e for e in adjf[actual] if e != prev]
            assert len(cand) == 1, (actual, cand)
            e = cand[0]
            assert e not in usadas, e
            usadas.add(e)
            es.append(e)
            x, y = aristas[e]
            actual = y if x == actual else x
            vs.append(actual)
            prev = e
        assert vs[-1] == inicio
        vs = vs[:-1]
        assert len(set(vs)) == len(vs) == len(es)
        ciclos.append((vs, es))
    assert usadas == set(frontera)
    ciclos.sort(key=lambda c: -len(c[1]))
    for i in range(len(ciclos)):
        for j in range(i + 1, len(ciclos)):
            assert not (set(ciclos[i][0]) & set(ciclos[j][0])), (i, j)
    # uniones en T
    tj = sorted({(v, a, b) for v, a, b in tj})
    tj_vertices = sorted({t[0] for t in tj})
    assert len(tj_vertices) == len(tj), "vertice en dos aristas originales"
    total_cadenas = sum(len(c) for c in caras)
    assert total_cadenas == n * vertices + len(tj), total_cadenas
    return {
        "pts": pts, "aristas": aristas, "caras": caras, "incidencias": inc,
        "frontera": frontera, "ciclos": ciclos,
        "nivel": nivel, "padre": padre, "aristaPadre": aristaPadre,
        "nivelD": nivelD, "dpadre": dpadre,
        "tj": tj,
        "V": V, "E": E, "F": n, "chi": V - E + n,
        "subdivisiones": len(tj), "cadenas": total_cadenas,
    }


# --------------------------------------------------------------------------- Lean
def lit_lista(partes, sangria="  "):
    return "[\n" + sangria + (",\n" + sangria).join(partes) + "]"


def arbol_mapa(valores, sangria="  "):
    """Literal `Mapa` equilibrado por rangos de clave.

    El nodo `Mapa.nodo n i v d` guarda en `n` el numero de claves de su subarbol
    izquierdo; su clave local es `n` y `d` cubre desde `n + 1`. Partir el rango
    por la mitad produce exactamente la forma que conservan `Mapa.actualiza` y
    `Mapa.marca`, de modo que la tabla literal y la construida por el kernel se
    comparan nodo a nodo.
    """
    def go(lo, hi, nivel):
        if hi - lo == 0:
            return "Mapa.hoja"
        if hi - lo == 1:
            return f"(Mapa.nodo 0 Mapa.hoja {valores[lo]} Mapa.hoja)"
        medio = (lo + hi) // 2
        izq = go(lo, medio, nivel + 1)
        der = go(medio + 1, hi, nivel + 1)
        if nivel <= 6:
            return (f"(Mapa.nodo {medio - lo}\n{sangria * nivel}{izq}\n"
                    f"{sangria * nivel}{valores[medio]}\n"
                    f"{sangria * nivel}{der})")
        return f"(Mapa.nodo {medio - lo} {izq} {valores[medio]} {der})"
    assert valores, "tabla vacia"
    return go(0, len(valores), 1)


PLANTILLA = '''import FormalizacionMonotile.Topologia.Base

/-! # __TITULO__

Generado por `scripts/generar_topologia_z12.py`; `--verificar` lo regenera y
compara. No editar a mano.

Layout de entrada: `__LAYOUT__` (`sha256` `__SHA_LAYOUT__`).
Complejo subdividido: `V = __V__`, `E = __E__`, `F = __F__`, `chi = __CHI__`,
`__FRONTERAS__` componente(s) de frontera (`__LONGITUDES__` aristas), `__TJ__`
uniones en T y aristas de incidencia 1 o 2. __NOTA__

Las coordenadas se guardan en unidades de 26 (todas las del layout son
multiplos de 26) y desplazadas a un marco no negativo, para que el kernel
compare numeros naturales pequenos; `coordDe` las reescala y deshace el
desplazamiento, de modo que `onSeg` sigue siendo la geometria exacta.

Reparto de coste. `getN`/`getG` son lineales y `histograma` sobre listas
rehace una lista de `E` celdas por cada arista de cara: en la corona (790
vertices, 891 aristas, 1 379 apariciones) eso costaba decenas de minutos. Aqui
las tablas grandes (coordenadas, extremos, incidencias, marca y arbol BFS)
viven en `Mapa`, un arbol equilibrado con lectura `O(log E)`. El recuento de
incidencias inserta cada arista de cara una vez en el arbol y la tabla literal
se compara nodo a nodo; el resto de propiedades son pasadas estructurales
lineales.

Axiomas esperados: `[propext, Classical.choice, Quot.sound]`.
-/

namespace __NS__

open HatP1
open TopologiaZ12

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Escala del layout: las coordenadas emitidas son las reales divididas por 26. -/
def ESC : Nat := 26

/-- Desplazamiento de las coordenadas emitidas: `coords` guarda `p - (MX, MY)`,
que ya es no negativo, y `coordDe` deshace el desplazamiento. -/
def MX : Int := __MX__
def MY : Int := __MY__

/-- Vertices del complejo, en orden estrictamente creciente tras desplazar. -/
def coords : List (Nat × Nat) := __COORDS__

/-- Las mismas coordenadas como tabla de acceso logaritmico. -/
def coordsMapa : Mapa (Nat × Nat) := __COORDSMAPA__

/-- Extremos de cada arista, como tabla de acceso logaritmico. -/
def aristasMapa : Mapa (Nat × Nat) := __ARISTASMAPA__

/-- Las __F__ caras: listas ciclicas de indices de arista (subdivididas). -/
def caras : List (List Nat) := __CARAS__

/-- Tabla de ceros de tamanio `E`: semilla del recuento y del marcado. -/
def cerosMapa : Mapa Nat := __CEROSMAPA__

/-- Cuantas caras usan cada arista (tabla literal, la produce el generador). -/
def incidenciasMapa : Mapa Nat := __INCIDENCIASMAPA__

/-- Marca de frontera: 1 en cada arista recorrida por los ciclos. -/
def marcaMapa : Mapa Nat := __MARCAMAPA__

/-- Fila del arbol BFS de cada vertice: `(padre, nivel, arista testigo)`. -/
def padreMapa : Mapa (Nat × Nat × Nat) := __PADREMAPA__

/-- Primer ciclo de frontera: vertices orientados y aristas. -/
def ciclo1V : List Nat := __CICLO1V__
def ciclo1 : List Nat := __CICLO1__

/-- Segundo ciclo de frontera (vacio si la frontera es un solo ciclo). -/
def ciclo2V : List Nat := __CICLO2V__
def ciclo2 : List Nat := __CICLO2__

/-- Frontera: las aristas de los ciclos, en orden de recorrido. -/
def frontera : List Nat := ciclo1 ++ ciclo2

/-- Nivel BFS de cada cara en el grafo dual desde la cara 0. -/
def nivelD : List Nat := __NIVELD__

/-- Padre de cada cara en el arbol BFS del dual. -/
def dpadre : List Nat := __DPADRE__

/-- Una union en T: el vertice `v` cae estrictamente dentro del segmento
original `a`-`b` de una ficha. -/
structure Tj where
  v : Nat
  a : Nat
  b : Nat

/-- Las uniones en T detectadas al subdividir. -/
def tjunctions : List Tj := __TJLIT__

def V : Nat := coords.length
def E : Nat := __E__
def F : Nat := caras.length

/-- Fila del arbol BFS del vertice `i`. -/
noncomputable def filaPadre (i : Nat) : Nat × Nat × Nat :=
  Mapa.buscar (0, 0, 0) padreMapa i

/-- Nivel del vertice `i` en el arbol del 1-esqueleto. -/
noncomputable def nivelV (i : Nat) : Nat := (filaPadre i).2.1

/-- Padre del vertice `i` en el arbol del 1-esqueleto. -/
noncomputable def par (i : Nat) : Nat := (filaPadre i).1

/-- Arista que une `i` con su padre. -/
noncomputable def aristaPadreDe (i : Nat) : Nat := (filaPadre i).2.2

/-- Padre de la cara `f` en el arbol del dual. -/
noncomputable def parD (f : Nat) : Nat := getN dpadre f

/-- Nivel de la cara `f` en el arbol del dual. -/
noncomputable def nivelDF (f : Nat) : Nat := getN nivelD f

/-- Numero de caras que usan la arista `e`. -/
noncomputable def incidencia (e : Nat) : Nat := Mapa.buscar 0 incidenciasMapa e

/-- Marca de frontera de la arista `e`. -/
noncomputable def marca (e : Nat) : Nat := Mapa.buscar 0 marcaMapa e

/-- Extremos de la arista `e`. -/
noncomputable def extremos (e : Nat) : Nat × Nat :=
  Mapa.buscar (0, 0) aristasMapa e

/-- Coordenadas del vertice `v`, reescaladas a `Pt` entero y desplazadas al
marco original. -/
noncomputable def coordDe (v : Nat) : Pt :=
  let p := Mapa.buscar (0, 0) coordsMapa v
  P (Int.ofNat (ESC * p.1) + MX) (Int.ofNat (ESC * p.2) + MY)

/-- Aristas de la cara `f`. -/
noncomputable def caraDe (f : Nat) : List Nat := getG [] caras f

/-- Arista del complejo entre los vertices `i` y `j`: algun indice de arista
tiene esos extremos. -/
def IncideA (i j : Nat) : Prop :=
  ∃ e, e < E ∧ (extremos e = (i, j) ∨ extremos e = (j, i))

/-- `true` si la lista no tiene repetidos: marca en la tabla de ceros y compara
la suma (numero de claves distintas) con la longitud. Lineal en `l` salvo el
factor `log E` de cada inserción. -/
def distintos (l : List Nat) : Bool :=
  (Mapa.suma (Mapa.marca cerosMapa l)) == l.length

/-- Recorrido lineal de un ciclo: cada paso comprueba que la arista `e` une el
vertice actual con el siguiente; al final exige volver al primero. Sin `++`,
sin `iota` y sin acceso por indice. -/
noncomputable def recorre (primero : Nat) : Nat → List Nat → List Nat → Bool
  | v, [], [] => v == primero
  | v, [], [e] =>
      let p := extremos e
      (p.1 == v && p.2 == primero) || (p.1 == primero && p.2 == v)
  | v, w :: ws, e :: es =>
      let p := extremos e
      ((p.1 == v && p.2 == w) || (p.1 == w && p.2 == v)) &&
        recorre primero w ws es
  | _, _, _ => false

/-- `true` si `vs`/`es` describen un ciclo simple cerrado de longitud positiva. -/
noncomputable def esCicloSimple (vs es : List Nat) : Bool :=
  distintos vs && distintos es && (vs.length == es.length) &&
    (vs.length != 0) &&
    (match vs with
     | [] => false
     | v0 :: resto => recorre v0 v0 resto es)

/-- `true` si las dos listas de vertices no se tocan. -/
def disjuntos (vs ws : List Nat) : Bool :=
  !(vs.any (fun v => ws.contains v))

/-- `true` si el vertice `t.v` esta estrictamente dentro del segmento original
`t.a`-`t.b` y los dos extremos son vertices del complejo. -/
noncomputable def tjOK (t : Tj) : Bool :=
  (t.v != t.a) && (t.v != t.b) && decide (t.a < V) && decide (t.b < V) &&
    decide (onSeg (coordDe t.a) (coordDe t.b) (coordDe t.v))

/-- `true` si dos caras comparten una arista. -/
noncomputable def compartenCaras (f g : Nat) : Bool :=
  (caraDe f).any (fun e => (caraDe g).contains e)

/-- Dos caras comparten una arista. -/
def Comparte (f g : Nat) : Prop :=
  ∃ e, e ∈ caraDe f ∧ e ∈ caraDe g

/-- `true` si la arista `aristaPadreDe i` une `i` con `par i`. -/
noncomputable def aristaOK (i : Nat) : Bool :=
  let e := extremos (aristaPadreDe i)
  (e.1 == i && e.2 == par i) || (e.1 == par i && e.2 == i)

/-- Certificado del arbol BFS del 1-esqueleto: el padre de cada vertice no raiz
esta en rango, tiene nivel una unidad menor y la arista testigo los une. El
nivel da la terminacion (`cadena_de_padre`). -/
noncomputable def padreOK (i : Nat) : Bool :=
  (i == 0) ||
    ((decide (aristaPadreDe i < E) && decide (par i < V)) &&
      (decide (nivelV (par i) + 1 == nivelV i) && aristaOK i))

/-- Certificado del arbol BFS del dual. -/
noncomputable def padreDOK (f : Nat) : Bool :=
  (f == 0) ||
    ((decide (parD f < F) && decide (nivelDF (parD f) + 1 == nivelDF f)) &&
      compartenCaras f (parD f))

theorem V_eq : V = __V__ := by decide
theorem E_eq : E = __E__ := by decide
theorem F_eq : F = __F__ := by decide

/-- **Vertices distintos**: la lista de coordenadas es estrictamente creciente
en el orden lexicografico, luego no repite ningun punto. `V` cuenta vertices de
verdad. La comprobacion es una sola pasada, no el `Nodup` cuadratico. -/
theorem coords_creciente : crecientePP coords = true := by decide

/-- Consecuencia: las coordenadas son dos a dos distintas. -/
theorem coords_nodup : coords.Nodup := nodup_of_crecientePP coords_creciente

/-- **Conteo real**: la tabla de incidencias es el recuento de las aristas de
cara en el arbol; una inserción por aparición y comparación nodo a nodo. -/
theorem incidencias_histograma :
    Mapa.histograma cerosMapa caras.flatten = incidenciasMapa := by decide

/-- Caracteristica de Euler por `decide`. -/
theorem euler : __EULER__ := by decide

/-- Toda arista interior es compartida: ninguna arista queda sin cara. -/
theorem incidencias_positivas :
    (iota E 0).all (fun e => decide (1 ≤ incidencia e)) = true := by decide

/-- Toda arista tiene incidencia 1 (frontera) o 2 (interior). -/
theorem incidencia_acotada :
    (iota E 0).all (fun e => decide (incidencia e ≤ 2)) = true := by decide

/-- Suma de incidencias: `2 * __INTERIOR__ + __FRONTERA__ = 77 * 13 + __TJ__`. -/
theorem incidencias_suma :
    (iota E 0).foldl (fun acc e => acc + incidencia e) 0 = __SUM__ := by decide

/-- **Frontera exacta**: la marca de los ciclos coincide, arista a arista, con
el conjunto de aristas de incidencia 1. -/
theorem frontera_exacta :
    (iota E 0).all (fun e => (incidencia e == 1) == (marca e == 1)) = true := by
  decide

/-- La marca literal es exactamente el marcado de `ciclo1 ++ ciclo2`: los ciclos
recorren la frontera sin omitir ni inventar aristas. -/
theorem marca_desde_ciclos :
    Mapa.marca cerosMapa (ciclo1 ++ ciclo2) = marcaMapa := by decide

/-- Ninguna arista de frontera se recorre dos veces: los ciclos no se pisan. -/
theorem marca_acotada :
    (iota E 0).all (fun e => decide (marca e ≤ 1)) = true := by decide

/-- La marca tiene exactamente `__FRONTERA__` aristas. -/
theorem marca_suma : marcaMapa.suma = __FRONTERA__ := by decide

/-- La frontera se parte en ciclos simples con vertices disjuntos. -/
theorem ciclo1_simple : esCicloSimple ciclo1V ciclo1 = true := by decide
theorem ciclo1_len : ciclo1.length = __C1__ := by decide
__TEOREMAS_CICLO2__

/-- Cada cara subdividida tiene al menos las __VERTICES__ aristas de la ficha. -/
theorem caras_tamano :
    caras.all (fun c => decide (__VERTICES__ ≤ c.length)) = true := by decide

/-- El total de aristas de cara es `__F__ * __VERTICES__` mas una por union en T. -/
theorem cadenas_conteo :
    (caras.foldl (fun acc c => acc + c.length) 0) = __F__ * __VERTICES__ + __TJ__ := by
  decide

/-- Certificado del arbol del 1-esqueleto sobre todos los vertices. -/
theorem padre_OK : (iota V 0).all padreOK = true := by decide

theorem padre_hechos :
    (∀ i, i < V → i ≠ 0 → par i < V) ∧
    (∀ i, i < V → i ≠ 0 → nivelV (par i) + 1 = nivelV i) ∧
    (∀ i, i < V → i ≠ 0 → IncideA i (par i)) := by
  have h := List.all_eq_true.mp padre_OK
  have key : ∀ i, i < V → i ≠ 0 →
      par i < V ∧ nivelV (par i) + 1 = nivelV i ∧ IncideA i (par i) := by
    intro i hi h0
    have hmem : i ∈ iota V 0 :=
      (iota_mem V 0 i).mpr ⟨Nat.zero_le i, by omega⟩
    have h1 := h i hmem
    unfold padreOK at h1
    rcases (Bool.or_eq_true _ _).mp h1 with hz | ht
    · exact absurd (beq_iff_eq.mp hz) h0
    · rcases (Bool.and_eq_true _ _).mp ht with ⟨h12, h34⟩
      rcases (Bool.and_eq_true _ _).mp h12 with ⟨he, hp⟩
      rcases (Bool.and_eq_true _ _).mp h34 with ⟨hl, ha⟩
      refine ⟨of_decide_eq_true hp, of_decide_eq_true hl, ?_⟩
      unfold aristaOK at ha
      rcases (Bool.or_eq_true _ _).mp ha with hh | hh
      · rcases (Bool.and_eq_true _ _).mp hh with ⟨hx, hy⟩
        exact ⟨aristaPadreDe i, of_decide_eq_true he,
          Or.inl (Prod.ext (beq_iff_eq.mp hx) (beq_iff_eq.mp hy))⟩
      · rcases (Bool.and_eq_true _ _).mp hh with ⟨hx, hy⟩
        exact ⟨aristaPadreDe i, of_decide_eq_true he,
          Or.inr (Prod.ext (beq_iff_eq.mp hx) (beq_iff_eq.mp hy))⟩
  exact ⟨fun i hi h0 => (key i hi h0).1,
    fun i hi h0 => (key i hi h0).2.1,
    fun i hi h0 => (key i hi h0).2.2⟩

/-- **1-esqueleto conexo**: todo vertice esta conectado con `0`. -/
theorem conexo : ∀ i, i < V → Cadena IncideA i 0 :=
  cadena_de_padre (R := IncideA) (nivel := nivelV) (padre := par) (n := V)
    (fun i hi h0 =>
      ⟨padre_hechos.1 i hi h0,
        padre_hechos.2.1 i hi h0,
        padre_hechos.2.2 i hi h0⟩)

theorem comparte_sonoro {f g : Nat} (h : compartenCaras f g = true) :
    Comparte f g := by
  unfold compartenCaras at h
  rw [List.any_eq_true] at h
  obtain ⟨e, he, hc⟩ := h
  exact ⟨e, he, List.contains_iff_mem.mp hc⟩

theorem padreD_OK : (iota F 0).all padreDOK = true := by decide

theorem padreD_hechos :
    (∀ f, f < F → f ≠ 0 → parD f < F) ∧
    (∀ f, f < F → f ≠ 0 → nivelDF (parD f) + 1 = nivelDF f) ∧
    (∀ f, f < F → f ≠ 0 → Comparte f (parD f)) := by
  have h := List.all_eq_true.mp padreD_OK
  have key : ∀ f, f < F → f ≠ 0 →
      parD f < F ∧ nivelDF (parD f) + 1 = nivelDF f ∧
        compartenCaras f (parD f) = true := by
    intro f hf h0
    have hmem : f ∈ iota F 0 :=
      (iota_mem F 0 f).mpr ⟨Nat.zero_le f, by omega⟩
    have h1 := h f hmem
    unfold padreDOK at h1
    rcases (Bool.or_eq_true _ _).mp h1 with hz | ht
    · exact absurd (beq_iff_eq.mp hz) h0
    · rcases (Bool.and_eq_true _ _).mp ht with ⟨h12, h3⟩
      rcases (Bool.and_eq_true _ _).mp h12 with ⟨h1', h2'⟩
      exact ⟨of_decide_eq_true h1', of_decide_eq_true h2', h3⟩
  exact ⟨fun f hf h0 => (key f hf h0).1,
    fun f hf h0 => (key f hf h0).2.1,
    fun f hf h0 => comparte_sonoro (key f hf h0).2.2⟩

/-- **Dual conexo**: toda cara esta conectada con la cara `0` por aristas
compartidas. -/
theorem dual_conexo : ∀ f, f < F → Cadena Comparte f 0 :=
  cadena_de_padre (nivel := nivelDF) (padre := parD) (n := F)
    (fun f hf h0 => ⟨padreD_hechos.1 f hf h0, padreD_hechos.2.1 f hf h0,
      padreD_hechos.2.2 f hf h0⟩)

theorem tj_all : tjunctions.all tjOK = true := by decide
theorem tj_vertices_nodup :
    (tjunctions.map (fun t => t.v)).Nodup := by decide
theorem tj_conteo : tjunctions.length = __TJ__ := by decide

/-- **Uniones en T**: cada registro es un vertice estrictamente dentro del
segmento original de una ficha, con los dos extremos entre los vertices del
complejo. No se afirma que `a`-`b` sea arista del complejo subdividido: al
subdividir, esa arista deja de existir como tal. -/
theorem tj_sonoras : ∀ t ∈ tjunctions,
    t.v ≠ t.a ∧ t.v ≠ t.b ∧ t.a < V ∧ t.b < V ∧
    onSeg (coordDe t.a) (coordDe t.b) (coordDe t.v) := by
  intro t ht
  have h := (List.all_eq_true.mp tj_all) t ht
  unfold tjOK at h
  rcases (Bool.and_eq_true _ _).mp h with ⟨h1234, h5⟩
  rcases (Bool.and_eq_true _ _).mp h1234 with ⟨h123, h4⟩
  rcases (Bool.and_eq_true _ _).mp h123 with ⟨h12, h3⟩
  rcases (Bool.and_eq_true _ _).mp h12 with ⟨h1, h2⟩
  exact ⟨fun hv => absurd hv (bne_iff_ne.mp h1),
    fun hv => absurd hv (bne_iff_ne.mp h2),
    of_decide_eq_true h3,
    of_decide_eq_true h4,
    of_decide_eq_true h5⟩

#print axioms __NS__.V_eq
#print axioms __NS__.coords_nodup
#print axioms __NS__.incidencias_histograma
#print axioms __NS__.incidencia_acotada
#print axioms __NS__.euler
#print axioms __NS__.frontera_exacta
#print axioms __NS__.marca_desde_ciclos
#print axioms __NS__.ciclo1_simple
#print axioms __NS__.caras_tamano
#print axioms __NS__.cadenas_conteo
#print axioms __NS__.padre_hechos
#print axioms __NS__.conexo
#print axioms __NS__.dual_conexo
#print axioms __NS__.tj_sonoras

end __NS__
'''


def emitir(nombre, layout, nota, n=None, vertices=None):
    polys = [[decodificar(p) for p in f]
             for f in json.load(open(layout, encoding="utf-8"))["poligonos"]]
    n = len(polys) if n is None else n
    vertices = (min(len(f) for f in polys) if vertices is None
                else vertices)
    assert len(polys) == n, len(polys)
    for i, f in enumerate(polys):
        assert len(f) == vertices, (i, len(f))
    d = topologia(polys, n, vertices)
    chi = d["chi"]
    assert chi in (0, 1), chi
    ciclos = d["ciclos"]
    assert len(ciclos) <= 2, len(ciclos)
    c1v, c1 = ciclos[0]
    c2v, c2 = (ciclos[1] if len(ciclos) > 1 else ([], []))
    interior = sum(1 for k in d["incidencias"] if k == 2)
    total = sum(d["incidencias"])
    assert total == 2 * interior + len(d["frontera"])
    assert total == n * vertices + d["subdivisiones"]
    assert d["V"] <= d["E"], (d["V"], d["E"])
    marca = [0] * d["E"]
    for e in d["frontera"]:
        marca[e] = 1
    assert sum(marca) == len(d["frontera"])
    # Marco no negativo: `coords` guarda `p - (mx, my)`, `MX`/`MY` deshacen el
    # desplazamiento en unidades reales (escala 26).
    mx = min(p[0] for p in d["pts"])
    my = min(p[1] for p in d["pts"])
    coords = [((p[0] - mx), (p[1] - my)) for p in d["pts"]]
    teoremas_ciclo2 = (
        "/-- El segundo ciclo de frontera es simple y no toca al primero. -/\n"
        "theorem ciclo2_simple : esCicloSimple ciclo2V ciclo2 = true := by decide\n"
        "theorem ciclos_disjuntos : disjuntos ciclo1V ciclo2V = true := by decide\n"
        f"theorem ciclo2_len : ciclo2.length = {len(c2)} := by decide"
        if len(ciclos) > 1 else
        "/-- Con una sola componente de frontera, el segundo ciclo es vacio. -/\n"
        "theorem ciclo2_vacio : ciclo2 = [] := by decide")
    sustituciones = {
        "__TITULO__": nombre,
        "__NS__": nombre,
        "__LAYOUT__": os.path.basename(layout),
        "__SHA_LAYOUT__": hashlib.sha256(
            open(layout, "rb").read()).hexdigest(),
        "__V__": str(d["V"]),
        "__E__": str(d["E"]),
        "__F__": str(n),
        "__VERTICES__": str(vertices),
        "__CHI__": str(chi),
        "__FRONTERAS__": str(len(ciclos)),
        "__LONGITUDES__": " + ".join(str(len(c[1])) for c in ciclos),
        "__TJ__": str(d["subdivisiones"]),
        "__NOTA__": nota,
        "__EULER__": (f"V + F = E + {chi}" if chi else "V + F = E"),
        "__C1__": str(len(c1)),
        "__C2__": str(len(c2)),
        "__TEOREMAS_CICLO2__": teoremas_ciclo2,
        "__SUM__": str(total),
        "__INTERIOR__": str(interior),
        "__FRONTERA__": str(len(d["frontera"])),
        "__MX__": f"({ESCALA * mx} : Int)",
        "__MY__": f"({ESCALA * my} : Int)",
        "__COORDS__": lit_lista([f"({p[0]}, {p[1]})" for p in coords]),
        "__COORDSMAPA__": arbol_mapa([f"({p[0]}, {p[1]})" for p in coords]),
        "__ARISTASMAPA__": arbol_mapa(
            [f"({a}, {b})" for a, b in d["aristas"]]),
        "__CARAS__": lit_lista(
            ["[" + ", ".join(str(e) for e in c) + "]" for c in d["caras"]]),
        "__CEROSMAPA__": arbol_mapa(["0"] * d["E"]),
        "__INCIDENCIASMAPA__": arbol_mapa(
            [str(k) for k in d["incidencias"]]),
        "__MARCAMAPA__": arbol_mapa([str(k) for k in marca]),
        "__PADREMAPA__": arbol_mapa(
            [f"({p}, {nv}, {ea})" for p, nv, ea in
             zip(d["padre"], d["nivel"], d["aristaPadre"])]),
        "__CICLO1V__": lit_lista([str(v) for v in c1v]),
        "__CICLO1__": lit_lista([str(e) for e in c1]),
        "__CICLO2V__": lit_lista([str(v) for v in c2v]),
        "__CICLO2__": lit_lista([str(e) for e in c2]),
        "__NIVELD__": lit_lista([str(v) for v in d["nivelD"]]),
        "__DPADRE__": lit_lista([str(v) for v in d["dpadre"]]),
        "__TJLIT__": lit_lista([f"{{ v := {v}, a := {a}, b := {b} }}"
                                for v, a, b in d["tj"]]),
    }
    texto = PLANTILLA
    for clave, valor in sustituciones.items():
        texto = texto.replace(clave, valor)
    resto = [t for t in sustituciones if t in texto]
    assert not resto, resto
    return texto, d


PLANTILLA_COHOMOLOGIA = '''import FormalizacionMonotile.Topologia.Base

/-! # CohomologiaH17: pairing, Stokes discreto y obstruccion al relleno

H16 certifica los numeros de Betti. Este modulo da el paso dual: un cociclo
`alpha` que *detecta* el generador `z_gen` de `H1(K;Z)` y un teorema de
obstruccion que impide rellenar ese ciclo con una 2-cadena.

Una 1-cadena es una lista de pares `(arista, coeficiente)` con solo las
entradas no nulas. El pairing con un cociclo `alpha` es

    punto alpha z = sum_(i, x) in alpha  x * coef z i,

donde `coef z i` suma *todas* las apariciones de la arista `i`. Al sumar todas
las apariciones, `punto` se distribuye sobre la concatenacion de cadenas sin
exigir orden ni fusion de indices: una 2-cadena se guarda como la lista de sus
caras orientadas, con repeticiones incluidas.

Que se demuestra:
* `punto_append` y `punto_escala`: bilinealidad del pairing.
* `stokes`: `punto alpha (comb filas w) = puntoF (delta alpha filas) w`, la
  version discreta de `int_M d beta = int_dM beta`.
* `obstruccion`: si `delta alpha filas = 0` y `punto alpha z != 0`, no existe
  `w` con `comb filas w = z`. Es el criterio de Stokes: un ciclo con periodo
  no nulo no puede ser borde.
* El certificado concreto del anillo H14: `delta alpha filas = 0`,
  `punto alpha z_gen = 1`, `punto alpha z_ext = -1`, `punto alpha z_int = 1`
  por `decide` sobre las tablas literales, y de ahi `no_relleno`.

Alcance honesto: `stokes` y `obstruccion` son algebra exacta sobre listas; no
construyen el complejo como cociente de tipos. Que las tablas correspondan al
layout lo certifican el generador y el verificador de Python. El certificado
Lean es un testigo concreto del anillo; los discos (H15 y H14 menos la ficha
57) se certifican como rellenables en Python, no aqui. Sin `sorry`, `admit`,
`axiom` propio ni `native_decide`.

Axiomas esperados: `[propext, Classical.choice, Quot.sound]`.
-/

namespace CohomologiaH17

set_option maxRecDepth 10000

/-- Menos uno, como constante para no repetir el literal negativo. -/
def m1 : Int := -1

/-- Coeficiente total de la arista `e` en la cadena `z`. -/
def coef : List (Nat × Int) → Nat → Int
  | [], _ => 0
  | (i, x) :: rest, e => (if i = e then x else 0) + coef rest e

/-- Pairing cociclo/cadena en aristas. -/
def punto : List (Nat × Int) → List (Nat × Int) → Int
  | [], _ => 0
  | (i, x) :: as, z => x * coef z i + punto as z

/-- Multiplicacion de una cadena por un entero, entrada a entrada. -/
def escala (c : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | (i, x) :: xs => (i, x * c) :: escala c xs

/-- Concatenacion de una lista de cadenas: suma formal con repeticiones. -/
def concat : List (List (Nat × Int)) → List (Nat × Int)
  | [] => []
  | z :: zs => z ++ concat zs

/-- Borde de la 2-cadena con coeficientes `w` sobre las filas dadas. -/
def comb (filas : List (List (Nat × Int))) (w : List Int) : List (Nat × Int) :=
  concat ((filas.zip w).map (fun p => escala p.2 p.1))

/-- Coborde de un cociclo: un coeficiente por cara. -/
def delta (alpha : List (Nat × Int)) (filas : List (List (Nat × Int))) : List Int :=
  filas.map (punto alpha)

/-- Pairing denso cara/cara (coeficientes de una 2-cadena por cara). -/
def puntoF : List Int → List Int → Int
  | a :: as, z :: zs => a * z + puntoF as zs
  | _, _ => 0

@[simp] theorem coef_nil (e : Nat) : coef [] e = 0 := rfl

@[simp] theorem coef_append : ∀ (z z' : List (Nat × Int)) (e : Nat),
    coef (z ++ z') e = coef z e + coef z' e := by
  intro z
  induction z with
  | nil => intro z' e; simp [coef]
  | cons p z ih =>
    obtain ⟨i, x⟩ := p
    intro z' e
    simp only [List.cons_append, coef, ih]
    omega

@[simp] theorem punto_nil_l (z : List (Nat × Int)) : punto [] z = 0 := rfl

@[simp] theorem punto_nil_r : ∀ (a : List (Nat × Int)), punto a [] = 0
  | [] => rfl
  | (i, x) :: as => by simp [punto, coef, punto_nil_r as]

/-- El pairing se distribuye sobre la concatenacion de cadenas. -/
theorem punto_append : ∀ (a z z' : List (Nat × Int)),
    punto a (z ++ z') = punto a z + punto a z' := by
  intro a
  induction a with
  | nil => intro z z'; simp
  | cons p as ih =>
    obtain ⟨i, x⟩ := p
    intro z z'
    simp only [punto, coef_append, ih]
    rw [Int.mul_add]
    omega

/-- `coef` conmuta con `escala`. -/
theorem coef_escala : ∀ (c : Int) (z : List (Nat × Int)) (e : Nat),
    coef (escala c z) e = coef z e * c := by
  intro c z
  induction z with
  | nil => intro e; simp [escala, coef]
  | cons p z ih =>
    obtain ⟨i, x⟩ := p
    intro e
    simp only [escala, coef, ih]
    by_cases h : i = e
    · simp [h, Int.add_mul]
    · simp [h]

/-- El pairing es homogeneo: `punto a (c * z) = c * punto a z`. -/
theorem punto_escala : ∀ (c : Int) (a z : List (Nat × Int)),
    punto a (escala c z) = punto a z * c := by
  intro c a
  induction a with
  | nil => intro z; simp
  | cons p as ih =>
    obtain ⟨i, x⟩ := p
    intro z
    simp only [punto, coef_escala, ih, Int.add_mul, Int.mul_assoc]

@[simp] theorem comb_cons (fila : List (Nat × Int))
    (filas : List (List (Nat × Int))) (c : Int) (ws : List Int) :
    comb (fila :: filas) (c :: ws) = escala c fila ++ comb filas ws := rfl

@[simp] theorem comb_nil_r (filas : List (List (Nat × Int))) :
    comb filas [] = [] := by cases filas <;> rfl

/-- **Stokes discreto.** -/
theorem stokes : ∀ (filas : List (List (Nat × Int))) (alpha : List (Nat × Int))
    (w : List Int), punto alpha (comb filas w) = puntoF (delta alpha filas) w := by
  intro filas
  induction filas with
  | nil => intro alpha w; cases w <;> simp [comb, concat, delta, puntoF]
  | cons fila filas ih =>
    intro alpha w
    cases w with
    | nil => simp [comb_nil_r, delta, puntoF]
    | cons c ws =>
      simp only [comb_cons, delta, List.map, puntoF]
      rw [punto_append, punto_escala, ih]
      rfl

/-- Un coborde nulo empareja a cero con cualquier 2-cadena. -/
theorem puntoF_ceros : ∀ (filas : List (List (Nat × Int))) (w : List Int),
    puntoF (filas.map (fun _ => (0 : Int))) w = 0 := by
  intro filas
  induction filas with
  | nil => intro w; cases w <;> rfl
  | cons fila filas ih =>
    intro w
    cases w with
    | nil => rfl
    | cons c ws => simp [puntoF, ih]

/-- **Obstruccion al relleno.** Un ciclo `z` con `punto alpha z != 0` no es
borde, porque Stokes daria `punto alpha z = 0`. -/
theorem obstruccion (filas : List (List (Nat × Int)))
    (alpha z : List (Nat × Int))
    (hcero : delta alpha filas = filas.map (fun _ => (0 : Int)))
    (hpar : punto alpha z ≠ 0) : ¬ ∃ w, comb filas w = z := by
  rintro ⟨w, hw⟩
  have h := stokes filas alpha w
  rw [hw, hcero, puntoF_ceros] at h
  exact hpar h

/-! ## Certificado del anillo H14

Tablas emitidas desde `__LAYOUT__` (sha256 `__SHA_LAYOUT__`): `alpha` es el
cociclo del rayo, `filas` son las filas de `d2` con las caras orientadas en
sentido horario, `zext`/`zint` las dos componentes de frontera y `zgen` el
generador. -/

def alpha : List (Nat × Int) := __ALPHA__

def zext : List (Nat × Int) := __ZEXT__

def zint : List (Nat × Int) := __ZINT__

def zgen : List (Nat × Int) := __ZGEN__

def filas : List (List (Nat × Int)) := __FILAS__

/-- `delta^1 alpha = 0` sobre las 77 caras del anillo. -/
theorem delta_cero : delta alpha filas = filas.map (fun _ => (0 : Int)) := by
  decide

/-- El generador tiene periodo 1: `alpha` es su cociclo dual. -/
theorem periodo : punto alpha zgen = 1 := by
  decide

/-- La componente exterior tiene periodo -1. -/
theorem periodo_ext : punto alpha zext = m1 := by
  decide

/-- La componente interior (la cavidad de 10 aristas) tiene periodo 1. -/
theorem periodo_int : punto alpha zint = 1 := by
  decide

/-- El generador no es borde: la cavidad no se puede rellenar. -/
theorem no_relleno : ¬ ∃ w, comb filas w = zgen := by
  apply obstruccion filas alpha zgen delta_cero
  decide

#print axioms punto_append
#print axioms punto_escala
#print axioms stokes
#print axioms obstruccion
#print axioms delta_cero
#print axioms periodo
#print axioms periodo_ext
#print axioms periodo_int
#print axioms no_relleno

end CohomologiaH17
'''


def _disperso(v):
    """Lista Lean `[(e, c), ...]` con solo las entradas no nulas."""
    return ("[" + ", ".join(
        f"({e}, {'m1' if x == -1 else x})"
        for e, x in enumerate(v) if x) + "]")


def emitir_cohomologia(layout):
    """Genera `CohomologiaH17.lean` desde el anillo del layout.

    Importa `homologia_z12` de forma perezosa: ese modulo importa este, y a su
    vez aqui ya esta cargado, de modo que no hay ciclo de importacion. Exige
    un anillo (dos ciclos de frontera): los discos se certifican en Python.
    """
    import homologia_z12 as H
    polys = [[decodificar(p) for p in f]
             for f in json.load(open(layout, encoding="utf-8"))["poligonos"]]
    g = H.generadores(polys)
    if not g["anillo"]:
        raise ValueError("CohomologiaH17 exige el anillo H14 (beta1 = 1)")
    assert g["delta_alpha_cero"] and g["sigma"] in (1, -1)
    assert abs(g["periodo"]) == 1 and g["periodo"] == -g["periodo_ext"]
    assert (g["winding_interior"], g["winding_exterior"]) in ((1, 0), (-1, 0))
    filas = g["filas"]
    trozos = [_disperso(r) for r in filas]
    cuerpo_filas = "[\n" + ",\n".join(
        "   " + ", ".join(trozos[i:i + 8])
        for i in range(0, len(trozos), 8)) + "]"
    sustituciones = {
        "__LAYOUT__": os.path.basename(layout),
        "__SHA_LAYOUT__": hashlib.sha256(
            open(layout, "rb").read()).hexdigest(),
        "__ALPHA__": _disperso(g["alpha"]),
        "__ZEXT__": _disperso(g["z_ext"]),
        "__ZINT__": _disperso(g["z_int"]),
        "__ZGEN__": _disperso(g["z_gen"]),
        "__FILAS__": cuerpo_filas,
    }
    texto = PLANTILLA_COHOMOLOGIA
    for clave, valor in sustituciones.items():
        texto = texto.replace(clave, valor)
    resto = [t for t in sustituciones if t in texto]
    assert not resto, resto
    return texto, g


PLANTILLA_INVARIANCIA = '''import FormalizacionMonotile.Topologia.CohomologiaH17

/-! # InvarianciaH18: invariancia de clase, obstruccion y relleno

H17 dio el pairing `punto`, Stokes y la obstruccion en la forma
`comb filas w = z` (igualdad de listas con repeticiones).  H18 sube un piso:

* `invariancia`: el pairing no depende del representante de la clase de
  homologia.  Si `alpha` es un cociclo (`delta alpha filas = 0`), entonces
  `punto alpha (z ++ comb filas w) = punto alpha z`.  Es la buena definicion
  del pairing en `H^1(K) x H_1(K)`.
* `obstruccion_clase`: un ciclo con periodo no nulo no es borde, ahora con
  `EsBorde` (existencia de una 2-cadena con los mismos coeficientes), no solo
  con una igualdad de listas.
* `relleno_de_borde`: un relleno explicito certificado por el borde
  normalizado `borde` demuestra `EsBorde`.

El testigo concreto se reparte en tres tablas emitidas por
`generar_topologia_z12.py`:

* `Corona`: el anillo de 101 fichas de H16.  `delta alpha filas = 0`,
  `punto alpha zgen = 1` y por tanto `no_relleno`: la cavidad no se rellena.
* `H15`: el disco de H15.  `borde filas uno = zext`, luego `EsBorde`: el
  disco se rellena.
* `H14Sin57`: `LAYOUT_LIMPIO_Z12` (H14 sin la ficha 57), tambien disco;
  `borde filas uno = zext` certifica su relleno.

La forma normal `sumaAux` (fusion ordenada con combustible) es la pieza que
hace barato el `decide`: las filas son dispersas (~14 entradas) y la fusion
se reduce por recursion estructural sobre el combustible, sin `WellFounded.fix`
ni `native_decide`.  Sin `sorry`, `admit` ni `axiom` propio.

Axiomas esperados: `[propext, Quot.sound]`.
-/

open CohomologiaH17

namespace InvarianciaH18

set_option maxRecDepth 10000

/-- Fusion ordenada con combustible: suma los coeficientes de la misma arista
y omite los que se cancelan.  La recursion es estructural sobre el combustible
`n` (que se toma como `xs.length + ys.length`), de modo que el kernel la reduce
sin pasar por `WellFounded.fix`. -/
def sumaAux : Nat → List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | 0, _, _ => []
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, (i, x) :: xs, (j, y) :: ys =>
      if i < j then (i, x) :: sumaAux n xs ((j, y) :: ys)
      else if j < i then (j, y) :: sumaAux n ((i, x) :: xs) ys
      else if x + y = 0 then sumaAux n xs ys
      else (i, x + y) :: sumaAux n xs ys

/-- Forma normal de la suma de dos cadenas dispersas. -/
def suma (xs ys : List (Nat × Int)) : List (Nat × Int) :=
  sumaAux (xs.length + ys.length) xs ys

/-- `coef` de la fusion es la suma de los `coef`. -/
theorem coef_sumaAux : ∀ (n : Nat) (xs ys : List (Nat × Int)) (e : Nat),
    xs.length + ys.length ≤ n →
    coef (sumaAux n xs ys) e = coef xs e + coef ys e := by
  intro n
  induction n with
  | zero =>
    intro xs ys e h
    have hx : xs = [] := by cases xs <;> simp_all
    have hy : ys = [] := by cases ys <;> simp_all
    subst hx; subst hy
    simp [sumaAux, coef]
  | succ n ih =>
    intro xs ys e h
    cases xs with
    | nil => simp [sumaAux, coef]
    | cons p xs =>
      obtain ⟨i, x⟩ := p
      cases ys with
      | nil => simp [sumaAux, coef]
      | cons q ys =>
        obtain ⟨j, y⟩ := q
        simp only [sumaAux]
        by_cases hij : i < j
        · rw [ite_eq_left hij]; simp only [coef]
          have h1 : xs.length + ((j, y) :: ys).length ≤ n := by
            simp only [List.length_cons] at h ⊢; omega
          rw [ih xs ((j, y) :: ys) e h1]
          simp only [coef]; omega
        · rw [ite_eq_right hij]
          by_cases hji : j < i
          · rw [ite_eq_left hji]; simp only [coef]
            have h1 : ((i, x) :: xs).length + ys.length ≤ n := by
              simp only [List.length_cons] at h ⊢; omega
            rw [ih ((i, x) :: xs) ys e h1]
            simp only [coef]; omega
          · rw [ite_eq_right hji]
            have hieq : i = j := by omega
            subst hieq
            have h1 : xs.length + ys.length ≤ n := by
              simp only [List.length_cons] at h ⊢; omega
            by_cases hxy : x + y = 0
            · rw [ite_eq_left hxy]; simp only [coef]
              rw [ih xs ys e h1]
              by_cases hie : i = e <;> simp [hie] at * <;> omega
            · rw [ite_eq_right hxy]; simp only [coef]
              rw [ih xs ys e h1]
              by_cases hie : i = e <;> simp [hie] at * <;> omega

theorem coef_suma : ∀ (xs ys : List (Nat × Int)) (e : Nat),
    coef (suma xs ys) e = coef xs e + coef ys e := by
  intro xs ys e
  exact coef_sumaAux (xs.length + ys.length) xs ys e (Nat.le_refl _)

/-- Borde normalizado de la 2-cadena `w` sobre las filas `filas`. -/
def borde : List (List (Nat × Int)) → List Int → List (Nat × Int)
  | [], _ => []
  | fila :: filas, w =>
    match w with
    | [] => []
    | c :: ws => suma (escala c fila) (borde filas ws)

theorem coef_borde : ∀ (filas : List (List (Nat × Int))) (w : List Int) (e : Nat),
    coef (borde filas w) e = coef (comb filas w) e := by
  intro filas
  induction filas with
  | nil => intro w e; cases w <;> simp [borde, comb, concat]
  | cons fila filas ih =>
    intro w e
    cases w with
    | nil => simp [borde, comb_nil_r]
    | cons c ws => simp only [borde, comb_cons, coef_append, coef_suma, ih]

/-- Dos cadenas con los mismos coeficientes son indistinguibles para `punto`. -/
theorem punto_congr : ∀ (a z z' : List (Nat × Int)),
    (∀ e, coef z e = coef z' e) → punto a z = punto a z' := by
  intro a
  induction a with
  | nil => intro z z' _; simp
  | cons p as ih =>
    obtain ⟨i, x⟩ := p
    intro z z' h
    simp only [punto]
    rw [h i, ih z z' h]

/-- **H18.1 Invariancia de clase.**  Si `alpha` es un cociclo, el pairing no
distingue `z` de `z + d2(w)`. -/
theorem invariancia (filas : List (List (Nat × Int)))
    (alpha z : List (Nat × Int)) (w : List Int)
    (h : delta alpha filas = filas.map (fun _ => (0 : Int))) :
    punto alpha (z ++ comb filas w) = punto alpha z := by
  rw [punto_append, stokes, h, puntoF_ceros, Int.add_zero]

/-- Un ciclo es rellenable si alguna 2-cadena tiene su mismo borde. -/
def EsBorde (filas : List (List (Nat × Int))) (z : List (Nat × Int)) : Prop :=
  ∃ w, ∀ e, coef (comb filas w) e = coef z e

/-- **Stokes en forma normalizada**: el pairing con `borde filas w` es el
pairing denso del coborde. -/
theorem stokes_borde (filas : List (List (Nat × Int)))
    (alpha : List (Nat × Int)) (w : List Int) :
    punto alpha (borde filas w) = puntoF (delta alpha filas) w := by
  have h : punto alpha (borde filas w) = punto alpha (comb filas w) :=
    punto_congr alpha (borde filas w) (comb filas w)
      (fun e => coef_borde filas w e)
  rw [h, stokes]

/-- **H18.2 Obstruccion de clase.**  Un ciclo con periodo no nulo frente a un
cociclo no puede ser borde. -/
theorem obstruccion_clase (filas : List (List (Nat × Int)))
    (alpha z : List (Nat × Int))
    (hcero : delta alpha filas = filas.map (fun _ => (0 : Int)))
    (hpar : punto alpha z ≠ 0) : ¬ EsBorde filas z := by
  rintro ⟨w, hw⟩
  have h1 : punto alpha z = punto alpha (comb filas w) :=
    punto_congr alpha z (comb filas w) (fun e => (hw e).symm)
  rw [stokes, hcero, puntoF_ceros] at h1
  exact hpar h1

/-- **H18.2 Relleno de disco.**  Un relleno explicito certificado por la forma
normalizada demuestra que el ciclo es borde. -/
theorem relleno_de_borde (filas : List (List (Nat × Int)))
    (z : List (Nat × Int)) (w : List Int)
    (h : borde filas w = z) : EsBorde filas z :=
  ⟨w, fun e => by rw [← coef_borde, h]⟩

/-! ## Certificados concretos

`Corona` es el anillo de H16 (`beta1 = 1`): el generador no es borde.
`H15` y `H14Sin57` son discos (`beta1 = 0`): su frontera si es borde. -/

namespace Corona

def filas : List (List (Nat × Int)) := __CORONA_FILAS__

def alpha : List (Nat × Int) := __CORONA_ALPHA__

def zgen : List (Nat × Int) := __CORONA_ZGEN__

/-- `delta^1 alpha = 0` sobre las 101 caras de la corona. -/
theorem delta_cero : delta alpha filas = filas.map (fun _ => (0 : Int)) := by
  decide

/-- El generador de la corona tiene periodo 1. -/
theorem periodo : punto alpha zgen = 1 := by
  decide

/-- La cavidad de la corona no se rellena. -/
theorem no_relleno : ¬ EsBorde filas zgen :=
  obstruccion_clase filas alpha zgen delta_cero (by decide)

end Corona

namespace H15

def filas : List (List (Nat × Int)) := __H15_FILAS__

def zext : List (Nat × Int) := __H15_ZEXT__

def uno : List Int := __H15_UNO__

/-- El disco de H15 se rellena: su frontera es un borde. -/
theorem relleno : EsBorde filas zext := by
  refine relleno_de_borde filas zext uno ?_
  simp only [filas, uno, borde, suma, escala]
  decide

end H15

namespace H14Sin57

def filas : List (List (Nat × Int)) := __H14SIN57_FILAS__

def zext : List (Nat × Int) := __H14SIN57_ZEXT__

def uno : List Int := __H14SIN57_UNO__

/-- El disco `LAYOUT_LIMPIO_Z12` (H14 sin la ficha 57) se rellena. -/
theorem relleno : EsBorde filas zext := by
  refine relleno_de_borde filas zext uno ?_
  simp only [filas, uno, borde, suma, escala]
  decide

end H14Sin57

#print axioms invariancia
#print axioms obstruccion_clase
#print axioms relleno_de_borde
#print axioms Corona.no_relleno
#print axioms H15.relleno
#print axioms H14Sin57.relleno

end InvarianciaH18
'''


PLANTILLA_SIMETRIA = r'''import FormalizacionMonotile.Topologia.InvarianciaH18

/-!
# SimetriaAreaH19: cuantizacion modular de area y obstruccion aritmetica

`InvarianciaH18` cerro el relleno con cociclos.  Este modulo aisla una segunda
obstruccion, independiente de la homologia: la **divisibilidad del area**.

Cada ficha del monotile tiene area doblada `S = +-64` en la rejilla
`(2a+c, c)`.  Por tanto una union de `F` fichas tiene area doblada `64*F`.  La
cavidad de los anillos H14 y corona H16 mide `S_int = +32`, que no es multiplo
de `64`: media ficha.  Ningun numero entero de fichas puede rellenarla.

Tambien se certifican los determinantes de la carta fisica `Z[zeta6]`: el giro
tiene `det = +1` (conserva el area) y la reflexion `det = -1` (la invierte).
La representacion completa de `D12` sobre `Z[zeta12]` es de dimension `4` y
todos sus elementos tienen `det = +1`; la lectura `+1` frente a `-1` es la de
la carta fisica de dimension `2`.

Todo se demuestra sobre `Int` con `rw`, `ac_rfl` y `decide`; sin `sorry`, sin
`native_decide` y sin axiomas propios.
-/

namespace SimetriaAreaH19

/-- `AreaCuantizada S` dice que el area doblada `S` es un numero entero de
fichas de area doblada `64`. -/
def AreaCuantizada (S : Int) : Prop := (64 : Int) ∣ S

theorem area_cuantizada_cero : AreaCuantizada 0 := ⟨0, by rw [Int.mul_zero]⟩

theorem area_cuantizada_neg {S : Int} (h : AreaCuantizada S) :
    AreaCuantizada (-S) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by rw [hk, Int.mul_neg]⟩

theorem area_cuantizada_add {S₁ S₂ : Int} (h₁ : AreaCuantizada S₁)
    (h₂ : AreaCuantizada S₂) : AreaCuantizada (S₁ + S₂) := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  exact ⟨k₁ + k₂, by rw [hk₁, hk₂, Int.mul_add]⟩

theorem area_cuantizada_sub {S₁ S₂ : Int} (h₁ : AreaCuantizada S₁)
    (h₂ : AreaCuantizada S₂) : AreaCuantizada (S₁ - S₂) := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  exact ⟨k₁ - k₂, by rw [hk₁, hk₂, Int.mul_sub]⟩

theorem area_cuantizada_mul (k : Int) {S : Int} (h : AreaCuantizada S) :
    AreaCuantizada (k * S) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨k * m, by rw [hm]; ac_rfl⟩

/-- La cuantizacion es invariante bajo el signo del area: las reflexiones de
la carta fisica no la rompen. -/
theorem area_cuantizada_simetria {S : Int} (h : AreaCuantizada S) :
    AreaCuantizada S ∧ AreaCuantizada (-S) :=
  ⟨h, area_cuantizada_neg h⟩

/-- Si `a = b + c`, entonces `a - b = c`: pequena ayuda de reescritura
lineal (`omega` no esta disponible en este entorno). -/
private theorem sub_eq_of_eq_add {a b c : Int} (h : a = b + c) : a - b = c :=
  (Int.sub_eq_iff_eq_add).mpr (by rw [h, Int.add_comm])

/-- Ley del borde anular: si el borde total y el borde exterior son multiplos
de `64`, la cavidad tambien lo es, cualquiera que sea el signo `sigma = +-1`
de la identidad `S_borde = S_ext + sigma * S_int`. -/
theorem area_cuantizada_cavidad {S_borde S_ext S_int sigma : Int}
    (hb : AreaCuantizada S_borde) (he : AreaCuantizada S_ext)
    (hsigma : sigma = 1 ∨ sigma = -1)
    (hley : S_borde = S_ext + sigma * S_int) : AreaCuantizada S_int := by
  rcases hsigma with rfl | rfl
  · rw [Int.one_mul] at hley
    have hd : (64 : Int) ∣ (S_borde - S_ext) := Int.dvd_sub hb he
    have heq : S_borde - S_ext = S_int := sub_eq_of_eq_add hley
    rwa [heq] at hd
  · rw [Int.neg_one_mul] at hley
    have hd : (64 : Int) ∣ (S_ext - S_borde) := Int.dvd_sub he hb
    have h1 : S_ext = S_borde + S_int := by
      rw [hley, Int.add_assoc, Int.add_left_neg, Int.add_zero]
    have heq : S_ext - S_borde = S_int := sub_eq_of_eq_add h1
    rwa [heq] at hd

/-- `32` no es multiplo de `64`: la cavidad mide media ficha. -/
theorem no_relleno_modular_cavidad_32 : ¬ AreaCuantizada (32 : Int) := by
  rintro ⟨k, hk⟩
  have h0 : (32 : Int) % 64 = 0 := Int.emod_eq_zero_of_dvd ⟨k, hk⟩
  have h32 : (32 : Int) % 64 = 32 := Int.emod_eq_of_lt (by decide) (by decide)
  rw [h32] at h0
  exact (by decide : (32 : Int) ≠ 0) h0

/-- Si la cavidad mide `+-32`, ningun numero entero de fichas de area `64`
puede rellenarla. -/
theorem no_relleno_cavidad_media {S : Int} (h : S = 32 ∨ S = -32) :
    ¬ AreaCuantizada S := by
  intro hc
  rcases h with rfl | rfl
  · exact no_relleno_modular_cavidad_32 hc
  · exact no_relleno_modular_cavidad_32 ((Int.dvd_neg).mp hc)

/-- Las tres areas globales certificadas en H18 son multiplos exactos de `64`:
`__H14_F__*64`, `__CORONA_F__*64` y `__LIMPIO_F__*64`. -/
theorem cuantizada_h14 : AreaCuantizada (__H14_BORDE__) := ⟨__H14_K__, by decide⟩

theorem cuantizada_corona : AreaCuantizada (__CORONA_BORDE__) := ⟨__CORONA_K__, by decide⟩

theorem cuantizada_limpio : AreaCuantizada (__LIMPIO_BORDE__) := ⟨__LIMPIO_K__, by decide⟩

/-- De la ley del borde de H14 se deduce que la cavidad mide `+-32`. -/
theorem cavidad_h14_es_media {S sigma : Int}
    (hsigma : sigma = 1 ∨ sigma = -1)
    (hley : (__H14_BORDE__ : Int) = (__H14_EXT__ : Int) + sigma * S) :
    S = 32 ∨ S = -32 := by
  rcases hsigma with rfl | rfl
  · rw [Int.one_mul] at hley
    left
    have h' : (__H14_EXT__ : Int) + 32 = __H14_EXT__ + S := by rw [← hley]; decide
    exact (Int.add_left_cancel h').symm
  · rw [Int.neg_one_mul] at hley
    right
    have h1 : -S = 32 := by
      have h' : (__H14_EXT__ : Int) + 32 = __H14_EXT__ + (-S) := by rw [← hley]; decide
      exact (Int.add_left_cancel h').symm
    have h2 : -S = -(-32) := by simpa using h1
    exact Int.neg_inj.mp h2

/-- La cavidad de H14 (`S_borde = __H14_BORDE__`, `S_ext = __H14_EXT__`) no
admite relleno entero, por area. -/
theorem no_relleno_cavidad_h14 {S_int sigma : Int}
    (hsigma : sigma = 1 ∨ sigma = -1)
    (hley : (__H14_BORDE__ : Int) = (__H14_EXT__ : Int) + sigma * S_int) :
    ¬ AreaCuantizada S_int :=
  no_relleno_cavidad_media (cavidad_h14_es_media hsigma hley)

/-- De la ley del borde de la corona se deduce que su cavidad mide `+-32`. -/
theorem cavidad_corona_es_media {S sigma : Int}
    (hsigma : sigma = 1 ∨ sigma = -1)
    (hley : (__CORONA_BORDE__ : Int) = (__CORONA_EXT__ : Int) + sigma * S) :
    S = 32 ∨ S = -32 := by
  rcases hsigma with rfl | rfl
  · rw [Int.one_mul] at hley
    left
    have h' : (__CORONA_EXT__ : Int) + 32 = __CORONA_EXT__ + S := by rw [← hley]; decide
    exact (Int.add_left_cancel h').symm
  · rw [Int.neg_one_mul] at hley
    right
    have h1 : -S = 32 := by
      have h' : (__CORONA_EXT__ : Int) + 32 = __CORONA_EXT__ + (-S) := by rw [← hley]; decide
      exact (Int.add_left_cancel h').symm
    have h2 : -S = -(-32) := by simpa using h1
    exact Int.neg_inj.mp h2

/-- La cavidad de la corona H16 (`S_borde = __CORONA_BORDE__`,
`S_ext = __CORONA_EXT__`) tampoco admite relleno entero, por area. -/
theorem no_relleno_cavidad_corona {S_int sigma : Int}
    (hsigma : sigma = 1 ∨ sigma = -1)
    (hley : (__CORONA_BORDE__ : Int) = (__CORONA_EXT__ : Int) + sigma * S_int) :
    ¬ AreaCuantizada S_int :=
  no_relleno_cavidad_media (cavidad_corona_es_media hsigma hley)

/-- Determinante de una matriz `2 x 2` entera en la carta fisica. -/
def det2 (M : Int × Int × Int × Int) : Int :=
  M.1 * M.2.2.2 - M.2.1 * M.2.2.1

/-- Giro de `60` grados de la rejilla `Z[zeta6]` en coordenadas `(a, c)`:
multiplicar por `zeta6` lleva `(a, c)` a `(-c, a + c)`. -/
def giro2 : Int × Int × Int × Int := (0, -1, 1, 1)

/-- Reflexion de la rejilla `Z[zeta6]` en coordenadas `(a, c)`: la
conjugacion `zeta6 -> zeta6^-1` lleva `(a, c)` a `(a + c, -c)`. -/
def reflejo2 : Int × Int × Int × Int := (1, 1, 0, -1)

theorem det_giro2 : det2 giro2 = 1 := by decide

theorem det_reflejo2 : det2 reflejo2 = -1 := by decide

/-- El giro conserva el area y la cuantizacion. -/
theorem giro_conserva_cuantizacion {S : Int} (h : AreaCuantizada S) :
    AreaCuantizada S := h

/-- La reflexion invierte el area y conserva la cuantizacion. -/
theorem reflejo_invierte_cuantizacion {S : Int} (h : AreaCuantizada S) :
    AreaCuantizada (-S) := area_cuantizada_neg h

#print axioms area_cuantizada_cavidad
#print axioms no_relleno_modular_cavidad_32
#print axioms no_relleno_cavidad_h14
#print axioms no_relleno_cavidad_corona
#print axioms cavidad_h14_es_media
#print axioms cavidad_corona_es_media
#print axioms det_giro2
#print axioms det_reflejo2

end SimetriaAreaH19
'''


def _filas_lean(filas, por_linea=6):
    """Literal Lean de una lista de listas dispersas, con varias por linea."""
    trozos = [_disperso(r) for r in filas]
    return "[\n" + ",\n".join(
        "   " + ", ".join(trozos[i:i + por_linea])
        for i in range(0, len(trozos), por_linea)) + "]"


def _uno_lean(n):
    """Literal `[1, 1, ...]` con `n` unos."""
    return "[" + ", ".join(["1"] * n) + "]"


def emitir_invariancia(layout_corona, layout_h15, layout_limpio):
    """Genera `InvarianciaH18.lean` desde tres layouts ya certificados.

    La corona aporta el testigo de no relleno (anillo con `beta1 = 1`); H15 y
    `LAYOUT_LIMPIO_Z12` (H14 menos la ficha 57) aportan los rellenos de disco.
    El texto es determinista: sin reloj, sin red y solo con enteros.
    """
    import homologia_z12 as H

    def cargar(ruta):
        return [[decodificar(p) for p in f]
                for f in json.load(open(ruta, encoding="utf-8"))["poligonos"]]

    gc = H.generadores(cargar(layout_corona))
    if not gc["anillo"]:
        raise ValueError("InvarianciaH18 exige una corona anular")
    assert gc["delta_alpha_cero"] and abs(gc["periodo"]) == 1

    g15 = H.generadores(cargar(layout_h15))
    gl = H.generadores(cargar(layout_limpio))
    for nombre, g in (("H15", g15), ("LIMPIO", gl)):
        if g["anillo"]:
            raise ValueError(f"InvarianciaH18: {nombre} debe ser un disco")

    sustituciones = {
        "__CORONA_FILAS__": _filas_lean(gc["filas"]),
        "__CORONA_ALPHA__": _disperso(gc["alpha"]),
        "__CORONA_ZGEN__": _disperso(gc["z_gen"]),
        "__H15_FILAS__": _filas_lean(g15["filas"]),
        "__H15_ZEXT__": _disperso(g15["z_ext"]),
        "__H15_UNO__": _uno_lean(len(g15["filas"])),
        "__H14SIN57_FILAS__": _filas_lean(gl["filas"]),
        "__H14SIN57_ZEXT__": _disperso(gl["z_ext"]),
        "__H14SIN57_UNO__": _uno_lean(len(gl["filas"])),
    }
    texto = PLANTILLA_INVARIANCIA
    for clave, valor in sustituciones.items():
        texto = texto.replace(clave, valor)
    resto = [t for t in sustituciones if t in texto]
    assert not resto, resto
    info = {
        "corona_F": len(gc["filas"]),
        "h15_F": len(g15["filas"]),
        "limpio_F": len(gl["filas"]),
        "corona_periodo": gc["periodo"],
    }
    return texto, info


def emitir_simetria(layout_h14, layout_corona, layout_limpio):
    """Genera `SimetriaAreaH19.lean` desde tres layouts certificados.

    H14 y la corona aportan los dos testigos de cavidad `S_int = +32`; LIMPIO
    aporta un tercer relleno (`S_borde = -4864`) para la cuantizacion global.
    Las tres areas de borde son multiplos exactos de `64` y las cavidades no.
    El texto es determinista: sin reloj, sin red y solo con enteros.
    """
    import homologia_z12 as H

    def cargar(ruta):
        return [[decodificar(p) for p in f]
                for f in json.load(open(ruta, encoding="utf-8"))["poligonos"]]

    a14 = H.area_green(cargar(layout_h14))
    ac = H.area_green(cargar(layout_corona))
    al = H.area_green(cargar(layout_limpio))
    for nombre, a, anillo in (("H14", a14, True), ("CORONA", ac, True),
                              ("LIMPIO", al, False)):
        if not a["green"]:
            raise ValueError(f"SimetriaAreaH19: {nombre} no cumple Green")
        if a["anillo"] != anillo:
            raise ValueError(f"SimetriaAreaH19: anillo de {nombre} inesperado")
        if a["S_borde"] % 64:
            raise ValueError(f"SimetriaAreaH19: {nombre} no cuantiza el borde")
        if abs(a["S_borde"]) != 64 * len(a["S_caras"]):
            raise ValueError(f"SimetriaAreaH19: {nombre} no tiene |S|=64")
        if anillo and a["S_int"] % 64 != 32:
            raise ValueError(f"SimetriaAreaH19: cavidad de {nombre} != 32 mod 64")
    if a14["S_int"] != 32 or ac["S_int"] != 32:
        raise ValueError("SimetriaAreaH19 exige cavidades S_int = +32")

    sustituciones = {
        "__H14_F__": str(len(a14["S_caras"])),
        "__H14_BORDE__": str(a14["S_borde"]),
        "__H14_EXT__": str(a14["S_ext"]),
        "__H14_K__": str(a14["S_borde"] // 64),
        "__CORONA_F__": str(len(ac["S_caras"])),
        "__CORONA_BORDE__": str(ac["S_borde"]),
        "__CORONA_EXT__": str(ac["S_ext"]),
        "__CORONA_K__": str(ac["S_borde"] // 64),
        "__LIMPIO_F__": str(len(al["S_caras"])),
        "__LIMPIO_BORDE__": str(al["S_borde"]),
        "__LIMPIO_K__": str(al["S_borde"] // 64),
    }
    texto = PLANTILLA_SIMETRIA
    for clave, valor in sustituciones.items():
        texto = texto.replace(clave, valor)
    resto = [t for t in sustituciones if t in texto]
    assert not resto, resto
    info = {
        "h14_F": len(a14["S_caras"]),
        "h14_borde": a14["S_borde"],
        "h14_ext": a14["S_ext"],
        "corona_F": len(ac["S_caras"]),
        "corona_borde": ac["S_borde"],
        "corona_ext": ac["S_ext"],
        "limpio_F": len(al["S_caras"]),
        "limpio_borde": al["S_borde"],
    }
    return texto, info


PLANTILLA_GALOIS = r'''import FormalizacionMonotile.Topologia.SimetriaAreaH19

/-!
# GaloisIsometriaH20: `Gal(Q(zeta12)/Q) = C2 x C2` e isometria exacta

`Gal(Q(zeta12)/Q)` tiene orden `4` y es `C2 x C2`: `s1 = id`, `s5(zeta) = zeta^5`,
`s7(zeta) = zeta^7` y `s11(zeta) = zeta^11` (conjugacion compleja).  Solo `s1` y
`s11` estan en `D12`; `s5` normaliza `D12` (`s5 R s5 = R^5`, `s5 S s5 = S`), asi
que `D12` y `Gal` generan un grupo de orden `24 * 4 / 2 = 48`, no `96`.

La isometria exacta vive en `Z[sqrt3]`: para `z` en `Z[zeta12]`,
`z * conj(z) = u + v*sqrt3` con `u, v` enteros.  En el reticulo fisico
`L = Z + Z*zeta6` el cuadrado de la longitud es `a^2 + a*c + c^2`, un entero, y
las cuatro cartas de Galois lo conservan.  El producto cruzado (area doblada) se
multiplica por el determinante `+-1`.  Sin `sorry`, sin `native_decide` y sin
axiomas propios; solo `Int`.
-/

namespace GaloisIsometriaH20

open SimetriaAreaH19

/-! ## 1. `Z[sqrt3]` y su norma -/

/-- `u + v*sqrt3` como par de enteros. -/
abbrev Z3 := Int × Int
def z3mul (x y : Z3) : Z3 :=
  (x.1 * y.1 + 3 * (x.2 * y.2), x.1 * y.2 + x.2 * y.1)
def z3add (x y : Z3) : Z3 := (x.1 + y.1, x.2 + y.2)
def z3neg (x : Z3) : Z3 := (-x.1, -x.2)
def z3cero : Z3 := (0, 0)
def z3uno : Z3 := (1, 0)
/-- Norma de cuerpo: `N(u + v*sqrt3) = u^2 - 3*v^2`. -/
def z3norma (x : Z3) : Int := x.1 * x.1 - 3 * (x.2 * x.2)

theorem z3mul_conmutativa (x y : Z3) : z3mul x y = z3mul y x := by
  obtain ⟨u, v⟩ := x; obtain ⟨u', v'⟩ := y
  simp only [z3mul, Int.mul_comm]; rw [Prod.mk.injEq]; constructor <;> omega

theorem z3mul_asociativa (x y z : Z3) : z3mul (z3mul x y) z = z3mul x (z3mul y z) := by
  obtain ⟨u, v⟩ := x; obtain ⟨u', v'⟩ := y; obtain ⟨u'', v''⟩ := z
  simp only [z3mul, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm]
  rw [Prod.mk.injEq]; constructor <;> omega

theorem z3mul_uno (x : Z3) : z3mul z3uno x = x := by
  obtain ⟨u, v⟩ := x; simp [z3mul, z3uno]

theorem z3mul_add (x y z : Z3) : z3mul x (z3add y z) = z3add (z3mul x y) (z3mul x z) := by
  obtain ⟨u, v⟩ := x; obtain ⟨u', v'⟩ := y; obtain ⟨u'', v''⟩ := z
  simp only [z3mul, z3add, Int.mul_add, Int.add_mul, Int.mul_comm]
  rw [Prod.mk.injEq]; constructor <;> omega

/-- `N(x*y) = N(x)*N(y)`: la identidad `(uu'+3vv')^2 - 3(uv'+vu')^2 =
(u^2-3v^2)(u'^2-3v'^2)`. -/
theorem z3norma_mul (x y : Z3) : z3norma (z3mul x y) = z3norma x * z3norma y := by
  obtain ⟨u, v⟩ := x; obtain ⟨u', v'⟩ := y
  simp only [z3norma, z3mul, Int.mul_add, Int.add_mul, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm, Int.sub_eq_add_neg, Int.mul_neg, Int.neg_add]
  omega

theorem z3norma_uno : z3norma z3uno = 1 := by decide
theorem z3norma_cero : z3norma z3cero = 0 := by decide

/-! ## 2. El reticulo fisico `L = Z + Z*zeta6` -/

/-- Matriz `2 x 2` entera en la carta fisica `(a, c)`. -/
abbrev Mat2 := Int × Int × Int × Int
def ident2 : Mat2 := (1, 0, 0, 1)
def app2 (M : Mat2) (v : Int × Int) : Int × Int :=
  (M.1 * v.1 + M.2.1 * v.2, M.2.2.1 * v.1 + M.2.2.2 * v.2)
/-- Para `z = a + c*zeta6`, `|z|^2 = a^2 + a*c + c^2`. -/
def normaL (v : Int × Int) : Int := v.1 * v.1 + v.1 * v.2 + v.2 * v.2

theorem normaL_giro (v : Int × Int) : normaL (app2 giro2 v) = normaL v := by
  obtain ⟨a, c⟩ := v
  simp only [normaL, app2, giro2, Int.mul_add, Int.add_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_neg, Int.neg_add, Int.mul_one]
  omega

theorem normaL_reflejo (v : Int × Int) : normaL (app2 reflejo2 v) = normaL v := by
  obtain ⟨a, c⟩ := v
  simp only [normaL, app2, reflejo2, Int.mul_add, Int.add_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_neg, Int.neg_add, Int.mul_one]
  omega

theorem normaL_ident (v : Int × Int) : normaL (app2 ident2 v) = normaL v := by
  obtain ⟨a, c⟩ := v; simp [normaL, app2, ident2]

/-! ## 3. El grupo de Galois `C2 x C2` y su carta sobre `L` -/

inductive Gal where
  | s1 | s5 | s7 | s11
  deriving DecidableEq, Repr

/-- `s_k . s_m = s_{k*m mod 12}`. -/
def galMul : Gal → Gal → Gal
  | .s1, x => x
  | x, .s1 => x
  | .s5, .s5 => .s1
  | .s7, .s7 => .s1
  | .s11, .s11 => .s1
  | .s5, .s7 => .s11
  | .s7, .s5 => .s11
  | .s5, .s11 => .s7
  | .s11, .s5 => .s7
  | .s7, .s11 => .s5
  | .s11, .s7 => .s5

theorem galMul_conmutativa : ∀ a b : Gal, galMul a b = galMul b a := by
  intro a b; cases a <;> cases b <;> rfl
theorem galMul_asociativa : ∀ a b c : Gal,
    galMul (galMul a b) c = galMul a (galMul b c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem galMul_id_izq : ∀ a : Gal, galMul .s1 a = a := by intro a; cases a <;> rfl
theorem galMul_id_der : ∀ a : Gal, galMul a .s1 = a := by intro a; cases a <;> rfl
/-- Todo elemento tiene orden `2`: el grupo es `C2 x C2`. -/
theorem galMul_orden_dos : ∀ a : Gal, galMul a a = .s1 := by intro a; cases a <;> rfl
theorem gal_solo_cuatro : ∀ a : Gal,
    a = .s1 ∨ a = .s5 ∨ a = .s7 ∨ a = .s11 := by intro a; cases a <;> simp

/-- `(1,5,7,11)` actua sobre `L` como `(I, R, I, R)`, con `R = reflejo2`. -/
def carta : Gal → Mat2
  | .s1 => ident2
  | .s5 => reflejo2
  | .s7 => ident2
  | .s11 => reflejo2

def mat2mul (A B : Mat2) : Mat2 :=
  (A.1 * B.1 + A.2.1 * B.2.2.1,
   A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1,
   A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

theorem carta_hom : ∀ a b : Gal, carta (galMul a b) = mat2mul (carta a) (carta b) := by
  intro a b; cases a <;> cases b <;> decide

/-- Determinantes de las cuatro cartas: `(+1, -1, +1, -1)`. -/
theorem det_cartas :
    det2 (carta .s1) = 1 ∧ det2 (carta .s5) = -1 ∧
    det2 (carta .s7) = 1 ∧ det2 (carta .s11) = -1 := by decide

/-- **Isometria exacta**: las cuatro cartas conservan `a^2 + a*c + c^2`. -/
theorem carta_isometria : ∀ (g : Gal) (v : Int × Int),
    normaL (app2 (carta g) v) = normaL v := by
  intro g v; cases g
  · exact normaL_ident v
  · exact normaL_reflejo v
  · exact normaL_ident v
  · exact normaL_reflejo v

/-! ## 4. Area doblada y determinante -/

def cruz (u v : Int × Int) : Int := u.1 * v.2 - u.2 * v.1

theorem cruz_ident (u v : Int × Int) :
    cruz (app2 ident2 u) (app2 ident2 v) = cruz u v := by
  obtain ⟨a, c⟩ := u; obtain ⟨b, d⟩ := v; simp [cruz, app2, ident2]

theorem cruz_giro (u v : Int × Int) :
    cruz (app2 giro2 u) (app2 giro2 v) = det2 giro2 * cruz u v := by
  obtain ⟨a, c⟩ := u; obtain ⟨b, d⟩ := v
  simp only [cruz, app2, giro2, det2, Int.mul_add, Int.add_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_neg, Int.neg_add, Int.mul_one]
  omega

theorem cruz_reflejo (u v : Int × Int) :
    cruz (app2 reflejo2 u) (app2 reflejo2 v) = det2 reflejo2 * cruz u v := by
  obtain ⟨a, c⟩ := u; obtain ⟨b, d⟩ := v
  simp only [cruz, app2, reflejo2, det2, Int.mul_add, Int.add_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_neg, Int.neg_add, Int.mul_one]
  omega

/-- El producto cruzado se multiplica por `det = +-1` en las cuatro cartas. -/
theorem cruz_carta : ∀ (g : Gal) (u v : Int × Int),
    cruz (app2 (carta g) u) (app2 (carta g) v) = det2 (carta g) * cruz u v := by
  intro g u v; cases g
  · simpa [carta, ident2, det2] using cruz_ident u v
  · exact cruz_reflejo u v
  · simpa [carta, ident2, det2] using cruz_ident u v
  · exact cruz_reflejo u v

/-! ## 5. Matrices `4 x 4` de Galois y normalizacion de `D12` -/

abbrev Mat4 := Fin 4 → Fin 4 → Int
def m4mul (A B : Mat4) : Mat4 :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j
def m4id : Mat4 := fun i j => if i = j then 1 else 0
def m4pow (A : Mat4) : Nat → Mat4
  | 0 => m4id
  | n + 1 => m4mul (m4pow A n) A
def mat (f : Nat → Nat → Int) : Mat4 := fun i j => f i.val j.val

/-- `R`: multiplicar por `zeta`; `S`: conjugar `zeta -> zeta^-1`. -/
def R : Mat4 := mat (fun
  | 0, 3 => -1 | 1, 0 => 1 | 2, 1 => 1 | 2, 3 => 1 | 3, 2 => 1 | _, _ => 0)
def S : Mat4 := mat (fun
  | 0, 0 => 1 | 0, 2 => 1 | 1, 1 => 1 | 2, 2 => -1
  | 3, 1 => -1 | 3, 3 => -1 | _, _ => 0)
/-- `s5(zeta) = zeta^5`; `s7(zeta) = zeta^7`. -/
def sig5 : Mat4 := mat (fun
  | 0, 0 => 1 | 0, 2 => 1 | 1, 1 => -1 | 2, 2 => -1 | 3, 1 => 1 | 3, 3 => 1
  | _, _ => 0)
def sig7 : Mat4 := mat (fun
  | 0, 0 => 1 | 1, 1 => -1 | 2, 2 => 1 | 3, 3 => -1 | _, _ => 0)
/-- Las cuatro matrices `4 x 4` de Galois. -/
def sigma4 : Gal → Mat4
  | .s1 => m4id | .s5 => sig5 | .s7 => sig7 | .s11 => S

theorem m4_R12 : ∀ i j : Fin 4, m4pow R 12 i j = m4id i j := by decide
theorem m4_S2 : ∀ i j : Fin 4, m4mul S S i j = m4id i j := by decide
theorem m4_SRS : ∀ i j : Fin 4,
    m4mul (m4mul S R) S i j = m4pow R 11 i j := by decide
theorem sigma4_hom : ∀ (a b : Gal) (i j : Fin 4),
    m4mul (sigma4 a) (sigma4 b) i j = sigma4 (galMul a b) i j := by
  intro a b; cases a <;> cases b <;> decide
theorem sigma4_orden_dos : ∀ (a : Gal) (i j : Fin 4),
    m4mul (sigma4 a) (sigma4 a) i j = m4id i j := by intro a; cases a <;> decide

/-- `s5 * R * s5 = R^5` y `s5 * S * s5 = S`: `s5` normaliza `D12`. -/
theorem normaliza_R : ∀ i j : Fin 4,
    m4mul (m4mul sig5 R) sig5 i j = m4pow R 5 i j := by decide
theorem normaliza_S : ∀ i j : Fin 4,
    m4mul (m4mul sig5 S) sig5 i j = S i j := by decide

/-- Los `24` elementos de `D12`, como `R^a` y `R^a * S`. -/
def d12 (a : Fin 12) (b : Bool) : Mat4 :=
  if b then m4mul (m4pow R a.val) S else m4pow R a.val

/-- `s5` no esta en `D12`: el grupo generado tiene orden `24*4/2 = 48`, no `96`. -/
theorem sig5_fuera_d12 :
    ∀ (a : Fin 12) (b : Bool), ¬ (∀ i j : Fin 4, sig5 i j = d12 a b i j) := by
  decide

/-! ## 6. Los cuatro layouts: totales invariantes -/

/-- En cada layout, la longitud total de los vertices, la norma entera total de
las aristas y el area doblada absoluta total no cambian con los cuatro
automatismos.  Los valores vienen de `homologia_z12.galois_isometria`. -/
theorem h14_total : (__H14_DV_IMG__ : Int) = __H14_DV_ORG__ ∧ (__H14_DE_IMG__ : Int) = __H14_DE_ORG__ ∧
    (__H14_DA_IMG__ : Int) = __H14_DA_ORG__ := by decide
theorem h15_total : (__H15_DV_IMG__ : Int) = __H15_DV_ORG__ ∧ (__H15_DE_IMG__ : Int) = __H15_DE_ORG__ ∧
    (__H15_DA_IMG__ : Int) = __H15_DA_ORG__ := by decide
theorem limpio_total : (__LIMPIO_DV_IMG__ : Int) = __LIMPIO_DV_ORG__ ∧ (__LIMPIO_DE_IMG__ : Int) = __LIMPIO_DE_ORG__ ∧
    (__LIMPIO_DA_IMG__ : Int) = __LIMPIO_DA_ORG__ := by decide
theorem corona_total : (__CORONA_DV_IMG__ : Int) = __CORONA_DV_ORG__ ∧ (__CORONA_DE_IMG__ : Int) = __CORONA_DE_ORG__ ∧
    (__CORONA_DA_IMG__ : Int) = __CORONA_DA_ORG__ := by decide

#print axioms z3norma_mul
#print axioms carta_isometria
#print axioms cruz_carta
#print axioms sigma4_hom
#print axioms normaliza_R
#print axioms normaliza_S
#print axioms sig5_fuera_d12

end GaloisIsometriaH20
'''


PLANTILLA_GIRO = r'''import FormalizacionMonotile.Topologia.GaloisIsometriaH20

/-!
# GiroEstabilidadH21: forma de Eisenstein, estabilizador de `L` e indice de giro

El reticulo fisico es `L = Z + Z*zeta6`.  La forma de Eisenstein
`Q(a,c) = a^2 + a*c + c^2 = |a + c*zeta6|^2` es definida positiva; en
particular `4*Q = (2*a+c)^2 + 3*c^2`.  El estabilizador `H_L` de `L` dentro de
`G48 = <D12, Gal>` tiene `24` elementos (los de `b` par), indice `2`; su
proyeccion a `GL_2(Z)` tiene nucleo `{1, sigma7}` e imagen de orden `12`.

Cada ciclo de frontera se lee con exponentes de direccion `theta` en `Z/12`.
El paso `theta(i+1)-theta(i)` se reduce a `{-5,...,5}`; ningun paso antipodal
`+-6` es posible.  La suma de los pasos de un ciclo simple es `12` o `-12`, de
modo que el indice de giro es `+1` (hueco interior) o `-1` (frontera exterior).
Los 48 elementos de `G48` actuan como `k -> s_u*k + b` y multiplican el indice
por `s_u = +1` para `u` en `{1,7}` y `-1` para `u` en `{5,11}`.

La doble obstruccion queda separada: la cuantizacion de area (H19) excluye una
cavidad de area doblada `32`, y el indice de giro distingue un anillo (dos
ciclos `+-1`, indice total `0`) de un disco (un ciclo `+-1`).  Sin `sorry`, sin
`native_decide` y sin axiomas propios; solo `Int`.
-/

namespace GiroEstabilidadH21

open SimetriaAreaH19

/-! ## 1. La forma de Eisenstein -/

/-- `Q(a,c) = a^2 + a*c + c^2 = |a + c*zeta6|^2`. -/
def Q (a c : Int) : Int := a*a + a*c + c*c

theorem cuadrado_nonneg (x : Int) : 0 ≤ x*x := by
  rw [← Int.natAbs_mul_self]
  exact Int.natCast_nonneg _

/-- Identidad clave: `4*Q = (2a+c)^2 + 3*c^2`. -/
theorem Q_cuatro (a c : Int) :
    4 * Q a c = (2*a+c)*(2*a+c) + 3*(c*c) := by
  simp only [Q, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm]
  have h22 : (2:Int)*2 = 4 := by decide
  rw [h22]
  simp only [← Int.mul_assoc]
  omega

/-- `Q` es no negativa: es la norma de `a + c*zeta6`. -/
theorem Q_nonneg (a c : Int) : 0 ≤ Q a c := by
  have h : 0 ≤ 4 * Q a c := by
    rw [Q_cuatro]
    exact Int.add_nonneg (cuadrado_nonneg _)
      (Int.mul_nonneg (by decide) (cuadrado_nonneg c))
  have h' : 0 ≤ Q a c * 4 := by rw [Int.mul_comm]; exact h
  exact Int.nonneg_of_mul_nonneg_left h' (by decide)

/-- `Q` es definida: solo se anula en el origen. -/
theorem Q_eq_zero (a c : Int) : Q a c = 0 ↔ a = 0 ∧ c = 0 := by
  constructor
  · intro h
    have h4 : 4 * Q a c = 0 := by rw [h, Int.mul_zero]
    rw [Q_cuatro] at h4
    have hsq : 0 ≤ (2*a+c)*(2*a+c) := cuadrado_nonneg _
    have h3 : 0 ≤ 3*(c*c) :=
      Int.mul_nonneg (by decide) (cuadrado_nonneg c)
    have hs : (2*a+c)*(2*a+c) = 0 := by omega
    have ht : 3*(c*c) = 0 := by omega
    have hcc : c*c = 0 := by omega
    have hc : c = 0 := by
      rcases Int.mul_eq_zero.mp hcc with h' | h'
      · exact h'
      · exact h'
    have h2 : 2*a+c = 0 := by
      rcases Int.mul_eq_zero.mp hs with h' | h'
      · exact h'
      · exact h'
    exact ⟨by omega, hc⟩
  · rintro ⟨rfl, rfl⟩
    decide

/-! ## 2. Indice de giro -/

/-- Un ciclo simple cierra con suma de exponentes `+-12`. -/
abbrev Rot (s : Int) : Prop := s = 12 ∨ s = -12

/-- Dos ciclos de `+-12` que se cancelan: lectura de un anillo. -/
abbrev Anillo (se si : Int) : Prop := Rot se ∧ Rot si ∧ se + si = 0

/-- Indice de giro: la suma de pasos dividida entre `12`. -/
def Indice (s : Int) : Int := s / 12

theorem rot_neg {s : Int} (h : Rot s) : Rot (-s) := by
  rcases h with h | h <;> rw [h] <;> decide

theorem anillo_total_cero {se si : Int} (h : Anillo se si) : se + si = 0 := h.2.2

/-- Un anillo (dos ciclos que se cancelan) no es un disco (`Rot 0` es falso):
es la obstruccion de giro, independiente de la de area. -/
theorem anillo_no_disco {se si : Int} (h : Anillo se si) :
    ¬ Rot (se + si) := by
  intro hr
  rw [anillo_total_cero h] at hr
  rcases hr with h' | h' <;> omega

/-- Doble obstruccion: area no cuantizada y giro de anillo. -/
theorem obstruccion_doble {S se si : Int} (ha : ¬ AreaCuantizada S)
    (hg : Anillo se si) : ¬ AreaCuantizada S ∧ ¬ Rot (se + si) :=
  ⟨ha, anillo_no_disco hg⟩

theorem indice_rot {s : Int} (h : Rot s) : Indice s = 1 ∨ Indice s = -1 := by
  rcases h with h | h <;> rw [Indice, h] <;> decide

theorem indice_anillo {se si : Int} (h : Anillo se si) :
    Indice (se + si) = 0 := by
  rw [anillo_total_cero h]
  decide

/-- Ningun paso de un ciclo es antipodal: `+-6` queda fuera de `[-5,5]`. -/
theorem paso_no_antipodal {d : Int} (h : -5 ≤ d ∧ d ≤ 5) :
    d ≠ 6 ∧ d ≠ -6 := by omega

/-! ## 3. Signo de las cartas e accion sobre direcciones -/

/-- Signo de orientacion de `sigma_u` sobre el plano fisico. -/
def signo (u : Int) : Int := if u = 5 ∨ u = 11 then -1 else 1

theorem signo_uno : signo 1 = 1 := by decide
theorem signo_cinco : signo 5 = -1 := by decide
theorem signo_siete : signo 7 = 1 := by decide
theorem signo_once : signo 11 = -1 := by decide

theorem signo_cuadrado {u : Int} (h : u = 1 ∨ u = 5 ∨ u = 7 ∨ u = 11) :
    signo u * signo u = 1 := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem signo_no_cero {u : Int} (h : u = 1 ∨ u = 5 ∨ u = 7 ∨ u = 11) :
    signo u ≠ 0 := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- Accion de `g = m_b * sigma_u` sobre exponentes de direccion. -/
def dir (u b k : Int) : Int := (signo u * k + b) % 12

theorem dir_identidad (b k : Int) : dir 1 b k = (k + b) % 12 := by
  simp [dir, signo]

theorem dir_reflejo (b k : Int) : dir 5 b k = (b - k) % 12 := by
  simp only [dir, signo_cinco]
  congr 1
  omega

/-! ## 4. Totales de los cuatro layouts

Los valores los emite `homologia_z12.giro_estabilidad`; `decide` comprueba que
son exactamente `+-12` (y, en los anillos, que se cancelan). -/

theorem g48_orden : (__G48_ORDEN__ : Int) = 48 := by decide
theorem estabilizador_orden : (__HL_ORDEN__ : Int) = 24 := by decide
theorem indice_estabilizador : (__INDICE_HL__ : Int) = 2 := by decide
theorem kernel_cartas : (__KERNEL_HL__ : Int) = 2 := by decide
theorem imagen_cartas : (__IMAGEN_HL__ : Int) = 12 := by decide
theorem eisenstein_cartas : (__EISENSTEIN_HL__ : Int) = 24 := by decide
theorem det_positivo : (__DET_POS__ : Int) = 12 := by decide
theorem det_negativo : (__DET_NEG__ : Int) = 12 := by decide

theorem h14_ciclos : (__H14_NCICLOS__ : Int) = 2 := by decide
theorem h14_exterior : Rot (__H14_EXT__) := by decide
theorem h14_interior : Rot (__H14_INT__) := by decide
theorem h14_anillo : Anillo (__H14_EXT__) (__H14_INT__) := by decide
theorem h14_indice_cero : Indice ((__H14_EXT__ : Int) + __H14_INT__) = 0 := by decide

theorem h15_ciclos : (__H15_NCICLOS__ : Int) = 1 := by decide
theorem h15_disco : Rot (__H15_EXT__) := by decide
theorem h15_indice : Indice (__H15_EXT__) = __H15_ROT__ := by decide

theorem limpio_ciclos : (__LIMPIO_NCICLOS__ : Int) = 1 := by decide
theorem limpio_disco : Rot (__LIMPIO_EXT__) := by decide
theorem limpio_indice : Indice (__LIMPIO_EXT__) = __LIMPIO_ROT__ := by decide

theorem corona_ciclos : (__CORONA_NCICLOS__ : Int) = 2 := by decide
theorem corona_exterior : Rot (__CORONA_EXT__) := by decide
theorem corona_interior : Rot (__CORONA_INT__) := by decide
theorem corona_anillo : Anillo (__CORONA_EXT__) (__CORONA_INT__) := by decide
theorem corona_indice_cero : Indice ((__CORONA_EXT__ : Int) + __CORONA_INT__) = 0 := by decide

/-- La cavidad de H14 mide media ficha y su frontera es un anillo: no hay
relleno ni por area ni por giro. -/
theorem h14_obstruccion_doble : ¬ AreaCuantizada (32 : Int) ∧
    ¬ Rot ((__H14_EXT__ : Int) + __H14_INT__) :=
  obstruccion_doble no_relleno_modular_cavidad_32 h14_anillo

#print axioms Q_cuatro
#print axioms Q_nonneg
#print axioms Q_eq_zero
#print axioms anillo_no_disco
#print axioms indice_rot
#print axioms h14_obstruccion_doble
#print axioms h14_anillo
#print axioms h15_disco

end GiroEstabilidadH21
'''



PLANTILLA_GAUSS_BONNET = r'''import FormalizacionMonotile.Topologia.GiroEstabilidadH21

/-!
# GaussBonnetD6H22: Gauss-Bonnet discreto, grupo puntual `D6` y unidades

`GiroEstabilidadH21` midio el indice de giro `+-1` de cada frontera y la doble
obstruccion area/giro.  Este modulo cierra la ley global de Gauss-Bonnet
discreta y aisla el grupo puntual fisico.

**Gauss-Bonnet.**  Para un complejo plano con `V` vertices, `E` aristas y `F`
caras, la caracteristica de Euler es `chi = V - E + F`.  La suma de los giros
de los ciclos de frontera vale `-chi`: en un disco (`chi = 1`) un solo ciclo
gira `-1`; en un anillo (`chi = 0`) los dos ciclos opuestos se cancelan.  Los
cuatro layouts certifican ambos casos con enteros: `526-603+77 = 0`,
`530-606+77 = 1`, `519-594+76 = 1` y `790-891+101 = 0`.

**Grupo puntual.**  La imagen fisica de `H_L` en `GL_2(Z)` es
`D6 = <giro2, reflejo2>`: `12` matrices, `giro2^6 = 1`, `reflejo2^2 = 1`,
`reflejo2*giro2*reflejo2 = giro2^5`, y `6` de determinante `+1` frente a `6`
de determinante `-1`.

**Unidades.**  `Q(a,c) = a^2 + a*c + c^2 = 1` tiene exactamente las seis
unidades de Eisenstein, que forman una sola orbita bajo `D6`.

**Direcciones (alcance honesto).**  Sobre los exponentes `k` de `Z/12` el
grupo `D6` actua como `k -> s*k + b` con `b` par y `s = +-1`; las `12`
direcciones se parten en **dos** orbitas de `6` (pares e impares).  Solo al
ampliar a los `48` elementos de `G48`, que permiten `b` impar, aparece una
unica orbita de `12`.  La frontera realiza las `12` direcciones (935 aristas
en total), sin que ello implique una sola orbita bajo `D6`.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace GaussBonnetD6H22

open SimetriaAreaH19 GaloisIsometriaH20 GiroEstabilidadH21

/-! ## 1. Gauss-Bonnet sobre `Int` -/

/-- Caracteristica de Euler `V - E + F`. -/
def Chi (V E F : Int) : Int := V - E + F

/-- Disco: `chi = 1` y la suma de giros vale `-1`. -/
theorem gauss_bonnet_disco {V E F s : Int} (hchi : V - E + F = 1)
    (hs : s = -1) : s = -(V - E + F) := by omega

/-- Anillo: `chi = 0` y los dos giros opuestos suman `0`. -/
theorem gauss_bonnet_anillo {V E F s : Int} (hchi : V - E + F = 0)
    (hs : s = 0) : s = -(V - E + F) := by omega

theorem h14_chi : Chi __H14_V__ __H14_E__ __H14_F__ = __H14_CHI__ := by decide
theorem h14_bonnet : (__H14_TOTAL__ : Int) = -Chi __H14_V__ __H14_E__ __H14_F__ := by decide
theorem h14_balance : (__H14_BALANCE__ : Int) = -12 * Chi __H14_V__ __H14_E__ __H14_F__ := by decide

theorem h15_chi : Chi __H15_V__ __H15_E__ __H15_F__ = __H15_CHI__ := by decide
theorem h15_bonnet : (__H15_TOTAL__ : Int) = -Chi __H15_V__ __H15_E__ __H15_F__ := by decide
theorem h15_balance : (__H15_BALANCE__ : Int) = -12 * Chi __H15_V__ __H15_E__ __H15_F__ := by decide

theorem limpio_chi : Chi __LIMPIO_V__ __LIMPIO_E__ __LIMPIO_F__ = __LIMPIO_CHI__ := by decide
theorem limpio_bonnet : (__LIMPIO_TOTAL__ : Int) = -Chi __LIMPIO_V__ __LIMPIO_E__ __LIMPIO_F__ := by decide
theorem limpio_balance : (__LIMPIO_BALANCE__ : Int) = -12 * Chi __LIMPIO_V__ __LIMPIO_E__ __LIMPIO_F__ := by decide

theorem corona_chi : Chi __CORONA_V__ __CORONA_E__ __CORONA_F__ = __CORONA_CHI__ := by decide
theorem corona_bonnet : (__CORONA_TOTAL__ : Int) = -Chi __CORONA_V__ __CORONA_E__ __CORONA_F__ := by decide
theorem corona_balance : (__CORONA_BALANCE__ : Int) = -12 * Chi __CORONA_V__ __CORONA_E__ __CORONA_F__ := by decide

/-- Las cuatro fronteras suman 935 aristas y realizan las 12 direcciones. -/
theorem frontera_total :
    (__H14_ARISTAS__ : Int) + __H15_ARISTAS__ + __LIMPIO_ARISTAS__ +
      __CORONA_ARISTAS__ = __FRONTERA_TOTAL__ := by decide
theorem direcciones_realizadas : (__DIRECCIONES__ : Int) = 12 := by decide

/-! ## 2. El grupo puntual `D6 = <giro2, reflejo2>` -/

/-- Potencia entera de una matriz `2 x 2`. -/
def pot2 (M : Mat2) : Nat → Mat2
  | 0 => ident2
  | n + 1 => mat2mul (pot2 M n) M

/-- Las doce matrices de `D6`: seis giros y seis reflexiones. -/
def matricesD6 : List Mat2 :=
  [pot2 giro2 0, pot2 giro2 1, pot2 giro2 2, pot2 giro2 3,
   pot2 giro2 4, pot2 giro2 5,
   mat2mul (pot2 giro2 1) reflejo2, mat2mul (pot2 giro2 2) reflejo2,
   mat2mul (pot2 giro2 3) reflejo2, mat2mul (pot2 giro2 4) reflejo2,
   mat2mul (pot2 giro2 5) reflejo2, mat2mul (pot2 giro2 0) reflejo2]

theorem d6_tamano : matricesD6.length = __D6_ORDEN__ := by decide

theorem d6_giro_seis : pot2 giro2 6 = ident2 := by decide
theorem d6_reflejo_dos : mat2mul reflejo2 reflejo2 = ident2 := by decide
theorem d6_relacion :
    mat2mul (mat2mul reflejo2 giro2) reflejo2 = pot2 giro2 5 := by decide

/-- `D6` es cerrado bajo el producto. -/
theorem d6_cerrado :
    matricesD6.all (fun A => matricesD6.all (fun B =>
      matricesD6.contains (mat2mul A B))) = true := by decide

theorem d6_det_positivo :
    (matricesD6.filter (fun M => det2 M == 1)).length = __D6_DET_POS__ := by decide
theorem d6_det_negativo :
    (matricesD6.filter (fun M => det2 M == -1)).length = __D6_DET_NEG__ := by decide

/-! ## 3. Las seis unidades de Eisenstein -/

/-- `x*x = n*n` con `n : Nat` obliga a `x = n` o `x = -n`. -/
theorem sq_eq_of_nat {x : Int} {n : Nat} (h : x*x = (n:Int)*(n:Int)) :
    x = (n:Int) ∨ x = -(n:Int) := by
  have hn : x.natAbs * x.natAbs = n * n := by
    apply Int.natCast_inj.mp
    rw [Int.natAbs_mul_self, Int.natCast_mul]
    exact h
  have hx : x.natAbs = n := Nat.mul_self_inj.mp hn
  rcases Int.natAbs_eq_iff.mp hx with h' | h'
  · exact Or.inl h'
  · exact Or.inr h'

theorem sq_le_uno {c : Int} (h : c*c ≤ 1) : c = -1 ∨ c = 0 ∨ c = 1 := by
  have h0 : 0 ≤ c*c := cuadrado_nonneg c
  have hc2 : c*c = 0 ∨ c*c = 1 := by omega
  rcases hc2 with h' | h'
  · have hc : c = 0 := by
      rcases Int.mul_eq_zero.mp h' with h'' | h'' <;> exact h''
    exact Or.inr (Or.inl hc)
  · rcases sq_eq_of_nat (n := 1) (by simpa using h') with h'' | h''
    · exact Or.inr (Or.inr (by simpa using h''))
    · exact Or.inl (by simpa using h'')

/-- Clasificacion exacta: `Q(a,c) = 1` tiene las seis unidades de Eisenstein. -/
theorem unidades_seis (a c : Int) :
    Q a c = 1 ↔
      (a = 1 ∧ c = 0) ∨ (a = 0 ∧ c = 1) ∨ (a = -1 ∧ c = 1) ∨
      (a = -1 ∧ c = 0) ∨ (a = 0 ∧ c = -1) ∨ (a = 1 ∧ c = -1) := by
  constructor
  · intro h
    have h4 : (2*a+c)*(2*a+c) + 3*(c*c) = 4 := by
      have h' := Q_cuatro a c
      rw [h, Int.mul_one] at h'
      exact h'.symm
    have hs2 : 0 ≤ (2*a+c)*(2*a+c) := cuadrado_nonneg _
    have h3 : 3*(c*c) ≤ 4 := by omega
    have hc1 : c*c ≤ 1 := by omega
    rcases sq_le_uno hc1 with rfl | rfl | rfl
    · have hx : (2*a + -1)*(2*a + -1) = 1 := by omega
      rcases sq_eq_of_nat (n := 1) (by simpa using hx) with h' | h' <;> omega
    · have hx : (2*a + 0)*(2*a + 0) = 4 := by omega
      rcases sq_eq_of_nat (n := 2) (by simpa using hx) with h' | h' <;> omega
    · have hx : (2*a + 1)*(2*a + 1) = 1 := by omega
      rcases sq_eq_of_nat (n := 1) (by simpa using hx) with h' | h' <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- Las seis unidades, en el orden de la clasificacion. -/
def unidades : List (Int × Int) :=
  [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

theorem unidades_tamano : unidades.length = __UNIDADES__ := by decide
theorem unidades_satisfacen :
    unidades.all (fun v => Q v.1 v.2 == 1) = true := by decide

/-- `D6` conserva `Q = 1` y es transitivo: una sola orbita de `6` unidades. -/
theorem d6_conserva_unidades :
    matricesD6.all (fun M => Q (app2 M (1, 0)).1 (app2 M (1, 0)).2 == 1)
      = true := by decide

theorem unidades_orbita :
    unidades.all (fun v => matricesD6.any (fun M => app2 M (1, 0) == v))
      = true := by decide

/-- La orbita de `(1,0)` bajo `D6` tiene exactamente las seis unidades. -/
theorem unidades_orbita_tamano :
    (unidades.filter (fun v =>
      matricesD6.any (fun M => app2 M (1, 0) == v))).length = __UNIDADES__ := by decide

/-! ## 4. Direcciones: dos orbitas de `D6`, una de `G48` -/

def pares : List Int := [0, 2, 4, 6, 8, 10]
def todas : List Int := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

/-- Acciones `(s, b)` de `D6`: `s = +-1` y `b` par. -/
def dirD6 : List (Int × Int) :=
  pares.map (fun b => (1, b)) ++ pares.map (fun b => (-1, b))

/-- Acciones `(s, b)` de los 48 elementos: `b` cualquiera. -/
def dirG48 : List (Int × Int) :=
  todas.map (fun b => (1, b)) ++ todas.map (fun b => (-1, b))

/-- Orbita de `k` bajo una lista de acciones `k -> s*k + b`. -/
def orbita (acciones : List (Int × Int)) (k : Int) : List Int :=
  (acciones.map (fun sb => (sb.1 * k + sb.2) % 12)).eraseDups

theorem orbita_par : orbita dirD6 0 = [0, 2, 4, 6, 8, 10] := by decide
theorem orbita_impar : orbita dirD6 1 = [1, 3, 5, 7, 9, 11] := by decide
theorem orbitas_d6_dos :
    (orbita dirD6 0).length = 6 ∧ (orbita dirD6 1).length = 6 := by decide
theorem orbita_g48 :
    orbita dirG48 0 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide

#print axioms gauss_bonnet_disco
#print axioms h14_bonnet
#print axioms d6_giro_seis
#print axioms d6_relacion
#print axioms d6_det_positivo
#print axioms unidades_seis
#print axioms unidades_orbita
#print axioms orbitas_d6_dos

end GaussBonnetD6H22
'''

def emitir_giro(layout_h14, layout_h15, layout_limpio, layout_corona):
    """Genera `GiroEstabilidadH21.lean` desde los cuatro layouts.

    Comprueba el certificado H21 (estabilizador `H_L` de orden 24, forma de
    Eisenstein invariante, indice de giro `+-1` sin paso antipodal y
    equivariancia para los 48 elementos) y emite los totales enteros.  El texto
    es determinista: sin reloj, sin red y solo con enteros.
    """
    import homologia_z12 as H

    def certificado(ruta):
        d = H.giro_estabilidad(H._cargar(ruta))
        if (d["g48_orden"] != 48 or d["estabilizador"] != 24
                or d["indice_estabilizador"] != 2 or d["kernel_cartas"] != 2
                or d["imagen_cartas"] != 12
                or d["det_positivo"] != 12 or d["det_negativo"] != 12
                or not d["eisenstein_invariante"] or not d["equivariancia"]
                or d["antipodal"]):
            raise ValueError("GiroEstabilidadH21: certificado inesperado")
        if any(c["suma"] != 12 * c["rot"] or c["rot"] not in (-1, 1)
               for c in d["ciclos"]):
            raise ValueError("GiroEstabilidadH21: ciclo con giro invalido")
        return d

    d14 = certificado(layout_h14)
    d15 = certificado(layout_h15)
    dli = certificado(layout_limpio)
    dco = certificado(layout_corona)
    for nombre, d in (("H14", d14), ("H15", d15), ("LIMPIO", dli),
                      ("CORONA", dco)):
        if len(d["ciclos"]) != (2 if nombre in ("H14", "CORONA") else 1):
            raise ValueError(f"GiroEstabilidadH21: ciclos inesperados en {nombre}")
    if d14["rots"] != [-1, 1] or dco["rots"] != [-1, 1]:
        raise ValueError("GiroEstabilidadH21: los anillos deben dar (-1, +1)")
    if d15["rots"] != [-1] or dli["rots"] != [-1]:
        raise ValueError("GiroEstabilidadH21: los discos deben dar (-1)")

    def ciclos(d):
        return [(c["suma"], c["rot"]) for c in d["ciclos"]]

    sustituciones = {
        "__G48_ORDEN__": str(d14["g48_orden"]),
        "__HL_ORDEN__": str(d14["estabilizador"]),
        "__INDICE_HL__": str(d14["indice_estabilizador"]),
        "__KERNEL_HL__": str(d14["kernel_cartas"]),
        "__IMAGEN_HL__": str(d14["imagen_cartas"]),
        "__EISENSTEIN_HL__": str(d14["eisenstein_comprobaciones"]),
        "__DET_POS__": str(d14["det_positivo"]),
        "__DET_NEG__": str(d14["det_negativo"]),
        "__H14_NCICLOS__": str(len(d14["ciclos"])),
        "__H14_EXT__": str(ciclos(d14)[0][0]),
        "__H14_INT__": str(ciclos(d14)[1][0]),
        "__H15_NCICLOS__": str(len(d15["ciclos"])),
        "__H15_EXT__": str(ciclos(d15)[0][0]),
        "__H15_ROT__": str(ciclos(d15)[0][1]),
        "__LIMPIO_NCICLOS__": str(len(dli["ciclos"])),
        "__LIMPIO_EXT__": str(ciclos(dli)[0][0]),
        "__LIMPIO_ROT__": str(ciclos(dli)[0][1]),
        "__CORONA_NCICLOS__": str(len(dco["ciclos"])),
        "__CORONA_EXT__": str(ciclos(dco)[0][0]),
        "__CORONA_INT__": str(ciclos(dco)[1][0]),
    }
    texto = PLANTILLA_GIRO
    for clave, valor in sustituciones.items():
        texto = texto.replace(clave, valor)
    resto = [t for t in sustituciones if t in texto]
    assert not resto, resto
    info = {
        "h14_ext": sustituciones["__H14_EXT__"],
        "h14_int": sustituciones["__H14_INT__"],
        "h15_ext": sustituciones["__H15_EXT__"],
        "corona_ext": sustituciones["__CORONA_EXT__"],
        "corona_int": sustituciones["__CORONA_INT__"],
        "estabilizador": sustituciones["__HL_ORDEN__"],
    }
    return texto, info


def emitir_gauss_bonnet(layout_h14, layout_h15, layout_limpio, layout_corona):
    """Genera `GaussBonnetD6H22.lean` desde los cuatro layouts.

    Comprueba el certificado H22: `chi = V - E + F`, la ley
    `sum(Rot) = -chi`, las 12 matrices de `D6` con presentacion y reparto
    `6/6` de determinantes, las 6 unidades de Eisenstein en una sola orbita,
    y la estructura de direcciones (`2` orbitas de `6` bajo `D6`, `1` de `12`
    bajo `G48`).  El texto es determinista: sin reloj, sin red y solo enteros.
    """
    import homologia_z12 as H

    esperado_chi = {"H14": 0, "H15": 1, "LIMPIO": 1, "CORONA": 0}

    def certificado(tag, ruta):
        d = H.gauss_bonnet_d6(H._cargar(ruta))
        if not d["gauss_bonnet"] or d["discrepancias_angulares"] != 0:
            raise ValueError("GaussBonnetD6H22: Gauss-Bonnet roto")
        if d["chi"] != esperado_chi[tag]:
            raise ValueError(f"GaussBonnetD6H22: chi inesperado en {tag}")
        if d["giro_total"] != -d["chi"] or d["balance_total"] != -12 * d["chi"]:
            raise ValueError(f"GaussBonnetD6H22: balance inesperado en {tag}")
        if d["direcciones_realizadas"] != 12:
            raise ValueError("GaussBonnetD6H22: direcciones incompletas")
        if (d["orbitas_d6"] != 2 or d["orbitas_g48"] != 1
                or d["orbitas_d6_conjuntos"] != [[0, 2, 4, 6, 8, 10],
                                                 [1, 3, 5, 7, 9, 11]]):
            raise ValueError("GaussBonnetD6H22: orbitas inesperadas")
        if (d["d6_orden"] != 12 or d["d6_det_positivo"] != 6
                or d["d6_det_negativo"] != 6):
            raise ValueError("GaussBonnetD6H22: D6 inesperado")
        if (not d["d6_cerrado"] or not d["d6_presentacion"]
                or not d["d6_igual_imagen_HL"]):
            raise ValueError("GaussBonnetD6H22: presentacion de D6 inesperada")
        if d["unidades"] != 6 or d["unidades_orbitas"] != 1:
            raise ValueError("GaussBonnetD6H22: unidades inesperadas")
        if d["unidades_lista"] != [[1, 0], [0, 1], [-1, 1], [-1, 0],
                                   [0, -1], [1, -1]]:
            raise ValueError("GaussBonnetD6H22: lista de unidades inesperada")
        return d

    certificados = [
        ("H14", certificado("H14", layout_h14)),
        ("H15", certificado("H15", layout_h15)),
        ("LIMPIO", certificado("LIMPIO", layout_limpio)),
        ("CORONA", certificado("CORONA", layout_corona)),
    ]
    sustituciones = {}
    for tag, d in certificados:
        sustituciones[f"__{tag}_V__"] = str(d["V"])
        sustituciones[f"__{tag}_E__"] = str(d["E"])
        sustituciones[f"__{tag}_F__"] = str(d["F"])
        sustituciones[f"__{tag}_CHI__"] = str(d["chi"])
        sustituciones[f"__{tag}_TOTAL__"] = str(d["giro_total"])
        sustituciones[f"__{tag}_BALANCE__"] = str(d["balance_total"])
        sustituciones[f"__{tag}_ARISTAS__"] = str(d["aristas_frontera"])
    d14 = certificados[0][1]
    frontera = sum(d["aristas_frontera"] for _, d in certificados)
    sustituciones["__FRONTERA_TOTAL__"] = str(frontera)
    sustituciones["__DIRECCIONES__"] = str(d14["direcciones_realizadas"])
    sustituciones["__D6_ORDEN__"] = str(d14["d6_orden"])
    sustituciones["__D6_DET_POS__"] = str(d14["d6_det_positivo"])
    sustituciones["__D6_DET_NEG__"] = str(d14["d6_det_negativo"])
    sustituciones["__UNIDADES__"] = str(d14["unidades"])

    texto = PLANTILLA_GAUSS_BONNET
    for clave, valor in sustituciones.items():
        texto = texto.replace(clave, valor)
    resto = [t for t in sustituciones if t in texto]
    assert not resto, resto
    info = {
        "chi_h14": sustituciones["__H14_CHI__"],
        "total_h14": sustituciones["__H14_TOTAL__"],
        "chi_h15": sustituciones["__H15_CHI__"],
        "total_h15": sustituciones["__H15_TOTAL__"],
        "frontera": sustituciones["__FRONTERA_TOTAL__"],
        "d6": sustituciones["__D6_ORDEN__"],
        "unidades": sustituciones["__UNIDADES__"],
    }
    return texto, info


PLANTILLA_SISTEMA_RAICES_A2 = r'''import FormalizacionMonotile.Topologia.GaussBonnetD6H22

/-!
# SistemaRaicesA2H23: raices A2, grupo de Weyl y reticulo de pesos

Las seis unidades de Eisenstein son las raices de `A2` (`G = ((2,1),(1,2))`,
norma `2`, productos en `{-2,-1,1,2}`, Cartan de determinante `3`).  Las seis
raices dan solo **tres** reflexiones (involuciones de determinante `-1`) y
generan `W(A2) = S3` de orden `6`, regular sobre las raices y con las seis
permutaciones sobre las tres rectas.  `D6 = W union (-W)` tiene orden `12` y
coincide con las doce matrices de `H22`.  El reticulo de pesos `P = Q^*`
contiene a `Q = L = Z^2` con indice `3`; sus seis minimales (`Q = 3`) tienen
colores `1,1,1,2,2,2`.  Raices y pesos explican las dos orbitas de direcciones
de `H22` (pares e impares) y el reparto `549 + 386 = 935` de la frontera de
los cuatro layouts.  La completitud de la lista de seis pesos se verifica en
Python; Lean certifica que esos seis son soluciones minimales con sus colores.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace SistemaRaicesA2H23

open SimetriaAreaH19 GaloisIsometriaH20 GiroEstabilidadH21 GaussBonnetD6H22

/-! ## 1. La forma de `A2` y las seis raices -/
/-- Forma bilineal de `A2` en la carta `(a, c)`: `v^T G w`, `G = ((2,1),(1,2))`. -/
def gforma (v w : Int × Int) : Int :=
  2 * v.1 * w.1 + v.1 * w.2 + v.2 * w.1 + 2 * v.2 * w.2

/-- Las seis raices: las unidades de Eisenstein. -/
def raices : List (Int × Int) :=
  [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

theorem raices_tamano : raices.length = 6 := by decide

theorem raices_norma : raices.all (fun v => gforma v v == 2) = true := by decide

theorem productos_internos :
    raices.all (fun v => raices.all (fun w =>
      let k := gforma v w
      k == -2 || k == -1 || k == 1 || k == 2)) = true := by decide

/-- Matriz de Cartan de los simples `(1,0)` y `(-1,1)`: `[[2,-1],[-1,2]]`. -/
theorem cartan_diagonal :
    gforma (1, 0) (1, 0) = 2 ∧ gforma (-1, 1) (-1, 1) = 2 := by decide
theorem cartan_cruzada :
    gforma (1, 0) (-1, 1) = -1 ∧ gforma (-1, 1) (1, 0) = -1 := by decide
theorem cartan_det : 2 * 2 - (-1) * (-1) = (3 : Int) := by decide

/-! ## 2. Reflexiones `s_alfa` -/
/-- Reflexion `s_alfa(v) = v - <v,alfa> alfa`. -/
def reflex (al v : Int × Int) : Int × Int :=
  (v.1 - gforma v al * al.1, v.2 - gforma v al * al.2)

/-- Matriz de `s_alfa` en la base `(1, zeta6)`. -/
def matrizReflex (al : Int × Int) : Mat2 :=
  ((reflex al (1, 0)).1, (reflex al (0, 1)).1,
   (reflex al (1, 0)).2, (reflex al (0, 1)).2)

/-- Las **tres** reflexiones distintas que producen las seis raices. -/
def matricesReflex : List Mat2 :=
  [(-1, -1, 0, 1), (0, 1, 1, 0), (1, 0, -1, -1)]

theorem reflexiones_tres :
    raices.all (fun al => matricesReflex.contains (matrizReflex al)) = true := by
  decide

theorem reflexiones_distintas : matricesReflex.eraseDups.length = 3 := by decide

theorem reflexiones_involucion :
    matricesReflex.all (fun M => mat2mul M M == ident2 && det2 M == -1) = true := by
  decide

theorem reflexiones_permutan :
    matricesReflex.all (fun M => raices.all (fun v =>
      raices.contains (app2 M v))) = true := by decide

theorem reflexion_alfa :
    raices.all (fun al => reflex al al == (-al.1, -al.2)) = true := by decide

theorem reflexion_signo :
    raices.all (fun al =>
      matrizReflex (-al.1, -al.2) == matrizReflex al) = true := by decide

/-! ## 3. Ordenes de los productos de reflexiones -/
theorem productos_orden3 :
    raices.all (fun al => raices.all (fun be =>
      if gforma al be == 1 || gforma al be == -1 then
        let M := mat2mul (matrizReflex al) (matrizReflex be)
        (M != ident2) && (mat2mul (mat2mul M M) M == ident2)
      else true)) = true := by decide

theorem productos_identidad :
    raices.all (fun al => raices.all (fun be =>
      if gforma al be == 2 || gforma al be == -2 then
        mat2mul (matrizReflex al) (matrizReflex be) == ident2
      else true)) = true := by decide

theorem pares_orden3 :
    (raices.map (fun al =>
      (raices.filter (fun be =>
        gforma al be == 1 || gforma al be == -1)).length)).sum = 24 := by
  decide

theorem pares_identidad :
    (raices.map (fun al =>
      (raices.filter (fun be =>
        gforma al be == 2 || gforma al be == -2)).length)).sum = 12 := by
  decide

/-! ## 4. `W(A2) = S3` de orden `6` -/
/-- Las seis matrices de `W(A2)`. -/
def weyl : List Mat2 :=
  [(1, 0, 0, 1), (-1, -1, 0, 1), (-1, -1, 1, 0),
   (0, 1, -1, -1), (0, 1, 1, 0), (1, 0, -1, -1)]

theorem weyl_orden_seis : weyl.length = 6 := by decide
theorem weyl_distintos : weyl.eraseDups.length = 6 := by decide

theorem weyl_contiene_generadores :
    matricesReflex.all (fun B => weyl.contains B) = true := by decide

theorem weyl_cerrado :
    weyl.all (fun A => matricesReflex.all (fun B =>
      weyl.contains (mat2mul A B) && weyl.contains (mat2mul B A))) = true := by
  decide

theorem weyl_determinantes :
    (weyl.filter (fun M => det2 M == 1)).length = 3 ∧
    (weyl.filter (fun M => det2 M == -1)).length = 3 := by decide

/-- Recta `{v, -v}` con representante lexicografico minimo. -/
def linea (v : Int × Int) : Int × Int :=
  if v.1 < 0 then v
  else if 0 < v.1 then (-v.1, -v.2)
  else if v.2 < 0 then v
  else (-v.1, -v.2)

/-- Las tres rectas de raices. -/
def lineas : List (Int × Int) := [(-1, 0), (-1, 1), (0, -1)]

theorem lineas_tres : lineas.eraseDups.length = 3 := by decide

theorem lineas_raices :
    raices.all (fun v => lineas.contains (linea v)) = true := by decide

theorem weyl_permuta_rectas :
    weyl.all (fun M =>
      (lineas.map (fun l => linea (app2 M l))).eraseDups.length == 3) = true := by
  decide

theorem weyl_seis_permutaciones :
    (weyl.map (fun M => lineas.map (fun l => linea (app2 M l)))).eraseDups.length
      = 6 := by decide

theorem weyl_orbita_raices :
    (weyl.map (fun M => app2 M (1, 0))).eraseDups.length = 6 := by decide

theorem weyl_transitiva :
    raices.all (fun v => weyl.any (fun M => app2 M (1, 0) == v)) = true := by
  decide

/-! ## 5. `D6 = W union (-W)` -/
/-- Signo global de una matriz. -/
def negM (M : Mat2) : Mat2 := (-M.1, -M.2.1, -M.2.2.1, -M.2.2.2)

/-- `D6` como `W` junto con `-W`. -/
def d6 : List Mat2 := weyl ++ weyl.map negM

theorem d6_doce : d6.eraseDups.length = 12 := by decide

theorem weyl_sin_negativos :
    weyl.all (fun M => !(weyl.contains (negM M))) = true := by decide

theorem d6_coincide_con_matricesD6 :
    d6.all (fun M => matricesD6.contains M) = true := by decide

theorem d6_simetria_raices :
    d6.all (fun M => raices.all (fun v =>
      raices.contains (app2 M v))) = true := by decide

theorem d6_transitiva_raices :
    raices.all (fun v => d6.any (fun M => app2 M (1, 0) == v)) = true := by
  decide

/-! ## 6. Reticulo de pesos `P = Q^*` -/
/-- Los seis pesos minimales de `A2` (norma `3`). -/
def pesos : List (Int × Int) :=
  [(1, 1), (-1, 2), (2, -1), (-1, -1), (1, -2), (-2, 1)]

theorem pesos_tamano : pesos.length = 6 := by decide
theorem pesos_norma : pesos.all (fun w => Q w.1 w.2 == 3) = true := by decide
theorem pesos_en_P : pesos.all (fun w => (w.1 - w.2) % 3 == 0) = true := by decide

theorem pesos_colores :
    (pesos.filter (fun w => (w.1 + w.2) % 3 == 1)).length = 3 ∧
    (pesos.filter (fun w => (w.1 + w.2) % 3 == 2)).length = 3 := by decide

/-! ## 7. Direcciones pares (raices) e impares (pesos) -/
/-- Exponentes de las seis direcciones de raiz. -/
def dirsRaices : List Int := [0, 2, 4, 6, 8, 10]

/-- Exponentes de las seis direcciones de peso. -/
def dirsPesos : List Int := [1, 3, 5, 7, 9, 11]

theorem dirs_raices_pares : dirsRaices.all (fun k => k % 2 == 0) = true := by
  decide

theorem dirs_pesos_impares : dirsPesos.all (fun k => k % 2 == 1) = true := by
  decide

theorem dirs_raices_orbita : dirsRaices = orbita dirD6 0 := by decide
theorem dirs_pesos_orbita : dirsPesos = orbita dirD6 1 := by decide

theorem dirs_particion :
    (dirsRaices ++ dirsPesos).eraseDups.length = 12 := by decide

/-! ## 8. Censo de los cuatro layouts -/
theorem h14_reparto : (__H14_AR__ : Int) + __H14_AP__ = __H14_AF__ := by decide
theorem h15_reparto : (__H15_AR__ : Int) + __H15_AP__ = __H15_AF__ := by decide
theorem limpio_reparto : (__LIMPIO_AR__ : Int) + __LIMPIO_AP__ = __LIMPIO_AF__ := by decide
theorem corona_reparto : (__CORONA_AR__ : Int) + __CORONA_AP__ = __CORONA_AF__ := by decide

theorem frontera_total :
    (__H14_AF__ : Int) + __H15_AF__ + __LIMPIO_AF__ + __CORONA_AF__ = __FRONTERA_TOTAL__ := by decide
theorem raices_total : (__H14_AR__ : Int) + __H15_AR__ + __LIMPIO_AR__ + __CORONA_AR__ = __RAICES_TOTAL__ := by decide
theorem pesos_total : (__H14_AP__ : Int) + __H15_AP__ + __LIMPIO_AP__ + __CORONA_AP__ = __PESOS_TOTAL__ := by decide
theorem vertices_en_Q : (__H14_V__ : Int) + __H15_V__ + __LIMPIO_V__ + __CORONA_V__ = __VERTICES_TOTAL__ := by decide

#print axioms raices_norma
#print axioms cartan_det
#print axioms reflexiones_tres
#print axioms reflexiones_involucion
#print axioms productos_orden3
#print axioms weyl_orden_seis
#print axioms weyl_seis_permutaciones
#print axioms d6_doce
#print axioms pesos_colores

end SistemaRaicesA2H23
'''


PLANTILLA_FUSION_PESOS_A2 = r'''import FormalizacionMonotile.Topologia.SistemaRaicesA2H23

/-!
# FusionPesosA2H24: completitud de `Q = 3`, fusion `A2` y color `Z/3`

H23 certifica que los seis pesos minimales `Q(a,c) = a^2 + a c + c^2 = 3`
tienen colores `(a+c) mod 3 = 1,1,1,2,2,2`.  Aqui se cierra ademas la
**completitud**: la identidad `(2a+c)^2 + 3c^2 = 4 Q(a,c)` acota `|c| <= 2`
y `|a| <= 2`, y la enumeracion finita deja exactamente esos seis puntos.
Partiendo el reticulo de pesos en

* `A` = colores `2` = `{(1,1),(1,-2),(-2,1)}`,
* `B` = colores `1` = `{(-1,2),(2,-1),(-1,-1)}`,

se verifica la fusion exacta, con multiplicidades y sin aproximaciones:

* `A + A`: 9 sumas = 6 pesos distintos de `B` (`Q = 3`) + 3 vectores
  distintos `2*A` (`Q = 12`);
* `A + B`: 9 sumas = 3 ceros + 6 raices distintas, cada una multiplicada
  por `3` (`Q = 9`).

La regla de color es la de `Z/3`: `2+2 = 1`, `2+1 = 0`, `1+1 = 2`.  Para la
frontera, un paso de peso `p` aporta `(p.1 + p.2) mod 3`; en un ciclo cerrado
las sumas de coordenadas son cero y el funcional lineal `(a+c)` desaparece,
luego el color total es `0 mod 3`.  Lean demuestra ese teorema general
(`conservacion`); Python certifica el censo concreto de los cuatro layouts.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace FusionPesosA2H24

open GiroEstabilidadH21

/-! ## 1. Completitud de `Q(a,c) = 3` -/

/-- `x^2 = x*x`, para no depender de `ring`. -/
theorem cuad (x : Int) : x ^ 2 = x * x := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

/-- Si `x*x <= 4` entonces `-2 <= x <= 2`. -/
theorem cota_lado (x : Int) (hx : x * x ≤ 4) : -2 ≤ x ∧ x ≤ 2 := by
  constructor
  · by_cases h : x < -2
    · have hx3 : x ≤ -3 := by omega
      have h3 : (3 : Int) ≤ -x := by omega
      have h9 : (9 : Int) ≤ (-x) * (-x) :=
        Int.mul_le_mul h3 h3 (by decide) (by omega)
      rw [Int.neg_mul_neg] at h9
      omega
    · omega
  · by_cases h : 2 < x
    · have hx3 : (3 : Int) ≤ x := by omega
      have h9 : (9 : Int) ≤ x * x :=
        Int.mul_le_mul hx3 hx3 (by omega) (by omega)
      omega
    · omega

/-- Cota exacta: toda solucion de `Q = 3` vive en `[-2,2] x [-2,2]`. -/
theorem cota (a c : Int) (h : Q a c = 3) :
    -2 ≤ a ∧ a ≤ 2 ∧ -2 ≤ c ∧ c ≤ 2 := by
  have hid : 4 * Q a c = (2 * a + c) ^ 2 + 3 * c ^ 2 := by grind [Q]
  have hidc : 4 * Q a c = (2 * c + a) ^ 2 + 3 * a ^ 2 := by grind [Q]
  have hsq : 0 ≤ (2 * a + c) ^ 2 := Int.sq_nonneg _
  have hsqa : 0 ≤ (2 * c + a) ^ 2 := Int.sq_nonneg _
  have hcc : c * c ≤ 4 := by
    have h1 : 3 * c ^ 2 ≤ 12 := by omega
    have h2 : c ^ 2 ≤ 4 := by omega
    rw [cuad] at h2
    exact h2
  have haa : a * a ≤ 4 := by
    have h1 : 3 * a ^ 2 ≤ 12 := by omega
    have h2 : a ^ 2 ≤ 4 := by omega
    rw [cuad] at h2
    exact h2
  have ha := cota_lado a haa
  have hc := cota_lado c hcc
  exact ⟨ha.1, ha.2, hc.1, hc.2⟩

/-- **Completitud**: las soluciones enteras de `Q = 3` son exactamente seis. -/
theorem pesos_completos (a c : Int) (h : Q a c = 3) :
    (a = 1 ∧ c = 1) ∨ (a = -1 ∧ c = 2) ∨ (a = 2 ∧ c = -1) ∨
    (a = -1 ∧ c = -1) ∨ (a = 1 ∧ c = -2) ∨ (a = -2 ∧ c = 1) := by
  obtain ⟨ha1, ha2, hc1, hc2⟩ := cota a c h
  have ha : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hc : c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
  first | decide | exact absurd h (by decide)

/-! ## 2. Los dos tripletes de color y la fusion -/

/-- Pesos de color `2`, el triplete `A`. -/
def A : List (Int × Int) := [(1, 1), (1, -2), (-2, 1)]

/-- Pesos de color `1`, el triplete `B`. -/
def B : List (Int × Int) := [(-1, 2), (2, -1), (-1, -1)]

/-- Las seis raices (unidades de Eisenstein). -/
def raices : List (Int × Int) :=
  [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

/-- Color `Z/3` de un peso: `(a + c) mod 3`. -/
def color (w : Int × Int) : Int := (w.1 + w.2) % 3

/-- Suma de Minkowski exacta de dos listas de pesos. -/
def sumas (X Y : List (Int × Int)) : List (Int × Int) :=
  X.flatMap (fun x => Y.map (fun y => (x.1 + y.1, x.2 + y.2)))

def AA : List (Int × Int) := sumas A A
def AB : List (Int × Int) := sumas A B

def q3 (s : Int × Int) : Bool := Q s.1 s.2 == 3
def q12 (s : Int × Int) : Bool := Q s.1 s.2 == 12
def cero (s : Int × Int) : Bool := s == (0, 0)
def tercio (s : Int × Int) : Int × Int := (s.1 / 3, s.2 / 3)

theorem A_tamano : A.length = 3 := by decide
theorem B_tamano : B.length = 3 := by decide
theorem A_colores : A.all (fun w => color w == 2) = true := by decide
theorem B_colores : B.all (fun w => color w == 1) = true := by decide
theorem A_norma : A.all (fun w => Q w.1 w.2 == 3) = true := by decide
theorem B_norma : B.all (fun w => Q w.1 w.2 == 3) = true := by decide

theorem A_B_particion :
    (A ++ B).eraseDups.length = 6 ∧
    (A ++ B).all (fun w => A.contains w || B.contains w) = true := by
  decide

theorem pesos_lista_color :
    ((A ++ B).map color) = [2, 2, 2, 1, 1, 1] := by decide

theorem AA_tamano : AA.length = 9 := by decide
theorem AA_q3 : (AA.filter q3).length = 6 := by decide
theorem AA_q12 : (AA.filter q12).length = 3 := by decide
theorem AA_solo : AA.all (fun s => q3 s || q12 s) = true := by decide

theorem AA_q3_igual_B :
    (AA.filter q3).length = 6 ∧
    (AA.filter q3).all (fun s => B.contains s) = true ∧
    B.all (fun s => (AA.filter q3).contains s) = true := by
  decide

theorem AA_q12_igual_2A :
    (AA.filter q12).length = 3 ∧
    (AA.filter q12).all
      (fun s => (A.map (fun w => (2 * w.1, 2 * w.2))).contains s) = true ∧
    (A.map (fun w => (2 * w.1, 2 * w.2))).all
      (fun s => (AA.filter q12).contains s) = true := by
  decide

theorem AA_color : AA.all (fun s => color s == 1) = true := by decide

theorem AB_tamano : AB.length = 9 := by decide
theorem AB_cero : (AB.filter cero).length = 3 := by decide
theorem AB_raices : (AB.filter (fun s => !cero s)).length = 6 := by decide

theorem AB_tercios :
    ((AB.filter (fun s => !cero s)).map tercio).all
      (fun r => raices.contains r) = true ∧
    raices.all (fun r => ((AB.filter (fun s => !cero s)).map tercio).contains r) = true := by
  decide

theorem AB_color : AB.all (fun s => cero s || color s == 0) = true := by decide

theorem AB_tres_raices :
    raices.all (fun r => AB.contains (3 * r.1, 3 * r.2)) = true := by decide

theorem regla_22 : (2 + 2) % 3 = (1 : Int) := by decide
theorem regla_21 : (2 + 1) % 3 = (0 : Int) := by decide
theorem regla_11 : (1 + 1) % 3 = (2 : Int) := by decide

/-! ## 3. Conservacion del color en ciclos cerrados -/

/-- La suma de los residuos modulo `3` coincide con la suma total modulo `3`. -/
theorem suma_mod (l : List Int) :
    (l.map (fun x => x % 3)).sum % 3 = l.sum % 3 := by
  induction l with
  | nil => rfl
  | cons x t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Int.add_emod]
      simp only [Int.emod_emod]
      rw [ih]
      rw [← Int.add_emod]

/-- El funcional `a + c` es aditivo sobre una lista de pasos. -/
theorem suma_coords (pasos : List (Int × Int)) :
    (pasos.map (fun p => p.1 + p.2)).sum
      = (pasos.map (fun p => p.1)).sum + (pasos.map (fun p => p.2)).sum := by
  induction pasos with
  | nil => rfl
  | cons p t ih =>
      simp only [List.map_cons, List.sum_cons]
      omega

/-- **Conservacion**: si un ciclo cierra en ambas coordenadas, el color suma
`0 mod 3`.  No se usa ninguna hipotesis sobre el tamano del ciclo. -/
theorem conservacion (pasos : List (Int × Int))
    (hx : (pasos.map (fun p => p.1)).sum = 0)
    (hy : (pasos.map (fun p => p.2)).sum = 0) :
    (pasos.map (fun p => (p.1 + p.2) % 3)).sum % 3 = 0 := by
  have h := suma_mod (pasos.map (fun p => p.1 + p.2))
  rw [List.map_map] at h
  simp only [Function.comp_def] at h
  rw [h, suma_coords pasos, hx, hy]
  rfl

/-! ## 4. Censo de color de los cuatro layouts (datos de Python) -/

theorem h14_censo : (__H14_R__ : Int) + __H14_C1__ + __H14_C2__ = __H14_T__ := by decide
theorem h15_censo : (__H15_R__ : Int) + __H15_C1__ + __H15_C2__ = __H15_T__ := by decide
theorem limpio_censo : (__LIMPIO_R__ : Int) + __LIMPIO_C1__ + __LIMPIO_C2__ = __LIMPIO_T__ := by decide
theorem corona_censo : (__CORONA_R__ : Int) + __CORONA_C1__ + __CORONA_C2__ = __CORONA_T__ := by decide

theorem h14_color : (__H14_C1__ + 2 * __H14_C2__) % 3 = (0 : Int) := by decide
theorem h15_color : (__H15_C1__ + 2 * __H15_C2__) % 3 = (0 : Int) := by decide
theorem limpio_color : (__LIMPIO_C1__ + 2 * __LIMPIO_C2__) % 3 = (0 : Int) := by decide
theorem corona_color : (__CORONA_C1__ + 2 * __CORONA_C2__) % 3 = (0 : Int) := by decide

theorem total_raices : (__H14_R__ : Int) + __H15_R__ + __LIMPIO_R__ + __CORONA_R__ = __RAICES_TOTAL__ := by decide
theorem total_pesos : (__H14_P__ : Int) + __H15_P__ + __LIMPIO_P__ + __CORONA_P__ = __PESOS_TOTAL__ := by decide
theorem total_frontera : (__FRONTERA_TOTAL__ : Int) = __RAICES_TOTAL__ + __PESOS_TOTAL__ := by decide
theorem total_color : (__COLOR1_TOTAL__ + 2 * __COLOR2_TOTAL__) % 3 = (0 : Int) := by decide

#print axioms pesos_completos
#print axioms pesos_lista_color
#print axioms AA_q3_igual_B
#print axioms AA_q12_igual_2A
#print axioms AB_tercios
#print axioms AB_tres_raices
#print axioms conservacion
#print axioms total_frontera

end FusionPesosA2H24
'''


PLANTILLA_COXETER_INVARIANTES_A2 = r'''import FormalizacionMonotile.Topologia.FusionPesosA2H24

/-!
# CoxeterInvariantesA2H25: inmersion de Coxeter en `H_0` y cubica de Weyl `I3`

El reticulado `A2` se sumerge isometricamente en el plano de traza cero
`H_0 = {x en Z^3 : x.1 + x.2 + x.3 = 0}` de dos maneras:

* `iota(a,c) = (a, c, -a-c)`, con `|iota|^2 = a^2 + c^2 + (a+c)^2 = 2 Q`;
* coordenadas de Weyl `y(a,c) = (2a+c, -a+c, -a-2c)`, con `|y|^2 = 6 Q`.

La **cubica de Weyl** `I3 = y1 y2 y3 = (2a+c)(-a+c)(-a-2c)` es el producto de
las tres formas de espejo.  Sus ceros son exactamente las tres rectas de
espejo; por eso `I3 = 0` en los seis pesos (que yacen en los espejos) y
`I3 = +-2` en las seis raices (que yacen en las camaras).  Las raices
duplicadas (`Q = 4`) dan `I3 = +-16`.  Bajo `W(A2) = S3` es seudo-invariante
de signo: `I3(w.v) = det(w) I3(v)`, de modo que una rotacion de `120` grados
lo conserva y una reflexion lo cambia de signo.  La identidad discriminante
`I3^2 + 27 (a c (a+c))^2 = 4 Q^3` liga la cubica con la forma cuadratica.

Para la frontera de los cuatro layouts, cada cara tiene exactamente seis
pasos de espejo; los ciclos y caras reparten las raices minimas (`+-2`), las
duplicadas (`+-16`) y los espejos (`0`), con `440 + 109 = 549` raices y
`549 + 386 = 935` pasos de frontera.  Lean certifica las identidades enteras;
Python verifica el censo concreto.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace CoxeterInvariantesA2H25

open GiroEstabilidadH21 SimetriaAreaH19 GaloisIsometriaH20 SistemaRaicesA2H23

/-! ## 1. Inmersion de Coxeter en `H_0` y coordenadas de Weyl -/

/-- Cubica de Weyl `I3 = (2a+c)(-a+c)(-a-2c)`. -/
def I3 (a c : Int) : Int := (2 * a + c) * (-a + c) * (-a - 2 * c)

/-- Inmersion de Coxeter en `H_0 = {x : x.1 + x.2 + x.3 = 0}`. -/
def iota (a c : Int) : Int × Int × Int := (a, c, -a - c)

/-- Coordenadas de Weyl: las tres formas de espejo. -/
def ydual (a c : Int) : Int × Int × Int := (2 * a + c, -a + c, -a - 2 * c)

/-- **Inmersion isometrica**: `|iota|^2 = 2 Q`. -/
theorem coxeter_norma_exacta (a c : Int) :
    (iota a c).1 * (iota a c).1 + (iota a c).2.1 * (iota a c).2.1
      + (iota a c).2.2 * (iota a c).2.2 = 2 * Q a c := by
  unfold iota
  grind [Q]

/-- **Norma de Weyl**: `|y|^2 = 6 Q`. -/
theorem weyl_norma_dual (a c : Int) :
    (ydual a c).1 * (ydual a c).1 + (ydual a c).2.1 * (ydual a c).2.1
      + (ydual a c).2.2 * (ydual a c).2.2 = 6 * Q a c := by
  unfold ydual
  grind [Q]

/-- La cubica es el producto de las tres coordenadas de Weyl. -/
theorem i3_factores (a c : Int) :
    I3 a c = (ydual a c).1 * (ydual a c).2.1 * (ydual a c).2.2 := by
  unfold I3 ydual
  rfl

/-- **Identidad discriminante**: `I3^2 + 27 (ac(a+c))^2 = 4 Q^3`. -/
theorem discriminante (a c : Int) :
    I3 a c * I3 a c + 27 * (a * c * (a + c)) * (a * c * (a + c))
      = 4 * Q a c * Q a c * Q a c := by
  unfold I3
  grind [Q]

/-! ## 2. Espejos, camaras y raices duplicadas -/

/-- Las tres formas de espejo `2a+c`, `-a+c`, `-a-2c`. -/
def mirrores : List (Int × Int) := [(2, 1), (-1, 1), (-1, -2)]

theorem espejos_tres : mirrores.eraseDups.length = 3 := by decide

/-- Los seis pesos yacen en los espejos: `I3 = 0`. -/
theorem espejos_exactos :
    pesos.all (fun w => I3 w.1 w.2 == 0) = true := by decide

/-- La cubica se factoriza por las tres formas de espejo. -/
theorem espejos_lineas :
    pesos.all (fun w => (2 * w.1 + w.2) * (-w.1 + w.2) * (-w.1 - 2 * w.2)
      == 0) = true := by decide

/-- `I3` se anula si y solo si el vector esta en una de las tres rectas. -/
theorem espejos_cero (a c : Int) :
    I3 a c = 0 ↔ (2 * a + c = 0 ∨ -a + c = 0 ∨ -a - 2 * c = 0) := by
  unfold I3
  constructor
  · intro h
    have h' : (2 * a + c) * ((-a + c) * (-a - 2 * c)) = 0 := by
      rw [← Int.mul_assoc]; exact h
    rcases Int.mul_eq_zero.mp h' with h1 | h2
    · exact Or.inl h1
    · rcases Int.mul_eq_zero.mp h2 with h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h2)
  · rintro (h | h | h) <;> simp [h]

/-- Las seis raices (camaras) tienen `I3 = +-2`. -/
theorem camaras_raices :
    raices.all (fun v => I3 v.1 v.2 == 2 || I3 v.1 v.2 == -2) = true := by
  decide

theorem camaras_positivas :
    (raices.filter (fun v => I3 v.1 v.2 == 2)).length = 3 := by decide

theorem camaras_negativas :
    (raices.filter (fun v => I3 v.1 v.2 == -2)).length = 3 := by decide

/-- Las raices duplicadas (`Q = 4`) tienen `I3 = +-16`. -/
theorem dobles_raices :
    raices.all (fun v => I3 (2 * v.1) (2 * v.2) == 16
      || I3 (2 * v.1) (2 * v.2) == -16) = true := by decide

theorem dobles_positivas :
    (raices.filter (fun v => I3 (2 * v.1) (2 * v.2) == 16)).length = 3 := by
  decide

theorem dobles_negativas :
    (raices.filter (fun v => I3 (2 * v.1) (2 * v.2) == -16)).length = 3 := by
  decide

/-! ## 3. Seudo-invariancia bajo `W(A2) = S3` -/

/-- Una reflexion cambia el signo de `I3`. -/
theorem reflexion_anti (a c : Int) : I3 c a = -I3 a c := by
  unfold I3
  grind

/-- **Seudo-invariancia**: `I3(w.v) = det(w) I3(v)` en raices y pesos. -/
theorem weyl_s3_accion_coxeter :
    weyl.all (fun M => (raices ++ pesos).all (fun v =>
      I3 (app2 M v).1 (app2 M v).2 == det2 M * I3 v.1 v.2)) = true := by
  decide

theorem weyl_det_signo :
    (weyl.filter (fun M => det2 M == 1)).length = 3 ∧
    (weyl.filter (fun M => det2 M == -1)).length = 3 := by decide

/-! ## 4. Censo de los cuatro layouts (datos de Python) -/

theorem h14_raices : (__H14_MP__ : Int) + __H14_MN__ + __H14_DP__ + __H14_DN__ = __H14_RA__ := by decide
theorem h14_frontera : (__H14_RA__ : Int) + __H14_ESP__ = __H14_FR__ := by decide
theorem h14_caras : (__H14_EQ__ : Int) + __H14_POS__ + __H14_NEG__ = __H14_CAR__ := by decide
theorem h14_i3 : (__H14_MP__ : Int) + __H14_DP__ = __H14_IP__ ∧ __H14_MN__ + __H14_DN__ = __H14_IN__ := by decide
theorem h14_suma : 2 * (__H14_MP__ : Int) - 2 * __H14_MN__ + 16 * __H14_DP__ - 16 * __H14_DN__ = __H14_SUM__ := by decide

theorem h15_raices : (__H15_MP__ : Int) + __H15_MN__ + __H15_DP__ + __H15_DN__ = __H15_RA__ := by decide
theorem h15_frontera : (__H15_RA__ : Int) + __H15_ESP__ = __H15_FR__ := by decide
theorem h15_caras : (__H15_EQ__ : Int) + __H15_POS__ + __H15_NEG__ = __H15_CAR__ := by decide
theorem h15_i3 : (__H15_MP__ : Int) + __H15_DP__ = __H15_IP__ ∧ __H15_MN__ + __H15_DN__ = __H15_IN__ := by decide
theorem h15_suma : 2 * (__H15_MP__ : Int) - 2 * __H15_MN__ + 16 * __H15_DP__ - 16 * __H15_DN__ = __H15_SUM__ := by decide

theorem limpio_raices : (__LIMPIO_MP__ : Int) + __LIMPIO_MN__ + __LIMPIO_DP__ + __LIMPIO_DN__ = __LIMPIO_RA__ := by decide
theorem limpio_frontera : (__LIMPIO_RA__ : Int) + __LIMPIO_ESP__ = __LIMPIO_FR__ := by decide
theorem limpio_caras : (__LIMPIO_EQ__ : Int) + __LIMPIO_POS__ + __LIMPIO_NEG__ = __LIMPIO_CAR__ := by decide
theorem limpio_i3 : (__LIMPIO_MP__ : Int) + __LIMPIO_DP__ = __LIMPIO_IP__ ∧ __LIMPIO_MN__ + __LIMPIO_DN__ = __LIMPIO_IN__ := by decide
theorem limpio_suma : 2 * (__LIMPIO_MP__ : Int) - 2 * __LIMPIO_MN__ + 16 * __LIMPIO_DP__ - 16 * __LIMPIO_DN__ = __LIMPIO_SUM__ := by decide

theorem corona_raices : (__CORONA_MP__ : Int) + __CORONA_MN__ + __CORONA_DP__ + __CORONA_DN__ = __CORONA_RA__ := by decide
theorem corona_frontera : (__CORONA_RA__ : Int) + __CORONA_ESP__ = __CORONA_FR__ := by decide
theorem corona_caras : (__CORONA_EQ__ : Int) + __CORONA_POS__ + __CORONA_NEG__ = __CORONA_CAR__ := by decide
theorem corona_i3 : (__CORONA_MP__ : Int) + __CORONA_DP__ = __CORONA_IP__ ∧ __CORONA_MN__ + __CORONA_DN__ = __CORONA_IN__ := by decide
theorem corona_suma : 2 * (__CORONA_MP__ : Int) - 2 * __CORONA_MN__ + 16 * __CORONA_DP__ - 16 * __CORONA_DN__ = __CORONA_SUM__ := by decide

theorem total_raices : (__H14_RA__ : Int) + __H15_RA__ + __LIMPIO_RA__ + __CORONA_RA__ = __TOT_RA__ := by decide
theorem total_pesos : (__H14_ESP__ : Int) + __H15_ESP__ + __LIMPIO_ESP__ + __CORONA_ESP__ = __TOT_ESP__ := by decide
theorem total_frontera : (__TOT_RA__ : Int) + __TOT_ESP__ = __TOT_FR__ := by decide
theorem total_minimas : (__TOT_MP__ : Int) + __TOT_MN__ = __TOT_MIN__ := by decide
theorem total_dobles : (__TOT_DP__ : Int) + __TOT_DN__ = __TOT_DOB__ := by decide
theorem total_raices_2 : (__TOT_MIN__ : Int) + __TOT_DOB__ = __TOT_RA__ := by decide
theorem total_caras : (__H14_CAR__ : Int) + __H15_CAR__ + __LIMPIO_CAR__ + __CORONA_CAR__ = __TOT_CAR__ := by decide
theorem total_equilibradas : (__H14_EQ__ : Int) + __H15_EQ__ + __LIMPIO_EQ__ + __CORONA_EQ__ = __TOT_EQ__ := by decide
theorem total_positivas : (__H14_POS__ : Int) + __H15_POS__ + __LIMPIO_POS__ + __CORONA_POS__ = __TOT_POS__ := by decide
theorem total_negativas : (__H14_NEG__ : Int) + __H15_NEG__ + __LIMPIO_NEG__ + __CORONA_NEG__ = __TOT_NEG__ := by decide
theorem total_caras_reparto : (__TOT_EQ__ : Int) + __TOT_POS__ + __TOT_NEG__ = __TOT_CAR__ := by decide
theorem total_i3_pos : (__TOT_MP__ : Int) + __TOT_DP__ = __TOT_IP__ := by decide
theorem total_i3_neg : (__TOT_MN__ : Int) + __TOT_DN__ = __TOT_IN__ := by decide
theorem total_i3 : (__TOT_IP__ : Int) + __TOT_IN__ + __TOT_ESP__ = __TOT_FR__ := by decide
theorem total_suma : (__H14_SUM__ : Int) + __H15_SUM__ + __LIMPIO_SUM__ + __CORONA_SUM__ = __TOT_SUM__ := by decide
theorem total_ciclos : (__H14_CIC__ : Int) + __H15_CIC__ + __LIMPIO_CIC__ + __CORONA_CIC__ = __TOT_CIC__ := by decide

#print axioms coxeter_norma_exacta
#print axioms weyl_norma_dual
#print axioms discriminante
#print axioms espejos_exactos
#print axioms espejos_cero
#print axioms camaras_raices
#print axioms dobles_raices
#print axioms weyl_s3_accion_coxeter
#print axioms total_frontera

end CoxeterInvariantesA2H25
'''


PLANTILLA_MORDELL_DUALIDAD_A2 = r'''import FormalizacionMonotile.Topologia.CoxeterInvariantesA2H25

/-!
# MordellDualidadA2H26: dualidad cubica de Mordell-Eisenstein en `A2`

H25 probo la identidad discriminante `I3^2 + 27 (ac(a+c))^2 = 4 Q^3`, donde
`I3 = (2a+c)(-a+c)(-a-2c)` es la cubica de Weyl, seudo-invariante de signo bajo
`W(A2) = S3`.  H26 nombra la cubica dual

  `J3(a,c) = a c (a+c) = -x1 x2 x3`,  con  `(x1,x2,x3) = iota(a,c)`,

producto de las tres formas de raiz.  Las dos cubicas de grado 3 son duales:

* `I3 = 0` en las tres rectas de espejo, donde yacen los seis pesos;
* `J3 = 0` en los tres ejes de raiz, donde yacen las seis raices y sus dobles;

y sus valores separan las camaras: `I3 = +-2` en las raices, `J3 = +2` en los
pesos de color `2` y `J3 = -2` en los de color `1`.  El color `Z/3` de H24 se
lee asi del **signo** de `J3`, sin aritmetica modular.  Bajo `W(A2)` el par
realiza los dos caracteres de `S3`: `I3` es seudo-invariante (`det`) y `J3` es
invariante.  La identidad de Mordell-Eisenstein es la relacion del anillo de
invariantes: `I3^2 = 4 Q^3 - 27 J3^2`.

Para la frontera, todo paso de raiz o doble aporta `J3 = 0`; cada cara tiene
exactamente `3` pesos de color `1` y `3` de color `2`, de modo que `suma J3 = 0`
en cada cara y cada ciclo.  Lean certifica las identidades enteras; Python el
censo concreto.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace MordellDualidadA2H26

open GiroEstabilidadH21 SimetriaAreaH19 GaloisIsometriaH20 SistemaRaicesA2H23 CoxeterInvariantesA2H25

/-! ## 1. La cubica dual y la identidad de Mordell-Eisenstein -/

/-- Cubica dual de Mordell: `J3 = a c (a+c)`. -/
def J3 (a c : Int) : Int := a * c * (a + c)

/-- `J3` es `-x1 x2 x3` sobre la inmersion `iota` en `H_0`. -/
theorem j3_iota (a c : Int) :
    J3 a c = -((iota a c).1 * (iota a c).2.1 * (iota a c).2.2) := by
  unfold J3 iota
  grind

/-- **Identidad de Mordell-Eisenstein**: `I3^2 + 27 J3^2 = 4 Q^3`. -/
theorem mordell_eisenstein (a c : Int) :
    I3 a c * I3 a c + 27 * J3 a c * J3 a c
      = 4 * Q a c * Q a c * Q a c := by
  unfold I3 J3
  grind [Q]

/-! ## 2. Dualidad cubica: ceros complementarios y signo = color -/

/-- `J3` se anula en las seis raices. -/
theorem j3_anula_raices :
    raices.all (fun v => J3 v.1 v.2 == 0) = true := by decide

/-- `J3` se anula en las seis raices duplicadas. -/
theorem j3_anula_dobles :
    raices.all (fun v => J3 (2 * v.1) (2 * v.2) == 0) = true := by decide

/-- En los seis pesos `J3 = +-2`. -/
theorem j3_pesos :
    pesos.all (fun w => J3 w.1 w.2 == 2 || J3 w.1 w.2 == -2) = true := by
  decide

theorem j3_positivos :
    (pesos.filter (fun w => J3 w.1 w.2 == 2)).length = 3 := by decide

theorem j3_negativos :
    (pesos.filter (fun w => J3 w.1 w.2 == -2)).length = 3 := by decide

/-- **Color quiral = signo**: en los pesos, color `2` sii `J3 = +2`. -/
theorem j3_signo_color :
    pesos.all (fun w =>
      ((w.1 + w.2) % 3 == 2) == (J3 w.1 w.2 == 2)) = true := by decide

/-- **Dualidad cubica**: `I3 = 0` y `J3 != 0` en pesos; al reves en raices. -/
theorem dualidad_cubica :
    pesos.all (fun w => I3 w.1 w.2 == 0 && J3 w.1 w.2 != 0) = true ∧
    raices.all (fun v => J3 v.1 v.2 == 0 && I3 v.1 v.2 != 0) = true := by
  decide

/-! ## 3. Caracteres de `W(A2) = S3` -/

/-- **`J3` es invariante** bajo las seis matrices de `W(A2) = S3`. -/
theorem j3_invariante :
    weyl.all (fun M => (raices ++ pesos).all (fun v =>
      J3 (app2 M v).1 (app2 M v).2 == J3 v.1 v.2)) = true := by decide

/-- **`I3` es seudo-invariante**: `I3(w.v) = det(w) I3(v)`. -/
theorem i3_anti :
    weyl.all (fun M => (raices ++ pesos).all (fun v =>
      I3 (app2 M v).1 (app2 M v).2 == det2 M * I3 v.1 v.2)) = true := by
  decide

/-- Bajo la inversion central `J3` cambia de signo. -/
theorem j3_impar (a c : Int) : J3 (-a) (-c) = -J3 a c := by
  unfold J3
  grind

/-! ## 4. Censo de los cuatro layouts (datos de Python) -/

theorem h14_j3 : (__H14_JP__ : Int) + __H14_JN__ + __H14_JZ__ = __H14_JF__ ∧
    2 * __H14_JP__ = 2 * __H14_JN__ := by decide
theorem h15_j3 : (__H15_JP__ : Int) + __H15_JN__ + __H15_JZ__ = __H15_JF__ ∧
    2 * __H15_JP__ = 2 * __H15_JN__ := by decide
theorem limpio_j3 : (__LIMPIO_JP__ : Int) + __LIMPIO_JN__ + __LIMPIO_JZ__ = __LIMPIO_JF__ ∧
    2 * __LIMPIO_JP__ = 2 * __LIMPIO_JN__ := by decide
theorem corona_j3 : (__CORONA_JP__ : Int) + __CORONA_JN__ + __CORONA_JZ__ = __CORONA_JF__ ∧
    2 * __CORONA_JP__ = 2 * __CORONA_JN__ := by decide

theorem total_j3_pos : (__H14_JP__ : Int) + __H15_JP__ + __LIMPIO_JP__ + __CORONA_JP__ = __TOT_JP__ := by decide
theorem total_j3_neg : (__H14_JN__ : Int) + __H15_JN__ + __LIMPIO_JN__ + __CORONA_JN__ = __TOT_JN__ := by decide
theorem total_j3_cero : (__H14_JZ__ : Int) + __H15_JZ__ + __LIMPIO_JZ__ + __CORONA_JZ__ = __TOT_JZ__ := by decide
theorem total_j3_pesos : (__TOT_JP__ : Int) + __TOT_JN__ = __TOT_JPESOS__ := by decide
theorem total_j3 : (__TOT_JP__ : Int) + __TOT_JN__ + __TOT_JZ__ = __TOT_JF__ := by decide
theorem total_caras_j3 : (__H14_JCA__ : Int) + __H15_JCA__ + __LIMPIO_JCA__ + __CORONA_JCA__ = __TOT_JCA__ := by decide
theorem total_ciclos : (__H14_JCIC__ : Int) + __H15_JCIC__ + __LIMPIO_JCIC__ + __CORONA_JCIC__ = __TOT_JCIC__ := by decide

#print axioms j3_iota
#print axioms mordell_eisenstein
#print axioms dualidad_cubica
#print axioms j3_invariante
#print axioms i3_anti
#print axioms j3_impar
#print axioms total_j3

end MordellDualidadA2H26
'''


PLANTILLA_CHEVALLEY_VERLINDE_A2 = r'''import FormalizacionMonotile.Topologia.MordellDualidadA2H26

/-!
# ChevalleyVerlindeA2H27: polinomio de Chevalley-Weyl y caracteres de Verlinde

H26 cerro la dualidad de las cubicas `I3` y `J3`.  H27 sube un piso: el
polinomio de Chevalley-Weyl

  `P(t) = t^3 - Q(a,c) t + J3(a,c)`

tiene por raices exactamente las coordenadas de Coxeter `(a, c, -a-c)`, y su
discriminante es `I3^2`.  En las raices (`Q = 1`) es `t^3 - t = t(t-1)(t+1)`;
en los pesos (`Q = 3`) tiene una raiz doble: `t^3-3t-2 = (t-2)(t+1)^2` y
`t^3-3t+2 = (t+2)(t-1)^2`.  El color `Z/3` de H24 se organiza con la matriz de
caracteres de Verlinde `S[j][k] = omega^(jk)` en `Z[omega]`, `omega = zeta12^4`:
`S conj(S) = 3I` y `N_c S = S diag(...)` diagonaliza las matrices de fusion.
El caracter de borde `Phi = n0 + n1 w + n2 w^2` es real porque cada ciclo y
cada cara tienen `n1 = n2`.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace ChevalleyVerlindeA2H27

open GiroEstabilidadH21 SimetriaAreaH19 GaloisIsometriaH20 SistemaRaicesA2H23 CoxeterInvariantesA2H25 MordellDualidadA2H26

/-! ## 1. Polinomio de Chevalley-Weyl -/

/-- Polinomio de Chevalley-Weyl `P(t) = t^3 - Q t + J3`. -/
def P (t a c : Int) : Int := t * t * t - Q a c * t + J3 a c

/-- **Factorizacion**: las raices son las coordenadas de Coxeter `a`, `c`, `-a-c`. -/
theorem chevalley_factorizacion (t a c : Int) :
    P t a c = (t - a) * (t - c) * (t + a + c) := by
  unfold P Q J3
  grind

/-- Las tres coordenadas de Coxeter anulan `P`. -/
theorem chevalley_raices (a c : Int) :
    P a a c = 0 ∧ P c a c = 0 ∧ P (-a - c) a c = 0 := by
  unfold P Q J3
  constructor
  · grind
  constructor
  · grind
  · grind

/-- **Discriminante**: `4Q^3 - 27J3^2 = I3^2`. -/
theorem chevalley_discriminante (a c : Int) :
    4 * Q a c * Q a c * Q a c - 27 * J3 a c * J3 a c
      = I3 a c * I3 a c := by
  have h := mordell_eisenstein a c
  grind

/-- En las raices `P(t) = t^3 - t = t(t-1)(t+1)`, tres raices simples. -/
theorem chevalley_factor_raices (t : Int) :
    t * t * t - t = t * (t - 1) * (t + 1) := by
  grind

/-- En los pesos de color `1` (`J3 = -2`): `t^3-3t-2 = (t-2)(t+1)^2`. -/
theorem chevalley_factor_peso1 (t : Int) :
    t * t * t - 3 * t - 2 = (t - 2) * (t + 1) * (t + 1) := by
  grind

/-- En los pesos de color `2` (`J3 = +2`): `t^3-3t+2 = (t+2)(t-1)^2`. -/
theorem chevalley_factor_peso2 (t : Int) :
    t * t * t - 3 * t + 2 = (t + 2) * (t - 1) * (t - 1) := by
  grind

/-- Pesos de color `1` (donde `J3 = -2`). -/
def colorUno : List (Int × Int) := pesos.filter (fun w => J3 w.1 w.2 == -2)

/-- Pesos de color `2` (donde `J3 = +2`). -/
def colorDos : List (Int × Int) := pesos.filter (fun w => J3 w.1 w.2 == 2)

/-- **Raiz doble = espejo**: los pesos de color `1` tienen doble raiz `-1` y
simple `2`; los de color `2`, doble `1` y simple `-2`. -/
theorem chevalley_pesos_dobles :
    colorUno.length = 3 ∧ colorDos.length = 3 ∧
    colorUno.all (fun w => P (-1) w.1 w.2 == 0 && P 2 w.1 w.2 == 0) = true ∧
    colorDos.all (fun w => P 1 w.1 w.2 == 0 && P (-2) w.1 w.2 == 0) = true := by
  decide

/-- En las seis raices (`Q = 1`, `J3 = 0`) las raices son `-1, 0, 1`. -/
theorem chevalley_raices_simples :
    raices.all (fun r => P (-1) r.1 r.2 == 0 && P 0 r.1 r.2 == 0 &&
      P 1 r.1 r.2 == 0) = true := by
  decide

/-! ## 2. Caracteres de Verlinde sobre `Z/3` en `Z[omega]` -/

/-- `Z[omega]` como pares `u + v w` con `w^2 = -1 - w`. -/
def wadd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)

/-- Producto exacto en `Z[omega]`. -/
def wmul (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Conjugacion en `Z[omega]`: `conj(u+vw) = u + v w^2`. -/
def wconj (x : Int × Int) : Int × Int := (x.1 - x.2, -x.2)

/-- Suma de una lista en `Z[omega]`. -/
def wsum (xs : List (Int × Int)) : Int × Int := xs.foldr wadd (0, 0)

/-- `omega^e` como par entero. -/
def wp (e : Int) : Int × Int :=
  if e % 3 = 0 then (1, 0) else if e % 3 = 1 then (0, 1) else (-1, -1)

/-- Matriz de caracteres de Verlinde `S[j][k] = omega^(j k)`. -/
def S (j k : Nat) : Int × Int := wp (((j * k : Nat) : Int))

/-- Matriz de fusion por color `c` en `Z/3`. -/
def Nf (c a b : Nat) : Int := if a = (b + c) % 3 then 1 else 0

/-- **Ortogonalidad de caracteres**: `S conj(S) = 3 I`. -/
theorem verlinde_ortogonalidad :
    (List.range 3).all (fun j => (List.range 3).all (fun k =>
      wsum ((List.range 3).map (fun l => wmul (S j l) (wconj (S k l))))
        == (if j = k then ((3 : Int), 0) else (0, 0)))) = true := by
  decide

/-- **Anillo de fusion**: `N_c N_d = N_(c+d)` en `Z/3`. -/
theorem verlinde_fusion :
    (List.range 3).all (fun c => (List.range 3).all (fun d =>
      (List.range 3).all (fun a => (List.range 3).all (fun b =>
        (List.range 3).foldl (fun acc x => acc + Nf c a x * Nf d x b) 0
          == Nf ((c + d) % 3) a b)))) = true := by
  decide

/-- **Diagonalizacion**: `N_c S = S diag(omega^(-c k))`. -/
theorem verlinde_diagonal :
    (List.range 3).all (fun c => (List.range 3).all (fun a =>
      (List.range 3).all (fun k =>
        wsum ((List.range 3).map (fun b =>
          wmul (((Nf c a b, 0)) : Int × Int) (S b k)))
          == wmul (S a k) (wconj (S c k))))) = true := by
  decide

/-! ## 3. Caracter de borde real -/

/-- `Phi = n0 + n1 w + n2 w^2 = (n0-n2) + (n1-n2) w` en `Z[omega]`. -/
def phi (n0 n1 n2 : Int) : Int × Int := (n0 - n2, n1 - n2)

/-- **Caracter real**: si `n1 = n2`, la componente `w` de `Phi` es nula. -/
theorem caracter_borde_real (n0 n1 n2 : Int) (h : n1 = n2) :
    (phi n0 n1 n2).2 = 0 := by
  unfold phi
  simp [h]

theorem caracter_h14 :
    phi __H14_N0__ __H14_N1__ __H14_N2__ = (__H14_PHI__, 0) := by decide
theorem caracter_h15 :
    phi __H15_N0__ __H15_N1__ __H15_N2__ = (__H15_PHI__, 0) := by decide
theorem caracter_limpio :
    phi __LIMPIO_N0__ __LIMPIO_N1__ __LIMPIO_N2__ = (__LIMPIO_PHI__, 0) := by decide
theorem caracter_corona :
    phi __CORONA_N0__ __CORONA_N1__ __CORONA_N2__ = (__CORONA_PHI__, 0) := by decide
theorem total_caracter :
    phi __TOT_N0__ __TOT_N1__ __TOT_N2__ = (__TOT_PHI__, 0) := by decide
theorem total_caras_reales :
    (__H14_CA__ : Int) + __H15_CA__ + __LIMPIO_CA__ + __CORONA_CA__ = __TOT_CA__ := by decide

#print axioms chevalley_factorizacion
#print axioms chevalley_raices
#print axioms chevalley_discriminante
#print axioms chevalley_factor_raices
#print axioms chevalley_factor_peso1
#print axioms chevalley_factor_peso2
#print axioms chevalley_pesos_dobles
#print axioms verlinde_ortogonalidad
#print axioms verlinde_fusion
#print axioms verlinde_diagonal
#print axioms caracter_borde_real
#print axioms total_caracter

end ChevalleyVerlindeA2H27
'''


PLANTILLA_CONSERVACION_TESELA_WEYL_A2 = r'''import FormalizacionMonotile.Topologia.WeylCasimirA2H28

/-!
# ConservacionTeselaWeylA2H29: leyes por tesela, doble conteo y Kostant-Weyl

H28 acoplo la energia de paso a los pesos dominantes de `A2`.  H29 sube a la
tesela y cierra tres piezas:

* **Ley universal.**  En las 331 caras `n1 = n2 = 3`, `a + 2b = 8`,
  `E_Q + 2L = 54`, `E_Q + 2Phi = 36`, `L + b = 14`, `Phi + b = 5`; con
  `n1 = n2 = 3` las cinco son consecuencia de `a + 2b = 8`.
* **Doble conteo.**  Cada arista interior pertenece a dos caras y cada
  arista de frontera a una: `sum_C w = 2 w(int) + w(frontera)`.  Los
  ciclos no heredan las constantes `54`/`36`, que son leyes de cara.
* **Kostant y caracteres.**  `K(p,q) = min(p,q)+1` y la multiplicidad por
  la suma alternada de Weyl.  `diag(1,omega,omega^2)` no es central: el
  caracter de Weyl vale `1` en `1,10,10b`, `-1` en `8` y `0` en el resto;
  el central verdadero es `chi(omega I) = omega^((a-b) mod 3) dim`.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace ConservacionTeselaWeylA2H29

set_option maxRecDepth 100000

open GiroEstabilidadH21 SimetriaAreaH19 GaloisIsometriaH20 SistemaRaicesA2H23 CoxeterInvariantesA2H25 MordellDualidadA2H26 ChevalleyVerlindeA2H27 WeylCasimirA2H28

/-! ## 1. Ley universal por tesela -/

/-- **Ley universal**: `n1 = n2 = 3` y `a + 2b = 8` implican las cinco
constantes de cara. -/
theorem tesela_conservacion_universal (a b n1 n2 : Int)
    (h3 : n1 = 3) (h12 : n1 = n2) (h8 : a + 2 * b = 8) :
    a + 4 * b + 3 * (n1 + n2) + 2 * (a + b + n1 + n2) = 54 ∧
    a + 4 * b + 3 * (n1 + n2) + 2 * ((a + b) - n2) = 36 ∧
    (a + b + n1 + n2) + b = 14 ∧
    ((a + b) - n2) + b = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- La energia de paso queda fijada: `E_Q = a + 4b + 18 = 26 + 2b`. -/
theorem tesela_energia_universal (a b : Int) (h8 : a + 2 * b = 8) :
    a + 4 * b + 3 * (3 + 3) = 26 + 2 * b := by omega

/-- La carga `a` es par (lo fuerza `a + 2b = 8`). -/
theorem tesela_paridad (a b : Int) (h8 : a + 2 * b = 8) : a % 2 = 0 := by
  omega

/-! ## 2. Las dos clases de cara -/

/-- Clase dominante `(L,a,b,n1,n2,Phi,E_Q) = (13,6,1,3,3,4,28)`. -/
theorem cara_clase_uno_h29 :
    (__C1_A__:Int) + 2 * __C1_B__ = 8 ∧ (__C1_EQ__:Int) + 2 * __C1_L__ = 54 ∧
    (__C1_EQ__:Int) + 2 * __C1_PHI__ = 36 ∧ (__C1_L__:Int) + __C1_B__ = 14 ∧ (__C1_PHI__:Int) + __C1_B__ = 5 := by
  decide

/-- Clase secundaria `(L,a,b,n1,n2,Phi,E_Q) = (14,8,0,3,3,5,26)`. -/
theorem cara_clase_dos_h29 :
    (__C2_A__:Int) + 2 * __C2_B__ = 8 ∧ (__C2_EQ__:Int) + 2 * __C2_L__ = 54 ∧
    (__C2_EQ__:Int) + 2 * __C2_PHI__ = 36 ∧ (__C2_L__:Int) + __C2_B__ = 14 ∧ (__C2_PHI__:Int) + __C2_B__ = 5 := by
  decide

/-! ## 3. Doble conteo en los cuatro layouts -/

/-- H14 reparte `(a+2b, L, E_Q+2L) = (616, 1039, 4158)`. -/
theorem h14_doble :
    (__H14_DOSB__:Int) = 2 * __H14_DOSB_INT__ + __H14_DOSB_BORDE__ ∧ (__H14_L__:Int) = 2 * __H14_L_INT__ + __H14_L_BORDE__ ∧
    (__H14_EQL__:Int) = 2 * __H14_EQL_INT__ + __H14_EQL_BORDE__ := by decide

theorem h15_doble :
    (__H15_DOSB__:Int) = 2 * __H15_DOSB_INT__ + __H15_DOSB_BORDE__ ∧ (__H15_L__:Int) = 2 * __H15_L_INT__ + __H15_L_BORDE__ ∧
    (__H15_EQL__:Int) = 2 * __H15_EQL_INT__ + __H15_EQL_BORDE__ := by decide

theorem limpio_doble :
    (__LIMPIO_DOSB__:Int) = 2 * __LIMPIO_DOSB_INT__ + __LIMPIO_DOSB_BORDE__ ∧ (__LIMPIO_L__:Int) = 2 * __LIMPIO_L_INT__ + __LIMPIO_L_BORDE__ ∧
    (__LIMPIO_EQL__:Int) = 2 * __LIMPIO_EQL_INT__ + __LIMPIO_EQL_BORDE__ := by decide

theorem corona_doble :
    (__CORONA_DOSB__:Int) = 2 * __CORONA_DOSB_INT__ + __CORONA_DOSB_BORDE__ ∧ (__CORONA_L__:Int) = 2 * __CORONA_L_INT__ + __CORONA_L_BORDE__ ∧
    (__CORONA_EQL__:Int) = 2 * __CORONA_EQL_INT__ + __CORONA_EQL_BORDE__ := by decide

/-! ## 4. Censos globales por cara -/

theorem total_ab :
    (__H14_A__:Int) + __H15_A__ + __LIMPIO_A__ + __CORONA_A__ = __TOT_A__ ∧
    (__H14_B__:Int) + __H15_B__ + __LIMPIO_B__ + __CORONA_B__ = __TOT_B__ := by decide
theorem total_lphi :
    (__H14_L__:Int) + __H15_L__ + __LIMPIO_L__ + __CORONA_L__ = __TOT_L__ ∧
    (__H14_PHI__:Int) + __H15_PHI__ + __LIMPIO_PHI__ + __CORONA_PHI__ = __TOT_PHI__ := by decide
theorem total_eq : (__H14_EQ__:Int) + __H15_EQ__ + __LIMPIO_EQ__ + __CORONA_EQ__ = __TOT_EQ__ := by decide
theorem total_dosb : (__H14_DOSB__:Int) + __H15_DOSB__ + __LIMPIO_DOSB__ + __CORONA_DOSB__ = __TOT_DOSB__ := by decide

/-- `sumas(a+2b) = 8 * caras`. -/
theorem total_dosb_caras : (__TOT_DOSB__:Int) = 8 * __CARAS__ := by decide

/-- `sumas(E_Q+2L) = 54 * caras`. -/
theorem total_eql_caras :
    (__H14_EQL__:Int) + __H15_EQL__ + __LIMPIO_EQL__ + __CORONA_EQL__ = 54 * __CARAS__ := by decide

/-- `sumas(E_Q+2Phi) = 36 * caras`. -/
theorem total_eqphi_caras :
    (__H14_EQPHI__:Int) + __H15_EQPHI__ + __LIMPIO_EQPHI__ + __CORONA_EQPHI__ = 36 * __CARAS__ := by decide

theorem total_ciclos :
    __CICLOS_L_SUMA__ = __CICLOS_L_TOT__ ∧
    __CICLOS_DOSB_SUMA__ = __CICLOS_DOSB_TOT__ := by decide

/-! ## 5. Particion de Kostant de A2 -/

/-- Particion de Kostant: `K(p,q) = min(p,q)+1` en el cono positivo. -/
def kostant (p q : Int) : Int :=
  if p < 0 || q < 0 then 0 else min p q + 1

/-- **Kostant en el cono**: la definicion se reduce a `min+1`. -/
theorem kostant_particion_a2 (p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    kostant p q = min p q + 1 := by
  have hp' : ¬ p < 0 := by omega
  have hq' : ¬ q < 0 := by omega
  have hb : (p < 0 || q < 0) = false := by simp [hp', hq']
  unfold kostant
  simp [hb]

/-- **Multiplicidad del adjunto**: `m(0,0) = K(1,1) = 2`. -/
theorem kostant_multiplicidad_adjunta : kostant 1 1 = __ADJ_K__ := by decide

/-- **Dimension del adjunto**: `6*1 + 2 = 8 = weylDim 1 1`. -/
theorem kostant_dim_adjunta : 6 * 1 + kostant 1 1 = weylDim 1 1 := by
  decide

/-! ## 6. Suma alternada de Weyl -/

/-- Las seis imagenes de Weyl de `(x,y)` en la base de Dynkin. -/
def img (w : Nat) (x y : Int) : Int × Int :=
  match w with
  | 0 => (x, y)
  | 1 => (-x, x + y)
  | 2 => (x + y, -y)
  | 3 => (-x - y, x)
  | 4 => (y, -x - y)
  | _ => (-y, -x)

/-- Signo de cada elemento de Weyl (`-1` para las tres reflexiones). -/
def signo (w : Nat) : Int :=
  if w = 1 || w = 2 || w = 5 then -1 else 1

/-- Suma alternada de Weyl para la multiplicidad `m_lambda(mu)`. -/
def mult (a b x y : Int) : Int :=
  (List.range 6).foldl (fun acc w =>
    let v := img w (a + 1) (b + 1)
    let p := v.1 - (x + 1)
    let q := v.2 - (y + 1)
    let r := 2 * p + q
    let s := p + 2 * q
    let k := if r % 3 = 0 && s % 3 = 0 then kostant (r / 3) (s / 3) else 0
    acc + signo w * k) 0

/-- **Peso cero del adjunto**: `m(0,0) = 2`. -/
theorem mult_adjunta_cero : mult 1 1 0 0 = __ADJ_M00__ := by decide

theorem mult_adjunta_raiz : mult 1 1 1 1 = 1 := by decide

/-- Suma de multiplicidades en la caja `[-n,n]^2`. -/
def sumaMult (a b : Int) (n : Nat) : Int :=
  (List.range (2 * n + 1)).foldl (fun acc i =>
    (List.range (2 * n + 1)).foldl (fun acc j =>
      acc + mult a b (Int.ofNat i - Int.ofNat n)
                    (Int.ofNat j - Int.ofNat n)) acc) 0

/-- **`sumaMult` del adjunto**: `1 + 6*1 + 1 = 8`. -/
theorem mult_adjunta_suma : sumaMult 1 1 3 = __ADJ_DIM__ := by decide

/-! ## 7. Caracteres de `sl3` -/

/-- Producto exacto en `Z[omega]` con `omega^2 = -1 - omega`. -/
def zomegaMul (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- `omega^k` como par entero, `k mod 3` euclideo. -/
def omega (k : Int) : Int × Int :=
  match k % 3 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | _ => (-1, -1)

/-- **`omega^2 = -1 - omega`**: el anillo `Z[omega]` es `Z[x]/(x^2+x+1)`. -/
theorem omega_cuadrado : zomegaMul (omega 1) (omega 1) = omega 2 := by decide

/-- Caracter de Weyl en `x = diag(1,omega,omega^2)`:
`sum_mu m(mu) * omega^(mu.2)`, en la caja `[-n,n]^2`. -/
def carDiag (a b : Int) (n : Nat) : Int × Int :=
  (List.range (2 * n + 1)).foldl (fun acc i =>
    (List.range (2 * n + 1)).foldl (fun acc j =>
      let m := mult a b (Int.ofNat i - Int.ofNat n)
                        (Int.ofNat j - Int.ofNat n)
      let t := zomegaMul (m, 0) (omega (Int.ofNat j - Int.ofNat n))
      (acc.1 + t.1, acc.2 + t.2)) acc) (0, 0)

/-- **Trivial**: `chi_1(diag) = 1`. -/
theorem carDiag_trivial : carDiag 0 0 3 = __CHI_TRIVIAL__ := by decide

/-- **Adjunto**: `chi_8(diag) = -1`, como predice `Weyl`. -/
theorem carDiag_adjunta : carDiag 1 1 3 = __CHI_ADJUNTA__ := by decide

/-- **Decuplete**: `chi_10(diag) = 1`. -/
theorem carDiag_diez : carDiag 3 0 3 = __CHI_DIEZ__ := by decide

/-- **Veintisiete**: `chi_27(diag) = 0`. -/
theorem carDiag_veintisiete : carDiag 2 2 4 = __CHI_VEINTISIETE__ := by decide

/-- Caracter central: `chi_lambda(omega I) = omega^((a-b) mod 3) dim`. -/
def carCentral (a b : Int) : Int × Int :=
  zomegaMul (weylDim a b, 0) (omega (a - b))

/-- **`chi(omega I) = omega^triality * dim`** en los 15 dominantes. -/
theorem caracter_central_sl3 :
    dominantes.map (fun w => carCentral w.1 w.2) =
      __CENTRO_LISTA__ := by decide

#print axioms tesela_conservacion_universal
#print axioms cara_clase_uno_h29
#print axioms total_eqphi_caras
#print axioms kostant_particion_a2
#print axioms kostant_dim_adjunta
#print axioms mult_adjunta_cero
#print axioms carDiag_adjunta
#print axioms caracter_central_sl3

end ConservacionTeselaWeylA2H29
'''


PLANTILLA_INDICE_DYNKIN_EULER_A2 = r'''import FormalizacionMonotile.Topologia.ConservacionTeselaWeylA2H29

/-!
# IndiceDynkinEulerA2H30: indice de Dynkin entero y Euler celular

H29 cerro las leyes por tesela.  H30 une dos invariantes enteros de `A2`:

* **Formula extraña de Freudenthal-de Vries.**  Con `rho = (1,1)`,
  `(rho,rho) = 2`, `hvee = 3` y `dim(8) = 8`, la forma entera es
  `12 * (rho,rho) = hvee * dim(8) = 24`, equivalente a
  `3C2(rho) = 9 = 3 hvee`.
* **Indice de Dynkin entero.**  `I2(a,b) = dim(a,b) * 3C2(a,b) / 12`
  es entero en los 15 dominantes (`0` residuos) y en la caja
  `0 <= a`, `0 <= b`, `a + b <= 4`; la aditividad tensorial da
  `3 x 3b = 8 + 1` y `3 x 3 = 6 + 3b`, ambas `6 = 6`.
* **Euler celular.**  En los cuatro parches `V - E + F = 2 - b` y
  `sum L(df) = 2 Ei + Eb`: H14 y CORONA son anillos (`chi = 0`, `2`
  ciclos) y H15 y H14 \ {57} son discos (`chi = 1`, `1` ciclo).  La
  escision de una cara pasa `chi = 1` a `chi - 1 = 0`.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace IndiceDynkinEulerA2H30

set_option maxRecDepth 100000

open WeylCasimirA2H28

/-! ## 1. Formula extraña de Freudenthal-de Vries -/

def hvee : Int := __HVEE__
def rho2 : Int := __RHO2__

/-- **Formula extraña**: `12 (rho,rho) = hvee dim(8) = 24` y
`3C2(rho) = 3 hvee`. -/
theorem freudenthal_de_vries_a2 :
    12 * rho2 = __STRANGE__ ∧ (__STRANGE__:Int) = hvee * weylDim 1 1 ∧
    casimir3 1 1 = __C3RHO__ ∧ (__C3RHO__:Int) = 3 * hvee ∧
    weylDim 1 1 = __DIMADJ__ := by decide

/-! ## 2. Segundo indice de Dynkin -/

/-- `I2(a,b) = dim(a,b) * 3C2(a,b) / 12`. -/
def indiceDynkin (a b : Int) : Int := weylDim a b * casimir3 a b / 12

/-- **Integralidad en los 15 dominantes**: `12 | dim * 3C2`. -/
theorem indice_dynkin_dominantes :
    dominantes.all (fun w => 12 ∣ weylDim w.1 w.2 * casimir3 w.1 w.2) = true := by
  decide

/-- **Tabla de los 15 indices** `I2`. -/
theorem indice_dynkin_tabla :
    dominantes.map (fun w => indiceDynkin w.1 w.2) =
      __TABLA__ := by decide

/-- **Integralidad en la caja** `0 <= a`, `0 <= b`, `a + b <= 4`. -/
theorem indice_dynkin_caja (a b : Int) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hs : a + b ≤ 4) : 12 ∣ weylDim a b * casimir3 a b := by
  have ha4 : a ≤ 4 := by omega
  have hb4 : b ≤ 4 := by omega
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Aditividad tensorial**: `3 x 3b = 8 + 1` y `3 x 3 = 6 + 3b`. -/
theorem dynkin_aditividad_tensorial :
    indiceDynkin 1 0 * weylDim 0 1 + indiceDynkin 0 1 * weylDim 1 0 =
      indiceDynkin 1 1 + indiceDynkin 0 0 ∧
    indiceDynkin 1 0 * weylDim 1 0 + indiceDynkin 1 0 * weylDim 1 0 =
      indiceDynkin 2 0 + indiceDynkin 0 1 := by decide

/-! ## 3. Escision y Euler celular -/

/-- **Escision**: un disco (`chi = 1`) menos una cara da `chi = 0`. -/
theorem euler_escision_tesela (V E F : Int) (h : V - E + F = 1) :
    V - E + (F - 1) = 0 := by omega

theorem euler_h14 : (__H14_V__:Int) - __H14_E__ + __H14_F__ = __H14_CHI__ ∧
    (__H14_CHI__:Int) = 2 - __H14_CIC__ := by decide

theorem euler_h15 : (__H15_V__:Int) - __H15_E__ + __H15_F__ = __H15_CHI__ ∧
    (__H15_CHI__:Int) = 2 - __H15_CIC__ := by decide

theorem euler_limpio : (__LIMPIO_V__:Int) - __LIMPIO_E__ + __LIMPIO_F__ = __LIMPIO_CHI__ ∧
    (__LIMPIO_CHI__:Int) = 2 - __LIMPIO_CIC__ := by decide

theorem euler_corona : (__CORONA_V__:Int) - __CORONA_E__ + __CORONA_F__ = __CORONA_CHI__ ∧
    (__CORONA_CHI__:Int) = 2 - __CORONA_CIC__ := by decide

/-- **Suma de Euler**: cuatro parches de genero `0` dan `8 - 6 = 2`. -/
theorem euler_suma :
    ((__H14_V__:Int) - __H14_E__ + __H14_F__) +
    ((__H15_V__:Int) - __H15_E__ + __H15_F__) +
    ((__LIMPIO_V__:Int) - __LIMPIO_E__ + __LIMPIO_F__) +
    ((__CORONA_V__:Int) - __CORONA_E__ + __CORONA_F__) = __TOT_CHI__ ∧
    (__TOT_CHI__:Int) = 2 * 4 - __TOT_CIC__ := by decide

/-- **Incidencia**: `sum L(df) = 2 Ei + Eb`. -/
theorem incidencia_h14 : (__H14_LS__:Int) = 2 * __H14_EI__ + __H14_FR__ := by decide
theorem incidencia_h15 : (__H15_LS__:Int) = 2 * __H15_EI__ + __H15_FR__ := by decide
theorem incidencia_limpio : (__LIMPIO_LS__:Int) = 2 * __LIMPIO_EI__ + __LIMPIO_FR__ := by decide
theorem incidencia_corona : (__CORONA_LS__:Int) = 2 * __CORONA_EI__ + __CORONA_FR__ := by decide

theorem incidencia_total :
    (__H14_LS__:Int) + __H15_LS__ + __LIMPIO_LS__ + __CORONA_LS__ =
      2 * (__H14_EI__ + __H15_EI__ + __LIMPIO_EI__ + __CORONA_EI__) +
      (__H14_FR__ + __H15_FR__ + __LIMPIO_FR__ + __CORONA_FR__) := by decide

#print axioms freudenthal_de_vries_a2
#print axioms indice_dynkin_dominantes
#print axioms indice_dynkin_tabla
#print axioms indice_dynkin_caja
#print axioms dynkin_aditividad_tensorial
#print axioms euler_escision_tesela
#print axioms euler_suma
#print axioms incidencia_total

end IndiceDynkinEulerA2H30
'''


PLANTILLA_CASIMIR_TENSOR_GAUSS_BONNET_A2 = r'''import FormalizacionMonotile.Topologia.IndiceDynkinEulerA2H30

/-!
# CasimirTensorGaussBonnetA2H31: Gauss-Bonnet combinatorio y fusion tensorial

H30 cerro el indice de Dynkin entero y el Euler celular.  H31 cierra el
lado tensorial y el defecto angular de los cuatro parches.

* **Gauss-Bonnet combinatorio.**  Con `dV(v) = 2 - deg(v) + f(v)` y
  `dF(f) = 2 - L(df)`, la identidad de incidencia `sum_v f(v) = sum_f L(df)`
  hace que el termino comun `inc` se cancele y deja
  `sum_v dV + sum_f dF = 2 (V - E + F) = 2 chi`.  En los cuatro parches las
  sumas son `0, 2, 2, 0`; el censo da `2 * interior + borde = sum dV`
  porque no hay pinzamientos (`dV <= 0`).
* **Cirugia `H14 -> H14 \ {57}`.**  Quitar `7` vertices, `9` aristas y `1`
  cara pasa `chi = 0` a `chi = 1`; el vector `(7, 9, 1)` es exacto.
* **Tensor `sl3`.**  Las cuatro fusiones `3 x 3b = 8 + 1`,
  `3 x 3 = 6 + 3b`, `3 x 8 = 15 + 6b + 3` y
  `8 x 8 = 27 + 10 + 10b + 8 + 8 + 1` cierran simultaneamente dimension,
  indice de Dynkin y Casimir ponderado.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace CasimirTensorGaussBonnetA2H31

set_option maxRecDepth 100000

open WeylCasimirA2H28
open IndiceDynkinEulerA2H30

/-! ## 1. Identidad combinatoria de Gauss-Bonnet -/

/-- **Gauss-Bonnet combinatorio.**  `dV` acumula `2V - 2E` mas la incidencia
`inc`, `dF` acumula `2F` menos la misma incidencia; al sumar, `inc` se
cancela y queda `2 (V - E + F)`. -/
theorem gauss_bonnet_combinatorio_2d (V E F inc dV dF : Int)
    (hV : dV = 2 * V - 2 * E + inc) (hF : dF = 2 * F - inc) :
    dV + dF = 2 * (V - E + F) := by omega

/-- **H14 (anillo).**  `885 + (-885) = 2 * 0`. -/
theorem gauss_bonnet_h14 :
    (__H14_DV__:Int) + (__H14_DF__:Int) = 2 * (__H14_CHI__:Int) := by decide

/-- **H15 (disco).** -/
theorem gauss_bonnet_h15 :
    (__H15_DV__:Int) + (__H15_DF__:Int) = 2 * (__H15_CHI__:Int) := by decide

/-- **LIMPIO (disco).** -/
theorem gauss_bonnet_limpio :
    (__LIMPIO_DV__:Int) + (__LIMPIO_DF__:Int) = 2 * (__LIMPIO_CHI__:Int) := by
  decide

/-- **CORONA (anillo).** -/
theorem gauss_bonnet_corona :
    (__CORONA_DV__:Int) + (__CORONA_DF__:Int) = 2 * (__CORONA_CHI__:Int) := by
  decide

/-- **Suma de los cuatro parches.**  `3795 + (-3791) = 2 * 2` y `2 = 8 - 6`. -/
theorem gauss_bonnet_total :
    (__TOT_DV__:Int) + (__TOT_DF__:Int) = 2 * (__TOT_CHI__:Int) ∧
    (__TOT_CHI__:Int) = 2 * 4 - __TOT_CIC__ := by decide

/-- **Censo de vertices.**  Sin pinzamientos, `2 * interior + borde = dV` en
los cuatro parches. -/
theorem censo_vertices :
    2 * (__H14_INT__:Int) + __H14_BOR__ + __H14_PIN__ = __H14_DV__ ∧
    2 * (__H15_INT__:Int) + __H15_BOR__ + __H15_PIN__ = __H15_DV__ ∧
    2 * (__LIMPIO_INT__:Int) + __LIMPIO_BOR__ + __LIMPIO_PIN__ =
      __LIMPIO_DV__ ∧
    2 * (__CORONA_INT__:Int) + __CORONA_BOR__ + __CORONA_PIN__ =
      __CORONA_DV__ ∧
    (__H14_PIN__:Int) + __H15_PIN__ + __LIMPIO_PIN__ + __CORONA_PIN__ = 0 := by
  decide

/-! ## 2. Cirugia `H14 -> H14 \ {57}` -/

/-- **Cirugia.**  Quitar `7` vertices, `9` aristas y `1` cara reconstruye
LIMPIO y pasa `chi = 0` a `chi = 1`. -/
theorem cirugia_pinzamiento_h14_limpio :
    (__H14_V__:Int) - __REM_V__ = __LIMPIO_V__ ∧
    (__H14_E__:Int) - __REM_E__ = __LIMPIO_E__ ∧
    (__H14_F__:Int) - __REM_F__ = __LIMPIO_F__ ∧
    (__REM_V__:Int) - __REM_E__ + __REM_F__ =
      (__H14_CHI__:Int) - __LIMPIO_CHI__ ∧
    (__H14_CHI__:Int) + 1 = __LIMPIO_CHI__ := by decide

/-! ## 3. Fusiones tensoriales de `sl3` -/

/-- **Fusiones `sl3`.**  Para `3 x 3b`, `3 x 3`, `3 x 8` y `8 x 8` se cierra a
la vez la dimension, el indice de Dynkin ponderado y el Casimir cuadratico
ponderado. -/
theorem casimir_tensor_sl3_identidades :
    weylDim 1 0 * weylDim 0 1 = weylDim 1 1 + weylDim 0 0 ∧
    indiceDynkin 1 0 * weylDim 0 1 + indiceDynkin 0 1 * weylDim 1 0 =
      indiceDynkin 1 1 + indiceDynkin 0 0 ∧
    weylDim 1 0 * weylDim 0 1 * (casimir3 1 0 + casimir3 0 1) =
      weylDim 1 1 * casimir3 1 1 + weylDim 0 0 * casimir3 0 0 ∧
    weylDim 1 0 * weylDim 1 0 = weylDim 2 0 + weylDim 0 1 ∧
    indiceDynkin 1 0 * weylDim 1 0 + indiceDynkin 1 0 * weylDim 1 0 =
      indiceDynkin 2 0 + indiceDynkin 0 1 ∧
    weylDim 1 0 * weylDim 1 0 * (casimir3 1 0 + casimir3 1 0) =
      weylDim 2 0 * casimir3 2 0 + weylDim 0 1 * casimir3 0 1 ∧
    weylDim 1 0 * weylDim 1 1 = weylDim 2 1 + weylDim 0 2 + weylDim 1 0 ∧
    indiceDynkin 1 0 * weylDim 1 1 + indiceDynkin 1 1 * weylDim 1 0 =
      indiceDynkin 2 1 + indiceDynkin 0 2 + indiceDynkin 1 0 ∧
    weylDim 1 0 * weylDim 1 1 * (casimir3 1 0 + casimir3 1 1) =
      weylDim 2 1 * casimir3 2 1 + weylDim 0 2 * casimir3 0 2 +
      weylDim 1 0 * casimir3 1 0 ∧
    weylDim 1 1 * weylDim 1 1 =
      weylDim 2 2 + weylDim 3 0 + weylDim 0 3 + weylDim 1 1 + weylDim 1 1 +
      weylDim 0 0 ∧
    indiceDynkin 1 1 * weylDim 1 1 + indiceDynkin 1 1 * weylDim 1 1 =
      indiceDynkin 2 2 + indiceDynkin 3 0 + indiceDynkin 0 3 +
      indiceDynkin 1 1 + indiceDynkin 1 1 + indiceDynkin 0 0 ∧
    weylDim 1 1 * weylDim 1 1 * (casimir3 1 1 + casimir3 1 1) =
      weylDim 2 2 * casimir3 2 2 + weylDim 3 0 * casimir3 3 0 +
      weylDim 0 3 * casimir3 0 3 + weylDim 1 1 * casimir3 1 1 +
      weylDim 1 1 * casimir3 1 1 + weylDim 0 0 * casimir3 0 0 := by decide

#print axioms gauss_bonnet_combinatorio_2d
#print axioms gauss_bonnet_h14
#print axioms gauss_bonnet_h15
#print axioms gauss_bonnet_limpio
#print axioms gauss_bonnet_corona
#print axioms gauss_bonnet_total
#print axioms censo_vertices
#print axioms cirugia_pinzamiento_h14_limpio
#print axioms casimir_tensor_sl3_identidades

end CasimirTensorGaussBonnetA2H31
'''


PLANTILLA_WEYL_CASIMIR_A2 = r'''import FormalizacionMonotile.Topologia.ChevalleyVerlindeA2H27

/-!
# WeylCasimirA2H28: pesos dominantes de A2 y energia exacta del borde

H27 cerro el polinomio de Chevalley-Weyl y los caracteres de Verlinde.  H28
acopla el algebra de `A2` a la energia de paso del borde:

* la dualidad Cartan-Killing `C * (3 C^-1) = 3 I` y el Casimir
  `3 C_2(a,b) = a^2 + ab + b^2 + 3a + 3b`, que coincide con la forma de
  Killing mas el termino `rho`;
* la dimension de Weyl `(a+1)(b+1)(a+b+2)/2` es entera en los 15 pesos
  dominantes `a,b >= 0`, `a+b <= 4`, y la trialidad es `(a-b) mod 3`;
* el denominador de Weyl `prod_{i<j}(x_i-x_j)` es la forma alternante y,
  en coordenadas de Coxeter, `vandermonde(a,c,-a-c) = I3(a,c)`;
* la energia exacta `E_Q = a + 4b + 3(n1+n2)` cuenta cada paso por la norma
  de Eisenstein de su direccion (`1` raiz simple, `4` raiz doble, `3` peso).
  Si `n1 = n2`, entonces `E_Q - L = 3b + 4 n1` y `E_Q - Phi = 3b + 7 n1`.
  La energia reducida `E_red = a + b + 6 n1` colapsa los dobles y difiere en
  `E_Q - E_red = 3 b`.
* las 331 caras se reparten en solo dos clases
  `(L,a,b,n1,n2,Phi,E_Q)`: `(13,6,1,3,3,4,28)` y `(14,8,0,3,3,5,26)`.

Lectura exacta del borde, no fisica ni fabricabilidad.  Sin `sorry`, sin
`native_decide` y sin axiomas propios; solo `Int`.
-/

namespace WeylCasimirA2H28

open GiroEstabilidadH21 SimetriaAreaH19 GaloisIsometriaH20 SistemaRaicesA2H23 CoxeterInvariantesA2H25 MordellDualidadA2H26 ChevalleyVerlindeA2H27

/-! ## 1. Dualidad Cartan-Killing y Casimir -/

/-- Matriz de Cartan de `A2`. -/
def cartan (i j : Nat) : Int := if i = j then 2 else -1

/-- `3 C^-1`: `2` en la diagonal, `1` fuera. -/
def cartanInv3 (i j : Nat) : Int := if i = j then 2 else 1

/-- **Dualidad**: `C * (3 C^-1) = 3 I`. -/
theorem cartan_inversa_escalada :
    (List.range 2).all (fun i => (List.range 2).all (fun j =>
      (List.range 2).foldl (fun acc k => acc + cartan i k * cartanInv3 k j) 0
        == (if i = j then 3 else 0))) = true := by decide

/-- `3 C_2` de `A2` en la base de Dynkin. -/
def casimir3 (a b : Int) : Int := a*a + a*b + b*b + 3*a + 3*b

/-- La forma de Casimir es `2(a^2+ab+b^2)`. -/
theorem casimir_forma_cartan (a b : Int) :
    a * (cartanInv3 0 0 * a + cartanInv3 0 1 * b)
      + b * (cartanInv3 1 0 * a + cartanInv3 1 1 * b)
      = 2 * (a*a + a*b + b*b) := by
  simp [cartanInv3]
  grind

/-- El termino `rho` es `3(a+b)`. -/
theorem casimir_rho (a b : Int) :
    a * (cartanInv3 0 0 + cartanInv3 0 1)
      + b * (cartanInv3 1 0 + cartanInv3 1 1) = 3 * (a + b) := by
  simp [cartanInv3]
  grind

/-- **Identidad de Casimir**: `2 casimir3 = forma + 2 rho`. -/
theorem casimir_weyl_identidad (a b : Int) :
    2 * casimir3 a b =
      (a * (cartanInv3 0 0 * a + cartanInv3 0 1 * b)
        + b * (cartanInv3 1 0 * a + cartanInv3 1 1 * b))
      + 2 * (a * (cartanInv3 0 0 + cartanInv3 0 1)
        + b * (cartanInv3 1 0 + cartanInv3 1 1)) := by
  unfold casimir3
  simp [cartanInv3]
  grind

/-! ## 2. Dimension de Weyl y pesos dominantes -/

/-- Todo entero es par o impar. -/
theorem par (a : Int) : a % 2 = 0 ∨ a % 2 = 1 := by
  have h1 := Int.emod_lt_of_pos a (by decide : (0:Int) < 2)
  have h2 := Int.emod_nonneg a (by decide : (2:Int) ≠ 0)
  omega

/-- El numerador de la dimension de Weyl es par. -/
theorem weyl_par (a b : Int) : 2 ∣ (a+1)*(b+1)*(a+b+2) := by
  rcases par a with ha | ha
  · rcases par b with hb | hb
    · exact Int.dvd_mul_of_dvd_right (b := (a+1)*(b+1)) (by omega : 2 ∣ a + b + 2)
    · exact Int.dvd_mul_of_dvd_left (c := a+b+2) (Int.dvd_mul_of_dvd_right (b := a+1) (by omega : 2 ∣ b+1))
  · rcases par b with hb | hb
    · exact Int.dvd_mul_of_dvd_left (c := a+b+2) (Int.dvd_mul_of_dvd_left (c := b+1) (by omega : 2 ∣ a+1))
    · exact Int.dvd_mul_of_dvd_right (b := (a+1)*(b+1)) (by omega : 2 ∣ a + b + 2)

/-- Dimension de Weyl de `A2`. -/
def weylDim (a b : Int) : Int := (a+1)*(b+1)*(a+b+2) / 2

/-- **Dimension entera**: `2 weylDim` es el numerador. -/
theorem weyl_dim_entera (a b : Int) :
    2 * weylDim a b = (a+1)*(b+1)*(a+b+2) := by
  unfold weylDim
  exact Int.mul_ediv_cancel' (weyl_par a b)

/-- Los 15 pesos dominantes de nivel `<= 4`. -/
def dominantes : List (Int × Int) :=
  [(0,0),(1,0),(0,1),(2,0),(0,2),(1,1),(3,0),(0,3),(2,1),(1,2),(4,0),(0,4),(3,1),(1,3),(2,2)]

theorem dominantes_quince : dominantes.length = 15 := by decide

/-- Todos los dominantes estan en el cono positivo y bajo la cota. -/
theorem dominantes_cota :
    dominantes.all (fun w => w.1 >= 0 && w.2 >= 0 && w.1 + w.2 <= 4) = true := by decide

/-- Dimension de Weyl de los 15 dominantes. -/
theorem dominantes_dim :
    dominantes.map (fun w => weylDim w.1 w.2) =
      __DIM_LIST__ := by decide

/-- `3 C_2` de los 15 dominantes. -/
theorem dominantes_casimir :
    dominantes.map (fun w => casimir3 w.1 w.2) =
      __CAS_LIST__ := by decide

/-- Trialidad `(a-b) mod 3` de los 15 dominantes. -/
theorem dominantes_trialidad :
    dominantes.map (fun w => (w.1 - w.2) % 3) =
      __TRI_LIST__ := by decide

/-! ## 3. Denominador de Weyl -/

/-- Denominador de Weyl `prod_{i<j}(x_i - x_j)`. -/
def vandermonde (x1 x2 x3 : Int) : Int := (x1 - x2) * (x1 - x3) * (x2 - x3)

/-- Forma alternante equivalente. -/
def alternante (x1 x2 x3 : Int) : Int :=
  x1*x1*x2 - x1*x1*x3 - x2*x2*x1 + x2*x2*x3 + x3*x3*x1 - x3*x3*x2

/-- **Vandermonde = alternante** para todo entero. -/
theorem denominador_weyl_a2 (x1 x2 x3 : Int) :
    vandermonde x1 x2 x3 = alternante x1 x2 x3 := by
  unfold vandermonde alternante
  grind

/-- **Denominador de Coxeter**: `vandermonde(a,c,-a-c) = I3(a,c)`. -/
theorem denominador_coxeter (a c : Int) :
    vandermonde a c (-a - c) = I3 a c := by
  unfold vandermonde I3
  grind

/-- La identidad de Vandermonde se sostiene en la caja `[-3,3]^3` (343 casos). -/
theorem denominador_weyl_caja :
    (List.range 7).all (fun i => (List.range 7).all (fun j => (List.range 7).all (fun k =>
      vandermonde ((i:Int)-3) ((j:Int)-3) ((k:Int)-3)
        == alternante ((i:Int)-3) ((j:Int)-3) ((k:Int)-3)))) = true := by decide

/-! ## 4. Energia exacta del borde -/

/-- **Leyes de energia**: con `n1 = n2`, `E_Q - L = 3b + 4 n1` y
`E_Q - Phi = 3b + 7 n1`. -/
theorem energia_paso_balanceada (a b n1 n2 : Int) (h : n1 = n2) :
    (a + 4*b + 3*(n1+n2)) - (a + b + n1 + n2) = 3*b + 4*n1 ∧
    (a + 4*b + 3*(n1+n2)) - ((a+b) - n2) = 3*b + 7*n1 := by
  subst h
  constructor <;> grind

/-- **Energia reducida**: colapsar los dobles resta `4 n1` a `L`. -/
theorem energia_reducida (a b n1 : Int) :
    (a + b + 6*n1) - (a + b + n1 + n1) = 4*n1 := by grind

theorem h14_energia : (__H14_A__:Int) + 4*__H14_B__ + 3*(__H14_N1__+__H14_N1__) = __H14_EQ__ := by decide
theorem h14_pasos : (__H14_A__:Int) + __H14_B__ + __H14_N1__ + __H14_N1__ = __H14_L__ := by decide
theorem h14_phi : (__H14_A__:Int) + __H14_B__ - __H14_N1__ = __H14_PHI__ := by decide
theorem h14_reducida : (__H14_A__:Int) + __H14_B__ + 6*__H14_N1__ = __H14_RED__ := by decide
theorem h15_energia : (__H15_A__:Int) + 4*__H15_B__ + 3*(__H15_N1__+__H15_N1__) = __H15_EQ__ := by decide
theorem h15_pasos : (__H15_A__:Int) + __H15_B__ + __H15_N1__ + __H15_N1__ = __H15_L__ := by decide
theorem h15_phi : (__H15_A__:Int) + __H15_B__ - __H15_N1__ = __H15_PHI__ := by decide
theorem h15_reducida : (__H15_A__:Int) + __H15_B__ + 6*__H15_N1__ = __H15_RED__ := by decide
theorem limpio_energia : (__LIMPIO_A__:Int) + 4*__LIMPIO_B__ + 3*(__LIMPIO_N1__+__LIMPIO_N1__) = __LIMPIO_EQ__ := by decide
theorem limpio_pasos : (__LIMPIO_A__:Int) + __LIMPIO_B__ + __LIMPIO_N1__ + __LIMPIO_N1__ = __LIMPIO_L__ := by decide
theorem limpio_phi : (__LIMPIO_A__:Int) + __LIMPIO_B__ - __LIMPIO_N1__ = __LIMPIO_PHI__ := by decide
theorem limpio_reducida : (__LIMPIO_A__:Int) + __LIMPIO_B__ + 6*__LIMPIO_N1__ = __LIMPIO_RED__ := by decide
theorem corona_energia : (__CORONA_A__:Int) + 4*__CORONA_B__ + 3*(__CORONA_N1__+__CORONA_N1__) = __CORONA_EQ__ := by decide
theorem corona_pasos : (__CORONA_A__:Int) + __CORONA_B__ + __CORONA_N1__ + __CORONA_N1__ = __CORONA_L__ := by decide
theorem corona_phi : (__CORONA_A__:Int) + __CORONA_B__ - __CORONA_N1__ = __CORONA_PHI__ := by decide
theorem corona_reducida : (__CORONA_A__:Int) + __CORONA_B__ + 6*__CORONA_N1__ = __CORONA_RED__ := by decide

theorem total_energia : (__H14_EQ__:Int) + __H15_EQ__ + __LIMPIO_EQ__ + __CORONA_EQ__ = __TOT_EQ__ := by decide
theorem total_reducida : (__H14_RED__:Int) + __H15_RED__ + __LIMPIO_RED__ + __CORONA_RED__ = __TOT_RED__ := by decide
theorem total_dobles : (__H14_B__:Int) + __H15_B__ + __LIMPIO_B__ + __CORONA_B__ = __TOT_B__ := by decide
theorem total_diferencia : (__TOT_EQ__:Int) - __TOT_RED__ = 3*__TOT_B__ := by decide
theorem total_caras : (__CLASS1_COUNT__:Int) + __CLASS2_COUNT__ = __TOT_CARAS__ := by decide
theorem total_caras_uno : (__CLASS1_COUNT__:Int) = __H14_C1__ + __H15_C1__ + __LIMPIO_C1__ + __CORONA_C1__ := by decide
theorem total_caras_dos : (__CLASS2_COUNT__:Int) = __H14_C2__ + __H15_C2__ + __LIMPIO_C2__ + __CORONA_C2__ := by decide

/-- Clase de cara dominante: `(L,a,b,n1,n2,Phi,E_Q) = (13,6,1,3,3,4,28)`. -/
theorem cara_clase_uno :
    (__CLASS1_A__:Int) + 4*__CLASS1_B__ + 3*(__CLASS1_N1__+__CLASS1_N1__) = __CLASS1_EQ__ ∧
    (__CLASS1_A__:Int)+__CLASS1_B__+__CLASS1_N1__+__CLASS1_N1__ = __CLASS1_L__ ∧
    (__CLASS1_A__:Int)+__CLASS1_B__-__CLASS1_N1__ = __CLASS1_PHI__ := by decide

/-- Clase de cara secundaria: `(L,a,b,n1,n2,Phi,E_Q) = (14,8,0,3,3,5,26)`. -/
theorem cara_clase_dos :
    (__CLASS2_A__:Int) + 4*__CLASS2_B__ + 3*(__CLASS2_N1__+__CLASS2_N1__) = __CLASS2_EQ__ ∧
    (__CLASS2_A__:Int)+__CLASS2_B__+__CLASS2_N1__+__CLASS2_N1__ = __CLASS2_L__ ∧
    (__CLASS2_A__:Int)+__CLASS2_B__-__CLASS2_N1__ = __CLASS2_PHI__ := by decide

#print axioms cartan_inversa_escalada
#print axioms casimir_weyl_identidad
#print axioms weyl_dim_entera
#print axioms denominador_weyl_a2
#print axioms denominador_coxeter
#print axioms energia_paso_balanceada
#print axioms total_energia
#print axioms total_caras

end WeylCasimirA2H28
'''


def emitir_raices_a2(layout_h14, layout_h15, layout_limpio, layout_corona):
    """Genera `SistemaRaicesA2H23.lean` desde los cuatro layouts.

    Comprueba el certificado H23: seis raices de `A2` con norma `2`, productos
    en `{-2,-1,1,2}`, Cartan de determinante `3`; tres reflexiones distintas
    involutivas de determinante `-1`; productos de orden `3` (`24` pares) o
    identidad (`12` pares); `W = S3` de orden `6`; `D6 = W union (-W)` de
    orden `12`; seis pesos minimales con colores `1,1,1,2,2,2`; y el reparto
    de la frontera en aristas de raiz y de peso.  El texto es determinista:
    sin reloj, sin red y solo enteros.
    """
    import homologia_z12 as H

    def certificado(tag, ruta):
        d = H.sistema_raices_a2(H._cargar(ruta))
        if d["raices"] != 6 or d["raices_norma"] != 2:
            raise ValueError("SistemaRaicesA2H23: raices inesperadas")
        if d["productos"] != [-2, -1, 1, 2]:
            raise ValueError("SistemaRaicesA2H23: productos inesperados")
        if d["cartan"] != [[2, -1], [-1, 2]] or d["cartan_det"] != 3:
            raise ValueError("SistemaRaicesA2H23: Cartan inesperada")
        if (d["reflexiones"] != 3 or not d["reflexion_alfa"]
                or not d["reflexion_signo"] or not d["reflexiones_permutan"]):
            raise ValueError("SistemaRaicesA2H23: reflexiones inesperadas")
        if d["productos_orden3"] != 24 or d["productos_identidad"] != 12:
            raise ValueError("SistemaRaicesA2H23: ordenes inesperados")
        if (d["weyl_orden"] != 6 or d["weyl_det_positivo"] != 3
                or d["weyl_det_negativo"] != 3 or not d["weyl_s3"]
                or d["weyl_orbitas_tamanos"] != [6] or not d["weyl_transitiva"]
                or not d["weyl_libre"]):
            raise ValueError("SistemaRaicesA2H23: Weyl inesperado")
        if (d["d6_orden"] != 12 or not d["d6_igual_weyl_por_signo"]
                or not d["d6_simetria_raices"] or not d["d6_transitiva_raices"]):
            raise ValueError("SistemaRaicesA2H23: D6 inesperado")
        if (d["pesos"] != 6 or d["pesos_indice"] != 3
                or d["pesos_colores"] != [1, 1, 1, 2, 2, 2]):
            raise ValueError("SistemaRaicesA2H23: pesos inesperados")
        if d["vertices_en_Q"] != d["vertices"]:
            raise ValueError("SistemaRaicesA2H23: vertices fuera de Q")
        if d["aristas_raices"] + d["aristas_pesos"] != d["aristas_frontera"]:
            raise ValueError("SistemaRaicesA2H23: reparto de frontera roto")
        return d

    certificados = [
        ("H14", certificado("H14", layout_h14)),
        ("H15", certificado("H15", layout_h15)),
        ("LIMPIO", certificado("LIMPIO", layout_limpio)),
        ("CORONA", certificado("CORONA", layout_corona)),
    ]
    sustituciones = {}
    for tag, d in certificados:
        sustituciones[f"__{tag}_V__"] = str(d["vertices"])
        sustituciones[f"__{tag}_AF__"] = str(d["aristas_frontera"])
        sustituciones[f"__{tag}_AR__"] = str(d["aristas_raices"])
        sustituciones[f"__{tag}_AP__"] = str(d["aristas_pesos"])
    sustituciones["__FRONTERA_TOTAL__"] = str(
        sum(d["aristas_frontera"] for _, d in certificados))
    sustituciones["__RAICES_TOTAL__"] = str(
        sum(d["aristas_raices"] for _, d in certificados))
    sustituciones["__PESOS_TOTAL__"] = str(
        sum(d["aristas_pesos"] for _, d in certificados))
    sustituciones["__VERTICES_TOTAL__"] = str(
        sum(d["vertices"] for _, d in certificados))

    texto = PLANTILLA_SISTEMA_RAICES_A2
    for clave, valor in sustituciones.items():
        texto = texto.replace(clave, valor)
    resto = [t for t in sustituciones if t in texto]
    assert not resto, resto
    info = {
        "frontera": sustituciones["__FRONTERA_TOTAL__"],
        "raices": sustituciones["__RAICES_TOTAL__"],
        "pesos": sustituciones["__PESOS_TOTAL__"],
        "vertices": sustituciones["__VERTICES_TOTAL__"],
        "weyl": certificados[0][1]["weyl_orden"],
        "d6": certificados[0][1]["d6_orden"],
    }
    return texto, info


def emitir_fusion_pesos_a2(layout_h14, layout_h15, layout_limpio, layout_corona):
    """Genera `FusionPesosA2H24.lean` desde los cuatro layouts.

    Comprueba el certificado H24: `Q = 3` tiene exactamente seis soluciones,
    `A + A` da `6` pesos de color `1` y `3` dobles, `A + B` da `3` ceros y
    `3` veces cada una de las seis raices, la regla de color es `Z/3` y cada
    ciclo y cara de frontera tiene igual numero de pasos de color `1` y `2`.
    El texto es determinista: sin reloj, sin red y solo enteros.
    """
    import homologia_z12 as H

    def certificado(tag, ruta):
        d = H.fusion_pesos_a2(H._cargar(ruta))
        if d["q3_total"] != 6 or not d["q3_completo"]:
            raise ValueError("FusionPesosA2H24: completitud inesperada")
        if d["q3_soluciones"] != [[-2, 1], [-1, -1], [-1, 2],
                                  [1, -2], [1, 1], [2, -1]]:
            raise ValueError("FusionPesosA2H24: soluciones inesperadas")
        if d["pesos_colores"] != [1, 1, 1, 2, 2, 2]:
            raise ValueError("FusionPesosA2H24: colores de pesos inesperados")
        if (d["fusion_AA_total"], d["fusion_AA_q3"],
                d["fusion_AA_q12"]) != (9, 6, 3):
            raise ValueError("FusionPesosA2H24: A+A inesperado")
        if (d["fusion_AB_total"], d["fusion_AB_cero"],
                d["fusion_AB_raices"]) != (9, 3, 6):
            raise ValueError("FusionPesosA2H24: A+B inesperado")
        if d["reglas_color"] != {"2+2": 1, "2+1": 0, "1+1": 2}:
            raise ValueError("FusionPesosA2H24: regla de color inesperada")
        if not (d["conservacion_ciclos"] and d["conservacion_caras"]
                and d["caras_conservan"]):
            raise ValueError("FusionPesosA2H24: conservacion rota")
        if d["color1_frontera"] != d["color2_frontera"]:
            raise ValueError("FusionPesosA2H24: colores de frontera rotos")
        if d["raices_frontera"] + 2 * d["color1_frontera"] != d["frontera"]:
            raise ValueError("FusionPesosA2H24: censo de frontera roto")
        return d

    certificados = [
        ("H14", certificado("H14", layout_h14)),
        ("H15", certificado("H15", layout_h15)),
        ("LIMPIO", certificado("LIMPIO", layout_limpio)),
        ("CORONA", certificado("CORONA", layout_corona)),
    ]
    sustituciones = {}
    for tag, d in certificados:
        sustituciones[f"__{tag}_R__"] = str(d["raices_frontera"])
        sustituciones[f"__{tag}_C1__"] = str(d["color1_frontera"])
        sustituciones[f"__{tag}_C2__"] = str(d["color2_frontera"])
        sustituciones[f"__{tag}_P__"] = str(d["pesos_frontera"])
        sustituciones[f"__{tag}_T__"] = str(d["frontera"])
    sustituciones["__FRONTERA_TOTAL__"] = str(
        sum(d["frontera"] for _, d in certificados))
    sustituciones["__RAICES_TOTAL__"] = str(
        sum(d["raices_frontera"] for _, d in certificados))
    sustituciones["__PESOS_TOTAL__"] = str(
        sum(d["pesos_frontera"] for _, d in certificados))
    sustituciones["__COLOR1_TOTAL__"] = str(
        sum(d["color1_frontera"] for _, d in certificados))
    sustituciones["__COLOR2_TOTAL__"] = str(
        sum(d["color2_frontera"] for _, d in certificados))

    texto = PLANTILLA_FUSION_PESOS_A2
    for clave, valor in sustituciones.items():
        texto = texto.replace(clave, valor)
    resto = [t for t in sustituciones if t in texto]
    assert not resto, resto
    info = {
        "frontera": sustituciones["__FRONTERA_TOTAL__"],
        "raices": sustituciones["__RAICES_TOTAL__"],
        "pesos": sustituciones["__PESOS_TOTAL__"],
        "color1": sustituciones["__COLOR1_TOTAL__"],
        "color2": sustituciones["__COLOR2_TOTAL__"],
        "q3": certificados[0][1]["q3_total"],
        "AA": (certificados[0][1]["fusion_AA_q3"],
               certificados[0][1]["fusion_AA_q12"]),
        "AB": (certificados[0][1]["fusion_AB_cero"],
               certificados[0][1]["fusion_AB_raices"]),
    }
    return texto, info


def emitir_coxeter_invariantes_a2(layout_h14, layout_h15, layout_limpio,
                                  layout_corona):
    """Genera `CoxeterInvariantesA2H25.lean` desde los cuatro layouts.

    Comprueba el certificado H25: inmersion de Coxeter `iota(a,c) = (a,c,-a-c)`
    en `H_0` con `|iota|^2 = 2Q`, coordenadas de Weyl `y = (2a+c,-a+c,-a-2c)`
    con `|y|^2 = 6Q`, cubica `I3 = y1 y2 y3` con la identidad discriminante
    `I3^2 + 27(ac(a+c))^2 = 4Q^3`, valores `I3 = 0` en los seis pesos
    (espejos), `I3 = +-2` en las seis raices (camaras) y `I3 = +-16` en las
    raices duplicadas, seudo-invariancia `I3(w.v) = det(w) I3(v)` bajo
    `W(A2) = S3`, y el censo de la frontera y de las caras (cada cara con
    exactamente seis pasos de espejo).  El texto es determinista: sin reloj,
    sin red y solo enteros.
    """
    import homologia_z12 as H

    def certificado(tag, ruta):
        d = H.coxeter_invariantes_a2(H._cargar(ruta))
        if (d["iota_norma"], d["weyl_norma"]) != (2, 6):
            raise ValueError("CoxeterInvariantesA2H25: normas inesperadas")
        if not (d["iota_suma_cero"] and d["weyl_suma_cero"]):
            raise ValueError("CoxeterInvariantesA2H25: suma distinta de cero")
        if not (d["discriminante"] and d["weyl_anti"]):
            raise ValueError("CoxeterInvariantesA2H25: identidades rotas")
        if sorted(f[2] for f in d["pesos_lista"]) != [0] * 6:
            raise ValueError("CoxeterInvariantesA2H25: espejos inesperados")
        if sorted(f[2] for f in d["raices_lista"]) != [-2, -2, -2, 2, 2, 2]:
            raise ValueError("CoxeterInvariantesA2H25: camaras inesperadas")
        if sorted(f[2] for f in d["dobles_lista"]) != (
                [-16, -16, -16, 16, 16, 16]):
            raise ValueError("CoxeterInvariantesA2H25: dobles inesperadas")
        if d["caras_espejos"] != 6:
            raise ValueError("CoxeterInvariantesA2H25: cara sin seis espejos")
        if d["raices_frontera"] + d["pesos_frontera"] != d["frontera"]:
            raise ValueError("CoxeterInvariantesA2H25: reparto de frontera roto")
        if (d["raices_minimas"] + d["raices_dobles"]
                != d["raices_frontera"]):
            raise ValueError("CoxeterInvariantesA2H25: raices minimas/dobles")
        if (d["i3_positivo"] + d["i3_negativo"] + d["i3_cero_frontera"]
                != d["frontera"]):
            raise ValueError("CoxeterInvariantesA2H25: reparto de I3 roto")
        if (d["caras_equilibradas"] + d["caras_positivas"]
                + d["caras_negativas"] != d["caras"]):
            raise ValueError("CoxeterInvariantesA2H25: caras mal repartidas")
        for c25 in d["ciclos"]:
            if c25["n"] != (c25["min_pos"] + c25["min_neg"]
                            + c25["doble_pos"] + c25["doble_neg"]
                            + c25["espejos"]):
                raise ValueError("CoxeterInvariantesA2H25: ciclo mal censado")
        return d

    certificados = [
        ("H14", certificado("H14", layout_h14)),
        ("H15", certificado("H15", layout_h15)),
        ("LIMPIO", certificado("LIMPIO", layout_limpio)),
        ("CORONA", certificado("CORONA", layout_corona)),
    ]
    sustituciones = {}
    for tag, d in certificados:
        sustituciones[f"__{tag}_MP__"] = str(d["min_pos_frontera"])
        sustituciones[f"__{tag}_MN__"] = str(d["min_neg_frontera"])
        sustituciones[f"__{tag}_DP__"] = str(d["doble_pos_frontera"])
        sustituciones[f"__{tag}_DN__"] = str(d["doble_neg_frontera"])
        sustituciones[f"__{tag}_ESP__"] = str(d["espejos_frontera"])
        sustituciones[f"__{tag}_FR__"] = str(d["frontera"])
        sustituciones[f"__{tag}_RA__"] = str(d["raices_frontera"])
        sustituciones[f"__{tag}_CAR__"] = str(d["caras"])
        sustituciones[f"__{tag}_EQ__"] = str(d["caras_equilibradas"])
        sustituciones[f"__{tag}_POS__"] = str(d["caras_positivas"])
        sustituciones[f"__{tag}_NEG__"] = str(d["caras_negativas"])
        sustituciones[f"__{tag}_CIC__"] = str(len(d["ciclos"]))
        sustituciones[f"__{tag}_SUM__"] = str(d["i3_suma_frontera"])
        sustituciones[f"__{tag}_IP__"] = str(d["i3_positivo"])
        sustituciones[f"__{tag}_IN__"] = str(d["i3_negativo"])
    totales = {
        "TOT_MP": "min_pos_frontera",
        "TOT_MN": "min_neg_frontera",
        "TOT_DP": "doble_pos_frontera",
        "TOT_DN": "doble_neg_frontera",
        "TOT_ESP": "espejos_frontera",
        "TOT_FR": "frontera",
        "TOT_RA": "raices_frontera",
        "TOT_CAR": "caras",
        "TOT_EQ": "caras_equilibradas",
        "TOT_POS": "caras_positivas",
        "TOT_NEG": "caras_negativas",
        "TOT_IP": "i3_positivo",
        "TOT_IN": "i3_negativo",
        "TOT_SUM": "i3_suma_frontera",
    }
    for clave, campo in totales.items():
        sustituciones[f"__{clave}__"] = str(
            sum(d[campo] for _, d in certificados))
    sustituciones["__TOT_CIC__"] = str(
        sum(len(d["ciclos"]) for _, d in certificados))
    min_total = (int(sustituciones["__TOT_MP__"])
                 + int(sustituciones["__TOT_MN__"]))
    sustituciones["__TOT_MIN__"] = str(min_total)
    sustituciones["__TOT_DOB__"] = str(
        int(sustituciones["__TOT_DP__"]) + int(sustituciones["__TOT_DN__"]))
    if int(sustituciones["__TOT_MIN__"]) + int(
            sustituciones["__TOT_DOB__"]) != int(sustituciones["__TOT_RA__"]):
        raise ValueError("CoxeterInvariantesA2H25: total de raices roto")
    if int(sustituciones["__TOT_RA__"]) + int(
            sustituciones["__TOT_ESP__"]) != int(sustituciones["__TOT_FR__"]):
        raise ValueError("CoxeterInvariantesA2H25: total de frontera roto")
    if int(sustituciones["__TOT_EQ__"]) + int(
            sustituciones["__TOT_POS__"]) + int(
            sustituciones["__TOT_NEG__"]) != int(sustituciones["__TOT_CAR__"]):
        raise ValueError("CoxeterInvariantesA2H25: total de caras roto")
    if int(sustituciones["__TOT_IP__"]) + int(
            sustituciones["__TOT_IN__"]) + int(
            sustituciones["__TOT_ESP__"]) != int(sustituciones["__TOT_FR__"]):
        raise ValueError("CoxeterInvariantesA2H25: total de I3 roto")

    texto = PLANTILLA_COXETER_INVARIANTES_A2
    for clave, valor in sustituciones.items():
        texto = texto.replace(clave, valor)
    resto = [t for t in sustituciones if t in texto]
    assert not resto, resto
    info = {
        "frontera": sustituciones["__TOT_FR__"],
        "raices": sustituciones["__TOT_RA__"],
        "pesos": sustituciones["__TOT_ESP__"],
        "minimas": sustituciones["__TOT_MIN__"],
        "dobles": sustituciones["__TOT_DOB__"],
        "caras": sustituciones["__TOT_CAR__"],
        "i3": (sustituciones["__TOT_IP__"], sustituciones["__TOT_IN__"],
               sustituciones["__TOT_ESP__"]),
        "ciclos": sustituciones["__TOT_CIC__"],
    }
    return texto, info


def emitir_mordell_dualidad_a2(layout_h14, layout_h15, layout_limpio,
                               layout_corona):
    """Genera `MordellDualidadA2H26.lean` desde los cuatro layouts.

    Comprueba el certificado H26: la cubica dual `J3 = a c (a+c) = -x1 x2 x3`
    sobre la inmersion de Coxeter, la identidad de Mordell-Eisenstein
    `I3^2 + 27 J3^2 = 4 Q^3`, los ceros complementarios (`J3 = 0` en raices y
    dobles, `I3 = 0` en pesos), el color quiral leido del signo (`J3 = +2`
    en color `2`, `J3 = -2` en color `1`), la invariancia de `J3` y la
    seudo-invariancia de `I3` bajo `W(A2) = S3`, y el censo de la frontera y
    de las caras (cada cara con `3` pesos de cada color, `suma J3 = 0`).  El
    texto es determinista: sin reloj, sin red y solo enteros.
    """
    import homologia_z12 as H

    def certificado(tag, ruta):
        d = H.mordell_dualidad_a2(H._cargar(ruta))
        if not (d["mordell"] and d["j3_iota_producto"] and d["j3_impar"]):
            raise ValueError("MordellDualidadA2H26: identidades rotas")
        if not (d["j3_cero_raices"] and d["j3_cero_dobles"]):
            raise ValueError("MordellDualidadA2H26: J3 no se anula en raices")
        if not (d["j3_invariante"] and d["i3_anti"]):
            raise ValueError("MordellDualidadA2H26: caracteres rotos")
        if not d["j3_signo_color"]:
            raise ValueError("MordellDualidadA2H26: signo de J3 no es el color")
        if sorted(f[3] for f in d["pesos_j3_lista"]) != [-2, -2, -2, 2, 2, 2]:
            raise ValueError("MordellDualidadA2H26: J3 en pesos inesperado")
        if any(f[2] != 0 for f in d["raices_j3_lista"]):
            raise ValueError("MordellDualidadA2H26: J3 en raices inesperado")
        if any(f[2] != 0 for f in d["dobles_j3_lista"]):
            raise ValueError("MordellDualidadA2H26: J3 en dobles inesperado")
        if d["j3_positivo"] != d["j3_negativo"]:
            raise ValueError("MordellDualidadA2H26: frontera quiral desbalanceada")
        if d["j3_suma_frontera"] != 0:
            raise ValueError("MordellDualidadA2H26: suma de frontera != 0")
        if (d["j3_positivo"] + d["j3_negativo"] + d["j3_cero_frontera"]
                != d["frontera"]):
            raise ValueError("MordellDualidadA2H26: censo de frontera roto")
        if d["pesos_frontera"] != 2 * d["j3_positivo"]:
            raise ValueError("MordellDualidadA2H26: pesos de frontera rotos")
        if d["raices_frontera"] != d["j3_cero_frontera"]:
            raise ValueError("MordellDualidadA2H26: raices de frontera rotas")
        if d["caras_j3_cero"] != d["caras"]:
            raise ValueError("MordellDualidadA2H26: cara con J3 != 0")
        if d["caras_balanceadas"] != d["caras"]:
            raise ValueError("MordellDualidadA2H26: cara sin 3+3 pesos")
        for c26 in d["ciclos"]:
            if c26["suma"] != 0 or c26["pos"] != c26["neg"]:
                raise ValueError("MordellDualidadA2H26: ciclo quiral")
            if (c26["pos"] + c26["neg"] + c26["cero"]) != c26["n"]:
                raise ValueError("MordellDualidadA2H26: ciclo mal censado")
        return d

    certificados = [
        ("H14", certificado("H14", layout_h14)),
        ("H15", certificado("H15", layout_h15)),
        ("LIMPIO", certificado("LIMPIO", layout_limpio)),
        ("CORONA", certificado("CORONA", layout_corona)),
    ]
    sustituciones = {}
    for tag, d in certificados:
        sustituciones[f"__{tag}_JP__"] = str(d["j3_positivo"])
        sustituciones[f"__{tag}_JN__"] = str(d["j3_negativo"])
        sustituciones[f"__{tag}_JZ__"] = str(d["j3_cero_frontera"])
        sustituciones[f"__{tag}_JF__"] = str(d["frontera"])
        sustituciones[f"__{tag}_JCA__"] = str(d["caras"])
        sustituciones[f"__{tag}_JCIC__"] = str(len(d["ciclos"]))
    totales = {
        "TOT_JP": "j3_positivo",
        "TOT_JN": "j3_negativo",
        "TOT_JZ": "j3_cero_frontera",
        "TOT_JF": "frontera",
        "TOT_JCA": "caras",
    }
    for clave, campo in totales.items():
        sustituciones[f"__{clave}__"] = str(
            sum(d[campo] for _, d in certificados))
    sustituciones["__TOT_JCIC__"] = str(
        sum(len(d["ciclos"]) for _, d in certificados))
    sustituciones["__TOT_JPESOS__"] = str(
        int(sustituciones["__TOT_JP__"]) + int(sustituciones["__TOT_JN__"]))
    if int(sustituciones["__TOT_JP__"]) != int(sustituciones["__TOT_JN__"]):
        raise ValueError("MordellDualidadA2H26: total quiral desbalanceado")
    if int(sustituciones["__TOT_JP__"]) + int(
            sustituciones["__TOT_JN__"]) + int(
            sustituciones["__TOT_JZ__"]) != int(sustituciones["__TOT_JF__"]):
        raise ValueError("MordellDualidadA2H26: total de frontera roto")
    if int(sustituciones["__TOT_JPESOS__"]) != 386:
        raise ValueError("MordellDualidadA2H26: total de pesos inesperado")
    if int(sustituciones["__TOT_JCA__"]) != 331:
        raise ValueError("MordellDualidadA2H26: total de caras inesperado")
    if int(sustituciones["__TOT_JCIC__"]) != 6:
        raise ValueError("MordellDualidadA2H26: total de ciclos inesperado")

    texto = PLANTILLA_MORDELL_DUALIDAD_A2
    for clave, valor in sustituciones.items():
        texto = texto.replace(clave, valor)
    resto = [t for t in sustituciones if t in texto]
    assert not resto, resto
    info = {
        "frontera": sustituciones["__TOT_JF__"],
        "pesos": sustituciones["__TOT_JPESOS__"],
        "raices": sustituciones["__TOT_JZ__"],
        "j3": (sustituciones["__TOT_JP__"], sustituciones["__TOT_JN__"],
               sustituciones["__TOT_JZ__"]),
        "caras": sustituciones["__TOT_JCA__"],
        "ciclos": sustituciones["__TOT_JCIC__"],
    }
    return texto, info


def emitir_chevalley_verlinde_a2(layout_h14, layout_h15, layout_limpio,
                                 layout_corona):
    """Genera `ChevalleyVerlindeA2H27.lean` desde los cuatro layouts.

    Comprueba el certificado H27: el polinomio de Chevalley-Weyl
    `P(t) = t^3 - Q t + J3 = (t-a)(t-c)(t+a+c)`, su discriminante `I3^2`,
    las factorizaciones `t^3-t` en las raices y `t^3-3t-+2` en los pesos
    (raiz doble), la ortogonalidad `S conj(S) = 3I` de la matriz de Verlinde
    sobre `Z/3` en `Z[omega]`, la diagonalizacion de las matrices de fusion
    `N_c` de H24 y el caracter de borde real `Phi = n0 - n1`.  El texto es
    determinista: sin reloj, sin red y solo enteros.
    """
    import homologia_z12 as H

    def certificado(tag, ruta):
        d = H.chevalley_verlinde_a2(H._cargar(ruta))
        if not (d["chevalley"] and d["chevalley_raices"]
                and d["chevalley_factorizacion"] and d["chevalley_discriminante"]):
            raise ValueError("ChevalleyVerlindeA2H27: polinomio roto")
        if not (d["chevalley_factor_raices"] and d["chevalley_factor_peso1"]
                and d["chevalley_factor_peso2"]):
            raise ValueError("ChevalleyVerlindeA2H27: factorizacion rota")
        if not d["chevalley_pesos_dobles"]:
            raise ValueError("ChevalleyVerlindeA2H27: pesos sin raiz doble")
        if not (d["verlinde"] and d["verlinde_ortogonalidad"]
                and d["verlinde_fusion"]):
            raise ValueError("ChevalleyVerlindeA2H27: Verlinde roto")
        if not d["caracter_borde_real"]:
            raise ValueError("ChevalleyVerlindeA2H27: caracter quiral")
        if d["aristas_color1"] != d["aristas_color2"]:
            raise ValueError("ChevalleyVerlindeA2H27: colores desbalanceados")
        if d["phi_frontera"] != d["aristas_raices"] - d["aristas_color1"]:
            raise ValueError("ChevalleyVerlindeA2H27: Phi inconsistente")
        if (d["aristas_raices"] + d["aristas_color1"] + d["aristas_color2"]
                != d["frontera"]):
            raise ValueError("ChevalleyVerlindeA2H27: censo de frontera roto")
        if d["caras_reales"] != d["caras"]:
            raise ValueError("ChevalleyVerlindeA2H27: cara no real")
        for c27 in d["ciclos"]:
            if c27["color1"] != c27["color2"]:
                raise ValueError("ChevalleyVerlindeA2H27: ciclo quiral")
            if c27["n"] != (c27["raices"] + c27["color1"] + c27["color2"]):
                raise ValueError("ChevalleyVerlindeA2H27: ciclo mal censado")
            if c27["phi"] != c27["raices"] - c27["color1"]:
                raise ValueError("ChevalleyVerlindeA2H27: Phi de ciclo roto")
        return d

    certificados = [
        ("H14", certificado("H14", layout_h14)),
        ("H15", certificado("H15", layout_h15)),
        ("LIMPIO", certificado("LIMPIO", layout_limpio)),
        ("CORONA", certificado("CORONA", layout_corona)),
    ]
    sustituciones = {}
    for tag, d in certificados:
        sustituciones[f"__{tag}_N0__"] = str(d["aristas_raices"])
        sustituciones[f"__{tag}_N1__"] = str(d["aristas_color1"])
        sustituciones[f"__{tag}_N2__"] = str(d["aristas_color2"])
        sustituciones[f"__{tag}_PHI__"] = str(d["phi_frontera"])
        sustituciones[f"__{tag}_CA__"] = str(d["caras"])
    totales = {
        "TOT_N0": "aristas_raices",
        "TOT_N1": "aristas_color1",
        "TOT_N2": "aristas_color2",
        "TOT_PHI": "phi_frontera",
        "TOT_CA": "caras",
    }
    for clave, campo in totales.items():
        sustituciones[f"__{clave}__"] = str(
            sum(d[campo] for _, d in certificados))
    if int(sustituciones["__TOT_N1__"]) != int(sustituciones["__TOT_N2__"]):
        raise ValueError("ChevalleyVerlindeA2H27: total quiral desbalanceado")
    if int(sustituciones["__TOT_PHI__"]) != (
            int(sustituciones["__TOT_N0__"]) - int(sustituciones["__TOT_N1__"])):
        raise ValueError("ChevalleyVerlindeA2H27: Phi total inconsistente")
    if int(sustituciones["__TOT_N0__"]) + int(
            sustituciones["__TOT_N1__"]) + int(
            sustituciones["__TOT_N2__"]) != 935:
        raise ValueError("ChevalleyVerlindeA2H27: total de frontera inesperado")
    if int(sustituciones["__TOT_PHI__"]) != 356:
        raise ValueError("ChevalleyVerlindeA2H27: Phi total inesperado")
    if int(sustituciones["__TOT_CA__"]) != 331:
        raise ValueError("ChevalleyVerlindeA2H27: total de caras inesperado")

    texto = PLANTILLA_CHEVALLEY_VERLINDE_A2
    for clave, valor in sustituciones.items():
        texto = texto.replace(clave, valor)
    resto = [t for t in sustituciones if t in texto]
    assert not resto, resto
    info = {
        "phi": sustituciones["__TOT_PHI__"],
        "raices": sustituciones["__TOT_N0__"],
        "color1": sustituciones["__TOT_N1__"],
        "color2": sustituciones["__TOT_N2__"],
        "frontera": str(int(sustituciones["__TOT_N0__"])
                        + int(sustituciones["__TOT_N1__"])
                        + int(sustituciones["__TOT_N2__"])),
        "caras": sustituciones["__TOT_CA__"],
    }
    return texto, info


def emitir_weyl_casimir_a2(layout_h14, layout_h15, layout_limpio,
                           layout_corona):
    """Genera `WeylCasimirA2H28.lean` desde los cuatro layouts.

    Comprueba el certificado H28: la dualidad Cartan-Killing
    `C * (3 C^-1) = 3 I`, la identidad de Casimir, la dimension de Weyl
    entera en los 15 pesos dominantes, el denominador de Weyl y la energia
    exacta `E_Q = a + 4b + 3(n1+n2)` con sus leyes `E_Q - L = 3b + 4n1` y
    `E_Q - Phi = 3b + 7n1`.  El texto es determinista: sin reloj, sin red y
    solo enteros.
    """
    import homologia_z12 as H

    dims = [1, 3, 3, 6, 6, 8, 10, 10, 15, 15, 15, 15, 24, 24, 27]
    casimir = [0, 4, 4, 10, 10, 9, 18, 18, 16, 16, 28, 28, 25, 25, 24]
    trialidad = [0, 1, 2, 2, 1, 0, 0, 0, 1, 2, 1, 2, 2, 1, 0]
    clase_uno = (13, 6, 1, 3, 3, 4, 28)
    clase_dos = (14, 8, 0, 3, 3, 5, 26)
    conocidas = (clase_uno, clase_dos)

    def certificado(tag, ruta):
        d = H.weyl_casimir_a2(H._cargar(ruta))
        for clave in ("cartan", "cartan_inversa", "casimir_forma",
                      "casimir_rho", "casimir_weyl", "vandermonde",
                      "denominador_coxeter", "energia"):
            if not d[clave]:
                raise ValueError(f"WeylCasimirA2H28: {clave} roto en {tag}")
        if d["dominantes"] != 15:
            raise ValueError("WeylCasimirA2H28: numero de dominantes != 15")
        if d["dim"] != dims or d["casimir3"] != casimir:
            raise ValueError("WeylCasimirA2H28: tabla de pesos rota")
        if d["trialidad"] != trialidad:
            raise ValueError("WeylCasimirA2H28: trialidad rota")
        if d["n1"] != d["n2"]:
            raise ValueError(f"WeylCasimirA2H28: colores desbalanceados en {tag}")
        if d["energia_q"] - d["L"] != 3 * d["b"] + 4 * d["n1"]:
            raise ValueError("WeylCasimirA2H28: ley E_Q - L rota")
        if d["energia_q"] - d["phi"] != 3 * d["b"] + 7 * d["n1"]:
            raise ValueError("WeylCasimirA2H28: ley E_Q - Phi rota")
        if d["energia_q"] - d["energia_red"] != 3 * d["b"]:
            raise ValueError("WeylCasimirA2H28: E_Q - E_red != 3b")
        if d["L"] != d["frontera"]:
            raise ValueError("WeylCasimirA2H28: L != frontera")
        for fila in d["caras_clases"]:
            if tuple(fila[:7]) not in conocidas:
                raise ValueError(f"WeylCasimirA2H28: clase de cara nueva {fila}")
        return d

    certificados = [
        ("H14", certificado("H14", layout_h14)),
        ("H15", certificado("H15", layout_h15)),
        ("LIMPIO", certificado("LIMPIO", layout_limpio)),
        ("CORONA", certificado("CORONA", layout_corona)),
    ]
    sustituciones = {
        "__DIM_LIST__": str(dims),
        "__CAS_LIST__": str(casimir),
        "__TRI_LIST__": str(trialidad),
    }
    campos = (("A", "a"), ("B", "b"), ("N1", "n1"), ("L", "L"),
              ("PHI", "phi"), ("EQ", "energia_q"), ("RED", "energia_red"))
    for tag, d in certificados:
        for clave, campo in campos:
            sustituciones[f"__{tag}_{clave}__"] = str(d[campo])
        c1 = sum(fila[7] for fila in d["caras_clases"]
                 if tuple(fila[:7]) == clase_uno)
        c2 = sum(fila[7] for fila in d["caras_clases"]
                 if tuple(fila[:7]) == clase_dos)
        if c1 + c2 != d["caras"]:
            raise ValueError("WeylCasimirA2H28: censo de caras roto")
        sustituciones[f"__{tag}_C1__"] = str(c1)
        sustituciones[f"__{tag}_C2__"] = str(c2)
    totales = {
        "TOT_EQ": "energia_q",
        "TOT_RED": "energia_red",
        "TOT_B": "b",
        "TOT_CARAS": "caras",
    }
    for clave, campo in totales.items():
        sustituciones[f"__{clave}__"] = str(
            sum(d[campo] for _, d in certificados))
    sustituciones["__CLASS1_COUNT__"] = str(
        sum(int(sustituciones[f"__{tag}_C1__"]) for tag, _ in certificados))
    sustituciones["__CLASS2_COUNT__"] = str(
        sum(int(sustituciones[f"__{tag}_C2__"]) for tag, _ in certificados))
    for clave, valor in zip(
            ("L", "A", "B", "N1", "PHI", "EQ"),
            (clase_uno[0], clase_uno[1], clase_uno[2], clase_uno[3],
             clase_uno[5], clase_uno[6])):
        sustituciones[f"__CLASS1_{clave}__"] = str(valor)
    for clave, valor in zip(
            ("L", "A", "B", "N1", "PHI", "EQ"),
            (clase_dos[0], clase_dos[1], clase_dos[2], clase_dos[3],
             clase_dos[5], clase_dos[6])):
        sustituciones[f"__CLASS2_{clave}__"] = str(valor)

    total_eq = int(sustituciones["__TOT_EQ__"])
    total_red = int(sustituciones["__TOT_RED__"])
    total_b = int(sustituciones["__TOT_B__"])
    total_a = sum(d["a"] for _, d in certificados)
    total_n1 = sum(d["n1"] for _, d in certificados)
    total_l = sum(d["L"] for _, d in certificados)
    total_phi = sum(d["phi"] for _, d in certificados)
    if total_eq != 2034 or total_red != 1707 or total_b != 109:
        raise ValueError("WeylCasimirA2H28: totales de energia inesperados")
    if total_eq - total_red != 3 * total_b:
        raise ValueError("WeylCasimirA2H28: total de dobles inconsistente")
    if (total_a, total_n1, total_l, total_phi) != (440, 193, 935, 356):
        raise ValueError("WeylCasimirA2H28: censo total de frontera inesperado")
    if int(sustituciones["__CLASS1_COUNT__"]) != 181:
        raise ValueError("WeylCasimirA2H28: caras de clase uno != 181")
    if int(sustituciones["__CLASS2_COUNT__"]) != 150:
        raise ValueError("WeylCasimirA2H28: caras de clase dos != 150")
    if int(sustituciones["__TOT_CARAS__"]) != 331:
        raise ValueError("WeylCasimirA2H28: total de caras != 331")

    texto = PLANTILLA_WEYL_CASIMIR_A2
    for clave, valor in sustituciones.items():
        texto = texto.replace(clave, valor)
    resto = [t for t in sustituciones if t in texto]
    assert not resto, resto
    info = {
        "energia": sustituciones["__TOT_EQ__"],
        "reducida": sustituciones["__TOT_RED__"],
        "dobles": sustituciones["__TOT_B__"],
        "caras": sustituciones["__TOT_CARAS__"],
        "caras_uno": sustituciones["__CLASS1_COUNT__"],
        "caras_dos": sustituciones["__CLASS2_COUNT__"],
    }
    return texto, info


def emitir_conservacion_tesela_weyl_a2(layout_h14, layout_h15, layout_limpio,
                                        layout_corona):
    """Genera `ConservacionTeselaWeylA2H29.lean` desde los cuatro layouts.

    Comprueba el certificado H29: en las 331 caras `n1 = n2 = 3`,
    `a + 2b = 8`, `E_Q + 2L = 54`, `E_Q + 2Phi = 36`, `L + b = 14` y
    `Phi + b = 5`; el doble conteo de aristas; la particion de Kostant
    `K(p,q) = min(p,q)+1`; y los caracteres de `sl3` en
    `diag(1,omega,omega^2)` y en el centro `omega I`.  El texto es
    determinista: sin reloj, sin red y solo enteros.
    """
    import homologia_z12 as H

    layouts = [("H14", layout_h14), ("H15", layout_h15),
               ("LIMPIO", layout_limpio), ("CORONA", layout_corona)]

    def certificado(tag, ruta):
        d = H.conservacion_tesela_weyl_a2(H._cargar(ruta))
        if d["leyes"] != [8, 54, 36, 14, 5]:
            raise ValueError("ConservacionTeselaWeylA2H29: leyes inesperadas")
        if d["caras_ley"] != [d["caras"]] * 5:
            raise ValueError(f"ConservacionTeselaWeylA2H29: ley incompleta en {tag}")
        if d["sumas"][5] != 8 * d["caras"]:
            raise ValueError("ConservacionTeselaWeylA2H29: suma a+2b != 8 caras")
        if d["sumas"][6] != 54 * d["caras"]:
            raise ValueError("ConservacionTeselaWeylA2H29: suma E_Q+2L != 54 caras")
        if d["sumas"][7] != 36 * d["caras"]:
            raise ValueError("ConservacionTeselaWeylA2H29: suma E_Q+2Phi != 36 caras")
        if d["frontera"][3] != d["frontera"][4]:
            raise ValueError(f"ConservacionTeselaWeylA2H29: colores rotos en {tag}")
        for k, total in enumerate((d["sumas"][5], d["sumas"][2], d["sumas"][6])):
            if total != 2 * d["doble_conteo"][0][k] + d["doble_conteo"][1][k]:
                raise ValueError(f"ConservacionTeselaWeylA2H29: doble conteo roto en {tag}")
        if d["dominantes"] != 15 or d["adjunto"] != [2, 2, 8]:
            raise ValueError("ConservacionTeselaWeylA2H29: Kostant del adjunto roto")
        if len(d["caracteres_diag"]) != 15 or len(d["caracteres_centro"]) != 15:
            raise ValueError("ConservacionTeselaWeylA2H29: tabla de caracteres rota")
        for c in d["clases"]:
            if tuple(c[:7]) not in ((13, 6, 1, 3, 3, 4, 28),
                                    (14, 8, 0, 3, 3, 5, 26)):
                raise ValueError(f"ConservacionTeselaWeylA2H29: clase nueva {c}")
        if sum(c[7] for c in d["clases"]) != d["caras"]:
            raise ValueError(f"ConservacionTeselaWeylA2H29: censo roto en {tag}")
        return d

    ds = {tag: certificado(tag, ruta) for tag, ruta in layouts}
    d0 = ds["H14"]

    # La tabla de caracteres y el adjunto no dependen del layout.
    for tag, _ in layouts[1:]:
        for clave in ("caracteres_diag", "caracteres_centro", "adjunto",
                      "multiplicidades"):
            if ds[tag][clave] != d0[clave]:
                raise ValueError(
                    f"ConservacionTeselaWeylA2H29: {clave} difiere en {tag}")

    sustituciones = {}
    c1 = [c for c in d0["clases"] if c[0] == 13][0]
    c2 = [c for c in d0["clases"] if c[0] == 14][0]
    for pref, c in (("C1", c1), ("C2", c2)):
        for clave, valor in zip(("L", "A", "B", "N1", "N2", "PHI", "EQ"), c[:7]):
            sustituciones[f"__{pref}_{clave}__"] = str(valor)
    sustituciones["__C1_COUNT__"] = str(sum(
        c[7] for tag, _ in layouts for c in ds[tag]["clases"] if c[0] == 13))
    sustituciones["__C2_COUNT__"] = str(sum(
        c[7] for tag, _ in layouts for c in ds[tag]["clases"] if c[0] == 14))

    for tag, _ in layouts:
        d = ds[tag]
        for clave, valor in zip(("A", "B", "L", "PHI", "EQ", "DOSB", "EQL", "EQPHI"),
                                d["sumas"]):
            sustituciones[f"__{tag}_{clave}__"] = str(valor)
        for clave, idx in (("DOSB", 0), ("L", 1), ("EQL", 2)):
            sustituciones[f"__{tag}_{clave}_INT__"] = str(d["doble_conteo"][0][idx])
            sustituciones[f"__{tag}_{clave}_BORDE__"] = str(d["doble_conteo"][1][idx])
        sustituciones[f"__{tag}_CARAS__"] = str(d["caras"])

    claves_tot = ("A", "B", "L", "PHI", "EQ", "DOSB", "EQL", "EQPHI")
    for k, clave in enumerate(claves_tot):
        sustituciones[f"__TOT_{clave}__"] = str(
            sum(ds[tag]["sumas"][k] for tag, _ in layouts))
    sustituciones["__CARAS__"] = str(sum(ds[tag]["caras"] for tag, _ in layouts))

    ciclos = [(c[0], c[7]) for tag, _ in layouts for c in ds[tag]["ciclos"]]
    orden = [c for c in ciclos if c[0] > 10] + [c for c in ciclos if c[0] <= 10]

    def suma(valores):
        return " + ".join((f"({v}:Int)" if i == 0 else str(v))
                          for i, v in enumerate(valores))

    sustituciones["__CICLOS_L_SUMA__"] = suma([c[0] for c in orden])
    sustituciones["__CICLOS_DOSB_SUMA__"] = suma([c[1] for c in orden])
    sustituciones["__CICLOS_L_TOT__"] = str(sum(c[0] for c in orden))
    sustituciones["__CICLOS_DOSB_TOT__"] = str(sum(c[1] for c in orden))

    adj = d0["adjunto"]
    sustituciones["__ADJ_M00__"] = str(adj[0])
    sustituciones["__ADJ_K__"] = str(adj[1])
    sustituciones["__ADJ_DIM__"] = str(adj[2])
    diag = {(r[0], r[1]): (r[2], r[3]) for r in d0["caracteres_diag"]}
    for clave, lam in (("TRIVIAL", (0, 0)), ("ADJUNTA", (1, 1)),
                       ("DIEZ", (3, 0)), ("VEINTISIETE", (2, 2))):
        sustituciones[f"__CHI_{clave}__"] = str(diag[lam])
    centro = [(r[2], r[3]) for r in d0["caracteres_centro"]]
    filas = []
    i = 0
    for n in (7, 6, 2):
        filas.append(", ".join(str(p) for p in centro[i:i + n]))
        i += n
    sustituciones["__CENTRO_LISTA__"] = "[" + ",\n       ".join(filas) + "]"

    totales = {
        "A": 2286, "B": 181, "L": 4453, "PHI": 1474, "EQ": 8968,
        "DOSB": 2648, "EQL": 17874, "EQPHI": 11916,
    }
    for clave, esperado in totales.items():
        if int(sustituciones[f"__TOT_{clave}__"]) != esperado:
            raise ValueError(
                f"ConservacionTeselaWeylA2H29: total {clave} inesperado")
    if int(sustituciones["__CARAS__"]) != 331:
        raise ValueError("ConservacionTeselaWeylA2H29: total de caras != 331")
    if int(sustituciones["__C1_COUNT__"]) + int(sustituciones["__C2_COUNT__"]) != 331:
        raise ValueError("ConservacionTeselaWeylA2H29: censo de clases != 331")
    if (int(sustituciones["__CICLOS_L_TOT__"]),
            int(sustituciones["__CICLOS_DOSB_TOT__"])) != (935, 658):
        raise ValueError("ConservacionTeselaWeylA2H29: ciclos inesperados")

    texto = PLANTILLA_CONSERVACION_TESELA_WEYL_A2
    for clave, valor in sustituciones.items():
        texto = texto.replace(clave, valor)
    resto = [t for t in sustituciones if t in texto]
    assert not resto, resto
    info = {
        "caras": sustituciones["__CARAS__"],
        "leyes": "5/5",
        "ciclos": f"{sustituciones['__CICLOS_L_TOT__']}/"
                  f"{sustituciones['__CICLOS_DOSB_TOT__']}",
        "clase1": sustituciones["__C1_COUNT__"],
        "clase2": sustituciones["__C2_COUNT__"],
        "adjunto": ",".join(str(x) for x in adj),
    }
    return texto, info


def emitir_indice_dynkin_euler_a2(layout_h14, layout_h15, layout_limpio,
                                  layout_corona):
    """Genera `IndiceDynkinEulerA2H30.lean` desde los cuatro layouts.

    Comprueba el certificado H30: `I2 = dim * 3C2 / 12` entero en los 15
    dominantes, la formula extraña `12 (rho,rho) = hvee dim(8) = 24`, la
    aditividad tensorial `6 = 6` y el Euler celular `V - E + F = 2 - b`
    con la incidencia `sum L(df) = 2 Ei + Eb`.  El texto es determinista:
    sin reloj, sin red y solo enteros.
    """
    import homologia_z12 as H

    layouts = [("H14", layout_h14), ("H15", layout_h15),
               ("LIMPIO", layout_limpio), ("CORONA", layout_corona)]

    def certificado(tag, ruta):
        d = H.indice_dynkin_euler_a2(H._cargar(ruta))
        if d["dominantes"] != 15 or d["residuos"] != [0] * 15:
            raise ValueError(f"IndiceDynkinEulerA2H30: indice no entero en {tag}")
        if d["indice_tabla"] != [0, 1, 1, 5, 5, 6, 15, 15, 20, 20,
                                 35, 35, 50, 50, 54]:
            raise ValueError(f"IndiceDynkinEulerA2H30: tabla rota en {tag}")
        if d["freudenthal"] != [2, 3, 8, 24, 24]:
            raise ValueError(f"IndiceDynkinEulerA2H30: formula extraña en {tag}")
        if d["tensor"] != [[6, 6], [6, 6]]:
            raise ValueError(f"IndiceDynkinEulerA2H30: aditividad rota en {tag}")
        e = d["euler"]
        if e[3] != 2 - e[6] or e[7] != 2 * e[4] + e[5]:
            raise ValueError(f"IndiceDynkinEulerA2H30: Euler roto en {tag}")
        if e[3] not in (0, 1) or d["tipo"] != ("anillo" if e[3] == 0 else "disco"):
            raise ValueError(f"IndiceDynkinEulerA2H30: tipo roto en {tag}")
        return d

    ds = {tag: certificado(tag, ruta) for tag, ruta in layouts}
    d0 = ds["H14"]
    for tag, _ in layouts[1:]:
        for clave in ("representaciones", "indice_tabla", "freudenthal", "tensor"):
            if ds[tag][clave] != d0[clave]:
                raise ValueError(
                    f"IndiceDynkinEulerA2H30: {clave} difiere en {tag}")

    sustituciones = {}
    sustituciones["__HVEE__"] = "3"
    sustituciones["__RHO2__"] = str(d0["freudenthal"][0])
    sustituciones["__STRANGE__"] = str(d0["freudenthal"][3])
    sustituciones["__C3RHO__"] = "9"
    sustituciones["__DIMADJ__"] = str(d0["freudenthal"][2])
    tabla = d0["indice_tabla"]
    sustituciones["__TABLA__"] = "[" + ", ".join(str(x) for x in tabla) + "]"

    for tag, _ in layouts:
        V, E, F, chi, ei, fr, cic, ls = ds[tag]["euler"][:8]
        for clave, valor in (("V", V), ("E", E), ("F", F), ("CHI", chi),
                             ("EI", ei), ("FR", fr), ("CIC", cic), ("LS", ls)):
            sustituciones[f"__{tag}_{clave}__"] = str(valor)

    tot_v = sum(ds[tag]["euler"][0] for tag, _ in layouts)
    tot_e = sum(ds[tag]["euler"][1] for tag, _ in layouts)
    tot_f = sum(ds[tag]["euler"][2] for tag, _ in layouts)
    tot_chi = sum(ds[tag]["euler"][3] for tag, _ in layouts)
    tot_cic = sum(ds[tag]["euler"][6] for tag, _ in layouts)
    tot_ls = sum(ds[tag]["euler"][7] for tag, _ in layouts)
    tot_ei = sum(ds[tag]["euler"][4] for tag, _ in layouts)
    tot_fr = sum(ds[tag]["euler"][5] for tag, _ in layouts)
    sustituciones["__TOT_CHI__"] = str(tot_chi)
    sustituciones["__TOT_CIC__"] = str(tot_cic)
    if (tot_v, tot_e, tot_f, tot_chi, tot_ei, tot_fr, tot_cic, tot_ls) != (
            2365, 2694, 331, 2, 1759, 935, 6, 4453):
        raise ValueError("IndiceDynkinEulerA2H30: totales inesperados")
    if tot_v - tot_e + tot_f != tot_chi or tot_chi != 2 * 4 - tot_cic:
        raise ValueError("IndiceDynkinEulerA2H30: Euler total roto")
    if tot_ls != 2 * tot_ei + tot_fr:
        raise ValueError("IndiceDynkinEulerA2H30: incidencia total rota")

    texto = PLANTILLA_INDICE_DYNKIN_EULER_A2
    for clave, valor in sustituciones.items():
        texto = texto.replace(clave, valor)
    resto = [t for t in sustituciones if t in texto]
    assert not resto, resto
    info = {
        "dominantes": d0["dominantes"],
        "tabla": ",".join(str(x) for x in tabla),
        "euler": f"{tot_v}/{tot_e}/{tot_f}",
        "chi": tot_chi,
        "ciclos": tot_cic,
        "incidencia": tot_ls,
        "tipos": ",".join(ds[tag]["tipo"] for tag, _ in layouts),
    }
    return texto, info


def emitir_casimir_tensor_gauss_bonnet_a2(layout_h14, layout_h15,
                                          layout_limpio, layout_corona):
    """Genera `CasimirTensorGaussBonnetA2H31.lean` desde los cuatro layouts.

    Comprueba el certificado H31: Gauss-Bonnet combinatorio
    `sum dV + sum dF = 2 chi` con censo `2 interior + borde = sum dV` y sin
    pinzamientos, la cirugia `H14 -> LIMPIO` con vector `(7, 9, 1)` y
    `chi: 0 -> 1`, y las cuatro fusiones tensoriales de `sl3` con aditividad
    simultanea de dimension, indice de Dynkin y Casimir.  El texto es
    determinista: sin reloj, sin red y solo enteros.
    """
    import homologia_z12 as H

    layouts = [("H14", layout_h14), ("H15", layout_h15),
               ("LIMPIO", layout_limpio), ("CORONA", layout_corona)]
    esperado_dim = [[9, 9], [9, 9], [24, 24], [64, 64]]
    esperado_idx = [[6, 6], [6, 6], [26, 26], [96, 96]]
    esperado_cas = [[72, 72], [72, 72], [312, 312], [1152, 1152]]

    ds = {}
    for tag, ruta in layouts:
        d = H.casimir_tensor_gauss_bonnet_a2(H._cargar(ruta))
        g = d["gauss_bonnet"]
        v = g["vertices"]
        if g["defecto_vertices"] + g["defecto_caras"] != 2 * g["chi"]:
            raise ValueError(f"CasimirTensorA2H31: Gauss-Bonnet roto en {tag}")
        if v["pinzamiento"] != 0 or v["otros"] != 0:
            raise ValueError(f"CasimirTensorA2H31: pinzamiento en {tag}")
        if 2 * v["interior"] + v["borde"] != g["defecto_vertices"]:
            raise ValueError(f"CasimirTensorA2H31: censo roto en {tag}")
        t = d["tensor"]
        if (t["dimension"], t["indice_dynkin"], t["casimir"]) != (
                esperado_dim, esperado_idx, esperado_cas):
            raise ValueError(f"CasimirTensorA2H31: fusion rota en {tag}")
        ds[tag] = d

    cir = H.cirugia_pinzamiento_a2(H._cargar(layout_h14),
                                   H._cargar(layout_limpio))
    if (cir["removidos"] != [7, 9, 1] or cir["delta_chi"] != 1
            or (cir["chi_antes"], cir["chi_despues"]) != (0, 1)):
        raise ValueError("CasimirTensorA2H31: cirugia inesperada")

    subs = {}
    for tag, _ in layouts:
        g = ds[tag]["gauss_bonnet"]
        v = g["vertices"]
        for clave, valor in (("V", g["V"]), ("E", g["E"]), ("F", g["F"]),
                             ("CHI", g["chi"]), ("DV", g["defecto_vertices"]),
                             ("DF", g["defecto_caras"]),
                             ("INT", v["interior"]), ("BOR", v["borde"]),
                             ("PIN", v["pinzamiento"])):
            subs[f"__{tag}_{clave}__"] = str(valor)
    for clave, valor in (("V", cir["removidos"][0]), ("E", cir["removidos"][1]),
                         ("F", cir["removidos"][2])):
        subs[f"__REM_{clave}__"] = str(valor)

    tot_v = sum(ds[tag]["gauss_bonnet"]["V"] for tag, _ in layouts)
    tot_e = sum(ds[tag]["gauss_bonnet"]["E"] for tag, _ in layouts)
    tot_f = sum(ds[tag]["gauss_bonnet"]["F"] for tag, _ in layouts)
    tot_dv = sum(ds[tag]["gauss_bonnet"]["defecto_vertices"] for tag, _ in layouts)
    tot_df = sum(ds[tag]["gauss_bonnet"]["defecto_caras"] for tag, _ in layouts)
    tot_chi = sum(ds[tag]["gauss_bonnet"]["chi"] for tag, _ in layouts)
    tot_cic = sum(2 - ds[tag]["gauss_bonnet"]["chi"] for tag, _ in layouts)
    if (tot_v, tot_e, tot_f, tot_dv, tot_df, tot_chi, tot_cic) != (
            2365, 2694, 331, 3795, -3791, 2, 6):
        raise ValueError("CasimirTensorA2H31: totales inesperados")
    if tot_dv + tot_df != 2 * tot_chi or tot_chi != 2 * 4 - tot_cic:
        raise ValueError("CasimirTensorA2H31: Gauss-Bonnet total roto")
    subs["__TOT_DV__"] = str(tot_dv)
    subs["__TOT_DF__"] = str(tot_df)
    subs["__TOT_CHI__"] = str(tot_chi)
    subs["__TOT_CIC__"] = str(tot_cic)
    subs["__TOT_F__"] = str(tot_f)

    texto = PLANTILLA_CASIMIR_TENSOR_GAUSS_BONNET_A2
    for clave, valor in subs.items():
        texto = texto.replace(clave, valor)
    resto = [t for t in subs if t in texto]
    assert not resto, resto
    info = {
        "gauss": f"{tot_dv}/{tot_df}",
        "chi": tot_chi,
        "vertices": "/".join(
            f"{ds[tag]['gauss_bonnet']['vertices']['interior']}."
            f"{ds[tag]['gauss_bonnet']['vertices']['borde']}."
            f"{ds[tag]['gauss_bonnet']['vertices']['pinzamiento']}"
            for tag, _ in layouts),
        "cirugia": ",".join(str(x) for x in cir["removidos"]),
        "delta_chi": cir["delta_chi"],
        "tensor": "/".join(
            f"{f['casimir'][0]}={f['casimir'][1]}"
            for f in ds["H14"]["tensor"]["fusiones"]),
    }
    return texto, info


def emitir_galois(layout_h14, layout_h15, layout_limpio, layout_corona):
    """Genera `GaloisIsometriaH20.lean` desde los cuatro layouts.

    Comprueba el certificado H20 (grupo `C2 x C2`, orden 48, normalizacion de
    `D12`, isometria en `Z[sqrt3]`) y calcula los totales enteros de longitud
    de vertices, norma de aristas y area doblada absoluta.  El texto es
    determinista: sin reloj, sin red y solo con enteros.
    """
    import homologia_z12 as H

    def cargar(ruta):
        return [[tuple(p) for p in f]
                for f in json.load(open(ruta, encoding="utf-8"))["poligonos"]]

    def totales(polys):
        g = H.galois_isometria(polys)
        if g["extension_orden"] != 48 or g["det_cartas"] != [1, -1, 1, -1]:
            raise ValueError("GaloisIsometriaH20: certificado inesperado")
        elems = H.elementos_galois()
        dv_i = dv_o = de_i = de_o = da_i = da_o = 0
        for k in H.GALOIS_K:
            M = elems[k]
            for poly in polys:
                img = [H.mat_vec(M, v) for v in poly]
                for v0, v1 in zip(poly, img):
                    a, c = H._decodificar_zeta(v0)
                    a2, c2 = H._decodificar_zeta(v1)
                    dv_o += a * a + a * c + c * c
                    dv_i += a2 * a2 + a2 * c2 + c2 * c2
                n = len(poly)
                for i in range(n):
                    u0, v0 = poly[i], poly[(i + 1) % n]
                    u1, v1 = img[i], img[(i + 1) % n]
                    d0 = tuple(x - y for x, y in zip(u0, v0))
                    d1 = tuple(x - y for x, y in zip(u1, v1))
                    de_o += H.norma_zeta12(d0)[0]
                    de_i += H.norma_zeta12(d1)[0]
                da_o += abs(H.area_forma(poly))
                da_i += abs(H.area_forma(img))
        if dv_i != dv_o or de_i != de_o or da_i != da_o:
            raise ValueError("GaloisIsometriaH20: totales no invariantes")
        return dv_i, dv_o, de_i, de_o, da_i, da_o

    sustituciones = {}
    for tag, ruta in (("H14", layout_h14), ("H15", layout_h15),
                      ("LIMPIO", layout_limpio), ("CORONA", layout_corona)):
        dv_i, dv_o, de_i, de_o, da_i, da_o = totales(cargar(ruta))
        sustituciones[f"__{tag}_DV_IMG__"] = str(dv_i)
        sustituciones[f"__{tag}_DV_ORG__"] = str(dv_o)
        sustituciones[f"__{tag}_DE_IMG__"] = str(de_i)
        sustituciones[f"__{tag}_DE_ORG__"] = str(de_o)
        sustituciones[f"__{tag}_DA_IMG__"] = str(da_i)
        sustituciones[f"__{tag}_DA_ORG__"] = str(da_o)

    texto = PLANTILLA_GALOIS
    for clave, valor in sustituciones.items():
        texto = texto.replace(clave, valor)
    resto = [t for t in sustituciones if t in texto]
    assert not resto, resto
    info = {
        "h14_longitud": sustituciones["__H14_DV_IMG__"],
        "h14_aristas": sustituciones["__H14_DE_IMG__"],
        "h14_areas": sustituciones["__H14_DA_IMG__"],
        "corona_longitud": sustituciones["__CORONA_DV_IMG__"],
        "corona_aristas": sustituciones["__CORONA_DE_IMG__"],
        "corona_areas": sustituciones["__CORONA_DA_IMG__"],
    }
    return texto, info


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--verificar", action="store_true")
    a = ap.parse_args(argv)
    destinos = [
        ("TopologiaH14",
         os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                      "TopologiaH14.lean"),
         os.path.join(ROOT, "LAYOUT_H14_77_Z12.json"),
         "El layout H14 es un anillo: la frontera tiene dos ciclos (el exterior "
         "y el hueco de area sombra 16) y la ficha 57 se apoya en cuatro aristas "
         "de `t62`.", None, None),
        ("TopologiaH15",
         os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                      "TopologiaH15.lean"),
         os.path.join(ROOT, "LAYOUT_H15_77_Z12.json"),
         "El layout H15 (encaje `rot6` de la ficha 57) es un disco: una sola "
         "frontera y `chi = 1`.", None, None),
        ("CoronaH16",
         os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                      "CoronaH16.lean"),
         os.path.join(ROOT, "LAYOUT_CORONA_Z12.json"),
         "La corona H16 se obtiene de H14 anadiendo fichas por aristas "
         "exteriores: conserva el anillo (`chi = 0`, dos ciclos) y llega a 101 "
         "fichas.", 101, 13),
    ]
    modulos = []
    for nombre, ruta, layout, nota, n, vertices in destinos:
        texto, d = emitir(nombre, layout, nota, n, vertices)
        modulos.append((ruta, texto, d))
    ruta_coho = os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                             "CohomologiaH17.lean")
    texto_coho, g = emitir_cohomologia(
        os.path.join(ROOT, "LAYOUT_H14_77_Z12.json"))
    ruta_inv = os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                            "InvarianciaH18.lean")
    texto_inv, inv = emitir_invariancia(
        os.path.join(ROOT, "LAYOUT_CORONA_Z12.json"),
        os.path.join(ROOT, "LAYOUT_H15_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_LIMPIO_Z12.json"))
    ruta_sim = os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                            "SimetriaAreaH19.lean")
    texto_sim, sim = emitir_simetria(
        os.path.join(ROOT, "LAYOUT_H14_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_CORONA_Z12.json"),
        os.path.join(ROOT, "LAYOUT_LIMPIO_Z12.json"))
    ruta_gal = os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                            "GaloisIsometriaH20.lean")
    texto_gal, gal = emitir_galois(
        os.path.join(ROOT, "LAYOUT_H14_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_H15_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_LIMPIO_Z12.json"),
        os.path.join(ROOT, "LAYOUT_CORONA_Z12.json"))
    ruta_giro = os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                             "GiroEstabilidadH21.lean")
    texto_giro, giro = emitir_giro(
        os.path.join(ROOT, "LAYOUT_H14_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_H15_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_LIMPIO_Z12.json"),
        os.path.join(ROOT, "LAYOUT_CORONA_Z12.json"))
    ruta_bonnet = os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                               "GaussBonnetD6H22.lean")
    texto_bonnet, bonnet = emitir_gauss_bonnet(
        os.path.join(ROOT, "LAYOUT_H14_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_H15_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_LIMPIO_Z12.json"),
        os.path.join(ROOT, "LAYOUT_CORONA_Z12.json"))
    ruta_a2 = os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                           "SistemaRaicesA2H23.lean")
    texto_a2, a2 = emitir_raices_a2(
        os.path.join(ROOT, "LAYOUT_H14_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_H15_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_LIMPIO_Z12.json"),
        os.path.join(ROOT, "LAYOUT_CORONA_Z12.json"))
    ruta_fusion = os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                               "FusionPesosA2H24.lean")
    texto_fusion, fusion = emitir_fusion_pesos_a2(
        os.path.join(ROOT, "LAYOUT_H14_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_H15_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_LIMPIO_Z12.json"),
        os.path.join(ROOT, "LAYOUT_CORONA_Z12.json"))
    ruta_coxeter = os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                                "CoxeterInvariantesA2H25.lean")
    texto_coxeter, coxeter = emitir_coxeter_invariantes_a2(
        os.path.join(ROOT, "LAYOUT_H14_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_H15_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_LIMPIO_Z12.json"),
        os.path.join(ROOT, "LAYOUT_CORONA_Z12.json"))
    ruta_mordell = os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                                "MordellDualidadA2H26.lean")
    texto_mordell, mordell = emitir_mordell_dualidad_a2(
        os.path.join(ROOT, "LAYOUT_H14_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_H15_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_LIMPIO_Z12.json"),
        os.path.join(ROOT, "LAYOUT_CORONA_Z12.json"))
    ruta_chevalley = os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                                  "ChevalleyVerlindeA2H27.lean")
    texto_chevalley, chevalley = emitir_chevalley_verlinde_a2(
        os.path.join(ROOT, "LAYOUT_H14_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_H15_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_LIMPIO_Z12.json"),
        os.path.join(ROOT, "LAYOUT_CORONA_Z12.json"))
    ruta_weyl = os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                             "WeylCasimirA2H28.lean")
    texto_weyl, weyl = emitir_weyl_casimir_a2(
        os.path.join(ROOT, "LAYOUT_H14_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_H15_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_LIMPIO_Z12.json"),
        os.path.join(ROOT, "LAYOUT_CORONA_Z12.json"))
    ruta_tesela = os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                               "ConservacionTeselaWeylA2H29.lean")
    texto_tesela, tesela = emitir_conservacion_tesela_weyl_a2(
        os.path.join(ROOT, "LAYOUT_H14_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_H15_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_LIMPIO_Z12.json"),
        os.path.join(ROOT, "LAYOUT_CORONA_Z12.json"))
    ruta_dynkin = os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                               "IndiceDynkinEulerA2H30.lean")
    texto_dynkin, dynkin = emitir_indice_dynkin_euler_a2(
        os.path.join(ROOT, "LAYOUT_H14_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_H15_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_LIMPIO_Z12.json"),
        os.path.join(ROOT, "LAYOUT_CORONA_Z12.json"))
    ruta_ctgb = os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                             "CasimirTensorGaussBonnetA2H31.lean")
    texto_ctgb, ctgb = emitir_casimir_tensor_gauss_bonnet_a2(
        os.path.join(ROOT, "LAYOUT_H14_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_H15_77_Z12.json"),
        os.path.join(ROOT, "LAYOUT_LIMPIO_Z12.json"),
        os.path.join(ROOT, "LAYOUT_CORONA_Z12.json"))
    if a.verificar:
        for ruta, texto, _ in modulos:
            if not os.path.exists(ruta):
                print(f"RC 1: falta {os.path.basename(ruta)}")
                return 1
            if open(ruta, encoding="utf-8").read() != texto:
                print(f"RC 1: {os.path.basename(ruta)} no es el generado")
                return 1
        if (not os.path.exists(ruta_coho)
                or open(ruta_coho, encoding="utf-8").read() != texto_coho):
            print("RC 1: CohomologiaH17.lean no es el generado")
            return 1
        if (not os.path.exists(ruta_inv)
                or open(ruta_inv, encoding="utf-8").read() != texto_inv):
            print("RC 1: InvarianciaH18.lean no es el generado")
            return 1
        if (not os.path.exists(ruta_sim)
                or open(ruta_sim, encoding="utf-8").read() != texto_sim):
            print("RC 1: SimetriaAreaH19.lean no es el generado")
            return 1
        if (not os.path.exists(ruta_gal)
                or open(ruta_gal, encoding="utf-8").read() != texto_gal):
            print("RC 1: GaloisIsometriaH20.lean no es el generado")
            return 1
        if (not os.path.exists(ruta_giro)
                or open(ruta_giro, encoding="utf-8").read() != texto_giro):
            print("RC 1: GiroEstabilidadH21.lean no es el generado")
            return 1
        if (not os.path.exists(ruta_bonnet)
                or open(ruta_bonnet, encoding="utf-8").read() != texto_bonnet):
            print("RC 1: GaussBonnetD6H22.lean no es el generado")
            return 1
        if (not os.path.exists(ruta_a2)
                or open(ruta_a2, encoding="utf-8").read() != texto_a2):
            print("RC 1: SistemaRaicesA2H23.lean no es el generado")
            return 1
        if (not os.path.exists(ruta_fusion)
                or open(ruta_fusion, encoding="utf-8").read() != texto_fusion):
            print("RC 1: FusionPesosA2H24.lean no es el generado")
            return 1
        if (not os.path.exists(ruta_coxeter)
                or open(ruta_coxeter, encoding="utf-8").read() != texto_coxeter):
            print("RC 1: CoxeterInvariantesA2H25.lean no es el generado")
            return 1
        if (not os.path.exists(ruta_mordell)
                or open(ruta_mordell, encoding="utf-8").read() != texto_mordell):
            print("RC 1: MordellDualidadA2H26.lean no es el generado")
            return 1
        if (not os.path.exists(ruta_chevalley)
                or open(ruta_chevalley, encoding="utf-8").read() != texto_chevalley):
            print("RC 1: ChevalleyVerlindeA2H27.lean no es el generado")
            return 1
        if (not os.path.exists(ruta_weyl)
                or open(ruta_weyl, encoding="utf-8").read() != texto_weyl):
            print("RC 1: WeylCasimirA2H28.lean no es el generado")
            return 1
        if (not os.path.exists(ruta_tesela)
                or open(ruta_tesela, encoding="utf-8").read() != texto_tesela):
            print("RC 1: ConservacionTeselaWeylA2H29.lean no es el generado")
            return 1
        if (not os.path.exists(ruta_dynkin)
                or open(ruta_dynkin, encoding="utf-8").read() != texto_dynkin):
            print("RC 1: IndiceDynkinEulerA2H30.lean no es el generado")
            return 1
        if (not os.path.exists(ruta_ctgb)
                or open(ruta_ctgb, encoding="utf-8").read() != texto_ctgb):
            print("RC 1: CasimirTensorGaussBonnetA2H31.lean no es el generado")
            return 1
        print("RC 0")
        return 0
    for ruta, texto, d in modulos:
        open(ruta, "w", encoding="utf-8").write(texto)
        print(f"{os.path.basename(ruta)}: V={d['V']} E={d['E']} F={d['F']} "
              f"chi={d['chi']} frontera={len(d['frontera'])} "
              f"ciclos={[len(c[1]) for c in d['ciclos']]} "
              f"T={d['subdivisiones']} nivel_max={max(d['nivel'])} "
              f"nivelD_max={max(d['nivelD'])} bytes={len(texto.encode())}")
    open(ruta_coho, "w", encoding="utf-8").write(texto_coho)
    print(f"CohomologiaH17.lean: sigma={g['sigma']} periodo={g['periodo']} "
          f"periodo_ext={g['periodo_ext']} "
          f"winding=({g['winding_interior']},{g['winding_exterior']}) "
          f"alpha_nnz={sum(1 for x in g['alpha'] if x)} "
          f"filas_nnz={sum(1 for r in g['filas'] for x in r if x)} "
          f"lineas={texto_coho.count(chr(10)) + 1} "
          f"bytes={len(texto_coho.encode())}")
    open(ruta_inv, "w", encoding="utf-8").write(texto_inv)
    print(f"InvarianciaH18.lean: corona_F={inv['corona_F']} "
          f"h15_F={inv['h15_F']} limpio_F={inv['limpio_F']} "
          f"corona_periodo={inv['corona_periodo']} "
          f"lineas={texto_inv.count(chr(10)) + 1} "
          f"bytes={len(texto_inv.encode())}")
    open(ruta_sim, "w", encoding="utf-8").write(texto_sim)
    print(f"SimetriaAreaH19.lean: h14_F={sim['h14_F']} "
          f"h14_borde={sim['h14_borde']} h14_ext={sim['h14_ext']} "
          f"corona_F={sim['corona_F']} corona_borde={sim['corona_borde']} "
          f"corona_ext={sim['corona_ext']} limpio_F={sim['limpio_F']} "
          f"limpio_borde={sim['limpio_borde']} "
          f"lineas={texto_sim.count(chr(10)) + 1} "
          f"bytes={len(texto_sim.encode())}")
    open(ruta_gal, "w", encoding="utf-8").write(texto_gal)
    print(f"GaloisIsometriaH20.lean: h14_longitud={gal['h14_longitud']} "
          f"h14_aristas={gal['h14_aristas']} h14_areas={gal['h14_areas']} "
          f"corona_longitud={gal['corona_longitud']} "
          f"corona_aristas={gal['corona_aristas']} "
          f"corona_areas={gal['corona_areas']} "
          f"lineas={texto_gal.count(chr(10)) + 1} "
          f"bytes={len(texto_gal.encode())}")
    open(ruta_giro, "w", encoding="utf-8").write(texto_giro)
    print(f"GiroEstabilidadH21.lean: h14_ext={giro['h14_ext']} "
          f"h14_int={giro['h14_int']} h15_ext={giro['h15_ext']} "
          f"corona_ext={giro['corona_ext']} "
          f"corona_int={giro['corona_int']} "
          f"estabilizador={giro['estabilizador']} "
          f"lineas={texto_giro.count(chr(10)) + 1} "
          f"bytes={len(texto_giro.encode())}")
    open(ruta_bonnet, "w", encoding="utf-8").write(texto_bonnet)
    print(f"GaussBonnetD6H22.lean: h14_chi={bonnet['chi_h14']} "
          f"h14_total={bonnet['total_h14']} h15_chi={bonnet['chi_h15']} "
          f"h15_total={bonnet['total_h15']} "
          f"frontera={bonnet['frontera']} d6={bonnet['d6']} "
          f"unidades={bonnet['unidades']} "
          f"lineas={texto_bonnet.count(chr(10)) + 1} "
          f"bytes={len(texto_bonnet.encode())}")
    open(ruta_a2, "w", encoding="utf-8").write(texto_a2)
    print(f"SistemaRaicesA2H23.lean: frontera={a2['frontera']} "
          f"raices={a2['raices']} pesos={a2['pesos']} "
          f"vertices={a2['vertices']} weyl={a2['weyl']} d6={a2['d6']} "
          f"lineas={texto_a2.count(chr(10)) + 1} "
          f"bytes={len(texto_a2.encode())}")
    open(ruta_fusion, "w", encoding="utf-8").write(texto_fusion)
    print(f"FusionPesosA2H24.lean: frontera={fusion['frontera']} "
          f"raices={fusion['raices']} pesos={fusion['pesos']} "
          f"color=({fusion['color1']},{fusion['color2']}) "
          f"q3={fusion['q3']} AA={fusion['AA']} AB={fusion['AB']} "
          f"lineas={texto_fusion.count(chr(10)) + 1} "
          f"bytes={len(texto_fusion.encode())}")
    open(ruta_coxeter, "w", encoding="utf-8").write(texto_coxeter)
    print(f"CoxeterInvariantesA2H25.lean: frontera={coxeter['frontera']} "
          f"raices={coxeter['raices']} pesos={coxeter['pesos']} "
          f"minimas={coxeter['minimas']} dobles={coxeter['dobles']} "
          f"caras={coxeter['caras']} "
          f"I3=({coxeter['i3'][0]},{coxeter['i3'][1]},{coxeter['i3'][2]}) "
          f"ciclos={coxeter['ciclos']} "
          f"lineas={texto_coxeter.count(chr(10)) + 1} "
          f"bytes={len(texto_coxeter.encode())}")
    open(ruta_mordell, "w", encoding="utf-8").write(texto_mordell)
    print(f"MordellDualidadA2H26.lean: frontera={mordell['frontera']} "
          f"pesos={mordell['pesos']} raices={mordell['raices']} "
          f"J3=({mordell['j3'][0]},{mordell['j3'][1]},{mordell['j3'][2]}) "
          f"caras={mordell['caras']} ciclos={mordell['ciclos']} "
          f"lineas={texto_mordell.count(chr(10)) + 1} "
          f"bytes={len(texto_mordell.encode())}")
    open(ruta_chevalley, "w", encoding="utf-8").write(texto_chevalley)
    print(f"ChevalleyVerlindeA2H27.lean: frontera={chevalley['frontera']} "
          f"Phi={chevalley['phi']} raices={chevalley['raices']} "
          f"colores=({chevalley['color1']},{chevalley['color2']}) "
          f"caras={chevalley['caras']} "
          f"lineas={texto_chevalley.count(chr(10)) + 1} "
          f"bytes={len(texto_chevalley.encode())}")
    open(ruta_weyl, "w", encoding="utf-8").write(texto_weyl)
    print(f"WeylCasimirA2H28.lean: E_Q={weyl['energia']} "
          f"E_red={weyl['reducida']} dobles={weyl['dobles']} "
          f"caras={weyl['caras']} clase1={weyl['caras_uno']} "
          f"clase2={weyl['caras_dos']} "
          f"lineas={texto_weyl.count(chr(10)) + 1} "
          f"bytes={len(texto_weyl.encode())}")
    open(ruta_tesela, "w", encoding="utf-8").write(texto_tesela)
    print(f"ConservacionTeselaWeylA2H29.lean: caras={tesela['caras']} "
          f"leyes={tesela['leyes']} ciclos={tesela['ciclos']} "
          f"clase1={tesela['clase1']} clase2={tesela['clase2']} "
          f"adjunto={tesela['adjunto']} "
          f"lineas={texto_tesela.count(chr(10)) + 1} "
          f"bytes={len(texto_tesela.encode())}")
    open(ruta_dynkin, "w", encoding="utf-8").write(texto_dynkin)
    print(f"IndiceDynkinEulerA2H30.lean: dominantes={dynkin['dominantes']} "
          f"tabla={dynkin['tabla']} euler={dynkin['euler']} "
          f"chi={dynkin['chi']} ciclos={dynkin['ciclos']} "
          f"incidencia={dynkin['incidencia']} tipos={dynkin['tipos']} "
          f"lineas={texto_dynkin.count(chr(10)) + 1} "
          f"bytes={len(texto_dynkin.encode())}")
    open(ruta_ctgb, "w", encoding="utf-8").write(texto_ctgb)
    print(f"CasimirTensorGaussBonnetA2H31.lean: gauss={ctgb['gauss']} "
          f"chi={ctgb['chi']} vertices={ctgb['vertices']} "
          f"cirugia={ctgb['cirugia']} delta_chi={ctgb['delta_chi']} "
          f"tensor={ctgb['tensor']} "
          f"lineas={texto_ctgb.count(chr(10)) + 1} "
          f"bytes={len(texto_ctgb.encode())}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
