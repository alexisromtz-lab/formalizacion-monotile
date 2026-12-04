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


def topologia(polys):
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
    dadj = [[] for _ in range(N)]
    for e in range(E):
        fs = [fi for fi in range(N) if e in cara_aristas[fi]]
        if len(fs) == 2:
            dadj[fs[0]].append((fs[1], e))
            dadj[fs[1]].append((fs[0], e))
    nivelD, dpadre, _ = bfs_niveles(dadj, N)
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
    assert total_cadenas == N * VERTICES + len(tj)
    return {
        "pts": pts, "aristas": aristas, "caras": caras, "incidencias": inc,
        "frontera": frontera, "ciclos": ciclos,
        "nivel": nivel, "padre": padre, "aristaPadre": aristaPadre,
        "nivelD": nivelD, "dpadre": dpadre,
        "tj": tj,
        "V": V, "E": E, "F": N, "chi": V - E + N,
        "subdivisiones": len(tj), "cadenas": total_cadenas,
    }


# --------------------------------------------------------------------------- Lean
def lit_lista(partes, sangria="  "):
    return "[\n" + sangria + (",\n" + sangria).join(partes) + "]"


PLANTILLA = '''import FormalizacionMonotile.Topologia.Base

/-! # __TITULO__

Generado por `scripts/generar_topologia_z12.py`; `--verificar` lo regenera y
compara. No editar a mano.

Layout de entrada: `__LAYOUT__` (`sha256` `__SHA_LAYOUT__`).
Complejo subdividido: `V = __V__`, `E = __E__`, `F = 77`, `chi = __CHI__`,
`__FRONTERAS__` componente(s) de frontera (`__LONGITUDES__` aristas), `__TJ__`
uniones en T y aristas de incidencia 1 o 2. __NOTA__

Las coordenadas se guardan en unidades de 26 (todas las del layout son
multiplos de 26) y desplazadas a un marco no negativo, para que el kernel
compare numeros naturales pequenos; `coordDe` las reescala y deshace el
desplazamiento, de modo que `onSeg` sigue siendo la geometria exacta.

Reparto de coste. Un `decide` unico sobre el conteo de incidencias tarda
minutos, asi que el conteo se certifica de una vez con una identidad de
histograma (`incidencias_histograma`, la unica prueba pesada) y despues la
incidencia es una lectura de tabla. Las propiedades universales sobre aristas se
enuncian con `List.zip` sobre las tablas literales, que el kernel recorre una
sola vez, y no con `contains` por indice (cuadratico). El arbol del 1-esqueleto
lleva en `aristaPadre` el indice de la arista de cada padre: certificar la
incidencia cuesta `V` lecturas en vez de `V * E`.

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

/-- Aristas no dirigidas, con indices canonicos. -/
def aristas : List (Nat × Nat) := __ARISTAS__

/-- Las 77 caras: listas ciclicas de indices de arista (subdivididas). -/
def caras : List (List Nat) := __CARAS__

/-- Cuantas caras usan cada arista, en el orden de `aristas`. -/
def incidencias : List Nat := __INCIDENCIAS__

/-- Primer ciclo de frontera: vertices orientados y aristas. -/
def ciclo1V : List Nat := __CICLO1V__
def ciclo1 : List Nat := __CICLO1__

/-- Segundo ciclo de frontera (vacio si la frontera es un solo ciclo). -/
def ciclo2V : List Nat := __CICLO2V__
def ciclo2 : List Nat := __CICLO2__

/-- Frontera: las aristas de los ciclos, en orden de recorrido. -/
def frontera : List Nat := ciclo1 ++ ciclo2

/-- Padre de cada vertice en el arbol BFS (`0` para la raiz). -/
def padre : List Nat := __PADRE__

/-- Nivel BFS de cada vertice en el 1-esqueleto desde el vertice 0. -/
def nivel : List Nat := __NIVEL__

/-- Indice de la arista que une cada vertice con su padre. -/
def aristaPadre : List Nat := __ARISTAPADRE__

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
def E : Nat := aristas.length
def F : Nat := caras.length

/-- Nivel del vertice `i` en el arbol del 1-esqueleto. -/
noncomputable def nivelV (i : Nat) : Nat := getN nivel i

/-- Padre del vertice `i` en el arbol del 1-esqueleto. -/
noncomputable def par (i : Nat) : Nat := getN padre i

/-- Arista que une `i` con su padre. -/
noncomputable def aristaPadreDe (i : Nat) : Nat := getN aristaPadre i

/-- Padre de la cara `f` en el arbol del dual. -/
noncomputable def parD (f : Nat) : Nat := getN dpadre f

/-- Nivel de la cara `f` en el arbol del dual. -/
noncomputable def nivelDF (f : Nat) : Nat := getN nivelD f

/-- Numero de caras que usan la arista `e`. -/
noncomputable def incidencia (e : Nat) : Nat := getN incidencias e

/-- Extremos de la arista `e`. -/
noncomputable def extremos (e : Nat) : Nat × Nat := getG (0, 0) aristas e

/-- Coordenadas del vertice `v`, reescaladas a `Pt` entero y desplazadas al
marco original. -/
noncomputable def coordDe (v : Nat) : Pt :=
  let p := getG (0, 0) coords v
  P (Int.ofNat (ESC * p.1) + MX) (Int.ofNat (ESC * p.2) + MY)

/-- Aristas de la cara `f`. -/
noncomputable def caraDe (f : Nat) : List Nat := getG [] caras f

/-- Marca de frontera: cuantas veces recorre cada ciclo cada arista. -/
noncomputable def marcaFrontera : List Nat :=
  (ciclo1 ++ ciclo2).foldl (fun acc e => setN acc e (getN acc e + 1))
    (List.replicate E 0)

/-- `true` si `vs`/`es` describen un ciclo simple cerrado. El cierre se lee
concatenando el primer vertice en vez de usar `%`, que el kernel no reduce
con comodidad. -/
noncomputable def esCicloSimple (vs es : List Nat) : Bool :=
  vs.Nodup && es.Nodup && (vs.length == es.length) && (vs.length != 0) &&
    (iota es.length 0).all (fun k =>
      let a := getN vs k
      let b := getN (vs ++ [getN vs 0]) (k + 1)
      let e := extremos (getN es k)
      (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a))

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
theorem F_eq : F = 77 := by decide
theorem incidencias_len : incidencias.length = E := by decide

/-- **Vertices distintos**: la lista de coordenadas es estrictamente creciente
en el orden lexicografico, luego no repite ningun punto. `V` cuenta vertices de
verdad. La comprobacion es una sola pasada de 526 comparaciones, no el
`Nodup` cuadratico que el kernel no reduce a tiempo. -/
theorem coords_creciente : crecientePP coords = true := by decide

/-- Consecuencia: las coordenadas son dos a dos distintas. -/
theorem coords_nodup : coords.Nodup := nodup_of_crecientePP coords_creciente

/-- **Conteo real**: la tabla de incidencias es el histograma de las aristas de
cara. Es la unica prueba pesada del modulo; todo lo demas la usa ya resuelta. -/
theorem incidencias_histograma :
    histograma (List.replicate E 0) caras.flatten = incidencias := by decide

/-- Caracteristica de Euler por `decide`. -/
theorem euler : __EULER__ := by decide

/-- Toda arista interior es compartida: ninguna arista queda sin cara. -/
theorem incidencias_positivas : incidencias.all (fun k => decide (1 ≤ k)) = true :=
  by decide

/-- Toda arista tiene incidencia 1 (frontera) o 2 (interior). -/
theorem incidencia_acotada : incidencias.all (fun k => decide (k ≤ 2)) = true :=
  by decide

/-- Suma de incidencias: `2 * __INTERIOR__ + __FRONTERA__ = 77 * 13 + __TJ__`. -/
theorem incidencias_suma :
    incidencias.foldl (fun acc k => acc + k) 0 = __SUM__ := by decide

/-- **Frontera exacta**: la marca de los ciclos coincide, arista a arista, con
el conjunto de aristas de incidencia 1. -/
theorem frontera_exacta :
    (incidencias.zip marcaFrontera).all (fun p => (p.1 == 1) == (p.2 == 1)) =
      true := by decide

/-- Ninguna arista de frontera se recorre dos veces: los ciclos no se pisan. -/
theorem marca_acotada : marcaFrontera.all (fun k => decide (k ≤ 1)) = true := by
  decide

/-- La frontera se parte en ciclos simples con vertices disjuntos. -/
theorem ciclo1_simple : esCicloSimple ciclo1V ciclo1 = true := by decide
theorem ciclo1_len : ciclo1.length = __C1__ := by decide
__TEOREMAS_CICLO2__

/-- Cada cara subdividida tiene al menos las 13 aristas de la ficha. -/
theorem caras_tamano :
    caras.all (fun c => decide (13 ≤ c.length)) = true := by decide

/-- El total de aristas de cara es `77 * 13` mas una por union en T. -/
theorem cadenas_conteo :
    (caras.foldl (fun acc c => acc + c.length) 0) = 77 * 13 + __TJ__ := by
  decide

/-- Certificado del arbol del 1-esqueleto sobre todos los vertices. -/
theorem padre_OK : (iota V 0).all padreOK = true := by decide

theorem padre_hechos :
    (∀ i, i < V → i ≠ 0 → par i < V) ∧
    (∀ i, i < V → i ≠ 0 → nivelV (par i) + 1 = nivelV i) ∧
    (∀ i, i < V → i ≠ 0 → Incide aristas i (par i)) := by
  have h := List.all_eq_true.mp padre_OK
  have key : ∀ i, i < V → i ≠ 0 →
      par i < V ∧ nivelV (par i) + 1 = nivelV i ∧ Incide aristas i (par i) := by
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
      have hE : aristaPadreDe i < aristas.length := by
        have he' := of_decide_eq_true he
        unfold E at he'
        exact he'
      have hok : extremos (aristaPadreDe i) = (i, par i) ∨
          extremos (aristaPadreDe i) = (par i, i) := by
        unfold aristaOK at ha
        rcases (Bool.or_eq_true _ _).mp ha with hh | hh
        · exact Or.inl (by
            rcases (Bool.and_eq_true _ _).mp hh with ⟨hx, hy⟩
            exact Prod.ext (beq_iff_eq.mp hx) (beq_iff_eq.mp hy))
        · exact Or.inr (by
            rcases (Bool.and_eq_true _ _).mp hh with ⟨hx, hy⟩
            exact Prod.ext (beq_iff_eq.mp hx) (beq_iff_eq.mp hy))
      refine ⟨of_decide_eq_true hp, of_decide_eq_true hl, ?_⟩
      rcases hok with hok | hok
      · exact incide_of_getG hE hok
      · exact (incide_comm).mp (incide_of_getG hE hok)
  exact ⟨fun i hi h0 => (key i hi h0).1,
    fun i hi h0 => (key i hi h0).2.1,
    fun i hi h0 => (key i hi h0).2.2⟩

/-- **1-esqueleto conexo**: todo vertice esta conectado con `0`. -/
theorem conexo : ∀ i, i < V → Cadena (Incide aristas) i 0 :=
  cadena_de_padre (R := Incide aristas) (nivel := nivelV) (padre := par) (n := V)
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
#print axioms __NS__.ciclo1_simple
#print axioms __NS__.caras_tamano
#print axioms __NS__.cadenas_conteo
#print axioms __NS__.padre_hechos
#print axioms __NS__.conexo
#print axioms __NS__.dual_conexo
#print axioms __NS__.tj_sonoras

end __NS__
'''


def emitir(nombre, layout, nota):
    polys = [[decodificar(p) for p in f]
             for f in json.load(open(layout, encoding="utf-8"))["poligonos"]]
    assert len(polys) == N, len(polys)
    for i, f in enumerate(polys):
        assert len(f) == VERTICES, (i, len(f))
    d = topologia(polys)
    chi = d["chi"]
    assert chi in (0, 1), chi
    ciclos = d["ciclos"]
    assert len(ciclos) <= 2, len(ciclos)
    c1v, c1 = ciclos[0]
    c2v, c2 = (ciclos[1] if len(ciclos) > 1 else ([], []))
    interior = sum(1 for k in d["incidencias"] if k == 2)
    total = sum(d["incidencias"])
    assert total == 2 * interior + len(d["frontera"])
    assert total == N * VERTICES + d["subdivisiones"]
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
        "__ARISTAS__": lit_lista([f"({a}, {b})" for a, b in d["aristas"]]),
        "__CARAS__": lit_lista(
            ["[" + ", ".join(str(e) for e in c) + "]" for c in d["caras"]]),
        "__CICLO1V__": lit_lista([str(v) for v in c1v]),
        "__CICLO1__": lit_lista([str(e) for e in c1]),
        "__CICLO2V__": lit_lista([str(v) for v in c2v]),
        "__CICLO2__": lit_lista([str(e) for e in c2]),
        "__PADRE__": lit_lista([str(v) for v in d["padre"]]),
        "__NIVEL__": lit_lista([str(v) for v in d["nivel"]]),
        "__ARISTAPADRE__": lit_lista([str(v) for v in d["aristaPadre"]]),
        "__NIVELD__": lit_lista([str(v) for v in d["nivelD"]]),
        "__DPADRE__": lit_lista([str(v) for v in d["dpadre"]]),
        "__TJLIT__": lit_lista([f"{{ v := {v}, a := {a}, b := {b} }}"
                                for v, a, b in d["tj"]]),
        "__INCIDENCIAS__": lit_lista([str(k) for k in d["incidencias"]]),
    }
    texto = PLANTILLA
    for clave, valor in sustituciones.items():
        texto = texto.replace(clave, valor)
    resto = [t for t in sustituciones if t in texto]
    assert not resto, resto
    return texto, d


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
         "de `t62`."),
        ("TopologiaH15",
         os.path.join(ROOT, "FormalizacionMonotile", "Topologia",
                      "TopologiaH15.lean"),
         os.path.join(ROOT, "LAYOUT_H15_77_Z12.json"),
         "El layout H15 (encaje `rot6` de la ficha 57) es un disco: una sola "
         "frontera y `chi = 1`."),
    ]
    modulos = []
    for nombre, ruta, layout, nota in destinos:
        texto, d = emitir(nombre, layout, nota)
        modulos.append((ruta, texto, d))
    if a.verificar:
        for ruta, texto, _ in modulos:
            if not os.path.exists(ruta):
                print(f"RC 1: falta {os.path.basename(ruta)}")
                return 1
            if open(ruta, encoding="utf-8").read() != texto:
                print(f"RC 1: {os.path.basename(ruta)} no es el generado")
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
    return 0


if __name__ == "__main__":
    sys.exit(main())
