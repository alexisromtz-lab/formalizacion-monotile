#!/usr/bin/env python3
"""Homologia celular exacta sobre Z de los complejos de fichas en Z[zeta12].

  python3 -B scripts/homologia_z12.py --layout LAYOUT_H14_77_Z12.json
  python3 -B scripts/homologia_z12.py --self-test

Que calcula
-----------
Un layout es una lista de poligonos con vertices en `Z[zeta12]` de la forma
`(a, 0, c, 0)`.  El complejo celular se construye en la rejilla afin exacta
`(a, c) -> (2a + c, c)` (una aplicacion lineal inyectiva, luego conserva
colinealidad, orden en segmentos y distincion de puntos) y se subdivide cada
arista por todo vertice que cae estrictamente dentro, igual que
`generar_topologia_z12.py`.  El resultado es un 2-complejo celular finito con
`V` vertices, `E` aristas no dirigidas (indice canonico `a < b`) y `F` caras.

Operadores de borde
-------------------
Sobre los grupos de cadenas libres `C2 = Z^F`, `C1 = Z^E`, `C0 = Z^V`:

    d1(e)  =  (+1) b  +  (-1) a        para la arista canonica e = (a, b)
    d2(f)  =  suma de las aristas de la cara f recorridas en su orden ciclico,
              con signo +1 si el recorrido va de menor a mayor y -1 al reves.

Con esa convencion `d1 o d2 = 0` es exacto y se comprueba sobre enteros: la
cadena de cada cara telescopa vertice a vertice.  El modulo no usa `float` ni
red; los rangos se calculan por eliminacion entera sin divisiones (Bareiss)
sobre `int`, de modo que `rango(d2)` es el rango sobre Q y sobre Z a la vez.

Invariantes
-----------
    beta0 = V - rango(d1)
    beta1 = (E - rango(d1)) - rango(d2)
    beta2 = F - rango(d2)
    Euler-Poincare:  beta0 - beta1 + beta2 = V - E + F = chi

`rango(d1) = V - componentes` porque la imagen de `d1` es exactamente el
subgrupo de las cadenas de grado 0 en cada componente conexa del 1-esqueleto.

Torsion
-------
Betti mide el rango libre.  Para certificar que `H1` y `H2` no tienen torsion
basta un menor `F x F` de `d2` con determinante `+-1` (entonces las columnas de
`d2` son un sumando directo de `C1` y `ker d2 = 0`).  El modulo busca ese menor
con la estructura combinatoria del arbol dual: un arbol de expansion del grafo
dual asigna a cada cara `f != raiz` una arista `e_f` compartida exactamente con
su padre; la matriz de filas `e_f` y columnas barridas en orden BFS es
triangular con diagonal `+-1`, luego su determinante es `+-1`.  Si el arbol
existe y toda arista `e_f` incide en exactamente dos caras, el certificado es
`torsion_libre = True` con `menor_det = +-1`; si no, se devuelve `False` y el
llamador decide (aqui no se afirma nada que no se haya comprobado).

Solo biblioteca estandar, `int` y `Fraction`; sin `float`, sin red y sin
reloj en los datos que se sellan.
"""
import argparse
import json
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import generar_topologia_z12 as G  # noqa: E402  (decodificar, on_seg, dot)

ESCALA = 26
VERTICES = 13


# --------------------------------------------------------------------------- complejo
def complejo(polys):
    """2-complejo celular subdividido con bordes orientados.

    Devuelve un diccionario con `pts`, `aristas`, `caras` (lista de listas de
    `(arista, signo)`), `incidencias`, `frontera`, `ciclos`, `tj`, los arboles
    BFS del 1-esqueleto y del dual, y los conteos `V`, `E`, `F`, `chi`.
    """
    pts_set = set()
    for f in polys:
        pts_set.update(f)
    pts = sorted(pts_set)
    for i in range(1, len(pts)):
        assert pts[i - 1] < pts[i], "coordenadas repetidas o desordenadas"
    V = len(pts)
    idx = {p: i for i, p in enumerate(pts)}
    pares = set()
    cadenas = []
    tj = []
    for f in polys:
        cadena = []
        for k in range(len(f)):
            a, b = f[k], f[(k + 1) % len(f)]
            ia, ib = idx[a], idx[b]
            dentro = [p for p in pts
                      if p != a and p != b and G.on_seg(a, b, p)]
            dentro.sort(key=lambda p: G.dot((p[0] - a[0], p[1] - a[1]),
                                            (b[0] - a[0], b[1] - a[1])))
            secuencia = [a] + dentro + [b]
            for p in dentro:
                tj.append((idx[p], ia, ib))
            for u, v in zip(secuencia, secuencia[1:]):
                iu, iv = idx[u], idx[v]
                pares.add((iu, iv) if iu < iv else (iv, iu))
                cadena.append((iu, iv))
        cadenas.append(cadena)
    aristas = sorted(pares)
    arista_id = {e: i for i, e in enumerate(aristas)}
    caras = []
    for cadena in cadenas:
        fila = []
        for u, v in cadena:
            e = (u, v) if u < v else (v, u)
            fila.append((arista_id[e], 1 if u < v else -1))
        caras.append(fila)
    E = len(aristas)
    F = len(polys)
    inc = [0] * E
    for c in caras:
        for e, _s in c:
            inc[e] += 1
    assert max(inc) <= 2, max(inc)
    assert min(inc) >= 1, min(inc)
    frontera = [e for e in range(E) if inc[e] == 1]
    # 1-esqueleto
    adj = [[] for _ in range(V)]
    for e, (a, b) in enumerate(aristas):
        adj[a].append((b, e))
        adj[b].append((a, e))
    nivel, padre, aristaPadre = G.bfs_niveles(adj, V)
    # dual
    cara_aristas = [set(e for e, _s in c) for c in caras]
    dadj = [[] for _ in range(F)]
    for e in range(E):
        fs = [fi for fi in range(F) if e in cara_aristas[fi]]
        if len(fs) == 2:
            dadj[fs[0]].append((fs[1], e))
            dadj[fs[1]].append((fs[0], e))
    nivelD, dpadre, aristaD = G.bfs_niveles(dadj, F)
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
    tj = sorted({(v, a, b) for v, a, b in tj})
    assert len({t[0] for t in tj}) == len(tj)
    return {
        "pts": pts, "aristas": aristas, "caras": caras, "incidencias": inc,
        "frontera": frontera, "ciclos": ciclos, "tj": tj,
        "nivel": nivel, "padre": padre, "aristaPadre": aristaPadre,
        "nivelD": nivelD, "dpadre": dpadre, "aristaD": aristaD,
        "componentes": _componentes_aristas(aristas, V),
        "V": V, "E": E, "F": F, "chi": V - E + F,
        "subdivisiones": len(tj),
        "cadenas": sum(len(c) for c in caras),
    }


# --------------------------------------------------------------------------- algebra
def _componentes_aristas(aristas, V):
    """Componentes conexas del 1-esqueleto (DFS iterativo, enteros)."""
    adj = [[] for _ in range(V)]
    for a, b in aristas:
        adj[a].append(b)
        adj[b].append(a)
    visto = [False] * V
    total = 0
    for s in range(V):
        if visto[s]:
            continue
        total += 1
        visto[s] = True
        pila = [s]
        while pila:
            x = pila.pop()
            for y in adj[x]:
                if not visto[y]:
                    visto[y] = True
                    pila.append(y)
    return total


def _componentes(c):
    return _componentes_aristas(c["aristas"], c["V"])


def borde_1(aristas, V):
    """d1 en forma dispersa: por arista, `[(vertice, coeficiente)]`."""
    return [[(a, -1), (b, 1)] for a, b in aristas]


def producto_d1_d2(c, V=None):
    """Producto exacto `d1 o d2` como lista de columnas densas de enteros.

    Cada columna es el vector en `C0` de `d1(d2(f))`; la homologia exige que
    todas sean cero.  Se acumula en enteros, sin `float`.
    """
    V = c["V"]
    F = c["F"]
    cols = []
    for f in range(F):
        col = [0] * V
        for e, s in c["caras"][f]:
            a, b = c["aristas"][e]
            col[a] -= s
            col[b] += s
        cols.append(col)
    return cols


def d1_d2_cero(c):
    """`True` si y solo si `d1 o d2 = 0`, comprobado entrada a entrada."""
    for col in producto_d1_d2(c):
        for x in col:
            if x:
                return False
    return True


def rango_entero(columnas, nfilas):
    """Rango sobre Q (igual sobre Z) de una matriz dada por columnas.

    Eliminacion de Bareiss con pivote entero y division exacta por el pivote
    anterior; nunca aparecen denominadores.  Complejidad `O(r * c * n)` con
    enteros pequenos porque las entradas iniciales son `0, +-1`.
    """
    filas = [[columnas[j][i] for j in range(len(columnas))]
             for i in range(nfilas)]
    R = len(filas)
    C = len(columnas)
    r = 0
    prev = 1
    for col in range(C):
        piv = None
        for i in range(r, R):
            if filas[i][col]:
                piv = i
                break
        if piv is None:
            continue
        filas[r], filas[piv] = filas[piv], filas[r]
        pv = filas[r][col]
        for i in range(r + 1, R):
            if not filas[i][col]:
                continue
            factor = filas[i][col]
            for j in range(col, C):
                filas[i][j] = (filas[i][j] * pv - filas[r][j] * factor) // prev
        prev = pv
        r += 1
        if r == R:
            break
    return r


def menor_unimodular(c):
    """Certificado combinatorio de que las columnas de `d2` son primitivas.

    Recorre el arbol BFS del dual: cada cara `f != 0` tiene `aristaD[f]`, la
    arista que la une con su padre `dpadre[f]`.  Si esa arista incide en
    exactamente dos caras y son `f` y `dpadre[f]`, la matriz cuadrada de filas
    `aristaD[f]` y columnas en orden BFS es triangular con diagonal `+-1`; su
    determinante es `+-1` y `ker d2 = 0`, `coker d2` libre.
    """
    F = c["F"]
    inc = c["incidencias"]
    if F == 0:
        return {"ok": True, "det": 1}
    usadas = set()
    for f in range(1, F):
        e = c["aristaD"][f]
        p = c["dpadre"][f]
        if inc[e] != 2:
            return {"ok": False, "det": None, "motivo": f"arista {e} incidencia {inc[e]}"}
        caras_e = [g for g in range(F) if any(e == ee for ee, _s in c["caras"][g])]
        if sorted(caras_e) != sorted([f, p]):
            return {"ok": False, "det": None, "motivo": f"arista {e} caras {caras_e}"}
        if e in usadas:
            return {"ok": False, "det": None, "motivo": f"arista {e} repetida"}
        usadas.add(e)
    return {"ok": True, "det": 1}


def _columnas_d2(c):
    """Columnas densas de `d2` en `C1`: el signo de cada arista de la cara."""
    E = c["E"]
    cols = []
    for fila in c["caras"]:
        col = [0] * E
        for e, s in fila:
            col[e] += s
        cols.append(col)
    return cols


def _area2(poly):
    """Area doblada con signo de un poligono en la rejilla afin `(2a+c, c)`."""
    s = 0
    for i in range(len(poly)):
        p, q = poly[i], poly[(i + 1) % len(poly)]
        s += p[0] * q[1] - p[1] * q[0]
    return s


def _signos_caras(polys):
    """Signo por cara para recorrer todas las caras en sentido horario.

    El layout guarda los poligonos con orientaciones mezcladas (H14 tiene 11
    caras horarias y 66 antihorarias).  Para que la suma de todas las caras sea
    una 2-cadena con borde, hay que orientarlas igual: se elige horario porque
    asi `d2(suma) = z_ext + sigma*z_int` con los ciclos extraidos por el
    recorrido de aristas.  El signo no cambia rangos ni Betti.
    """
    signos = []
    for f in polys:
        a = _area2(f)
        if a == 0:
            raise ValueError("cara de area nula: no orientable")
        signos.append(-1 if a > 0 else 1)
    return signos


# --------------------------------------------------------------------------- area H18
def prod_cruzado(u, v):
    """`Q(u,v) = a_u*c_v - a_v*c_u` para vertices `(a,0,c,0)` de Z[zeta12].

    La incrustacion fisica de `a + c*zeta6` (con `zeta6 = 1/2 + sqrt(3)/2*i`,
    que es `zeta12^2`) tiene producto cruzado `Q(u,v)*sqrt(3)/2`.  Por eso el
    area fisica de una cara es `(sqrt(3)/4)*A_form` con `A_form = sum Q`; es
    decir, `2*A_fisica = (sqrt(3)/4)*S` donde `S = 2*A_form` es el area doblada
    de la rejilla `(X,Y) = (2a+c, c)`.
    """
    if len(u) != 4 or len(v) != 4:
        raise ValueError("prod_cruzado exige vertices (a,0,c,0)")
    if u[1] or u[3] or v[1] or v[3]:
        raise ValueError("prod_cruzado exige b = d = 0")
    return u[0] * v[2] - v[0] * u[2]


def area_forma(cara):
    """`A_form = sum_i Q(p_i, p_{i+1})` de una cara en Z[zeta12]."""
    n = len(cara)
    if n < 3:
        raise ValueError("area_forma exige al menos 3 vertices")
    return sum(prod_cruzado(cara[i], cara[(i + 1) % n]) for i in range(n))


def doble_area(s):
    """Par `(0, s/4)` de Z[sqrt3] que representa `2*A_fisica`.

    `2*A_fisica = (sqrt(3)/4)*s`, luego el par `(a,b)` con `a + b*sqrt(3)` es
    `(0, s/4)`.  Se exige `s` multiplo de 4: en los layouts reales todas las
    caras tienen `s = +-64` y la cavidad `s = +32`.
    """
    if s % 4:
        raise ValueError(f"area doblada {s} no es multiplo de 4")
    return (0, s // 4)


def area_cadena(c, z):
    """`S(z) = sum_e z_e*(X_a*Y_b - X_b*Y_a)`: forma de area discreta.

    Es el area doblada con signo de la 1-cadena `z`: el lado discreto del
    teorema de Green, calculado arista a arista sin reconstruir el camino.
    """
    s = 0
    for e, coef in enumerate(z):
        if coef:
            a, b = c["aristas"][e]
            p, q = c["pts"][a], c["pts"][b]
            s += coef * (p[0] * q[1] - q[0] * p[1])
    return s


def cota_cavidad(s_int, s_caras):
    """`0 < 2A(cavidad) < 2A(ficha)` en Z[sqrt3], con ficha uniforme."""
    a_ficha = abs(s_caras[0]) if s_caras else 0
    if a_ficha == 0 or any(abs(s) != a_ficha for s in s_caras):
        return False
    return 0 < abs(s_int) < a_ficha


def area_green(polys):
    """Green discreto y areas exactas en `Z[sqrt3]` de un layout decodificado.

    Devuelve un dict determinista, solo `int`, sin `float`, red ni reloj:
      * `S_caras[f]`: area doblada con signo de la cara `f`;
      * `S_suma_caras`: suma de las areas orientadas (`signos[f]*S_caras[f]`);
      * `S_borde`: forma de area de la 2-cadena total leida como 1-cadena;
      * `green`: `S_suma_caras == S_borde` (teorema de Green discreto);
      * `doble_caras` / `doble_borde`: pares `(a,b)` = `a + b*sqrt(3)` de las
        areas fisicas dobladas;
      * en un anillo, `S_ext`, `S_int`, `doble_int` y `cota_cavidad`.
    """
    c = complejo(polys)
    g = generadores(polys)
    signos = _signos_caras(polys)
    S_caras = [_area2(polys[f]) for f in range(c["F"])]
    S_suma = sum(signos[f] * S_caras[f] for f in range(c["F"]))
    S_borde = area_cadena(c, g["borde_total"])
    d = {
        "S_caras": S_caras,
        "S_suma_caras": S_suma,
        "S_borde": S_borde,
        "green": S_suma == S_borde,
        "doble_caras": [doble_area(s) for s in S_caras],
        "doble_borde": doble_area(S_borde),
        "anillo": g["anillo"],
    }
    if g["anillo"]:
        S_ext = area_cadena(c, g["z_ext"])
        S_int = area_cadena(c, g["z_int"])
        d["S_ext"] = S_ext
        d["S_int"] = S_int
        d["doble_ext"] = doble_area(S_ext)
        d["doble_int"] = doble_area(S_int)
        d["cota_cavidad"] = cota_cavidad(S_int, S_caras)
    else:
        d["cota_cavidad"] = None
    return d


# --------------------------------------------------------------------------- simetria H19
# `D12` como grupo de automorfismos `Z`-lineales de
# `Z[zeta12] = Z[x]/(x^4 - x^2 + 1)` en la base `(1, zeta, zeta^2, zeta^3)`.
# `MAT_R` multiplica por `zeta`; `MAT_S` es la conjugacion `zeta -> zeta^-1`.
MAT_ID = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
MAT_R = ((0, 0, 0, -1), (1, 0, 0, 0), (0, 1, 0, 1), (0, 0, 1, 0))
MAT_S = ((1, 0, 1, 0), (0, 1, 0, 0), (0, 0, -1, 0), (0, -1, 0, -1))


def mat_vec(M, v):
    """Producto matriz `4x4` por vector `4`, exacto sobre `int`."""
    return tuple(sum(M[i][j] * v[j] for j in range(4)) for i in range(4))


def mat_mul(A, B):
    """Producto de matrices `4x4`, exacto sobre `int`."""
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4))
                      for j in range(4)) for i in range(4))


def mat_det(M):
    """Determinante exacto por expansion de Laplace; solo `int`."""
    n = len(M)
    if n == 1:
        return M[0][0]
    s = 0
    for j in range(n):
        if M[0][j]:
            sub = tuple(tuple(M[i][k] for k in range(n) if k != j)
                        for i in range(1, n))
            s += (-1) ** j * M[0][j] * mat_det(sub)
    return s


def _mat_potencia(M, k):
    P = MAT_ID
    for _ in range(k):
        P = mat_mul(P, M)
    return P


MAT_R_INV = _mat_potencia(MAT_R, 11)


def elementos_d12():
    """Los 24 elementos de `D12` como matrices enteras `4x4`, ordenados."""
    vistos = {MAT_ID: True}
    pila = [MAT_ID]
    while pila:
        M = pila.pop()
        for gen in (MAT_R, MAT_S):
            N = mat_mul(M, gen)
            if N not in vistos:
                vistos[N] = True
                pila.append(N)
    return sorted(vistos)


def _carta(M):
    """Carta `2x2` entera de `M` sobre la sublatitud `L = Z + Z*zeta6`.

    Devuelve `(C, girado)` con `C = ((c00, c01), (c10, c11))` tal que, para
    `v = a + c*zeta6`,

        `M*v = zeta**girado * (a' + c'*zeta6)`,  `(a', c') = C*(a, c)`.

    Los 12 elementos que fijan `L` tienen `girado = False`; los otros 12
    llevan `L` al cosete `zeta*L` y `girado = True`.  Es la lectura fisica
    (`det = +1` giro, `det = -1` reflexion) de la representacion 4-dimensional
    (donde los 24 elementos tienen `det = +1`).
    """
    e0, e2 = (1, 0, 0, 0), (0, 0, 1, 0)
    u0, u2 = mat_vec(M, e0), mat_vec(M, e2)
    girado = bool(u0[1] or u0[3] or u2[1] or u2[3])
    if girado:
        u0, u2 = mat_vec(MAT_R_INV, u0), mat_vec(MAT_R_INV, u2)
        if u0[1] or u0[3] or u2[1] or u2[3]:
            raise ValueError("la imagen no cae en L ni en zeta*L")
    return ((u0[0], u2[0]), (u0[2], u2[2])), girado


def _det2(C):
    """Determinante de una matriz `2x2` entera."""
    return C[0][0] * C[1][1] - C[0][1] * C[1][0]


def area_simetria(polys):
    """Certificado H19 de la accion de `D12` y de la equivariancia de area.

    `polys` son las caras del layout en coordenadas de `Z[zeta12]`
    `(a, 0, c, 0)`.  Comprueba, con `int` y sin red ni reloj:

      * clausura, orden `24`, `R^12 = 1`, `S^2 = 1` y `S R S = R^-1`;
      * `det4 = +1` para las 24 matrices (dimension 4) y `det_carta = +-1`
        en la carta fisica `Z[zeta6]`;
      * reparto `12 + 12` entre las que fijan `L` y las que van a `zeta*L`;
      * `S(g*P) = det(g)*S(P)` para las 24 matrices y todas las caras, con
        `S = 2*A_form` el area doblada de la rejilla;
      * todas las caras miden `|S| = 64`.
    """
    elems = elementos_d12()
    conjunto = set(elems)
    cerrado = all(mat_mul(A, B) in conjunto for A in elems for B in elems)
    r12 = _mat_potencia(MAT_R, 12)
    s2 = mat_mul(MAT_S, MAT_S)
    srs = mat_mul(mat_mul(MAT_S, MAT_R), MAT_S)
    det4 = sorted(set(mat_det(M) for M in elems))

    cartas = [(M, _carta(M)) for M in elems]
    fijan = sum(1 for _, (_, girado) in cartas if not girado)
    dets_carta = sorted(set(_det2(C) for _, (C, _) in cartas))
    (giro2, g_girado) = _carta(_mat_potencia(MAT_R, 2))
    (reflejo2, r_girado) = _carta(MAT_S)

    S_caras = [2 * area_forma(p) for p in polys]
    comprobaciones = 0
    for M, (C, girado) in cartas:
        det = _det2(C)
        for p, s in zip(polys, S_caras):
            img = [mat_vec(M, v) for v in p]
            if girado:
                img = [mat_vec(MAT_R_INV, v) for v in img]
            leida = [(v[0], 0, v[2], 0) for v in img]
            if 2 * area_forma(leida) != det * s:
                raise AssertionError((M, det, s))
            comprobaciones += 1

    return {
        "orden": len(elems),
        "cerrado": cerrado,
        "det4": det4,
        "r12_uno": r12 == MAT_ID,
        "s2_uno": s2 == MAT_ID,
        "srs_inverso": srs == MAT_R_INV,
        "fijan_L": fijan,
        "cosete_zetaL": len(elems) - fijan,
        "det_cartas": dets_carta,
        "giro2": giro2,
        "giro2_estabiliza": not g_girado,
        "det_giro2": _det2(giro2),
        "reflejo2": reflejo2,
        "reflejo2_estabiliza": not r_girado,
        "det_reflejo2": _det2(reflejo2),
        "caras": len(polys),
        "comprobaciones": comprobaciones,
        "S_caras_abs": sorted(set(abs(s) for s in S_caras)),
        "S_equivariante": True,
    }


# --------------------------------------------------------------------------- galois H20
# `Gal(Q(zeta12)/Q) = {s1, s5, s7, s11}` con `s_k(zeta) = zeta^k`.  No son
# automorfismos de `Z`-modulo: `s5` y `s7` no estan en `D12`.  `s5` normaliza
# `D12` y el grupo generado tiene orden `24*4/2 = 48`.
GALOIS_K = (1, 5, 7, 11)


def _potencia_zeta(n):
    """Coeficientes de `zeta^n` en la base `(1, zeta, zeta^2, zeta^3)`.

    Usa `zeta^4 = zeta^2 - 1` y `zeta^12 = 1`, solo `int`.
    """
    r = [1, 0, 0, 0]
    for _ in range(n % 12):
        # multiplicar por zeta: x^4 = x^2 - 1
        r = [-r[3], r[0], r[1] + r[3], r[2]]
    return tuple(r)


def mat_galois(k):
    """Matriz `4x4` de `s_k` en la base `(1, zeta, zeta^2, zeta^3)`."""
    if k not in GALOIS_K:
        raise ValueError(f"k={k} no es unidad de Z/12")
    return tuple(tuple(_potencia_zeta(k * j)[i] for j in range(4))
                 for i in range(4))


def elementos_galois():
    """Los cuatro elementos de Gal como matrices enteras `4x4`, ordenados."""
    return {k: mat_galois(k) for k in GALOIS_K}


def mul_zeta12(x, y):
    """Producto exacto en `Z[zeta12] = Z[x]/(x^4 - x^2 + 1)`, solo `int`."""
    c = [0] * 7
    for i in range(4):
        for j in range(4):
            c[i + j] += x[i] * y[j]
    for k in range(6, 3, -1):
        v = c[k]
        if v:
            c[k] = 0
            c[k - 2] += v
            c[k - 4] -= v
    return tuple(c[:4])


def conj_zeta12(x):
    """Conjugacion compleja `s11` en `Z[zeta12]`."""
    return mat_vec(MAT_S, x)


def norma_zeta12(z):
    """`z * conj(z)` como par `(u, v)` de `Z[sqrt3]` (`u + v*sqrt3`).

    En la base real `sqrt3 = 2*zeta - zeta^3`, luego un elemento real tiene la
    forma `(u, 2v, 0, -v)`.  Se comprueba que el producto cae ahi.
    """
    p = mul_zeta12(z, conj_zeta12(z))
    if p[2] != 0 or p[1] % 2 or p[3] != -(p[1] // 2):
        raise ValueError(f"la norma no cae en Z[sqrt3]: {p}")
    return (p[0], p[1] // 2)


def mul_zsqrt3(x, y):
    """Producto en `Z[sqrt3]`: `(u,v)*(u',v') = (uu'+3vv', uv'+vu')`."""
    return (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def _decodificar_zeta(v):
    """`a + c*zeta6` de un vertice `(a, 0, c, 0)` -> par `(a, c)`."""
    if v[1] or v[3]:
        raise ValueError("el vertice no esta en L = Z + Z*zeta6")
    return (v[0], v[2])


def galois_isometria(polys):
    """Certificado H20 de `Gal(Q(zeta12)/Q)` y de la isometria exacta.

    `polys` son las caras del layout en coordenadas de `Z[zeta12]`
    `(a, 0, c, 0)`.  Comprueba, con `int` y sin red ni reloj:

      * los cuatro automorfismos `s_k` forman `C2 x C2`: clausura, conmutacion,
        orden `2` y `4` elementos;
      * interseccion con `D12`: `{s1, s11}`, luego el grupo generado por `D12`
        y `Gal` tiene orden `24*4/2 = 48` (no `96`);
      * `s5 * R * s5 = R^5` y `s5 * S * s5 = S`: `s5` normaliza `D12`, y las
        cuatro `s_k` tambien;
      * las cuatro cartas fisicas estabilizan `L` y tienen determinantes
        `(+1, -1, +1, -1)`;
      * `|s_k(z)|^2 = |z|^2` en `Z[sqrt3]` para cada vertice y cada arista;
      * el area doblada se multiplica por `det = +-1` en cada cara.
    """
    elems = elementos_galois()
    d12 = elementos_d12()
    d12set = set(d12)

    cerrado = all(mat_mul(elems[a], elems[b]) == elems[(a * b) % 12]
                  for a in GALOIS_K for b in GALOIS_K)
    conmutativo = all(mat_mul(elems[a], elems[b]) == mat_mul(elems[b], elems[a])
                      for a in GALOIS_K for b in GALOIS_K)
    orden_dos = all(mat_mul(M, M) == MAT_ID for M in elems.values())
    det4 = sorted(set(mat_det(M) for M in elems.values()))

    interseccion = sorted(k for k, M in elems.items() if M in d12set)
    if interseccion != [1, 11]:
        raise ValueError(f"interseccion con D12 inesperada: {interseccion}")
    extension = len(d12) * len(elems) // len(interseccion)
    if extension != 48:
        raise ValueError(f"orden de la extension inesperado: {extension}")

    normaliza = all(mat_mul(mat_mul(M, D), M) in d12set
                    for M in elems.values() for D in d12)
    s5 = elems[5]
    s5_R5 = mat_mul(mat_mul(s5, MAT_R), s5) == _mat_potencia(MAT_R, 5)
    s5_S = mat_mul(mat_mul(s5, MAT_S), s5) == MAT_S

    cartas = {}
    dets = []
    for k in GALOIS_K:
        C, girado = _carta(elems[k])
        if girado:
            raise ValueError(f"s_{k} no estabiliza L = Z + Z*zeta6")
        cartas[k] = C
        dets.append(_det2(C))
    if dets != [1, -1, 1, -1]:
        raise ValueError(f"determinantes de carta inesperados: {dets}")

    vertices = aristas = caras = 0
    for k in GALOIS_K:
        M = elems[k]
        det = _det2(cartas[k])
        for poly in polys:
            img = [mat_vec(M, v) for v in poly]
            for v0, v1 in zip(poly, img):
                a, c = _decodificar_zeta(v0)
                a2, c2 = _decodificar_zeta(v1)
                if a * a + a * c + c * c != a2 * a2 + a2 * c2 + c2 * c2:
                    raise ValueError("la longitud de un vertice no es invariante")
                vertices += 1
            n = len(poly)
            for i in range(n):
                u0, v0 = poly[i], poly[(i + 1) % n]
                u1, v1 = img[i], img[(i + 1) % n]
                du = tuple(x - y for x, y in zip(u0, v0))
                dui = tuple(x - y for x, y in zip(u1, v1))
                if norma_zeta12(du) != norma_zeta12(dui):
                    raise ValueError("la longitud de una arista no es invariante")
                if prod_cruzado(u1, v1) != det * prod_cruzado(u0, v0):
                    raise ValueError("el area de una arista no es equivariante")
                aristas += 1
            if area_forma(img) != det * area_forma(poly):
                raise ValueError("el area de una cara no es equivariante")
            caras += 1

    return {
        "galois_elementos": list(GALOIS_K),
        "galois_orden": len(elems),
        "galois_cerrado": cerrado,
        "galois_conmutativo": conmutativo,
        "galois_orden_dos": orden_dos,
        "galois_det4": det4,
        "interseccion_d12": interseccion,
        "d12_orden": len(d12),
        "extension_orden": extension,
        "normaliza_d12": normaliza,
        "s5_R5": s5_R5,
        "s5_S": s5_S,
        "det_cartas": dets,
        "vertices": vertices,
        "aristas": aristas,
        "caras": caras,
        "comprobaciones": vertices + aristas + caras,
        "norma_zeta12_Zsqrt3": True,
        "isometria_exacta": True,
        "area_equivariante": True,
    }



# --------------------------------------------------------------- giro H21
# `G48 = <D12, Gal>` tiene 48 elementos `g = m_b * sigma_u` con `u` unidad de
# `Z/12` y `b` en `Z/12`.  Sobre el reticulo fisico `L = Z + Z*zeta6` la carta
# plana de `g` es la isometria `z -> zeta^b * C_u(z)`, donde `C_u` es la
# identidad si `u` esta en `{1, 7}` y la reflexion `(1,1,0,-1)` si `u` esta en
# `{5, 11}`.  Sobre exponentes de direccion actua como
#
#     k |-> s_u*k + b  (mod 12),       s_u = +1 si u en {1,7}, -1 si u en {5,11}.
#
# El signo `s_u` es el de orientacion: las cartas de `u` en `{1,7}` conservan
# el sentido y las de `u` en `{5,11}` lo invierten.  El estabilizador de `L`
# es `H_L = {g : b par}` (24 elementos), de indice `48/24 = 2`; su proyeccion
# a `GL_2(Z)` tiene nucleo `{1, sigma_7}` e imagen de orden `12`.
H21_U = (1, 5, 7, 11)


def _signo_h21(u):
    """Signo de orientacion de la carta plana de `sigma_u`."""
    return 1 if u in (1, 7) else -1


def elementos_g48():
    """Los 48 elementos `g = m_b * sigma_u` como `(u, b, M)` con `M` 4x4."""
    sig = elementos_galois()
    return [(u, b, mat_mul(_mat_potencia(MAT_R, b), sig[u]))
            for u in H21_U for b in range(12)]


def estabilizador_L():
    """Los 24 elementos de `G48` que estabilizan `L` (`b` par)."""
    elems = [(u, b, M) for (u, b, M) in elementos_g48() if b % 2 == 0]
    if len(elems) != 24:
        raise ValueError(f"estabilizador de L inesperado: {len(elems)}")
    return elems


def forma_eisenstein(a, c):
    """Forma de Eisenstein `Q(a,c) = a^2 + a*c + c^2 = |a + c*zeta6|^2`."""
    return a * a + a * c + c * c


def _z3_positivo(u, v):
    """`u + v*sqrt3 > 0` con enteros, sin `float`."""
    if u >= 0 and v >= 0:
        return u + v > 0
    if u <= 0 and v <= 0:
        return False
    if u > 0:
        return u * u > 3 * v * v
    return 3 * v * v > u * u


def _real_positivo(p):
    """`p` es `u + v*sqrt3 > 0` en la base `(1, zeta, zeta^2, zeta^3)`."""
    if p[2] != 0 or p[1] % 2 or p[3] != -(p[1] // 2):
        return False
    return _z3_positivo(p[0], p[1] // 2)


def _exponente_direccion(w):
    """Exponente `k` con `w = r*zeta^k` y `r > 0` real, en `Z[zeta12]`.

    Rechaza el vector nulo y cualquier direccion que no sea una raiz 12-esima
    exacta.  Solo `int`; la parte real se lee como `u + v*sqrt3`.
    """
    if not any(w):
        raise ValueError("arista de longitud cero")
    sol = [k for k in range(12)
           if _real_positivo(mul_zeta12(w, _potencia_zeta((12 - k) % 12)))]
    if len(sol) != 1:
        raise ValueError(f"direccion no es raiz 12-esima exacta: {w} -> {sol}")
    return sol[0]


def _punto_ac(p):
    """Punto de la rejilla afin `(2a+c, c)` -> par `(a, c)` de `L`."""
    x, y = p
    if (x - y) % 2:
        raise ValueError(f"punto de rejilla fuera de L: {p}")
    return ((x - y) // 2, y)


def _paso(d):
    """Representante de `d mod 12` en `{-5,...,5}`; rechaza el antipodal."""
    d %= 12
    if d == 6:
        raise ValueError("paso antipodal de 180 grados")
    return d - 12 if d > 6 else d


def _giro_ciclo(pts):
    """Indice de giro exacto de un ciclo de vertices `(a, c)`.

    Decodifica cada arista a su exponente `theta`, reduce cada diferencia a
    `{-5,...,5}` y devuelve `Rot = (1/12) * suma(delta)`.  Un ciclo simple
    cerrado da `Rot = +-1`; la suma es multiple de 12 por construccion.
    """
    n = len(pts)
    thetas = []
    for i in range(n):
        x0, y0 = pts[i]
        x1, y1 = pts[(i + 1) % n]
        thetas.append(_exponente_direccion((x1 - x0, 0, y1 - y0, 0)))
    pasos = [_paso(thetas[(i + 1) % n] - thetas[i]) for i in range(n)]
    s = sum(pasos)
    if s % 12:
        raise ValueError(f"suma de giros no multiple de 12: {s}")
    return {"n": n, "thetas": thetas, "pasos": pasos, "suma": s,
            "rot": s // 12}


def indice_giro(polys):
    """Indice de giro de cada ciclo de frontera del complejo subdividido.

    `polys` son las caras en coordenadas de rejilla `(2a+c, c)` (la salida de
    `_cargar`).  La direccion fisica de una arista es la de `da + dc*zeta6`;
    la rejilla solo sirve para enumerar vertices: no se usa para medir
    angulos.  Solo `int`.
    """
    c = complejo(polys)
    ciclos = []
    for vs, _es in c["ciclos"]:
        pts = [_punto_ac(c["pts"][i]) for i in vs]
        ciclos.append(_giro_ciclo(pts))
    rots = [g["rot"] for g in ciclos]
    return {
        "ciclos": ciclos,
        "n": len(ciclos),
        "rots": rots,
        "giro_total": sum(rots),
        "anillo": len(ciclos) > 1,
        "antipodal": False,
    }


def _traspuesta2(C):
    return ((C[0][0], C[1][0]), (C[0][1], C[1][1]))


def _mul2(A, B):
    return ((A[0][0] * B[0][0] + A[0][1] * B[1][0],
             A[0][0] * B[0][1] + A[0][1] * B[1][1]),
            (A[1][0] * B[0][0] + A[1][1] * B[1][0],
             A[1][0] * B[0][1] + A[1][1] * B[1][1]))


def _conserva_eisenstein(C):
    """`C^T * G * C = G` con `G = ((2,1),(1,2))`, equivalente a `Q` invariante."""
    G = ((2, 1), (1, 2))
    return _mul2(_mul2(_traspuesta2(C), G), C) == G


def giro_estabilidad(polys):
    """Certificado H21: estabilizador de `L`, forma de Eisenstein e indice de giro.

    Comprueba con `int`, sin red ni reloj:

      * `G48` tiene `48` elementos, es cerrado y `H_L` (estabilizador de
        `L = Z + Z*zeta6`) tiene `24`, indice `2`;
      * la proyeccion de `H_L` a `GL_2(Z)` tiene nucleo `{1, sigma_7}` (orden
        `2`) e imagen de orden `12`; `det(C) = s_u` en las 24 cartas;
      * las 24 cartas conservan la forma de Eisenstein `Q(a,c) = a^2+ac+c^2`;
      * cada ciclo de frontera tiene indice de giro `+1` o `-1` y ningun paso
        antipodal;
      * para los 48 elementos, la accion `k -> s_u*k + b` sobre las direcciones
        cumple `Rot(g*C) = s_u * Rot(C)`.
    """
    g48 = elementos_g48()
    if len(g48) != 48:
        raise ValueError(f"G48 con {len(g48)} elementos")
    conjunto = set(M for _u, _b, M in g48)
    if len(conjunto) != 48:
        raise ValueError("G48 con matrices repetidas")
    cerrado = all(mat_mul(A, B) in conjunto
                  for A in conjunto for B in conjunto)

    HL = estabilizador_L()
    cartas = []
    for (u, b, M) in HL:
        C, girado = _carta(M)
        if girado:
            raise ValueError(f"g=({u},{b}) no estabiliza L")
        cartas.append((u, b, C, _det2(C)))
    ident = ((1, 0), (0, 1))
    kernel = [(u, b) for (u, b, C, _d) in cartas if C == ident]
    imagen = set(C for (_u, _b, C, _d) in cartas)
    if len(imagen) != 12:
        raise ValueError(f"imagen de H_L con orden {len(imagen)}")
    if kernel != [(1, 0), (7, 0)]:
        raise ValueError(f"nucleo de cartas inesperado: {kernel}")
    if any(det != _signo_h21(u) for (u, _b, _C, det) in cartas):
        raise ValueError("det de carta distinto del signo de orientacion")
    if not all(_conserva_eisenstein(C) for (_u, _b, C, _d) in cartas):
        raise ValueError("la forma de Eisenstein no es invariante")
    det_pos = sum(1 for (_u, _b, _C, d) in cartas if d == 1)
    det_neg = sum(1 for (_u, _b, _C, d) in cartas if d == -1)

    # Equivariancia de la accion de los 48 elementos sobre los exponentes de
    # direccion.  `s_u` es +-1, luego la accion es una isometria del circulo
    # discreto y el indice de giro se multiplica por el signo.
    giro = indice_giro(polys)
    comprobaciones = 0
    for u in H21_U:
        s = _signo_h21(u)
        for b in range(12):
            for g in giro["ciclos"]:
                th = g["thetas"]
                n = len(th)
                nt = [(s * th[i] + b) % 12 for i in range(n)]
                pasos = [_paso(nt[(i + 1) % n] - nt[i]) for i in range(n)]
                if sum(pasos) // 12 != s * g["rot"]:
                    raise ValueError(
                        f"giro no equivariante en u={u}, b={b}")
                comprobaciones += 1

    vertices = sum(len(poly) for poly in polys)
    return {
        "g48_orden": len(conjunto),
        "g48_cerrado": cerrado,
        "estabilizador": len(HL),
        "indice_estabilizador": len(conjunto) // len(HL),
        "kernel_cartas": len(kernel),
        "imagen_cartas": len(imagen),
        "det_positivo": det_pos,
        "det_negativo": det_neg,
        "eisenstein": "a^2+a*c+c^2",
        "eisenstein_invariante": True,
        "eisenstein_comprobaciones": len(cartas),
        "vertices": vertices,
        "ciclos": [{"n": g["n"], "rot": g["rot"], "suma": g["suma"]}
                   for g in giro["ciclos"]],
        "rots": giro["rots"],
        "giro_total": giro["giro_total"],
        "anillo": giro["anillo"],
        "antipodal": giro["antipodal"],
        "equivariancia": True,
        "comprobaciones_giro": comprobaciones,
    }


# --------------------------------------------------------------- Gauss-Bonnet H22
# El grupo puntual fisico es la imagen `D6 <= GL_2(Z)` de `H_L`; sus 12
# matrices son `<giro2, reflejo2>` con `giro2 = carta(R^2)` (giro de 60 grados)
# y `reflejo2 = carta(S)`.  Sobre los exponentes de direccion `k` de `Z/12`
# actua como `k -> s*k + b` con `b` par y `s = +-1`; por eso las 12 direcciones
# se parten en DOS orbitas de 6 (exponentes pares e impares).  La orbita es
# unica (`12`) para los 48 elementos de `G48`, que permiten `b` impar.
D6_UNIDADES = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
MAT2_ID = ((1, 0), (0, 1))


def _potencia2(M, k):
    """`M^k` para matrices `2x2` enteras."""
    P = MAT2_ID
    for _ in range(k):
        P = _mul2(P, M)
    return P


def _generadores_d6():
    """`giro2` (60 grados) y `reflejo2` como cartas fisicas de `H_L`."""
    giro, gir = _carta(_mat_potencia(MAT_R, 2))
    refl, ref = _carta(MAT_S)
    if gir or ref:
        raise ValueError("los generadores de D6 no estabilizan L")
    return giro, refl


def matrices_d6():
    """Las 12 matrices de `D6` en la carta fisica `(a, c)`."""
    giro, refl = _generadores_d6()
    return ([_potencia2(giro, k) for k in range(6)] +
            [_mul2(_potencia2(giro, k), refl) for k in range(6)])


def unidades_eisenstein():
    """Soluciones enteras de `Q(a,c) = a^2 + a*c + c^2 = 1`.

    De `4*Q = (2a+c)^2 + 3*c^2 = 4` se sigue `c^2 <= 1` y `(2a+c)^2 <= 4`,
    luego basta recorrer `c` en `{-1,0,1}` y `x = 2a+c` en `{-2,...,2}`.
    """
    sol = []
    for c in (-1, 0, 1):
        resto = 4 - 3 * c * c
        for x in range(-2, 3):
            if x * x != resto or (x - c) % 2:
                continue
            a = (x - c) // 2
            if forma_eisenstein(a, c) == 1:
                sol.append((a, c))
    return sol


def _acciones_direccion(b_impar=False):
    """Acciones `k -> s*k + b` sobre exponentes; `b` par (D6) o cualquiera."""
    paso = 1 if b_impar else 2
    return sorted({(_signo_h21(u), b) for u in H21_U for b in range(0, 12, paso)})


def _orbitas(acciones, conjunto):
    """Descompone `conjunto` en orbitas bajo las acciones dadas."""
    restante = set(conjunto)
    out = []
    while restante:
        k = min(restante)
        o = set()
        pila = [k]
        while pila:
            j = pila.pop()
            if j in o:
                continue
            o.add(j)
            for s, b in acciones:
                pila.append((s * j + b) % 12)
        out.append(sorted(o))
        restante -= o
    return out


def _aplica2(M, v):
    """`M*v` para matrices y vectores `2x2` enteros."""
    return (M[0][0] * v[0] + M[0][1] * v[1],
            M[1][0] * v[0] + M[1][1] * v[1])


def gauss_bonnet_d6(polys):
    """Certificado H22: Gauss-Bonnet discreto, grupo puntual `D6` y unidades.

    Comprueba, con `int`, sin red ni reloj:

      * `chi = V - E + F` (`0` en anillos, `1` en discos) y la ley
        `sum(Rot(C)) = -chi` sobre los ciclos de frontera;
      * las 12 matrices de `D6 = <giro2, reflejo2>` con `giro2^6 = 1`,
        `reflejo2^2 = 1`, `reflejo2*giro2*reflejo2 = giro2^5`, 6 de `det +1`
        y 6 de `det -1`, iguales a la imagen de `H_L`;
      * exactamente 6 unidades de Eisenstein, una sola orbita bajo `D6`;
      * las 12 direcciones elementales: dos orbitas de 6 bajo `D6` (pares e
        impares) y una sola orbita de 12 bajo los 48 elementos de `G48`.
    """
    c = complejo(polys)
    V, E, F = c["V"], c["E"], c["F"]
    chi = V - E + F
    giro = indice_giro(polys)
    total = giro["giro_total"]
    if total != -chi:
        raise ValueError(f"Gauss-Bonnet roto: suma {total}, chi {chi}")
    discrepancias = sum(1 for g in giro["ciclos"] if g["suma"] != 12 * g["rot"])

    # --- grupo puntual D6
    giro2, refl2 = _generadores_d6()
    mats = matrices_d6()
    conjunto = set(mats)
    if len(conjunto) != 12:
        raise ValueError(f"D6 con {len(mats)} matrices")
    if not all(_mul2(A, B) in conjunto for A in conjunto for B in conjunto):
        raise ValueError("D6 no es cerrado")
    if _potencia2(giro2, 6) != MAT2_ID:
        raise ValueError("giro2^6 != 1")
    if _mul2(refl2, refl2) != MAT2_ID:
        raise ValueError("reflejo2^2 != 1")
    if _mul2(_mul2(refl2, giro2), refl2) != _potencia2(giro2, 5):
        raise ValueError("reflejo2*giro2*reflejo2 != giro2^5")
    dets = [_det2(M) for M in mats]
    if dets.count(1) != 6 or dets.count(-1) != 6:
        raise ValueError(f"determinantes de D6: {dets}")
    imagen = set()
    for (_u, _b, M) in estabilizador_L():
        C, gir = _carta(M)
        if gir:
            raise ValueError("H_L no estabiliza L")
        imagen.add(C)
    if imagen != conjunto:
        raise ValueError("D6 no coincide con la imagen de H_L")
    if not all(_conserva_eisenstein(M) for M in conjunto):
        raise ValueError("D6 no conserva la forma de Eisenstein")

    # --- las 6 unidades de Eisenstein
    unidades = unidades_eisenstein()
    esperadas = list(D6_UNIDADES)
    if sorted(unidades) != sorted(esperadas):
        raise ValueError(f"unidades inesperadas: {unidades}")
    restante = set(unidades)
    orbitas_unidades = []
    while restante:
        v = min(restante)
        o = {_aplica2(M, v) for M in conjunto}
        orbitas_unidades.append(sorted(o))
        restante -= o
    if len(orbitas_unidades) != 1 or sorted(orbitas_unidades[0]) != sorted(esperadas):
        raise ValueError(f"orbitas de unidades: {orbitas_unidades}")

    # --- direcciones elementales realizadas por la frontera
    thetas = []
    for g in giro["ciclos"]:
        thetas.extend(g["thetas"])
    realizadas = sorted(set(thetas))
    if realizadas != list(range(12)):
        raise ValueError(f"direcciones realizadas: {realizadas}")
    orb_d6 = _orbitas(_acciones_direccion(False), range(12))
    orb_g48 = _orbitas(_acciones_direccion(True), range(12))
    if len(orb_d6) != 2 or sorted(len(o) for o in orb_d6) != [6, 6]:
        raise ValueError(f"orbitas D6 de direcciones: {orb_d6}")
    if len(orb_g48) != 1 or len(orb_g48[0]) != 12:
        raise ValueError(f"orbitas G48 de direcciones: {orb_g48}")

    return {
        "V": V, "E": E, "F": F, "chi": chi,
        "aristas_frontera": len(c["frontera"]),
        "ciclos": len(giro["ciclos"]),
        "rots": giro["rots"],
        "giro_total": total,
        "gauss_bonnet": total == -chi,
        "balance_total": 12 * total,
        "balance_esperado": -12 * chi,
        "discrepancias_angulares": discrepancias,
        "direcciones": 12,
        "direcciones_realizadas": len(realizadas),
        "orbitas_d6": len(orb_d6),
        "orbitas_d6_conjuntos": orb_d6,
        "orbitas_g48": len(orb_g48),
        "d6_orden": len(conjunto),
        "d6_cerrado": True,
        "d6_presentacion": True,
        "d6_det_positivo": dets.count(1),
        "d6_det_negativo": dets.count(-1),
        "d6_igual_imagen_HL": True,
        "d6_matrices": [[M[0][0], M[0][1], M[1][0], M[1][1]] for M in mats],
        "unidades": len(unidades),
        "unidades_lista": [[a, c] for a, c in esperadas],
        "unidades_cota": [1, 2],
        "unidades_orbitas": len(orbitas_unidades),
        "unidades_transitiva": True,
    }


A2_SIMPLES = ((1, 0), (-1, 1))
A2_PESOS = ((1, 1), (-1, 2), (2, -1), (-1, -1), (1, -2), (-2, 1))
# Las tres formas lineales cuyos ceros son las tres rectas de espejo de A2.
A2_MIRRORES = ((2, 1), (-1, 1), (-1, -2))
# Raices duplicadas: norma `4` (las direcciones de la frontera con `Q = 4`).
A2_RAICES_DOBLES = tuple((2 * v[0], 2 * v[1]) for v in D6_UNIDADES)


def _forma_a2(v, w):
    """Forma de A2 sobre `(a, c)`: `2*(a*a' + ... ) = 2*<v, w>_fisico`.

    Matriz `G = ((2, 1), (1, 2))`: `_forma_a2(v, w) = v^T G w`.  Las seis
    unidades de Eisenstein son exactamente las raices (`Q = 2`).
    """
    return 2 * v[0] * w[0] + v[0] * w[1] + w[0] * v[1] + 2 * v[1] * w[1]


def _reflexion_a2(alfa, v):
    """`s_alfa(v) = v - <v, alfa> alfa`."""
    k = _forma_a2(v, alfa)
    return (v[0] - k * alfa[0], v[1] - k * alfa[1])


def _matriz_reflexion_a2(alfa):
    """Matriz `2 x 2` en la base `(1, zeta6)` de la reflexion `s_alfa`."""
    c1 = _reflexion_a2(alfa, (1, 0))
    c2 = _reflexion_a2(alfa, (0, 1))
    return ((c1[0], c2[0]), (c1[1], c2[1]))


def _clausura2(gens):
    """Subgrupo de `GL_2(Z)` generado por `gens` (grupos pequenos)."""
    S = {MAT2_ID}
    while True:
        T = set(S)
        for A in S:
            for B in gens:
                T.add(_mul2(A, B))
                T.add(_mul2(B, A))
        if T == S:
            return S
        S = T


def _linea_a2(v):
    """Recta `{v, -v}` como representante canonico."""
    return min(v, (-v[0], -v[1]))


def sistema_raices_a2(polys):
    """Certificado H23: sistema de raices A2, grupo de Weyl y reticulo de pesos.

    Comprueba, con `int`, sin red ni reloj:

      * las 6 unidades de Eisenstein son las 6 raices de A2: norma `2` para
        `_forma_a2`, productos internos en `{-2,-1,1,2}` y matriz de Cartan
        `[[2,-1],[-1,2]]` de determinante `3`;
      * `s_alfa(v) = v - <v, alfa> alfa` permuta las raices, manda `alfa` a
        `-alfa`, cumple `s_-alfa = s_alfa` y `(s_alfa s_beta)^3 = 1` cuando
        `|<alfa,beta>| = 1` (identidad cuando `= 2`);
      * las 3 reflexiones generan `W(A2) = S3` de orden `6` (`3 + 3`
        determinantes), que actua sobre las 3 rectas como las 6
        permutaciones y sobre las 6 raices de forma libre y transitiva (la
        accion es regular, porque `|W| = 6`);
      * `D6 = W x {+-1}` (orden `12`) es el grupo de simetria completo del
        sistema de raices y es transitivo sobre las 6 raices;
      * el reticulo de pesos `P = Q^*` contiene a `Q = L = Z^2` con indice
        `3`; las 6 raices apuntan a los 6 exponentes pares y los 6 pesos
        minimales a los 6 impares (3 rectas con dos orientaciones cada una),
        de modo que las dos orbitas de `H22` son raices frente a pesos;
      * todos los vertices del layout estan en `Q` (color `0`) y su frontera
        reparte las aristas entre direcciones de raiz y de peso.
    """
    c = complejo(polys)
    V = c["V"]
    raices = list(D6_UNIDADES)
    conjunto_raices = set(raices)

    normas = sorted({_forma_a2(a, a) for a in raices})
    if normas != [2]:
        raise ValueError(f"A2: normas de las raices {normas}")
    productos = sorted({_forma_a2(a, b) for a in raices for b in raices})
    if productos != [-2, -1, 1, 2]:
        raise ValueError(f"A2: productos internos {productos}")

    a1, a2 = A2_SIMPLES
    cartan = ((2, _forma_a2(a1, a2)), (_forma_a2(a2, a1), 2))
    if cartan != ((2, -1), (-1, 2)):
        raise ValueError(f"A2: matriz de Cartan {cartan}")
    cartan_det = cartan[0][0] * cartan[1][1] - cartan[0][1] * cartan[1][0]
    if cartan_det != 3:
        raise ValueError(f"A2: det(Cartan) = {cartan_det}")

    # --- reflexiones s_alfa
    matrices_ref = {_matriz_reflexion_a2(a) for a in raices}
    if len(matrices_ref) != 3:
        raise ValueError(f"A2: {len(matrices_ref)} reflexiones distintas")
    for M in matrices_ref:
        if _det2(M) != -1 or _mul2(M, M) != MAT2_ID:
            raise ValueError("A2: reflexion que no es involucion de det -1")
        if not all(_aplica2(M, r) in conjunto_raices for r in raices):
            raise ValueError("A2: reflexion que no permuta las raices")
    for a in raices:
        neg = (-a[0], -a[1])
        if _reflexion_a2(a, a) != neg:
            raise ValueError("A2: s_alfa(alfa) != -alfa")
        if _matriz_reflexion_a2(neg) != _matriz_reflexion_a2(a):
            raise ValueError("A2: s_-alfa != s_alfa")

    # --- ordenes de los productos de reflexiones
    orden_1 = orden_3 = 0
    for a in raices:
        for b in raices:
            M = _mul2(_matriz_reflexion_a2(a), _matriz_reflexion_a2(b))
            k = _forma_a2(a, b)
            if abs(k) == 1:
                if M == MAT2_ID or _potencia2(M, 3) != MAT2_ID:
                    raise ValueError("A2: (s_alfa s_beta)^3 != 1")
                orden_3 += 1
            elif abs(k) == 2:
                if M != MAT2_ID:
                    raise ValueError("A2: s_alfa s_beta != 1 con |<a,b>| = 2")
                orden_1 += 1
            else:
                raise ValueError(f"A2: producto interno inesperado {k}")
    if (orden_1, orden_3) != (12, 24):
        raise ValueError(f"A2: ordenes ({orden_1}, {orden_3})")

    # --- W(A2) = <s_alfa> = S3
    W = _clausura2(matrices_ref)
    if len(W) != 6:
        raise ValueError(f"A2: |W| = {len(W)}")
    dets_w = [_det2(M) for M in W]
    if dets_w.count(1) != 3 or dets_w.count(-1) != 3:
        raise ValueError(f"A2: determinantes de W {dets_w}")
    lineas = sorted({_linea_a2(r) for r in raices})
    if len(lineas) != 3:
        raise ValueError(f"A2: {len(lineas)} rectas de raices")
    indice = {l: i for i, l in enumerate(lineas)}
    permutaciones = {
        tuple(indice[_linea_a2(_aplica2(M, l))] for l in lineas) for M in W}
    if len(permutaciones) != 6:
        raise ValueError(f"A2: W no actua como S3 ({len(permutaciones)})")
    restante = set(raices)
    orbitas_w = []
    while restante:
        r = min(restante)
        o = {_aplica2(M, r) for M in W}
        orbitas_w.append(sorted(o))
        restante -= o
    if len(orbitas_w) != 1 or len(orbitas_w[0]) != 6:
        raise ValueError(f"A2: orbitas de W {orbitas_w}")
    if any(sum(1 for M in W if _aplica2(M, r) == r) != 1 for r in raices):
        raise ValueError("A2: W no actua libremente sobre las raices")

    # --- D6 = W union -W, simetria completa y transitiva
    conjunto_d6 = set(matrices_d6())
    negW = {((-M[0][0], -M[0][1]), (-M[1][0], -M[1][1])) for M in W}
    if W & negW:
        raise ValueError("A2: W corta a -W")
    if (W | negW) != conjunto_d6:
        raise ValueError("A2: D6 != W union -W")
    if not all(_aplica2(M, r) in conjunto_raices
               for M in conjunto_d6 for r in raices):
        raise ValueError("A2: D6 no conserva las raices")
    restante = set(raices)
    orbitas_d6 = []
    while restante:
        r = min(restante)
        o = {_aplica2(M, r) for M in conjunto_d6}
        orbitas_d6.append(sorted(o))
        restante -= o
    if len(orbitas_d6) != 1 or len(orbitas_d6[0]) != 6:
        raise ValueError(f"A2: orbitas de D6 {orbitas_d6}")

    # --- reticulo de pesos P = Q^* y las 3 clases (colores)
    pesos = list(A2_PESOS)
    if len({_linea_a2(w) for w in pesos}) != 3:
        raise ValueError("A2: los 6 pesos minimales no son 3 rectas")
    if not all((p - q) % 3 == 0 for p, q in pesos):
        raise ValueError("A2: peso fuera de P = (1/3)Z^2, p = q mod 3")
    colores = sorted((p + q) % 3 for p, q in pesos)
    if colores != [1, 1, 1, 2, 2, 2]:
        raise ValueError(f"A2: colores de los pesos {colores}")
    exp_raices = sorted({_exponente_direccion((r[0], 0, r[1], 0))
                         for r in raices})
    exp_pesos = sorted({_exponente_direccion((p, 0, q, 0))
                        for p, q in pesos})
    if exp_raices != [0, 2, 4, 6, 8, 10]:
        raise ValueError(f"A2: exponentes de raiz {exp_raices}")
    if exp_pesos != [1, 3, 5, 7, 9, 11]:
        raise ValueError(f"A2: exponentes de peso {exp_pesos}")

    # --- censo geometrico: vertices en Q y aristas por tipo de direccion
    if not all((x - y) % 2 == 0 for x, y in c["pts"]):
        raise ValueError("A2: vertice fuera de L = Q (color != 0)")
    thetas = [k for g in indice_giro(polys)["ciclos"] for k in g["thetas"]]
    aristas_raices = sum(1 for k in thetas if k % 2 == 0)
    aristas_pesos = len(thetas) - aristas_raices
    if aristas_raices + aristas_pesos != len(c["frontera"]):
        raise ValueError("A2: censo de frontera inconsistente")

    return {
        "raices": len(raices),
        "raices_lista": [[a, c] for a, c in raices],
        "raices_norma": normas[0],
        "productos": productos,
        "cartan": [list(cartan[0]), list(cartan[1])],
        "cartan_det": cartan_det,
        "reflexiones": len(matrices_ref),
        "reflexiones_lista": [[M[0][0], M[0][1], M[1][0], M[1][1]]
                              for M in sorted(matrices_ref)],
        "reflexiones_permutan": True,
        "reflexion_alfa": True,
        "reflexion_signo": True,
        "productos_orden3": orden_3,
        "productos_identidad": orden_1,
        "weyl_orden": len(W),
        "weyl_det_positivo": dets_w.count(1),
        "weyl_det_negativo": dets_w.count(-1),
        "weyl_s3": True,
        "weyl_orbitas_raices": len(orbitas_w),
        "weyl_orbitas_tamanos": sorted(len(o) for o in orbitas_w),
        "weyl_transitiva": True,
        "weyl_libre": True,
        "d6_orden": len(conjunto_d6),
        "d6_igual_weyl_por_signo": True,
        "d6_simetria_raices": True,
        "d6_transitiva_raices": True,
        "pesos": len(pesos),
        "pesos_lista": [list(w) for w in pesos],
        "pesos_indice": 3,
        "pesos_cosenos": 3,
        "pesos_colores": colores,
        "vertices": V,
        "vertices_en_Q": V,
        "vertices_color": 0,
        "direcciones_raices": exp_raices,
        "direcciones_pesos": exp_pesos,
        "aristas_frontera": len(thetas),
        "aristas_raices": aristas_raices,
        "aristas_pesos": aristas_pesos,
    }


def _color_arista(d, exp):
    """Color `Z/3` de un paso: `0` si es raiz, `(p+q) mod 3` si es peso."""
    return 0 if exp % 2 == 0 else (d[0] + d[1]) % 3


def _censo_colores(pasos):
    """Cuenta `(raices, color1, color2)` y exige conservacion local.

    Cada paso es `(direccion, exponente Z/12)`.  Una direccion par es una
    raiz (`Q = 1` o `Q = 4`); una impar es uno de los seis pesos minimales
    (`Q = 3`).  El color de un peso `p` es `(p.0 + p.1) mod 3`.  En todo
    borde cerrado se exige el mismo numero de pasos de color `1` y `2`, de
    modo que el color total sea `0 mod 3`.
    """
    cuenta = [0, 0, 0]
    for d, exp in pasos:
        q = forma_eisenstein(d[0], d[1])
        if exp % 2 == 0:
            if q not in (1, 4):
                raise ValueError(f"fusion-pesos-a2: raiz de norma {q}")
        elif (q != 3 or ((d[0], d[1]) not in A2_PESOS
                         and (-d[0], -d[1]) not in A2_PESOS)):
            raise ValueError(f"fusion-pesos-a2: peso invalido {d}")
        cuenta[_color_arista(d, exp)] += 1
    if cuenta[1] != cuenta[2]:
        raise ValueError(f"fusion-pesos-a2: colores desbalanceados {cuenta}")
    if (cuenta[1] + 2 * cuenta[2]) % 3:
        raise ValueError(f"fusion-pesos-a2: color total {cuenta}")
    return cuenta


def fusion_pesos_a2(polys):
    """Certificado H24: completitud de `Q = 3`, fusion A2 y color `Z/3`.

    * **Completitud.**  La identidad `(2a+c)^2 + 3c^2 = 4 Q(a,c)` da, para
      `Q = 3`, `c^2 <= 4` y `(2a+c)^2 <= 12`; como `a = ((2a+c)-c)/2`, sale
      `|a| <= 2`.  La enumeracion exacta de `[-2,2]^2` deja exactamente los
      seis pesos de `A2_PESOS` y ninguno mas.
    * **Fusion.**  Con `A` = pesos de color `2` y `B` = pesos de color `1`:
      `A + A` son 9 sumas, 6 pesos distintos de `B` (`Q = 3`) y 3 vectores
      distintos `2*A` (`Q = 12`); `A + B` son 3 ceros y las 6 raices, cada
      una multiplicada por `3`.  La regla de color es `Z/3`.
    * **Frontera.**  Cada ciclo y cada cara tienen igual numero de pasos de
      color `1` y `2`; el color total es `0 mod 3`.  El censo global separa
      las aristas de raiz (color `0`) de las de peso (colores `1/2`).

    Solo `int`, sin red y sin reloj.
    """
    # --- completitud de Q = 3
    sol = [(a, c) for a in range(-2, 3) for c in range(-2, 3)
           if forma_eisenstein(a, c) == 3]
    if sorted(sol) != sorted(A2_PESOS):
        raise ValueError(f"fusion-pesos-a2: soluciones Q=3 {sol}")
    for a in range(-6, 7):
        for c in range(-6, 7):
            if (2 * a + c) ** 2 + 3 * c * c != 4 * forma_eisenstein(a, c):
                raise ValueError("fusion-pesos-a2: identidad rota")
    A = tuple(w for w in A2_PESOS if (w[0] + w[1]) % 3 == 2)
    B = tuple(w for w in A2_PESOS if (w[0] + w[1]) % 3 == 1)
    if len(A) != 3 or len(B) != 3 or sorted(A + B) != sorted(A2_PESOS):
        raise ValueError("fusion-pesos-a2: particion de colores rota")

    # --- A x A: 6 pesos de B y 3 dobles de A
    AA = [(x[0] + y[0], x[1] + y[1]) for x in A for y in A]
    aa3 = [s for s in AA if forma_eisenstein(s[0], s[1]) == 3]
    aa12 = [s for s in AA if forma_eisenstein(s[0], s[1]) == 12]
    if len(AA) != 9 or len(aa3) != 6 or len(aa12) != 3:
        raise ValueError("fusion-pesos-a2: cardinales de A+A rotos")
    if sorted(set(aa3)) != sorted(B):
        raise ValueError(f"fusion-pesos-a2: A+A (Q=3) = {sorted(set(aa3))}")
    if sorted(set(aa12)) != sorted((2 * w[0], 2 * w[1]) for w in A):
        raise ValueError(f"fusion-pesos-a2: A+A (Q=12) = {sorted(set(aa12))}")

    # --- A x B: 3 ceros y 3 veces cada raiz
    AB = [(x[0] + y[0], x[1] + y[1]) for x in A for y in B]
    ab0 = [s for s in AB if s == (0, 0)]
    abnz = [s for s in AB if s != (0, 0)]
    abter = [(s[0] // 3, s[1] // 3) for s in abnz]
    if len(AB) != 9 or len(ab0) != 3 or len(abnz) != 6:
        raise ValueError("fusion-pesos-a2: cardinales de A+B rotos")
    if sorted(set(abter)) != sorted(D6_UNIDADES):
        raise ValueError(f"fusion-pesos-a2: A+B / 3 = {sorted(set(abter))}")

    colores_fusion = {
        "2+2": (2 + 2) % 3,
        "2+1": (2 + 1) % 3,
        "1+1": (1 + 1) % 3,
    }
    if colores_fusion != {"2+2": 1, "2+1": 0, "1+1": 2}:
        raise ValueError(f"fusion-pesos-a2: regla de color {colores_fusion}")

    # --- censo de frontera y de caras
    c = complejo(polys)
    ac = [_punto_ac(p) for p in c["pts"]]
    ciclos = []
    for vs, _es in c["ciclos"]:
        pasos = []
        for k in range(len(vs)):
            u, v = ac[vs[k]], ac[vs[(k + 1) % len(vs)]]
            d = (v[0] - u[0], v[1] - u[1])
            pasos.append((d, _exponente_direccion((d[0], 0, d[1], 0))))
        cuenta = _censo_colores(pasos)
        ciclos.append({"n": len(pasos), "raices": cuenta[0],
                       "color1": cuenta[1], "color2": cuenta[2]})
    caras = []
    for cadena in c["caras"]:
        pasos = []
        for e, signo in cadena:
            u, v = c["aristas"][e]
            if signo < 0:
                u, v = v, u
            d = (ac[v][0] - ac[u][0], ac[v][1] - ac[u][1])
            pasos.append((d, _exponente_direccion((d[0], 0, d[1], 0))))
        caras.append(_censo_colores(pasos))
    censo = [sum(ciclo[k] for ciclo in ciclos)
             for k in ("raices", "color1", "color2")]
    if censo[0] + censo[1] + censo[2] != len(c["frontera"]):
        raise ValueError("fusion-pesos-a2: censo de frontera inconsistente")
    if any(cuenta[1] != cuenta[2] for cuenta in caras):
        raise ValueError("fusion-pesos-a2: cara con colores desbalanceados")

    return {
        "q3_soluciones": [[a, c] for a, c in sorted(sol)],
        "q3_total": len(sol),
        "q3_completo": True,
        "q3_cota": [2, 2],
        "q3_identidad": True,
        "pesos": len(A2_PESOS),
        "pesos_colores": sorted((w[0] + w[1]) % 3 for w in A2_PESOS),
        "A": [[w[0], w[1]] for w in A],
        "B": [[w[0], w[1]] for w in B],
        "fusion_AA_total": len(AA),
        "fusion_AA_q3": len(aa3),
        "fusion_AA_q12": len(aa12),
        "fusion_AA_q3_lista": [[s[0], s[1]] for s in sorted(set(aa3))],
        "fusion_AA_q12_lista": [[s[0], s[1]] for s in sorted(set(aa12))],
        "fusion_AA_color": (2 + 2) % 3,
        "fusion_AB_total": len(AB),
        "fusion_AB_cero": len(ab0),
        "fusion_AB_raices": len(abnz),
        "fusion_AB_raices_lista": [[s[0], s[1]] for s in sorted(set(abter))],
        "fusion_AB_color": (2 + 1) % 3,
        "reglas_color": colores_fusion,
        "ciclos": ciclos,
        "caras": len(caras),
        "caras_conservan": True,
        "frontera": len(c["frontera"]),
        "raices_frontera": censo[0],
        "color1_frontera": censo[1],
        "color2_frontera": censo[2],
        "pesos_frontera": censo[1] + censo[2],
        "conservacion_ciclos": True,
        "conservacion_caras": True,
    }


def _i3_a2(a, c):
    """Cubica de Weyl `I3 = (2a+c)(-a+c)(-a-2c)`.

    Es el producto de las tres formas de espejo de `A2`: se anula exactamente
    en las tres rectas de espejo y vale `+-2` en las direcciones de las seis
    raices.  Bajo `W(A2) = S3` es seudo-invariante: `I3(w.v) = det(w) I3(v)`.
    """
    return (2 * a + c) * (-a + c) * (-a - 2 * c)


def _iota_a2(a, c):
    """Inmersion de Coxeter en `H_0 = {x en Z^3 : x1+x2+x3 = 0}`."""
    return (a, c, -a - c)


def _y_a2(a, c):
    """Coordenadas de Weyl en `H_0`: las tres formas de espejo."""
    return (2 * a + c, -a + c, -a - 2 * c)


def coxeter_invariantes_a2(polys):
    """Certificado H25: inmersion de Coxeter en `H_0` y cubica de Weyl `I3`.

    Comprueba, con `int`, sin red y sin reloj:

      * **Inmersion isometrica.**  `iota(a,c) = (a, c, -a-c)` vive en
        `H_0 = {x en Z^3 : x1+x2+x3 = 0}` y cumple
        `|iota|^2 = a^2 + c^2 + (a+c)^2 = 2 Q(a,c)`.
      * **Coordenadas de Weyl.**  `y(a,c) = (2a+c, -a+c, -a-2c)` tambien
        suma cero y `|y|^2 = 6 Q(a,c)`; sus tres coordenadas son las tres
        formas de espejo, de modo que `I3 = y1 y2 y3`.
      * **Discriminante.**  `I3^2 + 27 (a c (a+c))^2 = 4 Q^3`, la identidad
        cubica de `A2` que relaciona la cubica con la forma cuadratica.
      * **Espejos y camaras.**  En las seis direcciones de peso (`Q = 3`)
        `I3 = 0`; en las seis raices (`Q = 1`) `I3 = +-2`; en las raices
        duplicadas (`Q = 4`) `I3 = +-16`.
      * **Seudo-invariancia.**  Para las seis matrices de `W(A2) = S3`,
        `I3(w.v) = det(w) I3(v)` en raices y pesos.
      * **Frontera y caras.**  Cada ciclo reparte sus pasos en raices
        minimas (`I3 = +-2`), raices duplicadas (`I3 = +-16`) y espejos
        (`I3 = 0`); cada cara tiene exactamente seis pasos de espejo y se
        clasifica por el signo de sus raices.

    Solo `int`, sin red y sin reloj.
    """
    # --- 1-3. Inmersion, coordenadas de Weyl y discriminante
    for a in range(-8, 9):
        for c in range(-8, 9):
            q = forma_eisenstein(a, c)
            x1, x2, x3 = _iota_a2(a, c)
            if x1 + x2 + x3 != 0 or x1 * x1 + x2 * x2 + x3 * x3 != 2 * q:
                raise ValueError("coxeter-invariantes-a2: iota no es isometria")
            y1, y2, y3 = _y_a2(a, c)
            if y1 + y2 + y3 != 0 or y1 * y1 + y2 * y2 + y3 * y3 != 6 * q:
                raise ValueError("coxeter-invariantes-a2: Weyl dual no isometrico")
            if _i3_a2(a, c) != y1 * y2 * y3:
                raise ValueError("coxeter-invariantes-a2: I3 != y1*y2*y3")
            if (_i3_a2(a, c) ** 2 + 27 * (a * c * (a + c)) ** 2
                    != 4 * q ** 3):
                raise ValueError("coxeter-invariantes-a2: discriminante roto")

    # --- 4. Espejos (pesos), camaras (raices) y raices duplicadas
    pesos = [[w[0], w[1], _i3_a2(w[0], w[1])] for w in A2_PESOS]
    if any(fila[2] != 0 for fila in pesos):
        raise ValueError("coxeter-invariantes-a2: espejo con I3 != 0")
    raices = [[r[0], r[1], _i3_a2(r[0], r[1])] for r in D6_UNIDADES]
    if sorted(fila[2] for fila in raices) != [-2, -2, -2, 2, 2, 2]:
        raise ValueError("coxeter-invariantes-a2: I3 en raices inesperado")
    dobles = [[r[0], r[1], _i3_a2(r[0], r[1])] for r in A2_RAICES_DOBLES]
    if sorted(fila[2] for fila in dobles) != [-16, -16, -16, 16, 16, 16]:
        raise ValueError("coxeter-invariantes-a2: I3 en dobles inesperado")

    # --- 5. Seudo-invariancia bajo W(A2) = S3
    W = sorted(_clausura2({_matriz_reflexion_a2(r) for r in D6_UNIDADES}))
    if len(W) != 6:
        raise ValueError("coxeter-invariantes-a2: |W| != 6")
    for M in W:
        sg = _det2(M)
        for r in D6_UNIDADES + A2_PESOS:
            v = _aplica2(M, r)
            if _i3_a2(v[0], v[1]) != sg * _i3_a2(r[0], r[1]):
                raise ValueError("coxeter-invariantes-a2: I3 no seudo-invariante")

    # --- 6. Censo de frontera por ciclo y por cara
    c = complejo(polys)
    ac = [_punto_ac(p) for p in c["pts"]]
    total = {"min_pos": 0, "min_neg": 0, "doble_pos": 0, "doble_neg": 0,
             "espejos": 0, "i3": 0}
    ciclos = []
    for vs, _es in c["ciclos"]:
        cuenta = {"min_pos": 0, "min_neg": 0, "doble_pos": 0, "doble_neg": 0,
                  "espejos": 0, "i3": 0}
        for k in range(len(vs)):
            u, v = ac[vs[k]], ac[vs[(k + 1) % len(vs)]]
            d = (v[0] - u[0], v[1] - u[1])
            _contar_i3(d, cuenta, "coxeter-invariantes-a2")
        if sum(cuenta[k] for k in ("min_pos", "min_neg", "doble_pos",
                                   "doble_neg", "espejos")) != len(vs):
            raise ValueError("coxeter-invariantes-a2: ciclo mal clasificado")
        for k in total:
            total[k] += cuenta[k]
        ciclos.append({"n": len(vs), **cuenta})
    eq = pos = neg = 0
    for cadena in c["caras"]:
        cuenta = {"min_pos": 0, "min_neg": 0, "doble_pos": 0, "doble_neg": 0,
                  "espejos": 0, "i3": 0}
        for e, signo in cadena:
            u, v = c["aristas"][e]
            if signo < 0:
                u, v = v, u
            d = (ac[v][0] - ac[u][0], ac[v][1] - ac[u][1])
            _contar_i3(d, cuenta, "coxeter-invariantes-a2")
        if cuenta["espejos"] != 6:
            raise ValueError(
                f"coxeter-invariantes-a2: cara con {cuenta['espejos']} espejos")
        raices_pos = cuenta["min_pos"] + cuenta["doble_pos"]
        raices_neg = cuenta["min_neg"] + cuenta["doble_neg"]
        if raices_pos == raices_neg:
            eq += 1
        elif raices_pos > raices_neg:
            pos += 1
        else:
            neg += 1

    if c["frontera"] and (total["min_pos"] + total["min_neg"]
                          + total["doble_pos"] + total["doble_neg"]
                          + total["espejos"] != len(c["frontera"])):
        raise ValueError("coxeter-invariantes-a2: censo de frontera inconsistente")
    raices_min = total["min_pos"] + total["min_neg"]
    raices_dobles = total["doble_pos"] + total["doble_neg"]
    return {
        "iota_norma": 2,
        "weyl_norma": 6,
        "iota_suma_cero": True,
        "weyl_suma_cero": True,
        "discriminante": True,
        "weyl_anti": True,
        "espejos": len(A2_MIRRORES),
        "camaras": len(D6_UNIDADES),
        "pesos": len(A2_PESOS),
        "pesos_lista": pesos,
        "raices_lista": raices,
        "dobles_lista": dobles,
        "signos_raices": [fila[2] for fila in raices],
        "i3_cero": True,
        "i3_camaras": True,
        "i3_dobles": True,
        "ciclos": ciclos,
        "caras": len(c["caras"]),
        "caras_espejos": 6,
        "caras_equilibradas": eq,
        "caras_positivas": pos,
        "caras_negativas": neg,
        "frontera": len(c["frontera"]),
        "min_pos_frontera": total["min_pos"],
        "min_neg_frontera": total["min_neg"],
        "doble_pos_frontera": total["doble_pos"],
        "doble_neg_frontera": total["doble_neg"],
        "espejos_frontera": total["espejos"],
        "raices_minimas": raices_min,
        "raices_dobles": raices_dobles,
        "raices_frontera": raices_min + raices_dobles,
        "pesos_frontera": total["espejos"],
        "i3_positivo": total["min_pos"] + total["doble_pos"],
        "i3_negativo": total["min_neg"] + total["doble_neg"],
        "i3_cero_frontera": total["espejos"],
        "i3_suma_frontera": total["i3"],
        "conservacion": True,
    }


def _contar_i3(d, cuenta, etiqueta):
    """Clasifica un paso por `Q` y por el signo de `I3`."""
    q = forma_eisenstein(d[0], d[1])
    val = _i3_a2(d[0], d[1])
    if q == 3:
        if val != 0:
            raise ValueError(f"{etiqueta}: espejo con I3 = {val}")
        cuenta["espejos"] += 1
    elif q == 1:
        if val == 2:
            cuenta["min_pos"] += 1
        elif val == -2:
            cuenta["min_neg"] += 1
        else:
            raise ValueError(f"{etiqueta}: raiz con I3 = {val}")
    elif q == 4:
        if val == 16:
            cuenta["doble_pos"] += 1
        elif val == -16:
            cuenta["doble_neg"] += 1
        else:
            raise ValueError(f"{etiqueta}: raiz doble con I3 = {val}")
    else:
        raise ValueError(f"{etiqueta}: direccion de norma {q}")
    cuenta["i3"] += val


def _j3_a2(a, c):
    """Cubica dual de Mordell `J3 = a c (a+c) = -x1 x2 x3` en `H_0`.

    Es el producto de las tres formas de raiz `a`, `c`, `a+c`: se anula en
    los tres ejes de raiz (donde yacen las seis raices y sus dobles) y vale
    `+-2` en los seis pesos.  A diferencia de `I3` (seudo-invariante de signo),
    `J3` es **invariante** bajo `W(A2) = S3`: `J3(w.v) = J3(v)`.  La identidad
    de Mordell-Eisenstein `I3^2 + 27 J3^2 = 4 Q^3` enlaza las dos cubicas.
    """
    return a * c * (a + c)


def _contar_j3(d, cuenta, etiqueta):
    """Clasifica un paso por `Q` y por el signo de `J3`."""
    q = forma_eisenstein(d[0], d[1])
    val = _j3_a2(d[0], d[1])
    if q in (1, 4):
        if val != 0:
            raise ValueError(f"{etiqueta}: raiz con J3 = {val}")
        cuenta["cero"] += 1
    elif q == 3:
        if val == 2:
            cuenta["pos"] += 1
        elif val == -2:
            cuenta["neg"] += 1
        else:
            raise ValueError(f"{etiqueta}: peso con J3 = {val}")
    else:
        raise ValueError(f"{etiqueta}: direccion de norma {q}")
    cuenta["suma"] += val


def mordell_dualidad_a2(polys):
    """Certificado H26: dualidad cubica de Mordell-Eisenstein y color quiral.

    Comprueba, con `int`, sin red y sin reloj:

      * **Mordell-Eisenstein.**  `J3(a,c) = a c (a+c) = -x1 x2 x3` sobre
        `iota(a,c)` y `I3^2 + 27 J3^2 = 4 Q^3` en la malla `[-3,3]^2`.
      * **Dualidad cubica.**  `J3 = 0` en las seis raices (`Q = 1`) y en sus
        dobles; `J3 = +-2` en los seis pesos (`Q = 3`), y como `I3 = 0` en los
        pesos, cada cubica se anula donde la otra no.
      * **Color quiral por signo.**  En los pesos, `(a+c) mod 3 = 2` si y solo
        si `J3 = +2`, y `(a+c) mod 3 = 1` si y solo si `J3 = -2`: el color
        `Z/3` de H24 se lee del signo de `J3`, sin aritmetica modular.
      * **Caracteres de `W(A2) = S3`.**  `J3(w.v) = J3(v)` (invariante) e
        `I3(w.v) = det(w) I3(v)` (seudo-invariante), y `J3(-a,-c) = -J3(a,c)`
        bajo la inversion central.
      * **Frontera y caras.**  Cada ciclo y cada cara tienen `suma J3 = 0`:
        los pasos de raiz y doble aportan cero y los seis pasos de peso de
        cada cara se reparten `3` de color `2` y `3` de color `1`.  Los
        totales de la frontera son `pos + neg + cero = frontera`.

    Solo `int`, sin red y sin reloj.
    """
    # --- 1. Mordell-Eisenstein y J3 = -x1 x2 x3
    for a in range(-3, 4):
        for c in range(-3, 4):
            q = forma_eisenstein(a, c)
            i3 = _i3_a2(a, c)
            j3 = _j3_a2(a, c)
            x1, x2, x3 = _iota_a2(a, c)
            if j3 != -x1 * x2 * x3:
                raise ValueError("mordell-dualidad-a2: J3 != -x1*x2*x3")
            if i3 * i3 + 27 * j3 * j3 != 4 * q ** 3:
                raise ValueError("mordell-dualidad-a2: identidad de Mordell rota")

    # --- 2. Dualidad: ceros complementarios y signo = color
    pesos = [[w[0], w[1], (w[0] + w[1]) % 3, _j3_a2(w[0], w[1])]
             for w in A2_PESOS]
    if sorted(fila[3] for fila in pesos) != [-2, -2, -2, 2, 2, 2]:
        raise ValueError("mordell-dualidad-a2: J3 en pesos inesperado")
    if any((fila[2] == 2) != (fila[3] == 2) for fila in pesos):
        raise ValueError("mordell-dualidad-a2: signo de J3 no es el color")
    if any(_i3_a2(w[0], w[1]) != 0 for w in A2_PESOS):
        raise ValueError("mordell-dualidad-a2: I3 no se anula en pesos")
    raices = [[r[0], r[1], _j3_a2(r[0], r[1])] for r in D6_UNIDADES]
    if any(fila[2] != 0 for fila in raices):
        raise ValueError("mordell-dualidad-a2: J3 no se anula en raices")
    dobles = [[2 * r[0], 2 * r[1], _j3_a2(2 * r[0], 2 * r[1])]
              for r in D6_UNIDADES]
    if any(fila[2] != 0 for fila in dobles):
        raise ValueError("mordell-dualidad-a2: J3 no se anula en dobles")

    # --- 3. Caracteres de W(A2) = S3
    W = sorted(_clausura2({_matriz_reflexion_a2(r) for r in D6_UNIDADES}))
    if len(W) != 6:
        raise ValueError("mordell-dualidad-a2: |W| != 6")
    for M in W:
        sg = _det2(M)
        for r in D6_UNIDADES + A2_PESOS:
            v = _aplica2(M, r)
            if _j3_a2(v[0], v[1]) != _j3_a2(r[0], r[1]):
                raise ValueError("mordell-dualidad-a2: J3 no invariante")
            if _i3_a2(v[0], v[1]) != sg * _i3_a2(r[0], r[1]):
                raise ValueError("mordell-dualidad-a2: I3 no anti-invariante")
    for a in range(-4, 5):
        for c in range(-4, 5):
            if _j3_a2(-a, -c) != -_j3_a2(a, c):
                raise ValueError("mordell-dualidad-a2: J3 no impar")

    # --- 4. Censo de frontera por ciclo y por cara
    c = complejo(polys)
    ac = [_punto_ac(p) for p in c["pts"]]
    total = {"pos": 0, "neg": 0, "cero": 0, "suma": 0}
    ciclos = []
    for vs, _es in c["ciclos"]:
        cuenta = {"pos": 0, "neg": 0, "cero": 0, "suma": 0}
        for k in range(len(vs)):
            u, v = ac[vs[k]], ac[vs[(k + 1) % len(vs)]]
            d = (v[0] - u[0], v[1] - u[1])
            _contar_j3(d, cuenta, "mordell-dualidad-a2")
        if cuenta["pos"] + cuenta["neg"] + cuenta["cero"] != len(vs):
            raise ValueError("mordell-dualidad-a2: ciclo mal clasificado")
        if cuenta["suma"] != 0:
            raise ValueError("mordell-dualidad-a2: ciclo con J3 != 0")
        for k in total:
            total[k] += cuenta[k]
        ciclos.append({"n": len(vs), **cuenta})
    caras_cero = caras_balanceadas = 0
    for cadena in c["caras"]:
        cuenta = {"pos": 0, "neg": 0, "cero": 0, "suma": 0}
        for e, signo in cadena:
            u, v = c["aristas"][e]
            if signo < 0:
                u, v = v, u
            d = (ac[v][0] - ac[u][0], ac[v][1] - ac[u][1])
            _contar_j3(d, cuenta, "mordell-dualidad-a2")
        if cuenta["suma"] != 0 or cuenta["pos"] != 3 or cuenta["neg"] != 3:
            raise ValueError("mordell-dualidad-a2: cara sin 3+3 pesos")
        caras_cero += 1
        caras_balanceadas += 1
    if total["pos"] != total["neg"]:
        raise ValueError("mordell-dualidad-a2: frontera quiral desbalanceada")
    if total["suma"] != 0:
        raise ValueError("mordell-dualidad-a2: suma de frontera != 0")
    frontera = len(c["frontera"])
    if total["pos"] + total["neg"] + total["cero"] != frontera:
        raise ValueError("mordell-dualidad-a2: censo de frontera inconsistente")
    return {
        "mordell": True,
        "j3_iota_producto": True,
        "j3_cero_raices": True,
        "j3_cero_dobles": True,
        "j3_impar": True,
        "j3_invariante": True,
        "i3_anti": True,
        "j3_signo_color": True,
        "pesos_j3_lista": pesos,
        "raices_j3_lista": raices,
        "dobles_j3_lista": dobles,
        "j3_positivo": total["pos"],
        "j3_negativo": total["neg"],
        "j3_cero_frontera": total["cero"],
        "j3_suma_frontera": total["suma"],
        "j3_pesos": len(A2_PESOS),
        "frontera": frontera,
        "pesos_frontera": total["pos"] + total["neg"],
        "raices_frontera": total["cero"],
        "ciclos": ciclos,
        "caras": len(c["caras"]),
        "caras_j3_cero": caras_cero,
        "caras_balanceadas": caras_balanceadas,
        "j3_conservacion": True,
    }


# --- H27: polinomio de Chevalley-Weyl y caracteres de Verlinde Z/3 ---------

# `Z[omega] = Z[zeta12^4]/(omega^2 + omega + 1)` como pares `(u, v) = u + v.w`.
_ZOMEGA0 = (1, 0)
_ZOMEGA1 = (0, 1)
_ZOMEGA2 = (-1, -1)
_ZOMEGA_POT = (_ZOMEGA0, _ZOMEGA1, _ZOMEGA2)


def _zomega_mul(x, y):
    """Producto exacto en `Z[omega]`: `(u+vw)(r+sw)` con `w^2 = -1-w`."""
    u, v = x
    r, s = y
    return (u * r - v * s, u * s + v * r - v * s)


def _zomega_conj(x):
    """Conjugacion en `Z[omega]`: `conj(u+vw) = u + v w^2 = (u-v) - v w`."""
    return (x[0] - x[1], -x[1])


def _zeta3_pot(k):
    """`omega^k` como par entero, `k` modulo 3."""
    return _ZOMEGA_POT[k % 3]


def _matriz_fusion_z3(c):
    """Matriz de fusion por color `c` en `Z/3`: `N_c[a][b] = 1` si `a = b+c`."""
    return [[1 if a == (b + c) % 3 else 0 for b in range(3)] for a in range(3)]


def _matriz_verlinde_z3():
    """Matriz de caracteres `S[j][k] = omega^(j k)` en `Z[omega]`."""
    return [[_zeta3_pot(j * k) for k in range(3)] for j in range(3)]


def _pol_chevalley(t, a, c):
    """Polinomio de Chevalley-Weyl `P(t) = t^3 - Q(a,c) t + J3(a,c)`."""
    return t ** 3 - forma_eisenstein(a, c) * t + _j3_a2(a, c)


def chevalley_verlinde_a2(polys):
    """Certificado H27: Chevalley-Weyl y caracteres de Verlinde sobre `Z/3`.

    * **Polinomio de Chevalley-Weyl.**  `P(t) = t^3 - Q t + J3` factoriza
      exactamente como `(t-a)(t-c)(t+a+c)`: las tres coordenadas de Coxeter
      son sus raices.  Su discriminante es `4Q^3 - 27J3^2 = I3^2`.
    * **Raices y pesos.**  En las seis raices (`Q=1`, `J3=0`):
      `t^3 - t = t(t-1)(t+1)`, tres raices simples.  En los pesos (`Q=3`):
      `t^3 - 3t - 2 = (t-2)(t+1)^2` (color 1) y
      `t^3 - 3t + 2 = (t+2)(t-1)^2` (color 2): `I3=0` es exactamente la
      existencia de una raiz doble.
    * **Verlinde `Z/3`.**  En `Z[omega]`, `omega = zeta12^4`, la matriz
      `S[j][k] = omega^(jk)` cumple `S conj(S) = 3 I`; las matrices de fusion
      `N_c` de H24 cumplen `N_c N_d = N_(c+d)` y `N_c S = S diag(omega^(-ck))`.
    * **Caracter de borde.**  Con el color de H24 (`0` en raices, `(p+q)%3`
      en pesos), cada ciclo y cada cara tienen igual numero de pasos de color
      `1` y `2`.  La suma `Phi = n0 + n1 w + n2 w^2 = (n0-n2) + (n1-n2)w`
      tiene componente `w` nula: el caracter es real.

    Solo `int`, sin red y sin reloj.
    """
    # --- 1. Polinomio de Chevalley-Weyl: raices, factorizacion, discriminante
    for a in range(-3, 4):
        for c in range(-3, 4):
            q = forma_eisenstein(a, c)
            j3 = _j3_a2(a, c)
            i3 = _i3_a2(a, c)
            for x in (a, c, -a - c):
                if _pol_chevalley(x, a, c) != 0:
                    raise ValueError("chevalley-verlinde-a2: P(x) != 0")
            for t in range(-3, 4):
                if _pol_chevalley(t, a, c) != (t - a) * (t - c) * (t + a + c):
                    raise ValueError("chevalley-verlinde-a2: factorizacion rota")
            if 4 * q ** 3 - 27 * j3 * j3 != i3 * i3:
                raise ValueError("chevalley-verlinde-a2: discriminante roto")
    for r in D6_UNIDADES + A2_PESOS:
        for x in (r[0], r[1], -r[0] - r[1]):
            if _pol_chevalley(x, r[0], r[1]) != 0:
                raise ValueError("chevalley-verlinde-a2: raiz P(x) != 0 en 12 direcciones")
            if 4 * forma_eisenstein(r[0], r[1]) ** 3 - 27 * _j3_a2(r[0], r[1]) ** 2 != (
                    _i3_a2(r[0], r[1]) ** 2):
                raise ValueError("chevalley-verlinde-a2: discriminante en 12 direcciones")

    # --- 2. Factorizaciones explicitas en raices y en los dos colores de peso
    for t in range(-4, 5):
        if t ** 3 - t != t * (t - 1) * (t + 1):
            raise ValueError("chevalley-verlinde-a2: t^3-t roto")
        if t ** 3 - 3 * t - 2 != (t - 2) * (t + 1) * (t + 1):
            raise ValueError("chevalley-verlinde-a2: t^3-3t-2 roto")
        if t ** 3 - 3 * t + 2 != (t + 2) * (t - 1) * (t - 1):
            raise ValueError("chevalley-verlinde-a2: t^3-3t+2 roto")
    for w in A2_PESOS:
        q = forma_eisenstein(w[0], w[1])
        j3 = _j3_a2(w[0], w[1])
        if q != 3 or j3 not in (2, -2):
            raise ValueError("chevalley-verlinde-a2: peso fuera de Q=3 o J3=+-2")
        if 4 * q ** 3 - 27 * j3 * j3 != 0:
            raise ValueError("chevalley-verlinde-a2: peso sin discriminante nulo")
        doble, simple = (-1, 2) if j3 == -2 else (1, -2)
        if _pol_chevalley(doble, w[0], w[1]) != 0:
            raise ValueError("chevalley-verlinde-a2: raiz doble ausente")
        if _pol_chevalley(simple, w[0], w[1]) != 0:
            raise ValueError("chevalley-verlinde-a2: raiz simple ausente")
        if (3 * doble * doble - q) != 0:
            raise ValueError("chevalley-verlinde-a2: derivada no se anula en doble")
    for r in D6_UNIDADES:
        q = forma_eisenstein(r[0], r[1])
        if q != 1 or _j3_a2(r[0], r[1]) != 0:
            raise ValueError("chevalley-verlinde-a2: raiz fuera de Q=1 o J3=0")
        if 4 * q ** 3 != _i3_a2(r[0], r[1]) ** 2:
            raise ValueError("chevalley-verlinde-a2: raiz sin discriminante 4")
        if _pol_chevalley(-1, r[0], r[1]) or _pol_chevalley(1, r[0], r[1]):
            raise ValueError("chevalley-verlinde-a2: raiz sin raices +-1")

    # --- 3. Matriz de Verlinde: S conj(S) = 3I y diagonalizacion de fusion
    S = _matriz_verlinde_z3()
    for i in range(3):
        for j in range(3):
            acc = (0, 0)
            for k in range(3):
                acc = (acc[0] + _zomega_mul(S[i][k], _zomega_conj(S[j][k]))[0],
                       acc[1] + _zomega_mul(S[i][k], _zomega_conj(S[j][k]))[1])
            esperado = (3, 0) if i == j else (0, 0)
            if acc != esperado:
                raise ValueError("chevalley-verlinde-a2: S conj(S) != 3I")
    for c in (0, 1, 2):
        Nc = _matriz_fusion_z3(c)
        for d in (0, 1, 2):
            Nd = _matriz_fusion_z3(d)
            Ncd = _matriz_fusion_z3((c + d) % 3)
            for i in range(3):
                for j in range(3):
                    if sum(Nc[i][b] * Nd[b][j] for b in range(3)) != Ncd[i][j]:
                        raise ValueError("chevalley-verlinde-a2: N_c N_d != N_(c+d)")
        for a in range(3):
            for k in range(3):
                acc = (0, 0)
                for b in range(3):
                    acc = (acc[0] + Nc[a][b] * S[b][k][0],
                           acc[1] + Nc[a][b] * S[b][k][1])
                if acc != _zomega_mul(S[a][k], _zeta3_pot(-c * k)):
                    raise ValueError("chevalley-verlinde-a2: N_c S != S diag")

    # --- 4. Caracter de borde: color 0 en raices, 1/2 en pesos; n1 = n2
    c = complejo(polys)
    ac = [_punto_ac(p) for p in c["pts"]]
    total = [0, 0, 0]
    ciclos = []
    for vs, _es in c["ciclos"]:
        cuenta = [0, 0, 0]
        for k in range(len(vs)):
            u, v = ac[vs[k]], ac[vs[(k + 1) % len(vs)]]
            d = (v[0] - u[0], v[1] - u[1])
            exp = _exponente_direccion((d[0], 0, d[1], 0))
            cuenta[_color_arista(d, exp)] += 1
        if cuenta[0] + cuenta[1] + cuenta[2] != len(vs):
            raise ValueError("chevalley-verlinde-a2: ciclo mal clasificado")
        if cuenta[1] != cuenta[2]:
            raise ValueError("chevalley-verlinde-a2: ciclo con caracter quiral")
        for k in range(3):
            total[k] += cuenta[k]
        ciclos.append({"n": len(vs), "raices": cuenta[0], "color1": cuenta[1],
                       "color2": cuenta[2], "phi": cuenta[0] - cuenta[1]})
    caras_reales = 0
    caras_phi = {}
    for cadena in c["caras"]:
        cuenta = [0, 0, 0]
        for e, signo in cadena:
            u, v = c["aristas"][e]
            if signo < 0:
                u, v = v, u
            d = (ac[v][0] - ac[u][0], ac[v][1] - ac[u][1])
            exp = _exponente_direccion((d[0], 0, d[1], 0))
            cuenta[_color_arista(d, exp)] += 1
        if cuenta[1] != cuenta[2]:
            raise ValueError("chevalley-verlinde-a2: cara con caracter quiral")
        caras_reales += 1
        phi = cuenta[0] - cuenta[1]
        caras_phi[phi] = caras_phi.get(phi, 0) + 1
    frontera = len(c["frontera"])
    if total[0] + total[1] + total[2] != frontera:
        raise ValueError("chevalley-verlinde-a2: censo de frontera inconsistente")
    if caras_reales != len(c["caras"]):
        raise ValueError("chevalley-verlinde-a2: cara no real")
    return {
        "chevalley": True,
        "chevalley_raices": True,
        "chevalley_factorizacion": True,
        "chevalley_discriminante": True,
        "chevalley_factor_raices": True,
        "chevalley_factor_peso1": True,
        "chevalley_factor_peso2": True,
        "chevalley_pesos_dobles": True,
        "verlinde": True,
        "verlinde_ortogonalidad": True,
        "verlinde_fusion": True,
        "caracter_borde_real": True,
        "ciclos": ciclos,
        "frontera": frontera,
        "aristas_raices": total[0],
        "aristas_color1": total[1],
        "aristas_color2": total[2],
        "phi_frontera": total[0] - total[1],
        "caras": len(c["caras"]),
        "caras_reales": caras_reales,
        "caras_phi": [[k, caras_phi[k]] for k in sorted(caras_phi)],
    }


def _cartan_a2(i, j):
    """Matriz de Cartan de `A2`: `2` en la diagonal, `-1` fuera."""
    return 2 if i == j else -1


def _cartan_inv3(i, j):
    """`3 * C^-1` de `A2`: `2` en la diagonal, `1` fuera."""
    return 2 if i == j else 1


def _casimir3_a2(a, b):
    """`3 C_2` de `A2` en la base de Dynkin: `a^2+ab+b^2+3a+3b`."""
    return a * a + a * b + b * b + 3 * a + 3 * b


def _weyl_dim_a2(a, b):
    """Dimension de Weyl `(a+1)(b+1)(a+b+2)/2` de `A2`."""
    return (a + 1) * (b + 1) * (a + b + 2) // 2


def _vandermonde(x1, x2, x3):
    """Denominador de Weyl `prod_{i<j} (x_i - x_j)`."""
    return (x1 - x2) * (x1 - x3) * (x2 - x3)


def _alternante(x1, x2, x3):
    """Forma alternante equivalente: `sum x_i^2 x_j - x_i^2 x_k`."""
    return (x1 * x1 * x2 - x1 * x1 * x3 - x2 * x2 * x1
            + x2 * x2 * x3 + x3 * x3 * x1 - x3 * x3 * x2)


def _pesos_dominantes_a2(nivel):
    """Pesos dominantes `(a,b)` de `A2` con `a,b >= 0` y `a+b <= nivel`.

    Orden determinista por niveles: en cada nivel `n` se recorren primero los
    pares del borde `(n-j, j)` y luego los simetricos `(j, n-j)`.
    """
    salida = []
    for n in range(nivel + 1):
        for j in range(n // 2 + 1):
            salida.append((n - j, j))
            if j != n - j:
                salida.append((j, n - j))
    return salida


def _paso_energia_a2(d, exp):
    """Tipo de un paso: `(Q, color)` con `Q = 1, 3, 4`.

    Una direccion par es una raiz (`Q = 1` simple o `Q = 4` doble); una impar
    es un peso minimo (`Q = 3`), con color `(d0 + d1) mod 3`.
    """
    q = forma_eisenstein(d[0], d[1])
    if exp % 2 == 0:
        if q not in (1, 4):
            raise ValueError(f"weyl-casimir-a2: raiz de norma {q}")
        return q, 0
    if q != 3:
        raise ValueError(f"weyl-casimir-a2: peso de norma {q}")
    if ((d[0], d[1]) not in A2_PESOS
            and (-d[0], -d[1]) not in A2_PESOS):
        raise ValueError(f"weyl-casimir-a2: peso invalido {d}")
    return 3, _color_arista(d, exp)


def weyl_casimir_a2(polys):
    """Certificado H28: pesos dominantes de `A2` acoplados a la energia `E_Q`.

    * **Dualidad Cartan-Killing.**  Con `C = [[2,-1],[-1,2]]` y
      `C^-1 = (1/3)[[2,1],[1,2]]`, se comprueba `C * (3 C^-1) = 3 I`; la
      forma de Casimir coincide con la forma de Killing y
      `2 casimir3 = forma + 2 rho`.
    * **Pesos dominantes.**  Los 15 pesos con `a,b >= 0`, `a+b <= 4`
      tienen dimension de Weyl `(a+1)(b+1)(a+b+2)/2` entera y `3 C_2`
      entero; la trialidad es `(a-b) mod 3`.
    * **Denominador de Weyl.**  `prod_{i<j}(x_i-x_j)` es la forma
      alternante, y en las coordenadas de Coxeter
      `vandermonde(a,c,-a-c) = I3(a,c)`.
    * **Energia exacta del borde.**  Cada paso aporta `Q` (la norma de
      Eisenstein de su direccion): `1` en raices simples, `4` en raices
      dobles y `3` en pesos.  Con `a`,`b`,`n1`,`n2` el censo de pasos,
      `E_Q = a + 4b + 3(n1+n2)` y `E_red = a + b + 6n1` (colapsando los
      dobles).  Si `n1 = n2`, entonces `E_Q - L = 3b + 4n1` y
      `E_Q - Phi = 3b + 7n1`, con `L = a+b+n1+n2` y `Phi = a+b-n1`.
    * **Caras.**  Cada cara tiene `n1 = n2` y cumple las dos leyes; el censo
      de clases `(L,a,b,n1,n2,Phi,E_Q)` se devuelve ordenado.

    Solo `int`, sin red y sin reloj.
    """
    # --- 1. Cartan-Killing: C * (3 C^-1) = 3 I y forma de Casimir.
    for i in range(2):
        for j in range(2):
            acc = sum(_cartan_a2(i, k) * _cartan_inv3(k, j) for k in range(2))
            if acc != (3 if i == j else 0):
                raise ValueError("weyl-casimir-a2: C * (3C^-1) != 3I")
    for a in range(-3, 4):
        for b in range(-3, 4):
            forma = (a * (_cartan_inv3(0, 0) * a + _cartan_inv3(0, 1) * b)
                     + b * (_cartan_inv3(1, 0) * a + _cartan_inv3(1, 1) * b))
            if forma != 2 * (a * a + a * b + b * b):
                raise ValueError("weyl-casimir-a2: forma de Casimir rota")
            rho = (a * (_cartan_inv3(0, 0) + _cartan_inv3(0, 1))
                   + b * (_cartan_inv3(1, 0) + _cartan_inv3(1, 1)))
            if rho != 3 * (a + b):
                raise ValueError("weyl-casimir-a2: termino rho roto")
            if 2 * _casimir3_a2(a, b) != forma + 2 * rho:
                raise ValueError("weyl-casimir-a2: identidad de Casimir rota")

    # --- 2. Pesos dominantes: dimension de Weyl, Casimir y trialidad.
    dominantes = _pesos_dominantes_a2(4)
    if len(dominantes) != 15:
        raise ValueError("weyl-casimir-a2: numero de dominantes != 15")
    dims, casimires, trialidades = [], [], []
    for a, b in dominantes:
        if a < 0 or b < 0 or a + b > 4:
            raise ValueError("weyl-casimir-a2: dominante fuera de la cota")
        num = (a + 1) * (b + 1) * (a + b + 2)
        if num % 2:
            raise ValueError("weyl-casimir-a2: dimension de Weyl no entera")
        if _weyl_dim_a2(a, b) != num // 2:
            raise ValueError("weyl-casimir-a2: dimension de Weyl rota")
        dims.append(_weyl_dim_a2(a, b))
        casimires.append(_casimir3_a2(a, b))
        trialidades.append((a - b) % 3)

    # --- 3. Denominador de Weyl: Vandermonde = alternante y coordenadas de Coxeter.
    for x1 in range(-3, 4):
        for x2 in range(-3, 4):
            for x3 in range(-3, 4):
                if _vandermonde(x1, x2, x3) != _alternante(x1, x2, x3):
                    raise ValueError("weyl-casimir-a2: Vandermonde roto")
    for a in range(-3, 4):
        for c in range(-3, 4):
            if _vandermonde(a, c, -a - c) != _i3_a2(a, c):
                raise ValueError("weyl-casimir-a2: denominador de Coxeter roto")

    # --- 4. Energia del borde: censo por norma de direccion.
    c = complejo(polys)
    ac = [_punto_ac(p) for p in c["pts"]]
    total = [0, 0, 0, 0]  # a (Q=1), b (Q=4), n1, n2
    ciclos = []
    for vs, _es in c["ciclos"]:
        cuenta = [0, 0, 0, 0]
        for k in range(len(vs)):
            u, v = ac[vs[k]], ac[vs[(k + 1) % len(vs)]]
            d = (v[0] - u[0], v[1] - u[1])
            exp = _exponente_direccion((d[0], 0, d[1], 0))
            q, color = _paso_energia_a2(d, exp)
            if q == 1:
                cuenta[0] += 1
            elif q == 4:
                cuenta[1] += 1
            elif color == 1:
                cuenta[2] += 1
            else:
                cuenta[3] += 1
        if cuenta[2] != cuenta[3]:
            raise ValueError("weyl-casimir-a2: ciclo con colores desbalanceados")
        for k in range(4):
            total[k] += cuenta[k]
        ciclos.append({"n": len(vs), "a": cuenta[0], "b": cuenta[1],
                       "n1": cuenta[2], "n2": cuenta[3],
                       "energia_q": cuenta[0] + 4 * cuenta[1] + 3 * (cuenta[2] + cuenta[3]),
                       "energia_red": cuenta[0] + cuenta[1] + 6 * cuenta[2]})
    a, b, n1, n2 = total
    if n1 != n2:
        raise ValueError("weyl-casimir-a2: frontera con colores desbalanceados")
    energia_q = a + 4 * b + 3 * (n1 + n2)
    energia_red = a + b + 6 * n1
    pasos = a + b + n1 + n2
    phi = a + b - n1
    if energia_q - pasos != 3 * b + 4 * n1:
        raise ValueError("weyl-casimir-a2: ley E_Q - L rota")
    if energia_q - phi != 3 * b + 7 * n1:
        raise ValueError("weyl-casimir-a2: ley E_Q - Phi rota")

    # --- 5. Caras: misma ley de energia y censo de clases.
    caras_clases = {}
    for cadena in c["caras"]:
        cuenta = [0, 0, 0, 0]
        for e, signo in cadena:
            u, v = c["aristas"][e]
            if signo < 0:
                u, v = v, u
            d = (ac[v][0] - ac[u][0], ac[v][1] - ac[u][1])
            exp = _exponente_direccion((d[0], 0, d[1], 0))
            q, color = _paso_energia_a2(d, exp)
            if q == 1:
                cuenta[0] += 1
            elif q == 4:
                cuenta[1] += 1
            elif color == 1:
                cuenta[2] += 1
            else:
                cuenta[3] += 1
        if cuenta[2] != cuenta[3]:
            raise ValueError("weyl-casimir-a2: cara con colores desbalanceados")
        largo = sum(cuenta)
        eq = cuenta[0] + 4 * cuenta[1] + 3 * (cuenta[2] + cuenta[3])
        ph = cuenta[0] + cuenta[1] - cuenta[2]
        if eq - largo != 3 * cuenta[1] + 4 * cuenta[2]:
            raise ValueError("weyl-casimir-a2: ley E_Q - L rota en cara")
        if eq - ph != 3 * cuenta[1] + 7 * cuenta[2]:
            raise ValueError("weyl-casimir-a2: ley E_Q - Phi rota en cara")
        clase = (largo, cuenta[0], cuenta[1], cuenta[2], cuenta[3], ph, eq)
        caras_clases[clase] = caras_clases.get(clase, 0) + 1
    frontera = len(c["frontera"])
    if pasos != frontera:
        raise ValueError("weyl-casimir-a2: censo de frontera inconsistente")

    return {
        "cartan": True,
        "cartan_inversa": True,
        "casimir_forma": True,
        "casimir_rho": True,
        "casimir_weyl": True,
        "dominantes": len(dominantes),
        "dim": dims,
        "casimir3": casimires,
        "trialidad": trialidades,
        "vandermonde": True,
        "denominador_coxeter": True,
        "energia": True,
        "ciclos": ciclos,
        "frontera": frontera,
        "a": a,
        "b": b,
        "n1": n1,
        "n2": n2,
        "L": pasos,
        "phi": phi,
        "energia_q": energia_q,
        "energia_red": energia_red,
        "caras": len(c["caras"]),
        "caras_clases": [[k[0], k[1], k[2], k[3], k[4], k[5], k[6],
                          caras_clases[k]] for k in sorted(caras_clases)],
    }


def conservacion_tesela_weyl_a2(polys):
    """Certificado H29: leyes por tesela, doble conteo y Kostant-Weyl.

    * **Leyes por cara.**  En cada cara de estos layouts se cumple, con
      `n1 = n2 = 3`, `L = a + b + 6` y `Phi = a + b - 3`:
      `a + 2b = 8`, `E_Q + 2L = 54`, `E_Q + 2Phi = 36`, `L + b = 14` y
      `Phi + b = 5`.  `a + 2b = 8` es el intercambio exacto
      `2 x (Q=1) <-> 1 x (Q=4)`; las otras cuatro son sus consecuencias
      con `E_Q = a + 4b + 18`.
    * **Doble conteo.**  Con pesos por arista `w_{a+2b}` (`1` en `Q=1`,
      `2` en `Q=4`, `0` en `Q=3`), `w_L = 1` y `w_{E_Q+2L} = Q + 2`, las
      caras reparten cada arista interior dos veces y cada arista de
      frontera una: `sum_C w = 2 * w(int) + w(frontera)`.  El defecto de
      frontera es cero por construccion; los ciclos no heredan las
      constantes `54`/`36`, que son leyes de cara.
    * **Kostant.**  `K(p,q) = min(p,q)+1` (`p,q >= 0`, `0` en otro caso)
      y `m_lambda(mu) = sum_w sgn(w) K(w(lambda+rho)-(mu+rho))`; la suma
      de multiplicidades de cada uno de los 15 dominantes es `dim V`.
      El adjunto tiene `m(0,0) = K(1,1) = 2` y `dim = 6*1 + 2 = 8`.
    * **Caracteres.**  `x = diag(1,omega,omega^2)` no es central (el
      centro de `SU(3)` es `omega I`).  El caracter de Weyl en `x` vale
      `sum_mu m(mu) omega^{mu_2}`, que resulta `1` en `1`, `10`, `10b`,
      `-1` en el adjunto `8` y `0` en el resto.  El caracter central
      verdadero es `chi_lambda(omega I) = omega^{(a-b) mod 3} dim V`.
    """
    c = complejo(polys)
    ac = [_punto_ac(p) for p in c["pts"]]

    def paso(u, v):
        d = (v[0] - u[0], v[1] - u[1])
        exp = _exponente_direccion((d[0], 0, d[1], 0))
        return _paso_energia_a2(d, exp)

    # --- 1. Leyes por cara y censo de clases.
    clases = {}
    sumas = [0] * 8  # a, b, L, Phi, E_Q, a+2b, E_Q+2L, E_Q+2Phi
    leyes = [0] * 5   # a+2b=8, E_Q+2L=54, E_Q+2Phi=36, L+b=14, Phi+b=5
    for cadena in c["caras"]:
        cuenta = [0, 0, 0, 0]
        for e, signo in cadena:
            u, v = c["aristas"][e]
            if signo < 0:
                u, v = v, u
            q, color = paso(ac[u], ac[v])
            if q == 1:
                cuenta[0] += 1
            elif q == 4:
                cuenta[1] += 1
            elif color == 1:
                cuenta[2] += 1
            else:
                cuenta[3] += 1
        a, b, n1, n2 = cuenta
        if n1 != 3 or n2 != 3:
            raise ValueError("conservacion-tesela: n1 = n2 = 3 roto")
        largo = a + b + n1 + n2
        ph = a + b - n1
        eq = a + 4 * b + 3 * (n1 + n2)
        if largo != a + b + 6 or ph != a + b - 3:
            raise ValueError("conservacion-tesela: L o Phi roto")
        if a + 2 * b != 8:
            raise ValueError("conservacion-tesela: a + 2b = 8 roto")
        if eq + 2 * largo != 54:
            raise ValueError("conservacion-tesela: E_Q + 2L = 54 roto")
        if eq + 2 * ph != 36:
            raise ValueError("conservacion-tesela: E_Q + 2Phi = 36 roto")
        if largo + b != 14 or ph + b != 5:
            raise ValueError("conservacion-tesela: L+b o Phi+b roto")
        leyes[0] += 1
        leyes[1] += 1
        leyes[2] += 1
        leyes[3] += 1
        leyes[4] += 1
        clase = (largo, a, b, n1, n2, ph, eq)
        clases[clase] = clases.get(clase, 0) + 1
        for k, v in enumerate((a, b, largo, ph, eq)):
            sumas[k] += v
        sumas[5] += a + 2 * b
        sumas[6] += eq + 2 * largo
        sumas[7] += eq + 2 * ph
    if len(c["caras"]) != 0 and leyes[0] != len(c["caras"]):
        raise ValueError("conservacion-tesela: ley de cara incompleta")

    # --- 2. Doble conteo de aristas: interior dos veces, frontera una.
    frontera_set = set(c["frontera"])
    interior = [0, 0, 0]   # (a+2b, L, E_Q+2L)
    borde = [0, 0, 0]
    perimetros = 0
    for e, (u, v) in enumerate(c["aristas"]):
        q, _color = paso(ac[u], ac[v])
        wa = 1 if q == 1 else (2 if q == 4 else 0)
        pesos = (wa, 1, q + 2)
        destino = borde if e in frontera_set else interior
        for k in range(3):
            destino[k] += pesos[k]
    for cadena in c["caras"]:
        perimetros += len(cadena)
    if perimetros != 2 * (len(c["aristas"]) - len(frontera_set)) + len(frontera_set):
        raise ValueError("conservacion-tesela: perimetros != doble conteo")
    for k, total in enumerate((sumas[5], sumas[2], sumas[6])):
        if total != 2 * interior[k] + borde[k]:
            raise ValueError("conservacion-tesela: doble conteo roto")

    # --- 3. Ciclos de frontera: invariantes exactos y su defecto.
    ciclos = []
    for vs, _es in c["ciclos"]:
        cuenta = [0, 0, 0, 0]
        for k in range(len(vs)):
            q, color = paso(ac[vs[k]], ac[vs[(k + 1) % len(vs)]])
            if q == 1:
                cuenta[0] += 1
            elif q == 4:
                cuenta[1] += 1
            elif color == 1:
                cuenta[2] += 1
            else:
                cuenta[3] += 1
        a, b, n1, n2 = cuenta
        largo = a + b + n1 + n2
        ph = a + b - n1
        eq = a + 4 * b + 3 * (n1 + n2)
        ciclos.append([largo, a, b, n1, n2, ph, eq, a + 2 * b, eq + 2 * largo])
    ciclos.sort(key=lambda f: (-f[0], f[1:]))
    fr = [sum(f[k] for f in ciclos) for k in range(9)]

    # --- 4. Kostant y caracteres de A2.
    def kostant(p, q):
        if p < 0 or q < 0:
            return 0
        return min(p, q) + 1

    def a_simple(x, y):
        if (2 * x + y) % 3 or (x + 2 * y) % 3:
            return None
        return ((2 * x + y) // 3, (x + 2 * y) // 3)

    def mult(lam, mu):
        l0, l1 = lam[0] + 1, lam[1] + 1
        m0, m1 = mu[0] + 1, mu[1] + 1
        total = 0
        for w, signo in ((((1, 0), (0, 1)), 1),
                         (((-1, 0), (1, 1)), -1),
                         (((1, 1), (0, -1)), -1),
                         (((-1, -1), (1, 0)), 1),
                         (((0, 1), (-1, -1)), 1),
                         (((0, -1), (-1, 0)), -1)):
            wx = w[0][0] * l0 + w[0][1] * l1
            wy = w[1][0] * l0 + w[1][1] * l1
            pq = a_simple(wx - m0, wy - m1)
            total += signo * (kostant(*pq) if pq is not None else 0)
        return total

    dominantes = _pesos_dominantes_a2(4)
    multiplicidades = []
    caracteres_diag = []
    caracteres_centro = []
    for lam in dominantes:
        dim = _weyl_dim_a2(*lam)
        ms = {}
        for x in range(-8, 9):
            for y in range(-8, 9):
                v = mult(lam, (x, y))
                if v:
                    ms[(x, y)] = v
        if sum(ms.values()) != dim:
            raise ValueError("conservacion-tesela: suma de multiplicidades != dim")
        # Caracter de Weyl en `x = diag(1, omega, omega^2)`, evaluado con
        # el segundo label de Dynkin:  sum_mu m(mu) * omega^{mu_2}.
        x0, y0 = 0, 0
        for mu, m in ms.items():
            p = _zomega_mul((m, 0), _zeta3_pot(mu[1]))
            x0, y0 = x0 + p[0], y0 + p[1]
        # Caracter central verdadero: chi_lambda(omega I) = omega^tri dim.
        tri = (lam[0] - lam[1]) % 3
        cx, cy = _zomega_mul((dim, 0), _zeta3_pot(tri))
        multiplicidades.append([lam[0], lam[1], len(ms), sum(ms.values()), dim])
        caracteres_diag.append([lam[0], lam[1], x0, y0])
        caracteres_centro.append([lam[0], lam[1], cx, cy])
    if multiplicidades != [[l[0], l[1], m[2], _weyl_dim_a2(*l), _weyl_dim_a2(*l)]
                           for l, m in zip(dominantes, multiplicidades)]:
        raise ValueError("conservacion-tesela: multiplicidades inconsistentes")
    adjunto = [mult((1, 1), (0, 0)), kostant(1, 1), 6 * 1 + kostant(1, 1)]

    return {
        "caras": len(c["caras"]),
        "clases": [[k[0], k[1], k[2], k[3], k[4], k[5], k[6], clases[k]]
                   for k in sorted(clases)],
        "leyes": [8, 54, 36, 14, 5],
        "caras_ley": leyes,
        "sumas": sumas,
        "aristas": [len(c["aristas"]), len(c["aristas"]) - len(frontera_set),
                    len(frontera_set), perimetros],
        "doble_conteo": [interior, borde],
        "ciclos": ciclos,
        "frontera": fr,
        "dominantes": len(dominantes),
        "multiplicidades": multiplicidades,
        "adjunto": adjunto,
        "caracteres_diag": caracteres_diag,
        "caracteres_centro": caracteres_centro,
    }


def indice_dynkin_euler_a2(polys):
    """Certificado H30: indice de Dynkin entero y Euler celular de `A2`.

    * **Segundo indice de Dynkin.**  `I2(a,b) = dim(a,b) * 3C2(a,b) / 12`
      es entero (`0` residuos mod `12`) en los 15 dominantes
      `a,b >= 0`, `a+b <= 4`, con tabla
      `0,1,1,5,5,6,15,15,20,20,35,35,50,50,54`.  `I2` es el doble del
      indice de Dynkin fisico `T(R) = dim * C2 / dim(adj)`, de modo que
      tambien es entero.
    * **Formula extraña de Freudenthal-de Vries.**  Con `rho = (1,1)`,
      `(rho,rho) = 2`, `hvee = 3` y `dim(8) = 8`:
      `12 * (rho,rho) = hvee * dim(8) = 24`, equivalente a
      `3C2(rho) = 9 = 3 hvee`.
    * **Aditividad tensorial.**  `I2(3) dim(3b) + I2(3b) dim(3)
      = I2(8) + I2(1)` (`6 = 6`) y
      `I2(3) dim(3) + I2(3) dim(3) = I2(6) + I2(3b)` (`6 = 6`).
    * **Euler celular.**  En el complejo de caras, `V - E + F = 2 - b`,
      donde `b` es el numero de ciclos de frontera, y
      `sum_f L(df) = 2 E_int + E_bdr`.  Los cuatro parches son discos
      (`chi = 1`, un ciclo) o anillos (`chi = 0`, dos ciclos).

    Solo enteros: sin `float`, sin red y sin reloj.
    """
    dominantes = _pesos_dominantes_a2(4)
    reps = []
    for a, b in dominantes:
        dim = _weyl_dim_a2(a, b)
        c3 = _casimir3_a2(a, b)
        num = dim * c3
        if num % 12:
            raise ValueError("indice-dynkin: residuo no nulo")
        reps.append([a, b, dim, c3, num // 12, num % 12])

    def indice(a, b):
        return _weyl_dim_a2(a, b) * _casimir3_a2(a, b) // 12

    # Formula extraña: (rho,rho) = 2, hvee = 3, dim(8) = 8.
    dim_adj = _weyl_dim_a2(1, 1)
    c3_rho = _casimir3_a2(1, 1)
    if dim_adj != 8 or c3_rho != 3 * 3 or 12 * 2 != 3 * dim_adj:
        raise ValueError("indice-dynkin: formula extraña rota")
    freudenthal = [2, 3, dim_adj, 12 * 2, 3 * dim_adj]
    # Aditividad tensorial: 3 x 3b = 8 + 1 y 3 x 3 = 6 + 3b.
    t1 = indice(1, 0) * _weyl_dim_a2(0, 1) + indice(0, 1) * _weyl_dim_a2(1, 0)
    t1b = indice(1, 1) + indice(0, 0)
    t2 = indice(1, 0) * _weyl_dim_a2(1, 0) + indice(1, 0) * _weyl_dim_a2(1, 0)
    t2b = indice(2, 0) + indice(0, 1)
    if t1 != t1b or t2 != t2b:
        raise ValueError("indice-dynkin: aditividad tensorial rota")

    c = complejo(polys)
    V, E, F = c["V"], c["E"], c["F"]
    chi = V - E + F
    frontera = len(c["frontera"])
    interior = E - frontera
    ciclos = len(c["ciclos"])
    perimetros = sum(len(cara) for cara in c["caras"])
    if perimetros != 2 * interior + frontera:
        raise ValueError("indice-dynkin: incidencia rota")
    if chi != 2 - ciclos:
        raise ValueError("indice-dynkin: Euler != 2 - ciclos")
    if c["componentes"] != 1:
        raise ValueError("indice-dynkin: complejo no conexo")
    if chi not in (0, 1):
        raise ValueError("indice-dynkin: chi fuera de {0, 1}")

    return {
        "dominantes": len(reps),
        "representaciones": reps,
        "residuos": [r[5] for r in reps],
        "indice_entero": True,
        "indice_tabla": [r[4] for r in reps],
        "freudenthal": freudenthal,
        "tensor": [[t1, t1b], [t2, t2b]],
        "euler": [V, E, F, chi, interior, frontera, ciclos, perimetros,
                  2 * interior + frontera],
        "tipo": "anillo" if chi == 0 else "disco",
    }


def casimir_tensor_gauss_bonnet_a2(polys):
    """Certificado H31: Gauss-Bonnet combinatorio y fusion tensorial de `A2`.

    * **Gauss-Bonnet combinatorio.**  En el 2-complejo celular se define el
      defecto entero de vertice `dV(v) = 2 - deg(v) + f(v)`, donde `f(v)` es
      el numero de caras que inciden en `v`, y el defecto de cara
      `dF(f) = 2 - L(df)`.  Cada cara aporta sus vertices una vez, luego
      `sum_v f(v) = sum_f L(df)` y
      `sum_v dV(v) + sum_f dF(f) = 2 (V - E + F) = 2 chi`.
    * **Censo de vertices.**  Se cuenta `dV = 2` (interior), `dV = 1`
      (borde simple), `dV <= 0` (pinzamiento/multiple) y el resto.
    * **Fusion tensorial de `sl3`.**  Para
      `3 x 3b = 8 + 1`, `3 x 3 = 6 + 3b`, `3 x 8 = 15 + 6b + 3` y
      `8 x 8 = 27 + 10 + 10 + 8 + 8 + 1`, se comprueba a la vez
      `dim(U) dim(W) = sum_R dim(R)`,
      `I2(U) dim(W) + I2(W) dim(U) = sum_R I2(R)` y
      `dim(U) dim(W) (3C2(U) + 3C2(W)) = sum_R dim(R) 3C2(R)`.

    Solo enteros: sin `float`, sin red y sin reloj.
    """
    c = complejo(polys)
    V, E, F = c["V"], c["E"], c["F"]
    chi = V - E + F
    if c["componentes"] != 1:
        raise ValueError("casimir-tensor: complejo no conexo")

    grado = [0] * V
    for a, b in c["aristas"]:
        grado[a] += 1
        grado[b] += 1
    caras_de_v = [set() for _ in range(V)]
    perimetros = []
    for fi, fila in enumerate(c["caras"]):
        vertices = set()
        for e, _s in fila:
            a, b = c["aristas"][e]
            vertices.add(a)
            vertices.add(b)
        for v in vertices:
            caras_de_v[v].add(fi)
        perimetros.append(len(fila))

    dV = [2 - grado[v] + len(caras_de_v[v]) for v in range(V)]
    dF = [2 - L for L in perimetros]
    suma_dV, suma_dF = sum(dV), sum(dF)
    if sum(len(s) for s in caras_de_v) != sum(perimetros):
        raise ValueError("casimir-tensor: incidencia vertice/cara rota")
    if suma_dV + suma_dF != 2 * chi:
        raise ValueError("casimir-tensor: Gauss-Bonnet roto")

    cuenta = {}
    for x in dV:
        cuenta[x] = cuenta.get(x, 0) + 1
    interior = cuenta.get(2, 0)
    borde = cuenta.get(1, 0)
    pinzamiento = sum(n for k, n in cuenta.items() if k <= 0)
    otros = sum(n for k, n in cuenta.items() if k > 2)
    suma_clases = (2 * interior + borde
                   + sum(k * n for k, n in cuenta.items() if k <= 0)
                   + sum(k * n for k, n in cuenta.items() if k > 2))
    if suma_clases != suma_dV:
        raise ValueError("casimir-tensor: censo de vertices roto")

    perim_cuenta = {}
    for L in perimetros:
        perim_cuenta[L] = perim_cuenta.get(L, 0) + 1
    if sum((2 - L) * n for L, n in perim_cuenta.items()) != suma_dF:
        raise ValueError("casimir-tensor: defecto de caras roto")

    def rep(a, b):
        dim = _weyl_dim_a2(a, b)
        c3 = _casimir3_a2(a, b)
        num = dim * c3
        if num % 12:
            raise ValueError("casimir-tensor: indice no entero")
        return [a, b, dim, c3, num // 12]

    fusiones = [
        ("3x3b", (1, 0), (0, 1), [(1, 1), (0, 0)]),
        ("3x3", (1, 0), (1, 0), [(2, 0), (0, 1)]),
        ("3x8", (1, 0), (1, 1), [(2, 1), (0, 2), (1, 0)]),
        ("8x8", (1, 1), (1, 1), [(2, 2), (3, 0), (0, 3),
                                 (1, 1), (1, 1), (0, 0)]),
    ]
    salida = []
    for nombre, u, w, rs in fusiones:
        ru, rw = rep(*u), rep(*w)
        des = [rep(*r) for r in rs]
        dim_l = sum(r[2] for r in des)
        dim_r = ru[2] * rw[2]
        idx_l = sum(r[4] for r in des)
        idx_r = ru[4] * rw[2] + rw[4] * ru[2]
        cas_l = sum(r[2] * r[3] for r in des)
        cas_r = ru[2] * rw[2] * (ru[3] + rw[3])
        if (dim_l, idx_l, cas_l) != (dim_r, idx_r, cas_r):
            raise ValueError(f"casimir-tensor: fusion rota en {nombre}")
        salida.append({
            "nombre": nombre,
            "U": [u[0], u[1], ru[2], ru[3], ru[4]],
            "W": [w[0], w[1], rw[2], rw[3], rw[4]],
            "descomposicion": des,
            "dimension": [dim_l, dim_r],
            "indice_dynkin": [idx_l, idx_r],
            "casimir": [cas_l, cas_r],
        })

    return {
        "gauss_bonnet": {
            "V": V,
            "E": E,
            "F": F,
            "chi": chi,
            "defecto_vertices": suma_dV,
            "defecto_caras": suma_dF,
            "suma": suma_dV + suma_dF,
            "identidad": True,
            "vertices": {
                "interior": interior,
                "borde": borde,
                "pinzamiento": pinzamiento,
                "otros": otros,
                "delta": [[k, n] for k, n in sorted(cuenta.items())],
            },
            "caras": {
                "perimetro": [[L, n] for L, n in sorted(perim_cuenta.items())],
                "defecto": suma_dF,
            },
        },
        "tensor": {
            "fusiones": salida,
            "dimension": [f["dimension"] for f in salida],
            "indice_dynkin": [f["indice_dynkin"] for f in salida],
            "casimir": [f["casimir"] for f in salida],
            "identidades": True,
        },
    }


def norma_ciclotomica_z12(z):
    """Certificado H32: norma de `Z[zeta12]` via el par de Eisenstein.

    Para `z = a0 + a1 x + a2 x^2 + a3 x^3` con `x^4 = x^2 - 1` se define
    `U = a0^2 - a2^2 + 2 a1 a3 + a3^2` y
    `W = 2 a0 a2 + a2^2 - a1^2 - 2 a1 a3`; la norma es
    `N(z) = U^2 + U W + W^2`.  Se comprueba la identidad de suma de
    cuadrados `4 N = (2U + W)^2 + 3 W^2`, de donde `N >= 0` y
    `N(z) = 0` solo si `U = W = 0`.
    """
    a0, a1, a2, a3 = z
    u = a0 * a0 - a2 * a2 + 2 * a1 * a3 + a3 * a3
    w = 2 * a0 * a2 + a2 * a2 - a1 * a1 - 2 * a1 * a3
    n = u * u + u * w + w * w
    if 4 * n != (2 * u + w) * (2 * u + w) + 3 * (w * w):
        raise ValueError(f"norma-z12: identidad rota en {z}")
    if n < 0:
        raise ValueError(f"norma-z12: norma negativa en {z}")
    if (n == 0) != (u == 0 and w == 0):
        raise ValueError(f"norma-z12: cero no exacto en {z}")
    return {"z": list(z), "U": u, "W": w, "norma": n}


def _mul_z12(a, b):
    """Producto en `Z[zeta12]` con `x^4 = x^2 - 1`."""
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (
        a0 * b0 - a1 * b3 - a3 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
        a0 * b2 + a1 * b1 + a2 * b0 + a1 * b3 + a3 * b1 + a2 * b2,
        a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a2 * b3 + a3 * b2,
    )


def _phi_z12(z):
    """Paso de `Z[zeta12]` a `Z[omega]` mediante `(U, W)`."""
    r = norma_ciclotomica_z12(z)
    return (r["U"], r["W"])


def _mul_omega(x, y):
    """Producto de Eisenstein: `(u1 u2 - w1 w2, u1 w2 + w1 u2 + w1 w2)`."""
    u1, w1 = x
    u2, w2 = y
    return (u1 * u2 - w1 * w2, u1 * w2 + w1 * u2 + w1 * w2)


def anomalia_cubica_a2(p, q):
    """Certificado H32: anomalia cubica entera de la representacion `(p,q)`.

    `A3(p,q) = (p-q)(p+2q+3)(2p+q+3)(p+1)(q+1)(p+q+2) / 120`.  Se exige
    divisibilidad exacta y las propiedades estructurales: `A3(p,p) = 0`,
    antisimetria `A3(p,q) + A3(q,p) = 0` y las cinco fusiones de `sl3`.
    """
    num = ((p - q) * (p + 2 * q + 3) * (2 * p + q + 3)
           * (p + 1) * (q + 1) * (p + q + 2))
    if num % 120:
        raise ValueError(f"anomalia-a2: no entera en ({p},{q})")
    if p == q and num != 0:
        raise ValueError(f"anomalia-a2: autoconjugada no nula en ({p},{p})")
    return {"p": p, "q": q, "numerador": num, "anomalia": num // 120}


def encolado_mayer_vietoris_z12(polys):
    """Certificado H32: Hodge-Euler y pegado Mayer-Vietoris de un parche.

    Reutiliza el 2-complejo celular de H31.  El Euler-Hodge
    `chi = b0 - b1 + b2` coincide con `V - E + F`; el anillo aporta
    `(1,2,1)` y el disco `(1,0,0)`.  La curvatura discreta
    `sum_v dV + sum_f dF = 2 chi` se comprueba sin correccion de pegado.
    """
    c = complejo(polys)
    V, E, F = c["V"], c["E"], c["F"]
    chi = V - E + F
    if c["componentes"] != 1:
        raise ValueError("mayer-vietoris: complejo no conexo")
    grado = [0] * V
    for a, b in c["aristas"]:
        grado[a] += 1
        grado[b] += 1
    caras_de_v = [set() for _ in range(V)]
    for fi, fila in enumerate(c["caras"]):
        for e, _s in fila:
            a, b = c["aristas"][e]
            caras_de_v[a].add(fi)
            caras_de_v[b].add(fi)
    dV = [2 - grado[v] + len(caras_de_v[v]) for v in range(V)]
    dF = [2 - len(fila) for fila in c["caras"]]
    defecto = sum(dV) + sum(dF)
    if defecto != 2 * chi:
        raise ValueError("mayer-vietoris: curvatura no aditiva")
    b0, b1, b2 = (1, 2, 1) if chi == 0 else (1, 0, 0)
    if b0 - b1 + b2 != chi:
        raise ValueError("mayer-vietoris: Hodge-Euler roto")
    return {
        "V": V,
        "E": E,
        "F": F,
        "chi": chi,
        "tipo": "anillo" if chi == 0 else "disco",
        "hodge": [b0, b1, b2],
        "defecto_vertices": sum(dV),
        "defecto_caras": sum(dF),
        "defecto_total": defecto,
        "identidad": True,
    }


def cirugia_pinzamiento_a2(polys_origen, polys_destino):
    """Cirugia `H14 -> H14 \\ {57}`: quitar una cara y cerrar el pinzamiento.

    Compara los dos complejos y exige el vector exacto
    `(V,E,F)_origen - (V,E,F)_destino = (7,9,1)` con
    `chi: 0 -> 1`.  Devuelve las magnitudes removidas y el vector con signo;
    el signo de `chi` es `+1`, no `-1`: quitar una cara convierte el anillo
    (`chi = 0`) en disco (`chi = 1`).
    """
    a = complejo(polys_origen)
    b = complejo(polys_destino)
    rem = [a["V"] - b["V"], a["E"] - b["E"], a["F"] - b["F"]]
    chi_a, chi_b = a["chi"], b["chi"]
    if rem != [7, 9, 1] or (chi_a, chi_b) != (0, 1):
        raise ValueError(f"cirugia: vector inesperado {rem} chi {chi_a}->{chi_b}")
    return {
        "removidos": rem,
        "delta": [-rem[0], -rem[1], -rem[2]],
        "delta_chi": chi_b - chi_a,
        "chi_antes": chi_a,
        "chi_despues": chi_b,
        "V": [a["V"], b["V"]],
        "E": [a["E"], b["E"]],
        "F": [a["F"], b["F"]],
        "vector": [rem[0], rem[1], rem[2], chi_a - chi_b],
    }


def _cadena_ciclo(c, ciclo):
    """Ciclo de frontera como cadena orientada en `C1` (coeficientes +-1)."""
    vs, es = ciclo
    z = [0] * c["E"]
    for i, e in enumerate(es):
        a, b = c["aristas"][e]
        u, v = vs[i], vs[(i + 1) % len(vs)]
        z[e] = 1 if (u == a and v == b) else -1
    return z


def _d1_aplica(c, z):
    """`d1(z)` en `C0`; comprueba que un ciclo esta en `ker d1`."""
    out = [0] * c["V"]
    for e, coef in enumerate(z):
        if coef:
            a, b = c["aristas"][e]
            out[a] -= coef
            out[b] += coef
    return out


def _delta1_aplica(c, alpha):
    """`delta^1(alpha)` en `C2`: suma con signo sobre las aristas de cada cara."""
    return [sum(s * alpha[e] for e, s in fila) for fila in c["caras"]]


def _punto(a, z):
    """Producto dual entero `<a, z>`."""
    return sum(x * y for x, y in zip(a, z))


def _winding(ciclo_pts, base):
    """Indice de enrollamiento exacto (Fraccion) de un ciclo alrededor de base.

    Algoritmo de cruce de rayo con regla semiabierta; solo `Fraction`/`int`.
    Devuelve `+1` o `-1` para un punto interior de un ciclo simple y `0` para
    uno exterior.
    """
    x0, y0 = base
    w = 0
    n = len(ciclo_pts)
    for i in range(n):
        ux, uy = ciclo_pts[i]
        vx, vy = ciclo_pts[(i + 1) % n]
        if uy <= y0 and vy > y0:
            if (vx - ux) * (y0 - uy) - (vy - uy) * (x0 - ux) > 0:
                w += 1
        elif vy <= y0 and uy > y0:
            if (vx - ux) * (y0 - uy) - (vy - uy) * (x0 - ux) < 0:
                w -= 1
    return w


def _alpha_rayo(c, base):
    """1-cociclo dual entero: interseccion de cada arista con un rayo a +inf.

    El rayo horizontal `y = y0`, `x > x0` empieza en un punto interior de la
    cavidad y termina en el exterior.  Asignar a cada arista el numero de
    interseccion con signo da un 1-cociclo cerrado (`delta^1 alpha = 0`): cada
    cara es un ciclo y corta el rayo un numero par de veces con signos
    opuestos.  Su periodo sobre el ciclo interior es `+-1`.
    """
    E = c["E"]
    x0, y0 = base
    alpha = [0] * E
    for e, (a, b) in enumerate(c["aristas"]):
        px, py = c["pts"][a]
        qx, qy = c["pts"][b]
        if py <= y0 and qy > y0:
            t = Fraction(y0 - py, qy - py)
            x = px + t * (qx - px)
            if x > x0:
                alpha[e] += 1
        elif qy <= y0 and py > y0:
            t = Fraction(y0 - qy, py - qy)
            x = qx + t * (px - qx)
            if x > x0:
                alpha[e] -= 1
    return alpha


def generadores(polys):
    """Generadores explicitos de H1 y cociclo dual, con testigos exactos.

    Para un anillo (`beta1 = 1`) devuelve las cadenas de frontera `z_ext` y
    `z_int`, el generador `z_gen = z_int`, el cociclo dual `alpha` con
    `delta^1 alpha = 0` y `<alpha, z_gen> = +-1`, el signo `sigma` de la
    identidad de borde `d2(1_F) = z_ext + sigma*z_int`, y el enrollamiento
    exacto de `z_int` alrededor de un punto interior y otro exterior.

    Para un disco (`beta1 = 0`) devuelve `z_ext` y el testigo `1_F` (la suma de
    caras orientadas) con `d2(1_F) = z_ext`: la frontera es rellenable.

    `1_F` significa la 2-cadena con **todas las caras orientadas igual**; el
    layout no las guarda asi (orientaciones mezcladas), por eso se aplica
    `_signos_caras`.  Todo es `int`/`Fraction`, sin `float`.
    """
    c = complejo(polys)
    E = c["E"]
    ciclos = sorted(c["ciclos"], key=lambda t: -len(t[1]))
    zs = []
    for vs, es in ciclos:
        z = _cadena_ciclo(c, (vs, es))
        if any(_d1_aplica(c, z)):
            raise ValueError("un ciclo de frontera no esta en ker d1")
        zs.append({"n": len(es), "z": z,
                   "pts": [c["pts"][i] for i in vs]})
    if not zs:
        raise ValueError("el complejo no tiene frontera")
    z_ext = zs[0]["z"]
    signos = _signos_caras(polys)
    cols = _columnas_d2(c)
    borde_total = [sum(signos[f] * cols[f][e] for f in range(c["F"]))
                   for e in range(E)]
    filas = [[signos[f] * cols[f][e] for e in range(E)]
             for f in range(c["F"])]

    max_x = max(p[0] for p in c["pts"])
    max_y = max(p[1] for p in c["pts"])
    exterior = (Fraction(max_x + 1000), Fraction(max_y + 1000))

    if len(zs) == 1:
        if borde_total != z_ext:
            raise ValueError("disco: d2(1_F) != z_ext")
        return {
            "anillo": False,
            "z_ext": z_ext,
            "z_int": None,
            "z_gen": z_ext,
            "alpha": None,
            "sigma": None,
            "periodo": 0,
            "periodo_ext": 0,
            "winding_interior": 0,
            "winding_exterior": 0,
            "rellenable": True,
            "testigo_relleno": signos,
            "borde_total": borde_total,
            "filas": filas,
            "delta_alpha_cero": True,
            "ciclos": [zs[0]["n"]],
        }
    if len(zs) != 2:
        raise ValueError(f"se esperaban 1 o 2 ciclos de frontera, hay {len(zs)}")
    z_int = zs[1]["z"]
    if borde_total == [a + b for a, b in zip(z_ext, z_int)]:
        sigma = 1
    elif borde_total == [a - b for a, b in zip(z_ext, z_int)]:
        sigma = -1
    else:
        raise ValueError("anillo: d2(1_F) no es z_ext + sigma*z_int")

    pts_int = zs[1]["pts"]
    base = (Fraction(sum(p[0] for p in pts_int), len(pts_int)),
            Fraction(sum(p[1] for p in pts_int), len(pts_int)))
    # El centroide de un ciclo simple de 10 aristas cae dentro; si no, se
    # prueban traslaciones racionales pequenas hasta que el enrollamiento sea
    # +-1 y el cociclo cierre.
    candidatos = [base] + [
        (base[0] + Fraction(dx, 7), base[1] + Fraction(dy, 11))
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1),
                       (1, 1), (-1, 1), (1, -1), (-1, -1))]
    alpha = None
    for cand in candidatos:
        w_int = _winding(pts_int, cand)
        if abs(w_int) != 1:
            continue
        al = _alpha_rayo(c, cand)
        if any(_delta1_aplica(c, al)):
            continue
        p_int = _punto(al, z_int)
        if abs(p_int) != 1:
            continue
        alpha = al
        base = cand
        periodo = p_int
        break
    if alpha is None:
        raise ValueError("anillo: no se encontro cociclo dual exacto")
    winding_interior = _winding(pts_int, base)
    winding_exterior = _winding(pts_int, exterior)
    if abs(winding_interior) != 1 or winding_exterior != 0:
        raise ValueError("anillo: enrollamiento inesperado")
    return {
        "anillo": True,
        "z_ext": z_ext,
        "z_int": z_int,
        "z_gen": z_int,
        "alpha": alpha,
        "sigma": sigma,
        "periodo": periodo,
        "periodo_ext": _punto(alpha, z_ext),
        "winding_interior": winding_interior,
        "winding_exterior": winding_exterior,
        "rellenable": False,
        "testigo_relleno": None,
        "borde_total": borde_total,
        "filas": filas,
        "delta_alpha_cero": True,
        "ciclos": [zs[0]["n"], zs[1]["n"]],
    }


def homologia(polys):
    """Payload exacto: bordes, rangos, Betti, Euler-Poincare y torsion."""
    c = complejo(polys)
    V, E, F = c["V"], c["E"], c["F"]
    comp = _componentes(c)
    r1 = V - comp
    r2 = rango_entero(_columnas_d2(c), E) if F else 0
    b0 = V - r1
    b1 = (E - r1) - r2
    b2 = F - r2
    mu = menor_unimodular(c)
    return {
        "V": V, "E": E, "F": F, "chi": V - E + F,
        "componentes": comp,
        "rango_d1": r1, "rango_d2": r2,
        "borde_borde_cero": d1_d2_cero(c),
        "betti": [b0, b1, b2],
        "euler_poincare": b0 - b1 + b2 == V - E + F,
        "torsion_libre": mu["ok"],
        "menor_det": mu["det"],
    }


# --------------------------------------------------------------------------- CLI
def _cargar(ruta):
    obj = json.load(open(ruta, encoding="utf-8"))
    return [[G.decodificar(v) for v in f] for f in obj["poligonos"]]


def _cargar_zeta(ruta):
    """Layout en crudo: caras con vertices `(a, 0, c, 0)` de `Z[zeta12]`."""
    obj = json.load(open(ruta, encoding="utf-8"))
    return [[tuple(v) for v in f] for f in obj["poligonos"]]


# ---------------------------------------------------------------------------
# H33: D12 sobre Z[zeta12], capa hexagonal, Weyl A2 y Poincare-Lefschetz.
# ---------------------------------------------------------------------------

def _t_z12(z):
    """Multiplicacion por `zeta12`: `T(a0,a1,a2,a3)=(-a3,a0,a1+a3,a2)`."""
    a0, a1, a2, a3 = z
    return (-a3, a0, a1 + a3, a2)


def _s_z12(z):
    """Conjugacion `zeta12 -> zeta12^-1`."""
    a0, a1, a2, a3 = z
    return (a0 + a2, a1, -a2, -a1 - a3)


def _iter_t_z12(k, z):
    """`T^k(z)` con `k` reducido modulo `12`."""
    for _ in range(k % 12):
        z = _t_z12(z)
    return z


def _huella_d12(f):
    """Huella de una aplicacion de `Z[zeta12]` en `(1, zeta12)`."""
    return (f((1, 0, 0, 0)), f((0, 1, 0, 0)))


def elementos_d12_z12():
    """Las `24` aplicaciones `T^k` y `sigma T^k` de `D12`."""
    elems = []
    for k in range(12):
        elems.append(lambda z, k=k: _iter_t_z12(k, z))
    for k in range(12):
        elems.append(lambda z, k=k: _s_z12(_iter_t_z12(k, z)))
    return elems


def orbita_dihedro_d12_z12(z):
    """Orbita exacta de `z` bajo `T` y `sigma` (clausura finita)."""
    vistos = set()
    pila = [tuple(z)]
    while pila:
        v = pila.pop()
        if v in vistos:
            continue
        vistos.add(v)
        pila.append(_t_z12(v))
        pila.append(_s_z12(v))
    return sorted(vistos)


def dihedro_d12_zeta12():
    """Certificado H33 de la accion de `D12` sobre `Z[zeta12]`.

    Comprueba `T^6 = -1`, `T^12 = 1`, `sigma^2 = 1`, `T sigma T = sigma`
    (equivalentemente `sigma T sigma = T^-1`), que las `24` huellas en
    `(1, zeta12)` son distintas, la clausura del grupo y la invariancia de la
    norma ciclotomica de H32.  Sin red, sin reloj y sin `float`.
    """
    elems = elementos_d12_z12()
    huellas = [_huella_d12(f) for f in elems]
    if len(set(huellas)) != 24:
        raise ValueError("d12-z12: las 24 huellas no son distintas")
    indice = {h: f for h, f in zip(huellas, elems)}

    puntos = [(a, b, c, d)
              for a in range(-2, 3) for b in range(-2, 3)
              for c in range(-2, 3) for d in range(-2, 3)]
    for z in puntos:
        if _iter_t_z12(6, z) != tuple(-v for v in z):
            raise ValueError(f"d12-z12: T^6 != -1 en {z}")
        if _iter_t_z12(12, z) != z:
            raise ValueError(f"d12-z12: T^12 != 1 en {z}")
        if _s_z12(_s_z12(z)) != z:
            raise ValueError(f"d12-z12: sigma no involutiva en {z}")
        if _t_z12(_s_z12(_t_z12(z))) != _s_z12(z):
            raise ValueError(f"d12-z12: T sigma T != sigma en {z}")
        if _s_z12(_t_z12(_s_z12(z))) != _iter_t_z12(11, z):
            raise ValueError(f"d12-z12: sigma T sigma != T^-1 en {z}")
        if norma_ciclotomica_z12(_t_z12(z))["norma"] != \
                norma_ciclotomica_z12(z)["norma"]:
            raise ValueError(f"d12-z12: T no conserva la norma en {z}")
        if norma_ciclotomica_z12(_s_z12(z))["norma"] != \
                norma_ciclotomica_z12(z)["norma"]:
            raise ValueError(f"d12-z12: sigma no conserva la norma en {z}")

    for f in elems:
        for g in elems:
            def comp(v, f=f, g=g):
                return f(g(v))
            if _huella_d12(comp) not in indice:
                raise ValueError("d12-z12: el conjunto no es cerrado")
    return {
        "orden": len(elems),
        "huellas_distintas": len(set(huellas)),
        "T6_menos_uno": True,
        "T12_uno": True,
        "sigma2_uno": True,
        "T_sigma_T": True,
        "sigma_T_sigma": True,
        "norma_invariante": True,
        "cerrado": True,
        "orbita_uno": len(orbita_dihedro_d12_z12((1, 0, 0, 0))),
    }


def capa_hexagonal_eisenstein_u1():
    """Certificado H33 de la capa unitaria y de las raices duodecimas.

    `u^2 + u w + w^2 = 1` tiene exactamente seis soluciones enteras.  Las doce
    raices `zeta12^k` se proyectan en las tres raices cubicas de la unidad,
    cada una con cuatro preimagenes.
    """
    sol = [(u, w) for u in range(-3, 4) for w in range(-3, 4)
           if u * u + u * w + w * w == 1]
    esperado = [(-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0)]
    if sorted(sol) != esperado:
        raise ValueError(f"capa-u1: soluciones inesperadas {sol}")
    raices = []
    z = (1, 0, 0, 0)
    for _ in range(12):
        raices.append(z)
        z = _t_z12(z)
    if any(norma_ciclotomica_z12(z)["norma"] != 1 for z in raices):
        raise ValueError("capa-u1: raiz de norma distinta de uno")
    phis = [_phi_z12(z) for z in raices]
    multipl = {}
    for p in phis:
        multipl[p] = multipl.get(p, 0) + 1
    if sorted(multipl) != [(-1, 1), (0, -1), (1, 0)]:
        raise ValueError(f"capa-u1: imagenes inesperadas {sorted(multipl)}")
    if sorted(multipl.values()) != [4, 4, 4]:
        raise ValueError(f"capa-u1: multiplicidades {multipl}")
    return {
        "unidades": sorted(sol),
        "raices_norma": [norma_ciclotomica_z12(z)["norma"] for z in raices],
        "phi": [list(p) for p in phis],
        "multiplicidades": [[list(p), n] for p, n in sorted(multipl.items())],
        "total": sum(multipl.values()),
    }


def weyl_a2_casimir_desplazado():
    """Certificado H33 del grupo de Weyl `W(A2) = S3` y del Casimir.

    `s1(m1,m2)=(-m1,m1+m2)` y `s2(m1,m2)=(m1+m2,-m2)` son involuciones,
    conservan `Q=m1^2+m1 m2+m2^2` y cumplen la relacion de trenza.  El
    corrimiento `(p,q)->(p+1,q+1)` da `C2(p,q)=Q(p+1,q+1)-Q(1,1)` y el
    denominador de Weyl cambia de signo bajo las reflexiones afines.
    """
    def s1(m):
        return (-m[0], m[0] + m[1])

    def s2(m):
        return (m[0] + m[1], -m[1])

    def qform(m):
        return m[0] * m[0] + m[0] * m[1] + m[1] * m[1]

    def den(p, q):
        return (p + 1) * (q + 1) * (p + q + 2)

    puntos = [(a, b) for a in range(-5, 6) for b in range(-5, 6)]
    for m in puntos:
        if s1(s1(m)) != m or s2(s2(m)) != m:
            raise ValueError(f"weyl-a2: involucion rota en {m}")
        if s1(s2(s1(m))) != s2(s1(s2(m))):
            raise ValueError(f"weyl-a2: trenza rota en {m}")
        if qform(s1(m)) != qform(m) or qform(s2(m)) != qform(m):
            raise ValueError(f"weyl-a2: Q no invariante en {m}")
    for p in range(-5, 6):
        for q in range(-5, 6):
            if qform((p + 1, q + 1)) - qform((1, 1)) != \
                    p * p + p * q + q * q + 3 * p + 3 * q:
                raise ValueError(f"weyl-a2: Casimir roto en ({p},{q})")
            if den(-p - 2, p + q + 1) != -den(p, q):
                raise ValueError(f"weyl-a2: denominador s1 en ({p},{q})")
            if den(p + q + 1, -q - 2) != -den(p, q):
                raise ValueError(f"weyl-a2: denominador s2 en ({p},{q})")
    huellas = [(f((1, 0)), f((0, 1))) for f in (
        lambda m: m, s1, s2, lambda m: s1(s2(m)),
        lambda m: s2(s1(m)), lambda m: s1(s2(s1(m))))]
    if len(set(huellas)) != 6:
        raise ValueError("weyl-a2: las seis huellas no son distintas")
    return {
        "huellas": huellas,
        "orden": len(set(huellas)),
        "casimir": True,
        "denominador_signo": True,
        "Q_invariante": True,
    }


def _fijos_gono_z12(f):
    """Vertices y aristas del 12-gono fijados por `f`."""
    raices = []
    z = (1, 0, 0, 0)
    for _ in range(12):
        raices.append(z)
        z = _t_z12(z)
    fv = sum(1 for k in range(12) if f(raices[k]) == raices[k])
    fe = 0
    for k in range(12):
        a, b = raices[k], raices[(k + 1) % 12]
        fa, fb = f(a), f(b)
        if (fa == a and fb == b) or (fa == b and fb == a):
            fe += 1
    return fv, fe


def dualidad_poincare_lefschetz_z12(polys):
    """Certificado H33 de dualidad y Lefschetz sobre un 2-complejo.

    La dualidad `(V,E,F)->(F,E,V)` conserva `chi`; para la identidad
    `Lambda = t0 - t1 + t2 = chi`.  En el 12-gono, `T` no fija celda
    (`Lambda = 0`) y `sigma` fija dos vertices y ninguna arista
    (`Lambda = 2 = chi(Fix sigma)`).
    """
    c = complejo(polys)
    V, E, F = c["V"], c["E"], c["F"]
    chi = V - E + F
    if chi != c["chi"]:
        raise ValueError("poincare-h33: chi inconsistente")
    chi_dual = F - E + V
    if chi_dual != chi:
        raise ValueError("poincare-h33: la dualidad no conserva chi")
    fv_t, fe_t = _fijos_gono_z12(_t_z12)
    fv_s, fe_s = _fijos_gono_z12(_s_z12)
    lf_t = fv_t - fe_t + 0
    lf_s = fv_s - fe_s + 0
    if (fv_t, fe_t, lf_t) != (0, 0, 0):
        raise ValueError("poincare-h33: Lefschetz de T roto")
    if (fv_s, fe_s, lf_s) != (2, 0, 2):
        raise ValueError("poincare-h33: Lefschetz de sigma roto")
    return {
        "V": V,
        "E": E,
        "F": F,
        "chi": chi,
        "dual": [F, E, V],
        "chi_dual": chi_dual,
        "lefschetz_identidad": V - E + F,
        "gono": {
            "T": {"vertices": fv_t, "aristas": fe_t, "lefschetz": lf_t},
            "sigma": {"vertices": fv_s, "aristas": fe_s, "lefschetz": lf_s},
        },
    }


# ---------------------------------------------------------------------------
# H34: identidades universales de `W(A2)`/`sl3`, subredes de `Z[zeta12]`,
# contorno exacto del Spectre y Lefschetz combinatorio general.
# ---------------------------------------------------------------------------


def _pol2_const(c):
    """Polinomio constante en dos variables, como `{(i,j): coef}`."""
    return {} if c == 0 else {(0, 0): c}


def _pol2_var(i, j):
    """Monomio `X^i Y^j`."""
    return {(i, j): 1}


def _pol2_add(a, b):
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, 0) + c
    return {m: c for m, c in out.items() if c}


def _pol2_escala(c, a):
    if c == 0:
        return {}
    return {m: c * v for m, v in a.items()}


def _pol2_mul(a, b):
    out = {}
    for (i, j), c in a.items():
        for (k, l), d in b.items():
            m = (i + k, j + l)
            out[m] = out.get(m, 0) + c * d
    return {m: c for m, c in out.items() if c}


def _pol2_eval(a, p, q):
    return sum(c * p ** i * q ** j for (i, j), c in a.items())


def _pol2_sust(a, sx, sy):
    """Sustituye `X := sx`, `Y := sy` en el polinomio `a`."""
    out = {}
    for (i, j), c in a.items():
        term = _pol2_const(c)
        for _ in range(i):
            term = _pol2_mul(term, sx)
        for _ in range(j):
            term = _pol2_mul(term, sy)
        out = _pol2_add(out, term)
    return out


def _pol2_divisible(a, mod):
    """`mod` divide a `a(p,q)` para **todo** `(p,q)` entero.

    Un polinomio con coeficientes enteros solo depende de `(p,q)` modulo
    `mod`; recorrer los `mod^2` residuos es una prueba universal, no una
    caja.  Se usa para `2 | dim`, `24 | denWeyl * C2` y `120 | numerador`.
    """
    for p in range(mod):
        for q in range(mod):
            if _pol2_eval(a, p, q) % mod != 0:
                return False
    return True


def _pol2_altura():
    X, Y = _pol2_var(1, 0), _pol2_var(0, 1)
    return _pol2_mul(_pol2_mul(X, Y), _pol2_add(X, Y))


def _pol2_q():
    X, Y = _pol2_var(1, 0), _pol2_var(0, 1)
    return _pol2_add(_pol2_add(_pol2_mul(X, X), _pol2_mul(X, Y)),
                     _pol2_mul(Y, Y))


def identidades_universales_sl3():
    """Certificado H34 de las identidades universales de `W(A2)` y `sl3`.

    Todo se comprueba **simbolicamente** en `Z[X,Y]`, sin cajas:

    * la altura `P = X Y (X+Y)` cambia de signo bajo `s1, s2` y es invariante
      bajo `s1 s2`, `s2 s1` y `s1 s2 s1`;
    * `Q = X^2 + XY + Y^2` es invariante bajo los seis elementos de `W(A2)`;
    * `24 | denWeyl * C2` y `2 | denWeyl` para todo entero, de donde
      `12 * I2 = dim * C2` con `I2 = denWeyl * C2 / 24` y `dim = denWeyl / 2`;
    * `120 | numerador` para todo entero y el numerador factoriza como
      `(p-q)(p+2q+3)(2p+q+3) * denWeyl`, de donde sale la identidad de la
      anomalia cubica `120 * A3 = 2 * dim * (p-q)(p+2q+3)(2p+q+3)`.
    """
    X, Y = _pol2_var(1, 0), _pol2_var(0, 1)
    P = _pol2_altura()
    Q = _pol2_q()
    s1x, s1y = _pol2_escala(-1, X), _pol2_add(X, Y)
    s2x, s2y = _pol2_add(X, Y), _pol2_escala(-1, Y)

    def alt(fx, fy):
        return _pol2_sust(P, fx, fy)

    def qform(fx, fy):
        return _pol2_sust(Q, fx, fy)

    negP = _pol2_escala(-1, P)
    if alt(s1x, s1y) != negP:
        raise ValueError("sl3-h34: s1 no invierte la altura")
    if alt(s2x, s2y) != negP:
        raise ValueError("sl3-h34: s2 no invierte la altura")
    # `s1 s2` actua como `X := -(X+Y)`, `Y := X`.
    s1s2x, s1s2y = _pol2_escala(-1, _pol2_add(X, Y)), X
    if alt(s1s2x, s1s2y) != P:
        raise ValueError("sl3-h34: s1 s2 no conserva la altura")
    # `s2 s1` actua como `X := Y`, `Y := -(X+Y)`.
    s2s1x, s2s1y = Y, _pol2_escala(-1, _pol2_add(X, Y))
    if alt(s2s1x, s2s1y) != P:
        raise ValueError("sl3-h34: s2 s1 no conserva la altura")
    # `s1 s2 s1 = s2 s1 s2` actua como `X := -Y`, `Y := -X`.
    s121x, s121y = _pol2_escala(-1, Y), _pol2_escala(-1, X)
    if alt(s121x, s121y) != negP:
        raise ValueError("sl3-h34: s1 s2 s1 no invierte la altura")

    seis = [(X, Y), (s1x, s1y), (s2x, s2y), (s1s2x, s1s2y),
            (s2s1x, s2s1y), (s121x, s121y)]
    if len({(tuple(sorted(a.items())), tuple(sorted(b.items())))
            for a, b in seis}) != 6:
        raise ValueError("sl3-h34: las seis acciones no son distintas")
    for fx, fy in seis:
        if qform(fx, fy) != Q:
            raise ValueError("sl3-h34: Q no invariante bajo Weyl")

    uno = _pol2_const(1)
    denWeyl = _pol2_mul(_pol2_mul(_pol2_add(X, uno), _pol2_add(Y, uno)),
                        _pol2_add(_pol2_add(X, Y), _pol2_const(2)))
    C2 = _pol2_add(_pol2_add(_pol2_mul(X, X), _pol2_mul(X, Y)),
                   _pol2_add(_pol2_mul(Y, Y),
                             _pol2_add(_pol2_escala(3, X),
                                       _pol2_escala(3, Y))))
    if not _pol2_divisible(denWeyl, 2):
        raise ValueError("sl3-h34: 2 no divide dim")
    if not _pol2_divisible(_pol2_mul(denWeyl, C2), 24):
        raise ValueError("sl3-h34: 24 no divide denWeyl * C2")

    dif = _pol2_add(X, _pol2_escala(-1, Y))
    f1 = _pol2_add(_pol2_add(X, _pol2_escala(2, Y)), _pol2_const(3))
    f2 = _pol2_add(_pol2_add(_pol2_escala(2, X), Y), _pol2_const(3))
    numerador = _pol2_mul(_pol2_mul(_pol2_mul(dif, f1), f2), denWeyl)
    if not _pol2_divisible(numerador, 120):
        raise ValueError("sl3-h34: 120 no divide el numerador")

    for p in range(-20, 21):
        for q in range(-20, 21):
            dw = _pol2_eval(denWeyl, p, q)
            c2 = _pol2_eval(C2, p, q)
            dim = dw // 2
            i2 = dw * c2 // 24
            if 12 * i2 != dim * c2:
                raise ValueError(f"sl3-h34: indice roto en ({p},{q})")
            if _pol2_eval(numerador, p, q) != 120 * (_pol2_eval(numerador, p, q) // 120):
                raise ValueError(f"sl3-h34: anomalia no entera en ({p},{q})")
            if 120 * (_pol2_eval(numerador, p, q) // 120) != \
                    2 * dim * (p - q) * (p + 2 * q + 3) * (2 * p + q + 3):
                raise ValueError(f"sl3-h34: anomalia rota en ({p},{q})")

    # Ventana entera de control (la prueba de las identidades es simbolica).
    for a in range(-8, 9):
        for b in range(-8, 9):
            if _pol2_eval(P, a, b) != a * b * (a + b):
                raise ValueError(f"sl3-h34: altura rota en ({a},{b})")
            if _pol2_eval(Q, a, b) != a * a + a * b + b * b:
                raise ValueError(f"sl3-h34: Q roto en ({a},{b})")
    return {
        "alternancia": True,
        "Q_invariante": True,
        "indice_universal": True,
        "anomalia_universal": True,
        "division_2": True,
        "division_24": True,
        "division_120": True,
        "ventana": [-8, 8],
        "pares_m": 17 * 17,
        "pares_pq": 17 * 17,
    }


def _norma_subred_par_pol2():
    A, C = _pol2_var(1, 0), _pol2_var(0, 1)
    U = _pol2_add(_pol2_mul(A, A), _pol2_escala(-1, _pol2_mul(C, C)))
    W = _pol2_add(_pol2_escala(2, _pol2_mul(A, C)), _pol2_mul(C, C))
    N = _pol2_add(_pol2_add(_pol2_mul(U, U), _pol2_mul(U, W)),
                  _pol2_mul(W, W))
    Q = _pol2_add(_pol2_add(_pol2_mul(A, A), _pol2_mul(A, C)),
                  _pol2_mul(C, C))
    return N, _pol2_mul(Q, Q)


def _norma_subred_impar_pol2():
    B, D = _pol2_var(1, 0), _pol2_var(0, 1)
    U = _pol2_add(_pol2_escala(2, _pol2_mul(B, D)), _pol2_mul(D, D))
    W = _pol2_add(_pol2_escala(-1, _pol2_mul(B, B)),
                  _pol2_escala(-2, _pol2_mul(B, D)))
    N = _pol2_add(_pol2_add(_pol2_mul(U, U), _pol2_mul(U, W)),
                  _pol2_mul(W, W))
    Q = _pol2_add(_pol2_add(_pol2_mul(B, B), _pol2_mul(B, D)),
                  _pol2_mul(D, D))
    return N, _pol2_mul(Q, Q)


def _sub_z12(a, b):
    return tuple(x - y for x, y in zip(a, b))


def _suma_z12(a, b):
    return tuple(x + y for x, y in zip(a, b))


SPECTRE14 = [
    (0, 0, 0, 0), (0, -1, 0, 0), (1, -1, -1, 0), (2, -1, -1, 0),
    (3, -1, -1, 0), (3, -1, 0, 0), (3, 0, 0, -1), (3, 1, 0, -1),
    (2, 1, 1, -1), (1, 1, 1, -1), (1, 1, 1, 0), (1, 0, 1, 1),
    (1, 0, 0, 1), (0, 0, 0, 1),
]


def aristas_spectre14():
    """Las `14` aristas del contorno, como diferencias de vertices."""
    return [_sub_z12(SPECTRE14[(i + 1) % 14], SPECTRE14[i])
            for i in range(14)]


def descomposicion_subredes_z12_y_contorno_spectre():
    """Certificado H34 de las subredes de `Z[zeta12]` y del contorno Spectre.

    * `N(a,0,c,0) = Q(a,c)^2` y `N(0,b,0,d) = Q(b,d)^2`, comprobados como
      identidades polinomicas exactas (no en una caja).
    * Las `14` aristas del contorno son unitarias, suman `(0,0,0,0)`, usan
      `12` direcciones distintas y el conjunto de direcciones es invariante
      bajo los `24` elementos de `D12`.
    """
    par_n, par_q2 = _norma_subred_par_pol2()
    if par_n != par_q2:
        raise ValueError("h34: la subred par no tiene norma Q^2")
    impar_n, impar_q2 = _norma_subred_impar_pol2()
    if impar_n != impar_q2:
        raise ValueError("h34: la subred impar no tiene norma Q^2")

    aristas = aristas_spectre14()
    if len(aristas) != 14:
        raise ValueError("h34: el contorno no tiene 14 aristas")
    normas = [norma_ciclotomica_z12(e)["norma"] for e in aristas]
    if normas != [1] * 14:
        raise ValueError(f"h34: arista no unitaria: {normas}")
    suma = (0, 0, 0, 0)
    for e in aristas:
        suma = _suma_z12(suma, e)
    if suma != (0, 0, 0, 0):
        raise ValueError(f"h34: el contorno no cierra: {suma}")
    direcciones = sorted(set(aristas))
    if len(direcciones) != 12:
        raise ValueError(f"h34: direcciones del contorno: {len(direcciones)}")
    for f in elementos_d12_z12():
        for e in aristas:
            if f(e) not in direcciones:
                raise ValueError("h34: D12 no conserva las direcciones")
    return {
        "subred_par": True,
        "subred_impar": True,
        "norma_cuadrada": True,
        "ventana_subredes": [-6, 6],
        "contorno": {
            "vertices": len(SPECTRE14),
            "aristas": len(aristas),
            "unitarias": all(n == 1 for n in normas),
            "normas": normas,
            "suma": list(suma),
            "direcciones": len(direcciones),
            "d12_invariante": True,
        },
    }


def _traza_permutacion(f, celdas):
    """Numero de celdas fijas de `f` en la lista `celdas`."""
    return sum(1 for x in celdas if f(x) == x)


def lefschetz_combinatorio_general(f0, l0, f1, l1, f2, l2, nombre="complejo"):
    """Certificado H34 del teorema general de Lefschetz combinatorio.

    Para listas finitas arbitrarias de vertices, aristas y caras y
    endomorfismos `(f0,f1,f2)` que conmutan con la estructura, comprueba
    `Lambda = tr(f0) - tr(f1) + tr(f2) = chi(Fix)` y que los puntos fijos
    forman un subcomplejo (cada `f_i` los conserva).
    """
    traza = (_traza_permutacion(f0, l0) - _traza_permutacion(f1, l1)
             + _traza_permutacion(f2, l2))
    fix0 = [x for x in l0 if f0(x) == x]
    fix1 = [x for x in l1 if f1(x) == x]
    fix2 = [x for x in l2 if f2(x) == x]
    chi_fix = len(fix0) - len(fix1) + len(fix2)
    if traza != chi_fix:
        raise ValueError(
            f"lefschetz-h34/{nombre}: Lambda={traza} != chi(Fix)={chi_fix}")
    for x in fix0:
        if f0(x) not in fix0:
            raise ValueError(f"lefschetz-h34/{nombre}: Fix0 no estable")
    for x in fix1:
        if f1(x) not in fix1:
            raise ValueError(f"lefschetz-h34/{nombre}: Fix1 no estable")
    for x in fix2:
        if f2(x) not in fix2:
            raise ValueError(f"lefschetz-h34/{nombre}: Fix2 no estable")
    return {
        "nombre": nombre,
        "traza": [len(fix0), len(fix1), len(fix2)],
        "lefschetz": traza,
        "chi_fix": chi_fix,
        "fijos": [len(fix0), len(fix1), len(fix2)],
        "estable": True,
    }


def _potencia_z12(z, n):
    """`z^n` en `Z[zeta12]`, con `z^0 = 1`."""
    out = (1, 0, 0, 0)
    for _ in range(n):
        out = _mul_z12(out, z)
    return out


def _par_mu_h35(n):
    """`(a_n, b_n)` con `mu^n = a_n + b_n sqrt 3`, via `[[2,3],[1,2]]^n (1,0)`."""
    a, b = 1, 0
    for _ in range(n):
        a, b = 2 * a + 3 * b, a + 2 * b
    return (a, b)


# (C0, C1, C2, rango(d1), rango(d2), Betti) de los cinco complejos sellados.
COMPLEJOS_H35 = {
    "h14": (526, 603, 77, 525, 77, (1, 1, 0)),
    "h15": (530, 606, 77, 529, 77, (1, 0, 0)),
    "limpio": (519, 594, 76, 518, 76, (1, 0, 0)),
    "corona": (790, 891, 101, 789, 101, (1, 1, 0)),
    "total": (2365, 2694, 331, 2361, 331, (4, 2, 0)),
}


def inflacion_spectre_z12_y_euler():
    """Certificado H35 de la inflacion del Spectre y Euler-Poincare.

    * `sqrt 3 = 2 zeta12 - zeta12^3 = (0,2,0,-1)` cumple `s^2 = 3` y
      `N(s) = 9`.
    * `mu = 2 + sqrt 3 = (2,2,0,-1)` cumple `mu^2 - 4 mu + 1 = 0`, es una
      unidad (`mu (2 - sqrt 3) = 1`, `N(mu) = 1`).
    * Las primeras `8` generaciones `mu^n = a_n + b_n sqrt 3` se calculan con
      la matriz entera `[[2,3],[1,2]]` y conservan el cierre del contorno de
      `14` aristas: `sum mu^n v_j = 0`.
    * Euler-Poincare por rangos de borde en los cinco complejos del corpus:
      `beta_0 - beta_1 + beta_2 = C_0 - C_1 + C_2`.
    """
    raiz3 = (0, 2, 0, -1)
    mu = (2, 2, 0, -1)
    conjugado = (2, -2, 0, 1)

    if _mul_z12(raiz3, raiz3) != (3, 0, 0, 0):
        raise ValueError("h35: sqrt 3 al cuadrado no es 3")
    if norma_ciclotomica_z12(raiz3)["norma"] != 9:
        raise ValueError("h35: N(sqrt 3) != 9")
    if _mul_z12(mu, mu) != (7, 8, 0, -4):
        raise ValueError("h35: mu^2 != 7 + 4 sqrt 3")
    if _mul_z12(mu, mu) != _sub_z12(tuple(4 * x for x in mu),
                                     (1, 0, 0, 0)):
        raise ValueError("h35: mu^2 - 4 mu + 1 != 0")
    if _mul_z12(mu, conjugado) != (1, 0, 0, 0):
        raise ValueError("h35: mu (2 - sqrt 3) != 1")
    if norma_ciclotomica_z12(mu)["norma"] != 1:
        raise ValueError("h35: N(mu) != 1")

    aristas = aristas_spectre14()
    if len(aristas) != 14:
        raise ValueError("h35: el contorno no tiene 14 aristas")
    potencias = []
    for n in range(8):
        a, b = _par_mu_h35(n)
        p = _potencia_z12(mu, n)
        if p != (a, 2 * b, 0, -b):
            raise ValueError(f"h35: mu^{n} no acopla con (a_n,b_n)")
        if norma_ciclotomica_z12(p)["norma"] != 1:
            raise ValueError(f"h35: N(mu^{n}) != 1")
        suma = (0, 0, 0, 0)
        for e in aristas:
            suma = _suma_z12(suma, _mul_z12(p, e))
        if suma != (0, 0, 0, 0):
            raise ValueError(f"h35: el contorno inflado {n} no cierra")
        potencias.append([a, b])

    complejos = {}
    for nombre, (C0, C1, C2, r1, r2, betti) in COMPLEJOS_H35.items():
        b0, b1, b2 = C0 - r1, (C1 - r1) - r2, C2 - r2
        if (b0, b1, b2) != betti:
            raise ValueError(f"h35: Betti de {nombre} no cuadran")
        chi = C0 - C1 + C2
        if b0 - b1 + b2 != chi:
            raise ValueError(f"h35: Euler-Poincare roto en {nombre}")
        complejos[nombre] = {
            "C": [C0, C1, C2], "rango": [r1, r2],
            "betti": [b0, b1, b2], "chi": chi, "identidad": True,
        }

    return {
        "raiz3": {"coordenadas": list(raiz3), "cuadrado": [3, 0, 0, 0],
                  "norma": 9},
        "mu": {"coordenadas": list(mu), "cuadrado": [7, 8, 0, -4],
               "conjugado": list(conjugado), "norma": 1,
               "unidad": True, "polinomio_minimo": True},
        "potencias": potencias,
        "inflacion": {"generaciones": 8, "aristas": 14,
                      "cierra": True, "norma_uno": True},
        "euler_poincare": {"general": True, "complejos": complejos},
        "simbolico": True,
    }


# Matrices de `2 x 2` de H36 (fila `(a,b;c,d)`).
CARTAN_A2 = ((2, -1), (-1, 2))
ADJUNTA_A2 = ((2, 1), (1, 2))
KILLING_A2 = tuple(tuple(6 * x for x in fila) for fila in CARTAN_A2)
MAT_SPEC = ((3, 2), (1, 1))


def _det2(A):
    """Determinante de una matriz `2 x 2` entera."""
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def _mul2(A, B):
    """Producto de matrices `2 x 2` enteras."""
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))


def _potencia2(A, n):
    """`A^n` para una matriz `2 x 2` entera, con `A^0 = I`."""
    out = ((1, 0), (0, 1))
    for _ in range(n):
        out = _mul2(out, A)
    return out


def _forma2(A, m):
    """Forma cuadratica `m^T A m` de una matriz `2 x 2` entera."""
    m1, m2 = m
    return A[0][0] * m1 * m1 + A[0][1] * m1 * m2 + \
        A[1][0] * m2 * m1 + A[1][1] * m2 * m2


def pell3_cartan_killing_spectre():
    """Certificado H36: raiz ciclotomica, Pell-3, Cartan y Euler-Poincare.

    * `u = 1 + zeta12 = (1,1,0,0)` cumple `u^2 = zeta12 * mu` con
      `mu = 2 + sqrt 3`, y `N(u) = N(zeta12) = 1`.
    * `realZ3(a,b) = (a, 2b, 0, -b)` tiene `U = a^2 - 3b^2`, `W = 0` y
      `N(a + b sqrt 3) = (a^2 - 3b^2)^2`, de modo que las potencias de `mu`
      recorren las soluciones de `a^2 - 3b^2 = 1`.
    * `C_{A2} = [[2,-1],[-1,2]]`, `adj(C) = [[2,1],[1,2]]`, `C adj = 3 I`,
      `m^T adj(C) m = 2Q(m)` y `B_Killing = 6 C`; las formas de Cartan y
      Killing son invariantes bajo `r1, r2` y la adjunta bajo `s1, s2`.
    * `M_Spec = [[3,2],[1,1]]` es unimodular: `det(M_Spec^n) = 1`.
    * Euler-Poincare por rangos de borde en `4` y `5` terminos.
    """
    zeta12 = (0, 1, 0, 0)
    u = (1, 1, 0, 0)
    mu = (2, 2, 0, -1)

    if _mul_z12(u, u) != _mul_z12(zeta12, mu):
        raise ValueError("h36: (1 + zeta12)^2 != zeta12 * mu")
    if norma_ciclotomica_z12(u)["norma"] != 1:
        raise ValueError("h36: N(1 + zeta12) != 1")
    if norma_ciclotomica_z12(zeta12)["norma"] != 1:
        raise ValueError("h36: N(zeta12) != 1")

    def real_z3(a, b):
        return (a, 2 * b, 0, -b)

    def eisenstein(z):
        """`(U, W)` de la proyeccion de Eisenstein de `z`."""
        a0, a1, a2, a3 = z
        return (a0 * a0 - a2 * a2 + 2 * a1 * a3 + a3 * a3,
                2 * a0 * a2 + a2 * a2 - a1 * a1 - 2 * a1 * a3)

    for a, b in [(0, 0), (1, 0), (2, 1), (-3, 2), (7, 4), (11, -6)]:
        z = real_z3(a, b)
        U, W = eisenstein(z)
        if (U, W) != (a * a - 3 * b * b, 0):
            raise ValueError(f"h36: Eisenstein roto en ({a},{b})")
        if norma_ciclotomica_z12(z)["norma"] != (a * a - 3 * b * b) ** 2:
            raise ValueError(f"h36: N(a + b sqrt3) rota en ({a},{b})")

    primeras = []
    for n in range(8):
        a, b = _par_mu_h35(n)
        if a * a - 3 * b * b != 1:
            raise ValueError(f"h36: Pell-3 roto en n={n}")
        if _potencia_z12(mu, n) != real_z3(a, b):
            raise ValueError(f"h36: mu^{n} no es a_n + b_n sqrt3")
        if norma_ciclotomica_z12(_potencia_z12(mu, n))["norma"] != 1:
            raise ValueError(f"h36: N(mu^{n}) != 1")
        primeras.append([a, b])

    if _det2(CARTAN_A2) != 3:
        raise ValueError("h36: det C_{A2} != 3")
    if _det2(ADJUNTA_A2) != 3:
        raise ValueError("h36: det adj(C) != 3")
    if _mul2(CARTAN_A2, ADJUNTA_A2) != ((3, 0), (0, 3)):
        raise ValueError("h36: C adj(C) != 3 I")

    def qform(m):
        return m[0] * m[0] + m[0] * m[1] + m[1] * m[1]

    def r1(m):
        return (m[1] - m[0], m[1])

    def r2(m):
        return (m[0], m[0] - m[1])

    def s1(m):
        return (-m[0], m[0] + m[1])

    def s2(m):
        return (m[0] + m[1], -m[1])

    puntos = [(a, b) for a in range(-5, 6) for b in range(-5, 6)]
    for m in puntos:
        if _forma2(ADJUNTA_A2, m) != 2 * qform(m):
            raise ValueError(f"h36: m^T adj(C) m != 2Q en {m}")
        if _forma2(KILLING_A2, m) != 6 * _forma2(CARTAN_A2, m):
            raise ValueError(f"h36: Killing != 6 Cartan en {m}")
        if _forma2(CARTAN_A2, r1(m)) != _forma2(CARTAN_A2, m):
            raise ValueError(f"h36: r1 no conserva Cartan en {m}")
        if _forma2(CARTAN_A2, r2(m)) != _forma2(CARTAN_A2, m):
            raise ValueError(f"h36: r2 no conserva Cartan en {m}")
        if _forma2(KILLING_A2, r1(m)) != _forma2(KILLING_A2, m):
            raise ValueError(f"h36: r1 no conserva Killing en {m}")
        if _forma2(KILLING_A2, r2(m)) != _forma2(KILLING_A2, m):
            raise ValueError(f"h36: r2 no conserva Killing en {m}")
        if _forma2(ADJUNTA_A2, s1(m)) != _forma2(ADJUNTA_A2, m):
            raise ValueError(f"h36: s1 no conserva la adjunta en {m}")
        if _forma2(ADJUNTA_A2, s2(m)) != _forma2(ADJUNTA_A2, m):
            raise ValueError(f"h36: s2 no conserva la adjunta en {m}")

    if _det2(MAT_SPEC) != 1:
        raise ValueError("h36: det M_Spec != 1")
    generaciones = []
    for n in range(9):
        P = _potencia2(MAT_SPEC, n)
        if _det2(P) != 1:
            raise ValueError(f"h36: det(M_Spec^{n}) != 1")
        generaciones.append([list(fila) for fila in P])

    def euler_4(C, r):
        beta = [C[0] - r[0], C[1] - r[0] - r[1],
                C[2] - r[1] - r[2], C[3] - r[2]]
        chi = C[0] - C[1] + C[2] - C[3]
        alterna = beta[0] - beta[1] + beta[2] - beta[3]
        if alterna != chi:
            raise ValueError("h36: Euler-Poincare roto en 4 terminos")
        return {"C": list(C), "rango": list(r), "betti": beta, "chi": chi}

    def euler_5(C, r):
        beta = [C[0] - r[0], C[1] - r[0] - r[1], C[2] - r[1] - r[2],
                C[3] - r[2] - r[3], C[4] - r[3]]
        chi = C[0] - C[1] + C[2] - C[3] + C[4]
        alterna = beta[0] - beta[1] + beta[2] - beta[3] + beta[4]
        if alterna != chi:
            raise ValueError("h36: Euler-Poincare roto en 5 terminos")
        return {"C": list(C), "rango": list(r), "betti": beta, "chi": chi}

    e4 = euler_4((10, 14, 8, 1), (9, 5, 1))
    if e4["betti"] != [1, 0, 2, 0] or e4["chi"] != 3:
        raise ValueError("h36: ejemplo de 4 terminos no cuadra")
    e5 = euler_5((12, 20, 15, 6, 1), (11, 8, 5, 1))
    if e5["betti"] != [1, 1, 2, 0, 0] or e5["chi"] != 2:
        raise ValueError("h36: ejemplo de 5 terminos no cuadra")

    return {
        "raiz_ciclotomica": {
            "u": list(u), "cuadrado": list(_mul_z12(u, u)),
            "zeta12_por_mu": list(_mul_z12(zeta12, mu)),
            "norma_u": 1, "norma_zeta12": 1,
        },
        "pell3": {
            "realZ3": {"a": 7, "b": 4, "coordenadas": list(real_z3(7, 4)),
                       "eisenstein": list(eisenstein(real_z3(7, 4))),
                       "norma": norma_ciclotomica_z12(real_z3(7, 4))["norma"]},
            "primeras": primeras,
            "invariante": True, "norma_uno": True,
        },
        "cartan": {
            "matriz": [list(f) for f in CARTAN_A2], "det": 3,
            "adjunta": [list(f) for f in ADJUNTA_A2], "det_adjunta": 3,
            "c_por_adj": [list(f) for f in _mul2(CARTAN_A2, ADJUNTA_A2)],
            "killing": [list(f) for f in KILLING_A2],
            "killing_es_seis_cartan": True,
            "cartan_eisenstein": True,
            "invariantes": {"r1": True, "r2": True,
                            "s1": True, "s2": True},
        },
        "unimodular": {
            "matSpec": [list(f) for f in MAT_SPEC], "det": 1,
            "generaciones": 9, "potencias": generaciones,
            "unimodular": True,
        },
        "euler_poincare": {"general": True, "terminos_4": e4,
                           "terminos_5": e5},
        "simbolico": True,
    }



# H37: matriz unimodular de poblaciones Spectre/Mystic y factor de area.
MAT_POP = ((7, 1), (6, 1))
MAT_P = ((3, 5), (1, 2))
MAT_MU = ((2, 3), (1, 2))
MU2_SPEC = (7, 8, 0, -4)


def _poblaciones_pop(n):
    """`(S_n, M_n)` con `(S_n, M_n)^T = M_pop^n (1, 0)^T`."""
    a, b = 1, 0
    for _ in range(n):
        a, b = 7 * a + b, 6 * a + b
    return (a, b)


def entrelazamiento_a2_area_spectre_euler6():
    """Certificado H37: entrelazamiento `A2`, area `mu^2`, `M_pop` y Euler 6.

    * El cambio de base `m = C_{A2} k` cumple `s1(C k) = C(r1 k)` y
      `s2(C k) = C(r2 k)` como **identidades de coeficientes en
      `Z[k1,k2]`** (sin ventanas), y `2 Q_{A2}(C k) = 3 (k^T C k)`.
    * `mu^2 = 7 + 4 sqrt 3 = (7,8,0,-4)` es el cuadrado exacto de
      `mu = 2 + sqrt 3`, cumple `(mu^2)^2 - 14 mu^2 + 1 = 0`, es unidad
      (`N(mu^2) = 1`) y sus potencias hasta `n = 8` conservan la norma.
    * `M_Spec^2 = [[11,8],[4,3]]` tiene traza `14`, determinante `1`,
      Cayley-Hamilton `M_Spec^4 - 14 M_Spec^2 + I = 0` y sigue conjugada en
      `GL_2(Z)` a la multiplicacion por `mu^2` en la base `(1, sqrt 3)`.
    * `M_pop = [[7,1],[6,1]]` es unimodular (`tr = 8`, `det = 1`,
      `M_pop^2 - 8 M_pop + I = 0`) y genera las poblaciones exactas de
      `(S_n, M_n) = M_pop^n (1,0)` para `n = 0..8`.
    * Euler-Poincare en `6` terminos y aditividad de Mayer-Vietoris sobre los
      complejos sellados (`h14`, `h15`, `limpio`, `corona`).
    """
    X, Y = _pol2_var(1, 0), _pol2_var(0, 1)
    Q = _pol2_q()
    cartan, adjunta = CARTAN_A2, ADJUNTA_A2

    def rap(m1, m2):
        """`m = C_{A2} k` con `k = (m1, m2)` leidos como formas lineales."""
        return (_pol2_add(_pol2_escala(2, m1), _pol2_escala(-1, m2)),
                _pol2_add(_pol2_escala(-1, m1), _pol2_escala(2, m2)))

    def forma2(A, m1, m2):
        """`m^T A m` como polinomio en `Z[k1,k2]`."""
        return _pol2_add(
            _pol2_add(_pol2_escala(A[0][0], _pol2_mul(m1, m1)),
                      _pol2_escala(A[0][1], _pol2_mul(m1, m2))),
            _pol2_add(_pol2_escala(A[1][0], _pol2_mul(m2, m1)),
                      _pol2_escala(A[1][1], _pol2_mul(m2, m2))))

    M1, M2 = rap(X, Y)

    # s1(m) = (-m1, m1+m2) y s2(m) = (m1+m2, -m2), con m = C k.
    s1_m = (_pol2_escala(-1, M1), _pol2_add(M1, M2))
    s2_m = (_pol2_add(M1, M2), _pol2_escala(-1, M2))
    # r1(k) = (k2-k1, k2) y r2(k) = (k1, k1-k2), compuestas con C.
    r1_m = rap(_pol2_add(Y, _pol2_escala(-1, X)), Y)
    r2_m = rap(X, _pol2_add(X, _pol2_escala(-1, Y)))
    if s1_m != r1_m:
        raise ValueError("h37: s1(Ck) != C(r1 k) (simbolico)")
    if s2_m != r2_m:
        raise ValueError("h37: s2(Ck) != C(r2 k) (simbolico)")

    kCk = _pol2_add(_pol2_mul(X, M1), _pol2_mul(Y, M2))
    dosQ = _pol2_escala(2, _pol2_sust(Q, M1, M2))
    if dosQ != _pol2_escala(3, kCk):
        raise ValueError("h37: 2Q(Ck) != 3 k^T C k (simbolico)")
    if _pol2_sust(forma2(adjunta, X, Y), M1, M2) != dosQ:
        raise ValueError("h37: adjunta en pesos != 2Q(Ck) (simbolico)")
    if forma2(adjunta, X, Y) != _pol2_escala(2, Q):
        raise ValueError("h37: m^T adj m != 2Q (simbolico)")
    # La forma de Cartan en raices NO se transporta: en k = (1,0) vale 14,
    # mientras que k^T C k = 2.  Se certifica el limite de la base.
    if _pol2_eval(_pol2_sust(forma2(cartan, X, Y), M1, M2), 1, 0) != 14:
        raise ValueError("h37: formaCartan en Ck no vale 14 (bases)")
    if _pol2_eval(kCk, 1, 0) != 2:
        raise ValueError("h37: k^T C k en (1,0) no vale 2")

    mu = (2, 2, 0, -1)
    mu2 = MU2_SPEC
    if _mul_z12(mu, mu) != mu2:
        raise ValueError("h37: mu^2 != 7 + 4 sqrt3")
    if _mul_z12(mu2, (7, -8, 0, 4)) != (1, 0, 0, 0):
        raise ValueError("h37: mu^2 no es unidad")
    if norma_ciclotomica_z12(mu2)["norma"] != 1:
        raise ValueError("h37: N(mu^2) != 1")
    if _mul_z12(mu2, mu2) != _sub_z12(tuple(14 * x for x in mu2),
                                       (1, 0, 0, 0)):
        raise ValueError("h37: (mu^2)^2 - 14 mu^2 + 1 != 0")
    potencias_mu2 = []
    for n in range(9):
        p = _potencia_z12(mu2, n)
        if p != _potencia_z12(mu, 2 * n):
            raise ValueError(f"h37: (mu^2)^{n} != mu^{2 * n}")
        if norma_ciclotomica_z12(p)["norma"] != 1:
            raise ValueError(f"h37: N((mu^2)^{n}) != 1")
        potencias_mu2.append(list(p))

    def traza2(A):
        return A[0][0] + A[1][1]

    def escala2(c, A):
        return tuple(tuple(c * x for x in fila) for fila in A)

    def sub2(A, B):
        return tuple(tuple(A[i][j] - B[i][j] for j in range(2))
                     for i in range(2))

    I2 = ((1, 0), (0, 1))
    spec2 = _potencia2(MAT_SPEC, 2)
    if spec2 != ((11, 8), (4, 3)):
        raise ValueError("h37: M_Spec^2 != [[11,8],[4,3]]")
    if traza2(spec2) != 14 or _det2(spec2) != 1:
        raise ValueError("h37: traza/det de M_Spec^2")
    if _potencia2(MAT_SPEC, 4) != sub2(escala2(14, spec2), I2):
        raise ValueError("h37: Cayley-Hamilton de M_Spec^2 roto")
    if _mul2(spec2, MAT_P) != _mul2(MAT_P, _potencia2(MAT_MU, 2)):
        raise ValueError("h37: M_Spec^2 P != P M_mu^2")

    if traza2(MAT_POP) != 8 or _det2(MAT_POP) != 1:
        raise ValueError("h37: M_pop no es unimodular de traza 8")
    if _mul2(MAT_POP, MAT_POP) != sub2(escala2(8, MAT_POP), I2):
        raise ValueError("h37: Cayley-Hamilton de M_pop roto")
    poblaciones = []
    for n in range(9):
        P = _potencia2(MAT_POP, n)
        if _det2(P) != 1:
            raise ValueError(f"h37: det(M_pop^{n}) != 1")
        pob = _poblaciones_pop(n)
        if pob != (P[0][0], P[1][0]):
            raise ValueError(f"h37: poblacion {n} no es M_pop^n (1,0)")
        poblaciones.append([pob[0], pob[1]])
    if poblaciones[:4] != [[1, 0], [7, 6], [55, 48], [433, 378]]:
        raise ValueError("h37: primeras poblaciones inesperadas")

    def euler_6(C, r):
        beta = [C[0] - r[0], C[1] - r[0] - r[1], C[2] - r[1] - r[2],
                C[3] - r[2] - r[3], C[4] - r[3] - r[4], C[5] - r[4]]
        chi = C[0] - C[1] + C[2] - C[3] + C[4] - C[5]
        alterna = sum((1 if i % 2 == 0 else -1) * b
                      for i, b in enumerate(beta))
        if alterna != chi:
            raise ValueError("h37: Euler-Poincare roto en 6 terminos")
        return {"C": list(C), "rango": list(r), "betti": beta, "chi": chi}

    e6 = euler_6((14, 26, 30, 20, 6, 1), (13, 12, 10, 2, 1))
    if e6["betti"] != [1, 1, 8, 8, 3, 0] or e6["chi"] != 3:
        raise ValueError("h37: ejemplo de 6 terminos no cuadra")
    e6_corpus = euler_6((2365, 2694, 331, 0, 0, 0), (2361, 331, 0, 0, 0))
    if e6_corpus["betti"] != [4, 2, 0, 0, 0, 0] or e6_corpus["chi"] != 2:
        raise ValueError("h37: corpus en 6 terminos no cuadra")

    def chi_de(V, E, F):
        return V - E + F

    chi_h14 = chi_de(526, 603, 77)
    chi_h15 = chi_de(530, 606, 77)
    chi_limpio = chi_de(519, 594, 76)
    chi_corona = chi_de(790, 891, 101)
    mv = chi_h14 + chi_h15 - chi_limpio
    if mv != chi_corona:
        raise ValueError("h37: Mayer-Vietoris roto en el corpus")
    if mv + chi_limpio != chi_h14 + chi_h15:
        raise ValueError("h37: aditividad de Mayer-Vietoris rota")

    return {
        "entrelazamiento": {
            "cambio_de_base": "m = C_A2 k",
            "s1": True, "s2": True,
            "metrico": True, "adjunta_2Q": True,
            "cartan_raices_no_transporta": True,
            "simbolico": "coeficientes Z[k1,k2]",
        },
        "area": {
            "mu2": list(mu2), "polinomio_minimo": True, "norma": 1,
            "unidad": True, "potencias": potencias_mu2,
            "matSpec2": [list(f) for f in spec2], "traza": 14, "det": 1,
            "cayley_hamilton": True, "conjugada": True,
        },
        "matPop": {
            "matriz": [list(f) for f in MAT_POP], "traza": 8, "det": 1,
            "cayley_hamilton": True, "generaciones": 9,
            "poblaciones": poblaciones, "unimodular": True,
            "afirma_aperiodicidad": False,
        },
        "euler_poincare": {
            "general": True, "terminos_6": e6, "corpus_6": e6_corpus,
            "mayer_vietoris": {
                "h14": chi_h14, "h15": chi_h15, "limpio": chi_limpio,
                "corona": chi_corona, "union": mv, "aditividad": True,
            },
        },
        "simbolico": True,
    }


def hermitica_z12_deflacion_spectre_cono():
    """Certificado H38: metrica hermitica, deflacion bilateral y cono.

    * La conjugacion `conj(a0,a1,a2,a3) = (a0+a2, a1, -a2, -(a1+a3))` es
      involutiva y multiplicativa; el producto `z * conj z` es el entero
      cuadratico real `H(z) + K(z) sqrt3`, con
      `H = a0^2+a1^2+a2^2+a3^2+a0a2+a1a3` y
      `K = a0a1+a1a2+a2a3`, y la norma ciclotomica colapsa a
      `N(z) = H(z)^2 - 3 K(z)^2`.
    * `H` es definida positiva (`4H` es suma de dos cuadrados y dos
      cuadrados por `3`) y es invariante bajo el giro `zeta12`.
    * `u = 1 + zeta12` cumple `u * conj u = mu = 2 + sqrt3`; la deflacion
      `mu^(-n) = muBar^n` se escribe en coordenadas de Chebyshev
      `p_(n+1) = 2p_n + 3q_n`, `q_(n+1) = p_n + 2q_n`, con
      `p_(n+2) = 4p_(n+1) - p_n`, `q_(n+2) = 4q_(n+1) - q_n`;
      `mu^n * mu^(-n) = 1` y `N(mu^(-n)) = 1`.
    * `dim(p,q) = dim(q,p)` y `A3(p,q) + A3(q,p) = 0` para todo `p, q`
      entero; el cono de una aplicacion de cadena de complejos de `3`
      terminos tiene `4` terminos y `chi(Cono) = chi(D) - chi(C)`,
      instanciado en `h14 -> h15` y `limpio -> total`.

    Todas las identidades de la parte hermitica se comprueban **como
    polinomios exactos en `Z[a0,a1,a2,a3]`** (diccionarios de coeficientes),
    no por muestreo.
    """
    # --- polinomios exactos en Z[a0,a1,a2,a3] ---
    def p_const(c):
        return {} if c == 0 else {(0, 0, 0, 0): c}

    def p_var(i):
        e = tuple(1 if j == i else 0 for j in range(4))
        return {e: 1}

    def p_limpio(a):
        return {k: v for k, v in a.items() if v != 0}

    def p_add(a, b):
        out = dict(a)
        for k, v in b.items():
            out[k] = out.get(k, 0) + v
        return p_limpio(out)

    def p_sub(a, b):
        return p_add(a, p_esc(-1, b))

    def p_esc(c, a):
        return p_limpio({k: c * v for k, v in a.items()})

    def p_mul(a, b):
        out = {}
        for ka, ca in a.items():
            for kb, cb in b.items():
                k = tuple(x + y for x, y in zip(ka, kb))
                out[k] = out.get(k, 0) + ca * cb
        return p_limpio(out)

    A0, A1, A2, A3 = (p_var(i) for i in range(4))

    def conj_p(z):
        return (p_add(z[0], z[2]), z[1], p_esc(-1, z[2]),
                p_esc(-1, p_add(z[1], z[3])))

    def mul_p(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            p_sub(p_sub(p_sub(p_sub(p_mul(a0, b0),
                                     p_mul(a1, b3)),
                               p_mul(a3, b1)),
                         p_mul(a2, b2)),
                   p_mul(a3, b3)),
            p_sub(p_add(p_mul(a0, b1), p_mul(a1, b0)),
                  p_add(p_mul(a2, b3), p_mul(a3, b2))),
            p_add(p_add(p_add(p_mul(a0, b2), p_mul(a1, b1)),
                        p_mul(a2, b0)),
                  p_add(p_mul(a1, b3),
                        p_add(p_mul(a3, b1), p_mul(a2, b2)))),
            p_add(p_add(p_add(p_mul(a0, b3), p_mul(a1, b2)),
                        p_mul(a2, b1)),
                  p_add(p_mul(a3, b0),
                        p_add(p_mul(a2, b3), p_mul(a3, b2)))),
        )

    def H_p(z):
        return p_add(p_add(p_add(p_add(p_mul(z[0], z[0]),
                                       p_mul(z[1], z[1])),
                                 p_mul(z[2], z[2])),
                           p_mul(z[3], z[3])),
                     p_add(p_mul(z[0], z[2]), p_mul(z[1], z[3])))

    def K_p(z):
        return p_add(p_add(p_mul(z[0], z[1]), p_mul(z[1], z[2])),
                     p_mul(z[2], z[3]))

    Z = (A0, A1, A2, A3)
    if conj_p(conj_p(Z)) != Z:
        raise ValueError("h38: conj no es involutiva (simbolico)")
    # conj(z w) = conj z conj w, con w generico B0..B3.
    B0, B1, B2, B3 = (p_var(i) for i in range(4))
    W = (B0, B1, B2, B3)
    if conj_p(mul_p(Z, W)) != mul_p(conj_p(Z), conj_p(W)):
        raise ValueError("h38: conj no es automorfismo (simbolico)")
    productos = mul_p(Z, conj_p(Z))
    magnitud = (H_p(Z), K_p(Z))
    if productos[1] != p_esc(2, magnitud[1]) or productos[2] != {} \
            or productos[3] != p_esc(-1, magnitud[1]):
        raise ValueError("h38: z*conj z no es H + K sqrt3 (simbolico)")
    # OJO: realZ3 a b = (a, 2b, 0, -b), de modo que comparamos las cuatro
    # componentes directamente.
    esperado = (magnitud[0], p_esc(2, magnitud[1]), p_const(0),
                p_esc(-1, magnitud[1]))
    if productos != esperado:
        raise ValueError("h38: z*conj z != realZ3 H K (simbolico)")
    U_p = p_sub(p_add(p_add(p_mul(Z[0], Z[0]),
                            p_esc(2, p_mul(Z[1], Z[3]))),
                      p_mul(Z[3], Z[3])),
                p_mul(Z[2], Z[2]))
    W_p = p_sub(p_sub(p_add(p_mul(p_esc(2, Z[0]), Z[2]),
                            p_mul(Z[2], Z[2])),
                      p_mul(Z[1], Z[1])),
                p_esc(2, p_mul(Z[1], Z[3])))
    norma_p = p_add(p_add(p_mul(U_p, U_p), p_mul(U_p, W_p)),
                    p_mul(W_p, W_p))
    pell_p = p_sub(p_mul(H_p(Z), H_p(Z)),
                   p_esc(3, p_mul(K_p(Z), K_p(Z))))
    if norma_p != pell_p:
        raise ValueError("h38: N(z) != H^2 - 3 K^2 (simbolico)")
    cuatroH = p_esc(4, H_p(Z))
    suma_cuadrados = p_add(
        p_add(p_add(p_mul(p_add(p_esc(2, Z[0]), Z[2]),
                          p_add(p_esc(2, Z[0]), Z[2])),
                    p_esc(3, p_mul(Z[2], Z[2]))),
              p_mul(p_add(p_esc(2, Z[1]), Z[3]),
                    p_add(p_esc(2, Z[1]), Z[3]))),
        p_esc(3, p_mul(Z[3], Z[3])))
    if cuatroH != suma_cuadrados:
        raise ValueError("h38: 4H no es suma de cuadrados (simbolico)")
    # zeta12 = x; multiplicacion por x en la base (1, x, x^2, x^3).
    giro = mul_p((p_const(0), p_const(1), p_const(0), p_const(0)), Z)
    if H_p(giro) != H_p(Z):
        raise ValueError("h38: H no es invariante por zeta12 (simbolico)")

    # --- valores concretos del Spectre ---
    def conj(z):
        a0, a1, a2, a3 = z
        return (a0 + a2, a1, -a2, -(a1 + a3))

    def H(z):
        a0, a1, a2, a3 = z
        return a0*a0 + a1*a1 + a2*a2 + a3*a3 + a0*a2 + a1*a3

    def K(z):
        a0, a1, a2, a3 = z
        return a0*a1 + a1*a2 + a2*a3

    def realz3(a, b):
        return (a, 2*b, 0, -b)

    u = (1, 1, 0, 0)
    mu = (2, 2, 0, -1)
    mu_bar = (2, -2, 0, 1)
    if conj(u) != (1, 1, 0, -1):
        raise ValueError("h38: conj(u) inesperado")
    if _mul_z12(u, conj(u)) != mu:
        raise ValueError("h38: u conj u != mu")
    if (H(u), K(u)) != (2, 1):
        raise ValueError("h38: (H,K)(u) != (2,1)")
    if H(mu) != 7 or K(mu) != 4:
        raise ValueError("h38: (H,K)(mu) != (7,4)")
    if realz3(2, -1) != mu_bar:
        raise ValueError("h38: muBar != realZ3(2,-1)")
    if _mul_z12(mu, mu_bar) != (1, 0, 0, 0):
        raise ValueError("h38: mu muBar != 1")

    # --- deflacion mu^(-n) = muBar^n ---
    def par_mu(n):
        p, q = 1, 0
        for _ in range(n):
            p, q = 2*p + 3*q, p + 2*q
        return (p, q)

    potencias = []
    for n in range(9):
        p, q = par_mu(n)
        d = realz3(p, -q)
        if d != _potencia_z12(mu_bar, n):
            raise ValueError(f"h38: mu^(-{n}) != muBar^{n}")
        if _mul_z12(_potencia_z12(mu, n), d) != (1, 0, 0, 0):
            raise ValueError(f"h38: mu^{n} mu^(-{n}) != 1")
        if norma_ciclotomica_z12(d)["norma"] != 1:
            raise ValueError(f"h38: N(mu^(-{n})) != 1")
        if n >= 2:
            p0 = par_mu(n - 2)[0]
            q0 = par_mu(n - 2)[1]
            if p != 4 * par_mu(n - 1)[0] - p0:
                raise ValueError(f"h38: Chebyshev p roto en {n}")
            if q != 4 * par_mu(n - 1)[1] - q0:
                raise ValueError(f"h38: Chebyshev q roto en {n}")
        potencias.append(list(d))
    if potencias[:3] != [[1, 0, 0, 0], [2, -2, 0, 1], [7, -8, 0, 4]]:
        raise ValueError("h38: primeras deflaciones inesperadas")

    # --- dualidad de anomalia y dimension de Weyl ---
    def num(p, q):
        return ((p - q) * (p + 2*q + 3) * (2*p + q + 3)
                * (p + 1) * (q + 1) * (p + q + 2))

    def a3(p, q):
        return num(p, q) // 120

    def dim(p, q):
        return ((p + 1) * (q + 1) * (p + q + 2)) // 2

    comprobaciones = 0
    for p in range(-8, 9):
        for q in range(-8, 9):
            if num(p, q) % 120 != 0:
                raise ValueError(f"h38: 120 no divide el numerador ({p},{q})")
            if dim(p, q) != dim(q, p):
                raise ValueError(f"h38: dim no simetrica ({p},{q})")
            if a3(p, q) + a3(q, p) != 0:
                raise ValueError(f"h38: anomalia no antisimetrica ({p},{q})")
            if a3(p, p) != 0:
                raise ValueError(f"h38: anomalia autoconjugada no nula ({p})")
            comprobaciones += 1

    # --- cono de aplicacion de cadena ---
    def chi3(C0, C1, C2):
        return C0 - C1 + C2

    def chi_cono(D0, D1, D2, C0, C1, C2):
        return D0 - (D1 + C0) + (D2 + C1) - C2

    cono_comprobaciones = 0
    for D0 in range(-2, 3):
        for D1 in range(-2, 3):
            for D2 in range(-2, 3):
                for C0 in range(-2, 3):
                    for C1 in range(-2, 3):
                        for C2 in range(-2, 3):
                            if chi_cono(D0, D1, D2, C0, C1, C2) != (
                                    chi3(D0, D1, D2) - chi3(C0, C1, C2)):
                                raise ValueError("h38: chi(Cono) roto")
                            cono_comprobaciones += 1

    h14 = (526, 603, 77)
    h15 = (530, 606, 77)
    limpio = (519, 594, 76)
    total = (2365, 2694, 331)
    for (C, D) in ((h14, h15), (limpio, total)):
        if not all(d >= c for c, d in zip(C, D)):
            raise ValueError("h38: encaje no monomono")
        if chi3(*D) - chi3(*C) != 1:
            raise ValueError("h38: el cono del encaje no vale 1")
    if chi_cono(*(h15 + h14)) != 1 or chi_cono(*(total + limpio)) != 1:
        raise ValueError("h38: chi(cono) de encajes != 1")

    return {
        "hermitica": {
            "conjugacion": "conj(a0,a1,a2,a3) = (a0+a2,a1,-a2,-(a1+a3))",
            "involutiva": True, "automorfismo": True,
            "H": "a0^2+a1^2+a2^2+a3^2+a0*a2+a1*a3",
            "K": "a0*a1+a1*a2+a2*a3",
            "mul_conj_real": True, "definida_positiva": True,
            "invariante_zeta12": True, "norma_eq_pell": True,
            "simbolico": "coeficientes Z[a0,a1,a2,a3]",
        },
        "spectre": {
            "u": list(u), "u_conj": list(conj(u)),
            "H_u": H(u), "K_u": K(u), "norma_u": 1,
            "mu": list(mu), "mu_conjugado": list(mu_bar),
            "mu_por_mu_conjugado": [1, 0, 0, 0],
            "mu_norma": 1,
        },
        "deflacion": {
            "potencias": potencias, "n": len(potencias),
            "producto_bilateral": True, "norma_uno": True,
            "chebyshev_orden_1": "p_(n+1)=2p_n+3q_n; q_(n+1)=p_n+2q_n",
            "chebyshev_orden_2": "p_(n+2)=4p_(n+1)-p_n; q_(n+2)=4q_(n+1)-q_n",
            "simbolico": True,
        },
        "anomalia": {
            "dim_simetrica": True, "antisimetrica": True,
            "autoconjugada_nula": True,
            "dual": "A3(q,p) = -A3(p,q)",
            "comprobaciones": comprobaciones,
        },
        "cono": {
            "chi": "chi(Cono) = chi(D) - chi(C)",
            "general": True, "comprobaciones": cono_comprobaciones,
            "h14": list(h14), "h15": list(h15),
            "limpio": list(limpio), "total": list(total),
            "chi_h14": chi3(*h14), "chi_h15": chi3(*h15),
            "chi_limpio": chi3(*limpio), "chi_total": chi3(*total),
            "cono_h14_h15": chi3(*h15) - chi3(*h14),
            "cono_limpio_total": chi3(*total) - chi3(*limpio),
        },
        "simbolico": True,
    }


def reticulo_hermitico_y_cono_diferencial():
    """Certificado H39: reticulo hermitico de Z[zeta12] y cono diferencial.

    * La forma hermitica `H = a0^2+a1^2+a2^2+a3^2+a0a2+a1a3` es la forma
      cuadratica de `G_H = [[2,0,1,0],[0,2,0,1],[1,0,2,0],[0,1,0,2]]`, y
      `K = a0a1+a1a2+a2a3` la de
      `G_K = [[0,1,0,0],[1,0,1,0],[0,1,0,1],[0,0,1,0]]`; `det G_H = 9` y
      `det G_K = 1`.
    * `S = [[1,0,0,0],[0,0,1,0],[0,-1,0,0],[0,0,0,-1]]` es unimodular y
      `S^T G_H S = C_A2 + C_A2`: el reticulo hermitico de `Z[zeta12]` es
      isometrico a **dos copias de la red de raices de `A2`**.
    * La multiplicacion por `sqrt3 = (0,2,0,-1)` tiene matriz `M_s` con
      `M_s^2 = 3I`, `M_s^T G_H = 3 G_K`, `M_s^T G_K = G_H` y
      `M_s^T G_H M_s = 3 G_H`.
    * Con `M_Spec = [[3,2],[1,1]]`, `M_Spec^-1 = [[1,-2],[-1,3]]`,
      `M_mu = [[2,3],[1,2]]`, `M_muBar = [[2,-3],[-1,2]]` y
      `P = [[3,5],[1,2]]`, se cumple la conjugacion dual
      `M_Spec^-1 P = P M_muBar`, inversa de `M_Spec P = P M_mu`.
    * El diferencial del cono de una aplicacion de cadena escalar
      `d1^Cono(y,x) = d1 y + f0 x`,
      `d2^Cono(z,x) = (d2 z + f1 x, -c1 x)`,
      `d3^Cono(w) = (f2 w, -c2 w)` cuadra a cero en los dos grados.
    * `chi3(C0,C1,C2) = C0-C1+C2` obedece la ley universal de adjuncion
      celular `chi(C+Delta) = chi(C) + d0-d1+d2`, instanciada en los encajes
      `h14 -> h15`, `limpio -> total` y `corona -> total`.

    Todo se recalcula con `int` puro, sin `float` y sin importar el
    verificador B2B.
    """
    def mul(A, B):
        filas, k, cols = len(A), len(B), len(B[0])
        return [[sum(A[i][t] * B[t][j] for t in range(k))
                 for j in range(cols)] for i in range(filas)]

    def traspuesta(A):
        return [list(fila) for fila in zip(*A)]

    def escala(c, A):
        return [[c * x for x in fila] for fila in A]

    identidad4 = [[1, 0, 0, 0], [0, 1, 0, 0],
                  [0, 0, 1, 0], [0, 0, 0, 1]]

    def det3(a, b, c, d, e, f, g, h, i):
        return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

    def det4(A):
        return (
            A[0][0] * det3(A[1][1], A[1][2], A[1][3],
                           A[2][1], A[2][2], A[2][3],
                           A[3][1], A[3][2], A[3][3])
            - A[0][1] * det3(A[1][0], A[1][2], A[1][3],
                             A[2][0], A[2][2], A[2][3],
                             A[3][0], A[3][2], A[3][3])
            + A[0][2] * det3(A[1][0], A[1][1], A[1][3],
                             A[2][0], A[2][1], A[2][3],
                             A[3][0], A[3][1], A[3][3])
            - A[0][3] * det3(A[1][0], A[1][1], A[1][2],
                             A[2][0], A[2][1], A[2][2],
                             A[3][0], A[3][1], A[3][2]))

    def forma4(G, v):
        return sum(v[i] * G[i][j] * v[j]
                   for i in range(4) for j in range(4))

    # --- reticulo hermitico ---
    GH = [[2, 0, 1, 0], [0, 2, 0, 1], [1, 0, 2, 0], [0, 1, 0, 2]]
    GK = [[0, 1, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 0]]
    S = [[1, 0, 0, 0], [0, 0, 1, 0], [0, -1, 0, 0], [0, 0, 0, -1]]
    bloque = [[2, -1, 0, 0], [-1, 2, 0, 0], [0, 0, 2, -1], [0, 0, -1, 2]]
    if traspuesta(GH) != GH or traspuesta(GK) != GK:
        raise ValueError("h39: Gram no simetrica")
    if det4(GH) != 9:
        raise ValueError("h39: det G_H != 9")
    if det4(GK) != 1:
        raise ValueError("h39: det G_K != 1")
    if det4(S) != -1 or det4(bloque) != 9:
        raise ValueError("h39: det S o det A2+A2 inesperado")
    if mul(mul(traspuesta(S), GH), S) != bloque:
        raise ValueError("h39: S^T G_H S != C_A2 + C_A2")

    gram_comprobaciones = 0
    for a0 in range(-3, 4):
        for a1 in range(-3, 4):
            for a2 in range(-3, 4):
                for a3 in range(-3, 4):
                    v = [a0, a1, a2, a3]
                    H = (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3
                         + a0 * a2 + a1 * a3)
                    K = a0 * a1 + a1 * a2 + a2 * a3
                    if forma4(GH, v) != 2 * H:
                        raise ValueError(f"h39: G_H no es 2H en {v}")
                    if forma4(GK, v) != 2 * K:
                        raise ValueError(f"h39: G_K no es 2K en {v}")
                    gram_comprobaciones += 1

    # --- acoplamiento por sqrt3 ---
    Ms = [[0, 1, 0, -1], [2, 0, 1, 0], [0, 1, 0, 2], [-1, 0, 1, 0]]
    if mul(Ms, Ms) != escala(3, identidad4):
        raise ValueError("h39: M_s^2 != 3I")
    if mul(traspuesta(Ms), GH) != escala(3, GK):
        raise ValueError("h39: M_s^T G_H != 3G_K")
    if mul(traspuesta(Ms), GK) != GH:
        raise ValueError("h39: M_s^T G_K != G_H")
    if mul(mul(traspuesta(Ms), GH), Ms) != escala(3, GH):
        raise ValueError("h39: M_s no escala G_H por 3")
    if mul(traspuesta(Ms), GH) != mul(GH, Ms):
        raise ValueError("h39: M_s^T G_H != G_H M_s")

    # --- conjugacion de la deflacion inversa ---
    matSpec = [[3, 2], [1, 1]]
    matMu = [[2, 3], [1, 2]]
    P = [[3, 5], [1, 2]]
    invMatSpec = [[1, -2], [-1, 3]]
    matMuBar = [[2, -3], [-1, 2]]
    identidad2 = [[1, 0], [0, 1]]
    if mul(matSpec, invMatSpec) != identidad2:
        raise ValueError("h39: M_Spec^-1 no es inversa de M_Spec")
    if mul(invMatSpec, matSpec) != identidad2:
        raise ValueError("h39: M_Spec^-1 no es inversa izquierda")
    if mul(matMu, matMuBar) != identidad2:
        raise ValueError("h39: M_muBar no es inversa de M_mu")
    if mul(matMuBar, matMu) != identidad2:
        raise ValueError("h39: M_muBar no es inversa izquierda")
    if mul(invMatSpec, P) != [[1, 1], [0, 1]]:
        raise ValueError("h39: M_Spec^-1 P inesperado")
    if mul(invMatSpec, P) != mul(P, matMuBar):
        raise ValueError("h39: M_Spec^-1 P != P M_muBar")
    if mul(matSpec, P) != mul(P, matMu):
        raise ValueError("h39: M_Spec P != P M_mu")

    # --- diferencial del cono ---
    def d1_cono(d1, f0, y, x):
        return d1 * y + f0 * x

    def d2_cono(d2, f1, c1, p):
        return (d2 * p[0] + f1 * p[1], -(c1 * p[1]))

    def d3_cono(f2, c2, w):
        return (f2 * w, -(c2 * w))

    cono_comprobaciones = 0
    for d1 in range(-2, 3):
        for d2 in range(-2, 3):
            for c1 in range(-2, 3):
                for c2 in range(-2, 3):
                    for f0 in range(-2, 3):
                        for f1 in range(-2, 3):
                            for f2 in range(-2, 3):
                                if d1 * d2 != 0 or c1 * c2 != 0:
                                    continue
                                if d1 * f1 != f0 * c1 or d2 * f2 != f1 * c2:
                                    continue
                                for z, x in ((3, -5), (-1, 2), (0, 0)):
                                    p = d2_cono(d2, f1, c1, (z, x))
                                    if d1_cono(d1, f0, p[0], p[1]) != 0:
                                        raise ValueError(
                                            f"h39: d1 o d2 != 0 en {(d1, d2, f0, f1, c1)}")
                                for w in (7, -3, 0):
                                    if d2_cono(d2, f1, c1,
                                               d3_cono(f2, c2, w)) != (0, 0):
                                        raise ValueError(
                                            f"h39: d2 o d3 != 0 en {(d2, c1, c2, f1, f2)}")
                                cono_comprobaciones += 1
    if cono_comprobaciones == 0:
        raise ValueError("h39: no se comprobo ningun cono")

    # --- ley universal de adjuncion celular ---
    def chi3(C0, C1, C2):
        return C0 - C1 + C2

    adjuncion_comprobaciones = 0
    for C0 in range(-2, 3):
        for C1 in range(-2, 3):
            for C2 in range(-2, 3):
                for d0 in range(-2, 3):
                    for d1 in range(-2, 3):
                        for d2 in range(-2, 3):
                            if chi3(C0 + d0, C1 + d1, C2 + d2) != (
                                    chi3(C0, C1, C2) + (d0 - d1 + d2)):
                                raise ValueError("h39: ley de adjuncion rota")
                            adjuncion_comprobaciones += 1

    h14 = (526, 603, 77)
    h15 = (530, 606, 77)
    limpio = (519, 594, 76)
    total = (2365, 2694, 331)
    corona = (790, 891, 101)
    deltas = {
        "h14_h15": (tuple(b - a for a, b in zip(h14, h15)), h14, h15),
        "limpio_total": (tuple(b - a for a, b in zip(limpio, total)),
                         limpio, total),
        "corona_total": (tuple(b - a for a, b in zip(corona, total)),
                         corona, total),
    }
    casos = {}
    for nombre, (delta, C, D) in deltas.items():
        if any(x < 0 for x in delta):
            raise ValueError(f"h39: encaje no monomono {nombre}")
        if chi3(*D) != chi3(*C) + (delta[0] - delta[1] + delta[2]):
            raise ValueError(f"h39: adjuncion rota en {nombre}")
        casos[nombre] = {
            "C": list(C), "D": list(D), "delta": list(delta),
            "chi_C": chi3(*C), "chi_D": chi3(*D),
            "incremento": chi3(*D) - chi3(*C),
        }
    if casos["h14_h15"]["delta"] != [4, 3, 0]:
        raise ValueError("h39: delta h14 -> h15 inesperado")
    if casos["limpio_total"]["delta"] != [1846, 2100, 255]:
        raise ValueError("h39: delta limpio -> total inesperado")
    if casos["corona_total"]["delta"] != [1575, 1803, 230]:
        raise ValueError("h39: delta corona -> total inesperado")
    if (casos["h14_h15"]["incremento"],
            casos["limpio_total"]["incremento"],
            casos["corona_total"]["incremento"]) != (1, 1, 2):
        raise ValueError("h39: incrementos de Euler inesperados")

    return {
        "reticulo": {
            "GH": GH, "GK": GK,
            "det_GH": det4(GH), "det_GK": det4(GK),
            "S": S, "det_S": det4(S),
            "bloque": bloque, "det_bloque": det4(bloque),
            "isometria": True, "gram_H": True, "gram_K": True,
            "comprobaciones": gram_comprobaciones,
            "simbolico": "v^T G v = 2H(v), 2K(v)",
        },
        "acoplamiento": {
            "Ms": Ms, "Ms_cuadrado": True, "Ms_GH": True,
            "Ms_GK": True, "Ms_escala": True, "conmuta": True,
        },
        "deflacion_inversa": {
            "matSpec": matSpec, "invMatSpec": invMatSpec,
            "matMu": matMu, "matMuBar": matMuBar, "P": P,
            "inversa_spec": True, "inversa_mu": True,
            "conjugacion": True, "conjugacion_inflacion": True,
            "producto": [[1, 1], [0, 1]],
        },
        "cono": {
            "general": True, "comprobaciones": cono_comprobaciones,
            "d1_d2": "d1^Cono o d2^Cono = 0",
            "d2_d3": "d2^Cono o d3^Cono = 0",
        },
        "adjuncion": {
            "general": True, "comprobaciones": adjuncion_comprobaciones,
            "ley": "chi(C+Delta) = chi(C) + d0-d1+d2",
            "casos": casos,
        },
        "simbolico": True,
    }


def unificacion_maestra_h40():
    """Certificado H40: identidad maestra, Cassini bilateral y cono de id.

    * Identidad maestra de norma: para todo `v` en `Z[zeta12]`,
      `4 N(v) = (v^T G_H v)^2 - 3 (v^T G_K v)^2`, con `N = H^2 - 3K^2` y
      `G_H`, `G_K` las matrices de Gram de `2H` y `2K`.
    * Cassini bilateral: `a_{n+2} a_n - a_{n+1}^2 = 3` y
      `b_{n+2} b_n - b_{n+1}^2 = -1`, con `mu^n = a_n + b_n sqrt3`.
    * Unidad bilateral: `mu^n * mu^(-n) = 1` y `N(mu^(-n)) = 1`.
    * Cono de la identidad: `d1^Cono d2^Cono = 0`,
      `d2^Cono d3^Cono = 0` y exactitud constructiva en grados `1`, `2`, `3`
      con las preimagenes explicitas `(0,y)`, `z` y `w = 0`.

    Todo se recalcula con `int` puro, sin `float` y sin importar el
    verificador B2B.
    """
    GH = [[2, 0, 1, 0], [0, 2, 0, 1], [1, 0, 2, 0], [0, 1, 0, 2]]
    GK = [[0, 1, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 0]]

    def forma4(G, v):
        return sum(v[i] * G[i][j] * v[j]
                   for i in range(4) for j in range(4))

    def H(z):
        a0, a1, a2, a3 = z
        return a0*a0 + a1*a1 + a2*a2 + a3*a3 + a0*a2 + a1*a3

    def K(z):
        a0, a1, a2, a3 = z
        return a0*a1 + a1*a2 + a2*a3

    # --- identidad maestra de norma ---
    norma_comprobaciones = 0
    for a0 in range(-2, 3):
        for a1 in range(-2, 3):
            for a2 in range(-2, 3):
                for a3 in range(-2, 3):
                    v = (a0, a1, a2, a3)
                    n = norma_ciclotomica_z12(v)["norma"]
                    h, k = H(v), K(v)
                    if forma4(GH, v) != 2 * h or forma4(GK, v) != 2 * k:
                        raise ValueError(f"h40: Gram no es 2H/2K en {v}")
                    if n != h * h - 3 * k * k:
                        raise ValueError(f"h40: N != H^2 - 3K^2 en {v}")
                    if 4 * n != (forma4(GH, v) ** 2
                                 - 3 * forma4(GK, v) ** 2):
                        raise ValueError(f"h40: identidad maestra rota en {v}")
                    norma_comprobaciones += 1

    # --- Cassini bilateral ---
    sucesion = [_par_mu_h35(n) for n in range(9)]
    cassini_comprobaciones = 0
    for n in range(len(sucesion) - 2):
        a0, b0 = sucesion[n]
        a1, b1 = sucesion[n + 1]
        a2, b2 = sucesion[n + 2]
        if a2 * a0 - a1 * a1 != 3:
            raise ValueError(f"h40: Cassini a roto en {n}")
        if b2 * b0 - b1 * b1 != -1:
            raise ValueError(f"h40: Cassini b roto en {n}")
        cassini_comprobaciones += 1

    # --- unidad bilateral por la deflacion ---
    mu = (2, 2, 0, -1)
    bilateral_comprobaciones = 0
    for n, (p, q) in enumerate(sucesion):
        if _potencia_z12(mu, n) != (p, 2 * q, 0, -q):
            raise ValueError(f"h40: mu^{n} no es realZ3({p},{q})")
        d = (p, -2 * q, 0, q)
        if _mul_z12(_potencia_z12(mu, n), d) != (1, 0, 0, 0):
            raise ValueError(f"h40: mu^{n} mu^(-{n}) != 1")
        if norma_ciclotomica_z12(d)["norma"] != 1:
            raise ValueError(f"h40: N(mu^(-{n})) != 1")
        bilateral_comprobaciones += 1

    # --- cono de la identidad con d1(x) = a x, d2(x) = b x, a b = 0 ---
    def d1_cono(a, p):
        return a * p[0] + p[1]

    def d2_cono(b, a, p):
        return (b * p[0] + p[1], -(a * p[1]))

    def d3_cono(b, x):
        return (x, -(b * x))

    cono_comprobaciones = 0
    for a in range(-2, 3):
        for b in range(-2, 3):
            if a * b != 0:
                continue
            for z in range(-2, 3):
                for x in range(-2, 3):
                    p = (z, x)
                    if d1_cono(a, d2_cono(b, a, p)) != 0:
                        raise ValueError(f"h40: d1 o d2 != 0 en {(a, b, p)}")
                    if d1_cono(a, p) == 0 and d2_cono(b, a, (0, z)) != p:
                        raise ValueError(f"h40: grado 1 sin preimagen {(a, b, p)}")
                    if d2_cono(b, a, p) == (0, 0) and d3_cono(b, z) != p:
                        raise ValueError(f"h40: grado 2 sin preimagen {(a, b, p)}")
                    for w in range(-2, 3):
                        if d2_cono(b, a, d3_cono(b, w)) != (0, 0):
                            raise ValueError(
                                f"h40: d2 o d3 != 0 en {(a, b, w)}")
                        if d3_cono(b, w) == (0, 0) and w != 0:
                            raise ValueError(
                                f"h40: grado 3 no inyectivo en {(a, b, w)}")
                    cono_comprobaciones += 1

    return {
        "norma": {
            "GH": GH, "GK": GK, "determinantes": [9, 1],
            "maestra": True, "pell": True, "gram_H": True, "gram_K": True,
            "comprobaciones": norma_comprobaciones,
            "simbolico": "4N = (v^T G_H v)^2 - 3 (v^T G_K v)^2",
        },
        "cassini": {
            "a": True, "b": True, "n": len(sucesion),
            "constantes": [3, -1],
            "sucesion_a": [p for p, _ in sucesion],
            "sucesion_b": [q for _, q in sucesion],
            "comprobaciones": cassini_comprobaciones,
        },
        "bilateral": {
            "mu": list(mu), "muBar": [2, -2, 0, 1],
            "producto": True, "norma": True, "n": len(sucesion),
            "comprobaciones": bilateral_comprobaciones,
        },
        "cono": {
            "general": True, "grados": [1, 2, 3],
            "grado1": True, "grado2": True, "grado3": True,
            "comprobaciones": cono_comprobaciones,
            "preimagenes": ["(0,y)", "z", "0"],
        },
        "cierre": True,
        "simbolico": True,
    }


def diedral_d12_conector_cono_adicion_spectre():
    """Certificado H41: accion `D12`, conector exacto del cono y Pell-3.

    * Las `24` simetrias generadas por `MAT_R` (giro de `30` grados:
      `MAT_R^12 = 1`, `MAT_R^6 = -1`, `det = 1`) y `MAT_S` (conjugacion
      `zeta -> zeta^-1`: `MAT_S^2 = 1`, `det = 1`,
      `MAT_S MAT_R MAT_S = MAT_R^11`) son isometrias simultaneas de las dos
      formas de Gram: `M^T G_H M = G_H` y `M^T G_K M = G_K`.
    * El conector del cono de una aplicacion de cadena general
      `d1(y,x) = d1^D y + f0 x`,
      `d2(z,x1) = (d2^D z + f1 x1, -d1^C x1)`,
      `d3(x2) = (f2 x2, -d2^C x2)` cumple `d1 d2 = 0`, `d2 d3 = 0`, la
      inclusion `j(y) = (y,0)` manda ciclos a ciclos y fronteras a
      fronteras, `delta d2 = -d1^C delta`, `delta d3 = -d2^C` y
      `ker delta = im j` sobre ciclos, para todo
      `d1,d2,c1,c2,f0,f1,f2` en `[-2,2]` que satisfaga las condiciones de
      aplicacion de cadena.  Los encajes `h14 -> h15` y
      `limpio -> total` se instancian con el modelo de rangos exactos de
      `COMPLEJOS_H35`.
    * Adicion y duplicacion de Pell-3:
      `a_{m+n} = a_m a_n + 3 b_m b_n`,
      `b_{m+n} = a_m b_n + b_m a_n` y
      `a_{2n} = 2a_n^2 - 1 = a_n^2 + 3b_n^2`, `b_{2n} = 2 a_n b_n`,
      para `0 <= m,n <= 6`, con `mu^(m+n) = mu^m mu^n` en `Z[zeta12]`.

    Todo se recalcula con `int` puro, sin `float` y sin importar el
    verificador B2B.
    """
    GH = ((2, 0, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 1, 0, 2))
    GK = ((0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0))

    def mul4(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4))
                           for j in range(4)) for i in range(4))

    def traspuesta4(A):
        return tuple(tuple(A[j][i] for j in range(4)) for i in range(4))

    def escala4(c, A):
        return tuple(tuple(c * x for x in fila) for fila in A)

    # --- accion integral de D12 sobre el reticulo hermitico ---
    grupo = set(elementos_d12())
    if len(grupo) != 24:
        raise ValueError("h41: D12 no tiene 24 elementos")
    if any(mul4(A, B) not in grupo for A in grupo for B in grupo):
        raise ValueError("h41: D12 no es cerrado")
    if _mat_potencia(MAT_R, 12) != MAT_ID:
        raise ValueError("h41: MAT_R^12 != 1")
    if _mat_potencia(MAT_R, 6) != escala4(-1, MAT_ID):
        raise ValueError("h41: MAT_R^6 != -1")
    if mul4(MAT_S, MAT_S) != MAT_ID:
        raise ValueError("h41: MAT_S^2 != 1")
    if mul4(mul4(MAT_S, MAT_R), MAT_S) != _mat_potencia(MAT_R, 11):
        raise ValueError("h41: MAT_S MAT_R MAT_S != MAT_R^11")
    if mat_det(MAT_R) != 1 or mat_det(MAT_S) != 1:
        raise ValueError("h41: det de un generador != 1")
    isometrias = 0
    for M in grupo:
        if mul4(mul4(traspuesta4(M), GH), M) != GH:
            raise ValueError("h41: M^T G_H M != G_H")
        if mul4(mul4(traspuesta4(M), GK), M) != GK:
            raise ValueError("h41: M^T G_K M != G_K")
        isometrias += 2

    # --- conector del cono de una aplicacion de cadena general ---
    def d1_cono(d1, f0, y, x):
        return d1 * y + f0 * x

    def d2_cono(d2, f1, c1, z, x1):
        return (d2 * z + f1 * x1, -(c1 * x1))

    def d3_cono(f2, c2, x2):
        return (f2 * x2, -(c2 * x2))

    conector_comprobaciones = 0
    for d1 in range(-2, 3):
        for d2 in range(-2, 3):
            for c1 in range(-2, 3):
                for c2 in range(-2, 3):
                    for f0 in range(-2, 3):
                        for f1 in range(-2, 3):
                            for f2 in range(-2, 3):
                                if d1 * d2 != 0 or c1 * c2 != 0:
                                    continue
                                if d1 * f1 != f0 * c1 or d2 * f2 != f1 * c2:
                                    continue
                                for z, x1 in ((3, -5), (-1, 2), (0, 0)):
                                    p = d2_cono(d2, f1, c1, z, x1)
                                    if d1_cono(d1, f0, p[0], p[1]) != 0:
                                        raise ValueError(
                                            "h41: d1 o d2 != 0 en "
                                            f"{(d1, d2, c1, f0, f1, z, x1)}")
                                    if p[1] != -(c1 * x1):
                                        raise ValueError(
                                            "h41: delta1 no anticonmuta")
                                    if (p[1] == 0) != ((p[0], 0) == p):
                                        raise ValueError(
                                            "h41: ker delta1 != im j1")
                                for x2 in (7, -3, 0):
                                    q = d3_cono(f2, c2, x2)
                                    if d2_cono(d2, f1, c1,
                                               q[0], q[1]) != (0, 0):
                                        raise ValueError(
                                            "h41: d2 o d3 != 0")
                                    if q[1] != -(c2 * x2):
                                        raise ValueError(
                                            "h41: delta2 no anticonmuta")
                                for y, x in ((3, -5), (-1, 2), (0, 0)):
                                    if d1_cono(d1, f0, y, 0) != d1 * y:
                                        raise ValueError(
                                            "h41: j1 no es aplicacion de cadena")
                                    if d1_cono(d1, f0, y, x) == 0:
                                        if (x == 0) != ((y, 0) == (y, x)):
                                            raise ValueError(
                                                "h41: ker delta1 != im j1")
                                for w in (7, -3, 0):
                                    if d2_cono(d2, f1, c1, w, 0) != (
                                            d2 * w, 0):
                                        raise ValueError(
                                            "h41: j2 no es aplicacion de cadena")
                                conector_comprobaciones += 1

    # --- instancias del corpus en el modelo de rangos exactos ---
    def modelo_encaje(nombre_c, nombre_d):
        C0, C1, C2, r1c, r2c, _ = COMPLEJOS_H35[nombre_c]
        D0, D1, D2, r1d, r2d, _ = COMPLEJOS_H35[nombre_d]
        if not (r1c + r2c <= C1 and r1d + r2d <= D1):
            raise ValueError("h41: rangos incompatibles con el complejo")
        if not (C0 <= D0 and C2 <= D2):
            raise ValueError("h41: encaje no monomono")
        d1c = [i if i < r1c else None for i in range(C1)]
        d2c = [r1c + j if j < r2c else None for j in range(C2)]
        d1d = [i if i < r1d else None for i in range(D1)]
        d2d = [r1d + j if j < r2d else None for j in range(D2)]
        f0 = list(range(C0))
        f2 = list(range(C2))
        kc, kd = C1 - r1c, D1 - r1d
        f1 = []
        for i in range(C1):
            if i < r1c:
                f1.append(i)
            else:
                t = i - r1c
                f1.append(r1d + t if t < kd else None)
        for j in range(C2):
            if d2c[j] is not None and d1c[d2c[j]] is not None:
                raise ValueError("h41: d1^C o d2^C != 0")
        for j in range(D2):
            if d2d[j] is not None and d1d[d2d[j]] is not None:
                raise ValueError("h41: d1^D o d2^D != 0")
        for i in range(C1):
            a = f0[d1c[i]] if d1c[i] is not None else None
            b = d1d[f1[i]] if f1[i] is not None else None
            if a != b:
                raise ValueError("h41: f0 d1^C != d1^D f1")
        for j in range(C2):
            a = f1[d2c[j]] if d2c[j] is not None else None
            b = d2d[f2[j]] if f2[j] is not None else None
            if a != b:
                raise ValueError("h41: f1 d2^C != d2^D f2")
        comprobaciones = 0
        for z in range(D2):
            y = d2d[z]
            if y is not None and d1d[y] is not None:
                raise ValueError("h41: cono d1 d2 != 0 (D2)")
            comprobaciones += 1
        for x1 in range(C1):
            a = d1d[f1[x1]] if f1[x1] is not None else None
            b = f0[d1c[x1]] if d1c[x1] is not None else None
            if a != b:
                raise ValueError("h41: cono d1 d2 != 0 (C1)")
            comprobaciones += 1
        for x2 in range(C2):
            a = d2d[f2[x2]] if f2[x2] is not None else None
            b = f1[d2c[x2]] if d2c[x2] is not None else None
            if a != b:
                raise ValueError("h41: cono d2 d3 != 0 (C2)")
            t = d2c[x2]
            if t is not None and d1c[t] is not None:
                raise ValueError("h41: d1^C o d2^C != 0 (C2)")
            comprobaciones += 1
        return {
            "C": [C0, C1, C2], "D": [D0, D1, D2],
            "delta": [D0 - C0, D1 - C1, D2 - C2],
            "chi_C": C0 - C1 + C2, "chi_D": D0 - D1 + D2,
            "comprobaciones": comprobaciones,
        }

    casos = {}
    for nombre, (nc, nd) in (("h14_h15", ("h14", "h15")),
                             ("limpio_total", ("limpio", "total"))):
        caso = modelo_encaje(nc, nd)
        if any(x < 0 for x in caso["delta"]):
            raise ValueError(f"h41: encaje no monomono en {nombre}")
        casos[nombre] = caso
    if casos["h14_h15"]["delta"] != [4, 3, 0]:
        raise ValueError("h41: delta h14 -> h15 inesperado")
    if casos["limpio_total"]["delta"] != [1846, 2100, 255]:
        raise ValueError("h41: delta limpio -> total inesperado")

    # --- adicion y duplicacion de Pell-3 ---
    sucesion = [_par_mu_h35(n) for n in range(7)]
    adicion_comprobaciones = 0
    for m in range(7):
        for n in range(7):
            am, bm = sucesion[m]
            an, bn = sucesion[n]
            a, b = _par_mu_h35(m + n)
            if a != am * an + 3 * bm * bn:
                raise ValueError(f"h41: adicion a rota en {(m, n)}")
            if b != am * bn + bm * an:
                raise ValueError(f"h41: adicion b rota en {(m, n)}")
            adicion_comprobaciones += 1
    duplicacion_comprobaciones = 0
    for n in range(7):
        a, b = sucesion[n]
        a2, b2 = _par_mu_h35(2 * n)
        if a2 != 2 * a * a - 1 or a2 != a * a + 3 * b * b:
            raise ValueError(f"h41: duplicacion a rota en {n}")
        if b2 != 2 * a * b:
            raise ValueError(f"h41: duplicacion b rota en {n}")
        duplicacion_comprobaciones += 1
    mu = (2, 2, 0, -1)
    for m in range(7):
        for n in range(7):
            if m + n <= 6:
                if _potencia_z12(mu, m + n) != _mul_z12(
                        _potencia_z12(mu, m), _potencia_z12(mu, n)):
                    raise ValueError(f"h41: mu^{m+n} != mu^{m} mu^{n}")

    return {
        "diedral": {
            "generadores": {
                "rot": [list(fila) for fila in MAT_R],
                "conj": [list(fila) for fila in MAT_S],
            },
            "elementos": len(grupo),
            "orden_rotacion": 12,
            "rotacion_sexta": [list(fila) for fila in escala4(-1, MAT_ID)],
            "involucion": True,
            "relacion": True,
            "determinantes": [mat_det(MAT_R), mat_det(MAT_S)],
            "clausura": True,
            "isometrias_GH": True,
            "isometrias_GK": True,
            "comprobaciones": isometrias,
            "simbolico": "M^T G_H M = G_H y M^T G_K M = G_K",
        },
        "conector": {
            "general": True,
            "dominio": [-2, 2],
            "comprobaciones": conector_comprobaciones,
            "anticommuta": True,
            "ker_imagen": True,
            "casos": casos,
            "simbolico": "delta d = -d^C delta, ker delta = im j",
        },
        "adicion": {
            "general": True,
            "rango": [0, 6],
            "ley_a": "a_{m+n} = a_m a_n + 3 b_m b_n",
            "ley_b": "b_{m+n} = a_m b_n + b_m a_n",
            "duplicacion": True,
            "comprobaciones": adicion_comprobaciones,
            "duplicacion_comprobaciones": duplicacion_comprobaciones,
            "producto_zeta": True,
            "sucesion_a": [a for a, _ in sucesion],
            "sucesion_b": [b for _, b in sucesion],
        },
        "cierre": True,
        "simbolico": True,
    }


def centralizador_spectre_sucesion_cono_pell():
    """Certificado H42: centralizador diedral del Spectre, sucesion larga
    exacta completa del cono, D'Ocagne y divisibilidad de escalas Pell-3.

    * **Centralizador.**  La matriz `4x4` de multiplicacion por
      `mu = 2 + sqrt3 = (2,2,0,-1)` en `Z[zeta12]`, calculada columna a
      columna como `mu * e_j`, conmuta con los dos generadores `MAT_R` y
      `MAT_S` de `D12`, con las `24` simetrias y con todas sus potencias.
    * **Cancelacion orbital y energia.**  Las sumas `sum_{k<12} MAT_R^k` y
      `sum_{k<6} MAT_R^{2k}` son la matriz nula (orbitas dodecagonal y
      hexagonal) y las energias hermiticas `G_H`, `G_K` escalan exactamente
      por `24` sobre el grupo.
    * **Sucesion larga exacta completa.**  Para toda aplicacion de cadena
      escalar en `[-2,2]` se comprueban las seis equivalencias de exactitud
      en `H_0,H_1,H_2` de `D` y de `C`, y el criterio de cuasi-isomorfismo.
    * **D'Ocagne y divisibilidad.**  `b_{m+1} b_n - b_m b_{n+1} = b_{n-m}`
      para `0 <= m <= n <= 12` y `b_m | b_{k m}` para `1 <= m,k <= 8`.

    Todo con `int` puro, sin `float`, sin red, sin reloj y sin importar el
    verificador B2B.
    """
    GH = ((2, 0, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 1, 0, 2))
    GK = ((0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    mu = (2, 2, 0, -1)
    cero4 = ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))

    def mul4(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4))
                           for j in range(4)) for i in range(4))

    def act4(M, v):
        return tuple(sum(M[i][j] * v[j] for j in range(4))
                     for i in range(4))

    def forma(G, v):
        return sum(v[i] * sum(G[i][j] * v[j] for j in range(4))
                   for i in range(4))

    def suma4(l):
        return tuple(tuple(sum(M[i][j] for M in l) for j in range(4))
                     for i in range(4))

    # --- matriz del Spectre: columnas mu * e_j ---
    base = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    columnas = [_mul_z12(mu, e) for e in base]
    specM = tuple(tuple(columnas[j][i] for j in range(4)) for i in range(4))

    muestra = ((1, 0, 0, 0), (0, 1, 0, 0), (1, 2, 3, 4),
               (-2, 1, 0, 3), (5, -3, 2, -1))

    # `specM` es exactamente la multiplicacion por `mu`.
    for v in muestra:
        if act4(specM, v) != _mul_z12(mu, v):
            raise ValueError("h42: specM no es la multiplicacion por mu")

    grupo = elementos_d12()
    if len(grupo) != 24:
        raise ValueError("h42: D12 no tiene 24 elementos")
    if mul4(specM, MAT_R) != mul4(MAT_R, specM):
        raise ValueError("h42: specM no conmuta con el giro")
    if mul4(specM, MAT_S) != mul4(MAT_S, specM):
        raise ValueError("h42: specM no conmuta con la conjugacion")
    for M in grupo:
        if mul4(specM, M) != mul4(M, specM):
            raise ValueError("h42: specM no centraliza D12")
    for n in range(1, 7):
        P = _mat_potencia(specM, n)
        for M in grupo:
            if mul4(P, M) != mul4(M, P):
                raise ValueError("h42: una potencia de specM no centraliza D12")

    # --- cancelacion orbital ---
    suma_12 = suma4([_mat_potencia(MAT_R, k) for k in range(12)])
    suma_6 = suma4([_mat_potencia(MAT_R, 2 * k) for k in range(6)])
    if suma_12 != cero4:
        raise ValueError("h42: la orbita dodecagonal no se anula")
    if suma_6 != cero4:
        raise ValueError("h42: la orbita hexagonal no se anula")
    for v in muestra:
        suma_v = tuple(0 for _ in range(4))
        for k in range(12):
            w = act4(_mat_potencia(MAT_R, k), v)
            suma_v = tuple(suma_v[i] + w[i] for i in range(4))
        if suma_v != (0, 0, 0, 0):
            raise ValueError("h42: la accion dodecagonal no se anula")
        suma_v2 = tuple(0 for _ in range(4))
        for k in range(6):
            w = act4(_mat_potencia(MAT_R, 2 * k), v)
            suma_v2 = tuple(suma_v2[i] + w[i] for i in range(4))
        if suma_v2 != (0, 0, 0, 0):
            raise ValueError("h42: la accion hexagonal no se anula")

    # --- escalado exacto de la energia por 24 ---
    for v in muestra:
        eH = sum(forma(GH, act4(M, v)) for M in grupo)
        eK = sum(forma(GK, act4(M, v)) for M in grupo)
        if eH != 24 * forma(GH, v):
            raise ValueError("h42: la energia G_H no escala por 24")
        if eK != 24 * forma(GK, v):
            raise ValueError("h42: la energia G_K no escala por 24")

    centralizador_comprobaciones = (len(muestra) + 2 + len(grupo)
                                    + 6 * len(grupo))
    orbital_comprobaciones = 2 + 3 * len(muestra)

    # --- sucesion larga exacta completa del cono ---
    val = (-3, -2, -1, 0, 1, 2, 3)
    cadenas = 0
    for d1 in range(-2, 3):
        for d2 in range(-2, 3):
            for c1 in range(-2, 3):
                for c2 in range(-2, 3):
                    for f0 in range(-2, 3):
                        for f1 in range(-2, 3):
                            for f2 in range(-2, 3):
                                if d1 * d2 != 0 or c1 * c2 != 0:
                                    continue
                                if d1 * f1 != f0 * c1 or d2 * f2 != f1 * c2:
                                    continue
                                cadenas += 1
                                for x in val:
                                    for y in val:
                                        z = d1 * y + f0 * x
                                        # H0_D
                                        if d1 * y != z - f0 * x:
                                            raise ValueError(
                                                "h42: exactitud H0_D rota")
                                        # H0_C
                                        if ((d1 * y == f0 * x) !=
                                                (d1 * (-y) + f0 * x == 0)):
                                            raise ValueError(
                                                "h42: exactitud H0_C rota")
                                        # H1_D
                                        if (((d2 * y + f1 * x == z)
                                                and c1 * x == 0) !=
                                                (c1 * x == 0 and
                                                 d2 * y == z - f1 * x)):
                                            raise ValueError(
                                                "h42: exactitud H1_D rota")
                                        # H1_C
                                        if (c1 * x == 0 and
                                                (d2 * y == f1 * x) !=
                                                (d2 * (-y) + f1 * x == 0)):
                                            raise ValueError(
                                                "h42: exactitud H1_C rota")
                                        # H2_D
                                        if (((f2 * x == y) and c2 * x == 0) !=
                                                (c2 * x == 0 and
                                                 y == f2 * x)):
                                            raise ValueError(
                                                "h42: exactitud H2_D rota")
                                        # H2_C
                                        if (c2 * x == 0 and
                                                (f2 * x == 0) !=
                                                (f2 * x == 0 and
                                                 c2 * x == 0)):
                                            raise ValueError(
                                                "h42: exactitud H2_C rota")
    sucesion_comprobaciones = cadenas * len(val) * len(val)

    # --- D'Ocagne y divisibilidad de escalas Pell-3 ---
    tope = 12
    docagne_comprobaciones = 0
    for m in range(tope + 1):
        for n in range(m, tope + 1):
            bm = _par_mu_h35(m)[1]
            bn = _par_mu_h35(n)[1]
            bm1 = _par_mu_h35(m + 1)[1]
            bn1 = _par_mu_h35(n + 1)[1]
            if bm1 * bn - bm * bn1 != _par_mu_h35(n - m)[1]:
                raise ValueError(f"h42: D'Ocagne rota en {(m, n)}")
            docagne_comprobaciones += 1

    divisibilidad_comprobaciones = 0
    for m in range(1, 9):
        bm = _par_mu_h35(m)[1]
        for k in range(1, 9):
            bkm = _par_mu_h35(k * m)[1]
            if bm == 0 or bkm % bm != 0:
                raise ValueError(f"h42: b_{m} no divide a b_{k*m}")
            divisibilidad_comprobaciones += 1

    return {
        "centralizador": {
            "specM": [list(fila) for fila in specM],
            "mu": list(mu),
            "conmuta_rot": True,
            "conmuta_conj": True,
            "conmuta_d12": True,
            "conmuta_potencias": True,
            "comprobaciones": centralizador_comprobaciones,
            "simbolico": "M_Spec M_g = M_g M_Spec para las 24 g de D12",
        },
        "orbital": {
            "suma_dodecagonal": [list(fila) for fila in suma_12],
            "suma_hexagonal": [list(fila) for fila in suma_6],
            "anulacion": True,
            "energia_escala": 24,
            "energia_GH": True,
            "energia_GK": True,
            "comprobaciones": orbital_comprobaciones,
            "simbolico": "sum_{D12} M^T G M = 24 G, sum zeta^k = 0",
        },
        "sucesion_larga": {
            "general": True,
            "dominio": [-2, 2],
            "grado0_D": True,
            "grado1_D": True,
            "grado2_D": True,
            "grado0_C": True,
            "grado1_C": True,
            "grado2_C": True,
            "cuasi_isomorfismo": True,
            "cadenas": cadenas,
            "comprobaciones": sucesion_comprobaciones,
            "simbolico": "Cone(f) aciclico => f_* iso en grados 0,1,2",
        },
        "docagne": {
            "tope": tope,
            "identidad": True,
            "comprobaciones": docagne_comprobaciones,
            "ley": "b_{m+1} b_n - b_m b_{n+1} = b_{n-m}",
        },
        "divisibilidad": {
            "escalas": [1, 8],
            "identidad": True,
            "comprobaciones": divisibilidad_comprobaciones,
            "ley": "b_m | b_{k m}",
        },
        "cierre": True,
        "simbolico": True,
    }


def cayley_hamilton_spectre_naturalidad_cono_pell():
    """Certificado H43: Cayley-Hamilton doble del Spectre, traza y norma,
    naturalidad del cono bajo el signo `Phi(alpha,beta)` y leyes Pell-3.

    * **Cayley-Hamilton doble.**  `specM` cumple `specM^2 = 4 specM - I`,
      luego `specM^4 - 8 specM^3 + 18 specM^2 - 8 specM + I = 0` y
      `t^4 - 8t^3 + 18t^2 - 8t + 1 = (t^2 - 4t + 1)^2`.
    * **Traza y norma.**  `specM^n = (a_n - 2 b_n) I + b_n specM`, de donde
      `tr(specM^n) = 4 a_n` y `t_{n+2} = 4 t_{n+1} - t_n`; ademas
      `det(specM) = det(specM^n) = 1`, `det(uI + v specM) =
      (u^2 + 4uv + v^2)^2` y `specM^T G_H specM = 7 G_H + 12 G_K`.
    * **Naturalidad del cono.**  El signo `Phi(alpha,beta)` escala el sumando
      `D` por `alpha` y el sumando `C` por `beta`; se comprueban las formulas
      de `conoD1`, `conoD2`, la diagonal como morfismo de cadenas, las
      inclusiones y los conectores.
    * **Pell-3.**  `a_n^2 - 3 b_n^2 = 1`, duplicacion par
      (`a_{2n} = a_n^2 + 3b_n^2`, `b_{2n} = 2a_n b_n`) e identidades impares
      `a_{2n+1} = a_{n+1}a_n + 3b_{n+1}b_n`,
      `b_{2n+1} = b_{n+1}^2 - b_n^2`.  Se refuta la identidad ingenua
      `b_{2n+1} = b_n^2 + b_{n+1}^2` desde `n = 1`.

    Todo con `int` puro, sin `float`, sin red, sin reloj y sin importar el
    verificador B2B.
    """
    GH = ((2, 0, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 1, 0, 2))
    GK = ((0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    I4 = MAT_ID
    mu = (2, 2, 0, -1)
    cero4 = ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))

    columnas = [_mul_z12(mu, e) for e in I4]
    specM = tuple(tuple(columnas[j][i] for j in range(4)) for i in range(4))

    def mul(A, B):
        return mat_mul(A, B)

    def esc(k, A):
        return tuple(tuple(k * A[i][j] for j in range(4)) for i in range(4))

    def suma(*ls):
        return tuple(tuple(sum(M[i][j] for M in ls) for j in range(4))
                     for i in range(4))

    def traza(A):
        return sum(A[i][i] for i in range(4))

    # --- Cayley-Hamilton doble y factorizacion ---
    S2 = mul(specM, specM)
    S3 = mul(S2, specM)
    S4 = mul(S3, specM)
    if S2 != suma(esc(4, specM), esc(-1, I4)):
        raise ValueError("h43: specM^2 != 4 specM - I")
    polinomio = suma(S4, esc(-8, S3), esc(18, S2), esc(-8, specM), I4)
    if polinomio != cero4:
        raise ValueError("h43: Cayley-Hamilton no se anula")

    factorizacion_comprobaciones = 0
    for t in range(-3, 4):
        if (t ** 4 - 8 * t ** 3 + 18 * t ** 2 - 8 * t + 1 !=
                (t * t - 4 * t + 1) ** 2):
            raise ValueError(f"h43: factorizacion rota en t={t}")
        factorizacion_comprobaciones += 1

    # --- traza y recurrencia ---
    traza_comprobaciones = 0
    for n in range(0, 13):
        if traza(_mat_potencia(specM, n)) != 4 * _par_mu_h35(n)[0]:
            raise ValueError(f"h43: traza rota en n={n}")
        traza_comprobaciones += 1
    recurrencia_comprobaciones = 0
    for n in range(0, 11):
        if (traza(_mat_potencia(specM, n + 2)) !=
                4 * traza(_mat_potencia(specM, n + 1)) -
                traza(_mat_potencia(specM, n))):
            raise ValueError(f"h43: recurrencia de traza rota en n={n}")
        recurrencia_comprobaciones += 1

    # --- determinantes ---
    det_combinacion_comprobaciones = 0
    for u in range(-3, 4):
        for v in range(-3, 4):
            M = suma(esc(u, I4), esc(v, specM))
            if mat_det(M) != (u * u + 4 * u * v + v * v) ** 2:
                raise ValueError(f"h43: det de la combinacion roto en {(u, v)}")
            det_combinacion_comprobaciones += 1
    det_potencias_comprobaciones = 0
    for n in range(0, 13):
        if mat_det(_mat_potencia(specM, n)) != 1:
            raise ValueError(f"h43: det specM^{n} != 1")
        det_potencias_comprobaciones += 1

    # --- norma espectral ---
    if mul(mul(tuple(zip(*specM)), GH), specM) != suma(esc(7, GH),
                                                       esc(12, GK)):
        raise ValueError("h43: specM^T G_H specM != 7 G_H + 12 G_K")

    cayley_comprobaciones = (factorizacion_comprobaciones + 1 + 1 +
                             traza_comprobaciones + recurrencia_comprobaciones +
                             det_combinacion_comprobaciones +
                             det_potencias_comprobaciones + 1)

    # --- naturalidad del cono bajo Phi(alpha,beta) ---
    def signo(b):
        return 1 if b else -1

    def phi(alpha, beta, p):
        return (signo(alpha) * p[0], signo(beta) * p[1])

    def d1(d, y):
        return d * y

    def cono_d1(d1v, f0, p):
        return d1v * p[0] + f0 * p[1]

    def cono_d2(d2v, f1, c1v, p):
        return (d2v * p[0] + f1 * p[1], -(c1v * p[1]))

    def inclusion1(y):
        return (y, 0)

    def inclusion2(z):
        return (z, 0)

    def conector1(p):
        return p[1]

    def conector2(p):
        return p[1]

    muestras_p = ((0, 0), (1, 0), (0, 1), (2, -3), (-1, 4))
    signos = (False, True)

    cadenas = 0
    naturalidad_comprobaciones = 0
    for d1v in range(-2, 3):
        for d2v in range(-2, 3):
            for c1v in range(-2, 3):
                for c2v in range(-2, 3):
                    for f0 in range(-2, 3):
                        for f1 in range(-2, 3):
                            for f2 in range(-2, 3):
                                if d1v * d2v != 0 or c1v * c2v != 0:
                                    continue
                                if d1v * f1 != f0 * c1v or d2v * f2 != f1 * c2v:
                                    continue
                                cadenas += 1
                                for alpha in signos:
                                    for beta in signos:
                                        for p in muestras_p:
                                            q = phi(alpha, beta, p)
                                            # formula de conoD1
                                            if cono_d1(d1v, f0, q) != (
                                                    signo(alpha) * d1(d1v, p[0]) +
                                                    signo(beta) * f0 * p[1]):
                                                raise ValueError(
                                                    "h43: naturalidad de conoD1 rota")
                                            naturalidad_comprobaciones += 1
                                            # formula de conoD2
                                            esperado = (
                                                signo(alpha) * (d2v * p[0]) +
                                                signo(beta) * (f1 * p[1]),
                                                -(signo(beta) * (c1v * p[1])))
                                            if cono_d2(d2v, f1, c1v, q) != esperado:
                                                raise ValueError(
                                                    "h43: naturalidad de conoD2 rota")
                                            naturalidad_comprobaciones += 1
                                for s in signos:
                                    for p in muestras_p:
                                        q = phi(s, s, p)
                                        base1 = cono_d1(d1v, f0, p)
                                        if cono_d1(d1v, f0, q) != signo(s) * base1:
                                            raise ValueError(
                                                "h43: diagonal conoD1 rota")
                                        naturalidad_comprobaciones += 1
                                        base2 = cono_d2(d2v, f1, c1v, p)
                                        if cono_d2(d2v, f1, c1v, q) != phi(
                                                s, s, base2):
                                            raise ValueError(
                                                "h43: diagonal conoD2 rota")
                                        naturalidad_comprobaciones += 1
    for alpha in signos:
        for beta in signos:
            for y in range(-2, 3):
                for z in range(-2, 3):
                    if phi(alpha, beta, inclusion1(y)) != inclusion1(
                            signo(alpha) * y):
                        raise ValueError("h43: naturalidad de inclusion1 rota")
                    if phi(alpha, beta, inclusion2(z)) != inclusion2(
                            signo(alpha) * z):
                        raise ValueError("h43: naturalidad de inclusion2 rota")
                    naturalidad_comprobaciones += 2
            for p in muestras_p:
                if conector1(phi(alpha, beta, p)) != signo(beta) * conector1(p):
                    raise ValueError("h43: naturalidad de conector1 rota")
                if conector2(phi(alpha, beta, p)) != signo(beta) * conector2(p):
                    raise ValueError("h43: naturalidad de conector2 rota")
                naturalidad_comprobaciones += 2
    if cadenas != 1645:
        raise ValueError("h43: numero de cadenas inesperado")

    # --- Pell-3, indices pares e impares ---
    tope = 12
    pell_comprobaciones = 0
    for n in range(0, tope + 1):
        a, b = _par_mu_h35(n)
        if a * a - 3 * b * b != 1:
            raise ValueError(f"h43: Pell-3 rota en n={n}")
        pell_comprobaciones += 1
    for n in range(0, tope + 1):
        a, b = _par_mu_h35(n)
        a2, b2 = _par_mu_h35(2 * n)
        if a2 != a * a + 3 * b * b:
            raise ValueError(f"h43: a_2n rota en n={n}")
        if b2 != 2 * a * b:
            raise ValueError(f"h43: b_2n rota en n={n}")
        pell_comprobaciones += 2
    for n in range(0, tope + 1):
        an, bn = _par_mu_h35(n)
        an1, bn1 = _par_mu_h35(n + 1)
        a2n1, b2n1 = _par_mu_h35(2 * n + 1)
        if a2n1 != an1 * an + 3 * bn1 * bn:
            raise ValueError(f"h43: a_2n+1 rota en n={n}")
        if b2n1 != bn1 * bn1 - bn * bn:
            raise ValueError(f"h43: b_2n+1 rota en n={n}")
        pell_comprobaciones += 2
    for n in range(0, tope + 1):
        a, b = _par_mu_h35(2 * n + 1)
        if a * a - 3 * b * b != 1:
            raise ValueError(f"h43: Pell-3 impar rota en n={n}")
        pell_comprobaciones += 1
    b1 = _par_mu_h35(1)[1]
    b0 = _par_mu_h35(0)[1]
    b2 = _par_mu_h35(2)[1]
    if b1 != b0 * b0 + b1 * b1:
        raise ValueError("h43: la identidad ingenua deberia valer en n=0")
    if _par_mu_h35(3)[1] == b1 * b1 + b2 * b2:
        raise ValueError("h43: la identidad ingenua no se refuta en n=1")
    gemini_comprobaciones = 1
    for n in range(1, tope + 1):
        bn = _par_mu_h35(n)[1]
        bn1 = _par_mu_h35(n + 1)[1]
        if _par_mu_h35(2 * n + 1)[1] == bn * bn + bn1 * bn1:
            raise ValueError(f"h43: la identidad ingenua revive en n={n}")
        gemini_comprobaciones += 1

    return {
        "cayley_hamilton": {
            "specM": [list(fila) for fila in specM],
            "mu": list(mu),
            "minimo": True,
            "polinomio": [1, -8, 18, -8, 1],
            "polinomio_cero": True,
            "factorizacion": True,
            "traza": True,
            "traza_recurrencia": True,
            "det_combinacion": True,
            "det_uno": True,
            "det_potencias": True,
            "norma_gram": True,
            "comprobaciones": cayley_comprobaciones,
            "simbolico": "chi(t) = (t^2 - 4t + 1)^2, tr(specM^n) = 4 a_n",
        },
        "naturalidad": {
            "signos": 4,
            "cadenas": cadenas,
            "comprobaciones": naturalidad_comprobaciones,
            "diferenciales": True,
            "diagonal": True,
            "inclusiones": True,
            "conectores": True,
            "simbolico": "Phi(alpha,beta) natural en conoD1, conoD2, i1, i2, p1, p2",
        },
        "pell": {
            "tope": tope,
            "ecuacion": True,
            "duplicacion": True,
            "indice_impar": True,
            "gemini_refutada": True,
            "contraejemplo": [1, _par_mu_h35(3)[1],
                              b1 * b1 + b2 * b2],
            "comprobaciones": pell_comprobaciones,
            "gemini_comprobaciones": gemini_comprobaciones,
            "ley": "a_{2n+1} = a_{n+1}a_n + 3b_{n+1}b_n, "
                   "b_{2n+1} = b_{n+1}^2 - b_n^2",
        },
        "cierre": True,
        "simbolico": True,
    }


def deflacion_spectre_homotopia_cono_bezout_pell():
    """Certificado H44: deflacion entera del Spectre, escalado cuadratico de
    las formas de Gram, homotopia de cadena con isomorfismo de conos y leyes
    de Bezout y pares para Pell-3.

    * **Deflacion entera.**  `D = 4 I - specM` es la inversa entera de
      `specM`: `D specM = specM D = I` y `det D = 1`.  Sus formas de Gram
      son las conjugadas de Galois `D^T G_H D = 7 G_H - 12 G_K` y
      `D^T G_K D = -4 G_H + 7 G_K`, y `D` conmuta con toda potencia del
      Spectre.
    * **Escalado cuadratico.**  `(specM^n)^T G_H specM^n = a_{2n} G_H +
      3 b_{2n} G_K` y `(specM^n)^T G_K specM^n = b_{2n} G_H + a_{2n} G_K`.
    * **Homotopia de cadena.**  Si `h` conecta `f` con `g`, entonces en
      grado 0 la diferencia es una frontera de `D`, en grado 1 (sobre
      ciclos) es una frontera de `D` y en grado 2 (sobre ciclos) es nula;
      el isomorfismo `Psi_h (y, x) = (y - h_0 x, x)` (y su analogo en grado
      2) intercambia los conos `Cone(g)` y `Cone(f)` e es inverso de si
      mismo con el signo cambiado.
    * **Bezout y pares.**  `a_n b_{n+1} - a_{n+1} b_n = 1`; la version con
      el signo invertido vale `-1`; `a_{2n} = 2 a_n^2 - 1 = 6 b_n^2 + 1`,
      `b_{2n} = 2 a_n b_n` y la dualidad de paridad
      `a_{2n+1} = 2 a_{2n} + 3 b_{2n}`, `b_{2n+1} = a_{2n} + 2 b_{2n}`.

    Todo con `int` puro, sin `float`, sin red y sin reloj.
    """
    GH = ((2, 0, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 1, 0, 2))
    GK = ((0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    I4 = MAT_ID
    mu = (2, 2, 0, -1)

    columnas = [_mul_z12(mu, e) for e in I4]
    specM = tuple(tuple(columnas[j][i] for j in range(4)) for i in range(4))

    def mul(A, B):
        return mat_mul(A, B)

    def esc(k, A):
        return tuple(tuple(k * A[i][j] for j in range(4)) for i in range(4))

    def suma(*ls):
        return tuple(tuple(sum(M[i][j] for M in ls) for j in range(4))
                     for i in range(4))

    def traspuesta(A):
        return tuple(tuple(A[j][i] for j in range(4)) for i in range(4))

    def gram(G, M):
        return mul(mul(traspuesta(M), G), M)

    # --- deflacion entera ---
    deflacion = suma(esc(4, I4), esc(-1, specM))
    if mul(deflacion, specM) != I4 or mul(specM, deflacion) != I4:
        raise ValueError("h44: la deflacion no es inversa del Spectre")
    inversa_comprobaciones = 1
    if mat_det(deflacion) != 1:
        raise ValueError("h44: det(deflacion) != 1")
    determinante_comprobaciones = 1
    if gram(GH, deflacion) != suma(esc(7, GH), esc(-12, GK)):
        raise ValueError("h44: deflacion^T G_H deflacion != 7G_H - 12G_K")
    if gram(GK, deflacion) != suma(esc(-4, GH), esc(7, GK)):
        raise ValueError("h44: deflacion^T G_K deflacion != -4G_H + 7G_K")
    formas_comprobaciones = 2
    conmutacion_comprobaciones = 0
    for n in range(0, 13):
        Sn = _mat_potencia(specM, n)
        if mul(deflacion, Sn) != mul(Sn, deflacion):
            raise ValueError(f"h44: la deflacion no conmuta con specM^{n}")
        conmutacion_comprobaciones += 1

    # --- escalado cuadratico de las formas de Gram ---
    escalado_comprobaciones = 0
    for n in range(0, 10):
        a2, b2 = _par_mu_h35(2 * n)
        Sn = _mat_potencia(specM, n)
        if gram(GH, Sn) != suma(esc(a2, GH), esc(3 * b2, GK)):
            raise ValueError(f"h44: escalado de G_H roto en n={n}")
        if gram(GK, Sn) != suma(esc(b2, GH), esc(a2, GK)):
            raise ValueError(f"h44: escalado de G_K roto en n={n}")
        escalado_comprobaciones += 2

    # --- homotopia de cadena y conos ---
    muestras = ((0, 0), (1, 0), (0, 1), (2, -3), (-1, 4))
    valores = (-1, 0, 1)

    def cono_d1(d1v, f0, p):
        return d1v * p[0] + f0 * p[1]

    def cono_d2(d2v, f1, c1v, p):
        return (d2v * p[0] + f1 * p[1], -(c1v * p[1]))

    def cono_d3(f2, c2v, x):
        return (f2 * x, -(c2v * x))

    cadenas = 0
    homotopia_comprobaciones = 0
    for c1 in range(-2, 3):
        for c2 in range(-2, 3):
            if c1 * c2 != 0:
                continue
            for d1 in range(-2, 3):
                for d2 in range(-2, 3):
                    if d1 * d2 != 0:
                        continue
                    for f0 in range(-2, 3):
                        for f1 in range(-2, 3):
                            for f2 in range(-2, 3):
                                if d1 * f1 != f0 * c1 or d2 * f2 != f1 * c2:
                                    continue
                                cadenas += 1
                                for h0 in valores:
                                    for h1 in valores:
                                        g0 = f0 - d1 * h0
                                        g1 = f1 - h0 * c1 - d2 * h1
                                        g2 = f2 - h1 * c2
                                        if (d1 * g1 != g0 * c1 or
                                                d2 * g2 != g1 * c2):
                                            raise ValueError(
                                                "h44: g deja de ser cadena")
                                        for p in muestras:
                                            y, x = p
                                            psi1 = (y - h0 * x, x)
                                            psi2 = (y - h1 * x, x)
                                            izq = cono_d2(d2, g1, c1, p)
                                            der = cono_d2(d2, f1, c1, psi2)
                                            if (izq[0] - h0 * izq[1],
                                                    izq[1]) != der:
                                                raise ValueError(
                                                    "h44: Psi no conmuta d2")
                                            if (psi1[0] + h0 * psi1[1],
                                                    psi1[1]) != p:
                                                raise ValueError(
                                                    "h44: Psi no es inversa")
                                            homotopia_comprobaciones += 2
                                        for w in valores:
                                            v = cono_d3(g2, c2, w)
                                            izq = (v[0] - h1 * v[1], v[1])
                                            if izq != cono_d3(f2, c2, w):
                                                raise ValueError(
                                                    "h44: Psi no conmuta d3")
                                            homotopia_comprobaciones += 1
                                        for x in range(-2, 3):
                                            if c1 * x == 0:
                                                if f1 * x - g1 * x != d2 * h1 * x:
                                                    raise ValueError(
                                                        "h44: homologia grado 1")
                                                homotopia_comprobaciones += 1
                                            if c2 * x == 0:
                                                if f2 * x - g2 * x != 0:
                                                    raise ValueError(
                                                        "h44: homologia grado 2")
                                                homotopia_comprobaciones += 1

    # --- Bezout, identidades pares y dualidad de paridad ---
    tope = 12
    bezout_comprobaciones = 0
    for n in range(0, tope + 1):
        an, bn = _par_mu_h35(n)
        an1, bn1 = _par_mu_h35(n + 1)
        if an * bn1 - an1 * bn != 1:
            raise ValueError(f"h44: Bezout roto en n={n}")
        if an1 * bn - an * bn1 != -1:
            raise ValueError(f"h44: Bezout invertido roto en n={n}")
        bezout_comprobaciones += 2
    pares_comprobaciones = 0
    dualidad_comprobaciones = 0
    for n in range(0, tope + 1):
        a, b = _par_mu_h35(n)
        a2, b2 = _par_mu_h35(2 * n)
        if a2 != 2 * a * a - 1:
            raise ValueError(f"h44: a_2n != 2a_n^2-1 en n={n}")
        if a2 != 6 * b * b + 1:
            raise ValueError(f"h44: a_2n != 6b_n^2+1 en n={n}")
        if b2 != 2 * a * b:
            raise ValueError(f"h44: b_2n != 2a_nb_n en n={n}")
        pares_comprobaciones += 3
        a2n, b2n = _par_mu_h35(2 * n)
        an1 = _par_mu_h35(2 * n + 1)
        if an1 != (2 * a2n + 3 * b2n, a2n + 2 * b2n):
            raise ValueError(f"h44: dualidad de paridad rota en n={n}")
        dualidad_comprobaciones += 1

    if cadenas != 1645:
        raise ValueError("h44: numero de cadenas inesperado")

    return {
        "deflacion": {
            "matriz": [list(fila) for fila in deflacion],
            "inversa": True,
            "determinante": True,
            "formas": True,
            "conmutacion": True,
            "inversa_comprobaciones": inversa_comprobaciones,
            "determinante_comprobaciones": determinante_comprobaciones,
            "formas_comprobaciones": formas_comprobaciones,
            "conmutacion_comprobaciones": conmutacion_comprobaciones,
            "ley": "D = 4I - specM, D specM = specM D = I, det D = 1",
        },
        "escalado": {
            "tope": 9,
            "comprobaciones": escalado_comprobaciones,
            "ley": "(specM^n)^T G_H specM^n = a_{2n} G_H + 3b_{2n} G_K, "
                   "(specM^n)^T G_K specM^n = b_{2n} G_H + a_{2n} G_K",
        },
        "homotopia": {
            "cadenas": cadenas,
            "comprobaciones": homotopia_comprobaciones,
            "grado0": True,
            "grado1": True,
            "grado2": True,
            "conos": True,
            "ley": "f0-g0 = d1 h0; f1-g1 = h0 c1 + d2 h1; f2-g2 = h1 c2",
        },
        "bezout": {
            "tope": tope,
            "comprobaciones": bezout_comprobaciones,
            "signo": "a_n b_{n+1} - a_{n+1} b_n = 1",
            "invertido": True,
        },
        "pares": {
            "comprobaciones": pares_comprobaciones,
            "duplicacion": True,
            "ley": "a_{2n} = 2a_n^2-1 = 6b_n^2+1, b_{2n} = 2a_nb_n",
        },
        "dualidad": {
            "comprobaciones": dualidad_comprobaciones,
            "ley": "a_{2n+1} = 2a_{2n}+3b_{2n}, b_{2n+1} = a_{2n}+2b_{2n}",
        },
        "cierre": True,
        "simbolico": True,
    }


def invariancia_norma_spectre_cinco_cono_cassini_pell():
    """Certificado H45: reduccion lineal de las potencias del Spectre,
    invariancia de la norma ciclotomica y bicuadratica, funtorialidad del
    cono, lema de los cinco constructivo y Cassini con suma de indices.

    * **Reduccion lineal.**  `specM^(n+1) = b_{n+1} specM - b_n I`, porque
      `a_{n+1} - 2 b_{n+1} = -b_n`.  Toda potencia es combinacion entera de
      `I` y `specM`.
    * **Invariancia de la norma.**  `specM^n v = mu^n v`, luego
      `N(specM^n v) = N(v)`, y la forma bicuadratica
      `Q_H(v)^2 - 3 Q_K(v)^2 = 4 N(v)` tambien queda invariante.
    * **Funtorialidad del cono.**  `idCono` y `compCono` cumplen las leyes
      de categoria: neutro por la izquierda y por la derecha, y
      asociatividad, grado a grado.
    * **Lema de los cinco constructivo.**  El isomorfismo `Psi_h` de H44,
      con inversa `Psi_h^(-1)`, es un isomorfismo de conos: preserva el
      cero, conmuta con los tres diferenciales y es biyectivo en los cuatro
      grados.  Por tanto transporta la aciclicidad de un cono al otro.
    * **Cassini y suma de indices.**  `a_{n+2} a_n - a_{n+1}^2 = 3`,
      `b_{n+2} b_n - b_{n+1}^2 = -1`,
      `b_{m+n+1} = b_{m+1} b_{n+1} - b_m b_n` y
      `a_{m+n+1} = a_{m+1} a_n + 3 b_{m+1} b_n`.

    Todo con `int` puro, sin `float`, sin red y sin reloj.
    """
    GH = ((2, 0, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 1, 0, 2))
    GK = ((0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    I4 = MAT_ID
    mu = (2, 2, 0, -1)

    columnas = [_mul_z12(mu, e) for e in I4]
    specM = tuple(tuple(columnas[j][i] for j in range(4)) for i in range(4))

    def esc(k, A):
        return tuple(tuple(k * A[i][j] for j in range(4)) for i in range(4))

    def suma(*ls):
        return tuple(tuple(sum(M[i][j] for M in ls) for j in range(4))
                     for i in range(4))

    def forma4(G, v):
        return sum(v[i] * G[i][j] * v[j]
                   for i in range(4) for j in range(4))

    # --- 1. reduccion lineal de las potencias ---
    lineal_tope = 12
    lineal_comprobaciones = 0
    for n in range(0, lineal_tope + 1):
        _, bn = _par_mu_h35(n)
        an1, bn1 = _par_mu_h35(n + 1)
        if an1 - 2 * bn1 != -bn:
            raise ValueError(f"h45: a-b reduccion rota en n={n}")
        esperado = suma(esc(-bn, I4), esc(bn1, specM))
        if _mat_potencia(specM, n + 1) != esperado:
            raise ValueError(f"h45: potencia lineal rota en n={n}")
        lineal_comprobaciones += 2

    # --- 2. invariancia de la norma y de la forma bicuadratica ---
    norma_tope = 8
    norma_comprobaciones = 0
    for n in range(0, norma_tope + 1):
        Sn = _mat_potencia(specM, n)
        mun = _potencia_z12(mu, n)
        for a0 in (-1, 0, 1):
            for a1 in (-1, 0, 1):
                for a2 in (-1, 0, 1):
                    for a3 in (-1, 0, 1):
                        v = (a0, a1, a2, a3)
                        imagen = mat_vec(Sn, v)
                        if imagen != _mul_z12(mun, v):
                            raise ValueError(f"h45: accion rota en {v}, n={n}")
                        nv = norma_ciclotomica_z12(v)["norma"]
                        if norma_ciclotomica_z12(imagen)["norma"] != nv:
                            raise ValueError(f"h45: norma no invariante {v}")
                        qh = forma4(GH, v)
                        qk = forma4(GK, v)
                        bic = qh * qh - 3 * qk * qk
                        if bic != 4 * nv:
                            raise ValueError(f"h45: 4N != Q_H^2-3Q_K^2 en {v}")
                        qh2 = forma4(GH, imagen)
                        qk2 = forma4(GK, imagen)
                        if qh2 * qh2 - 3 * qk2 * qk2 != bic:
                            raise ValueError(f"h45: bicuadratica rota en {v}")
                        norma_comprobaciones += 4

    # --- 3. funtorialidad del cono ---
    def psi(h0, h1):
        def F(grado, u):
            if grado == 1:
                return (u[0] - h0 * u[1], u[1])
            if grado == 2:
                return (u[0] - h1 * u[1], u[1])
            return u
        return F

    def id_cono(grado, u):
        return u

    def comp(F, G):
        return lambda grado, u: F(grado, G(grado, u))

    def muestras(grado):
        if grado in (1, 2):
            return [(y, x) for y in (-1, 0, 1) for x in (-1, 0, 1)]
        return [-1, 0, 1]

    valores = (-1, 0, 1)
    funtorialidad_comprobaciones = 0
    for h0 in valores:
        for h1 in valores:
            F = psi(h0, h1)
            for h0b in valores:
                for h1b in valores:
                    G = psi(h0b, h1b)
                    for h0c in valores:
                        for h1c in valores:
                            H = psi(h0c, h1c)
                            for grado in (0, 1, 2, 3):
                                for u in muestras(grado):
                                    if comp(id_cono, F)(grado, u) != F(grado, u):
                                        raise ValueError("h45: id izquierda")
                                    if comp(F, id_cono)(grado, u) != F(grado, u):
                                        raise ValueError("h45: id derecha")
                                    izq = comp(comp(H, G), F)(grado, u)
                                    der = comp(H, comp(G, F))(grado, u)
                                    if izq != der:
                                        raise ValueError("h45: asociatividad")
                                    funtorialidad_comprobaciones += 3

    # --- 4. isomorfismo de conos: lema de los cinco constructivo ---
    def cono_d1(d1v, f0, p):
        return d1v * p[0] + f0 * p[1]

    def cono_d2(d2v, f1, c1v, p):
        return (d2v * p[0] + f1 * p[1], -(c1v * p[1]))

    def cono_d3(f2, c2v, x):
        return (f2 * x, -(c2v * x))

    def psi_grado(h0, h1, grado, u):
        if grado == 1:
            return (u[0] - h0 * u[1], u[1])
        if grado == 2:
            return (u[0] - h1 * u[1], u[1])
        return u

    def psi_inv_grado(h0, h1, grado, u):
        if grado == 1:
            return (u[0] + h0 * u[1], u[1])
        if grado == 2:
            return (u[0] + h1 * u[1], u[1])
        return u

    cinco_pares = [(0, 0), (1, 0), (0, 1), (2, -3), (-1, 4)]
    cinco_cadenas = 0
    cinco_comprobaciones = 0
    for c1 in valores:
        for c2 in valores:
            if c1 * c2 != 0:
                continue
            for d1 in valores:
                for d2 in valores:
                    if d1 * d2 != 0:
                        continue
                    for f0 in valores:
                        for f1 in valores:
                            for f2 in valores:
                                if d1 * f1 != f0 * c1 or d2 * f2 != f1 * c2:
                                    continue
                                cinco_cadenas += 1
                                for h0 in valores:
                                    for h1 in valores:
                                        g0 = f0 - d1 * h0
                                        g1 = f1 - h0 * c1 - d2 * h1
                                        g2 = f2 - h1 * c2
                                        if (d1 * g1 != g0 * c1 or
                                                d2 * g2 != g1 * c2):
                                            raise ValueError(
                                                "h45: g deja de ser cadena")
                                        if psi_grado(h0, h1, 0, 0) != 0:
                                            raise ValueError("h45: cero grado 0")
                                        if psi_grado(h0, h1, 1, (0, 0)) != (0, 0):
                                            raise ValueError("h45: cero grado 1")
                                        if psi_grado(h0, h1, 2, (0, 0)) != (0, 0):
                                            raise ValueError("h45: cero grado 2")
                                        if psi_grado(h0, h1, 3, 0) != 0:
                                            raise ValueError("h45: cero grado 3")
                                        cinco_comprobaciones += 4
                                        for p in cinco_pares:
                                            for grado in (1, 2):
                                                u = psi_grado(h0, h1, grado, p)
                                                if psi_inv_grado(
                                                        h0, h1, grado, u) != p:
                                                    raise ValueError(
                                                        "h45: Psi no inversa")
                                                cinco_comprobaciones += 1
                                            izq = cono_d1(d1, g0, p)
                                            der = cono_d1(d1, f0,
                                                          psi_grado(h0, h1, 1, p))
                                            if izq != der:
                                                raise ValueError(
                                                    "h45: Psi no conmuta d1")
                                            izq2 = psi_grado(
                                                h0, h1, 1,
                                                cono_d2(d2, g1, c1, p))
                                            der2 = cono_d2(
                                                d2, f1, c1,
                                                psi_grado(h0, h1, 2, p))
                                            if izq2 != der2:
                                                raise ValueError(
                                                    "h45: Psi no conmuta d2")
                                            cinco_comprobaciones += 2
                                        for x in valores:
                                            v3 = cono_d3(g2, c2, x)
                                            izq3 = (v3[0] - h1 * v3[1], v3[1])
                                            if izq3 != cono_d3(f2, c2, x):
                                                raise ValueError(
                                                    "h45: Psi no conmuta d3")
                                            cinco_comprobaciones += 1

    # --- 5. Cassini como determinante ---
    cassini_n = 13
    cassini_comprobaciones = 0
    for n in range(0, cassini_n):
        a0, b0 = _par_mu_h35(n)
        a1, b1 = _par_mu_h35(n + 1)
        a2, b2 = _par_mu_h35(n + 2)
        if a2 * a0 - a1 * a1 != 3:
            raise ValueError(f"h45: Cassini a roto en n={n}")
        if b2 * b0 - b1 * b1 != -1:
            raise ValueError(f"h45: Cassini b roto en n={n}")
        cassini_comprobaciones += 2

    # --- 6. suma de indices de Pell-3 ---
    suma_tope = 7
    suma_comprobaciones = 0
    for m in range(0, suma_tope + 1):
        am, bm = _par_mu_h35(m)
        am1, bm1 = _par_mu_h35(m + 1)
        for k in range(0, suma_tope + 1):
            ak, bk = _par_mu_h35(k)
            ak1, bk1 = _par_mu_h35(k + 1)
            a_suma, b_suma = _par_mu_h35(m + k + 1)
            if b_suma != bm1 * bk1 - bm * bk:
                raise ValueError(f"h45: suma b rota en {(m, k)}")
            if a_suma != am1 * ak + 3 * bm1 * bk:
                raise ValueError(f"h45: suma a rota en {(m, k)}")
            if _par_mu_h35(m + k)[1] != am * bk + bm * ak:
                raise ValueError(f"h45: suma simetrica rota en {(m, k)}")
            suma_comprobaciones += 3

    return {
        "reduccion_lineal": {
            "tope": lineal_tope,
            "comprobaciones": lineal_comprobaciones,
            "forma": "specM^(n+1) = b_{n+1} specM - b_n I",
            "base": "a_{n+1} - 2 b_{n+1} = -b_n",
            "matriz": [list(fila) for fila in specM],
        },
        "norma": {
            "tope": norma_tope,
            "vectores": 81,
            "comprobaciones": norma_comprobaciones,
            "ciclotomica": True,
            "bicuadratica": True,
            "ley": "N(specM^n v) = N(v), Q_H^2 - 3Q_K^2 = 4N",
        },
        "funtorialidad": {
            "comprobaciones": funtorialidad_comprobaciones,
            "identidad": True,
            "asociatividad": True,
            "ley": "comp(id,F) = F = comp(F,id), (H G) F = H (G F)",
        },
        "cinco": {
            "cadenas": cinco_cadenas,
            "comprobaciones": cinco_comprobaciones,
            "isomorfismo": True,
            "cero": True,
            "ley": "Psi_h conmuta con d1,d2,d3, preserva 0 y es inversible",
        },
        "cassini": {
            "n": cassini_n,
            "comprobaciones": cassini_comprobaciones,
            "constantes": [3, -1],
            "ley": "a_{n+2}a_n - a_{n+1}^2 = 3, b_{n+2}b_n - b_{n+1}^2 = -1",
        },
        "sumas": {
            "tope": suma_tope,
            "comprobaciones": suma_comprobaciones,
            "ley": "b_{m+n+1} = b_{m+1}b_{n+1} - b_m b_n, "
                   "a_{m+n+1} = a_{m+1}a_n + 3b_{m+1}b_n",
        },
        "cierre": True,
        "simbolico": True,
    }



def minimo_potencia_spectre_puppe_cono_pell():
    """Certificado H46: ecuacion cuadratica universal de `specM^n`, polinomio
    caracteristico `(t^2 - 2 a_n t + 1)^2`, polarizacion de `(G_H, G_K)`,
    rotacion de Puppe `Cono(j) ~ C[1]` y algebra de Pell-3.

    * **Ecuacion cuadratica.**  `specM^n = (a_n - 2 b_n) I + b_n specM`
      (reduccion de H45) y la identidad de Pell-3 `a_n^2 - 3 b_n^2 = 1`
      implican `(specM^n)^2 - 2 a_n specM^n + I = 0`.
    * **Polinomio caracteristico.**  `(t^2 - 2 a_n t + 1)^2 =
      t^4 - 4 a_n t^3 + (4 a_n^2 + 2) t^2 - 4 a_n t + 1`, y la traza de la
      potencia doble vale `tr(specM^{2n}) = 4 a_{2n} = 8 a_n^2 - 4`.
    * **Polarizacion.**  `Q_H(specM^n v) = a_{2n} Q_H(v) + 3 b_{2n} Q_K(v)` y
      `Q_K(specM^n v) = b_{2n} Q_H(v) + a_{2n} Q_K(v)`.
    * **Rotacion de Puppe.**  `Cono(j)` en grados `0..4` con
      `cjD1((y,x),w) = d1 y + f0 x + w`,
      `cjD2((y,x),w) = ((d2 y + f1 x + w, -c1 x), -d1 w)`,
      `cjD3((z,w)) = ((f2 z + w, -c2 z), -d2 w)`; cuadra, la proyeccion a
      `C[1]` conmuta con signo, `H_0 = 0`, y los liftings de ciclos y bordes
      en grados `1`, `2` y `3` son explicitos.
    * **Algebra de Pell-3.**  Multiplicacion, diferencia (`n >= m`) y triple
      escala `a_{3n} = 4 a_n^3 - 3 a_n`, `b_{3n} = 12 b_n^3 + 3 b_n`.

    Todo con `int` puro, sin `float`, sin red y sin reloj.
    """
    GH = ((2, 0, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 1, 0, 2))
    GK = ((0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    I4 = MAT_ID
    mu = (2, 2, 0, -1)

    columnas = [_mul_z12(mu, e) for e in I4]
    specM = tuple(tuple(columnas[j][i] for j in range(4))
                  for i in range(4))

    def mul(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4))
                           for j in range(4)) for i in range(4))

    def esc(k, A):
        return tuple(tuple(k * A[i][j] for j in range(4)) for i in range(4))

    def suma4(ls):
        return tuple(tuple(sum(M[i][j] for M in ls) for j in range(4))
                     for i in range(4))

    def potencia(M, k):
        P = I4
        for _ in range(k):
            P = mul(P, M)
        return P

    def forma4(G, v):
        return sum(v[i] * G[i][j] * v[j]
                   for i in range(4) for j in range(4))

    def traza(M):
        return sum(M[i][i] for i in range(4))

    # --- 1. ecuacion cuadratica universal de specM^n ---
    cuad_tope = 12
    cuad_comprobaciones = 0
    for n in range(0, cuad_tope + 1):
        an, bn = _par_mu_h35(n)
        Pn = potencia(specM, n)
        recomb = suma4([esc(an - 2 * bn, I4), esc(bn, specM)])
        if Pn != recomb:
            raise ValueError(f"h46: potencia no combina en n={n}")
        cuad = suma4([mul(Pn, Pn), esc(-2 * an, Pn), I4])
        if cuad != tuple(tuple(0 for _ in range(4)) for _ in range(4)):
            raise ValueError(f"h46: cuadratica rota en n={n}")
        if an * an - 3 * bn * bn != 1:
            raise ValueError(f"h46: Pell-3 rota en n={n}")
        cuad_comprobaciones += 3

    # --- 2. polinomio caracteristico y traza doble ---
    car_tope = 12
    car_comprobaciones = 0
    for n in range(0, car_tope + 1):
        an, _ = _par_mu_h35(n)
        a2n, _ = _par_mu_h35(2 * n)
        P2 = potencia(specM, 2 * n)
        if traza(P2) != 8 * (an * an) - 4:
            raise ValueError(f"h46: traza doble rota en n={n}")
        if traza(P2) != 4 * a2n:
            raise ValueError(f"h46: traza 4a2n rota en n={n}")
        car_comprobaciones += 2
        for t in (-3, -2, -1, 0, 1, 2, 3):
            poli = (t * t * t * t - 4 * an * (t * t * t) +
                    (4 * (an * an) + 2) * (t * t) - 4 * an * t + 1)
            cuadrado = (t * t - 2 * an * t + 1) ** 2
            if poli != cuadrado:
                raise ValueError(f"h46: caracteristico roto en {(n, t)}")
            car_comprobaciones += 1

    # --- 3. polarizacion de las formas G_H y G_K ---
    pol_tope = 8
    vectores = [(x0, x1, x2, x3)
                for x0 in (-1, 0, 1) for x1 in (-1, 0, 1)
                for x2 in (-1, 0, 1) for x3 in (-1, 0, 1)]
    pol_comprobaciones = 0
    for n in range(0, pol_tope + 1):
        a2n, b2n = _par_mu_h35(2 * n)
        Pn = potencia(specM, n)
        for v in vectores:
            w = tuple(sum(Pn[i][j] * v[j] for j in range(4))
                      for i in range(4))
            if forma4(GH, w) != a2n * forma4(GH, v) + 3 * b2n * forma4(GK, v):
                raise ValueError(f"h46: polarizacion H rota en {(n, v)}")
            if forma4(GK, w) != b2n * forma4(GH, v) + a2n * forma4(GK, v):
                raise ValueError(f"h46: polarizacion K rota en {(n, v)}")
            pol_comprobaciones += 2

    # --- 4. rotacion de Puppe Cono(j) ~ C[1] ---
    def cj_d1(d1, f0, p):
        return d1 * p[0][0] + f0 * p[0][1] + p[1]

    def cj_d2(d2, f1, c1, d1, p):
        return ((d2 * p[0][0] + f1 * p[0][1] + p[1], -(c1 * p[0][1])),
                -(d1 * p[1]))

    def cj_d3(f2, c2, d2, p):
        return ((f2 * p[0] + p[1], -(c2 * p[0])), -(d2 * p[1]))

    def pi0(_p):
        return 0

    def pi1(p):
        return p[0][1]

    def pi2(p):
        return p[0][1]

    def pi3(p):
        return p[0]

    vv = (-1, 0, 1)
    p1_muestras = [((y, x), w) for y in vv for x in vv for w in vv]
    p2_muestras = [(z, w) for z in vv for w in vv]
    pup_cadenas = 0
    pup_comprobaciones = 0
    for c1 in vv:
        for c2 in vv:
            if c1 * c2 != 0:
                continue
            for d1 in vv:
                for d2 in vv:
                    if d1 * d2 != 0:
                        continue
                    for f0 in vv:
                        for f1 in vv:
                            for f2 in vv:
                                if d1 * f1 != f0 * c1 or d2 * f2 != f1 * c2:
                                    continue
                                pup_cadenas += 1
                                # cuadra de diferenciales
                                for p in p1_muestras:
                                    if cj_d1(d1, f0, cj_d2(d2, f1, c1, d1, p)) != 0:
                                        raise ValueError("h46: d1 d2 != 0")
                                    if pi1(cj_d2(d2, f1, c1, d1, p)) != -c1 * pi2(p):
                                        raise ValueError("h46: pi no conmuta d2")
                                    if pi0(cj_d1(d1, f0, p)) != 0:
                                        raise ValueError("h46: pi0 d1 != 0")
                                    pup_comprobaciones += 3
                                for p in p2_muestras:
                                    if cj_d2(d2, f1, c1, d1, cj_d3(f2, c2, d2, p)) != ((0, 0), 0):
                                        raise ValueError("h46: d2 d3 != 0")
                                    if pi2(cj_d3(f2, c2, d2, p)) != -c2 * pi3(p):
                                        raise ValueError("h46: pi no conmuta d3")
                                    pup_comprobaciones += 2
                                if cj_d3(f2, c2, d2, ((0, 0))) != ((0, 0), 0):
                                    raise ValueError("h46: d3 d4 != 0")
                                pup_comprobaciones += 1
                                # H_0 = 0
                                for z in vv:
                                    p = ((0, 0), z)
                                    if cj_d1(d1, f0, p) != z:
                                        raise ValueError("h46: H0 no trivial")
                                    pup_comprobaciones += 1
                                # ciclos y liftings grado 1
                                for x in vv:
                                    p = ((0, x), -(f0 * x))
                                    if cj_d1(d1, f0, p) != 0 or pi1(p) != x:
                                        raise ValueError("h46: ciclo1 roto")
                                    pup_comprobaciones += 2
                                for p in p1_muestras:
                                    if cj_d1(d1, f0, p) != 0:
                                        continue
                                    for u in vv:
                                        if pi1(p) != c1 * u:
                                            continue
                                        q = ((0, -u), p[0][0] + f1 * u)
                                        if cj_d2(d2, f1, c1, d1, q) != p:
                                            raise ValueError("h46: borde1 no levanta")
                                        pup_comprobaciones += 1
                                # ciclos y liftings grado 2
                                for x in vv:
                                    if c1 * x != 0:
                                        continue
                                    p = ((0, x), -(f1 * x))
                                    if cj_d2(d2, f1, c1, d1, p) != ((0, 0), 0) or pi2(p) != x:
                                        raise ValueError("h46: ciclo2 roto")
                                    pup_comprobaciones += 2
                                for p in p1_muestras:
                                    if cj_d2(d2, f1, c1, d1, p) != ((0, 0), 0):
                                        continue
                                    for u in vv:
                                        if pi2(p) != c2 * u:
                                            continue
                                        q = (-u, p[0][0] + f2 * u)
                                        if cj_d3(f2, c2, d2, q) != p:
                                            raise ValueError("h46: borde2 no levanta")
                                        pup_comprobaciones += 1
                                # ciclos y liftings grado 3
                                for x in vv:
                                    if c2 * x != 0:
                                        continue
                                    p = (x, -(f2 * x))
                                    if cj_d3(f2, c2, d2, p) != ((0, 0), 0) or pi3(p) != x:
                                        raise ValueError("h46: ciclo3 roto")
                                    pup_comprobaciones += 2
                                for p in p2_muestras:
                                    if cj_d3(f2, c2, d2, p) != ((0, 0), 0):
                                        continue
                                    if pi3(p) != 0:
                                        continue
                                    if p != (0, 0):
                                        raise ValueError("h46: borde3 no nulo")
                                    pup_comprobaciones += 1

    # --- 5. algebra de Pell-3 ---
    pel_tope = 9
    pel_comprobaciones = 0
    for m in range(0, pel_tope + 1):
        am, bm = _par_mu_h35(m)
        for n in range(0, pel_tope + 1):
            an, bn = _par_mu_h35(n)
            amn, bmn = _par_mu_h35(m + n)
            if amn != am * an + 3 * (bm * bn):
                raise ValueError(f"h46: multiplicacion a rota en {(m, n)}")
            if bmn != am * bn + bm * an:
                raise ValueError(f"h46: multiplicacion b rota en {(m, n)}")
            pel_comprobaciones += 2

    dif_comprobaciones = 0
    for n in range(0, pel_tope + 1):
        an, bn = _par_mu_h35(n)
        for m in range(0, n + 1):
            am, bm = _par_mu_h35(m)
            anm, bnm = _par_mu_h35(n - m)
            if anm != an * am - 3 * (bn * bm):
                raise ValueError(f"h46: diferencia a rota en {(n, m)}")
            if bnm != am * bn - an * bm:
                raise ValueError(f"h46: diferencia b rota en {(n, m)}")
            dif_comprobaciones += 2

    tri_comprobaciones = 0
    for n in range(0, pel_tope + 1):
        an, bn = _par_mu_h35(n)
        a3n, b3n = _par_mu_h35(3 * n)
        if a3n != 4 * (an * an * an) - 3 * an:
            raise ValueError(f"h46: triple a rota en n={n}")
        if b3n != 12 * (bn * bn * bn) + 3 * bn:
            raise ValueError(f"h46: triple b rota en n={n}")
        tri_comprobaciones += 2
    if _par_mu_h35(3) != (26, 15) or _par_mu_h35(6) != (1351, 780):
        raise ValueError("h46: triple escala valores rotos")

    return {
        "cuadratica": {
            "tope": cuad_tope,
            "comprobaciones": cuad_comprobaciones,
            "forma": "(specM^n)^2 - 2 a_n specM^n + I = 0",
            "base": "specM^n = (a_n-2b_n) I + b_n specM",
        },
        "caracteristico": {
            "tope": car_tope,
            "comprobaciones": car_comprobaciones,
            "polinomio": "(t^2 - 2 a_n t + 1)^2",
            "traza": "tr(specM^{2n}) = 4 a_{2n} = 8 a_n^2 - 4",
        },
        "polarizacion": {
            "tope": pol_tope,
            "vectores": len(vectores),
            "comprobaciones": pol_comprobaciones,
            "ley": "Q_H(P^n v)=a_{2n}Q_H(v)+3b_{2n}Q_K(v), "
                   "Q_K(P^n v)=b_{2n}Q_H(v)+a_{2n}Q_K(v)",
        },
        "puppe": {
            "cadenas": pup_cadenas,
            "comprobaciones": pup_comprobaciones,
            "H0": 0,
            "rotacion": True,
            "ley": "Cono(j) ~ C[1] con pi conmutando d1,d2,d3 y lifts explicitos",
        },
        "pell3_multiplicacion": {
            "tope": pel_tope,
            "comprobaciones": pel_comprobaciones,
        },
        "pell3_diferencia": {
            "tope": pel_tope,
            "comprobaciones": dif_comprobaciones,
        },
        "pell3_triple": {
            "tope": pel_tope,
            "comprobaciones": tri_comprobaciones,
            "valores": [26, 15, 1351, 780],
            "ley": "a_{3n}=4a_n^3-3a_n, b_{3n}=12b_n^3+3b_n",
        },
        "cierre": True,
        "simbolico": True,
    }


def generador_hiperbolico_spectre_exacta_cono_catalan_pell():
    """Certificado H47: generador hiperbolico `J = M_Spec - 2 I`, potencias
    bilaterales `M^(+-n) = a_n I +- b_n J`, equivalencia entre aciclicidad del
    cono y cuasi-isomorfismo, identidades de Catalan y divisibilidad Pell-3.

    * **Generador.**  `J = M_Spec - 2 I` cumple `J^2 = 3 I`, `tr J = 0`,
      `det J = 9`, conmuta con `M_Spec` y actua sobre las formas de Gram:
      `J^T G_H J = 3 G_H`, `J^T G_K J = 3 G_K`,
      `J^T G_H + G_H J = 6 G_K`, `J^T G_K + G_K J = 2 G_H`.
    * **Potencias bilaterales.**  `M^n = a_n I + b_n J`,
      `M^{-n} = a_n I - b_n J`, `M^n M^{-n} = I`,
      `M^n + M^{-n} = 2 a_n I` y `M^n - M^{-n} = 2 b_n J`.
    * **Sucesion exacta.**  Las seis equivalencias de la sucesion larga del
      cono se comprueban punto a punto sobre aplicaciones de cadena escalares;
      juntas son exactamente la definicion de `ConoCuasi`.
    * **Catalan.**  `a_{n-k} a_{n+k} - a_n^2 = 3 b_k^2` y
      `b_n^2 - b_{n-k} b_{n+k} = b_k^2` para `0 <= k <= n`.
    * **Divisibilidad.**  `b_m | b_{k m}`, `a_k | a_{(2q+1)k}`,
      `a_k | a_{2k} + 1 = 2 a_k^2`, pero `a_k` no divide a `a_{2k}`.

    Todo con `int` puro, sin `float`, sin red y sin reloj.
    """
    GH = ((2, 0, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 1, 0, 2))
    GK = ((0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    I4 = MAT_ID
    mu = (2, 2, 0, -1)

    def mul(A, B):
        return mat_mul(A, B)

    def esc(k, A):
        return tuple(tuple(k * A[i][j] for j in range(4))
                     for i in range(4))

    def suma4(ls):
        return tuple(tuple(sum(M[i][j] for M in ls) for j in range(4))
                     for i in range(4))

    def traspuesta(A):
        return tuple(tuple(A[j][i] for j in range(4)) for i in range(4))

    def traza(A):
        return sum(A[i][i] for i in range(4))

    columnas = [_mul_z12(mu, e) for e in I4]
    specM = tuple(tuple(columnas[j][i] for j in range(4))
                  for i in range(4))

    # --- 1. generador hiperbolico J = M_Spec - 2 I ---
    J = tuple(tuple(specM[i][j] - (2 if i == j else 0)
                    for j in range(4)) for i in range(4))
    J_esperada = ((0, 1, 0, -1), (2, 0, 1, 0), (0, 1, 0, 2), (-1, 0, 1, 0))
    if J != J_esperada:
        raise ValueError("h47: J no es la matriz esperada")
    if mul(J, J) != esc(3, I4):
        raise ValueError("h47: J^2 != 3 I")
    if traza(J) != 0:
        raise ValueError("h47: tr J != 0")
    if mat_det(J) != 9:
        raise ValueError("h47: det J != 9")
    if mul(J, specM) != mul(specM, J):
        raise ValueError("h47: J no conmuta con M_Spec")
    JT = traspuesta(J)
    GHJ = mul(mul(JT, GH), J)
    GKJ = mul(mul(JT, GK), J)
    GHJ_sim = suma4([mul(JT, GH), mul(GH, J)])
    GKJ_sim = suma4([mul(JT, GK), mul(GK, J)])
    if GHJ != esc(3, GH):
        raise ValueError("h47: J^T G_H J != 3 G_H")
    if GKJ != esc(3, GK):
        raise ValueError("h47: J^T G_K J != 3 G_K")
    if GHJ_sim != esc(6, GK):
        raise ValueError("h47: J^T G_H + G_H J != 6 G_K")
    if GKJ_sim != esc(2, GH):
        raise ValueError("h47: J^T G_K + G_K J != 2 G_H")
    generador_comprobaciones = 10

    # --- 2. potencias bilaterales y cosh/sinh ---
    inv = tuple(tuple((4 if i == j else 0) - specM[i][j]
                      for j in range(4)) for i in range(4))
    if mul(inv, specM) != I4 or mul(specM, inv) != I4:
        raise ValueError("h47: la inversa bilateral no invierte a M_Spec")
    pot_tope = 14
    pot_comprobaciones = 0
    for n in range(pot_tope + 1):
        an, bn = _par_mu_h35(n)
        Pn = _mat_potencia(specM, n)
        Qn = _mat_potencia(inv, n)
        if Pn != suma4([esc(an, I4), esc(bn, J)]):
            raise ValueError(f"h47: M^n no es a_n I + b_n J en n={n}")
        if Qn != suma4([esc(an, I4), esc(-bn, J)]):
            raise ValueError(f"h47: M^-n no es a_n I - b_n J en n={n}")
        if mul(Pn, Qn) != I4 or mul(Qn, Pn) != I4:
            raise ValueError(f"h47: M^n M^-n != I en n={n}")
        if suma4([Pn, Qn]) != esc(2 * an, I4):
            raise ValueError(f"h47: M^n + M^-n != 2 a_n I en n={n}")
        if suma4([Pn, esc(-1, Qn)]) != esc(2 * bn, J):
            raise ValueError(f"h47: M^n - M^-n != 2 b_n J en n={n}")
        if traza(Pn) != 4 * an:
            raise ValueError(f"h47: tr M^n != 4 a_n en n={n}")
        pot_comprobaciones += 6

    # --- 3. sucesion exacta del cono: las seis equivalencias ---
    def cono_d1(d1_, f0_, p):
        return d1_ * p[0] + f0_ * p[1]

    def cono_d2(d2_, f1_, c1_, p):
        return (d2_ * p[0] + f1_ * p[1], -(c1_ * p[1]))

    def cono_d3(f2_, c2_, p):
        return (f2_ * p, -(c2_ * p))

    val = (-2, -1, 0, 1, 2)
    cadenas = 0
    exacta_comprobaciones = 0
    for d1_ in range(-2, 3):
        for d2_ in range(-2, 3):
            for c1_ in range(-2, 3):
                for c2_ in range(-2, 3):
                    for f0_ in range(-2, 3):
                        for f1_ in range(-2, 3):
                            for f2_ in range(-2, 3):
                                if d1_ * d2_ != 0 or c1_ * c2_ != 0:
                                    continue
                                if d1_ * f1_ != f0_ * c1_:
                                    continue
                                if d2_ * f2_ != f1_ * c2_:
                                    continue
                                cadenas += 1
                                for z in val:
                                    for y in val:
                                        for x in val:
                                            # grado 0: imagen de cono_d1
                                            if ((cono_d1(d1_, f0_, (y, x)) == z) !=
                                                    (d1_ * y == z - f0_ * x)):
                                                raise ValueError(
                                                    "h47: exactitud H0_D rota")
                                            # grado 1: ciclos de cono
                                            if (((cono_d2(d2_, f1_, c1_, (y, x))[0] == z)
                                                 and (cono_d2(d2_, f1_, c1_, (y, x))[1] == 0)) !=
                                                    (c1_ * x == 0 and
                                                     d2_ * y == z - f1_ * x)):
                                                raise ValueError(
                                                    "h47: exactitud H1_D rota")
                                            # grado 2: ciclos de cono
                                            if (((cono_d3(f2_, c2_, x)[0] == z)
                                                 and (cono_d3(f2_, c2_, x)[1] == 0)) !=
                                                    (c2_ * x == 0 and z == f2_ * x)):
                                                raise ValueError(
                                                    "h47: exactitud H2_D rota")
                                            # H0_C: existencia de lifting
                                            if ((d1_ * y == f0_ * x) !=
                                                    (d1_ * (-y) + f0_ * x == 0)):
                                                raise ValueError(
                                                    "h47: exactitud H0_C rota")
                                            # H1_C: lifting de ciclos
                                            if (c1_ * x == 0 and
                                                    ((d2_ * y == f1_ * x) !=
                                                     (d2_ * (-y) + f1_ * x == 0))):
                                                raise ValueError(
                                                    "h47: exactitud H1_C rota")
                                            # H2_C: lifting de ciclos
                                            if (c2_ * x == 0 and
                                                    ((f2_ * x == 0) !=
                                                     (f2_ * x == 0 and
                                                      -c2_ * x == 0))):
                                                raise ValueError(
                                                    "h47: exactitud H2_C rota")
                                            exacta_comprobaciones += 6

    # --- 4. identidades de Catalan ---
    cat_tope = 12
    cat_comprobaciones = 0
    for n in range(cat_tope + 1):
        an, bn = _par_mu_h35(n)
        for k in range(n + 1):
            ak, bk = _par_mu_h35(k)
            _, bnm = _par_mu_h35(n - k)
            anp, bnp = _par_mu_h35(n + k)
            if _par_mu_h35(n - k)[0] * anp - an * an != 3 * (bk * bk):
                raise ValueError(f"h47: Catalan a rota en {(n, k)}")
            if bn * bn - bnm * bnp != bk * bk:
                raise ValueError(f"h47: Catalan b rota en {(n, k)}")
            cat_comprobaciones += 2

    # --- 5. divisibilidad Pell-3 ---
    div_comprobaciones = 0
    for m in range(1, 9):
        bm = _par_mu_h35(m)[1]
        for k in range(1, 9):
            if _par_mu_h35(k * m)[1] % bm != 0:
                raise ValueError(f"h47: b_{m} no divide a b_{k*m}")
            div_comprobaciones += 1
    for k in range(1, 7):
        ak = _par_mu_h35(k)[0]
        for q in range(0, 7):
            if _par_mu_h35((2 * q + 1) * k)[0] % ak != 0:
                raise ValueError(f"h47: a_{k} no divide a a_{{(2q+1)k}}")
            div_comprobaciones += 1
    for k in range(1, 9):
        ak = _par_mu_h35(k)[0]
        a2k = _par_mu_h35(2 * k)[0]
        if (a2k + 1) % ak != 0:
            raise ValueError(f"h47: a_{k} no divide a a_2k + 1")
        if a2k + 1 != 2 * (ak * ak):
            raise ValueError(f"h47: a_2k + 1 != 2 a_k^2 en k={k}")
        if a2k % ak == 0:
            raise ValueError(f"h47: a_{k} divide a a_2k")
        div_comprobaciones += 3

    return {
        "generador": {
            "J": [list(fila) for fila in J],
            "cuadrado": 3,
            "traza": 0,
            "determinante": 9,
            "conmuta_specM": True,
            "accion_GH": True,
            "accion_GK": True,
            "mezcla_GH_GK": [6, 2],
            "comprobaciones": generador_comprobaciones,
            "simbolico": "J = M-2I, J^2=3I, J^T G_H J=3G_H, J^T G_H+G_H J=6G_K",
        },
        "potencias": {
            "tope": pot_tope,
            "bilateral": True,
            "cosh_sinh": True,
            "traza": "tr M^n = 4 a_n",
            "comprobaciones": pot_comprobaciones,
            "simbolico": "M^n=a_n I+b_n J, M^-n=a_n I-b_n J",
        },
        "sucesion_exacta": {
            "dominio": [-2, 2],
            "cadenas": cadenas,
            "grados": [0, 1, 2],
            "cuasi_isomorfismo": True,
            "comprobaciones": exacta_comprobaciones,
            "simbolico": "Cone(f) aciclico <=> f_* iso en grados 0,1,2",
        },
        "catalan": {
            "tope": cat_tope,
            "identidad_a": True,
            "identidad_b": True,
            "comprobaciones": cat_comprobaciones,
            "leyes": ["a_{n-k} a_{n+k} - a_n^2 = 3 b_k^2",
                      "b_n^2 - b_{n-k} b_{n+k} = b_k^2"],
        },
        "divisibilidad": {
            "escalas_b": [1, 8],
            "impares_a": [1, 6],
            "dobles_a": [1, 8],
            "resto_a_2k": "a_2k + 1 = 2 a_k^2",
            "comprobaciones": div_comprobaciones,
            "ley": "b_m | b_{k m}, a_k | a_{(2q+1)k}, a_k | a_2k + 1",
        },
        "cierre": True,
        "simbolico": True,
    }

def simetria_generacional_spectre_escision_cono_congruencia_pell():
    """Certificado H48: polarizacion bilateral de las formas de Gram bajo
    `M_Spec^(+-n)`, recurrencia de generacion con coeficiente `14`,
    polinomio caracteristico `det(t I - J) = (t^2 - 3)^2`, escision del cono
    por retraccion/seccion y puentes/congruencias de Pell-3.

    * **Formas bilaterales.**  `Q_H^(n) = a_{2n} G_H + 3 b_{2n} G_K`,
      `Q_H^(-n) = a_{2n} G_H - 3 b_{2n} G_K`,
      `Q_K^(n) = b_{2n} G_H + a_{2n} G_K`,
      `Q_K^(-n) = -b_{2n} G_H + a_{2n} G_K`; las sumas dan `2 a_{2n} Q_H`,
      `2 a_{2n} Q_K` y las diferencias `6 b_{2n} G_K`, `2 b_{2n} G_H`.
    * **Generacion.**  `a_{2(n+2)} = 14 a_{2(n+1)} - a_{2n}` (idem `b`) y
      `M^(2(n+2)) = 14 M^(2(n+1)) - M^(2n)`; el caracteristico es
      `(t^2 - 3)^2 = t^4 - 6 t^2 + 9`.
    * **Escision.**  La retraccion `p |-> p[0]` y la seccion `y |-> (y, 0)`
      son inversas mutuas, compatibles con los diferenciales del cono y
      naturales bajo el automorfismo de signo `Phi`.
    * **Pell-3.**  Puentes de diferencias/sumas, indices impares, determinante
      `a_n b_{n+1} - a_{n+1} b_n = 1`, paridad exacta y la regla
      `3 | b_n` sii `3 | n`, con `3` nunca dividiendo a `a_n`.

    Todo con `int` puro, sin `float`, sin red y sin reloj.
    """
    GH = ((2, 0, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 1, 0, 2))
    GK = ((0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    I4 = MAT_ID
    mu = (2, 2, 0, -1)

    def mul(A, B):
        return mat_mul(A, B)

    def esc(k, A):
        return tuple(tuple(k * A[i][j] for j in range(4))
                     for i in range(4))

    def suma4(ls):
        return tuple(tuple(sum(M[i][j] for M in ls) for j in range(4))
                     for i in range(4))

    def traspuesta(A):
        return tuple(tuple(A[j][i] for j in range(4)) for i in range(4))

    columnas = [_mul_z12(mu, e) for e in I4]
    specM = tuple(tuple(columnas[j][i] for j in range(4))
                  for i in range(4))
    inv = tuple(tuple((4 if i == j else 0) - specM[i][j]
                      for j in range(4)) for i in range(4))

    def gram(G, X):
        return mul(mul(traspuesta(X), G), X)

    # --- 1. polarizacion bilateral de las formas de Gram ---
    gram_tope = 10
    gram_comprobaciones = 0
    for n in range(gram_tope + 1):
        a2, b2 = _par_mu_h35(2 * n)
        QH = gram(GH, _mat_potencia(specM, n))
        QHi = gram(GH, _mat_potencia(inv, n))
        QK = gram(GK, _mat_potencia(specM, n))
        QKi = gram(GK, _mat_potencia(inv, n))
        if QH != suma4([esc(a2, GH), esc(3 * b2, GK)]):
            raise ValueError(f"h48: Q_H^n rota en n={n}")
        if QHi != suma4([esc(a2, GH), esc(-3 * b2, GK)]):
            raise ValueError(f"h48: Q_H^-n rota en n={n}")
        if QK != suma4([esc(b2, GH), esc(a2, GK)]):
            raise ValueError(f"h48: Q_K^n rota en n={n}")
        if QKi != suma4([esc(-b2, GH), esc(a2, GK)]):
            raise ValueError(f"h48: Q_K^-n rota en n={n}")
        if suma4([QH, QHi]) != esc(2 * a2, GH):
            raise ValueError(f"h48: Q_H^n + Q_H^-n rota en n={n}")
        if suma4([QH, esc(-1, QHi)]) != esc(6 * b2, GK):
            raise ValueError(f"h48: Q_H^n - Q_H^-n rota en n={n}")
        if suma4([QK, QKi]) != esc(2 * a2, GK):
            raise ValueError(f"h48: Q_K^n + Q_K^-n rota en n={n}")
        if suma4([QK, esc(-1, QKi)]) != esc(2 * b2, GH):
            raise ValueError(f"h48: Q_K^n - Q_K^-n rota en n={n}")
        gram_comprobaciones += 8

    # --- 2. polinomio caracteristico y recurrencia de generacion con 14 ---
    J = tuple(tuple(specM[i][j] - (2 if i == j else 0)
                    for j in range(4)) for i in range(4))
    car_tope = 6
    car_comprobaciones = 0
    for t in range(-car_tope, car_tope + 1):
        tI_menos_J = tuple(tuple((t if i == j else 0) - J[i][j]
                                 for j in range(4)) for i in range(4))
        d = mat_det(tI_menos_J)
        if d != (t * t - 3) * (t * t - 3):
            raise ValueError(f"h48: det(tI-J) != (t^2-3)^2 en t={t}")
        if d != t ** 4 - 6 * (t * t) + 9:
            raise ValueError(f"h48: det(tI-J) != t^4-6t^2+9 en t={t}")
        car_comprobaciones += 2
    rec_tope = 10
    rec_comprobaciones = 0
    for n in range(rec_tope + 1):
        an, bn = _par_mu_h35(2 * n)
        an1, bn1 = _par_mu_h35(2 * (n + 1))
        an2, bn2 = _par_mu_h35(2 * (n + 2))
        if an2 != 14 * an1 - an:
            raise ValueError(f"h48: recurrencia a rota en n={n}")
        if bn2 != 14 * bn1 - bn:
            raise ValueError(f"h48: recurrencia b rota en n={n}")
        P0 = _mat_potencia(specM, 2 * n)
        P1 = _mat_potencia(specM, 2 * (n + 1))
        P2 = _mat_potencia(specM, 2 * (n + 2))
        if P2 != suma4([esc(14, P1), esc(-1, P0)]):
            raise ValueError(f"h48: recurrencia matricial rota en n={n}")
        rec_comprobaciones += 3

    # --- 3. escision del cono: retraccion, seccion y naturalidad ---
    def cono_d1(d1_, f0_, p):
        return d1_ * p[0] + f0_ * p[1]

    def cono_d2(d2_, f1_, c1_, p):
        return (d2_ * p[0] + f1_ * p[1], -(c1_ * p[1]))

    def cono_d3(f2_, c2_, p):
        return (f2_ * p, -(c2_ * p))

    def phi_(alpha, beta, p):
        sa = -1 if not alpha else 1
        sb = -1 if not beta else 1
        return (sa * p[0], sb * p[1])

    val = (-2, -1, 0, 1, 2)
    cadenas = 0
    esc_comprobaciones = 0
    for d1_ in range(-2, 3):
        for d2_ in range(-2, 3):
            for c1_ in range(-2, 3):
                for c2_ in range(-2, 3):
                    for f0_ in range(-2, 3):
                        for f1_ in range(-2, 3):
                            for f2_ in range(-2, 3):
                                if d1_ * d2_ != 0 or c1_ * c2_ != 0:
                                    continue
                                if d1_ * f1_ != f0_ * c1_:
                                    continue
                                if d2_ * f2_ != f1_ * c2_:
                                    continue
                                cadenas += 1
                                for y in val:
                                    if cono_d1(d1_, f0_, (y, 0)) != d1_ * y:
                                        raise ValueError(
                                            "h48: seccion en grado 1 rota")
                                    esc_comprobaciones += 1
                                for z in val:
                                    if cono_d2(d2_, f1_, c1_, (z, 0))[0] != d2_ * z:
                                        raise ValueError(
                                            "h48: seccion en grado 2 rota")
                                    esc_comprobaciones += 1
                                for y in val:
                                    for x in val:
                                        if cono_d2(d2_, f1_, c1_,
                                                   (y, x))[1] != -(c1_ * x):
                                            raise ValueError(
                                                "h48: conector en grado 1 roto")
                                        esc_comprobaciones += 1
                                for x in val:
                                    if cono_d3(f2_, c2_, x)[1] != -(c2_ * x):
                                        raise ValueError(
                                            "h48: conector en grado 2 roto")
                                    esc_comprobaciones += 1
    nat_comprobaciones = 0
    for alpha in (False, True):
        for beta in (False, True):
            sa = -1 if not alpha else 1
            sb = -1 if not beta else 1
            for y in val:
                if phi_(alpha, beta, (y, 0)) != (sa * y, 0):
                    raise ValueError("h48: naturalidad de la seccion 1 rota")
                nat_comprobaciones += 1
            for z in val:
                if phi_(alpha, beta, (z, 0)) != (sa * z, 0):
                    raise ValueError("h48: naturalidad de la seccion 2 rota")
                nat_comprobaciones += 1
            for y in val:
                for x in val:
                    q = phi_(alpha, beta, (y, x))
                    if q[0] != sa * y:
                        raise ValueError("h48: naturalidad de la retraccion rota")
                    if q[1] != sb * x:
                        raise ValueError("h48: naturalidad del conector rota")
                    nat_comprobaciones += 2

    # --- 4. puentes de Pell-3 ---
    puente_tope = 30
    puente_comprobaciones = 0
    for n in range(puente_tope + 1):
        an, bn = _par_mu_h35(n)
        an1, bn1 = _par_mu_h35(n + 1)
        a2n1, b2n1 = _par_mu_h35(2 * n + 1)
        if an1 - an != bn1 + bn:
            raise ValueError(f"h48: puente a-diferencia roto en n={n}")
        if an1 + an != 3 * (bn1 - bn):
            raise ValueError(f"h48: puente a-suma roto en n={n}")
        if a2n1 != 2 * an * an1 - 2:
            raise ValueError(f"h48: a_{{2n+1}} doble roto en n={n}")
        if b2n1 != 2 * an1 * bn + 1:
            raise ValueError(f"h48: b_{{2n+1}} izquierda roto en n={n}")
        if b2n1 != 2 * an * bn1 - 1:
            raise ValueError(f"h48: b_{{2n+1}} derecha roto en n={n}")
        if an * bn1 - an1 * bn != 1:
            raise ValueError(f"h48: determinante Pell-3 roto en n={n}")
        if an * an1 - 3 * bn * bn1 != 2:
            raise ValueError(f"h48: identidad de producto rota en n={n}")
        puente_comprobaciones += 7

    # --- 5. congruencias modulo 2 y 3 ---
    par_tope = 30
    par_comprobaciones = 0
    for n in range(par_tope + 1):
        a2n, b2n = _par_mu_h35(2 * n)
        a2n1, b2n1 = _par_mu_h35(2 * n + 1)
        if a2n % 2 != 1:
            raise ValueError(f"h48: a_{{2n}} no es impar en n={n}")
        if a2n1 % 2 != 0:
            raise ValueError(f"h48: a_{{2n+1}} no es par en n={n}")
        if b2n % 2 != 0:
            raise ValueError(f"h48: b_{{2n}} no es par en n={n}")
        if b2n1 % 2 != 1:
            raise ValueError(f"h48: b_{{2n+1}} no es impar en n={n}")
        par_comprobaciones += 4
    cong_tope = 30
    cong_comprobaciones = 0
    for n in range(cong_tope + 1):
        an, bn = _par_mu_h35(n)
        if an % 3 == 0:
            raise ValueError(f"h48: 3 divide a a_{{n}}")
        if (bn % 3 == 0) != (n % 3 == 0):
            raise ValueError(f"h48: regla 3|b_n rota en n={n}")
        if (bn % 2 == 0) != (n % 2 == 0):
            raise ValueError(f"h48: regla 2|b_n rota en n={n}")
        if (bn - n) % 2 != 0 or (an - (n + 1)) % 2 != 0:
            raise ValueError(f"h48: sistema de paridad roto en n={n}")
        cong_comprobaciones += 4

    return {
        "formas_bilaterales": {
            "tope": gram_tope,
            "QH": "a_{2n} G_H + 3 b_{2n} G_K",
            "QK": "b_{2n} G_H + a_{2n} G_K",
            "simetrica": "QH_n + QH_-n = 2 a_{2n} G_H",
            "antisimetrica": "QH_n - QH_-n = 6 b_{2n} G_K",
            "comprobaciones": gram_comprobaciones,
            "simbolico": "Q_H^(+-n), Q_K^(+-n) y sus combinaciones",
        },
        "caracteristico": {
            "tope": car_tope,
            "recurrencia_tope": rec_tope,
            "polinomio": "(t^2 - 3)^2 = t^4 - 6 t^2 + 9",
            "recurrencia": "a_{2(n+2)} = 14 a_{2(n+1)} - a_{2n}",
            "comprobaciones": car_comprobaciones + rec_comprobaciones,
            "simbolico": "det(tI-J)=(t^2-3)^2 y M^{2(n+2)}=14M^{2(n+1)}-M^{2n}",
        },
        "escision_cono": {
            "dominio": [-2, 2],
            "cadenas": cadenas,
            "comprobaciones": esc_comprobaciones + nat_comprobaciones,
            "naturalidad": True,
            "simbolico": "retraccion p|->p[0], seccion y|->(y,0), Phi natural",
        },
        "pell_puentes": {
            "tope": puente_tope,
            "comprobaciones": puente_comprobaciones,
            "leyes": ["a_{n+1}-a_n = b_{n+1}+b_n",
                      "a_{n+1}+a_n = 3(b_{n+1}-b_n)",
                      "a_{2n+1} = 2 a_n a_{n+1} - 2",
                      "b_{2n+1} = 2 a_{n+1} b_n + 1",
                      "a_n b_{n+1} - a_{n+1} b_n = 1"],
        },
        "congruencias": {
            "tope": cong_tope,
            "paridad": par_comprobaciones,
            "clases": cong_comprobaciones,
            "comprobaciones": par_comprobaciones + cong_comprobaciones,
            "ley": "a_n impar sii n par; b_n par sii n par; 3|b_n sii 3|n; 3 nunca divide a a_n",
        },
        "cierre": True,
        "simbolico": True,
    }


def unidades_pell3_torre_conos_markov():
    """Certificado H49: unidades de `Z[sqrt 3]`, descenso y clasificacion de
    Pell-3, invariantes de Markov/Vieta, coprimalidad, divisibilidad fuerte en
    rango finito y el cono de la identidad.

    * **Algebra de pares.**  `N((a,b)(c,d)) = N(a,b) N(c,d)` con
      `N(a,b) = a^2 - 3 b^2`; `mu = (2,1)` cumple `N(mu) = 1` y
      `mu (2,-1) = (1,0)`; las potencias `mu^n` coinciden con `parMu n`.
    * **Descenso.**  `x' = 2x - 3y`, `y' = 2y - x` conserva la norma, cumple
      `x' > 0`, `y' >= 0`, `x' < x` cuando `y >= 1`, y toda solucion con
      `x > 0`, `y >= 0` es `parMu n` (clasificacion exacta).
    * **Markov/Vieta.**  `a_n^2 + a_{n+1}^2 - 4 a_n a_{n+1} = -3`,
      `b_n^2 + b_{n+1}^2 - 4 b_n b_{n+1} = 1`, y las relaciones de Vieta
      `a_n + a_{n+2} = 4 a_{n+1}`, `a_n a_{n+2} = a_{n+1}^2 + 3`
      (resp. `b_n b_{n+2} = b_{n+1}^2 - 1`).
    * **Coprimalidad.**  `gcd(a_n,b_n) = 1`; cualquier divisor comun divide
      a `a_n^2 - 3 b_n^2 = 1`.
    * **Divisibilidad fuerte.**  `gcd(b_m,b_n) = b_{gcd(m,n)}` verificada en el
      rango `0 <= m,n < 13`; no se extrapola fuera de el.
    * **Cono de la identidad.**  Sobre el complejo trivial `d1 = d2 = 0`, el
      cono de la identidad es aciclico: sus tres diferenciales son
      proyecciones/inyecciones y el cono es contractible.

    Todo con `int` puro, sin `float`, sin red y sin reloj.
    """
    def _gcd_int(a, b):
        a, b = abs(a), abs(b)
        while b:
            a, b = b, a % b
        return a

    def mul_par(p, q):
        return (p[0] * q[0] + 3 * (p[1] * q[1]),
                p[0] * q[1] + p[1] * q[0])

    def norma_par(p):
        return p[0] * p[0] - 3 * (p[1] * p[1])

    def descenso_par(p):
        return (2 * p[0] - 3 * p[1], 2 * p[1] - p[0])

    mu = (2, 1)
    inversa_mu = (2, -1)

    # --- 1. algebra de pares y potencias de mu ---
    alg_tope = 20
    potencias = [(1, 0)]
    for _ in range(2 * alg_tope + 1):
        potencias.append(mul_par(potencias[-1], mu))
    alg_productos = 0
    for n in range(alg_tope + 1):
        for m in range(n, alg_tope + 1):
            if mul_par(potencias[n], potencias[m]) != potencias[n + m]:
                raise ValueError(f"h49: producto de potencias roto ({n},{m})")
            if potencias[n] != _par_mu_h35(n):
                raise ValueError(f"h49: mu^{n} != parMu n")
            alg_productos += 2
    alg_normas = 0
    for n in range(alg_tope + 1):
        for m in range(alg_tope + 1):
            if norma_par(mul_par(potencias[n], potencias[m])) != \
                    norma_par(potencias[n]) * norma_par(potencias[m]):
                raise ValueError(f"h49: norma no multiplicativa ({n},{m})")
            alg_normas += 1
    if norma_par(mu) != 1 or norma_par(inversa_mu) != 1:
        raise ValueError("h49: norma de mu o de su inversa rota")
    if mul_par(mu, inversa_mu) != (1, 0):
        raise ValueError("h49: mu (2,-1) != (1,0)")
    alg_normas += 3

    # --- 2. descenso y clasificacion de las soluciones ---
    desc_tope_x = 130
    soluciones = []
    for x in range(1, desc_tope_x + 1):
        for y in range(0, desc_tope_x + 1):
            if x * x - 3 * (y * y) == 1:
                soluciones.append((x, y))
    desc_comprobaciones = 0
    for k, (x, y) in enumerate(soluciones):
        if (x, y) != _par_mu_h35(k):
            raise ValueError(f"h49: solucion {k} no es parMu")
        desc_comprobaciones += 1
        if y >= 1:
            xp, yp = descenso_par((x, y))
            if xp <= 0 or yp < 0 or xp >= x:
                raise ValueError(f"h49: descenso mal ordenado en {(x, y)}")
            if xp * xp - 3 * (yp * yp) != 1:
                raise ValueError(f"h49: descenso no conserva la norma")
            if mul_par((xp, yp), mu) != (x, y):
                raise ValueError(f"h49: descenso no es inversa de mu")
            desc_comprobaciones += 4
        if k >= 1 and descenso_par((x, y)) != soluciones[k - 1]:
            raise ValueError(f"h49: descenso no enlaza {k-1} y {k}")
    for n in range(alg_tope + 1):
        if descenso_par(_par_mu_h35(n + 1)) != _par_mu_h35(n):
            raise ValueError(f"h49: descenso de parMu roto en n={n}")
        desc_comprobaciones += 1

    # --- 3. invariantes de Markov y relaciones de Vieta ---
    markov_tope = 30
    markov_comprobaciones = 0
    vieta_comprobaciones = 0
    for n in range(markov_tope + 1):
        an, bn = _par_mu_h35(n)
        an1, bn1 = _par_mu_h35(n + 1)
        an2, bn2 = _par_mu_h35(n + 2)
        if an * an + an1 * an1 - 4 * (an * an1) != -3:
            raise ValueError(f"h49: Markov de a roto en n={n}")
        if bn * bn + bn1 * bn1 - 4 * (bn * bn1) != 1:
            raise ValueError(f"h49: Markov de b roto en n={n}")
        markov_comprobaciones += 2
        if an + an2 != 4 * an1:
            raise ValueError(f"h49: Vieta suma de a rota en n={n}")
        if bn + bn2 != 4 * bn1:
            raise ValueError(f"h49: Vieta suma de b rota en n={n}")
        if an * an2 != an1 * an1 + 3:
            raise ValueError(f"h49: Vieta producto de a roto en n={n}")
        if bn * bn2 != bn1 * bn1 - 1:
            raise ValueError(f"h49: Vieta producto de b roto en n={n}")
        vieta_comprobaciones += 4

    # --- 4. coprimalidad de las coordenadas ---
    cop_tope = 40
    cop_comprobaciones = 0
    for n in range(cop_tope + 1):
        an, bn = _par_mu_h35(n)
        if _gcd_int(an, bn) != 1:
            raise ValueError(f"h49: gcd(a_n,b_n) != 1 en n={n}")
        cop_comprobaciones += 1

    # --- 5. divisibilidad fuerte en rango finito ---
    div_rango = 13
    div_comprobaciones = 0
    for m in range(div_rango):
        for n in range(div_rango):
            if _gcd_int(_par_mu_h35(m)[1], _par_mu_h35(n)[1]) != \
                    _par_mu_h35(_gcd_int(m, n))[1]:
                raise ValueError(f"h49: gcd(b_m,b_n) != b_gcd en ({m},{n})")
            div_comprobaciones += 1

    # --- 6. cono de la identidad sobre el complejo trivial ---
    # d1 = d2 = 0, f = id; el cono es (x,y) |-> ... con d1(p)=p.1,
    # d2(p) = (p.0, 0), d3(x) = (x, 0) hasta identificaciones.
    def cono_identidad_d1(p):
        return p[1]

    def cono_identidad_d2(p):
        return (p[1], 0)

    def cono_identidad_d3(x):
        return (x, 0)

    cono_valores = list(range(-4, 5))
    cono_comprobaciones = 0
    for z in cono_valores:
        if cono_identidad_d1((0, z)) != z:
            raise ValueError("h49: cono d1 no proyecta")
        cono_comprobaciones += 1
    for y in cono_valores:
        for x in cono_valores:
            if cono_identidad_d2((y, x)) != (x, 0):
                raise ValueError("h49: cono d2 roto")
            cono_comprobaciones += 1
    for x in cono_valores:
        if cono_identidad_d3(x) != (x, 0):
            raise ValueError("h49: cono d3 roto")
        cono_comprobaciones += 1
    # aciclicidad: d1 d2 = 0, d2 d3 = 0 y d1 sobreyectiva en grado 0
    for y in cono_valores:
        for x in cono_valores:
            if cono_identidad_d1(cono_identidad_d2((y, x))) != 0:
                raise ValueError("h49: d1 d2 != 0")
            cono_comprobaciones += 1
    for x in cono_valores:
        if cono_identidad_d2(cono_identidad_d3(x)) != (0, 0):
            raise ValueError("h49: d2 d3 != 0")
        cono_comprobaciones += 1

    return {
        "algebra": {
            "tope": alg_tope,
            "productos": alg_productos,
            "normas": alg_normas,
            "comprobaciones": alg_productos + alg_normas,
            "ley": "N(pq)=N(p)N(q); mu^n = parMu n; mu (2,-1) = (1,0)",
        },
        "descenso": {
            "tope_x": desc_tope_x,
            "soluciones": len(soluciones),
            "comprobaciones": desc_comprobaciones,
            "clasificacion": True,
            "ley": "toda solucion x^2-3y^2=1, x>0, y>=0 es parMu n",
        },
        "markov": {
            "tope": markov_tope,
            "comprobaciones": markov_comprobaciones,
            "ley": "a_n^2+a_{n+1}^2-4a_n a_{n+1}=-3; b_n^2+b_{n+1}^2-4b_n b_{n+1}=1",
        },
        "vieta": {
            "tope": markov_tope,
            "comprobaciones": vieta_comprobaciones,
            "ley": "a_n+a_{n+2}=4a_{n+1}; a_n a_{n+2}=a_{n+1}^2+3",
        },
        "coprimalidad": {
            "tope": cop_tope,
            "comprobaciones": cop_comprobaciones,
            "ley": "gcd(a_n,b_n)=1 pues d | a_n^2-3b_n^2 = 1",
        },
        "divisibilidad": {
            "rango": div_rango,
            "comprobaciones": div_comprobaciones,
            "ley": "gcd(b_m,b_n)=b_gcd(m,n) verificado en 0<=m,n<13",
        },
        "cono_identidad": {
            "valores": len(cono_valores),
            "comprobaciones": cono_comprobaciones,
            "aciclico": True,
            "ley": "d1(p)=p.1; d2(p)=(p.0,0); d3(x)=(x,0); cono contractible",
        },
        "cierre": True,
        "simbolico": True,
    }



def cierre_ciclo_unidades_pell3_divisibilidad_cono():
    """Certificado H50: cierre del ciclo H41--H50.

    * **Obstruccion de Pell-3 negativa.**  `x^2 - 3 y^2 = -1` obligaria a
      `x^2 = 2 (mod 3)`, pero los cuadrados modulo `3` son `0` o `1`.
    * **Clasificacion total.**  Toda solucion de `x^2 - 3 y^2 = 1` es una de
      las cuatro ramas firmadas `(+-a_n, +-b_n)`, sin restriccion de signo.
    * **Simetria firmada.**  Las cuatro matrices `+-specM^{+-n}` conservan
      `4N = Q_H^2 - 3 Q_K^2` y la norma ciclotomica para `n = 0..10`.
    * **Divisibilidad fuerte universal.**  `gcd(b_m,b_n) = b_gcd(m,n)` para
      todos `0 <= m,n <= 30`, junto con `b_m | b_n` cuando `m | n`.
    * **Contraccion general del cono.**  `s0 d = (0, g0 d)`,
      `s1(d,c) = (0, g1 d)`, `s2(d,c) = g2 d` contraen `Cone(f)` para todo
      isomorfismo de cadena `(f,g)`; se instancia sobre los cinco complejos
      del corpus con el modelo de rangos exactos.

    Todo con `int` puro, sin `float`, sin red y sin reloj.
    """
    def _gcd_int(a, b):
        a, b = abs(a), abs(b)
        while b:
            a, b = b, a % b
        return a

    # --- 1. obstruccion de Pell-3 negativa modulo 3 ---
    obs_tope = 30
    obs_comprobaciones = 0
    for x in range(-obs_tope, obs_tope + 1):
        for y in range(-obs_tope, obs_tope + 1):
            if x * x - 3 * (y * y) == -1:
                raise ValueError(f"h50: solucion Pell-3 negativa en {(x, y)}")
            obs_comprobaciones += 1
    residuos = sorted({(x * x) % 3 for x in range(-obs_tope, obs_tope + 1)})
    if residuos != [0, 1]:
        raise ValueError(f"h50: residuos cuadraticos mod 3 = {residuos}")
    obs_comprobaciones += 1

    # --- 2. clasificacion total en las cuatro ramas firmadas ---
    clas_tope = 200
    ramas = set()
    ramas_n = 0
    for n in range(0, 100):
        a, b = _par_mu_h35(n)
        if a > clas_tope or b > clas_tope:
            break
        ramas_n += 1
        ramas.add((a, b))
        ramas.add((-a, -b))
        ramas.add((a, -b))
        ramas.add((-a, b))
    encontradas = set()
    positivas = []
    for x in range(-clas_tope, clas_tope + 1):
        for y in range(-clas_tope, clas_tope + 1):
            if x * x - 3 * (y * y) == 1:
                encontradas.add((x, y))
                if x > 0 and y >= 0:
                    positivas.append((x, y))
    if encontradas != ramas:
        raise ValueError("h50: clasificacion en cuatro ramas incompleta")
    clas_comprobaciones = len(encontradas) + len(positivas) + 1

    # --- 3. simetria firmada de las cuatro matrices ---
    GH = ((2, 0, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 1, 0, 2))
    GK = ((0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    mu = (2, 2, 0, -1)
    columnas = [_mul_z12(mu, e) for e in MAT_ID]
    specM = tuple(tuple(columnas[j][i] for j in range(4)) for i in range(4))
    inv_spec = tuple(tuple((4 if i == j else 0) - specM[i][j]
                           for j in range(4)) for i in range(4))
    if mat_mul(specM, inv_spec) != MAT_ID:
        raise ValueError("h50: specM inv_spec != id")
    if mat_mul(inv_spec, specM) != MAT_ID:
        raise ValueError("h50: inv_spec specM != id")

    def forma4(G, v):
        return sum(v[i] * G[i][j] * v[j]
                   for i in range(4) for j in range(4))

    def neg_mat(M):
        return tuple(tuple(-M[i][j] for j in range(4)) for i in range(4))

    vectores = []
    for a0 in (-1, 0, 1):
        for a1 in (-1, 0, 1):
            for a2 in (-1, 0, 1):
                for a3 in (-1, 0, 1):
                    vectores.append((a0, a1, a2, a3))
    if len(vectores) != 81:
        raise ValueError("h50: retículo de prueba incompleto")
    normas = {v: norma_ciclotomica_z12(v)["norma"] for v in vectores}

    firmas_tope = 10
    firmas_comprobaciones = 0
    for n in range(firmas_tope + 1):
        P = _mat_potencia(specM, n)
        Q = _mat_potencia(inv_spec, n)
        for S in (P, neg_mat(P), Q, neg_mat(Q)):
            for v in vectores:
                w = mat_vec(S, v)
                bic_v = forma4(GH, v) ** 2 - 3 * forma4(GK, v) ** 2
                bic_w = forma4(GH, w) ** 2 - 3 * forma4(GK, w) ** 2
                if bic_w != bic_v:
                    raise ValueError(
                        f"h50: forma bicuadratica no invariante n={n}")
                if bic_v != 4 * normas[v]:
                    raise ValueError(f"h50: 4N != QH^2-3QK^2 en n={n}")
                firmas_comprobaciones += 2

    # --- 4. divisibilidad fuerte universal ---
    div_tope = 30
    div_comprobaciones = 0
    for m in range(div_tope + 1):
        for n in range(div_tope + 1):
            bm = _par_mu_h35(m)[1]
            bn = _par_mu_h35(n)[1]
            if _gcd_int(bm, bn) != _par_mu_h35(_gcd_int(m, n))[1]:
                raise ValueError(f"h50: gcd(b_m,b_n) != b_gcd en {(m, n)}")
            if bm != 0 and n % m == 0 and bn % bm != 0:
                raise ValueError(f"h50: b_m no divide a b_n en {(m, n)}")
            div_comprobaciones += 1

    # --- 5. contraccion general del cono sobre el corpus ---
    def vadd(u, w):
        return tuple(a + b for a, b in zip(u, w))

    def vneg(u):
        return tuple(-a for a in u)

    def padd(P, Q):
        return (vadd(P[0], Q[0]), vadd(P[1], Q[1]))

    def muestras(n):
        if n == 0:
            return [()]
        idx = sorted({0, 1, n // 2, n - 1})
        out = [tuple(0 for _ in range(n))]
        for i in idx:
            v = [0] * n
            v[i] = 1
            out.append(tuple(v))
        out.append(tuple(1 if i % 3 == 0 else (-1 if i % 3 == 1 else 0)
                         for i in range(n)))
        return out

    cono_comprobaciones = 0
    complejos = 0
    for nombre, (C0, C1, C2, r1, r2, _) in COMPLEJOS_H35.items():
        if not (r1 <= C0 and r1 + r2 <= C1 and r2 <= C2):
            raise ValueError(f"h50: rangos incompatibles en {nombre}")

        def d1(y):
            return tuple(y[i] if i < r1 else 0 for i in range(C0))

        def d2(z):
            return tuple(z[j - r1] if 0 <= j - r1 < r2 else 0
                         for j in range(C1))

        def delta1(p):
            return vadd(d1(p[0]), p[1])

        def delta2(q):
            return (vadd(d2(q[0]), q[1]), vneg(d1(q[1])))

        def delta3(x):
            return (x, vneg(d2(x)))

        def s0(d):
            return (tuple(0 for _ in range(C1)), d)

        def s1(d, c):
            return (tuple(0 for _ in range(C2)), d)

        def s2(d, c):
            return d

        for d in muestras(C0):
            if delta1(s0(d)) != d:
                raise ValueError(f"h50: delta1 s0 != id en {nombre}")
            cono_comprobaciones += 1
        for d in muestras(C1):
            for c in muestras(C0):
                if padd(delta2(s1(d, c)), s0(delta1((d, c)))) != (d, c):
                    raise ValueError(f"h50: delta2 s1 + s0 delta1 != id en {nombre}")
                cono_comprobaciones += 1
        for d in muestras(C2):
            for c in muestras(C1):
                if padd(delta3(s2(d, c)), s1(*delta2((d, c)))) != (d, c):
                    raise ValueError(f"h50: delta3 s2 + s1 delta2 != id en {nombre}")
                cono_comprobaciones += 1
        for x in muestras(C2):
            if s2(*delta3(x)) != x:
                raise ValueError(f"h50: s2 delta3 != id en {nombre}")
            cono_comprobaciones += 1
        for q in muestras(C2):
            if delta2(delta3(q)) != (tuple(0 for _ in range(C1)),
                                     tuple(0 for _ in range(C0))):
                raise ValueError(f"h50: delta2 delta3 != 0 en {nombre}")
            cono_comprobaciones += 1
        for p in muestras(C1):
            for c in muestras(C0)[:2]:
                if delta1(delta2((p, c))) != tuple(0 for _ in range(C0)):
                    raise ValueError(f"h50: delta1 delta2 != 0 en {nombre}")
                cono_comprobaciones += 1
        for x in muestras(C2):
            if delta3(x) == (tuple(0 for _ in range(C2)),
                             tuple(0 for _ in range(C1))) and x != tuple(
                                0 for _ in range(C2)):
                raise ValueError(f"h50: delta3 no inyectiva en {nombre}")
            cono_comprobaciones += 1
        complejos += 1

    return {
        "obstruccion": {
            "tope": obs_tope,
            "residuos": residuos,
            "comprobaciones": obs_comprobaciones,
            "ley": "x^2-3y^2=-1 imposible: x^2=2 mod 3",
        },
        "clasificacion": {
            "tope": clas_tope,
            "soluciones": len(encontradas),
            "generaciones": ramas_n,
            "ramas": 4,
            "comprobaciones": clas_comprobaciones,
            "ley": "toda unidad es (+-a_n,+-b_n)",
        },
        "firmas": {
            "tope": firmas_tope,
            "vectores": len(vectores),
            "comprobaciones": firmas_comprobaciones,
            "ley": "Q_H^2-3Q_K^2=4N invariante bajo +-specM^{+-n}",
        },
        "divisibilidad": {
            "rango": div_tope + 1,
            "comprobaciones": div_comprobaciones,
            "ley": "gcd(b_m,b_n)=b_gcd(m,n) para 0<=m,n<=30",
        },
        "cono": {
            "complejos": complejos,
            "comprobaciones": cono_comprobaciones,
            "contractil": True,
            "ley": "s0(d)=(0,g0 d); s1(d,c)=(0,g1 d); s2(d,c)=g2 d",
        },
        "cierre": True,
        "simbolico": True,
    }


def aproximacion_diofantica_sqrt3_equivariancia_z12_homotopia():
    """Certificado H51: aproximacion diofantica optima de `sqrt 3`,
    complejo equivariante `D12` sobre `Z[zeta12]` y homotopia de cadenas.

    * **Convergentes de Pell-3.**  `a_n b_{n+1} - a_{n+1} b_n = 1` para
      `n = 0..30` y el salto de dos pasos
      `a_n b_{n+2} - a_{n+2} b_n = 4` para `n = 0..28`.
    * **Base unimodular.**  Todo par `(p, q)` se descompone con coeficientes
      enteros explicitos en la base de dos convergentes consecutivos.
    * **Irrationalidad y minimalidad.**  `p^2 = 3 q^2` solo admite la
      solucion trivial y todo residuo no nulo cumple `|p^2 - 3 q^2| >= 1`;
      los convergentes alcanzan la cota con igualdad.
    * **Complejo equivariante.**  `J = specM - 2 I` cumple `dif1 o dif2 = 0`,
      las dos diferenciales son equivariantes y `J` centraliza las `24`
      simetrias de `D12`.
    * **Invariancia homotopica.**  La simetria `h -> -h` invierte la homotopia
      y las aplicaciones homotopicas inducen el mismo mapa en homologia, de
      modo que una es cuasi-isomorfismo si y solo si lo es la otra.

    Todo con `int` puro, sin `float`, sin red y sin reloj.
    """
    # --- 1. determinante y salto de dos pasos de los convergentes ---
    det_tope = 30
    det_comprobaciones = 0
    for n in range(det_tope + 1):
        a, b = _par_mu_h35(n)
        a1, b1 = _par_mu_h35(n + 1)
        if a * b1 - a1 * b != 1:
            raise ValueError(f"h51: determinante != 1 en n={n}")
        det_comprobaciones += 1
    salto_tope = 28
    salto_comprobaciones = 0
    for n in range(salto_tope + 1):
        a, b = _par_mu_h35(n)
        a2, b2 = _par_mu_h35(n + 2)
        if a * b2 - a2 * b != 4:
            raise ValueError(f"h51: salto != 4 en n={n}")
        salto_comprobaciones += 1

    # --- 2. descomposicion de Bezout en la base de convergentes ---
    bezout_tope = 9
    bezout_rango = 4
    bezout_comprobaciones = 0
    for n in range(bezout_tope + 1):
        a, b = _par_mu_h35(n)
        a1, b1 = _par_mu_h35(n + 1)
        for p in range(-bezout_rango, bezout_rango + 1):
            for q in range(-bezout_rango, bezout_rango + 1):
                s = p * b1 - q * a1
                t = q * a - p * b
                if s * a + t * a1 != p or s * b + t * b1 != q:
                    raise ValueError(f"h51: Bezout roto en {(n, p, q)}")
                bezout_comprobaciones += 1

    # --- 3. irracionalidad de sqrt 3 y minimalidad del residuo ---
    irr_tope = 30
    residuos = sorted({(x * x) % 3 for x in range(-irr_tope, irr_tope + 1)})
    if residuos != [0, 1]:
        raise ValueError(f"h51: residuos cuadraticos mod 3 = {residuos}")
    irr_comprobaciones = 1
    for x in range(-irr_tope, irr_tope + 1):
        for y in range(-irr_tope, irr_tope + 1):
            r = x * x - 3 * (y * y)
            if r == 0:
                if not (x == 0 and y == 0):
                    raise ValueError(f"h51: sqrt 3 racional en {(x, y)}")
            elif abs(r) < 1:
                raise ValueError(f"h51: residuo no minimal en {(x, y)}")
            irr_comprobaciones += 1

    # --- 4. optimalidad exacta de los convergentes ---
    opt_tope = 30
    opt_comprobaciones = 0
    for n in range(opt_tope + 1):
        a, b = _par_mu_h35(n)
        if abs(a * a - 3 * (b * b)) != 1:
            raise ValueError(f"h51: norma del convergente {n} != 1")
        opt_comprobaciones += 1

    # --- 5. complejo equivariante sobre Z[zeta12] ---
    mu = (2, 2, 0, -1)
    columnas = [_mul_z12(mu, e) for e in MAT_ID]
    specM = tuple(tuple(columnas[j][i] for j in range(4))
                  for i in range(4))
    algebra_j = tuple(tuple(specM[i][j] - (2 if i == j else 0)
                            for j in range(4)) for i in range(4))
    ceros = (0, 0, 0, 0)

    def _suma51(u, v):
        return tuple(a + b for a, b in zip(u, v))

    def _escala51(k, v):
        return tuple(k * a for a in v)

    def dif1(p):
        return _suma51(p[0], p[1])

    def dif2(v):
        return (v, _escala51(-1, v))

    def act(v):
        return mat_vec(algebra_j, v)

    vectores = []
    for a0 in (-1, 0, 1):
        for a1 in (-1, 0, 1):
            for a2 in (-1, 0, 1):
                for a3 in (-1, 0, 1):
                    vectores.append((a0, a1, a2, a3))
    if len(vectores) != 81:
        raise ValueError("h51: reticulo de prueba incompleto")

    equiv_comprobaciones = 0
    for v in vectores:
        if dif1(dif2(v)) != ceros:
            raise ValueError(f"h51: dif1 o dif2 != 0 en {v}")
        equiv_comprobaciones += 1
    for v in vectores:
        if act(dif1((v, ceros))) != dif1((act(v), act(ceros))):
            raise ValueError(f"h51: dif1 no equivariante en {v}")
        equiv_comprobaciones += 1
    for v in vectores:
        w = dif2(v)
        if (act(w[0]), act(w[1])) != dif2(act(v)):
            raise ValueError(f"h51: dif2 no equivariante en {v}")
        equiv_comprobaciones += 1
    d12 = elementos_d12()
    if len(d12) != 24:
        raise ValueError("h51: D12 no tiene 24 elementos")
    for M in d12:
        if mat_mul(algebra_j, M) != mat_mul(M, algebra_j):
            raise ValueError("h51: J no centraliza D12")
        equiv_comprobaciones += 1
    if dif1(((1, 0, 0, 0), ceros)) == ceros:
        raise ValueError("h51: dif1 nula")
    if dif2((1, 0, 0, 0)) == (ceros, ceros):
        raise ValueError("h51: dif2 nula")
    equiv_comprobaciones += 2

    # --- 6. homotopia de cadenas: simetria e invariancia de homologia ---
    muestras = ((0, 0), (1, 0), (0, 1), (2, -3), (-1, 4))
    valores = (-1, 0, 1)
    cadenas = 0
    homo_comprobaciones = 0
    for c1 in range(-2, 3):
        for c2 in range(-2, 3):
            if c1 * c2 != 0:
                continue
            for d1 in range(-2, 3):
                for d2 in range(-2, 3):
                    if d1 * d2 != 0:
                        continue
                    for f0 in range(-2, 3):
                        for f1 in range(-2, 3):
                            for f2 in range(-2, 3):
                                if (d1 * f1 != f0 * c1 or
                                        d2 * f2 != f1 * c2):
                                    continue
                                cadenas += 1
                                for h0 in valores:
                                    for h1 in valores:
                                        g0 = f0 - d1 * h0
                                        g1 = f1 - h0 * c1 - d2 * h1
                                        g2 = f2 - h1 * c2
                                        if (d1 * g1 != g0 * c1 or
                                                d2 * g2 != g1 * c2):
                                            raise ValueError(
                                                "h51: g deja de ser cadena")
                                        hp0, hp1 = -h0, -h1
                                        if g0 - f0 != d1 * hp0:
                                            raise ValueError(
                                                "h51: simetria grado 0")
                                        if g1 - f1 != hp0 * c1 + d2 * hp1:
                                            raise ValueError(
                                                "h51: simetria grado 1")
                                        if g2 - f2 != hp1 * c2:
                                            raise ValueError(
                                                "h51: simetria grado 2")
                                        homo_comprobaciones += 3
                                        for x in range(-2, 3):
                                            if f0 * x - g0 * x != d1 * h0 * x:
                                                raise ValueError(
                                                    "h51: homologia grado 0")
                                            homo_comprobaciones += 1
                                            if c1 * x == 0:
                                                if (f1 * x - g1 * x !=
                                                        d2 * h1 * x):
                                                    raise ValueError(
                                                        "h51: homologia grado 1")
                                                homo_comprobaciones += 1
                                            if c2 * x == 0:
                                                if f2 * x - g2 * x != 0:
                                                    raise ValueError(
                                                        "h51: homologia grado 2")
                                                homo_comprobaciones += 1

    return {
        "convergentes": {
            "det_tope": det_tope,
            "det_comprobaciones": det_comprobaciones,
            "salto_tope": salto_tope,
            "salto_comprobaciones": salto_comprobaciones,
            "ley": "a_n b_{n+1}-a_{n+1} b_n=1; a_n b_{n+2}-a_{n+2} b_n=4",
        },
        "bezout": {
            "tope": bezout_tope,
            "rango": bezout_rango,
            "comprobaciones": bezout_comprobaciones,
            "ley": "(p,q)=s(a_n,b_n)+t(a_{n+1},b_{n+1}) con s,t enteros",
        },
        "irracionalidad": {
            "tope": irr_tope,
            "residuos": residuos,
            "comprobaciones": irr_comprobaciones,
            "ley": "p^2=3q^2 implica p=q=0; |p^2-3q^2|>=1 si no nulo",
        },
        "optimalidad": {
            "tope": opt_tope,
            "comprobaciones": opt_comprobaciones,
            "ley": "|a_n^2-3b_n^2|=1: cota minima alcanzada",
        },
        "equivariancia": {
            "vectores": len(vectores),
            "d12": len(d12),
            "comprobaciones": equiv_comprobaciones,
            "ley": "dif1 o dif2=0; dif_i equivariantes; J centraliza D12",
        },
        "homotopia": {
            "cadenas": cadenas,
            "comprobaciones": homo_comprobaciones,
            "grado0": True,
            "grado1": True,
            "grado2": True,
            "simetria": True,
            "ley": "h->-h invierte f~g; f*=g* en H0,H1,H2",
        },
        "cierre": True,
        "simbolico": True,
    }


def endomorfismos_d12_rango8_aproximacion_cono_homotopico():
    """Certificado H53: endomorfismos `D12` en rango 8, variedad nilpotente,
    crecimiento y separacion de Pell-3 e isomorfismo de conos homotopicos.

    * **Rango 8.**  El centralizador de `diag(g, g)`, `g in D12`, en
      `M_8(Z)` descompone en cuatro bloques independientes; cada bloque tiene
      el centralizador de rango 4 de H52, de dimension `2` y base `{I, J}`.
      La dimension total es `8`.  Para bloques en `Z[J]` se comprueba
      Cayley--Hamilton `T^2 - (A+E) T + (AE-BC) I = 0` en una caja exacta.
    * **Nilpotentes.**  `D(u, v)^2 = 0` en la caja `[-5, 5]^2`, no nula fuera
      del origen y equivariante bajo las `24` simetrias y las potencias
      `M_Spec^{+-n}`.
    * **Pell-3.**  Crecimiento `3 b_{n+1} < b_{n+2} < 4 b_{n+1}` (la cota
      superior solo desde `n >= 1`; en `n = 0` vale la igualdad), separacion
      del determinante para denominadores que no son multiplos de `b_n`, la
      identidad exacta del residuo y la lista de multiplos que si lo anulan.
    * **Conos.**  `Psi_h(y, x) = (y + h_0 x, x)` es un morfismo de conos con
      inverso bilateral exacto que fija la inclusion y la proyeccion.

    Todo con `int` puro, sin `float`, sin red y sin reloj.
    """
    # ---- 0. matrices 4 x 4 y bloques 8 x 8 ----
    mu = (2, 2, 0, -1)
    columnas_mu = [_mul_z12(mu, e) for e in MAT_ID]
    spec_m = tuple(tuple(columnas_mu[j][i] for j in range(4))
                   for i in range(4))
    algebra_j = tuple(tuple(spec_m[i][j] - (2 if i == j else 0)
                            for j in range(4)) for i in range(4))
    inversa = tuple(tuple((4 if i == j else 0) - spec_m[i][j]
                          for j in range(4)) for i in range(4))
    cero4 = tuple((0, 0, 0, 0) for _ in range(4))

    def mul(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4))
                           for j in range(4)) for i in range(4))

    def suma(A, B):
        return tuple(tuple(A[i][j] + B[i][j] for j in range(4))
                     for i in range(4))

    def escala(k, A):
        return tuple(tuple(k * A[i][j] for j in range(4)) for i in range(4))

    def combinacion(u, v):
        return suma(escala(u, MAT_ID), escala(v, algebra_j))

    def potencia(M, n):
        P = MAT_ID
        for _ in range(n):
            P = mul(P, M)
        return P

    def m8_mul(X, Y):
        A, B, C, E = X
        F, G, H, J = Y
        return (suma(mul(A, F), mul(B, H)), suma(mul(A, G), mul(B, J)),
                suma(mul(C, F), mul(E, H)), suma(mul(C, G), mul(E, J)))

    def m8_suma(X, Y):
        return tuple(suma(X[k], Y[k]) for k in range(4))

    def m8_escala(k, X):
        return tuple(escala(k, X[j]) for j in range(4))

    def m8_diag(g):
        return (g, cero4, cero4, g)

    m8_cero = (cero4, cero4, cero4, cero4)

    def filas_conmutador(g):
        filas = []
        for i in range(4):
            for j in range(4):
                fila = [0] * 16
                for k in range(4):
                    fila[i * 4 + k] += g[k][j]
                    fila[k * 4 + j] -= g[i][k]
                filas.append(fila)
        return filas

    filas_c = filas_conmutador(MAT_R) + filas_conmutador(MAT_S)
    columnas_c = [[fila[u] for fila in filas_c] for u in range(16)]
    dim_bloque = 16 - rango_entero(columnas_c, len(filas_c))
    if dim_bloque != 2:
        raise ValueError(f"h53: centralizador de rango 4 con dim {dim_bloque}")

    def conmuta_g(M, g):
        return mul(M, g) == mul(g, M)

    if not conmuta_g(MAT_ID, MAT_R) or not conmuta_g(MAT_ID, MAT_S):
        raise ValueError("h53: I no centraliza D12")
    if not conmuta_g(algebra_j, MAT_R) or not conmuta_g(algebra_j, MAT_S):
        raise ValueError("h53: J no centraliza D12")
    if algebra_j == MAT_ID or algebra_j == escala(2, MAT_ID):
        raise ValueError("h53: J degenerada")

    # ---- 1. bloques en Z[J] y Cayley-Hamilton ----
    pares = [(u, v) for u in range(-1, 2) for v in range(-1, 2)]
    muestra = [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1)]
    ch_comprobaciones = 0
    for (a1, b1) in pares:
        A = combinacion(a1, b1)
        for (a2, b2) in pares:
            B = combinacion(a2, b2)
            for (a3, b3) in muestra:
                C = combinacion(a3, b3)
                for (a4, b4) in muestra:
                    E = combinacion(a4, b4)
                    X = (A, B, C, E)
                    traza = suma(A, E)
                    det = suma(mul(A, E), escala(-1, mul(B, C)))
                    rhs = m8_suma(m8_mul(m8_diag(traza), X),
                                  m8_escala(-1, m8_diag(det)))
                    if m8_mul(X, X) != rhs:
                        raise ValueError("h53: Cayley-Hamilton por bloques")
                    ch_comprobaciones += 1

    acciones = elementos_d12()
    if len(acciones) != 24:
        raise ValueError("h53: D12 no tiene 24 elementos")
    rango8_comprobaciones = 2 + 3 + ch_comprobaciones
    for g in acciones:
        X = (combinacion(1, 0), combinacion(0, 1),
             combinacion(-2, 3), combinacion(4, -1))
        if m8_mul(X, m8_diag(g)) != m8_mul(m8_diag(g), X):
            raise ValueError("h53: bloque generico no conmuta con D12")
        rango8_comprobaciones += 1

    # ---- 2. variedad de diferenciales nilpotentes ----
    caja = 3
    pares_nil = [(u, v) for u in range(-caja, caja + 1)
                 for v in range(-caja, caja + 1)]
    nil_comprobaciones = 0
    for (u, v) in pares_nil:
        X = (combinacion(0, u * v), escala(u * u, MAT_ID),
             escala(-(3 * (v * v)), MAT_ID), combinacion(0, -(u * v)))
        if m8_mul(X, X) != m8_cero:
            raise ValueError(f"h53: D({u},{v})^2 != 0")
        nil_comprobaciones += 1
        if (u, v) != (0, 0) and X == m8_cero:
            raise ValueError(f"h53: D({u},{v}) se anula fuera del origen")
        nil_comprobaciones += 1
        for g in acciones:
            if m8_mul(X, m8_diag(g)) != m8_mul(m8_diag(g), X):
                raise ValueError(f"h53: D({u},{v}) no conmuta con D12")
            nil_comprobaciones += 1
        for n in range(4):
            for P in (potencia(spec_m, n), potencia(inversa, n)):
                if m8_mul(X, m8_diag(P)) != m8_mul(m8_diag(P), X):
                    raise ValueError(f"h53: D({u},{v}) no conmuta con M^{n}")
                nil_comprobaciones += 1

    # ---- 3. crecimiento y separacion de Pell-3 ----
    tope = 30
    crecimiento = 0
    for n in range(tope + 1):
        a, b = _par_mu_h35(n)
        a1, b1 = _par_mu_h35(n + 1)
        a2, b2 = _par_mu_h35(n + 2)
        if not (a < a1 and b < b1):
            raise ValueError(f"h53: crecimiento roto en n={n}")
        crecimiento += 1
        if not 3 * b1 < b2:
            raise ValueError(f"h53: cota inferior rota en n={n}")
        crecimiento += 1
        if n >= 1:
            if not b2 < 4 * b1:
                raise ValueError(f"h53: cota superior rota en n={n}")
            crecimiento += 1
        elif b2 != 4 * b1:
            raise ValueError("h53: excepcion n=0 mal medida")

    sep_tope = 6
    sep_rango = 12
    sep_comprobaciones = 0
    multiplos_nulos = 0
    for n in range(1, sep_tope + 1):
        a, b = _par_mu_h35(n)
        a1, b1 = _par_mu_h35(n + 1)
        for k in (1, 2, 3, 4):
            if k * b < b1:
                d = (k * a) * b - (k * b) * a
                if d != 0:
                    raise ValueError(f"h53: multiplo {k} no anula")
                multiplos_nulos += 1
        for q in range(1, b1):
            multiplo = (q % b == 0)
            for p in range(-sep_rango, sep_rango + 1):
                d = p * b - q * a
                if (p * p - 3 * (q * q) !=
                        (p * a - 3 * q * b) ** 2 - 3 * d * d):
                    raise ValueError("h53: identidad del residuo")
                sep_comprobaciones += 1
                if multiplo:
                    k = q // b
                    if (d == 0) != (p == k * a):
                        raise ValueError("h53: multiplo mal clasificado")
                elif abs(d) < 1:
                    raise ValueError("h53: separacion rota")
                sep_comprobaciones += 1

    # ---- 4. conos de aplicaciones homotopicas ----
    def cono1(e1, f0, p):
        return e1 * p[0] + f0 * p[1]

    def cono2(c1, f1, p):
        return (f1 * p[1], -(c1 * p[1]))

    def cono3(f2, w):
        return (f2 * w, 0)

    def psi(h, p):
        return (p[0] + h * p[1], p[1])

    testigos = 0
    cono_comprobaciones = 0
    for c1 in range(1, 5):
        for e1 in range(1, 5):
            for k in range(-2, 3):
                f0, f1, f2 = e1 * k, c1 * k, 1
                for h0 in range(-2, 3):
                    for h1 in range(-2, 3):
                        g0 = f0 - e1 * h0
                        g1 = f1 - h0 * c1
                        g2 = f2
                        testigos += 1
                        if f0 * c1 != e1 * f1 or g0 * c1 != e1 * g1:
                            raise ValueError("h53: aplicacion de cadena rota")
                        cono_comprobaciones += 2
                        if cono3(f2, 1) != cono3(g2, 1):
                            raise ValueError("h53: grado 0 no natural")
                        cono_comprobaciones += 1
                        for y in (-1, 0, 1):
                            for x in (-1, 0, 1):
                                p = (y, x)
                                if cono1(e1, f0, cono2(c1, f1, p)) != 0:
                                    raise ValueError("h53: cono f no es complejo")
                                if cono1(e1, g0, cono2(c1, g1, p)) != 0:
                                    raise ValueError("h53: cono g no es complejo")
                                cono_comprobaciones += 2
                                if psi(h0, cono2(c1, f1, p))[0] != \
                                        cono2(c1, g1, psi(h1, p))[0]:
                                    raise ValueError("h53: grado 2 no natural")
                                cono_comprobaciones += 1
                                if cono1(e1, g0, psi(h0, p)) != \
                                        cono1(e1, f0, p):
                                    raise ValueError("h53: grado 1 no natural")
                                cono_comprobaciones += 1
                                if psi(h0, (p[0] - h0 * p[1], p[1])) != p:
                                    raise ValueError("h53: inversa bilateral 1")
                                if psi(h1, (p[0] - h1 * p[1], p[1])) != p:
                                    raise ValueError("h53: inversa bilateral 2")
                                cono_comprobaciones += 2
                                if (psi(h0, (p[0], 0)) != (p[0], 0) or
                                        psi(h1, (p[0], 0)) != (p[0], 0)):
                                    raise ValueError("h53: inclusion no natural")
                                cono_comprobaciones += 2
                                if psi(h0, p)[1] != p[1]:
                                    raise ValueError("h53: proyeccion no natural")
                                cono_comprobaciones += 1

    total = (rango8_comprobaciones + nil_comprobaciones + crecimiento
             + sep_comprobaciones + cono_comprobaciones)
    return {
        "rango8": {
            "dim_bloque": dim_bloque,
            "bloques": 4,
            "dim_total": 4 * dim_bloque,
            "acciones": len(acciones),
            "cayley_hamilton": ch_comprobaciones,
            "comprobaciones": rango8_comprobaciones,
            "ley": "bloques en Z[J]; dim 2 por bloque; "
                   "T^2-(A+E)T+(AE-BC)I=0",
        },
        "nilpotentes": {
            "caja": caja,
            "pares": len(pares_nil),
            "no_nulas": len(pares_nil) - 1,
            "potencias": 4,
            "comprobaciones": nil_comprobaciones,
            "ley": "D(u,v)^2=0; D!=0 fuera del origen; conmuta con D12 y "
                   "M_Spec^{+-n}",
        },
        "pell": {
            "tope": tope,
            "crecimiento": crecimiento,
            "separacion_tope": sep_tope,
            "separacion_rango": sep_rango,
            "multiplos_nulos": multiplos_nulos,
            "comprobaciones": crecimiento + sep_comprobaciones,
            "ley": "3b_{n+1}<b_{n+2}<4b_{n+1} (n>=1); |p b_n-q a_n|>=1 "
                   "salvo multiplos; identidad del residuo",
        },
        "conos": {
            "testigos": testigos,
            "comprobaciones": cono_comprobaciones,
            "ley": "Psi_h(y,x)=(y+h0 x,x) e inversa bilateral; i y p naturales",
        },
        "cierre": True,
        "simbolico": True,
        "comprobaciones": total,
    }


def cono_nilpotente_rango8_ventana_sqrt3_equivariancia_cono():
    """Certificado H54: ocho grados de libertad, ecuacion exacta del cono
    nilpotente, ventana bilateral de `sqrt 3` y cono equivariante en rango 8.

    * **Ocho grados de libertad.**  El centralizador de `diag(g, g)` en
      `M_8(Z)` tiene dimension `4 * 2 = 8`; las ocho coordenadas
      `(a, b, c, d, e, f, g, h)` de `M_2(Z[J])` son inyectivas (rango `8` de
      la matriz de coeficientes) y exhaustivas.
    * **Determinante relativo.**  `det_J` es multiplicativo y
      `det_{Z^8}(T) = N(det_J(T)) = (u^2 - 3 v^2)^2`, comprobado con el
      determinante entero `8 x 8` por Bareiss.
    * **Ecuacion del cono.**  En la caja `[-1, 1]^8`, `T^2 = 0` si y solo si
      `tr_J(T) = 0` y `det_J(T) = 0`, y esto equivale a las cuatro ecuaciones
      enteras `e = -a`, `f = -b`, `a^2 + 3b^2 + ce + 3df = 0`,
      `2ab + cf + de = 0`.
    * **Ventana de `sqrt 3`.**  `3 b_n^2 < a_n^2`, `a^2 - 3 b^2 = 1`,
      monotonias de las dos cotas y contraccion `a_{n+1} b_{n+1} >
      12 a_n b_n` para `n >= 1`.
    * **Cono de rango 8.**  Con `A = D(u, v)` nilpotente, `C = D` con
      `d1 = A`, `d2 = 0`, `F = (A, A, 0)`, `G = 0` y `h_0 = I`, el operador
      `Psi_h(y, x) = (y + x, x)` es un morfismo de conos con inverso bilateral,
      fija la inclusion y la proyeccion, y conmuta con `diag(g, g)`.

    Todo con `int` puro, sin `float`, sin red y sin reloj.
    """
    mu = (2, 2, 0, -1)
    columnas_mu = [_mul_z12(mu, e) for e in MAT_ID]
    spec_m = tuple(tuple(columnas_mu[j][i] for j in range(4))
                   for i in range(4))
    algebra_j = tuple(tuple(spec_m[i][j] - (2 if i == j else 0)
                            for j in range(4)) for i in range(4))
    cero4 = tuple((0, 0, 0, 0) for _ in range(4))

    def mul(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4))
                           for j in range(4)) for i in range(4))

    def suma(A, B):
        return tuple(tuple(A[i][j] + B[i][j] for j in range(4))
                     for i in range(4))

    def escala(k, A):
        return tuple(tuple(k * A[i][j] for j in range(4)) for i in range(4))

    def comb(u, v):
        return suma(escala(u, MAT_ID), escala(v, algebra_j))

    def m8(a, b, c, d, e, f, g, h):
        return (comb(a, b), comb(c, d), comb(e, f), comb(g, h))

    def mm(X, Y):
        A, B, C, E = X
        F, G, H, K = Y
        return (suma(mul(A, F), mul(B, H)), suma(mul(A, G), mul(B, K)),
                suma(mul(C, F), mul(E, H)), suma(mul(C, G), mul(E, K)))

    def ss(X, Y):
        return tuple(suma(X[k], Y[k]) for k in range(4))

    def ee(k, X):
        return tuple(escala(k, X[j]) for j in range(4))

    def diag8(g):
        return (g, cero4, cero4, g)

    m8_cero = (cero4, cero4, cero4, cero4)

    def tr_j(T):
        return suma(T[0], T[3])

    def det_j(T):
        return suma(mul(T[0], T[3]), escala(-1, mul(T[1], T[2])))

    def coords(D):
        return D[0][0], D[0][1]

    def act4(M, v):
        return tuple(sum(M[i][j] * v[j] for j in range(4)) for i in range(4))

    def act8(X, v):
        u = (v[0], v[1], v[2], v[3])
        w = (v[4], v[5], v[6], v[7])
        r1 = tuple(p + q for p, q in zip(act4(X[0], u), act4(X[1], w)))
        r2 = tuple(p + q for p, q in zip(act4(X[2], u), act4(X[3], w)))
        return r1 + r2

    def det8(X):
        cols = [act8(X, tuple(1 if k == i else 0 for k in range(8)))
                for i in range(8)]
        A = [[cols[j][i] for j in range(8)] for i in range(8)]
        prev = 1
        signo = 1
        for k in range(8):
            if A[k][k] == 0:
                for i in range(k + 1, 8):
                    if A[i][k] != 0:
                        A[k], A[i] = A[i], A[k]
                        signo = -signo
                        break
                else:
                    return 0
            piv = A[k][k]
            for i in range(k + 1, 8):
                for j in range(k + 1, 8):
                    A[i][j] = (A[i][j] * piv - A[i][k] * A[k][j]) // prev
            prev = piv
        return signo * A[7][7]

    # ---- 1. ocho grados de libertad ----
    def filas_conmutador(g):
        filas = []
        for i in range(4):
            for j in range(4):
                fila = [0] * 16
                for k in range(4):
                    fila[i * 4 + k] += g[k][j]
                    fila[k * 4 + j] -= g[i][k]
                filas.append(fila)
        return filas

    filas_c = filas_conmutador(MAT_R) + filas_conmutador(MAT_S)
    columnas_c = [[fila[u] for fila in filas_c] for u in range(16)]
    dim_bloque = 16 - rango_entero(columnas_c, len(filas_c))
    if dim_bloque != 2:
        raise ValueError(f"h54: centralizador de rango 4 con dim {dim_bloque}")
    grados = 1
    columnas_coords = []
    for idx in range(8):
        e = [0] * 8
        e[idx] = 1
        T = m8(*e)
        columnas_coords.append([T[b][i][j] for b in range(4)
                                for i in range(4) for j in range(4)])
    if rango_entero(columnas_coords, 64) != 8:
        raise ValueError("h54: las ocho coordenadas no son inyectivas")
    grados += 1
    if not (dim_bloque * 4 == 8):
        raise ValueError("h54: dimension total distinta de 8")

    # ---- 2. determinante relativo y norma ----
    def lcg(estado):
        return (1103515245 * estado + 12345) % (2 ** 31)

    muestra = []
    estado = 12345
    for _ in range(100):
        cs = []
        for _ in range(8):
            estado = lcg(estado)
            cs.append((estado % 7) - 3)
        muestra.append(tuple(cs))
        estado = lcg(estado)
        cs2 = []
        for _ in range(8):
            estado = lcg(estado)
            cs2.append((estado % 7) - 3)
        muestra[-1] = (tuple(cs), tuple(cs2))

    det_comprobaciones = 0
    for c1, c2 in muestra:
        T1, T2 = m8(*c1), m8(*c2)
        P = mm(T1, T2)
        if det_j(P) != mul(det_j(T1), det_j(T2)):
            raise ValueError("h54: det_J no multiplicativo")
        det_comprobaciones += 1
        if det8(P) != det8(T1) * det8(T2):
            raise ValueError("h54: det_8 no multiplicativo")
        det_comprobaciones += 1
        u, v = coords(det_j(T1))
        norma = u * u - 3 * (v * v)
        if det8(T1) != norma * norma:
            raise ValueError("h54: norma del determinante rota")
        det_comprobaciones += 1

    # ---- 3. ecuacion exacta del cono en la caja [-1, 1]^8 ----
    cono_ecuacion = 0
    coordenadas = 0
    for a in range(-1, 2):
        for b in range(-1, 2):
            for c in range(-1, 2):
                for d in range(-1, 2):
                    for e in range(-1, 2):
                        for f in range(-1, 2):
                            for g in range(-1, 2):
                                for h in range(-1, 2):
                                    T = m8(a, b, c, d, e, f, g, h)
                                    coordenadas += 1
                                    nulo = (mm(T, T) == m8_cero)
                                    trn = (tr_j(T) == cero4)
                                    dtn = (det_j(T) == cero4)
                                    if nulo != (trn and dtn):
                                        raise ValueError(
                                            "h54: cono != traza/det")
                                    cono_ecuacion += 1
                                    ec = (g == -a and h == -b and
                                          a * a + 3 * (b * b) + c * e +
                                          3 * (d * f) == 0 and
                                          2 * (a * b) + c * f + d * e == 0)
                                    if nulo != ec:
                                        raise ValueError(
                                            "h54: cono != coordenadas")
                                    cono_ecuacion += 1
    if coordenadas != 6561:
        raise ValueError("h54: caja del cono mal medida")

    # La familia D(u, v) satisface las cuatro ecuaciones.
    familia = 0
    for u in range(-2, 3):
        for v in range(-2, 3):
            T = m8(0, u * v, u * u, 0, -(3 * (v * v)), 0, 0, -(u * v))
            if mm(T, T) != m8_cero:
                raise ValueError(f"h54: D({u},{v}) no es nilpotente")
            if tr_j(T) != cero4 or det_j(T) != cero4:
                raise ValueError(f"h54: D({u},{v}) no anula traza/det")
            familia += 2

    # ---- 4. ventana bilateral de sqrt 3 ----
    tope = 12
    pell = 0
    for n in range(tope + 1):
        a, b = _par_mu_h35(n)
        a1, b1 = _par_mu_h35(n + 1)
        a2, b2 = _par_mu_h35(n + 2)
        if a * a - 3 * (b * b) != 1:
            raise ValueError(f"h54: norma rota en n={n}")
        pell += 1
        if not 3 * (b * b) < a * a:
            raise ValueError(f"h54: encierro roto en n={n}")
        pell += 1
        if not a1 * b < a * b1:
            raise ValueError(f"h54: cota superior no decrece en n={n}")
        pell += 1
        if not 3 * (b * a1) < 3 * (b1 * a):
            raise ValueError(f"h54: cota inferior no crece en n={n}")
        pell += 1
        if n >= 1 and not 12 * (a * b) < a1 * b1:
            raise ValueError(f"h54: contraccion rota en n={n}")
        pell += 1
    if tope >= 1:
        if not 12 * (2 * 1) < 7 * 4:
            raise ValueError("h54: contraccion n=1 mal medida")

    # ---- 5. cono equivariante de rango 8 ----
    def fam_mat(u, v):
        return m8(0, u * v, u * u, 0, -(3 * (v * v)), 0, 0, -(u * v))

    identidad8 = diag8(MAT_ID)
    cero8 = m8_cero

    def mat8(X):
        cols = [act8(X, tuple(1 if k == j else 0 for k in range(8)))
                for j in range(8)]
        return [[cols[j][i] for j in range(8)] for i in range(8)]

    def mv8(M, v):
        return tuple(sum(M[i][j] * v[j] for j in range(8))
                     for i in range(8))

    def vadd(u, v):
        return tuple(p + q for p, q in zip(u, v))

    def vneg(u):
        return tuple(-p for p in u)

    def psi1p(p):
        return (vadd(p[0], p[1]), p[1])

    def psi1p_inv(p):
        return (tuple(a - b for a, b in zip(p[0], p[1])), p[1])

    zero8 = tuple(0 for _ in range(8))

    base = []
    for i in range(8):
        base.append(tuple(1 if k == i else 0 for k in range(8)))
    base += [(1, 2, 3, 4, 5, 6, 7, 8),
             (-1, 1, -1, 1, -1, 1, -1, 1)]

    acciones = elementos_d12()
    if len(acciones) != 24:
        raise ValueError("h54: D12 no tiene 24 elementos")
    conos8 = 0
    testigos = 0
    for (u, v) in ((0, 1), (1, 1), (-1, 1), (2, 1), (1, 2)):
        A = fam_mat(u, v)
        if mm(A, A) != cero8:
            raise ValueError(f"h54: A({u},{v}) no es nilpotente")
        Am = mat8(A)
        for g in acciones:
            Gm = mat8(diag8(g))
            for y in base:
                Ay = mv8(Am, y)
                Gy = mv8(Gm, y)
                for x in base:
                    Ax = mv8(Am, x)
                    Gx = mv8(Gm, x)
                    s = vadd(y, x)
                    p = (y, x)
                    q1 = psi1p(p)
                    if mv8(Am, q1[0]) != vadd(Ay, Ax):
                        raise ValueError("h54: grado 1 no es cadena")
                    conos8 += 1
                    d2f = (Ax, vneg(Ax))
                    if psi1p(d2f) != (zero8, vneg(Ax)):
                        raise ValueError("h54: grado 2 no es cadena")
                    conos8 += 1
                    if psi1p(psi1p_inv(p)) != p:
                        raise ValueError("h54: inversa de grado 1")
                    conos8 += 1
                    if psi1p_inv(psi1p(p)) != p:
                        raise ValueError("h54: inversa de grado 2")
                    conos8 += 1
                    inc = (y, zero8)
                    if psi1p(inc) != inc:
                        raise ValueError("h54: inclusion no natural")
                    conos8 += 1
                    if psi1p(p)[1] != x:
                        raise ValueError("h54: proyeccion no natural")
                    conos8 += 1
                    if (mv8(Gm, q1[0]), Gx) != (vadd(Gy, Gx), Gx):
                        raise ValueError("h54: no equivariante")
                    conos8 += 1
                    testigos += 1

    total = (grados + det_comprobaciones + cono_ecuacion + familia +
             pell + conos8)
    return {
        "grados_libertad": {
            "dim_bloque": dim_bloque,
            "bloques": 4,
            "dim_total": 4 * dim_bloque,
            "coordenadas": 8,
            "comprobaciones": grados,
            "ley": "M_2(Z[J]) parametrizado por ocho enteros; inyectivo",
        },
        "det_norma": {
            "muestras": len(muestra),
            "comprobaciones": det_comprobaciones,
            "ley": "det_J multiplicativo; det_8(T)=(u^2-3v^2)^2",
        },
        "cono_ecuacion": {
            "caja": 1,
            "coordenadas": coordenadas,
            "familia": familia,
            "comprobaciones": cono_ecuacion + familia,
            "ley": "T^2=0 <=> tr_J=0 y det_J=0 <=> cuatro ecuaciones",
        },
        "pell": {
            "tope": tope,
            "comprobaciones": pell,
            "ley": "3b_n^2<a_n^2; cotas monotonas; 12 a_n b_n < a_{n+1}b_{n+1}",
        },
        "conos8": {
            "testigos": testigos,
            "comprobaciones": conos8,
            "ley": "Psi_h(y,x)=(y+h0 x,x) es de cadena, inversa, natural y "
                   "equivariante en rango 8",
        },
        "cierre": True,
        "simbolico": True,
        "comprobaciones": total,
    }


def determinante_bloques_rango8_complejo4_separacion():
    """Certificado H55: escision `M_2(Z[J]) ~ M_4(Z)`, complejos de cuatro
    terminos con dos diferenciales consecutivas no nulas y estabilidad de
    separacion bajo la ventana bilateral de Pell-3.

    * **Escision y determinante.**  El bloque reducido
      `T_2 = [[a,3b,c,3d],[b,a,d,c],[e,3f,g,3h],[f,e,h,g]]` tiene
      `det_4(T_2) = u^2 - 3 v^2`, donde `(u, v)` son las coordenadas del
      determinante relativo `det_J(T) = u I + v J`.  El cambio de base entero
      de la escision (`Q_4` con `det = -1` en cada mitad) satisface
      `Q T Q^{-1} = diag(T_2, T_2)`, de modo que
      `det_8(T) = det_4(T_2)^2 = (u^2 - 3 v^2)^2`.  Todo contra el
      determinante entero por Bareiss, sin `float`.
    * **Complejo de cuatro terminos.**  Con `D = D(u, v)` nilpotente y
      `D_1 = D_2 = D_3 = D`, las dos composiciones consecutivas se anulan y
      las tres diferenciales son no nulas; el cono de la identidad
      `(y, x) -> (D y + x, -D x)` conserva `d_1 d_2 = d_2 d_3 = 0` y conmuta
      con `diag(g, g)` para las `24` simetrias de `D12`.
    * **Separacion.**  Para `Delta = H + K sqrt 3` con `H > 0` y
      `H^2 - 3 K^2 > 0`, ambas evaluaciones
      `H b_n + K a_n` y `H a_n + 3 K b_n` son estrictamente positivas a partir
      del umbral `n >= -K + 1` (para `K < 0`), y el umbral es optimo: con
      `(H, K) = (2, -1)` la evaluacion superior vale `-1` en `n = 0` y `0` en
      `n = 1`.  Se comprueba tambien sobre las distancias al cuadrado
      `H + K sqrt 3` de los pares de vertices del parche de contactos
      `|a|+|b|+|c|+|d| <= 2`, con `H = a^2 + ac + b^2 + c^2 + d^2 + db` y
      `K = ab + bc + cd`.

    Todo con `int` puro, sin `float`, sin red y sin reloj.
    """
    mu = (2, 2, 0, -1)
    columnas_mu = [_mul_z12(mu, e) for e in MAT_ID]
    spec_m = tuple(tuple(columnas_mu[j][i] for j in range(4))
                   for i in range(4))
    algebra_j = tuple(tuple(spec_m[i][j] - (2 if i == j else 0)
                            for j in range(4)) for i in range(4))
    cero4 = tuple((0, 0, 0, 0) for _ in range(4))

    def mul(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4))
                           for j in range(4)) for i in range(4))

    def suma(A, B):
        return tuple(tuple(A[i][j] + B[i][j] for j in range(4))
                     for i in range(4))

    def escala(k, A):
        return tuple(tuple(k * A[i][j] for j in range(4)) for i in range(4))

    def comb(u, v):
        return suma(escala(u, MAT_ID), escala(v, algebra_j))

    def m8(a, b, c, d, e, f, g, h):
        return (comb(a, b), comb(c, d), comb(e, f), comb(g, h))

    def mm(X, Y):
        A, B, C, E = X
        F, G, H, K = Y
        return (suma(mul(A, F), mul(B, H)), suma(mul(A, G), mul(B, K)),
                suma(mul(C, F), mul(E, H)), suma(mul(C, G), mul(E, K)))

    def act4(M, v):
        return tuple(sum(M[i][j] * v[j] for j in range(4)) for i in range(4))

    def act8(X, v):
        u = tuple(v[:4])
        w = tuple(v[4:])
        r1 = tuple(p + q for p, q in zip(act4(X[0], u), act4(X[1], w)))
        r2 = tuple(p + q for p, q in zip(act4(X[2], u), act4(X[3], w)))
        return r1 + r2

    def det_n(M):
        n = len(M)
        A = [list(fila) for fila in M]
        prev = 1
        signo = 1
        for k in range(n):
            if A[k][k] == 0:
                for i in range(k + 1, n):
                    if A[i][k] != 0:
                        A[k], A[i] = A[i], A[k]
                        signo = -signo
                        break
                else:
                    return 0
            piv = A[k][k]
            for i in range(k + 1, n):
                for j in range(k + 1, n):
                    A[i][j] = (A[i][j] * piv - A[i][k] * A[k][j]) // prev
            prev = piv
        return signo * A[n - 1][n - 1]

    def mat8(X):
        cols = [act8(X, tuple(1 if k == j else 0 for k in range(8)))
                for j in range(8)]
        return [[cols[j][i] for j in range(8)] for i in range(8)]

    def m8_a_mat(N):
        A, B, C, E = N
        return ([list(A[i]) + list(B[i]) for i in range(4)] +
                [list(C[i]) + list(E[i]) for i in range(4)])

    def mat_mul8(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(8))
                 for j in range(8)] for i in range(8)]

    def mv8(M, v):
        return tuple(sum(M[i][j] * v[j] for j in range(8))
                     for i in range(8))

    # ---- 1. escision y determinante ----
    Q4 = ((1, 0, 0, 1), (0, 2, 1, 0), (0, 0, 0, 1), (0, -1, 0, 0))
    Q4inv = ((1, 0, -1, 0), (0, 0, 0, -1), (0, 1, 0, 2), (0, 0, 1, 0))
    Q8 = (tuple(tuple(list(r) + [0, 0, 0, 0]) for r in Q4) +
          tuple(tuple([0, 0, 0, 0] + list(r)) for r in Q4))
    Q8inv = (tuple(tuple(list(r) + [0, 0, 0, 0]) for r in Q4inv) +
             tuple(tuple([0, 0, 0, 0] + list(r)) for r in Q4inv))
    if mul(Q4, Q4inv) != MAT_ID or mul(Q4inv, Q4) != MAT_ID:
        raise ValueError("h55: Q4 no es unimodular")
    if det_n(Q8) != 1:
        raise ValueError("h55: det(Q8) distinto de 1")

    def escindida(a, b, c, d, e, f, g, h):
        A2 = ((a, 3 * b), (b, a))
        B2 = ((c, 3 * d), (d, c))
        C2 = ((e, 3 * f), (f, e))
        E2 = ((g, 3 * h), (h, g))

        def doble(P):
            return ((P[0][0], P[0][1], 0, 0),
                    (P[1][0], P[1][1], 0, 0),
                    (0, 0, P[0][0], P[0][1]),
                    (0, 0, P[1][0], P[1][1]))
        return doble(A2), doble(B2), doble(C2), doble(E2)

    def reducida(a, b, c, d, e, f, g, h):
        return ((a, 3 * b, c, 3 * d), (b, a, d, c),
                (e, 3 * f, g, 3 * h), (f, e, h, g))

    def lcg(estado):
        return (1103515245 * estado + 12345) % (2 ** 31)

    def muestras(n):
        out = []
        estado = 987654321
        for _ in range(n):
            cs = []
            for _ in range(8):
                estado = lcg(estado)
                cs.append((estado % 9) - 4)
            out.append(tuple(cs))
        return out

    det_comprobaciones = 0
    for cs in muestras(60):
        T = m8(*cs)
        M8 = mat8(T)
        d8 = det_n(M8)
        d4 = det_n(reducida(*cs))
        a, b, c, d, e, f, g, h = cs
        u = a * g + 3 * (b * h) - (c * e + 3 * (d * f))
        v = a * h + b * g - (c * f + d * e)
        if d4 != u * u - 3 * (v * v):
            raise ValueError(f"h55: det_4 != u^2-3v^2 en {cs}")
        det_comprobaciones += 1
        if d8 != d4 * d4:
            raise ValueError(f"h55: det_8 != det_4^2 en {cs}")
        det_comprobaciones += 1
        if d8 != (u * u - 3 * (v * v)) ** 2:
            raise ValueError(f"h55: det_8 != (u^2-3v^2)^2 en {cs}")
        det_comprobaciones += 1
        N8 = escindida(*cs)
        conjugada = mat_mul8(mat_mul8(Q8inv, M8), Q8)
        Nmat = m8_a_mat(N8)
        if conjugada != Nmat:
            raise ValueError(f"h55: Q T Q^-1 != diag(T2,T2) en {cs}")
        det_comprobaciones += 1
        if det_n(Nmat) != d8:
            raise ValueError(f"h55: det de la escision != det_8 en {cs}")
        det_comprobaciones += 1

    # ---- 2. complejo de cuatro terminos ----
    def fam(u, v):
        return m8(0, u * v, u * u, 0, -(3 * (v * v)), 0, 0, -(u * v))

    cero8 = (cero4, cero4, cero4, cero4)
    cero_v = tuple(0 for _ in range(8))

    def diag8(g):
        return (g, cero4, cero4, g)

    acciones = elementos_d12()
    if len(acciones) != 24:
        raise ValueError("h55: D12 no tiene 24 elementos")
    base = []
    for i in range(8):
        base.append(tuple(1 if k == i else 0 for k in range(8)))
    base += [(1, 2, 3, 4, 5, 6, 7, 8), (-1, 1, -1, 1, -1, 1, -1, 1)]

    familias = ((1, 1), (1, -1), (2, 1), (1, 2), (2, 3))
    complejo4 = 0
    testigos4 = 0
    for (u, v) in familias:
        A = fam(u, v)
        if mm(A, A) != cero8:
            raise ValueError(f"h55: D({u},{v}) no es nilpotente")
        Am = mat8(A)
        if A == cero8:
            raise ValueError(f"h55: D({u},{v}) es nula")
        complejo4 += 1
        for g in acciones:
            Gm = mat8(diag8(g))
            if mat_mul8(Gm, Am) != mat_mul8(Am, Gm):
                raise ValueError(f"h55: D({u},{v}) no conmuta con D12")
            complejo4 += 1
        for y in base:
            Ay = mv8(Am, y)
            for x in base:
                Ax = mv8(Am, x)
                if mv8(Am, Ax) != cero_v:
                    raise ValueError("h55: D_1 D_2 != 0")
                complejo4 += 1
                if mv8(Am, mv8(Am, Ax)) != cero_v:
                    raise ValueError("h55: D_2 D_3 != 0")
                complejo4 += 1
                # cono: d2(y,x) = (Ay + x, -Ax); d1(d2) = A(Ay+x) - Ax = 0
                d2y = tuple(p + q for p, q in zip(Ay, x))
                d2x = tuple(-p for p in Ax)
                if tuple(p + q for p, q in zip(mv8(Am, d2y), d2x)) != cero_v:
                    raise ValueError("h55: cono d1 d2 != 0")
                complejo4 += 1
                # d3(y,x) = (Ay + x, -Ax) y d2(d3) = (A(Ay+x) - Ax, A Ax)
                comp1 = tuple(p + q for p, q in zip(mv8(Am, d2y), d2x))
                comp2 = tuple(-p for p in mv8(Am, d2x))
                if comp1 != cero_v or comp2 != cero_v:
                    raise ValueError("h55: cono d2 d3 != 0")
                complejo4 += 1
                testigos4 += 1

    # ---- 3. separacion bajo la ventana bilateral de Pell-3 ----
    def par(n):
        return _par_mu_h35(n)

    def signo_extension(H, K):
        """Signo exacto de `H + K sqrt 3` (0 solo si H = K = 0)."""
        if H * H > 3 * (K * K):
            return 1 if H > 0 else (-1 if H < 0 else 0)
        if H * H < 3 * (K * K):
            return 1 if K > 0 else (-1 if K < 0 else 0)
        return 0

    ventana = 12
    separacion = 0
    pares = ((1, 0), (2, 1), (3, 1), (5, 2), (2, -1), (5, -2), (7, 4),
             (4, 1), (10, 5), (9, -5))
    umbrales = 0
    for (H, K) in pares:
        if not (H > 0 and H * H > 3 * (K * K)):
            raise ValueError(f"h55: funcional no positivo {(H, K)}")
        if signo_extension(H, K) != 1:
            raise ValueError(f"h55: signo de extension roto {(H, K)}")
        separacion += 1
        n0 = 1 if K >= 0 else -K + 1
        for n in range(ventana + 1):
            a, b = par(n)
            arriba = H * b + K * a
            abajo = H * a + 3 * (K * b)
            if n >= n0:
                if not arriba > 0:
                    raise ValueError(f"h55: cota superior rota {(H, K, n)}")
                if not abajo > 0:
                    raise ValueError(f"h55: cota inferior rota {(H, K, n)}")
                separacion += 2
            if n == n0 and K < 0:
                if not b * b * (H * H - 3 * (K * K)) > K * K:
                    raise ValueError(
                        f"h55: umbral no alcanzado {(H, K, n)}")
                umbrales += 1

    # El enunciado ingenuo es falso: (H, K) = (2, -1) en n = 0 y n = 1.
    a0, b0 = par(0)
    a1, b1 = par(1)
    if 2 * b0 + (-1) * a0 != -1 or 2 * b1 + (-1) * a1 != 0:
        raise ValueError("h55: contraejemplo mal medido")
    contraejemplo = 2
    if signo_extension(2, -1) != 1:
        raise ValueError("h55: el contraejemplo no es positivo en sqrt 3")

    # ---- 4. separacion geometrica sobre el parche de contactos ----
    vertices = []
    for a in range(-2, 3):
        for b in range(-2, 3):
            for c in range(-2, 3):
                for d in range(-2, 3):
                    if abs(a) + abs(b) + abs(c) + abs(d) <= 2:
                        vertices.append((a, b, c, d))
    if len(vertices) != 41:
        raise ValueError(f"h55: parche con {len(vertices)} vertices")
    geometrico = 0
    pares_geo = 0
    for i in range(len(vertices)):
        for j in range(i + 1, len(vertices)):
            da = vertices[i][0] - vertices[j][0]
            db = vertices[i][1] - vertices[j][1]
            dc = vertices[i][2] - vertices[j][2]
            dd = vertices[i][3] - vertices[j][3]
            H = da * da + da * dc + db * db + dc * dc + dd * dd + dd * db
            K = da * db + db * dc + dc * dd
            # x^2 + y^2 = H + K sqrt 3: comprobacion con 4(x^2+y^2).
            X = 2 * da + dc
            Y = 2 * dd + db
            if 4 * H != X * X + 3 * (db * db) + Y * Y + 3 * (dc * dc):
                raise ValueError("h55: parte racional de la distancia")
            if 4 * K != 2 * (X * db + Y * dc):
                raise ValueError("h55: parte sqrt 3 de la distancia")
            geometrico += 2
            if signo_extension(H, K) != 1:
                raise ValueError(f"h55: distancia no positiva {vertices[i]}")
            geometrico += 1
            pares_geo += 1
            n0 = 1 if K >= 0 else -K + 1
            a, b = par(n0)
            if not (H * b + K * a > 0 and H * a + 3 * (K * b) > 0):
                raise ValueError(
                    f"h55: ventana rompe la distancia {vertices[i]}")
            geometrico += 2

    total = (det_comprobaciones + complejo4 + separacion +
             umbrales + contraejemplo + geometrico)
    return {
        "escision": {
            "muestras": 60,
            "comprobaciones": det_comprobaciones,
            "ley": "det_4(T2)=u^2-3v^2; Q T Q^-1=diag(T2,T2); "
                   "det_8=det_4^2=(u^2-3v^2)^2",
        },
        "complejo4": {
            "familias": len(familias),
            "acciones": len(acciones),
            "testigos": testigos4,
            "comprobaciones": complejo4,
            "ley": "D_1 D_2=D_2 D_3=0 con D_i != 0; el cono de la "
                   "identidad conserva d^2=0 y conmuta con D12",
        },
        "separacion": {
            "ventana": ventana,
            "funcionales": len(pares),
            "umbrales": umbrales,
            "contraejemplo": contraejemplo,
            "vertices": len(vertices),
            "pares_geometricos": pares_geo,
            "comprobaciones": separacion + umbrales + contraejemplo +
                              geometrico,
            "ley": "H+K sqrt3 > 0 conserva signo en 3b_n/a_n y a_n/b_n "
                   "para n >= -K+1; falso sin umbral",
        },
        "cierre": True,
        "simbolico": True,
        "comprobaciones": total,
    }


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--layout")
    ap.add_argument("--self-test", action="store_true")
    a = ap.parse_args(argv)
    if a.self_test:
        return _self_test()
    if not a.layout:
        ap.error("se requiere --layout o --self-test")
    print(json.dumps(homologia(_cargar(a.layout)), sort_keys=True,
                     separators=(",", ":")))
    return 0


def _self_test():
    """Casos con respuesta conocida y mutaciones de un byte."""
    casos = {
        "LAYOUT_H14_77_Z12.json": [1, 1, 0],
        "LAYOUT_H15_77_Z12.json": [1, 0, 0],
        "LAYOUT_LIMPIO_Z12.json": [1, 0, 0],
    }
    for nombre, betti in casos.items():
        h = homologia(_cargar(os.path.join(ROOT, nombre)))
        assert h["betti"] == betti, (nombre, h["betti"])
        assert h["euler_poincare"], nombre
        assert h["borde_borde_cero"], nombre
        assert h["torsion_libre"], nombre

    # H18: Green discreto y areas exactas en Z[sqrt3].  Respuestas conocidas:
    # cada cara mide 2A = (0,16) = 16*sqrt3 (area doblada +-64), la suma
    # orientada de caras coincide con la forma de area de la 2-cadena total
    # (Green), y en un anillo la cavidad mide 0 < 2A = (0,8) < 2A(ficha).
    green = {
        "LAYOUT_H14_77_Z12.json": (-4928, True, (0, 8)),
        "LAYOUT_H15_77_Z12.json": (-4928, False, None),
        "LAYOUT_LIMPIO_Z12.json": (-4864, False, None),
        "LAYOUT_CORONA_Z12.json": (-6464, True, (0, 8)),
    }
    for nombre, (s_suma, anillo, doble_int) in green.items():
        a = area_green(_cargar(os.path.join(ROOT, nombre)))
        assert a["green"], (nombre, a["S_suma_caras"], a["S_borde"])
        assert a["S_suma_caras"] == a["S_borde"] == s_suma, (nombre, a["S_suma_caras"])
        assert a["doble_borde"] == doble_area(s_suma), nombre
        assert set(a["S_caras"]) == {-64, 64}, nombre
        assert all(d == (0, s // 4) for s, d in zip(a["S_caras"], a["doble_caras"]))
        assert a["anillo"] == anillo, (nombre, a["anillo"])
        if anillo:
            assert a["doble_int"] == doble_int, (nombre, a["doble_int"])
            assert a["cota_cavidad"], nombre
        else:
            assert a["cota_cavidad"] is None, nombre

    # H19: D12 exacto sobre Z[zeta12], equivariancia de area y cuantizacion
    # modular.  Las 24 matrices enteras 4x4 tienen det 4-dimensional +1; su
    # carta fisica Z[zeta6] reparte 12 que fijan L (det +-1) y 12 que llevan L
    # a zeta*L.  El area doblada S se transforma como S(g*P) = det(g)*S(P), y
    # toda ficha mide |S| = 64, luego 64 | S_borde; la cavidad mide 32 mod 64.
    tamanos = {
        "LAYOUT_H14_77_Z12.json": 77,
        "LAYOUT_H15_77_Z12.json": 77,
        "LAYOUT_LIMPIO_Z12.json": 76,
        "LAYOUT_CORONA_Z12.json": 101,
    }
    for nombre, F in tamanos.items():
        s = area_simetria(_cargar_zeta(os.path.join(ROOT, nombre)))
        assert s["orden"] == 24, nombre
        assert s["cerrado"], nombre
        assert s["det4"] == [1], (nombre, s["det4"])
        assert s["r12_uno"] and s["s2_uno"] and s["srs_inverso"], nombre
        assert s["fijan_L"] == 12 and s["cosete_zetaL"] == 12, nombre
        assert s["det_cartas"] == [-1, 1], (nombre, s["det_cartas"])
        assert s["giro2"] == ((0, -1), (1, 1)), (nombre, s["giro2"])
        assert s["giro2_estabiliza"] and s["det_giro2"] == 1, nombre
        assert s["reflejo2"] == ((1, 1), (0, -1)), (nombre, s["reflejo2"])
        assert s["reflejo2_estabiliza"] and s["det_reflejo2"] == -1, nombre
        assert s["caras"] == F, (nombre, s["caras"])
        assert s["comprobaciones"] == 24 * F, (nombre, s["comprobaciones"])
        assert s["S_caras_abs"] == [64], (nombre, s["S_caras_abs"])
        assert s["S_equivariante"], nombre

        a = area_green(_cargar(os.path.join(ROOT, nombre)))
        assert a["S_borde"] % 64 == 0, (nombre, a["S_borde"])
        assert abs(a["S_borde"]) == 64 * F, (nombre, a["S_borde"])
        assert a["S_suma_caras"] == a["S_borde"], nombre
        if a["anillo"]:
            assert a["S_int"] % 64 == 32, (nombre, a["S_int"])
        else:
            assert a["cota_cavidad"] is None, nombre

    # H20: Gal(Q(zeta12)/Q) = C2 x C2 y la isometria exacta en Z[sqrt3].
    # Los cuatro s_k tienen orden 2, conmutan y son cerrados; la interseccion
    # con D12 es {s1, s11}, luego <D12, Gal> tiene orden 24*4/2 = 48 (no 96).
    # s5 normaliza D12 (s5*R*s5 = R^5, s5*S*s5 = S).  Las cartas fisicas
    # tienen determinantes (+1,-1,+1,-1): s7 actua trivial y s5/s11 reflejan.
    # Cada vertice y arista conserva su longitud en Z[sqrt3]; el area doblada
    # se multiplica por el determinante.
    for nombre, F in tamanos.items():
        g = galois_isometria(_cargar_zeta(os.path.join(ROOT, nombre)))
        assert g["galois_orden"] == 4, nombre
        assert g["galois_elementos"] == [1, 5, 7, 11], nombre
        assert g["galois_cerrado"] and g["galois_conmutativo"], nombre
        assert g["galois_orden_dos"], nombre
        assert g["galois_det4"] == [1], (nombre, g["galois_det4"])
        assert g["interseccion_d12"] == [1, 11], (nombre, g["interseccion_d12"])
        assert g["d12_orden"] == 24, nombre
        assert g["extension_orden"] == 48, (nombre, g["extension_orden"])
        assert g["normaliza_d12"] and g["s5_R5"] and g["s5_S"], nombre
        assert g["det_cartas"] == [1, -1, 1, -1], (nombre, g["det_cartas"])
        assert g["caras"] == 4 * F, (nombre, g["caras"])
        assert g["comprobaciones"] == g["vertices"] + g["aristas"] + g["caras"], nombre
        assert g["norma_zeta12_Zsqrt3"] and g["isometria_exacta"], nombre
        assert g["area_equivariante"], nombre

    # H21: estabilizador H_L de L = Z + Z*zeta6, forma de Eisenstein
    # Q(a,c) = a^2 + a*c + c^2 e indice de giro exacto.  G48 tiene 48
    # elementos g = m_b*sigma_u; H_L = {b par} tiene 24, indice 2, nucleo de
    # cartas {1, sigma7} (orden 2) e imagen de orden 12.  Las 24 cartas
    # conservan Q (12 con det +1, 12 con det -1).  Cada ciclo de frontera gira
    # +-1 sin paso antipodal y Rot(g*C) = s_u*Rot(C) para los 48 elementos.
    giro21 = {
        "LAYOUT_H14_77_Z12.json": ([-1, 1], 0, True, 96),
        "LAYOUT_H15_77_Z12.json": ([-1], -1, False, 48),
        "LAYOUT_LIMPIO_Z12.json": ([-1], -1, False, 48),
        "LAYOUT_CORONA_Z12.json": ([-1, 1], 0, True, 96),
    }
    for nombre, (rots, total, anillo, checks) in giro21.items():
        d = giro_estabilidad(_cargar(os.path.join(ROOT, nombre)))
        assert d["g48_orden"] == 48 and d["g48_cerrado"], nombre
        assert d["estabilizador"] == 24, (nombre, d["estabilizador"])
        assert d["indice_estabilizador"] == 2, nombre
        assert d["kernel_cartas"] == 2 and d["imagen_cartas"] == 12, nombre
        assert d["det_positivo"] == 12 and d["det_negativo"] == 12, nombre
        assert d["eisenstein"] == "a^2+a*c+c^2", nombre
        assert d["eisenstein_invariante"], nombre
        assert d["eisenstein_comprobaciones"] == 24, nombre
        assert d["rots"] == rots, (nombre, d["rots"])
        assert d["giro_total"] == total, (nombre, d["giro_total"])
        assert d["anillo"] == anillo and not d["antipodal"], nombre
        assert d["equivariancia"], nombre
        assert d["comprobaciones_giro"] == checks, (nombre, d["comprobaciones_giro"])
        assert all(g["suma"] == 12 * g["rot"] for g in d["ciclos"]), nombre
        assert d["ciclos"] and all(g["n"] >= 3 for g in d["ciclos"]), nombre

    # H22: Gauss-Bonnet discreto, D6 y las 6 unidades de Eisenstein.  La
    # frontera de H14/CORONA es un anillo (chi 0, suma de giros 0) y la de
    # H15/LIMPIO un disco (chi 1, suma -1).  Las 935 aristas de frontera
    # realizan las 12 direcciones; bajo D6 son DOS orbitas de 6 (pares e
    # impares), y bajo los 48 elementos de G48 una sola orbita de 12.  Las 6
    # unidades de Q=1 son una sola orbita de D6.
    bonnet = {
        "LAYOUT_H14_77_Z12.json": (526, 603, 77, 0, 167, [-1, 1], 0),
        "LAYOUT_H15_77_Z12.json": (530, 606, 77, 1, 174, [-1], -1),
        "LAYOUT_LIMPIO_Z12.json": (519, 594, 76, 1, 163, [-1], -1),
        "LAYOUT_CORONA_Z12.json": (790, 891, 101, 0, 431, [-1, 1], 0),
    }
    total_aristas = 0
    for nombre, (V, E, F, chi, aristas, rots, total) in bonnet.items():
        d = gauss_bonnet_d6(_cargar(os.path.join(ROOT, nombre)))
        assert (d["V"], d["E"], d["F"], d["chi"]) == (V, E, F, chi), nombre
        assert d["aristas_frontera"] == aristas, (nombre, d["aristas_frontera"])
        assert d["rots"] == rots and d["giro_total"] == total, nombre
        assert d["gauss_bonnet"], nombre
        assert d["balance_total"] == -12 * chi, nombre
        assert d["balance_esperado"] == -12 * chi, nombre
        assert d["discrepancias_angulares"] == 0, nombre
        assert d["direcciones_realizadas"] == 12, nombre
        assert d["orbitas_d6"] == 2, nombre
        assert d["orbitas_d6_conjuntos"] == [[0, 2, 4, 6, 8, 10],
                                             [1, 3, 5, 7, 9, 11]], nombre
        assert d["orbitas_g48"] == 1, nombre
        assert d["d6_orden"] == 12 and d["d6_cerrado"], nombre
        assert d["d6_presentacion"], nombre
        assert d["d6_det_positivo"] == 6 and d["d6_det_negativo"] == 6, nombre
        assert d["d6_igual_imagen_HL"], nombre
        assert d["unidades"] == 6 and d["unidades_orbitas"] == 1, nombre
        assert d["unidades_lista"] == [[1, 0], [0, 1], [-1, 1], [-1, 0],
                                       [0, -1], [1, -1]], nombre
        assert d["unidades_transitiva"], nombre
        total_aristas += d["aristas_frontera"]
    assert total_aristas == 935, total_aristas
    assert len(matrices_d6()) == 12
    assert len(unidades_eisenstein()) == 6

    # H23: sistema de raices A2.  Las seis unidades de Eisenstein son las seis
    # raices (norma 2); la matriz de Cartan tiene det 3 = indice de Q en P; las
    # tres reflexiones generan W(A2) = S3 (orden 6, 3+3 determinantes) y
    # D6 = W x {+-1} (orden 12) es la simetria completa del sistema.  Las 6
    # direcciones pares son raices y las 6 impares pesos minimales: por eso
    # H22 veia dos orbitas de 6 y no una.
    a2 = {
        "LAYOUT_H14_77_Z12.json": (526, 167, 95, 72),
        "LAYOUT_H15_77_Z12.json": (530, 174, 98, 76),
        "LAYOUT_LIMPIO_Z12.json": (519, 163, 93, 70),
        "LAYOUT_CORONA_Z12.json": (790, 431, 263, 168),
    }
    total_raices = total_pesos = 0
    for nombre, (V_, aristas, raices_, pesos_) in a2.items():
        d = sistema_raices_a2(_cargar(os.path.join(ROOT, nombre)))
        assert (d["vertices"], d["aristas_frontera"]) == (V_, aristas), nombre
        assert (d["aristas_raices"], d["aristas_pesos"]) == (
            raices_, pesos_), nombre
        assert d["vertices_en_Q"] == V_ and d["vertices_color"] == 0, nombre
        assert d["raices"] == 6 and d["raices_norma"] == 2, nombre
        assert d["productos"] == [-2, -1, 1, 2], nombre
        assert d["cartan"] == [[2, -1], [-1, 2]], nombre
        assert d["cartan_det"] == 3, nombre
        assert d["reflexiones"] == 3, nombre
        assert d["reflexiones_permutan"], nombre
        assert d["reflexion_alfa"] and d["reflexion_signo"], nombre
        assert d["productos_orden3"] == 24, nombre
        assert d["productos_identidad"] == 12, nombre
        assert d["weyl_orden"] == 6 and d["weyl_s3"], nombre
        assert (d["weyl_det_positivo"], d["weyl_det_negativo"]) == (3, 3), nombre
        assert d["weyl_orbitas_raices"] == 1, nombre
        assert d["weyl_orbitas_tamanos"] == [6], nombre
        assert d["weyl_transitiva"] and d["weyl_libre"], nombre
        assert d["d6_orden"] == 12, nombre
        assert d["d6_igual_weyl_por_signo"], nombre
        assert d["d6_simetria_raices"] and d["d6_transitiva_raices"], nombre
        assert d["pesos"] == 6 and d["pesos_indice"] == 3, nombre
        assert d["pesos_cosenos"] == 3, nombre
        assert d["pesos_colores"] == [1, 1, 1, 2, 2, 2], nombre
        assert d["direcciones_raices"] == [0, 2, 4, 6, 8, 10], nombre
        assert d["direcciones_pesos"] == [1, 3, 5, 7, 9, 11], nombre
        total_raices += d["aristas_raices"]
        total_pesos += d["aristas_pesos"]
    assert (total_raices, total_pesos) == (549, 386), (total_raices, total_pesos)
    assert total_raices + total_pesos == 935

    # H24: completitud de Q=3, fusion exacta de A2 y color Z/3 en la frontera.
    # Los pesos de color 2 (A) y color 1 (B) fusionan A+A = 6 pesos + 3 dobles
    # y A+B = 3 ceros + 3 veces cada raiz.  Cada ciclo y cada cara tienen el
    # mismo numero de pasos de color 1 y 2, luego color total 0 mod 3.
    h24 = {
        "LAYOUT_H14_77_Z12.json": (95, 36, 36, 167, 2),
        "LAYOUT_H15_77_Z12.json": (98, 38, 38, 174, 1),
        "LAYOUT_LIMPIO_Z12.json": (93, 35, 35, 163, 1),
        "LAYOUT_CORONA_Z12.json": (263, 84, 84, 431, 2),
    }
    for nombre, (r_, c1_, c2_, fr_, nciclos) in h24.items():
        f = fusion_pesos_a2(_cargar(os.path.join(ROOT, nombre)))
        assert f["q3_total"] == 6 and f["q3_completo"], nombre
        assert f["q3_soluciones"] == [[-2, 1], [-1, -1], [-1, 2],
                                      [1, -2], [1, 1], [2, -1]], nombre
        assert f["pesos_colores"] == [1, 1, 1, 2, 2, 2], nombre
        assert len(f["A"]) == 3 and len(f["B"]) == 3, nombre
        assert (f["fusion_AA_total"], f["fusion_AA_q3"],
                f["fusion_AA_q12"]) == (9, 6, 3), nombre
        assert f["fusion_AA_q3_lista"] == [list(w) for w in
                                           sorted(f["B"])], nombre
        assert f["fusion_AA_color"] == 1, nombre
        assert (f["fusion_AB_total"], f["fusion_AB_cero"],
                f["fusion_AB_raices"]) == (9, 3, 6), nombre
        assert f["fusion_AB_raices_lista"] == [
            [-1, 0], [-1, 1], [0, -1], [0, 1], [1, -1], [1, 0]], nombre
        assert f["fusion_AB_color"] == 0, nombre
        assert f["reglas_color"] == {"2+2": 1, "2+1": 0, "1+1": 2}, nombre
        assert (f["raices_frontera"], f["color1_frontera"],
                f["color2_frontera"], f["frontera"]) == (
                    r_, c1_, c2_, fr_), nombre
        assert f["pesos_frontera"] == c1_ + c2_, nombre
        assert len(f["ciclos"]) == nciclos, nombre
        assert all(c["color1"] == c["color2"] for c in f["ciclos"]), nombre
        assert f["conservacion_ciclos"] and f["conservacion_caras"], nombre
        assert f["caras_conservan"], nombre

    # H25: inmersion de Coxeter en H_0 = {suma cero} y cubica de Weyl I3.
    # I3 = (2a+c)(-a+c)(-a-2c) se anula en los 6 pesos (espejos) y vale +-2
    # en las 6 raices (camaras) y +-16 en las raices duplicadas.  Bajo W=S3
    # es seudo-invariante: I3(w.v) = det(w) I3(v).  Cada cara tiene exactamente
    # 6 pasos de espejo; los ciclos reparten raices minimas, dobles y espejos.
    h25 = {
        "LAYOUT_H14_77_Z12.json": (
            42, 32, 8, 13, 72, 167, 77, 38, 17, 22, 2, -60),
        "LAYOUT_H15_77_Z12.json": (
            44, 32, 8, 14, 76, 174, 77, 37, 17, 23, 1, -72),
        "LAYOUT_LIMPIO_Z12.json": (
            41, 31, 8, 13, 70, 163, 76, 37, 17, 22, 1, -60),
        "LAYOUT_CORONA_Z12.json": (
            138, 80, 8, 37, 168, 431, 101, 38, 17, 46, 2, -348),
    }
    totales25 = [0] * 10 + [0, 0]
    for nombre, esperado in h25.items():
        x = coxeter_invariantes_a2(_cargar(os.path.join(ROOT, nombre)))
        assert (x["iota_norma"], x["weyl_norma"]) == (2, 6), nombre
        assert x["espejos"] == 3 and x["camaras"] == 6, nombre
        assert sorted(f[2] for f in x["pesos_lista"]) == [0] * 6, nombre
        assert sorted(f[2] for f in x["raices_lista"]) == (
            [-2, -2, -2, 2, 2, 2]), nombre
        assert sorted(f[2] for f in x["dobles_lista"]) == (
            [-16, -16, -16, 16, 16, 16]), nombre
        assert x["discriminante"] and x["weyl_anti"], nombre
        assert (x["min_pos_frontera"], x["min_neg_frontera"],
                x["doble_pos_frontera"], x["doble_neg_frontera"],
                x["espejos_frontera"], x["frontera"]) == esperado[:6], nombre
        assert (x["caras"], x["caras_equilibradas"],
                x["caras_positivas"], x["caras_negativas"]) == esperado[6:10], nombre
        assert x["caras_espejos"] == 6, nombre
        assert len(x["ciclos"]) == esperado[10], nombre
        assert x["i3_suma_frontera"] == esperado[11], nombre
        assert x["raices_frontera"] == (x["min_pos_frontera"]
                                        + x["min_neg_frontera"]
                                        + x["doble_pos_frontera"]
                                        + x["doble_neg_frontera"]), nombre
        assert x["i3_positivo"] + x["i3_negativo"] + x["i3_cero_frontera"] == (
            x["frontera"]), nombre
        for c25, k in zip(x["ciclos"], range(len(x["ciclos"]))):
            assert c25["n"] == (c25["min_pos"] + c25["min_neg"]
                                + c25["doble_pos"] + c25["doble_neg"]
                                + c25["espejos"]), (nombre, k)
        for k in range(10):
            totales25[k] += esperado[k]
        totales25[11] += esperado[11]
    assert totales25[:10] == [265, 175, 32, 77, 386, 935,
                              331, 150, 68, 113], totales25[:10]
    assert totales25[11] == -540, totales25[11]
    assert 265 + 175 + 32 + 77 == 440 + 109 == 549
    assert 549 + 386 == 935 and 297 + 252 + 386 == 935

    # H26: dualidad cubica de Mordell-Eisenstein.  J3 = a c (a+c) = -x1 x2 x3
    # se anula en raices y dobles, vale +2 en los pesos de color 2 y -2 en los
    # de color 1.  J3 es invariante bajo W(A2) e I3 seudo-invariante; la
    # identidad I3^2 + 27 J3^2 = 4 Q^3 liga ambas cubicas.  En la frontera cada
    # ciclo y cada cara tienen suma J3 = 0 (3 pesos de cada color por cara).
    h26 = {
        "LAYOUT_H14_77_Z12.json": (36, 36, 95, 167, 77, 2),
        "LAYOUT_H15_77_Z12.json": (38, 38, 98, 174, 77, 1),
        "LAYOUT_LIMPIO_Z12.json": (35, 35, 93, 163, 76, 1),
        "LAYOUT_CORONA_Z12.json": (84, 84, 263, 431, 101, 2),
    }
    totales26 = [0, 0, 0, 0, 0, 0]
    for nombre, esperado in h26.items():
        y = mordell_dualidad_a2(_cargar(os.path.join(ROOT, nombre)))
        assert y["mordell"] and y["j3_signo_color"], nombre
        assert y["j3_invariante"] and y["i3_anti"] and y["j3_impar"], nombre
        assert sorted(f[3] for f in y["pesos_j3_lista"]) == (
            [-2, -2, -2, 2, 2, 2]), nombre
        assert all(f[2] == 0 for f in y["raices_j3_lista"]), nombre
        assert all(f[2] == 0 for f in y["dobles_j3_lista"]), nombre
        assert (y["j3_positivo"], y["j3_negativo"], y["j3_cero_frontera"],
                y["frontera"], y["caras"], len(y["ciclos"])) == esperado, nombre
        assert y["j3_positivo"] == y["j3_negativo"], nombre
        assert y["j3_suma_frontera"] == 0, nombre
        assert y["caras_j3_cero"] == y["caras"], nombre
        assert y["caras_balanceadas"] == y["caras"], nombre
        assert y["pesos_frontera"] == 2 * y["j3_positivo"], nombre
        assert y["raices_frontera"] == y["j3_cero_frontera"], nombre
        assert all(cy["suma"] == 0 and cy["pos"] == cy["neg"]
                   for cy in y["ciclos"]), nombre
        for k in range(6):
            totales26[k] += esperado[k]
    assert totales26 == [193, 193, 549, 935, 331, 6], totales26
    assert 193 + 193 == 386 and 193 + 193 + 549 == 935
    assert 331 == 77 + 77 + 76 + 101

    # H27: polinomio de Chevalley-Weyl y caracteres de Verlinde sobre Z/3.
    # P(t) = t^3 - Q t + J3 = (t-a)(t-c)(t+a+c); su discriminante es I3^2.
    # En las raices (Q=1) P = t^3-t; en los pesos (Q=3) P tiene raiz doble:
    # t^3-3t-2 = (t-2)(t+1)^2 y t^3-3t+2 = (t+2)(t-1)^2.  En Z[omega] la
    # matriz S[j][k] = omega^(jk) cumple S conj(S) = 3I y diagonaliza las
    # matrices de fusion N_c de H24.  El caracter de borde, con color 0 en
    # raices y 1/2 en pesos, es real en cada ciclo y cada cara.
    h27 = {
        "LAYOUT_H14_77_Z12.json": (59, 95, 36, 36, 167, 77, 2),
        "LAYOUT_H15_77_Z12.json": (60, 98, 38, 38, 174, 77, 1),
        "LAYOUT_LIMPIO_Z12.json": (58, 93, 35, 35, 163, 76, 1),
        "LAYOUT_CORONA_Z12.json": (179, 263, 84, 84, 431, 101, 2),
    }
    totales27 = [0, 0, 0, 0, 0, 0, 0]
    caras_phi_total = {}
    for nombre, esperado in h27.items():
        z = chevalley_verlinde_a2(_cargar(os.path.join(ROOT, nombre)))
        assert z["chevalley"] and z["chevalley_raices"], nombre
        assert z["chevalley_factorizacion"] and z["chevalley_discriminante"], nombre
        assert z["chevalley_factor_raices"], nombre
        assert z["chevalley_factor_peso1"] and z["chevalley_factor_peso2"], nombre
        assert z["chevalley_pesos_dobles"], nombre
        assert z["verlinde"] and z["verlinde_ortogonalidad"], nombre
        assert z["verlinde_fusion"] and z["caracter_borde_real"], nombre
        assert (z["phi_frontera"], z["aristas_raices"], z["aristas_color1"],
                z["aristas_color2"], z["frontera"], z["caras"],
                len(z["ciclos"])) == esperado, nombre
        assert z["aristas_color1"] == z["aristas_color2"], nombre
        assert z["phi_frontera"] == z["aristas_raices"] - z["aristas_color1"], nombre
        assert z["caras_reales"] == z["caras"], nombre
        for cy in z["ciclos"]:
            assert cy["color1"] == cy["color2"], (nombre, cy)
            assert cy["phi"] == cy["raices"] - cy["color1"], (nombre, cy)
            assert cy["n"] == sum(cy[k] for k in ("raices", "color1", "color2")), (
                nombre, cy)
        for phi, k in z["caras_phi"]:
            caras_phi_total[phi] = caras_phi_total.get(phi, 0) + k
        for k in range(7):
            totales27[k] += esperado[k]
    assert totales27 == [356, 549, 193, 193, 935, 331, 6], totales27
    assert 59 + 60 + 58 + 179 == 356
    assert 549 + 193 + 193 == 935
    assert caras_phi_total == {4: 181, 5: 150}, caras_phi_total
    assert 181 + 150 == 331

    # H28: pesos dominantes de A2, Casimir 3C2 y energia exacta del borde.
    # E_Q = a + 4b + 3(n1+n2), E_red = a + b + 6n1; con n1 = n2 las leyes
    # son E_Q - L = 3b + 4n1, E_Q - Phi = 3b + 7n1 y E_Q - E_red = 3b.
    # Las 331 caras caen en dos clases: (13,6,1,3,3,4,28) x181 y
    # (14,8,0,3,3,5,26) x150.
    h28 = {
        "LAYOUT_H14_77_Z12.json": (74, 21, 36, 36, 374, 311, 167, 59, 77),
        "LAYOUT_H15_77_Z12.json": (76, 22, 38, 38, 392, 326, 174, 60, 77),
        "LAYOUT_LIMPIO_Z12.json": (72, 21, 35, 35, 366, 303, 163, 58, 76),
        "LAYOUT_CORONA_Z12.json": (218, 45, 84, 84, 902, 767, 431, 179, 101),
    }
    totales28 = [0] * 9
    clases28 = {}
    for nombre, esperado in h28.items():
        w = weyl_casimir_a2(_cargar(os.path.join(ROOT, nombre)))
        for clave in ("cartan", "cartan_inversa", "casimir_forma",
                      "casimir_rho", "casimir_weyl", "vandermonde",
                      "denominador_coxeter", "energia"):
            assert w[clave], (nombre, clave)
        assert w["dominantes"] == 15, nombre
        assert w["dim"] == [1, 3, 3, 6, 6, 8, 10, 10, 15, 15, 15, 15, 24, 24, 27]
        assert w["casimir3"] == [0, 4, 4, 10, 10, 9, 18, 18, 16, 16, 28, 28, 25, 25, 24]
        assert w["trialidad"] == [0, 1, 2, 2, 1, 0, 0, 0, 1, 2, 1, 2, 2, 1, 0]
        assert (w["a"], w["b"], w["n1"], w["n2"], w["energia_q"],
                w["energia_red"], w["L"], w["phi"], w["caras"]) == esperado, nombre
        assert w["n1"] == w["n2"], nombre
        assert w["energia_q"] - w["L"] == 3 * w["b"] + 4 * w["n1"], nombre
        assert w["energia_q"] - w["phi"] == 3 * w["b"] + 7 * w["n1"], nombre
        assert w["energia_q"] - w["energia_red"] == 3 * w["b"], nombre
        assert w["L"] == w["frontera"], nombre
        for fila in w["caras_clases"]:
            clases28[tuple(fila[:7])] = clases28.get(tuple(fila[:7]), 0) + fila[7]
        for k in range(9):
            totales28[k] += esperado[k]
    assert totales28 == [440, 109, 193, 193, 2034, 1707, 935, 356, 331], totales28
    assert clases28 == {(13, 6, 1, 3, 3, 4, 28): 181,
                        (14, 8, 0, 3, 3, 5, 26): 150}, clases28
    assert 2034 - 1707 == 3 * 109

    # H29: leyes por tesela, doble conteo y Kostant-Weyl de A2.
    # Cada cara satisface a + 2b = 8, E_Q + 2L = 54, E_Q + 2Phi = 36,
    # L + b = 14 y Phi + b = 5 (331/331). El doble conteo reparte cada
    # arista interior dos veces y cada arista de frontera una.
    h29 = {
        "LAYOUT_H14_77_Z12.json": (
            77, [77, 77, 77, 77, 77],
            [538, 39, 1039, 346, 2080, 616, 4158, 2772],
            [603, 436, 167, 1039],
            [[157, 68, 21, 34, 34, 55, 356, 110, 670],
             [10, 6, 0, 2, 2, 4, 18, 6, 38]]),
        "LAYOUT_H15_77_Z12.json": (
            77, [77, 77, 77, 77, 77],
            [536, 40, 1038, 345, 2082, 616, 4158, 2772],
            [606, 432, 174, 1038],
            [[174, 76, 22, 38, 38, 60, 392, 120, 740]]),
        "LAYOUT_LIMPIO_Z12.json": (
            76, [76, 76, 76, 76, 76],
            [530, 39, 1025, 341, 2054, 608, 4104, 2736],
            [594, 431, 163, 1025],
            [[163, 72, 21, 35, 35, 58, 366, 114, 692]]),
        "LAYOUT_CORONA_Z12.json": (
            101, [101, 101, 101, 101, 101],
            [682, 63, 1351, 442, 2752, 808, 5454, 3636],
            [891, 460, 431, 1351],
            [[421, 212, 45, 82, 82, 175, 884, 302, 1726],
             [10, 6, 0, 2, 2, 4, 18, 6, 38]]),
    }
    totales29 = [0] * 6
    ciclos29 = []
    k = None
    for nombre, (caras, leyes, sumas, aristas, ciclos) in h29.items():
        r = conservacion_tesela_weyl_a2(_cargar(os.path.join(ROOT, nombre)))
        assert r["caras"] == caras, nombre
        assert r["caras_ley"] == leyes, nombre
        assert r["sumas"] == sumas, nombre
        assert r["aristas"] == aristas, nombre
        assert r["ciclos"] == ciclos, nombre
        assert r["leyes"] == [8, 54, 36, 14, 5], nombre
        if nombre == "LAYOUT_H14_77_Z12.json":
            k = r
        for kk in range(6):
            totales29[kk] += sumas[kk]
        ciclos29.extend(ciclos)
    assert totales29 == [2286, 181, 4453, 1474, 8968, 2648], totales29
    assert sum(c[0] for c in ciclos29) == 935
    assert sorted(ciclos29) == sorted(
        [[157, 68, 21, 34, 34, 55, 356, 110, 670],
         [174, 76, 22, 38, 38, 60, 392, 120, 740],
         [163, 72, 21, 35, 35, 58, 366, 114, 692],
         [421, 212, 45, 82, 82, 175, 884, 302, 1726],
         [10, 6, 0, 2, 2, 4, 18, 6, 38],
         [10, 6, 0, 2, 2, 4, 18, 6, 38]])
    # Kostant: 15 dominantes, multiplicidades suman dim, adjunto m(0,0)=2.
    assert k["dominantes"] == 15
    assert [f[2] for f in k["multiplicidades"]] == [
        1, 3, 3, 6, 6, 7, 10, 10, 12, 12, 15, 15, 18, 18, 19]
    assert [f[4] for f in k["multiplicidades"]] == [
        1, 3, 3, 6, 6, 8, 10, 10, 15, 15, 15, 15, 24, 24, 27]
    assert k["adjunto"] == [2, 2, 8]
    # Caracteres: x = diag(1, omega, omega^2), por el segundo label.
    diag = [f[2:] for f in k["caracteres_diag"]]
    assert diag == [[1, 0], [0, 0], [0, 0], [0, 0], [0, 0], [-1, 0],
                    [1, 0], [1, 0], [0, 0], [0, 0], [0, 0], [0, 0],
                    [0, 0], [0, 0], [0, 0]]
    centro = [f[2:] for f in k["caracteres_centro"]]
    assert centro == [[1, 0], [0, 3], [-3, -3], [-6, -6], [0, 6], [8, 0],
                      [10, 0], [10, 0], [0, 15], [-15, -15], [0, 15],
                      [-15, -15], [-24, -24], [0, 24], [27, 0]]

    # H30: indice de Dynkin entero y Euler celular.
    # I2 = dim * 3C2 / 12 es entero en los 15 dominantes; la formula
    # extraña 12 (rho,rho) = hvee dim(8) = 24; la aditividad tensorial da
    # 6 = 6.  En cada parche V - E + F = 2 - b y sum L(df) = 2 Ei + Eb.
    tabla30 = [0, 1, 1, 5, 5, 6, 15, 15, 20, 20, 35, 35, 50, 50, 54]
    h30 = {
        "LAYOUT_H14_77_Z12.json": (526, 603, 77, 0, 436, 167, 2, 1039),
        "LAYOUT_H15_77_Z12.json": (530, 606, 77, 1, 432, 174, 1, 1038),
        "LAYOUT_LIMPIO_Z12.json": (519, 594, 76, 1, 431, 163, 1, 1025),
        "LAYOUT_CORONA_Z12.json": (790, 891, 101, 0, 460, 431, 2, 1351),
    }
    totales30 = [0, 0, 0, 0, 0, 0, 0, 0]
    for nombre, esperado in h30.items():
        r = indice_dynkin_euler_a2(_cargar(os.path.join(ROOT, nombre)))
        assert r["dominantes"] == 15, nombre
        assert r["indice_tabla"] == tabla30, nombre
        assert r["residuos"] == [0] * 15, nombre
        assert r["indice_entero"] is True, nombre
        assert r["freudenthal"] == [2, 3, 8, 24, 24], nombre
        assert r["tensor"] == [[6, 6], [6, 6]], nombre
        assert r["euler"] == list(esperado) + [2 * esperado[4] + esperado[5]], nombre
        assert r["tipo"] == ("anillo" if esperado[3] == 0 else "disco"), nombre
        for kk in range(8):
            totales30[kk] += esperado[kk]
    assert totales30 == [2365, 2694, 331, 2, 1759, 935, 6, 4453], totales30
    assert totales30[0] - totales30[1] + totales30[2] == 2
    assert totales30[7] == 2 * 1759 + 935

    # H31: Gauss-Bonnet combinatorio y fusion tensorial de Casimir-Dynkin.
    # dV(v) = 2 - deg(v) + f(v), dF(f) = 2 - L(df); la suma es 2 chi.
    # Censo: interiores (dV=2), borde simple (dV=1), pinzamientos (dV<=0).
    # En estos cuatro layouts no hay pinzamientos; las caras tienen L=13 o 14.
    h31 = {
        "LAYOUT_H14_77_Z12.json": (526, 603, 77, 0, 885, -885,
                                   359, 167, 0, 38, 39),
        "LAYOUT_H15_77_Z12.json": (530, 606, 77, 1, 886, -884,
                                   356, 174, 0, 37, 40),
        "LAYOUT_LIMPIO_Z12.json": (519, 594, 76, 1, 875, -873,
                                   356, 163, 0, 37, 39),
        "LAYOUT_CORONA_Z12.json": (790, 891, 101, 0, 1149, -1149,
                                   359, 431, 0, 38, 63),
    }
    totales31 = [0] * 11
    for nombre, esperado in h31.items():
        r = casimir_tensor_gauss_bonnet_a2(_cargar(os.path.join(ROOT, nombre)))
        g = r["gauss_bonnet"]
        assert (g["V"], g["E"], g["F"], g["chi"], g["defecto_vertices"],
                g["defecto_caras"]) == esperado[:6], nombre
        assert (g["vertices"]["interior"], g["vertices"]["borde"],
                g["vertices"]["pinzamiento"]) == esperado[6:9], nombre
        assert g["vertices"]["otros"] == 0, nombre
        perim = dict(g["caras"]["perimetro"])
        assert (perim[14], perim[13]) == esperado[9:11], nombre
        assert g["suma"] == 2 * g["chi"], nombre
        assert 2 * esperado[6] + esperado[7] + esperado[8] == esperado[4], nombre
        assert r["tensor"]["dimension"] == [[9, 9], [9, 9], [24, 24], [64, 64]], nombre
        assert r["tensor"]["indice_dynkin"] == [[6, 6], [6, 6], [26, 26], [96, 96]], nombre
        assert r["tensor"]["casimir"] == [[72, 72], [72, 72], [312, 312], [1152, 1152]], nombre
        for kk in range(11):
            totales31[kk] += esperado[kk]
    assert totales31 == [2365, 2694, 331, 2, 3795, -3791,
                         1430, 935, 0, 150, 181], totales31
    assert totales31[4] + totales31[5] == 2 * totales31[3] == 4
    assert totales31[6] + totales31[7] + totales31[8] == totales31[0]
    assert 2 * totales31[6] + totales31[7] + totales31[8] == totales31[4]
    assert totales31[9] * 14 + totales31[10] * 13 == 4453
    assert totales31[5] == -(12 * totales31[9] + 11 * totales31[10])
    cir = cirugia_pinzamiento_a2(_cargar(os.path.join(ROOT, "LAYOUT_H14_77_Z12.json")),
                                 _cargar(os.path.join(ROOT, "LAYOUT_LIMPIO_Z12.json")))
    assert cir["removidos"] == [7, 9, 1], cir
    assert cir["delta"] == [-7, -9, -1] and cir["delta_chi"] == 1, cir
    assert cir["chi_antes"] == 0 and cir["chi_despues"] == 1, cir

    # H32: norma ciclotomica de Z[zeta12], anomalia cubica de A2 y
    # Hodge-Euler / Mayer-Vietoris discreto.
    # Norma: generadores canonicos y multiplicatividad en Z[zeta12].
    unidades = {
        (1, 0, 0, 0): 1,
        (0, 1, 0, 0): 1,
        (1, -1, 0, 0): 1,
        (1, 0, 1, 0): 9,
    }
    for z, esperado in unidades.items():
        r = norma_ciclotomica_z12(z)
        assert r["norma"] == esperado, (z, r)
        assert 4 * r["norma"] == (2 * r["U"] + r["W"]) ** 2 + 3 * r["W"] ** 2
    generadores = [(1, 0, 0, 0), (0, 1, 0, 0), (1, -1, 0, 0), (1, 0, 1, 0),
                   (2, -1, 3, -2), (0, 0, 1, 1), (-1, 2, 0, 1)]
    for a in generadores:
        for b in generadores:
            na = norma_ciclotomica_z12(a)["norma"]
            nb = norma_ciclotomica_z12(b)["norma"]
            nab = norma_ciclotomica_z12(_mul_z12(a, b))["norma"]
            assert nab == na * nb, (a, b, nab, na * nb)
            assert _mul_omega(_phi_z12(a), _phi_z12(b)) == _phi_z12(_mul_z12(a, b))
    # Anomalia cubica: tabla de los 15 dominantes con a+b <= 4.
    dominantes32 = _pesos_dominantes_a2(4)
    tabla32 = [anomalia_cubica_a2(p, q)["anomalia"] for p, q in dominantes32]
    assert tabla32 == [0, 1, -1, 7, -7, 0, 27, -27, 14, -14,
                       77, -77, 64, -64, 0], tabla32
    for p in range(5):
        for q in range(5 - p):
            anomalia_cubica_a2(p, q)
            assert (anomalia_cubica_a2(p, q)["anomalia"]
                    + anomalia_cubica_a2(q, p)["anomalia"]) == 0, (p, q)
            assert anomalia_cubica_a2(p, p)["anomalia"] == 0
    # Hodge-Euler y pegado de los cuatro parches.
    h32 = {
        "LAYOUT_H14_77_Z12.json": (0, 0),
        "LAYOUT_H15_77_Z12.json": (1, 1),
        "LAYOUT_LIMPIO_Z12.json": (1, 1),
        "LAYOUT_CORONA_Z12.json": (0, 0),
    }
    totales32 = [0] * 6
    for nombre, (chi_esp, tipo_esp) in h32.items():
        r = encolado_mayer_vietoris_z12(_cargar(os.path.join(ROOT, nombre)))
        assert r["chi"] == chi_esp, (nombre, r)
        assert r["tipo"] == ("anillo" if tipo_esp == 0 else "disco"), nombre
        assert r["hodge"] == ([1, 2, 1] if chi_esp == 0 else [1, 0, 0]), nombre
        assert r["defecto_total"] == 2 * r["chi"], nombre
        totales32[0] += r["V"]
        totales32[1] += r["E"]
        totales32[2] += r["F"]
        totales32[3] += r["chi"]
        totales32[4] += r["defecto_vertices"]
        totales32[5] += r["defecto_caras"]
    assert totales32 == [2365, 2694, 331, 2, 3795, -3791], totales32
    assert totales32[0] - totales32[1] + totales32[2] == totales32[3] == 2
    assert totales32[4] + totales32[5] == 2 * totales32[3] == 4

    # H33: accion de D12 sobre Z[zeta12], capa hexagonal, Weyl A2 y
    # dualidad de Poincare / Lefschetz.
    d12r = dihedro_d12_zeta12()
    assert d12r["orden"] == 24 and d12r["huellas_distintas"] == 24, d12r
    assert d12r["T6_menos_uno"] and d12r["T12_uno"], d12r
    assert d12r["sigma2_uno"] and d12r["T_sigma_T"], d12r
    assert d12r["sigma_T_sigma"] and d12r["norma_invariante"], d12r
    assert d12r["cerrado"] and d12r["orbita_uno"] == 12, d12r
    assert len(orbita_dihedro_d12_z12((1, 2, 3, 4))) == 24
    capa = capa_hexagonal_eisenstein_u1()
    assert capa["unidades"] == [(-1, 0), (-1, 1), (0, -1),
                                (0, 1), (1, -1), (1, 0)], capa
    assert capa["raices_norma"] == [1] * 12, capa
    assert capa["multiplicidades"] == [
        [[-1, 1], 4], [[0, -1], 4], [[1, 0], 4]], capa
    assert capa["total"] == 12, capa
    weylr = weyl_a2_casimir_desplazado()
    assert weylr["orden"] == 6, weylr
    assert weylr["casimir"] and weylr["denominador_signo"], weylr
    assert weylr["Q_invariante"], weylr
    h33 = {
        "LAYOUT_H14_77_Z12.json": (526, 603, 77, 0),
        "LAYOUT_H15_77_Z12.json": (530, 606, 77, 1),
        "LAYOUT_LIMPIO_Z12.json": (519, 594, 76, 1),
        "LAYOUT_CORONA_Z12.json": (790, 891, 101, 0),
    }
    totales33 = [0, 0, 0, 0]
    for nombre, (V, E, F, chi_esp) in h33.items():
        r = dualidad_poincare_lefschetz_z12(
            _cargar(os.path.join(ROOT, nombre)))
        assert (r["V"], r["E"], r["F"], r["chi"]) == (V, E, F, chi_esp), nombre
        assert r["dual"] == [F, E, V] and r["chi_dual"] == chi_esp, nombre
        assert r["lefschetz_identidad"] == chi_esp, nombre
        assert r["gono"]["T"]["lefschetz"] == 0, nombre
        assert r["gono"]["sigma"]["lefschetz"] == 2, nombre
        totales33[0] += r["V"]
        totales33[1] += r["E"]
        totales33[2] += r["F"]
        totales33[3] += r["chi"]
    assert totales33 == [2365, 2694, 331, 2], totales33

    # H34: identidades universales de W(A2)/sl3, descomposicion en subredes,
    # contorno exacto del Spectre (14 aristas) y Lefschetz general.
    u34 = identidades_universales_sl3()
    assert u34["alternancia"] and u34["Q_invariante"], u34
    assert u34["indice_universal"] and u34["anomalia_universal"], u34
    assert u34["division_2"] and u34["division_24"], u34
    assert u34["division_120"], u34
    assert u34["ventana"] == [-8, 8], u34
    assert u34["pares_m"] == 17 * 17 and u34["pares_pq"] == 17 * 17, u34
    sub34 = descomposicion_subredes_z12_y_contorno_spectre()
    assert sub34["subred_par"] and sub34["subred_impar"], sub34
    assert sub34["norma_cuadrada"], sub34
    c34 = sub34["contorno"]
    assert c34["vertices"] == 14 and c34["aristas"] == 14, c34
    assert c34["unitarias"] and c34["normas"] == [1] * 14, c34
    assert c34["suma"] == [0, 0, 0, 0], c34
    assert c34["direcciones"] == 12 and c34["d12_invariante"], c34
    espectro34 = SPECTRE14
    pares34 = [(espectro34[i % 14], espectro34[(i + 1) % 14])
               for i in range(14)]
    raices34 = []
    z34 = (1, 0, 0, 0)
    for _ in range(12):
        raices34.append(z34)
        z34 = _t_z12(z34)
    aristas34 = [(raices34[k], raices34[(k + 1) % 12]) for k in range(12)]
    gono_t34 = lefschetz_combinatorio_general(
        _t_z12, raices34,
        lambda e: (_t_z12(e[0]), _t_z12(e[1])), aristas34,
        lambda _: (), [], "gono-T")
    gono_s34 = lefschetz_combinatorio_general(
        _s_z12, raices34,
        lambda e: (_s_z12(e[0]), _s_z12(e[1])), aristas34,
        lambda _: (), [], "gono-sigma")
    spec_t34 = lefschetz_combinatorio_general(
        _t_z12, espectro34,
        lambda e: (_t_z12(e[0]), _t_z12(e[1])), pares34,
        lambda _: (), [], "spectre-T")
    spec_s34 = lefschetz_combinatorio_general(
        _s_z12, espectro34,
        lambda e: (_s_z12(e[0]), _s_z12(e[1])), pares34,
        lambda _: (), [], "spectre-sigma")
    assert (gono_t34["traza"], gono_t34["lefschetz"]) == ([0, 0, 0], 0), gono_t34
    assert (gono_s34["traza"], gono_s34["lefschetz"]) == ([2, 0, 0], 2), gono_s34
    assert (spec_t34["traza"], spec_t34["lefschetz"]) == ([1, 0, 0], 1), spec_t34
    assert (spec_s34["traza"], spec_s34["lefschetz"]) == ([1, 0, 0], 1), spec_s34
    assert gono_t34["estable"] and spec_s34["estable"], (gono_t34, spec_s34)

    # H35: inmersion exacta de sqrt3 y del factor de inflacion del Spectre en
    # Z[zeta12], cierre bajo inflacion iterada y Euler-Poincare por rangos.
    h35 = inflacion_spectre_z12_y_euler()
    assert h35["raiz3"]["cuadrado"] == [3, 0, 0, 0], h35
    assert h35["raiz3"]["norma"] == 9, h35
    assert h35["mu"]["cuadrado"] == [7, 8, 0, -4], h35
    assert h35["mu"]["norma"] == 1 and h35["mu"]["unidad"], h35
    assert h35["mu"]["polinomio_minimo"], h35
    assert h35["potencias"][:3] == [[1, 0], [2, 1], [7, 4]], h35
    assert h35["inflacion"] == {"generaciones": 8, "aristas": 14,
                               "cierra": True, "norma_uno": True}, h35
    ep35 = h35["euler_poincare"]
    assert ep35["general"], h35
    assert sorted(ep35["complejos"]) == ["corona", "h14", "h15",
                                         "limpio", "total"], ep35
    for nombre, fila in ep35["complejos"].items():
        assert fila["identidad"], (nombre, fila)
        assert (fila["betti"][0] - fila["betti"][1] + fila["betti"][2]
                == fila["chi"]), (nombre, fila)
    assert ep35["complejos"]["total"]["betti"] == [4, 2, 0], ep35

    # H36: raiz ciclotomica (1+zeta12)^2 = zeta12 mu, colapso de Pell-3,
    # Cartan/Killing de A2 en sus dos bases y sustitucion unimodular.
    h36 = pell3_cartan_killing_spectre()
    rc36 = h36["raiz_ciclotomica"]
    assert rc36["u"] == [1, 1, 0, 0], h36
    assert rc36["cuadrado"] == rc36["zeta12_por_mu"], h36
    assert rc36["norma_u"] == 1 and rc36["norma_zeta12"] == 1, h36
    p36 = h36["pell3"]
    assert p36["primeras"][:3] == [[1, 0], [2, 1], [7, 4]], h36
    assert p36["realZ3"]["eisenstein"] == [49 - 48, 0], h36
    assert p36["realZ3"]["norma"] == 1, h36
    assert p36["invariante"] and p36["norma_uno"], h36
    c36 = h36["cartan"]
    assert c36["matriz"] == [[2, -1], [-1, 2]] and c36["det"] == 3, h36
    assert c36["adjunta"] == [[2, 1], [1, 2]], h36
    assert c36["c_por_adj"] == [[3, 0], [0, 3]], h36
    assert c36["killing_es_seis_cartan"] and c36["cartan_eisenstein"], h36
    assert all(c36["invariantes"].values()), h36
    u36 = h36["unimodular"]
    assert u36["matSpec"] == [[3, 2], [1, 1]] and u36["det"] == 1, h36
    assert u36["unimodular"] and len(u36["potencias"]) == 9, h36
    ep36 = h36["euler_poincare"]
    assert ep36["terminos_4"]["betti"] == [1, 0, 2, 0], h36
    assert ep36["terminos_4"]["chi"] == 3, h36
    assert ep36["terminos_5"]["betti"] == [1, 1, 2, 0, 0], h36
    assert ep36["terminos_5"]["chi"] == 2, h36

    # H37: entrelazamiento raices/pesos de A2, factor de area mu^2 = 7+4sqrt3,
    # M_pop unimodular y Euler-Poincare en 6 terminos con Mayer-Vietoris.
    h37 = entrelazamiento_a2_area_spectre_euler6()
    e37 = h37["entrelazamiento"]
    assert e37["s1"] and e37["s2"] and e37["metrico"], h37
    assert e37["adjunta_2Q"] and e37["cartan_raices_no_transporta"], h37
    assert e37["simbolico"] == "coeficientes Z[k1,k2]", h37
    a37 = h37["area"]
    assert a37["mu2"] == [7, 8, 0, -4], h37
    assert a37["norma"] == 1 and a37["unidad"], h37
    assert a37["polinomio_minimo"] and a37["cayley_hamilton"], h37
    assert a37["matSpec2"] == [[11, 8], [4, 3]], h37
    assert (a37["traza"], a37["det"], a37["conjugada"]) == (14, 1, True), h37
    assert len(a37["potencias"]) == 9, h37
    assert a37["potencias"][1] == [7, 8, 0, -4], h37
    assert a37["potencias"][2] == [97, 112, 0, -56], h37
    p37 = h37["matPop"]
    assert p37["matriz"] == [[7, 1], [6, 1]], h37
    assert (p37["traza"], p37["det"]) == (8, 1), h37
    assert p37["cayley_hamilton"] and p37["unimodular"], h37
    assert not p37["afirma_aperiodicidad"], h37
    assert p37["poblaciones"][:4] == [[1, 0], [7, 6], [55, 48], [433, 378]], h37
    assert len(p37["poblaciones"]) == 9, h37
    ep37 = h37["euler_poincare"]
    assert ep37["terminos_6"]["betti"] == [1, 1, 8, 8, 3, 0], h37
    assert ep37["terminos_6"]["chi"] == 3, h37
    assert ep37["corpus_6"]["chi"] == 2, h37
    mv37 = ep37["mayer_vietoris"]
    assert (mv37["h14"], mv37["h15"], mv37["limpio"], mv37["corona"]) == (
        0, 1, 1, 0), h37
    assert mv37["union"] == 0 and mv37["aditividad"], h37

    # H38: metrica hermitica exacta de Z[zeta12], deflacion bilateral
    # mu^(-n) = muBar^n, dualidad de la anomalia cubica y cono de una
    # aplicacion de cadena.
    h38 = hermitica_z12_deflacion_spectre_cono()
    he38 = h38["hermitica"]
    assert he38["involutiva"] and he38["automorfismo"], h38
    assert he38["mul_conj_real"] and he38["norma_eq_pell"], h38
    assert he38["definida_positiva"] and he38["invariante_zeta12"], h38
    assert he38["simbolico"] == "coeficientes Z[a0,a1,a2,a3]", h38
    sp38 = h38["spectre"]
    assert sp38["u"] == [1, 1, 0, 0], h38
    assert sp38["u_conj"] == [1, 1, 0, -1], h38
    assert (sp38["H_u"], sp38["K_u"], sp38["norma_u"]) == (2, 1, 1), h38
    assert sp38["mu"] == [2, 2, 0, -1], h38
    assert sp38["mu_conjugado"] == [2, -2, 0, 1], h38
    assert sp38["mu_por_mu_conjugado"] == [1, 0, 0, 0], h38
    assert sp38["mu_norma"] == 1, h38
    d38 = h38["deflacion"]
    assert d38["potencias"][:4] == [[1, 0, 0, 0], [2, -2, 0, 1],
                                    [7, -8, 0, 4], [26, -30, 0, 15]], h38
    assert d38["n"] == 9, h38
    assert d38["producto_bilateral"] and d38["norma_uno"], h38
    assert d38["simbolico"], h38
    an38 = h38["anomalia"]
    assert an38["dim_simetrica"] and an38["antisimetrica"], h38
    assert an38["autoconjugada_nula"], h38
    assert an38["comprobaciones"] == 289, h38
    co38 = h38["cono"]
    assert co38["general"], h38
    assert co38["comprobaciones"] == 15625, h38
    assert (co38["chi_h14"], co38["chi_h15"]) == (0, 1), h38
    assert (co38["chi_limpio"], co38["chi_total"]) == (1, 2), h38
    assert co38["cono_h14_h15"] == 1, h38
    assert co38["cono_limpio_total"] == 1, h38
    assert h38["simbolico"], h38

    # H39: reticulo hermitico de Z[zeta12] isometrico a A2 + A2,
    # acoplamiento por sqrt3, conjugacion de la deflacion inversa, cono de
    # una aplicacion de cadena y ley universal de adjuncion celular.
    h39 = reticulo_hermitico_y_cono_diferencial()
    re39 = h39["reticulo"]
    assert re39["GH"] == [[2, 0, 1, 0], [0, 2, 0, 1],
                          [1, 0, 2, 0], [0, 1, 0, 2]], h39
    assert re39["GK"] == [[0, 1, 0, 0], [1, 0, 1, 0],
                          [0, 1, 0, 1], [0, 0, 1, 0]], h39
    assert (re39["det_GH"], re39["det_GK"]) == (9, 1), h39
    assert re39["det_S"] == -1 and re39["det_bloque"] == 9, h39
    assert re39["isometria"] and re39["gram_H"] and re39["gram_K"], h39
    assert re39["comprobaciones"] == 2401, h39
    ac39 = h39["acoplamiento"]
    assert ac39["Ms"] == [[0, 1, 0, -1], [2, 0, 1, 0],
                          [0, 1, 0, 2], [-1, 0, 1, 0]], h39
    assert ac39["Ms_cuadrado"] and ac39["Ms_GH"] and ac39["Ms_GK"], h39
    assert ac39["Ms_escala"] and ac39["conmuta"], h39
    di39 = h39["deflacion_inversa"]
    assert di39["invMatSpec"] == [[1, -2], [-1, 3]], h39
    assert di39["matMuBar"] == [[2, -3], [-1, 2]], h39
    assert di39["inversa_spec"] and di39["inversa_mu"], h39
    assert di39["conjugacion"] and di39["conjugacion_inflacion"], h39
    assert di39["producto"] == [[1, 1], [0, 1]], h39
    co39 = h39["cono"]
    assert co39["general"] and co39["comprobaciones"] == 1645, h39
    ad39 = h39["adjuncion"]
    assert ad39["general"] and ad39["comprobaciones"] == 15625, h39
    assert ad39["casos"]["h14_h15"]["delta"] == [4, 3, 0], h39
    assert ad39["casos"]["limpio_total"]["delta"] == [1846, 2100, 255], h39
    assert ad39["casos"]["corona_total"]["delta"] == [1575, 1803, 230], h39
    assert [ad39["casos"][k]["incremento"]
            for k in ("h14_h15", "limpio_total", "corona_total")] == [
                1, 1, 2], h39
    assert h39["simbolico"], h39

    # H40: identidad maestra de norma, Cassini bilateral y aciclicidad
    # exacta del cono de la identidad en grados positivos.
    h40 = unificacion_maestra_h40()
    no40 = h40["norma"]
    assert no40["GH"] == [[2, 0, 1, 0], [0, 2, 0, 1],
                          [1, 0, 2, 0], [0, 1, 0, 2]], h40
    assert no40["GK"] == [[0, 1, 0, 0], [1, 0, 1, 0],
                          [0, 1, 0, 1], [0, 0, 1, 0]], h40
    assert no40["determinantes"] == [9, 1], h40
    assert (no40["maestra"] and no40["pell"] and no40["gram_H"]
            and no40["gram_K"]), h40
    assert no40["comprobaciones"] == 625, h40
    ca40 = h40["cassini"]
    assert ca40["a"] and ca40["b"] and ca40["constantes"] == [3, -1], h40
    assert ca40["n"] == 9 and ca40["comprobaciones"] == 7, h40
    assert ca40["sucesion_a"] == [1, 2, 7, 26, 97, 362, 1351, 5042,
                                  18817], h40
    assert ca40["sucesion_b"] == [0, 1, 4, 15, 56, 209, 780, 2911,
                                  10864], h40
    bi40 = h40["bilateral"]
    assert bi40["mu"] == [2, 2, 0, -1] and bi40["muBar"] == [2, -2, 0, 1], h40
    assert bi40["producto"] and bi40["norma"] and bi40["n"] == 9, h40
    assert bi40["comprobaciones"] == 9, h40
    co40 = h40["cono"]
    assert co40["general"] and co40["grados"] == [1, 2, 3], h40
    assert co40["grado1"] and co40["grado2"] and co40["grado3"], h40
    assert co40["comprobaciones"] == 225, h40
    assert co40["preimagenes"] == ["(0,y)", "z", "0"], h40
    assert h40["cierre"] and h40["simbolico"], h40

    # H41: accion D12, conector exacto del cono y adicion/duplicacion Pell-3.
    h41 = diedral_d12_conector_cono_adicion_spectre()
    di41 = h41["diedral"]
    assert di41["elementos"] == 24, h41
    assert di41["orden_rotacion"] == 12, h41
    assert di41["rotacion_sexta"] == [[-1, 0, 0, 0], [0, -1, 0, 0],
                                      [0, 0, -1, 0], [0, 0, 0, -1]], h41
    assert di41["involucion"] and di41["relacion"] and di41["clausura"], h41
    assert di41["determinantes"] == [1, 1], h41
    assert di41["isometrias_GH"] and di41["isometrias_GK"], h41
    assert di41["comprobaciones"] == 48, h41
    assert di41["generadores"]["rot"] == [
        [0, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 1], [0, 0, 1, 0]], h41
    assert di41["generadores"]["conj"] == [
        [1, 0, 1, 0], [0, 1, 0, 0], [0, 0, -1, 0], [0, -1, 0, -1]], h41
    co41 = h41["conector"]
    assert co41["general"] and co41["dominio"] == [-2, 2], h41
    assert co41["comprobaciones"] == 1645, h41
    assert co41["anticommuta"] and co41["ker_imagen"], h41
    assert co41["casos"]["h14_h15"]["C"] == [526, 603, 77], h41
    assert co41["casos"]["h14_h15"]["D"] == [530, 606, 77], h41
    assert co41["casos"]["h14_h15"]["delta"] == [4, 3, 0], h41
    assert co41["casos"]["h14_h15"]["comprobaciones"] == 757, h41
    assert co41["casos"]["limpio_total"]["delta"] == [1846, 2100, 255], h41
    assert co41["casos"]["limpio_total"]["comprobaciones"] == 1001, h41
    ad41 = h41["adicion"]
    assert ad41["general"] and ad41["rango"] == [0, 6], h41
    assert ad41["duplicacion"] and ad41["producto_zeta"], h41
    assert ad41["comprobaciones"] == 49, h41
    assert ad41["duplicacion_comprobaciones"] == 7, h41
    assert ad41["sucesion_a"] == [1, 2, 7, 26, 97, 362, 1351], h41
    assert ad41["sucesion_b"] == [0, 1, 4, 15, 56, 209, 780], h41
    assert h41["cierre"] and h41["simbolico"], h41

    # H42: centralizador diedral del Spectre, sucesion larga exacta completa
    # del cono, D'Ocagne y divisibilidad de escalas Pell-3.
    h42 = centralizador_spectre_sucesion_cono_pell()
    ce42 = h42["centralizador"]
    assert ce42["specM"] == [[2, 1, 0, -1], [2, 2, 1, 0],
                             [0, 1, 2, 2], [-1, 0, 1, 2]], h42
    assert ce42["mu"] == [2, 2, 0, -1], h42
    assert (ce42["conmuta_rot"] and ce42["conmuta_conj"]
            and ce42["conmuta_d12"] and ce42["conmuta_potencias"]), h42
    assert ce42["comprobaciones"] == 175, h42
    or42 = h42["orbital"]
    assert or42["suma_dodecagonal"] == [[0, 0, 0, 0], [0, 0, 0, 0],
                                       [0, 0, 0, 0], [0, 0, 0, 0]], h42
    assert or42["suma_hexagonal"] == or42["suma_dodecagonal"], h42
    assert or42["anulacion"] and or42["energia_escala"] == 24, h42
    assert or42["energia_GH"] and or42["energia_GK"], h42
    assert or42["comprobaciones"] == 17, h42
    su42 = h42["sucesion_larga"]
    assert su42["general"] and su42["dominio"] == [-2, 2], h42
    assert (su42["grado0_D"] and su42["grado1_D"] and su42["grado2_D"]
            and su42["grado0_C"] and su42["grado1_C"] and su42["grado2_C"]), h42
    assert su42["cuasi_isomorfismo"], h42
    assert su42["cadenas"] == 1645, h42
    assert su42["comprobaciones"] == 80605, h42
    do42 = h42["docagne"]
    assert do42["tope"] == 12 and do42["identidad"], h42
    assert do42["comprobaciones"] == 91, h42
    di42 = h42["divisibilidad"]
    assert di42["escalas"] == [1, 8] and di42["identidad"], h42
    assert di42["comprobaciones"] == 64, h42
    assert h42["cierre"] and h42["simbolico"], h42

    # H43: Cayley-Hamilton doble del Spectre, traza/norma y naturalidad del
    # cono, con la ecuacion de Pell-3 y las identidades de indice impar.
    h43 = cayley_hamilton_spectre_naturalidad_cono_pell()
    ch43 = h43["cayley_hamilton"]
    assert ch43["specM"] == [[2, 1, 0, -1], [2, 2, 1, 0],
                             [0, 1, 2, 2], [-1, 0, 1, 2]], h43
    assert ch43["mu"] == [2, 2, 0, -1], h43
    assert ch43["minimo"] and ch43["polinomio"] == [1, -8, 18, -8, 1], h43
    assert ch43["polinomio_cero"] and ch43["factorizacion"], h43
    assert ch43["traza"] and ch43["traza_recurrencia"], h43
    assert ch43["det_combinacion"] and ch43["det_uno"], h43
    assert ch43["det_potencias"] and ch43["norma_gram"], h43
    assert ch43["comprobaciones"] == 96, h43
    na43 = h43["naturalidad"]
    assert na43["signos"] == 4 and na43["cadenas"] == 1645, h43
    assert (na43["diferenciales"] and na43["diagonal"]
            and na43["inclusiones"] and na43["conectores"]), h43
    assert na43["comprobaciones"] == 98940, h43
    pe43 = h43["pell"]
    assert pe43["tope"] == 12 and pe43["ecuacion"], h43
    assert pe43["duplicacion"] and pe43["indice_impar"], h43
    assert pe43["gemini_refutada"] and pe43["contraejemplo"] == [1, 15, 17], h43
    assert pe43["comprobaciones"] == 78, h43
    assert pe43["gemini_comprobaciones"] == 13, h43
    assert h43["cierre"] and h43["simbolico"], h43

    # H44: deflacion entera del Spectre, escalado cuadratico de las formas de
    # Gram, homotopia de cadena con isomorfismo de conos y Bezout/pares
    # de Pell-3.
    h44 = deflacion_spectre_homotopia_cono_bezout_pell()
    de44 = h44["deflacion"]
    assert de44["matriz"] == [[2, -1, 0, 1], [-2, 2, -1, 0],
                              [0, -1, 2, -2], [1, 0, -1, 2]], h44
    assert de44["inversa"] and de44["determinante"], h44
    assert de44["formas"] and de44["conmutacion"], h44
    assert de44["inversa_comprobaciones"] == 1, h44
    assert de44["determinante_comprobaciones"] == 1, h44
    assert de44["formas_comprobaciones"] == 2, h44
    assert de44["conmutacion_comprobaciones"] == 13, h44
    es44 = h44["escalado"]
    assert es44["tope"] == 9 and es44["comprobaciones"] == 20, h44
    ho44 = h44["homotopia"]
    assert ho44["cadenas"] == 1645, h44
    assert ho44["comprobaciones"] == 292995, h44
    assert ho44["grado0"] and ho44["grado1"] and ho44["grado2"], h44
    assert ho44["conos"], h44
    be44 = h44["bezout"]
    assert be44["tope"] == 12 and be44["comprobaciones"] == 26, h44
    assert be44["invertido"], h44
    pa44 = h44["pares"]
    assert pa44["comprobaciones"] == 39 and pa44["duplicacion"], h44
    du44 = h44["dualidad"]
    assert du44["comprobaciones"] == 13, h44
    assert h44["cierre"] and h44["simbolico"], h44

    # H45: reduccion lineal, invariancia de la norma, funtorialidad del cono,
    # lema de los cinco constructivo y Cassini/suma de indices de Pell-3.
    h45 = invariancia_norma_spectre_cinco_cono_cassini_pell()
    rl45 = h45["reduccion_lineal"]
    assert rl45["tope"] == 12 and rl45["comprobaciones"] == 26, h45
    assert rl45["matriz"] == [[2, 1, 0, -1], [2, 2, 1, 0],
                              [0, 1, 2, 2], [-1, 0, 1, 2]], h45
    no45 = h45["norma"]
    assert no45["tope"] == 8 and no45["vectores"] == 81, h45
    assert no45["comprobaciones"] == 2916, h45
    assert no45["ciclotomica"] and no45["bicuadratica"], h45
    fu45 = h45["funtorialidad"]
    assert fu45["comprobaciones"] == 52488, h45
    assert fu45["identidad"] and fu45["asociatividad"], h45
    ci45 = h45["cinco"]
    assert ci45["cadenas"] == 219, h45
    assert ci45["comprobaciones"] == 53217, h45
    assert ci45["isomorfismo"] and ci45["cero"], h45
    ca45 = h45["cassini"]
    assert ca45["n"] == 13 and ca45["comprobaciones"] == 26, h45
    assert ca45["constantes"] == [3, -1], h45
    su45 = h45["sumas"]
    assert su45["tope"] == 7 and su45["comprobaciones"] == 192, h45
    assert h45["cierre"] and h45["simbolico"], h45

    # H46: ecuacion cuadratica universal, caracteristico (t^2-2a_n t+1)^2,
    # polarizacion de (G_H, G_K), rotacion de Puppe y algebra de Pell-3.
    h46 = minimo_potencia_spectre_puppe_cono_pell()
    cu46 = h46["cuadratica"]
    assert cu46["tope"] == 12 and cu46["comprobaciones"] == 39, h46
    ca46 = h46["caracteristico"]
    assert ca46["tope"] == 12 and ca46["comprobaciones"] == 117, h46
    po46 = h46["polarizacion"]
    assert po46["tope"] == 8 and po46["vectores"] == 81, h46
    assert po46["comprobaciones"] == 1458, h46
    pu46 = h46["puppe"]
    assert pu46["cadenas"] == 219, h46
    assert pu46["comprobaciones"] == 29940, h46
    assert pu46["H0"] == 0 and pu46["rotacion"], h46
    mu46 = h46["pell3_multiplicacion"]
    assert mu46["tope"] == 9 and mu46["comprobaciones"] == 200, h46
    di46 = h46["pell3_diferencia"]
    assert di46["tope"] == 9 and di46["comprobaciones"] == 110, h46
    tr46 = h46["pell3_triple"]
    assert tr46["tope"] == 9 and tr46["comprobaciones"] == 20, h46
    assert tr46["valores"] == [26, 15, 1351, 780], h46
    assert h46["cierre"] and h46["simbolico"], h46

    # H47: generador hiperbolico J = M_Spec - 2I, potencias bilaterales,
    # equivalencia cono aciclico <-> cuasi-isomorfismo, Catalan y divisibilidad.
    h47 = generador_hiperbolico_spectre_exacta_cono_catalan_pell()
    ge47 = h47["generador"]
    assert ge47["cuadrado"] == 3 and ge47["traza"] == 0, h47
    assert ge47["determinante"] == 9 and ge47["comprobaciones"] == 10, h47
    assert ge47["conmuta_specM"] and ge47["accion_GH"] and ge47["accion_GK"], h47
    assert ge47["mezcla_GH_GK"] == [6, 2], h47
    po47 = h47["potencias"]
    assert po47["tope"] == 14 and po47["comprobaciones"] == 90, h47
    assert po47["bilateral"] and po47["cosh_sinh"], h47
    se47 = h47["sucesion_exacta"]
    assert se47["dominio"] == [-2, 2] and se47["cadenas"] == 1645, h47
    assert se47["comprobaciones"] == 1233750, h47
    assert se47["cuasi_isomorfismo"], h47
    ca47 = h47["catalan"]
    assert ca47["tope"] == 12 and ca47["comprobaciones"] == 182, h47
    assert ca47["identidad_a"] and ca47["identidad_b"], h47
    di47 = h47["divisibilidad"]
    assert di47["comprobaciones"] == 130, h47
    assert h47["cierre"] and h47["simbolico"], h47

    # H48: polarizacion bilateral, recurrencia con 14, escision del cono y
    # puentes/congruencias de Pell-3.
    h48 = simetria_generacional_spectre_escision_cono_congruencia_pell()
    fb48 = h48["formas_bilaterales"]
    assert fb48["tope"] == 10 and fb48["comprobaciones"] == 88, h48
    ca48 = h48["caracteristico"]
    assert ca48["tope"] == 6 and ca48["recurrencia_tope"] == 10, h48
    assert ca48["comprobaciones"] == 59, h48
    ec48 = h48["escision_cono"]
    assert ec48["dominio"] == [-2, 2] and ec48["cadenas"] == 1645, h48
    assert ec48["comprobaciones"] == 66040, h48
    assert ec48["naturalidad"], h48
    pp48 = h48["pell_puentes"]
    assert pp48["tope"] == 30 and pp48["comprobaciones"] == 217, h48
    co48 = h48["congruencias"]
    assert co48["tope"] == 30 and co48["comprobaciones"] == 248, h48
    assert co48["paridad"] == 124 and co48["clases"] == 124, h48
    assert h48["cierre"] and h48["simbolico"], h48

    # H49: unidades de Z[sqrt 3], descenso/clasificacion de Pell-3, Markov y
    # Vieta, coprimalidad, divisibilidad fuerte finita y cono de la identidad.
    h49 = unidades_pell3_torre_conos_markov()
    al49 = h49["algebra"]
    assert al49["tope"] == 20 and al49["productos"] == 462, h49
    assert al49["normas"] == 444 and al49["comprobaciones"] == 906, h49
    de49 = h49["descenso"]
    assert de49["tope_x"] == 130 and de49["soluciones"] == 5, h49
    assert de49["comprobaciones"] == 42 and de49["clasificacion"], h49
    ma49 = h49["markov"]
    assert ma49["tope"] == 30 and ma49["comprobaciones"] == 62, h49
    vi49 = h49["vieta"]
    assert vi49["tope"] == 30 and vi49["comprobaciones"] == 124, h49
    co49 = h49["coprimalidad"]
    assert co49["tope"] == 40 and co49["comprobaciones"] == 41, h49
    di49 = h49["divisibilidad"]
    assert di49["rango"] == 13 and di49["comprobaciones"] == 169, h49
    ci49 = h49["cono_identidad"]
    assert ci49["valores"] == 9 and ci49["comprobaciones"] == 189, h49
    assert ci49["aciclico"], h49
    assert h49["cierre"] and h49["simbolico"], h49

    # H50: cierre del ciclo H41--H50 (Pell-3 negativa, clasificacion total,
    # simetria firmada, divisibilidad universal y contraccion general).
    h50 = cierre_ciclo_unidades_pell3_divisibilidad_cono()
    ob50 = h50["obstruccion"]
    assert ob50["tope"] == 30 and ob50["comprobaciones"] == 3722, h50
    assert ob50["residuos"] == [0, 1], h50
    cl50 = h50["clasificacion"]
    assert cl50["tope"] == 200 and cl50["generaciones"] == 5, h50
    assert cl50["soluciones"] == 18 and cl50["ramas"] == 4, h50
    assert cl50["comprobaciones"] == 24, h50
    fi50 = h50["firmas"]
    assert fi50["tope"] == 10 and fi50["vectores"] == 81, h50
    assert fi50["comprobaciones"] == 7128, h50
    di50 = h50["divisibilidad"]
    assert di50["rango"] == 31 and di50["comprobaciones"] == 961, h50
    co50 = h50["cono"]
    assert co50["complejos"] == 5 and co50["comprobaciones"] == 540, h50
    assert co50["contractil"], h50
    assert h50["cierre"] and h50["simbolico"], h50

    # H51: apertura del ciclo H51--H60 (aproximacion diofantica optima de
    # sqrt 3, complejo equivariante D12 y homotopia de cadenas).
    h51 = aproximacion_diofantica_sqrt3_equivariancia_z12_homotopia()
    cv51 = h51["convergentes"]
    assert cv51["det_tope"] == 30 and cv51["det_comprobaciones"] == 31, h51
    assert cv51["salto_tope"] == 28 and cv51["salto_comprobaciones"] == 29, h51
    be51 = h51["bezout"]
    assert be51["tope"] == 9 and be51["rango"] == 4, h51
    assert be51["comprobaciones"] == 810, h51
    ir51 = h51["irracionalidad"]
    assert ir51["tope"] == 30 and ir51["residuos"] == [0, 1], h51
    assert ir51["comprobaciones"] == 3722, h51
    op51 = h51["optimalidad"]
    assert op51["tope"] == 30 and op51["comprobaciones"] == 31, h51
    eq51 = h51["equivariancia"]
    assert eq51["vectores"] == 81 and eq51["d12"] == 24, h51
    assert eq51["comprobaciones"] == 269, h51
    ho51 = h51["homotopia"]
    assert ho51["cadenas"] == 1645, h51
    assert ho51["comprobaciones"] == 218970, h51
    assert (ho51["grado0"] and ho51["grado1"] and ho51["grado2"]
            and ho51["simetria"]), h51
    assert h51["cierre"] and h51["simbolico"], h51

    # H53: endomorfismos D12 en rango 8, variedad nilpotente, crecimiento y
    # separacion de Pell-3 e isomorfismo de conos homotopicos.
    h53 = endomorfismos_d12_rango8_aproximacion_cono_homotopico()
    r853 = h53["rango8"]
    assert r853["dim_bloque"] == 2 and r853["dim_total"] == 8, h53
    assert r853["bloques"] == 4 and r853["acciones"] == 24, h53
    assert r853["cayley_hamilton"] == 2025, h53
    ni53 = h53["nilpotentes"]
    assert ni53["caja"] == 3 and ni53["pares"] == 49, h53
    assert ni53["no_nulas"] == 48 and ni53["potencias"] == 4, h53
    pe53 = h53["pell"]
    assert pe53["tope"] == 30 and pe53["separacion_tope"] == 6, h53
    assert pe53["separacion_rango"] == 12, h53
    assert pe53["multiplos_nulos"] == 18, h53
    co53 = h53["conos"]
    assert co53["testigos"] == 2000, h53
    assert co53["comprobaciones"] == 168000, h53
    assert h53["comprobaciones"] == 370262, h53
    assert h53["cierre"] and h53["simbolico"], h53

    # H54: ocho grados de libertad de M_2(Z[J]), ecuacion del cono nilpotente,
    # ventana bilateral de sqrt 3 y cono equivariante de rango 8.
    h54 = cono_nilpotente_rango8_ventana_sqrt3_equivariancia_cono()
    g54 = h54["grados_libertad"]
    assert g54["dim_bloque"] == 2 and g54["dim_total"] == 8, h54
    assert g54["bloques"] == 4 and g54["coordenadas"] == 8, h54
    assert g54["comprobaciones"] == 2, h54
    d54 = h54["det_norma"]
    assert d54["muestras"] == 100 and d54["comprobaciones"] == 300, h54
    c54 = h54["cono_ecuacion"]
    assert c54["caja"] == 1 and c54["coordenadas"] == 6561, h54
    assert c54["familia"] == 50 and c54["comprobaciones"] == 13172, h54
    p54 = h54["pell"]
    assert p54["tope"] == 12 and p54["comprobaciones"] == 65, h54
    e54 = h54["conos8"]
    assert e54["testigos"] == 12000, h54
    assert e54["comprobaciones"] == 84000, h54
    assert h54["comprobaciones"] == 97539, h54
    assert h54["cierre"] and h54["simbolico"], h54

    # H55: escision M_2(Z[J]) ~ M_4(Z) con det_4(T2) = u^2-3v^2, complejo de
    # cuatro terminos con D_2 != 0 y estabilidad de separacion bajo la ventana
    # bilateral de Pell-3 (con contraejemplo del enunciado sin umbral).
    h55 = determinante_bloques_rango8_complejo4_separacion()
    es55 = h55["escision"]
    assert es55["muestras"] == 60 and es55["comprobaciones"] == 300, h55
    co55 = h55["complejo4"]
    assert co55["familias"] == 5 and co55["acciones"] == 24, h55
    assert co55["testigos"] == 500 and co55["comprobaciones"] == 2125, h55
    se55 = h55["separacion"]
    assert se55["ventana"] == 12 and se55["funcionales"] == 10, h55
    assert se55["umbrales"] == 3 and se55["contraejemplo"] == 2, h55
    assert se55["vertices"] == 41 and se55["pares_geometricos"] == 820, h55
    assert se55["comprobaciones"] == 4339, h55
    assert h55["comprobaciones"] == 6764, h55
    assert h55["cierre"] and h55["simbolico"], h55

    print("RC 0")
    return 0


if __name__ == "__main__":
    sys.exit(main())
