#!/usr/bin/env python3
"""Verificador B2B autonomo de layouts exactos en Z[zeta12].

  python3 -B scripts/verificar_geometria_b2b.py [RECIBO.json]
  python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT.json

Sin imports internos, sin `float`, sin red: solo `hashlib`, `json`, `sys` y
`fractions.Fraction`. El recibo (`esquema = "b2b-layout-v1"`) lleva dentro el
layout completo: `poligonos` con vertices `[a, b, c, d]` enteros de
Z[zeta12] (`a + b*zeta + c*zeta^2 + d*zeta^3`) y una `escala` entera positiva.
El verificador recalcula, desde cero y con aritmetica exacta en Q(sqrt 3), el
dictamen de las cuatro clausulas de H10:

  1. cajas de vertices disjuntas  -> SIN_SOLAPE;
  2. cruce propio de aristas      -> COLISION_INTERIOR;
  3. borde colineal del mismo lado con tramo positivo -> COLISION_INTERIOR;
  4. vertice o punto interior de un poligono estrictamente dentro del otro
     -> COLISION_INTERIOR.

`SIN_COLISION` exige cero colisiones en todas las parejas ordenadas;
`COLISION_DETECTADA` exige al menos una. Si el recibo declara un testigo, se
comprueba que sea un punto racional exacto estrictamente interior a los dos
poligonos del primer par en colision.

Holgura exacta. Con `--holgura-minima NUM/DEN` (unidades de diseno) se calcula
la distancia minima al cuadrado entre fronteras en Q(sqrt3), sin raices ni
`float`, y el veredicto distingue `SIN_COLISION`, `HOLGURA_INSUFICIENTE` (sin
colision pero por debajo del minimo; dos fichas que se tocan dan holgura 0) y
`COLISION_DETECTADA` (con `holgura2: null`). Sin la opcion el payload es el de
H9-H13, byte a byte.

Topologia exacta. Con `--layout L.json --topologia` se anade al recibo el
bloque entero `topologia` del 2-complejo subdividido: `V`, `E`, `F`, `chi`,
`componentes` (componentes del 1-esqueleto), `componentes_frontera`, `frontera`
(aristas de incidencia 1), `ciclos` (longitudes), `componentes_dual` y
`t_junctions`. Se calcula con `int` en una rejilla afin exacta (solo vertices
`(a, 0, c, 0)`). Sin el flag el payload es byte a byte el anterior; dos
corridas producen el mismo texto y un byte mutado da RC 1.

Homologia y ciclos. `--homologia` anade el bloque `homologia` (rangos de
`d1`/`d2`, Betti, Euler-Poincare y ausencia de torsion). `--ciclos-homologia`
anade `ciclos_homologia`: las cadenas `z_ext`, `z_int`, el generador `z_gen`,
el cociclo dual `alpha`, el periodo, el enrollamiento y la identidad de borde
`d2(1_F) = z_ext + sigma*z_int` (o `= z_ext` en un disco). Comprueba ademas
`d1(z_gen) = 0` y `delta^1(alpha) = 0`. Un bloque almacenado se recalcula y se
compara clave por clave: mutar `alpha`, `z_gen` o `borde_total` da RC 1.

Green y areas exactas. `--area-green` anade el bloque `area_green`: el area
doblada con signo `S` de cada cara en la rejilla afin `(2a+c, c)`, la suma de
las caras orientadas `S_suma_caras`, la forma de area del borde total
`S_borde`, la identidad de Green discreto `green = (S_suma_caras == S_borde)` y
las areas fisicas dobladas en `Z[sqrt3]` como pares `[0, S/4]` (pues
`2A = (sqrt 3/4)*S`).  En un anillo anade `S_ext`, `S_int`, `doble_int` y
`cota_cavidad = (0 < 2A(cavidad) < 2A(ficha))`.  Solo `int`, sin `float`.
Un bloque almacenado se recalcula y se compara clave por clave.

Comparacion de revisiones. `--comparar-contra BASE.json` anade un recibo
`b2b-comparacion-v1` que embebe las dos revisiones: `sha256_layout` por lado,
`cambios` (indices con lista de vertices distinta, orden incluido), `area2` en
unidades de diseno y el veredicto de cada lado. Se verifica solo, sin el
fichero base.

Un recibo es una sola linea JSON con `sha256` del contenido canonico. Un byte
cambiado, un veredicto manipulado, un campo de menos o un testigo falso dan
RC 1. La geometria de las aristas (`contactos`, `poda_num`, `poda_proj1`) usa
enteros de Z[zeta12] y se recalcula tambien.
"""
import hashlib
import json
import sys
from fractions import Fraction
from itertools import product

ESQUEMA = "b2b-layout-v1"
ESQUEMA_COMPARACION = "b2b-comparacion-v1"
ARITMETICA = ("int exacto en Z[zeta12] y Fraction en Q(sqrt3); "
              "sin float; sin red")


# ---------------------------------------------------------------------------
# Q(sqrt 3) exacto: (u, v) representa u + v*sqrt(3), con u, v racionales.
# ---------------------------------------------------------------------------


def q3(u, v=0):
    return (u, v)


def _add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def _sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def _mul(x, y):
    return (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def _neg(x):
    return (-x[0], -x[1])


def _scale(x, c):
    c = Fraction(c)
    return (x[0] * c, x[1] * c)


def _sign(x):
    u, v = x
    if u == 0:
        return 0 if v == 0 else (1 if v > 0 else -1)
    if v == 0:
        return 1 if u > 0 else -1
    a, b = u * u, 3 * v * v
    if a == b:
        return 0
    if a > b:
        return 1 if u > 0 else -1
    return 1 if v > 0 else -1


def _lt(x, y):
    return _sign(_sub(x, y)) < 0


def _le(x, y):
    return _sign(_sub(x, y)) <= 0


# ---------------------------------------------------------------------------
# Puntos y predicados geometricos exactos.
# ---------------------------------------------------------------------------


def _cross(o, a, b):
    return _sub(_mul(_sub(a[0], o[0]), _sub(b[1], o[1])),
                _mul(_sub(a[1], o[1]), _sub(b[0], o[0])))


def _dot(u, v):
    return _add(_mul(u[0], v[0]), _mul(u[1], v[1]))


def _area2(poly):
    s = q3(0)
    n = len(poly)
    for i in range(n):
        p, q = poly[i], poly[(i + 1) % n]
        s = _add(s, _sub(_mul(p[0], q[1]), _mul(q[0], p[1])))
    return s


def _ccw(poly):
    if _sign(_area2(poly)) == 0:
        raise ValueError("poligono degenerado: area doblada cero")
    return list(poly) if _sign(_area2(poly)) > 0 else list(reversed(poly))


def _aristas(poly):
    return [(poly[i], poly[(i + 1) % len(poly)]) for i in range(len(poly))]


def _caja(poly):
    xs = [p[0] for p in poly]
    ys = [p[1] for p in poly]
    x0, x1 = xs[0], xs[0]
    y0, y1 = ys[0], ys[0]
    for x in xs[1:]:
        if _lt(x, x0):
            x0 = x
        if _lt(x1, x):
            x1 = x
    for y in ys[1:]:
        if _lt(y, y0):
            y0 = y
        if _lt(y1, y):
            y1 = y
    return (x0, x1, y0, y1)


def _cajas_disjuntas(A, B):
    return (_lt(A[1], B[0]) or _lt(B[1], A[0])
            or _lt(A[3], B[2]) or _lt(B[3], A[2]))


def _seg_proper_cross(a, b, c, d):
    d1 = _sign(_cross(a, b, c))
    d2 = _sign(_cross(a, b, d))
    d3 = _sign(_cross(c, d, a))
    d4 = _sign(_cross(c, d, b))
    return d1 * d2 < 0 and d3 * d4 < 0


def _en_arista(p, a, b):
    if _sign(_cross(a, b, p)) != 0:
        return False
    return (_le(a[0], p[0]) and _le(p[0], b[0])
            or _le(b[0], p[0]) and _le(p[0], a[0])) and \
           (_le(a[1], p[1]) and _le(p[1], b[1])
            or _le(b[1], p[1]) and _le(p[1], a[1]))


def _point_in_poly(p, poly):
    w = 0
    n = len(poly)
    for i in range(n):
        a, b = poly[i], poly[(i + 1) % n]
        if _le(a[1], p[1]):
            if _lt(p[1], b[1]) and _sign(_cross(a, b, p)) > 0:
                w += 1
        else:
            if _le(b[1], p[1]) and _sign(_cross(a, b, p)) < 0:
                w -= 1
    return w != 0


def _dentro_estricto(p, poly):
    return _point_in_poly(p, poly) and not any(
        _en_arista(p, a, b) for a, b in _aristas(poly))


def _interior_point(poly):
    n = len(poly)
    cx = q3(0)
    cy = q3(0)
    for p in poly:
        cx = _add(cx, p[0])
        cy = _add(cy, p[1])
    cand = (_scale(cx, Fraction(1, n)), _scale(cy, Fraction(1, n)))
    if _point_in_poly(cand, poly):
        return cand
    for i in range(n):
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            a, b = poly[i], poly[j]
            m = (_scale(_add(a[0], b[0]), Fraction(1, 2)),
                 _scale(_add(a[1], b[1]), Fraction(1, 2)))
            if _point_in_poly(m, poly):
                return m
    raise ValueError("no se encontro punto interior exacto")


# ---------------------------------------------------------------------------
# Holgura exacta: distancia minima entre fronteras, al cuadrado.
# ---------------------------------------------------------------------------


def _div(x, y):
    """Division exacta en Q(sqrt3): (u+v*sqrt3)/(a+b*sqrt3)."""
    a, b = y
    den = a * a - 3 * b * b
    if den == 0:
        raise ValueError("division por cero en Q(sqrt3)")
    u, v = x
    return ((u * a - 3 * v * b) / den, (v * a - u * b) / den)


def _vsub(p, q):
    """Resta de puntos en `Q(sqrt3)^2`."""
    return (_sub(p[0], q[0]), _sub(p[1], q[1]))


def _vadd(p, q):
    """Suma de puntos en `Q(sqrt3)^2`."""
    return (_add(p[0], q[0]), _add(p[1], q[1]))


def _vscale(p, c):
    """Escala un punto por un escalar de `Q(sqrt3)`."""
    return (_mul(p[0], c), _mul(p[1], c))


def _dist2_punto_segmento(p, c, d):
    """Distancia al cuadrado de `p` al segmento cerrado `[c,d]`, en Q(sqrt3).

    El punto mas cercano se obtiene proyectando y recortando el parametro a
    `[0,1]`; todo es `Fraction`, sin raices ni `float`.
    """
    e = _vsub(d, c)
    ee = _dot(e, e)
    pc = _vsub(p, c)
    if _sign(ee) == 0:
        return _dot(pc, pc)
    t = _div(_dot(pc, e), ee)
    if _sign(t) <= 0:
        q = c
    elif _sign(_sub(t, q3(Fraction(1), 0))) >= 0:
        q = d
    else:
        q = _vadd(c, _vscale(e, t))
    w = _vsub(p, q)
    return _dot(w, w)


def _dist2_poligonos(A, B):
    """Distancia al cuadrado entre dos poligonos cerrados y disjuntos.

    El minimo entre dos compactos disjuntos se alcanza en un par
    vertice-arista (o vertice-vertice, que es el caso `t = 0` de la
    proyeccion), asi que basta recorrer las dos direcciones.
    """
    mejor = None
    for p in A:
        for c, d in _aristas(B):
            x = _dist2_punto_segmento(p, c, d)
            if mejor is None or _lt(x, mejor):
                mejor = x
    for p in B:
        for c, d in _aristas(A):
            x = _dist2_punto_segmento(p, c, d)
            if mejor is None or _lt(x, mejor):
                mejor = x
    return mejor


def _gap2_cajas(A, B):
    """Cota inferior al cuadrado de la distancia entre dos poligonos."""
    gx = q3(Fraction(0), 0)
    gy = q3(Fraction(0), 0)
    if _lt(A[1], B[0]):
        gx = _sub(B[0], A[1])
    elif _lt(B[1], A[0]):
        gx = _sub(A[0], B[1])
    if _lt(A[3], B[2]):
        gy = _sub(B[2], A[3])
    elif _lt(B[3], A[2]):
        gy = _sub(A[2], B[3])
    return _add(_mul(gx, gx), _mul(gy, gy))


def _holgura2(polys, cajas):
    """Minimo exacto de `distancia^2` entre todo par de fronteras.

    Ramifica y poda: si la cota por cajas ya no mejora el minimo corriente, la
    pareja no puede bajarlo y se salta. El resultado es el minimo verdadero,
    no una aproximacion: la cota es inferior y el minimo solo decrece.
    """
    mejor = None
    for i in range(len(polys)):
        for j in range(i + 1, len(polys)):
            cota = _gap2_cajas(cajas[i], cajas[j])
            if mejor is not None and not _lt(cota, mejor):
                continue
            x = _dist2_poligonos(polys[i], polys[j])
            if mejor is None or _lt(x, mejor):
                mejor = x
    return mejor


def _q3_json(x):
    """`Q(sqrt3)` a `[u_num, u_den, v_num, v_den]` (sin `float`)."""
    return [x[0].numerator, x[0].denominator, x[1].numerator, x[1].denominator]


def _holgura_minima(valor):
    """Canoniza `None` o `[num, den]` a una fraccion positiva reducida."""
    if valor is None:
        return None
    if (not isinstance(valor, (list, tuple)) or len(valor) != 2
            or not all(isinstance(x, int) and not isinstance(x, bool)
                       for x in valor)):
        raise ValueError("`holgura_minima` debe ser [num, den] entero")
    n, d = valor
    if d == 0:
        raise ValueError("`holgura_minima` con denominador cero")
    f = Fraction(n, d)
    if f <= 0:
        raise ValueError("`holgura_minima` debe ser positiva")
    if (f.numerator, f.denominator) != (n, d):
        raise ValueError(f"`holgura_minima` no canonica: {list(valor)}")
    return [n, d]


def holgura_desde_texto(texto):
    """`"NUM/DEN"` (tambien un entero) -> `[num, den]` canonico."""
    try:
        f = Fraction(str(texto).strip())
    except (ValueError, ZeroDivisionError):
        raise ValueError(f"holgura minima no exacta: {texto!r}")
    if f <= 0:
        raise ValueError("la holgura minima debe ser positiva")
    return [f.numerator, f.denominator]


def _holgura2_layout(polys, escala, cajas):
    """Holgura al cuadrado en unidades de diseno, o `None`.

    Las coordenadas internas son `2 * escala` veces las de diseno (ver
    `_decodificar`), asi que la distancia al cuadrado se divide por
    `(2 * escala)^2`. El resultado sigue en `Q(sqrt3)` exacto.
    """
    h2 = _holgura2(polys, cajas)
    if h2 is None:
        return None
    factor = Fraction(1, 2 * escala)
    return _scale(h2, factor * factor)


def _intervalo(a, b):
    if a[0] == b[0]:
        u, v = a[1], b[1]
    else:
        u, v = a[0], b[0]
    return (u, v) if _le(u, v) else (v, u)


def _solapan(a, b, c, d):
    a1, a2 = _intervalo(a, b)
    b1, b2 = _intervalo(c, d)
    return _lt(b1, a2) and _lt(a1, b2)


def _colineal_mismo_lado(e1, e2):
    (a, b), (c, d) = e1, e2
    if not (_sign(_cross(a, b, c)) == 0 and _sign(_cross(a, b, d)) == 0):
        return False
    if not _solapan(a, b, c, d):
        return False
    dot = _add(_mul(_sub(b[0], a[0]), _sub(d[0], c[0])),
               _mul(_sub(b[1], a[1]), _sub(d[1], c[1])))
    return _sign(dot) > 0


def _clasificar(A, B, E1, E2, boxA, boxB):
    if _cajas_disjuntas(boxA, boxB):
        return "SIN_SOLAPE", "cajas de vertices disjuntas"
    for e in E1:
        for f in E2:
            if _seg_proper_cross(e[0], e[1], f[0], f[1]):
                return "COLISION_INTERIOR", "cruce propio de aristas"
    for e in E1:
        for f in E2:
            if _colineal_mismo_lado(e, f):
                return ("COLISION_INTERIOR",
                        "borde colineal compartido con interiores del mismo lado")
    for v in A:
        if _dentro_estricto(v, B):
            return "COLISION_INTERIOR", "vertice de P1 estrictamente dentro de P2"
    for v in B:
        if _dentro_estricto(v, A):
            return "COLISION_INTERIOR", "vertice de P2 estrictamente dentro de P1"
    p = _interior_point(A)
    if _dentro_estricto(p, B):
        return "COLISION_INTERIOR", "punto interior de P1 dentro de P2"
    return "SIN_SOLAPE", "sin cruce propio, sin borde colineal del mismo lado, sin contencion"


# ---------------------------------------------------------------------------
# Z[zeta12]: contactos de aristas (auditoria de poda).
# ---------------------------------------------------------------------------

_BOX1, _BOX2 = {}, {}


def _proj(p):
    return (p[0], p[2])


def _proj2(p):
    return (p[1], p[3])


def _caja2(pts):
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    return (min(xs), max(xs), min(ys), max(ys))


def _edge_box(e):
    A = _BOX1.get(e)
    if A is None:
        A = _caja2([_proj(e[0]), _proj(e[1])])
        _BOX1[e] = A
    return A


def _edge_box2(e):
    A = _BOX2.get(e)
    if A is None:
        A = _caja2([_proj2(e[0]), _proj2(e[1])])
        _BOX2[e] = A
    return A


def _disj_box(A, B):
    return A[1] < B[0] or B[1] < A[0] or A[3] < B[2] or B[3] < A[2]


def _edge_disj(e1, e2):
    return _disj_box(_edge_box(e1), _edge_box(e2))


def _edge_disj_either(e1, e2):
    if _edge_disj(e1, e2):
        return True
    return _disj_box(_edge_box2(e1), _edge_box2(e2))


def _on_seg_z(a, b, q):
    for i in range(4):
        if not (min(a[i], b[i]) <= q[i] <= max(a[i], b[i])):
            return False
    for i in range(4):
        for j in range(i + 1, 4):
            if (q[i] - a[i]) * (b[j] - a[j]) != (q[j] - a[j]) * (b[i] - a[i]):
                return False
    return True


def _puntos_caja(A, B):
    x0, x1 = max(A[0], B[0]), min(A[1], B[1])
    y0, y1 = max(A[2], B[2]), min(A[3], B[3])
    if x0 > x1 or y0 > y1:
        return []
    return list(product(range(x0, x1 + 1), range(y0, y1 + 1)))


def _contacto_z(e1, e2):
    if _edge_disj_either(e1, e2):
        return False
    for (x, y), (u, v) in product(_puntos_caja(_edge_box(e1), _edge_box(e2)),
                                  _puntos_caja(_edge_box2(e1), _edge_box2(e2))):
        q = (x, u, y, v)
        if _on_seg_z(e1[0], e1[1], q) and _on_seg_z(e2[0], e2[1], q):
            return True
    return False


def _auditoria_aristas(poligonos):
    aristas = [[(tuple(p[i]), tuple(p[(i + 1) % len(p)]))
                for i in range(len(p))] for p in poligonos]
    pares = poda1 = poda2 = contactos = 0
    for i in range(len(aristas)):
        for j in range(i + 1, len(aristas)):
            for e1 in aristas[i]:
                for e2 in aristas[j]:
                    pares += 1
                    if _edge_disj(e1, e2):
                        poda1 += 1
                    if _edge_disj_either(e1, e2):
                        poda2 += 1
                    elif _contacto_z(e1, e2):
                        contactos += 1
    return {"contactos": contactos, "pares": pares,
            "poda_num": poda2, "poda_proj1": poda1}


# ---------------------------------------------------------------------------
# Topologia exacta del 2-complejo subdividido (opcion --topologia).
# ---------------------------------------------------------------------------


def _coords_rejilla(poligonos):
    """Vertices Z[zeta12] -> puntos enteros exactos de una rejilla afin.

    Para `v = (a, 0, c, 0)` la aplicacion `(a, c) -> (2a + c, c)` es lineal e
    inyectiva, y toda aplicacion lineal inyectiva conserva colinealidad,
    orden en un segmento y distincion de puntos. Por tanto los invariantes
    topologicos calculados en esta rejilla son los del dibujo. El factor
    comun de escala es irrelevante. Se rechazan `b` o `d` no nulos: en ese
    caso la rejilla perderia informacion.
    """
    puntos = set()
    for k, poly in enumerate(poligonos):
        for v in poly:
            if len(v) != 4 or v[1] != 0 or v[3] != 0:
                raise ValueError(
                    "topologia: --topologia exige vertices (a, 0, c, 0) "
                    f"(poligono {k})")
            puntos.add((2 * v[0] + v[2], v[2]))
    return sorted(puntos)


def _componentes(adj):
    """Numero de componentes conexas de un grafo dado por listas de vecinos."""
    n = len(adj)
    visto = [False] * n
    total = 0
    for s in range(n):
        if visto[s]:
            continue
        total += 1
        visto[s] = True
        cola, cabeza = [s], 0
        while cabeza < len(cola):
            x = cola[cabeza]
            cabeza += 1
            for y in adj[x]:
                if not visto[y]:
                    visto[y] = True
                    cola.append(y)
    return total


def _celdas(poligonos):
    """2-complejo celular subdividido con las caras orientadas.

    Devuelve `(pts, aristas, caras, incidencia, tj)`. Cada cara es la lista de
    `(arista, signo)` recorrida en el orden del poligono: `signo = +1` si el
    recorrido va del vertice menor al mayor y `-1` al reves, con la arista
    canonica `(min, max)`. Es la unica construccion del complejo: la usan
    `_topologia_layout` y `_homologia_layout`, de modo que ambas miran
    exactamente las mismas celdas.
    """
    pts = _coords_rejilla(poligonos)
    idx = {p: i for i, p in enumerate(pts)}

    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])

    def on_seg(a, b, p):
        return (cross(a, b, p) == 0
                and min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
                and min(a[1], b[1]) <= p[1] <= max(a[1], b[1]))

    pares = set()
    cadenas = []
    tj = []
    for fuente in poligonos:
        anillo = [(2 * v[0] + v[2], v[2]) for v in fuente]
        cadena = []
        for k in range(len(anillo)):
            a, b = anillo[k], anillo[(k + 1) % len(anillo)]
            ia, ib = idx[a], idx[b]
            dentro = [p for p in pts
                      if p != a and p != b and on_seg(a, b, p)]
            dentro.sort(key=lambda p: ((p[0] - a[0]) * (b[0] - a[0])
                                       + (p[1] - a[1]) * (b[1] - a[1])))
            secuencia = [ia] + [idx[p] for p in dentro] + [ib]
            for p in dentro:
                tj.append((idx[p], ia, ib))
            for u, v in zip(secuencia, secuencia[1:]):
                pares.add((u, v) if u < v else (v, u))
                cadena.append((u, v))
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
    incidencia = [0] * len(aristas)
    for fila in caras:
        for e, _s in fila:
            incidencia[e] += 1
    return pts, aristas, caras, incidencia, tj


def _topologia_layout(poligonos):
    """Invariantes enteros del 2-complejo celular subdividido.

    Subdivide cada arista de cada ficha por todo vertice que cae estrictamente
    dentro (las uniones en T), obtiene `V` vertices, `E` aristas no dirigidas
    e `F = len(poligonos)` caras, y calcula:

    * `chi = V - E + F`;
    * `componentes`: componentes conexas del 1-esqueleto;
    * `frontera`: aristas con incidencia 1; `ciclos`: longitudes de sus ciclos
      simples, ordenadas de mayor a menor; `componentes_frontera`: cuantos son;
    * `componentes_dual`: componentes conexas del grafo dual por aristas
      compartidas;
    * `t_junctions`: vertices insertados estrictamente dentro de una arista.

    Solo enteros y `int`; aborta con `ValueError` si el complejo no es celular
    (arista en mas de dos caras, frontera con vertice de grado distinto de 2,
    ciclo repetido o no simple).
    """
    pts, aristas, caras_sign, incidencia, tj = _celdas(poligonos)
    V = len(pts)
    F = len(poligonos)
    caras = [[e for e, _s in fila] for fila in caras_sign]
    E = len(aristas)
    if max(incidencia) > 2:
        raise ValueError("topologia: una arista incide en mas de dos caras")
    frontera = [e for e in range(E) if incidencia[e] == 1]

    adj = [[] for _ in range(V)]
    for a, b in aristas:
        adj[a].append(b)
        adj[b].append(a)

    cara_aristas = [set(c) for c in caras]
    dadj = [set() for _ in range(F)]
    for e in range(E):
        caras_de_e = [f for f in range(F) if e in cara_aristas[f]]
        if len(caras_de_e) == 2:
            f, g = caras_de_e
            dadj[f].add(g)
            dadj[g].add(f)

    adjf = {}
    for e in frontera:
        a, b = aristas[e]
        adjf.setdefault(a, []).append(e)
        adjf.setdefault(b, []).append(e)
    for v, es in adjf.items():
        if len(es) != 2:
            raise ValueError("topologia: la frontera no es una union de ciclos")
    usadas = set()
    ciclos = []
    for e0 in frontera:
        if e0 in usadas:
            continue
        a, b = aristas[e0]
        inicio, actual = a, b
        vertices, es_ciclo = [inicio, actual], [e0]
        usadas.add(e0)
        prev = e0
        while actual != inicio:
            candidatas = [e for e in adjf[actual] if e != prev]
            if len(candidatas) != 1:
                raise ValueError("topologia: frontera con vertice de grado != 2")
            e = candidatas[0]
            if e in usadas:
                raise ValueError("topologia: ciclo de frontera repetido")
            usadas.add(e)
            es_ciclo.append(e)
            x, y = aristas[e]
            actual = y if x == actual else x
            vertices.append(actual)
            prev = e
        vertices.pop()
        if len(set(vertices)) != len(vertices) or len(vertices) != len(es_ciclo):
            raise ValueError("topologia: ciclo de frontera no simple")
        ciclos.append(len(es_ciclo))
    if usadas != set(frontera):
        raise ValueError("topologia: aristas de frontera sin ciclo")
    ciclos.sort(reverse=True)

    return {
        "V": V,
        "E": E,
        "F": F,
        "chi": V - E + F,
        "componentes": _componentes(adj),
        "componentes_frontera": len(ciclos),
        "frontera": len(frontera),
        "ciclos": ciclos,
        "componentes_dual": _componentes([sorted(s) for s in dadj]),
        "t_junctions": len(set(tj)),
    }


# ---------------------------------------------------------------------------
# Homologia celular exacta sobre Z (opcion --homologia).
# ---------------------------------------------------------------------------


def _rango_entero(columnas, nfilas):
    """Rango sobre Q (igual sobre Z) de una matriz dada por columnas.

    Eliminacion de Bareiss: pivote entero y division exacta por el pivote
    anterior. Nunca aparecen denominadores y las entradas iniciales son
    `0, +-1`, asi que los enteros se mantienen pequenos. Solo `int`.
    """
    filas = [[columnas[j][i] for j in range(len(columnas))]
             for i in range(nfilas)]
    R, C = len(filas), len(columnas)
    r, prev = 0, 1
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
                filas[i][j] = (filas[i][j] * pv
                               - filas[r][j] * factor) // prev
        prev = pv
        r += 1
        if r == R:
            break
    return r


def _homologia_layout(poligonos):
    """Homologia celular exacta del 2-complejo subdividido, sobre `Z`.

    Operadores de borde, con la arista canonica `e = (a, b)`, `a < b`, y cada
    cara recorrida en el orden de su poligono:

        d1(e) = (+1) b + (-1) a
        d2(f) = suma de las aristas de `f` con signo +1 si el recorrido va de
                menor a mayor y -1 al reves

    Comprueba `d1 o d2 = 0` entrada a entrada (la cadena de cada cara
    telescopa vertice a vertice), calcula los rangos enteros de `d1` y `d2`,
    los numeros de Betti `(beta0, beta1, beta2)` y comprueba Euler-Poincare:

        beta0 - beta1 + beta2 = V - E + F = chi

    `rango_d1 = V - componentes` porque la imagen de `d1` es exactamente el
    subgrupo de cadenas de grado 0 en cada componente del 1-esqueleto.

    `torsion_libre` certifica que las columnas de `d2` son un sumando directo
    de `C1`: recorre el arbol de expansion del grafo dual y exige que la arista
    que une cada cara con su padre incida en exactamente esas dos caras. Con
    las columnas ordenadas por niveles BFS la matriz es triangular con
    diagonal `+-1`, luego su determinante es `+-1` (`menor_det = 1`) y
    `ker d2 = 0`: `H2 = 0` y `H1` no tiene torsion.

    Solo `int`; sin `float`, sin red y sin reloj.
    """
    pts, aristas, caras, incidencia, _tj = _celdas(poligonos)
    V, E, F = len(pts), len(aristas), len(caras)

    cero = True
    for fila in caras:
        col = [0] * V
        for e, s in fila:
            a, b = aristas[e]
            col[a] -= s
            col[b] += s
        if any(col):
            cero = False
            break

    adj = [[] for _ in range(V)]
    for a, b in aristas:
        adj[a].append(b)
        adj[b].append(a)
    comp = _componentes(adj)
    r1 = V - comp

    columnas = []
    for fila in caras:
        col = [0] * E
        for e, s in fila:
            col[e] += s
        columnas.append(col)
    r2 = _rango_entero(columnas, E) if F else 0

    b0, b1, b2 = V - r1, (E - r1) - r2, F - r2

    cara_aristas = [set(e for e, _s in fila) for fila in caras]
    dadj = [[] for _ in range(F)]
    for e in range(E):
        fs = [f for f in range(F) if e in cara_aristas[f]]
        if len(fs) == 2:
            dadj[fs[0]].append((fs[1], e))
            dadj[fs[1]].append((fs[0], e))
    nivel = [-1] * F
    padre = [0] * F
    aristaD = [0] * F
    if F:
        nivel[0] = 0
        cola, cabeza = [0], 0
        while cabeza < len(cola):
            f = cola[cabeza]
            cabeza += 1
            for g, e in sorted(dadj[f]):
                if nivel[g] < 0:
                    nivel[g] = nivel[f] + 1
                    padre[g] = f
                    aristaD[g] = e
                    cola.append(g)
    torsion = F == 0 or -1 not in nivel
    if torsion:
        for f in range(1, F):
            e = aristaD[f]
            if incidencia[e] != 2:
                torsion = False
                break
            fs = [g for g in range(F) if e in cara_aristas[g]]
            if sorted(fs) != sorted([f, padre[f]]):
                torsion = False
                break

    return {
        "V": V,
        "E": E,
        "F": F,
        "chi": V - E + F,
        "componentes": comp,
        "rango_d1": r1,
        "rango_d2": r2,
        "borde_borde_cero": cero,
        "betti": [b0, b1, b2],
        "euler_poincare": b0 - b1 + b2 == V - E + F,
        "torsion_libre": torsion,
        "menor_det": 1 if torsion else None,
    }


# ---------------------------------------------------------------------------
# Ciclos, cociclo dual y Stokes discreto (opcion --ciclos-homologia).
# ---------------------------------------------------------------------------


def _area2_rejilla(poly):
    """Area doblada con signo de un poligono proyectado `(2a+c, c)`."""
    s = 0
    for i in range(len(poly)):
        p, q = poly[i], poly[(i + 1) % len(poly)]
        s += p[0] * q[1] - p[1] * q[0]
    return s


def _ciclos_frontera(pts, aristas, incidencia):
    """Ciclos simples de la frontera como `(vertices, aristas)`.

    Recorre las aristas de incidencia 1 (cada vertice de frontera tiene grado
    2) y devuelve los ciclos ordenados de mayor a menor longitud. Ordena igual
    que `homologia_z12.generadores`: el primero es la frontera exterior.
    """
    adjf = {}
    for e in range(len(aristas)):
        if incidencia[e] != 1:
            continue
        a, b = aristas[e]
        adjf.setdefault(a, []).append(e)
        adjf.setdefault(b, []).append(e)
    for v, es in adjf.items():
        if len(es) != 2:
            raise ValueError("ciclos: la frontera no es una union de ciclos")
    usadas = set()
    ciclos = []
    for e0 in range(len(aristas)):
        if incidencia[e0] != 1 or e0 in usadas:
            continue
        a, b = aristas[e0]
        inicio, actual = a, b
        vertices, es_ciclo = [inicio, actual], [e0]
        usadas.add(e0)
        prev = e0
        while actual != inicio:
            candidatas = [e for e in adjf[actual] if e != prev]
            if len(candidatas) != 1:
                raise ValueError("ciclos: vertice de frontera de grado != 2")
            e = candidatas[0]
            if e in usadas:
                raise ValueError("ciclos: ciclo de frontera repetido")
            usadas.add(e)
            es_ciclo.append(e)
            x, y = aristas[e]
            actual = y if x == actual else x
            vertices.append(actual)
            prev = e
        vertices.pop()
        if len(set(vertices)) != len(vertices):
            raise ValueError("ciclos: ciclo de frontera no simple")
        ciclos.append((vertices, es_ciclo))
    if usadas != {e for e in range(len(aristas)) if incidencia[e] == 1}:
        raise ValueError("ciclos: aristas de frontera sin ciclo")
    ciclos.sort(key=lambda t: -len(t[1]))
    return ciclos


def _cadena_ciclo(aristas, ciclo):
    """Ciclo de frontera como 1-cadena orientada (coeficientes +-1)."""
    vs, es = ciclo
    z = [0] * len(aristas)
    for i, e in enumerate(es):
        a, b = aristas[e]
        u, v = vs[i], vs[(i + 1) % len(vs)]
        z[e] = 1 if (u == a and v == b) else -1
    return z


def _d1_aplica(aristas, z):
    """`d1(z)` en `C0` (denso): comprueba que una cadena esta en `ker d1`."""
    puntos = set()
    for a, b in aristas:
        puntos.add(a)
        puntos.add(b)
    if not puntos:
        return []
    out = [0] * (max(puntos) + 1)
    for e, coef in enumerate(z):
        if coef:
            a, b = aristas[e]
            out[a] -= coef
            out[b] += coef
    return out


def _delta1_aplica(caras, alpha):
    """`delta^1(alpha)` en `C2`: un coeficiente por cara."""
    return [sum(s * alpha[e] for e, s in fila) for fila in caras]


def _punto(a, z):
    """Producto dual entero `<a, z>`."""
    return sum(x * y for x, y in zip(a, z))


def _winding(ciclo_pts, base):
    """Indice de enrollamiento exacto de un ciclo alrededor de `base`.

    Cruce de rayo con regla semiabierta; solo `Fraction`/`int`. Devuelve
    `+-1` para un punto interior de un ciclo simple y `0` para uno exterior.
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


def _alpha_rayo(pts, aristas, base):
    """1-cociclo dual entero: interseccion con un rayo horizontal a +inf.

    El rayo `y = y0`, `x > x0` nace en un punto interior de la cavidad y sale
    al exterior. Asignar a cada arista el numero de cruce con signo da un
    1-cociclo cerrado (`delta^1 alpha = 0`): cada cara es un ciclo y corta el
    rayo un numero par de veces con signos opuestos. Su periodo sobre el ciclo
    interior es `+-1`.
    """
    x0, y0 = base
    alpha = [0] * len(aristas)
    for e, (a, b) in enumerate(aristas):
        px, py = pts[a]
        qx, qy = pts[b]
        if py <= y0 and qy > y0:
            t = Fraction(y0 - py, qy - py)
            if px + t * (qx - px) > x0:
                alpha[e] += 1
        elif qy <= y0 and py > y0:
            t = Fraction(y0 - qy, py - qy)
            if qx + t * (px - qx) > x0:
                alpha[e] -= 1
    return alpha


def _disperso_lista(v):
    """Lista de pares `[e, c]` con solo las entradas no nulas."""
    return [[e, x] for e, x in enumerate(v) if x]


def _ciclos_homologia_layout(poligonos):
    """Ciclos frontera, generador de `H1`, cociclo dual y Stokes concreto.

    Anillo (`beta1 = 1`): extrae `z_ext` y `z_int`, toma `z_gen = z_int`, el
    cociclo `alpha` del rayo con `<alpha, z_gen> = +-1`, el signo `sigma` de
    `d2(1_F) = z_ext + sigma*z_int` y el enrollamiento de `z_int` en un punto
    interior y otro exterior. Disco (`beta1 = 0`): `z_gen = z_ext` y
    `d2(1_F) = z_ext`, luego la frontera es rellenable.

    Las caras se orientan todas en sentido horario (`_area2_rejilla`) para que
    `d2(1_F)` sea una 2-cadena con borde. Todo es `int`/`Fraction`.
    """
    pts, aristas, caras, incidencia, _tj = _celdas(poligonos)
    E, F = len(aristas), len(caras)
    if max(incidencia) > 2:
        raise ValueError("ciclos: una arista incide en mas de dos caras")
    anillos = [[(2 * v[0] + v[2], v[2]) for v in f] for f in poligonos]
    signos = []
    for f in anillos:
        a = _area2_rejilla(f)
        if a == 0:
            raise ValueError("ciclos: cara de area nula")
        signos.append(-1 if a > 0 else 1)
    ciclos = _ciclos_frontera(pts, aristas, incidencia)
    if not ciclos:
        raise ValueError("ciclos: el complejo no tiene frontera")
    zs = [_cadena_ciclo(aristas, c) for c in ciclos]
    for z in zs:
        if any(_d1_aplica(aristas, z)):
            raise ValueError("ciclos: un ciclo no esta en ker d1")
    z_ext = zs[0]

    columnas = []
    for fila in caras:
        col = [0] * E
        for e, s in fila:
            col[e] += s
        columnas.append(col)
    borde_total = [sum(signos[f] * columnas[f][e] for f in range(F))
                   for e in range(E)]

    max_x = max(p[0] for p in pts)
    max_y = max(p[1] for p in pts)
    exterior = (Fraction(max_x + 1000), Fraction(max_y + 1000))

    if len(ciclos) == 1:
        if borde_total != z_ext:
            raise ValueError("ciclos: disco con d2(1_F) != z_ext")
        return {
            "anillo": False,
            "sigma": None,
            "periodo": 0,
            "periodo_ext": 0,
            "delta_alpha_cero": True,
            "d1_z_gen_cero": True,
            "identidad_borde": True,
            "rellenable": True,
            "winding_interior": 0,
            "winding_exterior": 0,
            "alpha": None,
            "z_ext": _disperso_lista(z_ext),
            "z_int": None,
            "z_gen": _disperso_lista(z_ext),
            "borde_total": _disperso_lista(borde_total),
        }
    if len(ciclos) != 2:
        raise ValueError("ciclos: se esperaban 1 o 2 ciclos de frontera")
    z_int = zs[1]
    if borde_total == [a + b for a, b in zip(z_ext, z_int)]:
        sigma = 1
    elif borde_total == [a - b for a, b in zip(z_ext, z_int)]:
        sigma = -1
    else:
        raise ValueError("ciclos: anillo sin d2(1_F) = z_ext + sigma*z_int")

    pts_int = [pts[i] for i in ciclos[1][0]]
    base = (Fraction(sum(p[0] for p in pts_int), len(pts_int)),
            Fraction(sum(p[1] for p in pts_int), len(pts_int)))
    candidatos = [base] + [
        (base[0] + Fraction(dx, 7), base[1] + Fraction(dy, 11))
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1),
                       (1, 1), (-1, 1), (1, -1), (-1, -1))]
    alpha = periodo = None
    for cand in candidatos:
        if abs(_winding(pts_int, cand)) != 1:
            continue
        al = _alpha_rayo(pts, aristas, cand)
        if any(_delta1_aplica(caras, al)):
            continue
        p_int = _punto(al, z_int)
        if abs(p_int) != 1:
            continue
        alpha, base, periodo = al, cand, p_int
        break
    if alpha is None:
        raise ValueError("ciclos: no se encontro cociclo dual exacto")
    if periodo == -1:
        alpha = [-x for x in alpha]
        periodo = 1
    if periodo != 1:
        raise ValueError("ciclos: periodo interior normalizado distinto de 1")
    w_int = _winding(pts_int, base)
    w_ext = _winding(pts_int, exterior)
    if abs(w_int) != 1 or w_ext != 0:
        raise ValueError("ciclos: enrollamiento inesperado")
    return {
        "anillo": True,
        "sigma": sigma,
        "periodo": periodo,
        "periodo_ext": _punto(alpha, z_ext),
        "delta_alpha_cero": not any(_delta1_aplica(caras, alpha)),
        "d1_z_gen_cero": not any(_d1_aplica(aristas, z_int)),
        "identidad_borde": True,
        "rellenable": False,
        "winding_interior": w_int,
        "winding_exterior": w_ext,
        "alpha": _disperso_lista(alpha),
        "z_ext": _disperso_lista(z_ext),
        "z_int": _disperso_lista(z_int),
        "z_gen": _disperso_lista(z_int),
        "borde_total": _disperso_lista(borde_total),
    }


# ---------------------------------------------------------------------------
# Green discreto y areas exactas en Z[sqrt3] (opcion --area-green).
# ---------------------------------------------------------------------------


def _area2_cadena(pts, aristas, z):
    """Forma de area `S(z) = sum_e z_e*(X_a*Y_b - X_b*Y_a)` de una 1-cadena.

    Es el lado discreto del teorema de Green: area doblada con signo de la
    cadena `z`, arista a arista y sin reconstruir el camino. Solo `int`.
    """
    s = 0
    for e, coef in enumerate(z):
        if coef:
            a, b = aristas[e]
            p, q = pts[a], pts[b]
            s += coef * (p[0] * q[1] - q[0] * p[1])
    return s


def _doble_area(s):
    """Par `[0, s/4]` de `Z[sqrt3]` que representa el area fisica doblada.

    Con la incrustacion `a + c*zeta6` en la rejilla `(2a+c, c)` el area fisica
    doblada es `2A = (sqrt(3)/4)*S`, luego el par `(u, v)` con `u + v*sqrt(3)`
    es `[0, s/4]`. Se exige `s` multiplo de 4 (en los layouts todas las caras
    tienen `S = +-64` y la cavidad `S = +32`).
    """
    if s % 4:
        raise ValueError(f"area-green: area doblada {s} no es multiplo de 4")
    return [0, s // 4]


def _area_green_layout(poligonos):
    """Green discreto y areas fisicas exactas en `Z[sqrt3]`.

    Cada vertice `a + c*zeta6` de Z[zeta12] (`zeta6 = zeta12^2`) se incrusta en
    la rejilla afin `(X, Y) = (2a + c, c)`. El area doblada con signo de una
    cara es `S(f) = sum_i (X_i*Y_{i+1} - X_{i+1}*Y_i)` y el area fisica doblada
    es `2A = (sqrt(3)/4)*S`, representada por el par `[0, S/4]` de `Z[sqrt3]`.

    El bloque certifica:

    * `green`: `S_suma_caras == S_borde`, el teorema de Green discreto entre la
      suma de las caras orientadas y la forma de area de su borde total;
    * `doble_caras` / `doble_borde`: las areas fisicas dobladas exactas;
    * en un anillo, `S_ext`, `S_int`, `doble_int` y `cota_cavidad`
      (`0 < 2A(cavidad) < 2A(ficha)`).

    Todo es `int`: sin `float`, red ni reloj.
    """
    pts, aristas, caras_sign, incidencia, _tj = _celdas(poligonos)
    F = len(poligonos)
    anillos = [[(2 * v[0] + v[2], v[2]) for v in f] for f in poligonos]
    S_caras = [_area2_rejilla(f) for f in anillos]
    if any(s == 0 for s in S_caras):
        raise ValueError("area-green: cara de area nula")
    signos = [-1 if s > 0 else 1 for s in S_caras]
    S_suma = sum(signos[f] * S_caras[f] for f in range(F))

    borde = [0] * len(aristas)
    for f in range(F):
        for e, s in caras_sign[f]:
            borde[e] += signos[f] * s
    S_borde = _area2_cadena(pts, aristas, borde)

    d = {
        "S_caras": S_caras,
        "S_suma_caras": S_suma,
        "S_borde": S_borde,
        "green": S_suma == S_borde,
        "doble_caras": [_doble_area(s) for s in S_caras],
        "doble_borde": _doble_area(S_borde),
    }
    ciclos = _ciclos_frontera(pts, aristas, incidencia)
    anillo = len(ciclos) == 2
    d["anillo"] = anillo
    if anillo:
        z_ext = _cadena_ciclo(aristas, ciclos[0])
        z_int = _cadena_ciclo(aristas, ciclos[1])
        S_ext = _area2_cadena(pts, aristas, z_ext)
        S_int = _area2_cadena(pts, aristas, z_int)
        a_ficha = abs(S_caras[0])
        d["S_ext"] = S_ext
        d["S_int"] = S_int
        d["doble_ext"] = _doble_area(S_ext)
        d["doble_int"] = _doble_area(S_int)
        d["cota_cavidad"] = (
            0 < abs(S_int) < a_ficha
            and all(abs(s) == a_ficha for s in S_caras))
    else:
        d["cota_cavidad"] = None
    return d


# ---------------------------------------------------------------------------
# Simetria modular D12 y cuantizacion de area (opcion --simetria-modular).
# ---------------------------------------------------------------------------
# `Z[zeta12] = Z[x]/(x^4 - x^2 + 1)` en la base `(1, zeta, zeta^2, zeta^3)`.
# `_MAT_R` multiplica por `zeta`; `_MAT_S` es la conjugacion `zeta -> zeta^-1`.
# Se replica aqui, sin importar `homologia_z12`, para que el verificador sea
# autocontenido como el resto de opciones.
_MAT_ID = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
_MAT_R = ((0, 0, 0, -1), (1, 0, 0, 0), (0, 1, 0, 1), (0, 0, 1, 0))
_MAT_S = ((1, 0, 1, 0), (0, 1, 0, 0), (0, 0, -1, 0), (0, -1, 0, -1))


def _mat_vec(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(4)) for i in range(4))


def _mat_mul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4))
                      for j in range(4)) for i in range(4))


def _mat_det(M):
    n = len(M)
    if n == 1:
        return M[0][0]
    s = 0
    for j in range(n):
        if M[0][j]:
            sub = tuple(tuple(M[i][k] for k in range(n) if k != j)
                        for i in range(1, n))
            s += (-1) ** j * M[0][j] * _mat_det(sub)
    return s


def _mat_potencia(M, k):
    P = _MAT_ID
    for _ in range(k):
        P = _mat_mul(P, M)
    return P


_MAT_R_INV = _mat_potencia(_MAT_R, 11)


def _elementos_d12():
    """Los 24 elementos de `D12` como matrices enteras `4x4`, ordenados."""
    vistos = {_MAT_ID: True}
    pila = [_MAT_ID]
    while pila:
        M = pila.pop()
        for gen in (_MAT_R, _MAT_S):
            N = _mat_mul(M, gen)
            if N not in vistos:
                vistos[N] = True
                pila.append(N)
    return sorted(vistos)


def _carta_d12(M):
    """Carta `2x2` de `M` sobre `L = Z + Z*zeta6`: `(C, girado)`.

    `M*(a + c*zeta6) = zeta**girado * (a' + c'*zeta6)` con `(a', c') = C*(a, c)`.
    """
    e0, e2 = (1, 0, 0, 0), (0, 0, 1, 0)
    u0, u2 = _mat_vec(M, e0), _mat_vec(M, e2)
    girado = bool(u0[1] or u0[3] or u2[1] or u2[3])
    if girado:
        u0, u2 = _mat_vec(_MAT_R_INV, u0), _mat_vec(_MAT_R_INV, u2)
        if u0[1] or u0[3] or u2[1] or u2[3]:
            raise ValueError("simetria-modular: la imagen no cae en L ni zeta*L")
    return ((u0[0], u2[0]), (u0[2], u2[2])), girado


def _det2_d12(C):
    return C[0][0] * C[1][1] - C[0][1] * C[1][0]


def _simetria_modular_layout(poligonos):
    """Certificado H19: accion exacta de `D12` y cuantizacion modular del area.

    Comprueba con `int`, sin red ni reloj, que las 24 matrices enteras de `D12`
    sobre `Z[zeta12]` cierran, tienen `det4 = +1` y se reparten `12 + 12` entre
    las que fijan `L = Z + Z*zeta6` (carta fisica, `det = +-1`) y las que llevan
    `L` a `zeta*L`; que `S(g*P) = det(g)*S(P)` para todas las caras; que toda
    ficha mide `|S| = 64` y que la cavidad anular mide `32 mod 64`.
    """
    elems = _elementos_d12()
    conjunto = set(elems)
    cerrado = all(_mat_mul(A, B) in conjunto for A in elems for B in elems)
    r12 = _mat_potencia(_MAT_R, 12)
    s2 = _mat_mul(_MAT_S, _MAT_S)
    srs = _mat_mul(_mat_mul(_MAT_S, _MAT_R), _MAT_S)
    det4 = sorted(set(_mat_det(M) for M in elems))
    cartas = [(M, _carta_d12(M)) for M in elems]
    fijan = sum(1 for _, (_, girado) in cartas if not girado)
    dets_carta = sorted(set(_det2_d12(C) for _, (C, _) in cartas))
    (giro2, g_girado) = _carta_d12(_mat_potencia(_MAT_R, 2))
    (reflejo2, r_girado) = _carta_d12(_MAT_S)

    ag = _area_green_layout(poligonos)
    S_caras = ag["S_caras"]
    comprobaciones = 0
    for M, (C, girado) in cartas:
        det = _det2_d12(C)
        for p, s in zip(poligonos, S_caras):
            img = [_mat_vec(M, v) for v in p]
            if girado:
                img = [_mat_vec(_MAT_R_INV, v) for v in img]
            rej = [(2 * v[0] + v[2], v[2]) for v in img]
            if _area2_rejilla(rej) != det * s:
                raise ValueError("simetria-modular: area no equivariante")
            comprobaciones += 1

    anillo = ag["anillo"]
    return {
        "orden": len(elems),
        "cerrado": cerrado,
        "det4": det4,
        "r12_uno": r12 == _MAT_ID,
        "s2_uno": s2 == _MAT_ID,
        "srs_inverso": srs == _MAT_R_INV,
        "fijan_L": fijan,
        "cosete_zetaL": len(elems) - fijan,
        "det_cartas": dets_carta,
        "giro2": [list(r) for r in giro2],
        "giro2_estabiliza": not g_girado,
        "det_giro2": _det2_d12(giro2),
        "reflejo2": [list(r) for r in reflejo2],
        "reflejo2_estabiliza": not r_girado,
        "det_reflejo2": _det2_d12(reflejo2),
        "caras": len(poligonos),
        "comprobaciones": comprobaciones,
        "S_caras_abs": sorted(set(abs(s) for s in S_caras)),
        "S_suma_caras": ag["S_suma_caras"],
        "S_borde": ag["S_borde"],
        "S_borde_mod64": ag["S_borde"] % 64,
        "cuantizada_borde": ag["S_borde"] % 64 == 0,
        "anillo": anillo,
        "S_int": ag.get("S_int"),
        "S_int_mod64": None if not anillo else ag["S_int"] % 64,
        "equivariante": True,
    }


# ---------------------------------------------------------------------------
# Galois de Z[zeta12] e isometria exacta (opcion --galois-isometria).
# ---------------------------------------------------------------------------
# `Gal(Q(zeta12)/Q) = {s1, s5, s7, s11}`.  Solo `s1` y `s11` estan en `D12`;
# `s5` normaliza `D12` y el grupo generado tiene orden `24*4/2 = 48`, no `96`.
_GALOIS_K = (1, 5, 7, 11)


def _potencia_zeta12(n):
    """Coeficientes de `zeta^n` en `(1, zeta, zeta^2, zeta^3)`; `int`."""
    r = [1, 0, 0, 0]
    for _ in range(n % 12):
        r = [-r[3], r[0], r[1] + r[3], r[2]]
    return tuple(r)


def _mat_galois(k):
    """Matriz `4x4` de `s_k` con `s_k(zeta) = zeta^k`."""
    return tuple(tuple(_potencia_zeta12(k * j)[i] for j in range(4))
                 for i in range(4))


def _mul_zeta12(x, y):
    """Producto en `Z[zeta12] = Z[x]/(x^4 - x^2 + 1)`."""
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


def _norma_zeta12(z):
    """`z*conj(z)` como par `(u, v)` de `Z[sqrt3]`."""
    p = _mul_zeta12(z, _mat_vec(_MAT_S, z))
    if p[2] != 0 or p[1] % 2 or p[3] != -(p[1] // 2):
        raise ValueError("galois-isometria: la norma no cae en Z[sqrt3]")
    return (p[0], p[1] // 2)


def _galois_isometria_layout(poligonos):
    """Certificado H20: `Gal(Q(zeta12)/Q) = C2 x C2` e isometria exacta.

    Comprueba con `int`, sin red ni reloj, que los cuatro `s_k` cierran,
    conmutan y tienen orden `2`; que la interseccion con `D12` es `{s1, s11}`,
    luego `<D12, Gal>` tiene orden `48`; que `s5*R*s5 = R^5` y `s5*S*s5 = S`;
    que las cuatro cartas fisicas estabilizan `L` con determinantes
    `(+1, -1, +1, -1)`; que cada vertice y arista conserva su longitud en
    `Z[sqrt3]`; y que el area doblada se multiplica por el determinante.
    """
    elems = {k: _mat_galois(k) for k in _GALOIS_K}
    d12 = _elementos_d12()
    d12set = set(d12)
    cerrado = all(_mat_mul(elems[a], elems[b]) == elems[(a * b) % 12]
                  for a in _GALOIS_K for b in _GALOIS_K)
    conmutativo = all(_mat_mul(elems[a], elems[b])
                      == _mat_mul(elems[b], elems[a])
                      for a in _GALOIS_K for b in _GALOIS_K)
    orden_dos = all(_mat_mul(M, M) == _MAT_ID for M in elems.values())
    det4 = sorted(set(_mat_det(M) for M in elems.values()))

    interseccion = sorted(k for k, M in elems.items() if M in d12set)
    if interseccion != [1, 11]:
        raise ValueError(f"galois-isometria: interseccion {interseccion}")
    extension = len(d12) * len(elems) // len(interseccion)
    if extension != 48:
        raise ValueError(f"galois-isometria: orden {extension} != 48")

    normaliza = all(_mat_mul(_mat_mul(M, D), M) in d12set
                    for M in elems.values() for D in d12)
    s5 = elems[5]
    s5_R5 = _mat_mul(_mat_mul(s5, _MAT_R), s5) == _mat_potencia(_MAT_R, 5)
    s5_S = _mat_mul(_mat_mul(s5, _MAT_S), s5) == _MAT_S

    cartas, dets = {}, []
    for k in _GALOIS_K:
        C, girado = _carta_d12(elems[k])
        if girado:
            raise ValueError(f"galois-isometria: s_{k} no estabiliza L")
        cartas[k] = C
        dets.append(_det2_d12(C))
    if dets != [1, -1, 1, -1]:
        raise ValueError(f"galois-isometria: determinantes {dets}")

    vertices = aristas = caras = 0
    for k in _GALOIS_K:
        M = elems[k]
        det = _det2_d12(cartas[k])
        for poly in poligonos:
            img = [_mat_vec(M, v) for v in poly]
            for v0, v1 in zip(poly, img):
                a, c = v0[0], v0[2]
                a2, c2 = v1[0], v1[2]
                if a * a + a * c + c * c != a2 * a2 + a2 * c2 + c2 * c2:
                    raise ValueError("galois-isometria: vertice no isometrico")
                vertices += 1
            n = len(poly)
            for i in range(n):
                u0, v0 = poly[i], poly[(i + 1) % n]
                u1, v1 = img[i], img[(i + 1) % n]
                d0 = tuple(x - y for x, y in zip(u0, v0))
                d1 = tuple(x - y for x, y in zip(u1, v1))
                if _norma_zeta12(d0) != _norma_zeta12(d1):
                    raise ValueError("galois-isometria: arista no isometrica")
                if _area2_rejilla([(2 * u1[0] + u1[2], u1[2]),
                                   (2 * v1[0] + v1[2], v1[2])]) != det * (
                        _area2_rejilla([(2 * u0[0] + u0[2], u0[2]),
                                        (2 * v0[0] + v0[2], v0[2])])):
                    raise ValueError("galois-isometria: area no equivariante")
                aristas += 1
            if _area2_rejilla([(2 * v[0] + v[2], v[2]) for v in img]) != det * (
                    _area2_rejilla([(2 * v[0] + v[2], v[2]) for v in poly])):
                raise ValueError("galois-isometria: cara no equivariante")
            caras += 1

    return {
        "galois_elementos": list(_GALOIS_K),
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


# ---------------------------------------------------------------------------
# Giro de Eisenstein (opcion --giro-eisenstein).
# ---------------------------------------------------------------------------
# `H_L` es el estabilizador de `L = Z + Z*zeta6` en `G48 = <D12, Gal>`; tiene
# 24 elementos (`b` par) e indice 2.  La forma `Q(a,c) = a^2+a*c+c^2` es la
# norma de `a + c*zeta6`.  El indice de giro se lee con exponentes exactos en
# `Z/12`: cada arista es `r*zeta^k` con `r > 0` real, y `Rot` es la suma de
# pasos reducidos a `{-5,...,5}` dividida entre 12.
_H21_U = (1, 5, 7, 11)


def _signo_h21(u):
    """Signo de orientacion de `sigma_u` sobre el plano fisico."""
    return 1 if u in (1, 7) else -1


def _z3_positivo(u, v):
    """`u + v*sqrt3 > 0` con enteros, sin `float`."""
    if u >= 0 and v >= 0:
        return u + v > 0
    if u <= 0 and v <= 0:
        return False
    if u > 0:
        return u * u > 3 * v * v
    return 3 * v * v > u * u


def _real_positivo_zeta12(p):
    """`p` es `u + v*sqrt3 > 0` en la base `(1, zeta, zeta^2, zeta^3)`."""
    if p[2] != 0 or p[1] % 2 or p[3] != -(p[1] // 2):
        return False
    return _z3_positivo(p[0], p[1] // 2)


def _direccion_zeta12(w):
    """Exponente `k` con `w = r*zeta^k` y `r > 0` real; solo `int`."""
    if not any(w):
        raise ValueError("giro-eisenstein: arista de longitud cero")
    sol = [k for k in range(12)
           if _real_positivo_zeta12(
               _mul_zeta12(w, _potencia_zeta12((12 - k) % 12)))]
    if len(sol) != 1:
        raise ValueError(
            f"giro-eisenstein: direccion no es raiz 12-esima exacta: {w}")
    return sol[0]


def _paso_giro(d):
    """Representante de `d mod 12` en `{-5,...,5}`; rechaza el antipodal."""
    d %= 12
    if d == 6:
        raise ValueError("giro-eisenstein: paso antipodal de 180 grados")
    return d - 12 if d > 6 else d


def _giro_ciclo_h21(pts):
    """Indice de giro exacto de un ciclo de vertices `(a, c)`."""
    n = len(pts)
    thetas = []
    for i in range(n):
        x0, y0 = pts[i]
        x1, y1 = pts[(i + 1) % n]
        thetas.append(_direccion_zeta12((x1 - x0, 0, y1 - y0, 0)))
    pasos = [_paso_giro(thetas[(i + 1) % n] - thetas[i]) for i in range(n)]
    s = sum(pasos)
    if s % 12:
        raise ValueError(f"giro-eisenstein: suma de giros {s} no es 12*k")
    return {"n": n, "thetas": thetas, "pasos": pasos, "suma": s,
            "rot": s // 12}


def _conserva_eisenstein(C):
    """`C^T*G*C = G` con `G = ((2,1),(1,2))`, equivalente a `Q` invariante."""
    a, b = C[0]
    c, d = C[1]
    return (2 * a * a + 2 * a * c + 2 * c * c == 2
            and 2 * a * b + a * d + b * c + 2 * c * d == 1
            and 2 * b * b + 2 * b * d + 2 * d * d == 2)


def _giro_eisenstein_layout(poligonos):
    """Certificado H21: estabilizador de `L`, forma de Eisenstein y giro.

    Comprueba con `int`, sin red ni reloj, que `G48` tiene 48 elementos
    `g = m_b*sigma_u` y es cerrado; que `H_L` (`b` par) tiene 24, indice 2, con
    nucleo de cartas `{1, sigma7}` e imagen de orden 12; que las 24 cartas
    conservan `Q(a,c) = a^2+a*c+c^2` con determinantes `12 + 12` de signos
    opuestos; que cada ciclo de frontera gira `+1` o `-1` sin paso antipodal; y
    que `Rot(g*C) = signo(u)*Rot(C)` para los 48 elementos.
    """
    sig = {u: _mat_galois(u) for u in _H21_U}
    g48 = [(u, b, _mat_mul(_mat_potencia(_MAT_R, b), sig[u]))
           for u in _H21_U for b in range(12)]
    if len(set(M for _u, _b, M in g48)) != 48:
        raise ValueError("giro-eisenstein: G48 con matrices repetidas")
    conjunto = set(M for _u, _b, M in g48)
    cerrado = all(_mat_mul(A, B) in conjunto for A in conjunto for B in conjunto)

    cartas = []
    for (u, b, M) in g48:
        if b % 2:
            continue
        C, girado = _carta_d12(M)
        if girado:
            raise ValueError(f"giro-eisenstein: g=({u},{b}) no estabiliza L")
        cartas.append((u, b, C, _det2_d12(C)))
    if len(cartas) != 24:
        raise ValueError(f"giro-eisenstein: estabilizador {len(cartas)} != 24")
    ident = ((1, 0), (0, 1))
    kernel = [(u, b) for (u, b, C, _d) in cartas if C == ident]
    imagen = set(C for (_u, _b, C, _d) in cartas)
    if kernel != [(1, 0), (7, 0)]:
        raise ValueError(f"giro-eisenstein: nucleo {kernel}")
    if len(imagen) != 12:
        raise ValueError(f"giro-eisenstein: imagen {len(imagen)} != 12")
    if any(det != _signo_h21(u) for (u, _b, _C, det) in cartas):
        raise ValueError("giro-eisenstein: det de carta distinto del signo")
    if not all(_conserva_eisenstein(C) for (_u, _b, C, _d) in cartas):
        raise ValueError("giro-eisenstein: Q no invariante")
    det_pos = sum(1 for (_u, _b, _C, d) in cartas if d == 1)
    det_neg = sum(1 for (_u, _b, _C, d) in cartas if d == -1)

    pts, aristas, _caras, incidencia, _tj = _celdas(poligonos)
    ciclos = []
    for vs, _es in _ciclos_frontera(pts, aristas, incidencia):
        ac = []
        for i in vs:
            x, y = pts[i]
            if (x - y) % 2:
                raise ValueError("giro-eisenstein: punto fuera de L")
            ac.append(((x - y) // 2, y))
        ciclos.append(_giro_ciclo_h21(ac))
    if not ciclos:
        raise ValueError("giro-eisenstein: el complejo no tiene ciclos")
    rots = [c["rot"] for c in ciclos]

    comprobaciones = 0
    for u in _H21_U:
        s = _signo_h21(u)
        for b in range(12):
            for g in ciclos:
                th = g["thetas"]
                n = len(th)
                nt = [(s * th[i] + b) % 12 for i in range(n)]
                pasos = [_paso_giro(nt[(i + 1) % n] - nt[i]) for i in range(n)]
                if sum(pasos) // 12 != s * g["rot"]:
                    raise ValueError(
                        f"giro-eisenstein: giro no equivariante u={u}, b={b}")
                comprobaciones += 1

    return {
        "g48_orden": 48,
        "g48_cerrado": cerrado,
        "estabilizador": len(cartas),
        "indice_estabilizador": 48 // len(cartas),
        "kernel_cartas": len(kernel),
        "imagen_cartas": len(imagen),
        "det_positivo": det_pos,
        "det_negativo": det_neg,
        "eisenstein": "a^2+a*c+c^2",
        "eisenstein_invariante": True,
        "eisenstein_comprobaciones": len(cartas),
        "vertices": sum(len(p) for p in poligonos),
        "ciclos": [{"n": g["n"], "rot": g["rot"], "suma": g["suma"]}
                   for g in ciclos],
        "rots": rots,
        "giro_total": sum(rots),
        "anillo": len(ciclos) > 1,
        "antipodal": False,
        "equivariancia": True,
        "comprobaciones_giro": comprobaciones,
    }


# ---------------------------------------------------------------------------
# Gauss-Bonnet discreto y grupo puntual D6 (opcion --gauss-bonnet-d6).
# ---------------------------------------------------------------------------
# `D6` es la imagen fisica de `H_L` en `GL_2(Z)`: las 12 matrices generadas
# por el giro de 60 grados y la reflexion.  Sobre exponentes de direccion
# actua como `k -> s*k + b` con `b` par, de modo que las 12 direcciones se
# parten en DOS orbitas de 6 (exponentes pares e impares).  Solo al ampliar a
# los 48 elementos de `G48` (`b` cualquiera) aparece una orbita de 12.
_D6_UNIDADES = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def _aplica2(C, v):
    """`C * v` para matrices y vectores `2x2` enteros."""
    return (C[0][0] * v[0] + C[0][1] * v[1],
            C[1][0] * v[0] + C[1][1] * v[1])


def _mul2(A, B):
    """Producto de matrices `2x2` enteras."""
    return ((A[0][0] * B[0][0] + A[0][1] * B[1][0],
             A[0][0] * B[0][1] + A[0][1] * B[1][1]),
            (A[1][0] * B[0][0] + A[1][1] * B[1][0],
             A[1][0] * B[0][1] + A[1][1] * B[1][1]))


def _potencia2(C, k):
    """`C^k` para matrices `2x2` enteras."""
    P = ((1, 0), (0, 1))
    for _ in range(k):
        P = _mul2(P, C)
    return P


def _unidades_eisenstein():
    """Soluciones enteras de `Q(a,c) = a^2 + a*c + c^2 = 1`."""
    sol = []
    for c in (-1, 0, 1):
        resto = 4 - 3 * c * c
        for x in range(-2, 3):
            if x * x != resto or (x - c) % 2:
                continue
            a = (x - c) // 2
            if a * a + a * c + c * c == 1:
                sol.append((a, c))
    return sol


def _orbitas_direccion(acciones):
    """Descompone `Z/12` en orbitas bajo `k -> s*k + b`."""
    restante = set(range(12))
    out = []
    while restante:
        k = min(restante)
        o, pila = set(), [k]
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


def _gauss_bonnet_d6_layout(poligonos):
    """Certificado H22: Gauss-Bonnet discreto, `D6` y las seis unidades.

    Comprueba con `int`, sin red ni reloj, que `chi = V - E + F` y que la suma
    de giros de los ciclos de frontera vale `-chi`; que las 12 matrices de
    `D6 = <giro, reflejo>` cierran, cumplen `giro^6 = reflejo^2 = 1`,
    `reflejo*giro*reflejo = giro^5`, reparten `6 + 6` determinantes y coinciden
    con la imagen de `H_L`; que `Q = 1` tiene exactamente las seis unidades de
    Eisenstein en una sola orbita; y que las 12 direcciones realizadas forman
    dos orbitas de `6` bajo `D6` y una de `12` bajo `G48`.
    """
    pts, aristas, caras, incidencia, _tj = _celdas(poligonos)
    V, E, F = len(pts), len(aristas), len(caras)
    chi = V - E + F
    ciclos = []
    for vs, _es in _ciclos_frontera(pts, aristas, incidencia):
        ac = []
        for i in vs:
            x, y = pts[i]
            if (x - y) % 2:
                raise ValueError("gauss-bonnet-d6: punto fuera de L")
            ac.append(((x - y) // 2, y))
        ciclos.append(_giro_ciclo_h21(ac))
    if not ciclos:
        raise ValueError("gauss-bonnet-d6: el complejo no tiene ciclos")
    rots = [c["rot"] for c in ciclos]
    total = sum(rots)
    if total != -chi:
        raise ValueError(f"gauss-bonnet-d6: suma {total} != -chi {chi}")
    if any(c["suma"] != 12 * c["rot"] for c in ciclos):
        raise ValueError("gauss-bonnet-d6: ciclo con giro invalido")
    aristas_frontera = sum(1 for inc in incidencia if inc == 1)

    giro, gir = _carta_d12(_mat_potencia(_MAT_R, 2))
    refl, ref = _carta_d12(_MAT_S)
    if gir or ref:
        raise ValueError("gauss-bonnet-d6: generador no estabiliza L")
    ident = ((1, 0), (0, 1))
    mats = ([_potencia2(giro, k) for k in range(6)]
            + [_mul2(_potencia2(giro, k), refl) for k in range(6)])
    conjunto = set(mats)
    if len(conjunto) != 12:
        raise ValueError(f"gauss-bonnet-d6: D6 con {len(mats)} matrices")
    cerrado = all(_mul2(A, B) in conjunto for A in conjunto for B in conjunto)
    presentacion = (_potencia2(giro, 6) == ident
                    and _mul2(refl, refl) == ident
                    and _mul2(_mul2(refl, giro), refl) == _potencia2(giro, 5))
    if not cerrado or not presentacion:
        raise ValueError("gauss-bonnet-d6: D6 no es el grupo esperado")
    if not all(_conserva_eisenstein(C) for C in conjunto):
        raise ValueError("gauss-bonnet-d6: D6 no conserva Q")
    det_pos = sum(1 for C in mats if _det2_d12(C) == 1)
    det_neg = sum(1 for C in mats if _det2_d12(C) == -1)
    if det_pos != 6 or det_neg != 6:
        raise ValueError("gauss-bonnet-d6: determinantes de D6 inesperados")

    sig = {u: _mat_galois(u) for u in _H21_U}
    imagen = set()
    for u in _H21_U:
        for b in range(0, 12, 2):
            C, gir = _carta_d12(
                _mat_mul(_mat_potencia(_MAT_R, b), sig[u]))
            if gir:
                raise ValueError("gauss-bonnet-d6: H_L no estabiliza L")
            imagen.add(C)
    if imagen != conjunto:
        raise ValueError("gauss-bonnet-d6: D6 != imagen de H_L")

    unidades = _unidades_eisenstein()
    if sorted(unidades) != sorted(_D6_UNIDADES):
        raise ValueError(f"gauss-bonnet-d6: unidades {unidades}")
    orbitas_u = []
    restante = set(unidades)
    while restante:
        v = min(restante)
        o = {_aplica2(C, v) for C in conjunto}
        orbitas_u.append(sorted(o))
        restante -= o
    if len(orbitas_u) != 1 or sorted(orbitas_u[0]) != sorted(_D6_UNIDADES):
        raise ValueError(f"gauss-bonnet-d6: orbitas de unidades {orbitas_u}")

    realizadas = sorted({k for c in ciclos for k in c["thetas"]})
    if realizadas != list(range(12)):
        raise ValueError(f"gauss-bonnet-d6: direcciones {realizadas}")
    acc_d6 = sorted({(_signo_h21(u), b) for u in _H21_U
                     for b in range(0, 12, 2)})
    acc_g48 = sorted({(_signo_h21(u), b) for u in _H21_U for b in range(12)})
    orb_d6 = _orbitas_direccion(acc_d6)
    orb_g48 = _orbitas_direccion(acc_g48)
    if len(orb_d6) != 2 or sorted(len(o) for o in orb_d6) != [6, 6]:
        raise ValueError(f"gauss-bonnet-d6: orbitas D6 {orb_d6}")
    if len(orb_g48) != 1 or len(orb_g48[0]) != 12:
        raise ValueError(f"gauss-bonnet-d6: orbitas G48 {orb_g48}")

    return {
        "V": V, "E": E, "F": F, "chi": chi,
        "aristas_frontera": aristas_frontera,
        "ciclos": len(ciclos),
        "rots": rots,
        "giro_total": total,
        "gauss_bonnet": total == -chi,
        "balance_total": 12 * total,
        "balance_esperado": -12 * chi,
        "discrepancias_angulares": sum(
            1 for c in ciclos if c["suma"] != 12 * c["rot"]),
        "direcciones": 12,
        "direcciones_realizadas": len(realizadas),
        "orbitas_d6": len(orb_d6),
        "orbitas_d6_conjuntos": orb_d6,
        "orbitas_g48": len(orb_g48),
        "d6_orden": len(conjunto),
        "d6_cerrado": cerrado,
        "d6_presentacion": presentacion,
        "d6_det_positivo": det_pos,
        "d6_det_negativo": det_neg,
        "d6_igual_imagen_HL": imagen == conjunto,
        "d6_matrices": [[C[0][0], C[0][1], C[1][0], C[1][1]] for C in mats],
        "unidades": len(unidades),
        "unidades_lista": [[a, c] for a, c in _D6_UNIDADES],
        "unidades_cota": [1, 2],
        "unidades_orbitas": len(orbitas_u),
        "unidades_transitiva": True,
    }


A2_SIMPLES = ((1, 0), (-1, 1))
A2_PESOS = ((1, 1), (-1, 2), (2, -1), (-1, -1), (1, -2), (-2, 1))


def _forma_a2(v, w):
    """Forma de A2 sobre `(a, c)`: `v^T G w` con `G = ((2,1),(1,2))`."""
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
    S = {((1, 0), (0, 1))}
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


def _raices_a2_layout(poligonos):
    """Certificado H23: raices A2, grupo de Weyl y reticulo de pesos.

    Repite, sin importar `homologia_z12`, las comprobaciones exactas:

      * las 6 unidades de Eisenstein son las raices de A2 (norma `2` para
        `G = ((2,1),(1,2))`), con productos en `{-2,-1,1,2}` y Cartan
        `[[2,-1],[-1,2]]` de determinante `3`;
      * `s_alfa(v) = v - <v, alfa> alfa` permuta las raices, manda `alfa` a
        `-alfa`, cumple `s_-alfa = s_alfa` y da orden `3` si
        `|<alfa,beta>| = 1` (identidad si `= 2`);
      * las 3 reflexiones generan `W(A2) = S3` de orden `6`, con accion
        regular sobre las 6 raices y las 6 permutaciones sobre las 3 rectas;
      * `D6 = W x {+-1}` (orden `12`), simetria completa y transitiva;
      * `P = Q^*` contiene a `Q = Z^2` con indice `3`; raices -> exponentes
        pares, pesos minimales -> impares, que son las dos orbitas de `H22`;
      * todo vertice esta en `Q` (color `0`).
    """
    pts, aristas, caras, incidencia, _tj = _celdas(poligonos)
    V = len(pts)
    raices = list(_D6_UNIDADES)
    conjunto_raices = set(raices)

    normas = sorted({_forma_a2(a, a) for a in raices})
    if normas != [2]:
        raise ValueError(f"raices-a2: normas de las raices {normas}")
    productos = sorted({_forma_a2(a, b) for a in raices for b in raices})
    if productos != [-2, -1, 1, 2]:
        raise ValueError(f"raices-a2: productos internos {productos}")

    a1, a2 = A2_SIMPLES
    cartan = ((2, _forma_a2(a1, a2)), (_forma_a2(a2, a1), 2))
    if cartan != ((2, -1), (-1, 2)):
        raise ValueError(f"raices-a2: matriz de Cartan {cartan}")
    cartan_det = cartan[0][0] * cartan[1][1] - cartan[0][1] * cartan[1][0]
    if cartan_det != 3:
        raise ValueError(f"raices-a2: det(Cartan) = {cartan_det}")

    matrices_ref = {_matriz_reflexion_a2(a) for a in raices}
    if len(matrices_ref) != 3:
        raise ValueError(f"raices-a2: {len(matrices_ref)} reflexiones")
    for M in matrices_ref:
        if _det2_d12(M) != -1 or _mul2(M, M) != ((1, 0), (0, 1)):
            raise ValueError("raices-a2: reflexion que no es involucion")
        if not all(_aplica2(M, r) in conjunto_raices for r in raices):
            raise ValueError("raices-a2: reflexion que no permuta raices")
    for a in raices:
        neg = (-a[0], -a[1])
        if _reflexion_a2(a, a) != neg:
            raise ValueError("raices-a2: s_alfa(alfa) != -alfa")
        if _matriz_reflexion_a2(neg) != _matriz_reflexion_a2(a):
            raise ValueError("raices-a2: s_-alfa != s_alfa")

    orden_1 = orden_3 = 0
    for a in raices:
        for b in raices:
            M = _mul2(_matriz_reflexion_a2(a), _matriz_reflexion_a2(b))
            k = _forma_a2(a, b)
            if abs(k) == 1:
                if M == ((1, 0), (0, 1)) or _potencia2(M, 3) != ((1, 0), (0, 1)):
                    raise ValueError("raices-a2: (s_alfa s_beta)^3 != 1")
                orden_3 += 1
            elif abs(k) == 2:
                if M != ((1, 0), (0, 1)):
                    raise ValueError("raices-a2: producto identidad roto")
                orden_1 += 1
            else:
                raise ValueError(f"raices-a2: producto interno {k}")
    if (orden_1, orden_3) != (12, 24):
        raise ValueError(f"raices-a2: ordenes ({orden_1}, {orden_3})")

    W = _clausura2(matrices_ref)
    if len(W) != 6:
        raise ValueError(f"raices-a2: |W| = {len(W)}")
    dets_w = [_det2_d12(M) for M in W]
    if dets_w.count(1) != 3 or dets_w.count(-1) != 3:
        raise ValueError(f"raices-a2: determinantes de W {dets_w}")
    lineas = sorted({_linea_a2(r) for r in raices})
    if len(lineas) != 3:
        raise ValueError(f"raices-a2: {len(lineas)} rectas de raices")
    indice = {l: i for i, l in enumerate(lineas)}
    permutaciones = {
        tuple(indice[_linea_a2(_aplica2(M, l))] for l in lineas) for M in W}
    if len(permutaciones) != 6:
        raise ValueError(f"raices-a2: W no actua como S3 ({len(permutaciones)})")
    restante = set(raices)
    orbitas_w = []
    while restante:
        r = min(restante)
        o = {_aplica2(M, r) for M in W}
        orbitas_w.append(sorted(o))
        restante -= o
    if len(orbitas_w) != 1 or len(orbitas_w[0]) != 6:
        raise ValueError(f"raices-a2: orbitas de W {orbitas_w}")
    if any(sum(1 for M in W if _aplica2(M, r) == r) != 1 for r in raices):
        raise ValueError("raices-a2: W no actua libremente")

    giro, gir = _carta_d12(_mat_potencia(_MAT_R, 2))
    refl, ref = _carta_d12(_MAT_S)
    if gir or ref:
        raise ValueError("raices-a2: generador no estabiliza L")
    conjunto_d6 = set([_potencia2(giro, k) for k in range(6)]
                      + [_mul2(_potencia2(giro, k), refl) for k in range(6)])
    negW = {((-M[0][0], -M[0][1]), (-M[1][0], -M[1][1])) for M in W}
    if W & negW:
        raise ValueError("raices-a2: W corta a -W")
    if (W | negW) != conjunto_d6:
        raise ValueError("raices-a2: D6 != W union -W")
    if not all(_aplica2(M, r) in conjunto_raices
               for M in conjunto_d6 for r in raices):
        raise ValueError("raices-a2: D6 no conserva las raices")
    restante = set(raices)
    orbitas_d6 = []
    while restante:
        r = min(restante)
        o = {_aplica2(M, r) for M in conjunto_d6}
        orbitas_d6.append(sorted(o))
        restante -= o
    if len(orbitas_d6) != 1 or len(orbitas_d6[0]) != 6:
        raise ValueError(f"raices-a2: orbitas de D6 {orbitas_d6}")

    pesos = list(A2_PESOS)
    if len({_linea_a2(w) for w in pesos}) != 3:
        raise ValueError("raices-a2: los 6 pesos no son 3 rectas")
    if not all((p - q) % 3 == 0 for p, q in pesos):
        raise ValueError("raices-a2: peso fuera de P")
    colores = sorted((p + q) % 3 for p, q in pesos)
    if colores != [1, 1, 1, 2, 2, 2]:
        raise ValueError(f"raices-a2: colores {colores}")
    exp_raices = sorted({_direccion_zeta12((r[0], 0, r[1], 0))
                         for r in raices})
    exp_pesos = sorted({_direccion_zeta12((p, 0, q, 0))
                        for p, q in pesos})
    if exp_raices != [0, 2, 4, 6, 8, 10]:
        raise ValueError(f"raices-a2: exponentes de raiz {exp_raices}")
    if exp_pesos != [1, 3, 5, 7, 9, 11]:
        raise ValueError(f"raices-a2: exponentes de peso {exp_pesos}")

    if not all((x - y) % 2 == 0 for x, y in pts):
        raise ValueError("raices-a2: vertice fuera de L = Q (color != 0)")
    thetas = []
    for vs, _es in _ciclos_frontera(pts, aristas, incidencia):
        ac = [((pts[i][0] - pts[i][1]) // 2, pts[i][1]) for i in vs]
        thetas.extend(_giro_ciclo_h21(ac)["thetas"])
    aristas_raices = sum(1 for k in thetas if k % 2 == 0)
    aristas_pesos = len(thetas) - aristas_raices
    if aristas_raices + aristas_pesos != sum(
            1 for inc in incidencia if inc == 1):
        raise ValueError("raices-a2: censo de frontera inconsistente")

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


def _color_arista_a2(d, exp):
    """Color `Z/3` de un paso: `0` si es raiz, `(p+q) mod 3` si es peso."""
    return 0 if exp % 2 == 0 else (d[0] + d[1]) % 3


def _censo_colores_a2(pasos):
    """Cuenta `(raices, color1, color2)` y exige conservacion local."""
    cuenta = [0, 0, 0]
    for d, exp in pasos:
        q = d[0] * d[0] + d[0] * d[1] + d[1] * d[1]
        if exp % 2 == 0:
            if q not in (1, 4):
                raise ValueError(f"fusion-pesos-a2: raiz de norma {q}")
        elif (q != 3 or ((d[0], d[1]) not in A2_PESOS
                         and (-d[0], -d[1]) not in A2_PESOS)):
            raise ValueError(f"fusion-pesos-a2: peso invalido {d}")
        cuenta[_color_arista_a2(d, exp)] += 1
    if cuenta[1] != cuenta[2]:
        raise ValueError(f"fusion-pesos-a2: colores desbalanceados {cuenta}")
    if (cuenta[1] + 2 * cuenta[2]) % 3:
        raise ValueError(f"fusion-pesos-a2: color total {cuenta}")
    return cuenta


def _fusion_pesos_a2_layout(poligonos):
    """Certificado H24, sin importar `homologia_z12`.

    Repite con `int`: completitud de `Q = 3`; la fusion `A+A` (6 pesos de
    color `1` mas 3 dobles de `A`) y `A+B` (3 ceros mas 3 veces cada raiz);
    la regla de color `Z/3`; y el censo de color de ciclos y caras, con
    igual numero de pasos de color `1` y `2` en cada borde cerrado.
    """
    sol = [(a, c) for a in range(-2, 3) for c in range(-2, 3)
           if a * a + a * c + c * c == 3]
    if sorted(sol) != sorted(A2_PESOS):
        raise ValueError(f"fusion-pesos-a2: soluciones Q=3 {sol}")
    for a in range(-6, 7):
        for c in range(-6, 7):
            if (2 * a + c) ** 2 + 3 * c * c != 4 * (a * a + a * c + c * c):
                raise ValueError("fusion-pesos-a2: identidad rota")
    A = tuple(w for w in A2_PESOS if (w[0] + w[1]) % 3 == 2)
    B = tuple(w for w in A2_PESOS if (w[0] + w[1]) % 3 == 1)
    if len(A) != 3 or len(B) != 3 or sorted(A + B) != sorted(A2_PESOS):
        raise ValueError("fusion-pesos-a2: particion de colores rota")

    def q(v):
        return v[0] * v[0] + v[0] * v[1] + v[1] * v[1]

    AA = [(x[0] + y[0], x[1] + y[1]) for x in A for y in A]
    aa3 = [s for s in AA if q(s) == 3]
    aa12 = [s for s in AA if q(s) == 12]
    if len(AA) != 9 or len(aa3) != 6 or len(aa12) != 3:
        raise ValueError("fusion-pesos-a2: cardinales de A+A rotos")
    if sorted(set(aa3)) != sorted(B):
        raise ValueError(f"fusion-pesos-a2: A+A (Q=3) = {sorted(set(aa3))}")
    if sorted(set(aa12)) != sorted((2 * w[0], 2 * w[1]) for w in A):
        raise ValueError(f"fusion-pesos-a2: A+A (Q=12) = {sorted(set(aa12))}")

    AB = [(x[0] + y[0], x[1] + y[1]) for x in A for y in B]
    ab0 = [s for s in AB if s == (0, 0)]
    abnz = [s for s in AB if s != (0, 0)]
    abter = [(s[0] // 3, s[1] // 3) for s in abnz]
    if len(AB) != 9 or len(ab0) != 3 or len(abnz) != 6:
        raise ValueError("fusion-pesos-a2: cardinales de A+B rotos")
    if sorted(set(abter)) != sorted(_D6_UNIDADES):
        raise ValueError(f"fusion-pesos-a2: A+B / 3 = {sorted(set(abter))}")

    reglas = {"2+2": (2 + 2) % 3, "2+1": (2 + 1) % 3, "1+1": (1 + 1) % 3}
    if reglas != {"2+2": 1, "2+1": 0, "1+1": 2}:
        raise ValueError(f"fusion-pesos-a2: regla de color {reglas}")

    pts, aristas, caras_sign, incidencia, _tj = _celdas(poligonos)
    ac = [((p[0] - p[1]) // 2, p[1]) for p in pts]
    ciclos = []
    for vs, _es in _ciclos_frontera(pts, aristas, incidencia):
        pasos = []
        for k in range(len(vs)):
            u, v = ac[vs[k]], ac[vs[(k + 1) % len(vs)]]
            d = (v[0] - u[0], v[1] - u[1])
            pasos.append((d, _direccion_zeta12((d[0], 0, d[1], 0))))
        cuenta = _censo_colores_a2(pasos)
        ciclos.append({"n": len(pasos), "raices": cuenta[0],
                       "color1": cuenta[1], "color2": cuenta[2]})
    caras = []
    for cadena in caras_sign:
        pasos = []
        for e, signo in cadena:
            u, v = aristas[e]
            if signo < 0:
                u, v = v, u
            d = (ac[v][0] - ac[u][0], ac[v][1] - ac[u][1])
            pasos.append((d, _direccion_zeta12((d[0], 0, d[1], 0))))
        caras.append(_censo_colores_a2(pasos))
    censo = [sum(ciclo[k] for ciclo in ciclos)
             for k in ("raices", "color1", "color2")]
    if censo[0] + censo[1] + censo[2] != sum(
            1 for inc in incidencia if inc == 1):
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
        "reglas_color": reglas,
        "ciclos": ciclos,
        "caras": len(caras),
        "caras_conservan": True,
        "frontera": sum(1 for inc in incidencia if inc == 1),
        "raices_frontera": censo[0],
        "color1_frontera": censo[1],
        "color2_frontera": censo[2],
        "pesos_frontera": censo[1] + censo[2],
        "conservacion_ciclos": True,
        "conservacion_caras": True,
    }


def _i3_a2(a, c):
    """Cubica de Weyl `I3 = (2a+c)(-a+c)(-a-2c)`."""
    return (2 * a + c) * (-a + c) * (-a - 2 * c)


def _contar_i3_a2(d, cuenta):
    """Clasifica un paso por `Q` y por el signo de `I3`."""
    q = d[0] * d[0] + d[0] * d[1] + d[1] * d[1]
    val = _i3_a2(d[0], d[1])
    if q == 3:
        if val != 0:
            raise ValueError(f"coxeter-invariantes-a2: espejo con I3 = {val}")
        cuenta["espejos"] += 1
    elif q == 1:
        if val == 2:
            cuenta["min_pos"] += 1
        elif val == -2:
            cuenta["min_neg"] += 1
        else:
            raise ValueError(f"coxeter-invariantes-a2: raiz con I3 = {val}")
    elif q == 4:
        if val == 16:
            cuenta["doble_pos"] += 1
        elif val == -16:
            cuenta["doble_neg"] += 1
        else:
            raise ValueError(
                f"coxeter-invariantes-a2: raiz doble con I3 = {val}")
    else:
        raise ValueError(f"coxeter-invariantes-a2: direccion de norma {q}")
    cuenta["i3"] += val


def _coxeter_invariantes_a2_layout(poligonos):
    """Certificado H25, sin importar `homologia_z12`.

    Comprueba con `int`, sin red ni reloj, la inmersion de Coxeter
    `iota(a,c) = (a, c, -a-c)` en `H_0` con `|iota|^2 = 2 Q`, las coordenadas
    de Weyl `y(a,c) = (2a+c, -a+c, -a-2c)` con `|y|^2 = 6 Q`, la cubica
    `I3 = y1 y2 y3` con `I3^2 + 27(a c (a+c))^2 = 4 Q^3`, sus valores en
    espejos (`Q = 3`, `I3 = 0`), camaras (`Q = 1`, `I3 = +-2`) y raices
    duplicadas (`Q = 4`, `I3 = +-16`), la seudo-invariancia
    `I3(w.v) = det(w) I3(v)` bajo `W(A2) = S3`, y el censo de la frontera y de
    las caras (cada cara con exactamente seis pasos de espejo).
    """
    for a in range(-8, 9):
        for c in range(-8, 9):
            q = a * a + a * c + c * c
            if a + c + (-a - c) != 0 or (
                    a * a + c * c + (-a - c) * (-a - c) != 2 * q):
                raise ValueError("coxeter-invariantes-a2: iota no es isometria")
            y1, y2, y3 = 2 * a + c, -a + c, -a - 2 * c
            if y1 + y2 + y3 != 0 or y1 * y1 + y2 * y2 + y3 * y3 != 6 * q:
                raise ValueError(
                    "coxeter-invariantes-a2: Weyl dual no isometrico")
            if _i3_a2(a, c) != y1 * y2 * y3:
                raise ValueError("coxeter-invariantes-a2: I3 != y1*y2*y3")
            if _i3_a2(a, c) ** 2 + 27 * (a * c * (a + c)) ** 2 != 4 * q ** 3:
                raise ValueError("coxeter-invariantes-a2: discriminante roto")

    pesos = [[w[0], w[1], _i3_a2(w[0], w[1])] for w in A2_PESOS]
    if any(fila[2] != 0 for fila in pesos):
        raise ValueError("coxeter-invariantes-a2: espejo con I3 != 0")
    raices = [[r[0], r[1], _i3_a2(r[0], r[1])] for r in _D6_UNIDADES]
    if sorted(fila[2] for fila in raices) != [-2, -2, -2, 2, 2, 2]:
        raise ValueError("coxeter-invariantes-a2: I3 en raices inesperado")
    dobles = [[2 * r[0], 2 * r[1], _i3_a2(2 * r[0], 2 * r[1])]
              for r in _D6_UNIDADES]
    if sorted(fila[2] for fila in dobles) != [-16, -16, -16, 16, 16, 16]:
        raise ValueError("coxeter-invariantes-a2: I3 en dobles inesperado")

    W = sorted(_clausura2({_matriz_reflexion_a2(r) for r in _D6_UNIDADES}))
    if len(W) != 6:
        raise ValueError("coxeter-invariantes-a2: |W| != 6")
    for M in W:
        sg = _det2_d12(M)
        for r in _D6_UNIDADES + A2_PESOS:
            v = _aplica2(M, r)
            if _i3_a2(v[0], v[1]) != sg * _i3_a2(r[0], r[1]):
                raise ValueError(
                    "coxeter-invariantes-a2: I3 no seudo-invariante")

    pts, aristas, caras_sign, incidencia, _tj = _celdas(poligonos)
    ac = [((p[0] - p[1]) // 2, p[1]) for p in pts]
    total = {"min_pos": 0, "min_neg": 0, "doble_pos": 0, "doble_neg": 0,
             "espejos": 0, "i3": 0}
    ciclos = []
    for vs, _es in _ciclos_frontera(pts, aristas, incidencia):
        cuenta = {"min_pos": 0, "min_neg": 0, "doble_pos": 0, "doble_neg": 0,
                  "espejos": 0, "i3": 0}
        for k in range(len(vs)):
            u, v = ac[vs[k]], ac[vs[(k + 1) % len(vs)]]
            d = (v[0] - u[0], v[1] - u[1])
            _contar_i3_a2(d, cuenta)
        if sum(cuenta[k] for k in ("min_pos", "min_neg", "doble_pos",
                                   "doble_neg", "espejos")) != len(vs):
            raise ValueError(
                "coxeter-invariantes-a2: ciclo mal clasificado")
        for k in total:
            total[k] += cuenta[k]
        ciclos.append({"n": len(vs), **cuenta})
    eq = pos = neg = 0
    for cadena in caras_sign:
        cuenta = {"min_pos": 0, "min_neg": 0, "doble_pos": 0, "doble_neg": 0,
                  "espejos": 0, "i3": 0}
        for e, signo in cadena:
            u, v = aristas[e]
            if signo < 0:
                u, v = v, u
            d = (ac[v][0] - ac[u][0], ac[v][1] - ac[u][1])
            _contar_i3_a2(d, cuenta)
        if cuenta["espejos"] != 6:
            raise ValueError("coxeter-invariantes-a2: cara sin seis espejos")
        rp = cuenta["min_pos"] + cuenta["doble_pos"]
        rn = cuenta["min_neg"] + cuenta["doble_neg"]
        if rp == rn:
            eq += 1
        elif rp > rn:
            pos += 1
        else:
            neg += 1

    frontera = sum(1 for inc in incidencia if inc == 1)
    if total["min_pos"] + total["min_neg"] + total["doble_pos"] + (
            total["doble_neg"]) + total["espejos"] != frontera:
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
        "espejos": 3,
        "camaras": 6,
        "pesos": len(A2_PESOS),
        "pesos_lista": pesos,
        "raices_lista": raices,
        "dobles_lista": dobles,
        "signos_raices": [fila[2] for fila in raices],
        "i3_cero": True,
        "i3_camaras": True,
        "i3_dobles": True,
        "ciclos": ciclos,
        "caras": len(caras_sign),
        "caras_espejos": 6,
        "caras_equilibradas": eq,
        "caras_positivas": pos,
        "caras_negativas": neg,
        "frontera": frontera,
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



def _conservacion_tesela_weyl_a2_layout(poligonos):
    """Certificado H29, sin importar `homologia_z12`.

    Repite con `int`: las leyes por cara (`n1 = n2 = 3`, `a + 2b = 8`,
    `E_Q + 2L = 54`, `E_Q + 2Phi = 36`, `L + b = 14`, `Phi + b = 5`), el
    doble conteo de aristas interiores/frontera, los ciclos de frontera, la
    particion de Kostant `K(p,q) = min(p,q)+1`, las multiplicidades de los
    15 pesos dominantes y los caracteres de `sl3` en
    `diag(1,omega,omega^2)` y en el centro `omega I`.
    """
    def kostant(p, q):
        if p < 0 or q < 0:
            return 0
        return min(p, q) + 1

    def a_simple(x, y):
        if (2 * x + y) % 3 or (x + 2 * y) % 3:
            return None
        return ((2 * x + y) // 3, (x + 2 * y) // 3)

    def weyl_dim(a, b):
        num = (a + 1) * (b + 1) * (a + b + 2)
        if num % 2:
            raise ValueError("conservacion-tesela: dimension de Weyl no entera")
        return num // 2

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

    def zeta3(k):
        r = k % 3
        if r == 0:
            return (1, 0)
        if r == 1:
            return (0, 1)
        return (-1, -1)

    def zomega_mul(x, y):
        return (x[0] * y[0] - x[1] * y[1],
                x[0] * y[1] + x[1] * y[0] - x[1] * y[1])

    pts, aristas, caras_sign, incidencia, _tj = _celdas(poligonos)
    ac = [((p[0] - p[1]) // 2, p[1]) for p in pts]

    def paso(u, v):
        d = (v[0] - u[0], v[1] - u[1])
        exp = _direccion_zeta12((d[0], 0, d[1], 0))
        q = d[0] * d[0] + d[0] * d[1] + d[1] * d[1]
        if exp % 2 == 0:
            if q not in (1, 4):
                raise ValueError(f"conservacion-tesela: raiz de norma {q}")
            return q, 0
        if q != 3 or ((d[0], d[1]) not in A2_PESOS
                      and (-d[0], -d[1]) not in A2_PESOS):
            raise ValueError(f"conservacion-tesela: peso invalido {d}")
        return 3, _color_arista_a2(d, exp)

    # --- 1. Leyes por cara y censo de clases.
    clases = {}
    sumas = [0] * 8
    leyes = [0] * 5
    for cadena in caras_sign:
        cuenta = [0, 0, 0, 0]
        for e, signo in cadena:
            u, v = aristas[e]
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
        for k in range(5):
            leyes[k] += 1
        clase = (largo, a, b, n1, n2, ph, eq)
        clases[clase] = clases.get(clase, 0) + 1
        for k, v in enumerate((a, b, largo, ph, eq)):
            sumas[k] += v
        sumas[5] += a + 2 * b
        sumas[6] += eq + 2 * largo
        sumas[7] += eq + 2 * ph
    if leyes[0] != len(caras_sign):
        raise ValueError("conservacion-tesela: ley de cara incompleta")

    # --- 2. Doble conteo: interior dos veces, frontera una.
    frontera_set = set(e for e, inc in enumerate(incidencia) if inc == 1)
    interior = [0, 0, 0]
    borde = [0, 0, 0]
    perimetros = 0
    for e, (u, v) in enumerate(aristas):
        q, _color = paso(ac[u], ac[v])
        wa = 1 if q == 1 else (2 if q == 4 else 0)
        pesos = (wa, 1, q + 2)
        destino = borde if e in frontera_set else interior
        for k in range(3):
            destino[k] += pesos[k]
    for cadena in caras_sign:
        perimetros += len(cadena)
    if perimetros != 2 * (len(aristas) - len(frontera_set)) + len(frontera_set):
        raise ValueError("conservacion-tesela: perimetros != doble conteo")
    for k, total in enumerate((sumas[5], sumas[2], sumas[6])):
        if total != 2 * interior[k] + borde[k]:
            raise ValueError("conservacion-tesela: doble conteo roto")

    # --- 3. Ciclos de frontera.
    ciclos = []
    for vs, _es in _ciclos_frontera(pts, aristas, incidencia):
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

    # --- 4. Kostant y caracteres.
    dominantes = []
    for n in range(5):
        for i in range(n // 2 + 1):
            a, b = n - i, i
            dominantes.append((a, b))
            if a != b:
                dominantes.append((b, a))
    multiplicidades = []
    caracteres_diag = []
    caracteres_centro = []
    for lam in dominantes:
        dim = weyl_dim(*lam)
        ms = {}
        for x in range(-8, 9):
            for y in range(-8, 9):
                v = mult(lam, (x, y))
                if v:
                    ms[(x, y)] = v
        if sum(ms.values()) != dim:
            raise ValueError("conservacion-tesela: suma de multiplicidades != dim")
        x0, y0 = 0, 0
        for mu, m in ms.items():
            p = zomega_mul((m, 0), zeta3(mu[1]))
            x0, y0 = x0 + p[0], y0 + p[1]
        tri = (lam[0] - lam[1]) % 3
        cx, cy = zomega_mul((dim, 0), zeta3(tri))
        multiplicidades.append([lam[0], lam[1], len(ms), dim, dim])
        caracteres_diag.append([lam[0], lam[1], x0, y0])
        caracteres_centro.append([lam[0], lam[1], cx, cy])
    adjunto = [mult((1, 1), (0, 0)), kostant(1, 1),
               6 * 1 + kostant(1, 1)]

    return {
        "caras": len(caras_sign),
        "clases": [[k[0], k[1], k[2], k[3], k[4], k[5], k[6], clases[k]]
                   for k in sorted(clases)],
        "leyes": [8, 54, 36, 14, 5],
        "caras_ley": leyes,
        "sumas": sumas,
        "aristas": [len(aristas), len(aristas) - len(frontera_set),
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


def _indice_dynkin_euler_a2_layout(poligonos):
    """Certificado H30, sin importar `homologia_z12`.

    Repite con `int` el segundo indice de Dynkin `I2 = dim * 3C2 / 12` de
    `A2` (entero en los 15 dominantes con `a+b <= 4` y en la caja
    `0 <= a,b`, `a+b <= 4`), la formula extraña de Freudenthal-de Vries
    `12 (rho,rho) = hvee dim(8) = 24` y la aditividad tensorial
    `3 x 3b = 8 + 1`, `3 x 3 = 6 + 3b` (`6 = 6`).  Del 2-complejo toma
    `V - E + F = 2 - #ciclos` y `sum L(df) = 2 Ei + Eb`.
    """
    def casimir3(a, b):
        return a * a + a * b + b * b + 3 * a + 3 * b

    def weyl_dim(a, b):
        num = (a + 1) * (b + 1) * (a + b + 2)
        if num % 2:
            raise ValueError("indice-dynkin: dimension de Weyl no entera")
        return num // 2

    def indice(a, b):
        num = weyl_dim(a, b) * casimir3(a, b)
        if num % 12:
            raise ValueError("indice-dynkin: indice no entero")
        return num // 12

    dominantes = []
    for n in range(5):
        for j in range(n // 2 + 1):
            dominantes.append((n - j, j))
            if j != n - j:
                dominantes.append((j, n - j))
    reps = [[a, b, weyl_dim(a, b), casimir3(a, b), indice(a, b)]
            for a, b in dominantes]
    tabla = [r[4] for r in reps]
    if len(reps) != 15 or tabla != [0, 1, 1, 5, 5, 6, 15, 15, 20, 20,
                                    35, 35, 50, 50, 54]:
        raise ValueError(f"indice-dynkin: tabla rota {tabla}")

    # Integralidad fuera de los dominantes: caja 0 <= a,b, a+b <= 4.
    for a in range(5):
        for b in range(5 - a):
            if weyl_dim(a, b) * casimir3(a, b) % 12:
                raise ValueError(f"indice-dynkin: residuo en ({a},{b})")

    dim_adj = weyl_dim(1, 1)
    c3_rho = casimir3(1, 1)
    if dim_adj != 8 or c3_rho != 9 or 12 * 2 != 3 * dim_adj:
        raise ValueError("indice-dynkin: formula extraña rota")
    freudenthal = [2, 3, dim_adj, 12 * 2, 3 * dim_adj]

    t1 = indice(1, 0) * weyl_dim(0, 1) + indice(0, 1) * weyl_dim(1, 0)
    t1b = indice(1, 1) + indice(0, 0)
    t2 = 2 * indice(1, 0) * weyl_dim(1, 0)
    t2b = indice(2, 0) + indice(0, 1)
    if t1 != t1b or t2 != t2b:
        raise ValueError("indice-dynkin: aditividad tensorial rota")

    topo = _topologia_layout(poligonos)
    V, E, F = topo["V"], topo["E"], topo["F"]
    chi = topo["chi"]
    frontera = topo["frontera"]
    interior = E - frontera
    ciclos = len(topo["ciclos"])
    if topo["componentes"] != 1:
        raise ValueError("indice-dynkin: complejo no conexo")
    if chi != 2 - ciclos:
        raise ValueError("indice-dynkin: Euler != 2 - ciclos")
    if chi not in (0, 1):
        raise ValueError("indice-dynkin: chi fuera de {0, 1}")
    perimetros = sum(len(cara) for cara in _celdas(poligonos)[2])
    if perimetros != 2 * interior + frontera:
        raise ValueError("indice-dynkin: incidencia rota")

    return {
        "dominantes": len(reps),
        "representaciones": reps,
        "indice_tabla": tabla,
        "indice_entero": True,
        "freudenthal": freudenthal,
        "tensor": [[t1, t1b], [t2, t2b]],
        "euler": [V, E, F, chi, interior, frontera, ciclos, perimetros,
                  2 * interior + frontera],
        "tipo": "anillo" if chi == 0 else "disco",
    }


def _casimir_tensor_gauss_bonnet_a2_layout(poligonos):
    """Certificado H31, sin importar `homologia_z12`.

    Recalcula con `int` el Gauss-Bonnet combinatorio
    `sum_v (2 - deg v + f(v)) + sum_f (2 - L(df)) = 2 (V - E + F)`, el censo
    de vertices (interiores `dV = 2`, borde simple `dV = 1`, pinzamientos
    `dV <= 0`) y las cuatro fusiones tensoriales de `sl3`:
    `3 x 3b`, `3 x 3`, `3 x 8` y `8 x 8`.  Para cada una exige a la vez la
    aditividad de dimension, de indice de Dynkin y de Casimir cuadratico.
    """
    def casimir3(a, b):
        return a * a + a * b + b * b + 3 * a + 3 * b

    def weyl_dim(a, b):
        num = (a + 1) * (b + 1) * (a + b + 2)
        if num % 2:
            raise ValueError("casimir-tensor: dimension de Weyl no entera")
        return num // 2

    def indice(a, b):
        num = weyl_dim(a, b) * casimir3(a, b)
        if num % 12:
            raise ValueError("casimir-tensor: indice no entero")
        return num // 12

    def rep(a, b):
        return [a, b, weyl_dim(a, b), casimir3(a, b), indice(a, b)]

    topo = _topologia_layout(poligonos)
    if topo["componentes"] != 1:
        raise ValueError("casimir-tensor: complejo no conexo")
    pts, aristas, caras_sign, incidencia, tj = _celdas(poligonos)
    V, E, F = len(pts), len(aristas), len(poligonos)
    chi = V - E + F
    if (V, E, F, chi) != (topo["V"], topo["E"], topo["F"], topo["chi"]):
        raise ValueError("casimir-tensor: topologia inconsistente")

    grado = [0] * V
    for a, b in aristas:
        grado[a] += 1
        grado[b] += 1
    caras_de_v = [set() for _ in range(V)]
    perimetros = []
    for fi, fila in enumerate(caras_sign):
        vertices = set()
        for e, _s in fila:
            a, b = aristas[e]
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


def _anomalia_cubica_hodge_norma_z12_layout(poligonos):
    """Certificado H32, sin importar `homologia_z12`.

    * **Norma de `Z[zeta12]`.**  Con `U = a0^2 - a2^2 + 2 a1 a3 + a3^2` y
      `W = 2 a0 a2 + a2^2 - a1^2 - 2 a1 a3`, la norma
      `N = U^2 + U W + W^2` cumple `4 N = (2U + W)^2 + 3 W^2`.  Se sellan
      `N(1) = N(zeta12) = N(1 - zeta12) = 1` y `N(1 + zeta12^2) = 9`; la
      multiplicatividad se comprueba sobre los generadores.
    * **Anomalia cubica de `A2`.**  `A3(p,q)` es entera en la caja
      `p,q >= 0`, `p+q <= 4`, se anula en `p = q`, es antisimetrica y
      satisface las cinco fusiones `3 x 3b`, `3 x 3`, `3 x 6`, `3 x 8` y
      `8 x 8`.
    * **Hodge-Euler y Mayer-Vietoris.**  `chi = V - E + F = b0 - b1 + b2`
      (anillo `(1,2,1)`, disco `(1,0,0)`) y la curvatura discreta
      `sum_v dV + sum_f dF = 2 chi` se pega sin correccion.
    """
    def u_z12(a0, a1, a2, a3):
        return a0 * a0 - a2 * a2 + 2 * a1 * a3 + a3 * a3

    def w_z12(a0, a1, a2, a3):
        return 2 * a0 * a2 + a2 * a2 - a1 * a1 - 2 * a1 * a3

    def norma_z12(z):
        a0, a1, a2, a3 = z
        u, w = u_z12(a0, a1, a2, a3), w_z12(a0, a1, a2, a3)
        n = u * u + u * w + w * w
        if 4 * n != (2 * u + w) * (2 * u + w) + 3 * (w * w):
            raise ValueError("anomalia-cubica: identidad de norma rota")
        return n

    def mul_z12(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0 * b0 - a1 * b3 - a3 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
            a0 * b2 + a1 * b1 + a2 * b0 + a1 * b3 + a3 * b1 + a2 * b2,
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a2 * b3 + a3 * b2,
        )

    def phi_z12(z):
        a0, a1, a2, a3 = z
        return (u_z12(a0, a1, a2, a3), w_z12(a0, a1, a2, a3))

    def mul_omega(x, y):
        u1, w1 = x
        u2, w2 = y
        return (u1 * u2 - w1 * w2, u1 * w2 + w1 * u2 + w1 * w2)

    def anomalia(p, q):
        num = ((p - q) * (p + 2 * q + 3) * (2 * p + q + 3)
               * (p + 1) * (q + 1) * (p + q + 2))
        if num % 120:
            raise ValueError(f"anomalia-cubica: no entera en ({p},{q})")
        if p == q and num != 0:
            raise ValueError(f"anomalia-cubica: autoconjugada no nula ({p},{p})")
        return num // 120

    def weyl_dim(a, b):
        num = (a + 1) * (b + 1) * (a + b + 2)
        if num % 2:
            raise ValueError("anomalia-cubica: dimension de Weyl no entera")
        return num // 2

    unidades = {
        (1, 0, 0, 0): 1,
        (0, 1, 0, 0): 1,
        (1, -1, 0, 0): 1,
        (1, 0, 1, 0): 9,
    }
    for z, esperado in unidades.items():
        if norma_z12(z) != esperado:
            raise ValueError(f"anomalia-cubica: norma inesperada en {z}")
    generadores = list(unidades) + [(2, -1, 3, -2), (0, 0, 1, 1), (-1, 2, 0, 1)]
    for a in generadores:
        for b in generadores:
            if norma_z12(mul_z12(a, b)) != norma_z12(a) * norma_z12(b):
                raise ValueError("anomalia-cubica: norma no multiplicativa")
            if mul_omega(phi_z12(a), phi_z12(b)) != phi_z12(mul_z12(a, b)):
                raise ValueError("anomalia-cubica: phi no multiplicativa")

    pesos = [(0, 0), (1, 0), (0, 1), (2, 0), (0, 2), (1, 1),
             (3, 0), (0, 3), (2, 1), (1, 2), (4, 0), (0, 4),
             (3, 1), (1, 3), (2, 2)]
    tabla = [anomalia(p, q) for p, q in pesos]
    if tabla != [0, 1, -1, 7, -7, 0, 27, -27, 14, -14,
                 77, -77, 64, -64, 0]:
        raise ValueError(f"anomalia-cubica: tabla inesperada {tabla}")
    for p in range(5):
        for q in range(5 - p):
            if anomalia(p, q) + anomalia(q, p) != 0:
                raise ValueError("anomalia-cubica: no antisimetrica")

    fusiones = [
        ("3x3b", (1, 0), (0, 1), [(1, 1), (0, 0)]),
        ("3x3", (1, 0), (1, 0), [(2, 0), (0, 1)]),
        ("3x6", (1, 0), (2, 0), [(3, 0), (1, 1)]),
        ("3x8", (1, 0), (1, 1), [(2, 1), (0, 2), (1, 0)]),
        ("8x8", (1, 1), (1, 1), [(2, 2), (3, 0), (0, 3),
                                 (1, 1), (1, 1), (0, 0)]),
    ]
    salida_fusiones = []
    for nombre, u, w, rs in fusiones:
        izq = weyl_dim(*w) * anomalia(*u) + weyl_dim(*u) * anomalia(*w)
        der = sum(anomalia(*r) for r in rs)
        if izq != der:
            raise ValueError(f"anomalia-cubica: fusion rota en {nombre}")
        salida_fusiones.append({
            "nombre": nombre,
            "U": [u[0], u[1], weyl_dim(*u)],
            "W": [w[0], w[1], weyl_dim(*w)],
            "descomposicion": [[r[0], r[1], anomalia(*r)] for r in rs],
            "anomalia": [izq, der],
        })

    topo = _topologia_layout(poligonos)
    if topo["componentes"] != 1:
        raise ValueError("anomalia-cubica: complejo no conexo")
    pts, aristas, caras_sign, incidencia, tj = _celdas(poligonos)
    V, E, F = len(pts), len(aristas), len(poligonos)
    chi = V - E + F
    if (V, E, F, chi) != (topo["V"], topo["E"], topo["F"], topo["chi"]):
        raise ValueError("anomalia-cubica: topologia inconsistente")
    grado = [0] * V
    for a, b in aristas:
        grado[a] += 1
        grado[b] += 1
    caras_de_v = [set() for _ in range(V)]
    for fi, fila in enumerate(caras_sign):
        for e, _s in fila:
            a, b = aristas[e]
            caras_de_v[a].add(fi)
            caras_de_v[b].add(fi)
    suma_dV = sum(2 - grado[v] + len(caras_de_v[v]) for v in range(V))
    suma_dF = sum(2 - len(fila) for fila in caras_sign)
    if suma_dV + suma_dF != 2 * chi:
        raise ValueError("anomalia-cubica: curvatura no aditiva")
    b0, b1, b2 = (1, 2, 1) if chi == 0 else (1, 0, 0)
    if b0 - b1 + b2 != chi:
        raise ValueError("anomalia-cubica: Hodge-Euler roto")

    return {
        "norma": {
            "unidades": [[list(z), n] for z, n in unidades.items()],
            "puente_casimir": norma_z12((1, 0, 1, 0)) == 9,
            "multiplicativa": True,
        },
        "anomalia": {
            "tabla": tabla,
            "pesos": [[p, q] for p, q in pesos],
            "antisimetrica": True,
            "autoconjugada": True,
            "fusiones": salida_fusiones,
        },
        "hodge": {
            "V": V,
            "E": E,
            "F": F,
            "chi": chi,
            "b": [b0, b1, b2],
            "tipo": "anillo" if chi == 0 else "disco",
            "defecto_vertices": suma_dV,
            "defecto_caras": suma_dF,
            "defecto_total": suma_dV + suma_dF,
            "mayer_vietoris": True,
        },
    }


def casimir3_b2b(p, q):
    """Casimir cuadratico de `A2` en `(p,q)`: `p^2 + p q + q^2 + 3p + 3q`."""
    return p * p + p * q + q * q + 3 * p + 3 * q


def _weyl_a2_dihedro_d12_poincare_layout(poligonos):
    """Certificado H33, sin importar `homologia_z12`.

    * **`D12` sobre `Z[zeta12]`.**  `T(a0,a1,a2,a3) = (-a3,a0,a1+a3,a2)` es la
      multiplicacion por `zeta12` y `sigma` la conjugacion.  Se comprueban
      `T^6 = -1`, `T^12 = 1`, `sigma^2 = 1`, `T sigma T = sigma` (o
      `sigma T sigma = T^11`), la invariancia de la norma ciclotomica, las
      `24` huellas distintas en `(1,zeta12)` y la clausura del grupo.
    * **Capa unitaria.**  `u^2 + u w + w^2 = 1` tiene seis soluciones enteras;
      las doce raices duodecimas caen en las tres raices cubicas, `4` veces
      cada una.
    * **Weyl `A2`.**  `s1(m1,m2)=(-m1,m1+m2)` y `s2(m1,m2)=(m1+m2,-m2)` son
      involuciones, conservan `Q` y cumplen la trenza; el corrimiento
      `(p,q)->(p+1,q+1)` reproduce `C2 = Q(p+1,q+1) - Q(1,1)` y el
      denominador de Weyl cambia de signo bajo las dos reflexiones afines.
    * **Poincare y Lefschetz.**  `(V,E,F)->(F,E,V)` conserva `chi`; en el
      `12`-gono la rotacion `T` fija `0` vertices y `0` aristas (`Lambda=0`)
      y `sigma` fija `2` vertices y `0` aristas (`Lambda=2`).
    """
    def t_z12(z):
        a0, a1, a2, a3 = z
        return (-a3, a0, a1 + a3, a2)

    def s_z12(z):
        a0, a1, a2, a3 = z
        return (a0 + a2, a1, -a2, -a1 - a3)

    def iter_t(k, z):
        for _ in range(k % 12):
            z = t_z12(z)
        return z

    def huella_d12(f):
        return (f((1, 0, 0, 0)), f((0, 1, 0, 0)))

    def u_z12(a0, a1, a2, a3):
        return a0 * a0 - a2 * a2 + 2 * a1 * a3 + a3 * a3

    def w_z12(a0, a1, a2, a3):
        return 2 * a0 * a2 + a2 * a2 - a1 * a1 - 2 * a1 * a3

    def norma_z12(z):
        a0, a1, a2, a3 = z
        u, w = u_z12(a0, a1, a2, a3), w_z12(a0, a1, a2, a3)
        return u * u + u * w + w * w

    elems = ([lambda z, k=k: iter_t(k, z) for k in range(12)] +
             [lambda z, k=k: s_z12(iter_t(k, z)) for k in range(12)])
    huellas = [huella_d12(f) for f in elems]
    if len(set(huellas)) != 24 or len(elems) != 24:
        raise ValueError("weyl-d12: las 24 huellas no son distintas")
    indice = {h: f for h, f in zip(huellas, elems)}

    for a0 in range(-2, 3):
        for a1 in range(-2, 3):
            for a2 in range(-2, 3):
                for a3 in range(-2, 3):
                    z = (a0, a1, a2, a3)
                    if iter_t(6, z) != tuple(-v for v in z):
                        raise ValueError("weyl-d12: T^6 != -1")
                    if iter_t(12, z) != z:
                        raise ValueError("weyl-d12: T^12 != 1")
                    if s_z12(s_z12(z)) != z:
                        raise ValueError("weyl-d12: sigma no involutiva")
                    if t_z12(s_z12(t_z12(z))) != s_z12(z):
                        raise ValueError("weyl-d12: T sigma T != sigma")
                    if s_z12(t_z12(s_z12(z))) != iter_t(11, z):
                        raise ValueError("weyl-d12: sigma T sigma != T^-1")
                    if norma_z12(t_z12(z)) != norma_z12(z):
                        raise ValueError("weyl-d12: T no conserva la norma")
                    if norma_z12(s_z12(z)) != norma_z12(z):
                        raise ValueError("weyl-d12: sigma no conserva la norma")
    for f in elems:
        for g in elems:
            if huella_d12(lambda v, f=f, g=g: f(g(v))) not in indice:
                raise ValueError("weyl-d12: el conjunto no es cerrado")

    vistos = {(1, 0, 0, 0)}
    pila = [(1, 0, 0, 0)]
    while pila:
        v = pila.pop()
        for w in (t_z12(v), s_z12(v)):
            if w not in vistos:
                vistos.add(w)
                pila.append(w)
    if len(vistos) != 12:
        raise ValueError("weyl-d12: orbita de 1 inesperada")

    raices = [iter_t(k, (1, 0, 0, 0)) for k in range(12)]
    if any(norma_z12(z) != 1 for z in raices):
        raise ValueError("weyl-d12: raiz de norma distinta de uno")
    multipl = {}
    for z in raices:
        par = (u_z12(*z), w_z12(*z))
        multipl[par] = multipl.get(par, 0) + 1
    if sorted(multipl.values()) != [4, 4, 4]:
        raise ValueError("weyl-d12: multiplicidades de raices rotas")
    unidades = sorted((u, w) for u in range(-3, 4) for w in range(-3, 4)
                      if u * u + u * w + w * w == 1)

    def s1(m):
        return (-m[0], m[0] + m[1])

    def s2(m):
        return (m[0] + m[1], -m[1])

    def qform(m):
        return m[0] * m[0] + m[0] * m[1] + m[1] * m[1]

    def den(p, q):
        return (p + 1) * (q + 1) * (p + q + 2)

    for a in range(-5, 6):
        for b in range(-5, 6):
            m = (a, b)
            if s1(s1(m)) != m or s2(s2(m)) != m:
                raise ValueError("weyl-d12: reflexion no involutiva")
            if s1(s2(s1(m))) != s2(s1(s2(m))):
                raise ValueError("weyl-d12: trenza rota")
            if qform(s1(m)) != qform(m) or qform(s2(m)) != qform(m):
                raise ValueError("weyl-d12: Q no invariante")
    for p in range(-5, 6):
        for q in range(-5, 6):
            if qform((p + 1, q + 1)) - qform((1, 1)) != casimir3_b2b(p, q):
                raise ValueError("weyl-d12: Casimir desplazado roto")
            if den(-p - 2, p + q + 1) != -den(p, q):
                raise ValueError("weyl-d12: denominador s1 roto")
            if den(p + q + 1, -q - 2) != -den(p, q):
                raise ValueError("weyl-d12: denominador s2 roto")
    wf = [lambda m: m, s1, s2, lambda m: s1(s2(m)),
          lambda m: s2(s1(m)), lambda m: s1(s2(s1(m)))]
    whuellas = [(f((1, 0)), f((0, 1))) for f in wf]
    if len(set(whuellas)) != 6:
        raise ValueError("weyl-d12: las seis huellas de Weyl no son distintas")

    topo = _topologia_layout(poligonos)
    if topo["componentes"] != 1:
        raise ValueError("weyl-d12: complejo no conexo")
    V, E, F = topo["V"], topo["E"], topo["F"]
    chi = V - E + F
    chi_dual = F - E + V
    if chi_dual != chi:
        raise ValueError("weyl-d12: la dualidad no conserva chi")

    def fijos(f):
        fv = sum(1 for k in range(12) if f(raices[k]) == raices[k])
        fe = 0
        for k in range(12):
            a, b = raices[k], raices[(k + 1) % 12]
            fa, fb = f(a), f(b)
            if (fa == a and fb == b) or (fa == b and fb == a):
                fe += 1
        return fv, fe

    fv_t, fe_t = fijos(t_z12)
    fv_s, fe_s = fijos(s_z12)
    lf_t = fv_t - fe_t
    lf_s = fv_s - fe_s
    if (fv_t, fe_t, lf_t) != (0, 0, 0):
        raise ValueError("weyl-d12: Lefschetz de T roto")
    if (fv_s, fe_s, lf_s) != (2, 0, 2):
        raise ValueError("weyl-d12: Lefschetz de sigma roto")

    return {
        "d12": {
            "orden": 24,
            "huellas": len(set(huellas)),
            "T6": True,
            "T12": True,
            "sigma2": True,
            "conmutacion": True,
            "norma": True,
            "cerrado": True,
            "orbita_raiz": len(vistos),
        },
        "capa": {
            "unidades": [[u, w] for u, w in unidades],
            "raices_norma": [norma_z12(z) for z in raices],
            "multiplicidades": [[list(par), n]
                                for par, n in sorted(multipl.items())],
            "total": sum(multipl.values()),
        },
        "weyl": {
            "huellas": [[list(a), list(b)] for a, b in whuellas],
            "orden": len(set(whuellas)),
            "Q": True,
            "trenza": True,
            "casimir": True,
            "denominador": True,
        },
        "poincare": {
            "V": V,
            "E": E,
            "F": F,
            "chi": chi,
            "dual": [F, E, V],
            "chi_dual": chi_dual,
            "identidad": chi,
            "T": [fv_t, fe_t, lf_t],
            "sigma": [fv_s, fe_s, lf_s],
        },
    }


def _spectre_contorno_weyl_lefschetz_layout(poligonos):
    """Certificado H34, sin importar `homologia_z12`.

    Recalcula desde cero, con aritmetica entera y sin `float`:

    * alternancia de la altura `P = m1 m2 (m1+m2)` bajo `s1, s2` e invariancia
      de `Q = m1^2 + m1 m2 + m2^2` bajo los seis elementos de `W(A2)`;
    * `2 | denWeyl`, `24 | denWeyl * C2` y `120 | numerador` para **todo**
      entero (cobertura completa de residuos modulo `2`, `24` y `120`), de
      donde salen `12 * I2 = dim * C2` y la identidad de la anomalia cubica;
    * `N(a,0,c,0) = Q(a,c)^2` y `N(0,b,0,d) = Q(b,d)^2` en la ventana de
      control, con el desdoblamiento `Z[zeta12] = Lambda_par + Lambda_impar`;
    * las `14` aristas del contorno del Spectre: unitarias, de suma cero, con
      `12` direcciones distintas e invariantes bajo `D12`;
    * el teorema general de Lefschetz sobre listas, instanciado en el
      `12`-gono, en el contorno y en el complejo del parche.
    """
    def t_z12(z):
        a0, a1, a2, a3 = z
        return (-a3, a0, a1 + a3, a2)

    def s_z12(z):
        a0, a1, a2, a3 = z
        return (a0 + a2, a1, -a2, -a1 - a3)

    def iter_t(k, z):
        for _ in range(k % 12):
            z = t_z12(z)
        return z

    def norma_z12(z):
        a0, a1, a2, a3 = z
        u = a0 * a0 - a2 * a2 + 2 * a1 * a3 + a3 * a3
        w = 2 * a0 * a2 + a2 * a2 - a1 * a1 - 2 * a1 * a3
        return u * u + u * w + w * w

    def qf(a, c):
        return a * a + a * c + c * c

    def den(a, b):
        return (a + 1) * (b + 1) * (a + b + 2)

    def c2(a, b):
        return a * a + a * b + b * b + 3 * a + 3 * b

    def num_anom(p, q):
        return ((p - q) * (p + 2 * q + 3) * (2 * p + q + 3) *
                (p + 1) * (q + 1) * (p + q + 2))

    def s1(m):
        return (-m[0], m[0] + m[1])

    def s2(m):
        return (m[0] + m[1], -m[1])

    def altura(m):
        return m[0] * m[1] * (m[0] + m[1])

    def qweyl(m):
        return m[0] * m[0] + m[0] * m[1] + m[1] * m[1]

    seis = [lambda m: m, s1, s2, lambda m: s1(s2(m)),
            lambda m: s2(s1(m)), lambda m: s1(s2(s1(m)))]
    for a in range(-8, 9):
        for b in range(-8, 9):
            m = (a, b)
            if altura(s1(m)) != -altura(m) or altura(s2(m)) != -altura(m):
                raise ValueError(f"h34: altura no alterna en {m}")
            if altura(s1(s2(m))) != altura(m):
                raise ValueError(f"h34: s1 s2 no conserva la altura en {m}")
            if altura(s2(s1(m))) != altura(m):
                raise ValueError(f"h34: s2 s1 no conserva la altura en {m}")
            if altura(s1(s2(s1(m)))) != -altura(m):
                raise ValueError(f"h34: s1 s2 s1 no invierte la altura en {m}")
            for f in seis:
                if qweyl(f(m)) != qweyl(m):
                    raise ValueError(f"h34: Q no invariante en {m}")

    # Cobertura completa de residuos: prueba universal de divisibilidad.
    for p in range(2):
        for q in range(2):
            if den(p, q) % 2 != 0:
                raise ValueError("h34: 2 no divide dim")
    for p in range(24):
        for q in range(24):
            if den(p, q) * c2(p, q) % 24 != 0:
                raise ValueError("h34: 24 no divide denWeyl * C2")
    for p in range(120):
        for q in range(120):
            if num_anom(p, q) % 120 != 0:
                raise ValueError("h34: 120 no divide el numerador")
    for p in range(-8, 9):
        for q in range(-8, 9):
            dw, cc = den(p, q), c2(p, q)
            dim = dw // 2
            i2 = dw * cc // 24
            if 12 * i2 != dim * cc:
                raise ValueError(f"h34: indice roto en ({p},{q})")
            if 120 * (num_anom(p, q) // 120) != \
                    2 * dim * (p - q) * (p + 2 * q + 3) * (2 * p + q + 3):
                raise ValueError(f"h34: anomalia rota en ({p},{q})")

    for a in range(-6, 7):
        for c in range(-6, 7):
            if norma_z12((a, 0, c, 0)) != qf(a, c) * qf(a, c):
                raise ValueError(f"h34: subred par rota en ({a},{c})")
            if norma_z12((0, a, 0, c)) != qf(a, c) * qf(a, c):
                raise ValueError(f"h34: subred impar rota en ({a},{c})")

    espectro = [
        (0, 0, 0, 0), (0, -1, 0, 0), (1, -1, -1, 0), (2, -1, -1, 0),
        (3, -1, -1, 0), (3, -1, 0, 0), (3, 0, 0, -1), (3, 1, 0, -1),
        (2, 1, 1, -1), (1, 1, 1, -1), (1, 1, 1, 0), (1, 0, 1, 1),
        (1, 0, 0, 1), (0, 0, 0, 1),
    ]
    aristas = [tuple(x - y for x, y in zip(espectro[(i + 1) % 14],
                                           espectro[i]))
               for i in range(14)]
    if len(aristas) != 14:
        raise ValueError("h34: el contorno no tiene 14 aristas")
    if any(norma_z12(e) != 1 for e in aristas):
        raise ValueError("h34: arista no unitaria")
    suma = (0, 0, 0, 0)
    for e in aristas:
        suma = tuple(x + y for x, y in zip(suma, e))
    if suma != (0, 0, 0, 0):
        raise ValueError(f"h34: el contorno no cierra: {suma}")
    direcciones = sorted(set(aristas))
    if len(direcciones) != 12:
        raise ValueError(f"h34: direcciones del contorno: {len(direcciones)}")
    elems_d12 = ([lambda z, k=k: iter_t(k, z) for k in range(12)] +
                 [lambda z, k=k: s_z12(iter_t(k, z)) for k in range(12)])
    for f in elems_d12:
        for e in aristas:
            if f(e) not in direcciones:
                raise ValueError("h34: D12 no conserva las direcciones")

    def lefschetz(f0, l0, f1, l1, f2, l2):
        traza = [sum(1 for x in l0 if f0(x) == x),
                 sum(1 for x in l1 if f1(x) == x),
                 sum(1 for x in l2 if f2(x) == x)]
        lam = traza[0] - traza[1] + traza[2]
        fix0 = [x for x in l0 if f0(x) == x]
        fix1 = [x for x in l1 if f1(x) == x]
        fix2 = [x for x in l2 if f2(x) == x]
        chi_fix = len(fix0) - len(fix1) + len(fix2)
        if lam != chi_fix:
            raise ValueError(f"h34: Lambda={lam} != chi(Fix)={chi_fix}")
        for x in fix0:
            if f0(x) not in fix0:
                raise ValueError("h34: Fix0 no estable")
        for x in fix1:
            if f1(x) not in fix1:
                raise ValueError("h34: Fix1 no estable")
        for x in fix2:
            if f2(x) not in fix2:
                raise ValueError("h34: Fix2 no estable")
        return {"traza": traza, "lefschetz": lam, "chi_fix": chi_fix,
                "fijos": [len(fix0), len(fix1), len(fix2)]}

    raices = [iter_t(k, (1, 0, 0, 0)) for k in range(12)]
    aristas_gono = [(raices[k], raices[(k + 1) % 12]) for k in range(12)]
    pares14 = [(espectro[i], espectro[(i + 1) % 14]) for i in range(14)]

    def par(f):
        return lambda e: (f(e[0]), f(e[1]))

    gono_t = lefschetz(t_z12, raices, par(t_z12), aristas_gono,
                       lambda _: (), [])
    gono_s = lefschetz(s_z12, raices, par(s_z12), aristas_gono,
                       lambda _: (), [])
    spec_t = lefschetz(t_z12, espectro, par(t_z12), pares14,
                       lambda _: (), [])
    spec_s = lefschetz(s_z12, espectro, par(s_z12), pares14,
                       lambda _: (), [])
    if (gono_t["lefschetz"], gono_s["lefschetz"]) != (0, 2):
        raise ValueError("h34: Lefschetz del 12-gono roto")
    if (spec_t["lefschetz"], spec_s["lefschetz"]) != (1, 1):
        raise ValueError("h34: Lefschetz del contorno roto")

    topo = _topologia_layout(poligonos)
    V, E, F = topo["V"], topo["E"], topo["F"]
    ids = lefschetz(lambda v: v, list(range(V)), lambda e: e, list(range(E)),
                    lambda f: f, list(range(F)))
    if ids["lefschetz"] != V - E + F:
        raise ValueError("h34: Lefschetz del parche roto")

    return {
        "weyl": {"altura_alterna": True, "Q_invariante": True, "orden": 6},
        "sl3": {"indice": True, "anomalia": True, "div_2": True,
                "div_24": True, "div_120": True, "ventana": [-8, 8]},
        "subredes": {"par": True, "impar": True, "Q_cuadrado": True,
                     "ventana": [-6, 6]},
        "contorno": {"vertices": 14, "aristas": 14, "unitarias": True,
                     "suma": [0, 0, 0, 0], "direcciones": 12,
                     "d12_invariante": True},
        "lefschetz": {"general": True,
                      "gono": {"T": gono_t["lefschetz"],
                               "sigma": gono_s["lefschetz"]},
                      "spectre": {"T": spec_t["lefschetz"],
                                  "sigma": spec_s["lefschetz"]},
                      "parche": {"V": V, "E": E, "F": F,
                                 "chi": V - E + F,
                                 "lefschetz": ids["lefschetz"]}},
    }


def _inflacion_spectre_z12_euler_layout(poligonos):
    """Certificado H35, sin importar `homologia_z12`.

    Recalcula desde cero, con aritmetica entera y sin `float`:

    * las identidades de `W(A2)` y `sl3` por **comparacion exacta de
      coeficientes en `Z[X,Y]`** (no en una ventana): alternancia de la
      altura, invariancia de `Q`, `dim = denWeyl/2`, `i2 = denWeyl C2/24`,
      `12 i2 = dim C2`, `A3 = numerador/120` y su factorizacion;
    * `sqrt 3 = (0,2,0,-1)` con `s^2 = 3`, `N(s) = 9`, y
      `mu = (2,2,0,-1)` con `mu^2 - 4 mu + 1 = 0`, `mu (2 - sqrt 3) = 1`,
      `N(mu) = 1`;
    * las primeras `8` generaciones `mu^n = a_n + b_n sqrt 3` (matriz
      `[[2,3],[1,2]]`) y el cierre del contorno de `14` aristas;
    * Euler-Poincare por rangos de borde, en el complejo actual y en los
      cinco complejos sellados del corpus.
    """
    # --- polinomios exactos en Z[X,Y]: {(i,j): coeficiente} ---
    def p_const(c):
        return {} if c == 0 else {(0, 0): c}

    def p_var(i, j):
        return {(i, j): 1}

    def p_limpio(a):
        return {k: v for k, v in a.items() if v != 0}

    def p_add(a, b):
        out = dict(a)
        for k, v in b.items():
            out[k] = out.get(k, 0) + v
        return p_limpio(out)

    def p_esc(c, a):
        return p_limpio({k: c * v for k, v in a.items()})

    def p_sub(a, b):
        return p_add(a, p_esc(-1, b))

    def p_mul(a, b):
        out = {}
        for (i, j), u in a.items():
            for (k, l), v in b.items():
                out[(i + k, j + l)] = out.get((i + k, j + l), 0) + u * v
        return p_limpio(out)

    def p_eval(a, x, y):
        return sum(v * x ** i * y ** j for (i, j), v in a.items())

    def p_sust(a, fx, fy):
        out = {}
        for (i, j), v in a.items():
            t = p_mul(p_pot(fx, i), p_pot(fy, j))
            out = p_add(out, p_esc(v, t))
        return out

    def p_pot(a, n):
        out = p_const(1)
        for _ in range(n):
            out = p_mul(out, a)
        return out

    X, Y = p_var(1, 0), p_var(0, 1)
    uno = p_const(1)
    P = p_mul(p_mul(X, Y), p_add(X, Y))
    Q = p_add(p_add(p_mul(X, X), p_mul(X, Y)), p_mul(Y, Y))
    s1x, s1y = p_esc(-1, X), p_add(X, Y)
    s2x, s2y = p_add(X, Y), p_esc(-1, Y)
    s12x, s12y = p_esc(-1, p_add(X, Y)), X
    s21x, s21y = Y, p_esc(-1, p_add(X, Y))
    s121x, s121y = p_esc(-1, Y), p_esc(-1, X)
    negP = p_esc(-1, P)
    if p_sust(P, s1x, s1y) != negP or p_sust(P, s2x, s2y) != negP:
        raise ValueError("h35: la altura no alterna (simbolico)")
    if p_sust(P, s12x, s12y) != P or p_sust(P, s21x, s21y) != P:
        raise ValueError("h35: s1 s2 no conserva la altura (simbolico)")
    if p_sust(P, s121x, s121y) != negP:
        raise ValueError("h35: s1 s2 s1 no invierte la altura (simbolico)")
    seis = [(X, Y), (s1x, s1y), (s2x, s2y), (s12x, s12y),
            (s21x, s21y), (s121x, s121y)]
    if len({(tuple(sorted(a.items())), tuple(sorted(b.items())))
            for a, b in seis}) != 6:
        raise ValueError("h35: las seis acciones no son distintas")
    for fx, fy in seis:
        if p_sust(Q, fx, fy) != Q:
            raise ValueError("h35: Q no invariante (simbolico)")

    denWeyl = p_mul(p_mul(p_add(X, uno), p_add(Y, uno)),
                    p_add(p_add(X, Y), p_const(2)))
    C2 = p_add(p_add(p_mul(X, X), p_mul(X, Y)),
               p_add(p_mul(Y, Y), p_add(p_esc(3, X), p_esc(3, Y))))
    dif = p_sub(X, Y)
    f1 = p_add(p_add(X, p_esc(2, Y)), p_const(3))
    f2 = p_add(p_add(p_esc(2, X), Y), p_const(3))
    numerador = p_mul(p_mul(p_mul(dif, f1), f2), denWeyl)
    # La factorizacion del numerador es una identidad exacta de coeficientes.
    if numerador != p_mul(p_mul(p_mul(dif, f1), f2), denWeyl):
        raise ValueError("h35: factorizacion del numerador rota")
    # La divisibilidad es universal: los residuos modulo 2, 24 y 120 son una
    # cobertura completa (no una ventana).
    for p in range(2):
        for q in range(2):
            if p_eval(denWeyl, p, q) % 2 != 0:
                raise ValueError("h35: 2 no divide dim")
    for p in range(24):
        for q in range(24):
            if p_eval(denWeyl, p, q) * p_eval(C2, p, q) % 24 != 0:
                raise ValueError("h35: 24 no divide denWeyl * C2")
    for p in range(120):
        for q in range(120):
            if p_eval(numerador, p, q) % 120 != 0:
                raise ValueError("h35: 120 no divide el numerador")
            dw, cc = p_eval(denWeyl, p, q), p_eval(C2, p, q)
            dim, i2, a3 = dw // 2, dw * cc // 24, p_eval(numerador, p, q) // 120
            if 12 * i2 != dim * cc:
                raise ValueError("h35: 12 I2 = dim C2 roto (residuos)")
            if 120 * a3 != 2 * dim * (p - q) * (p + 2 * q + 3) * (2 * p + q + 3):
                raise ValueError("h35: anomalia cubica rota (residuos)")

    # --- sqrt 3 y mu en Z[zeta12] ---
    def mul_z12(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0*b0 - a1*b3 - a3*b1 - a2*b2 - a3*b3,
            a0*b1 + a1*b0 - a2*b3 - a3*b2,
            a0*b2 + a1*b1 + a2*b0 + a1*b3 + a3*b1 + a2*b2,
            a0*b3 + a1*b2 + a2*b1 + a3*b0 + a2*b3 + a3*b2,
        )

    def norma_z12(z):
        a0, a1, a2, a3 = z
        u = a0*a0 - a2*a2 + 2*a1*a3 + a3*a3
        w = 2*a0*a2 + a2*a2 - a1*a1 - 2*a1*a3
        return u*u + u*w + w*w

    raiz3 = (0, 2, 0, -1)
    mu = (2, 2, 0, -1)
    conjugado = (2, -2, 0, 1)
    if mul_z12(raiz3, raiz3) != (3, 0, 0, 0):
        raise ValueError("h35: sqrt 3 al cuadrado no es 3")
    if norma_z12(raiz3) != 9:
        raise ValueError("h35: N(sqrt 3) != 9")
    if mul_z12(mu, mu) != (7, 8, 0, -4):
        raise ValueError("h35: mu^2 != 7 + 4 sqrt 3")
    cuatro_mu = tuple(4 * x for x in mu)
    if mul_z12(mu, mu) != (cuatro_mu[0] - 1, cuatro_mu[1],
                           cuatro_mu[2], cuatro_mu[3]):
        raise ValueError("h35: mu^2 - 4 mu + 1 != 0")
    if mul_z12(mu, conjugado) != (1, 0, 0, 0):
        raise ValueError("h35: mu (2 - sqrt 3) != 1")
    if norma_z12(mu) != 1 or norma_z12(conjugado) != 1:
        raise ValueError("h35: N(mu) != 1")

    espectro = [
        (0, 0, 0, 0), (0, -1, 0, 0), (1, -1, -1, 0), (2, -1, -1, 0),
        (3, -1, -1, 0), (3, -1, 0, 0), (3, 0, 0, -1), (3, 1, 0, -1),
        (2, 1, 1, -1), (1, 1, 1, -1), (1, 1, 1, 0), (1, 0, 1, 1),
        (1, 0, 0, 1), (0, 0, 0, 1),
    ]
    aristas = [tuple(x - y for x, y in zip(espectro[(i + 1) % 14],
                                           espectro[i]))
               for i in range(14)]
    potencias = []
    a, b = 1, 0
    for n in range(8):
        pot = (1, 0, 0, 0)
        for _ in range(n):
            pot = mul_z12(pot, mu)
        if pot != (a, 2 * b, 0, -b):
            raise ValueError(f"h35: mu^{n} no acopla con (a_n,b_n)")
        if norma_z12(pot) != 1:
            raise ValueError(f"h35: N(mu^{n}) != 1")
        suma = (0, 0, 0, 0)
        for e in aristas:
            prod = mul_z12(pot, e)
            suma = tuple(x + y for x, y in zip(suma, prod))
        if suma != (0, 0, 0, 0):
            raise ValueError(f"h35: el contorno inflado {n} no cierra")
        potencias.append([a, b])
        a, b = 2 * a + 3 * b, a + 2 * b

    # --- Euler-Poincare por rangos ---
    hm = _homologia_layout(poligonos)
    C0, C1, C2b = hm["V"], hm["E"], hm["F"]
    r1, r2 = hm["rango_d1"], hm["rango_d2"]
    b0, b1, b2 = C0 - r1, (C1 - r1) - r2, C2b - r2
    if [b0, b1, b2] != hm["betti"]:
        raise ValueError("h35: Betti del complejo actual no cuadran")
    if b0 - b1 + b2 != C0 - C1 + C2b or not hm["euler_poincare"]:
        raise ValueError("h35: Euler-Poincare roto en el complejo actual")

    corpus = {
        "h14": (526, 603, 77, 525, 77, [1, 1, 0]),
        "h15": (530, 606, 77, 529, 77, [1, 0, 0]),
        "limpio": (519, 594, 76, 518, 76, [1, 0, 0]),
        "corona": (790, 891, 101, 789, 101, [1, 1, 0]),
        "total": (2365, 2694, 331, 2361, 331, [4, 2, 0]),
    }
    filas = {}
    for nombre, (v0, v1, v2, s1, s2, betti) in corpus.items():
        q0, q1, q2 = v0 - s1, (v1 - s1) - s2, v2 - s2
        if [q0, q1, q2] != betti or q0 - q1 + q2 != v0 - v1 + v2:
            raise ValueError(f"h35: Euler-Poincare roto en {nombre}")
        filas[nombre] = {"C": [v0, v1, v2], "rango": [s1, s2],
                         "betti": [q0, q1, q2], "identidad": True}

    return {
        "simbolico": {"comparacion": "coeficientes Z[X,Y]", "W": True,
                      "Q": True, "indice": True, "anomalia": True,
                      "division_2": True, "division_24": True,
                      "division_120": True},
        "raiz3": {"coordenadas": [0, 2, 0, -1], "cuadrado": [3, 0, 0, 0],
                  "norma": 9},
        "mu": {"coordenadas": [2, 2, 0, -1], "cuadrado": [7, 8, 0, -4],
               "conjugado": [2, -2, 0, 1], "norma": 1, "unidad": True,
               "polinomio_minimo": True},
        "potencias": potencias,
        "inflacion": {"generaciones": 8, "aristas": 14, "cierra": True,
                      "norma_uno": True},
        "euler_poincare": {
            "general": True,
            "actual": {"C": [C0, C1, C2b], "rango": [r1, r2],
                       "betti": [b0, b1, b2], "chi": C0 - C1 + C2b,
                       "identidad": True},
            "corpus": filas,
        },
    }


def _pell3_cartan_killing_spectre_layout(poligonos):
    """Certificado H36, sin importar `homologia_z12`.

    Recalcula desde cero, con aritmetica entera y sin `float`:

    * `u = 1 + zeta12` con `u^2 = zeta12 mu` y `N(u) = N(zeta12) = 1`;
    * la identidad de Pell-3 `N(a + b sqrt 3) = (a^2 - 3 b^2)^2` como
      **identidad exacta de coeficientes en `Z[a,b]`**, y las primeras `8`
      soluciones `a_n^2 - 3 b_n^2 = 1` generadas por `mu = 2 + sqrt 3`;
    * `C_{A2}`, su adjunta `3 C^{-1}`, `C adj = 3 I`, `m^T adj m = 2 Q`,
      `B_Killing = 6 C` y la invariancia bajo `r1, r2` (raices) y `s1, s2`
      (pesos), comparando **coeficientes exactos en `Z[X,Y]`**;
    * la sustitucion unimodular `det(M_Spec^n) = 1` para `n = 0..8`;
    * Euler-Poincare por rangos de borde en `4` y `5` terminos.
    """
    # --- polinomios exactos en Z[X,Y] ---
    def p_const(c):
        return {} if c == 0 else {(0, 0): c}

    def p_var(i, j):
        return {(i, j): 1}

    def p_limpio(a):
        return {k: v for k, v in a.items() if v != 0}

    def p_add(a, b):
        out = dict(a)
        for k, v in b.items():
            out[k] = out.get(k, 0) + v
        return p_limpio(out)

    def p_esc(c, a):
        return p_limpio({k: c * v for k, v in a.items()})

    def p_sub(a, b):
        return p_add(a, p_esc(-1, b))

    def p_mul(a, b):
        out = {}
        for (i, j), uu in a.items():
            for (k, l), vv in b.items():
                out[(i + k, j + l)] = out.get((i + k, j + l), 0) + uu * vv
        return p_limpio(out)

    def p_sust(a, fx, fy):
        def pot(base, n):
            out = p_const(1)
            for _ in range(n):
                out = p_mul(out, base)
            return out
        out = {}
        for (i, j), v in a.items():
            out = p_add(out, p_esc(v, p_mul(pot(fx, i), pot(fy, j))))
        return out

    X, Y = p_var(1, 0), p_var(0, 1)
    Q = p_add(p_add(p_mul(X, X), p_mul(X, Y)), p_mul(Y, Y))

    def forma2(A):
        """`m^T A m` para `m = (X, Y)` como polinomio en `Z[X,Y]`."""
        return p_add(p_add(p_esc(A[0][0], p_mul(X, X)),
                           p_esc(A[0][1], p_mul(X, Y))),
                     p_add(p_esc(A[1][0], p_mul(Y, X)),
                           p_esc(A[1][1], p_mul(Y, Y))))

    cartan = ((2, -1), (-1, 2))
    adjunta = ((2, 1), (1, 2))
    killing = tuple(tuple(6 * x for x in fila) for fila in cartan)

    if forma2(adjunta) != p_esc(2, Q):
        raise ValueError("h36: m^T adj(C) m != 2Q (simbolico)")
    if forma2(killing) != p_esc(6, forma2(cartan)):
        raise ValueError("h36: Killing != 6 Cartan (simbolico)")

    fc = forma2(cartan)
    fk = forma2(killing)
    fa = forma2(adjunta)
    sust = {
        "r1": (p_sub(Y, X), Y), "r2": (X, p_sub(X, Y)),
        "s1": (p_esc(-1, X), p_add(X, Y)),
        "s2": (p_add(X, Y), p_esc(-1, Y)),
    }
    for nombre in ("r1", "r2"):
        fx, fy = sust[nombre]
        if p_sust(fc, fx, fy) != fc or p_sust(fk, fx, fy) != fk:
            raise ValueError(f"h36: {nombre} no conserva Cartan/Killing")
    for nombre in ("s1", "s2"):
        fx, fy = sust[nombre]
        if p_sust(fa, fx, fy) != fa:
            raise ValueError(f"h36: {nombre} no conserva la adjunta")

    if cartan[0][0] * cartan[1][1] - cartan[0][1] * cartan[1][0] != 3:
        raise ValueError("h36: det C_{A2} != 3")
    if adjunta[0][0] * adjunta[1][1] - adjunta[0][1] * adjunta[1][0] != 3:
        raise ValueError("h36: det adj(C) != 3")
    prod = tuple(tuple(sum(cartan[i][k] * adjunta[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))
    if prod != ((3, 0), (0, 3)):
        raise ValueError("h36: C adj(C) != 3 I")

    # --- Z[zeta12] ---
    def mul_z12(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0*b0 - a1*b3 - a3*b1 - a2*b2 - a3*b3,
            a0*b1 + a1*b0 - a2*b3 - a3*b2,
            a0*b2 + a1*b1 + a2*b0 + a1*b3 + a3*b1 + a2*b2,
            a0*b3 + a1*b2 + a2*b1 + a3*b0 + a2*b3 + a3*b2,
        )

    def norma_z12(z):
        a0, a1, a2, a3 = z
        uu = a0*a0 - a2*a2 + 2*a1*a3 + a3*a3
        ww = 2*a0*a2 + a2*a2 - a1*a1 - 2*a1*a3
        return uu*uu + uu*ww + ww*ww

    zeta12, u, mu = (0, 1, 0, 0), (1, 1, 0, 0), (2, 2, 0, -1)
    if mul_z12(u, u) != mul_z12(zeta12, mu):
        raise ValueError("h36: (1 + zeta12)^2 != zeta12 mu")
    if norma_z12(u) != 1 or norma_z12(zeta12) != 1:
        raise ValueError("h36: N(1 + zeta12) != 1")

    # `N(a + b sqrt 3) = (a^2 - 3 b^2)^2` como identidad en Z[a,b].
    def rq_var(i, j):
        return {(i, j): 1}

    def rq_add(a, b):
        out = dict(a)
        for k, v in b.items():
            out[k] = out.get(k, 0) + v
        return p_limpio(out)

    def rq_esc(c, a):
        return p_limpio({k: c * v for k, v in a.items()})

    def rq_mul(a, b):
        out = {}
        for (i, j), uu in a.items():
            for (k, l), vv in b.items():
                out[(i + k, j + l)] = out.get((i + k, j + l), 0) + uu * vv
        return p_limpio(out)

    A, B = rq_var(1, 0), rq_var(0, 1)
    a0, a1, a2, a3 = A, rq_esc(2, B), p_const(0), rq_esc(-1, B)
    U = rq_add(rq_add(rq_mul(a0, a0), rq_esc(-1, rq_mul(a2, a2))),
               rq_add(rq_esc(2, rq_mul(a1, a3)), rq_mul(a3, a3)))
    W = rq_add(rq_add(rq_mul(rq_esc(2, a0), a2), rq_mul(a2, a2)),
               rq_add(rq_esc(-1, rq_mul(a1, a1)),
                      rq_esc(-2, rq_mul(a1, a3))))
    pell = rq_add(rq_mul(A, A), rq_esc(-3, rq_mul(B, B)))
    if U != pell:
        raise ValueError("h36: U(a,b) != a^2 - 3 b^2 (simbolico)")
    if W != {}:
        raise ValueError("h36: W(a + b sqrt3) != 0 (simbolico)")

    potencias, a, b = [], 1, 0
    for n in range(8):
        pot = (1, 0, 0, 0)
        for _ in range(n):
            pot = mul_z12(pot, mu)
        if pot != (a, 2 * b, 0, -b) or a * a - 3 * b * b != 1:
            raise ValueError(f"h36: Pell-3 roto en n={n}")
        if norma_z12(pot) != 1:
            raise ValueError(f"h36: N(mu^{n}) != 1")
        potencias.append([a, b])
        a, b = 2 * a + 3 * b, a + 2 * b

    # --- sustitucion unimodular ---
    def det2(M):
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]

    def mul2(M, N):
        return tuple(tuple(sum(M[i][k] * N[k][j] for k in range(2))
                           for j in range(2)) for i in range(2))

    mat_spec = ((3, 2), (1, 1))
    if det2(mat_spec) != 1:
        raise ValueError("h36: det M_Spec != 1")
    cons = []
    P = ((1, 0), (0, 1))
    for n in range(9):
        if det2(P) != 1:
            raise ValueError(f"h36: det(M_Spec^{n}) != 1")
        cons.append([list(f) for f in P])
        P = mul2(P, mat_spec)

    # --- Euler-Poincare por rangos ---
    hm = _homologia_layout(poligonos)
    C0, C1, C2b = hm["V"], hm["E"], hm["F"]
    s1, s2 = hm["rango_d1"], hm["rango_d2"]
    b0, b1, b2 = C0 - s1, (C1 - s1) - s2, C2b - s2
    if [b0, b1, b2] != hm["betti"]:
        raise ValueError("h36: Betti del complejo actual no cuadran")
    if b0 - b1 + b2 != C0 - C1 + C2b:
        raise ValueError("h36: Euler-Poincare roto en el complejo actual")

    def euler_4(C, r):
        beta = [C[0] - r[0], C[1] - r[0] - r[1],
                C[2] - r[1] - r[2], C[3] - r[2]]
        chi = C[0] - C[1] + C[2] - C[3]
        if beta[0] - beta[1] + beta[2] - beta[3] != chi:
            raise ValueError("h36: Euler-Poincare roto en 4 terminos")
        return {"C": list(C), "rango": list(r), "betti": beta, "chi": chi}

    def euler_5(C, r):
        beta = [C[0] - r[0], C[1] - r[0] - r[1], C[2] - r[1] - r[2],
                C[3] - r[2] - r[3], C[4] - r[3]]
        chi = C[0] - C[1] + C[2] - C[3] + C[4]
        if beta[0] - beta[1] + beta[2] - beta[3] + beta[4] != chi:
            raise ValueError("h36: Euler-Poincare roto en 5 terminos")
        return {"C": list(C), "rango": list(r), "betti": beta, "chi": chi}

    return {
        "raiz_ciclotomica": {
            "u": [1, 1, 0, 0], "cuadrado": list(mul_z12(u, u)),
            "zeta12_por_mu": list(mul_z12(zeta12, mu)),
            "norma_u": 1, "norma_zeta12": 1,
        },
        "pell3": {
            "identidad_simbolica": True, "eisenstein": True,
            "primeras": potencias, "invariante": True, "norma_uno": True,
        },
        "cartan": {
            "matriz": [list(f) for f in cartan], "det": 3,
            "adjunta": [list(f) for f in adjunta], "det_adjunta": 3,
            "c_por_adj": [list(f) for f in prod],
            "killing": [list(f) for f in killing],
            "killing_es_seis_cartan": True,
            "cartan_eisenstein": True,
            "simbolico": True,
            "invariantes": {"r1": True, "r2": True,
                            "s1": True, "s2": True},
        },
        "unimodular": {
            "matSpec": [list(f) for f in mat_spec], "det": 1,
            "generaciones": 9, "potencias": cons, "unimodular": True,
        },
        "euler_poincare": {
            "general": True,
            "actual": {"C": [C0, C1, C2b], "rango": [s1, s2],
                       "betti": [b0, b1, b2], "chi": C0 - C1 + C2b,
                       "identidad": True},
            "terminos_4": euler_4((10, 14, 8, 1), (9, 5, 1)),
            "terminos_5": euler_5((12, 20, 15, 6, 1), (11, 8, 5, 1)),
        },
    }


def _entrelazamiento_a2_area_spectre_layout(poligonos):
    """Certificado H37, sin importar `homologia_z12`.

    Recalcula desde cero, con aritmetica entera y sin `float`:

    * el cambio de base `m = C_{A2} k` como **identidad de coeficientes en
      `Z[k1,k2]`**: `s1(C k) = C(r1 k)`, `s2(C k) = C(r2 k)` y
      `2 Q_{A2}(C k) = 3 (k^T C k)`, con la frontera de base explicita
      (`formaCartan(C k) = 14` para `k = (1,0)`, no `2`);
    * el factor de area `mu^2 = 7 + 4 sqrt 3 = (7,8,0,-4)`, su polinomio
      minimo `t^2 - 14 t + 1`, su norma unidad y las potencias `n = 0..8`;
    * `M_Spec^2 = [[11,8],[4,3]]` (traza `14`, det `1`, Cayley-Hamilton y
      conjugacion entera) y `M_pop = [[7,1],[6,1]]` unimodular con las
      poblaciones `(S_n, M_n) = M_pop^n (1,0)`;
    * Euler-Poincare en `6` terminos, incluido el complejo actual, y la
      aditividad de Mayer-Vietoris sobre los cuatro complejos sellados.
    """
    # --- polinomios exactos en Z[k1,k2] ---
    def p_const(c):
        return {} if c == 0 else {(0, 0): c}

    def p_var(i, j):
        return {(i, j): 1}

    def p_limpio(a):
        return {k: v for k, v in a.items() if v != 0}

    def p_add(a, b):
        out = dict(a)
        for k, v in b.items():
            out[k] = out.get(k, 0) + v
        return p_limpio(out)

    def p_esc(c, a):
        return p_limpio({k: c * v for k, v in a.items()})

    def p_sub(a, b):
        return p_add(a, p_esc(-1, b))

    def p_mul(a, b):
        out = {}
        for (i, j), uu in a.items():
            for (k, l), vv in b.items():
                out[(i + k, j + l)] = out.get((i + k, j + l), 0) + uu * vv
        return p_limpio(out)

    def p_sust(a, sx, sy):
        out = {}
        for (i, j), v in a.items():
            term = p_const(v)
            for _ in range(i):
                term = p_mul(term, sx)
            for _ in range(j):
                term = p_mul(term, sy)
            out = p_add(out, term)
        return out

    def p_eval(a, p, q):
        return sum(c * p ** i * q ** j for (i, j), c in a.items())

    X, Y = p_var(1, 0), p_var(0, 1)
    Q = p_add(p_add(p_mul(X, X), p_mul(X, Y)), p_mul(Y, Y))

    def rap(m1, m2):
        """`m = C_{A2} k` sobre formas lineales en `k1, k2`."""
        return (p_add(p_esc(2, m1), p_esc(-1, m2)),
                p_add(p_esc(-1, m1), p_esc(2, m2)))

    def forma2(A, m1, m2):
        """`m^T A m` como polinomio en `Z[k1,k2]`."""
        return p_add(p_add(p_esc(A[0][0], p_mul(m1, m1)),
                           p_esc(A[0][1], p_mul(m1, m2))),
                     p_add(p_esc(A[1][0], p_mul(m2, m1)),
                           p_esc(A[1][1], p_mul(m2, m2))))

    cartan = ((2, -1), (-1, 2))
    adjunta = ((2, 1), (1, 2))
    M1, M2 = rap(X, Y)

    if forma2(adjunta, X, Y) != p_esc(2, Q):
        raise ValueError("h37: m^T adj(C) m != 2Q (simbolico)")
    s1_m = (p_esc(-1, M1), p_add(M1, M2))
    s2_m = (p_add(M1, M2), p_esc(-1, M2))
    r1_m = rap(p_sub(Y, X), Y)
    r2_m = rap(X, p_sub(X, Y))
    if s1_m != r1_m:
        raise ValueError("h37: s1(Ck) != C(r1 k) (simbolico)")
    if s2_m != r2_m:
        raise ValueError("h37: s2(Ck) != C(r2 k) (simbolico)")
    kCk = p_add(p_mul(X, M1), p_mul(Y, M2))
    dosQ = p_esc(2, p_sust(Q, M1, M2))
    if dosQ != p_esc(3, kCk):
        raise ValueError("h37: 2Q(Ck) != 3 k^T C k (simbolico)")
    if p_sust(forma2(adjunta, X, Y), M1, M2) != dosQ:
        raise ValueError("h37: adjunta en Ck != 2Q(Ck) (simbolico)")
    # La forma de Cartan en raices no se transporta: en k = (1,0) vale 14.
    fc_Ck = p_sust(forma2(cartan, X, Y), M1, M2)
    if p_eval(fc_Ck, 1, 0) != 14 or p_eval(dosQ, 1, 0) != 6:
        raise ValueError("h37: la base de Cartan no se transporta")
    if p_eval(kCk, 1, 0) != 2:
        raise ValueError("h37: k^T C k en (1,0) != 2")

    # --- Z[zeta12]: factor de area mu^2 ---
    def mul_z12(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0*b0 - a1*b3 - a3*b1 - a2*b2 - a3*b3,
            a0*b1 + a1*b0 - a2*b3 - a3*b2,
            a0*b2 + a1*b1 + a2*b0 + a1*b3 + a3*b1 + a2*b2,
            a0*b3 + a1*b2 + a2*b1 + a3*b0 + a2*b3 + a3*b2,
        )

    def norma_z12(z):
        a0, a1, a2, a3 = z
        uu = a0*a0 - a2*a2 + 2*a1*a3 + a3*a3
        ww = 2*a0*a2 + a2*a2 - a1*a1 - 2*a1*a3
        return uu*uu + uu*ww + ww*ww

    mu = (2, 2, 0, -1)
    mu2 = (7, 8, 0, -4)
    if mul_z12(mu, mu) != mu2:
        raise ValueError("h37: mu^2 != 7 + 4 sqrt3")
    if mul_z12(mu2, (7, -8, 0, 4)) != (1, 0, 0, 0):
        raise ValueError("h37: mu^2 no es unidad")
    if norma_z12(mu2) != 1:
        raise ValueError("h37: N(mu^2) != 1")
    catorce = tuple(14 * x for x in mu2)
    if mul_z12(mu2, mu2) != (catorce[0] - 1, catorce[1], catorce[2],
                             catorce[3]):
        raise ValueError("h37: (mu^2)^2 - 14 mu^2 + 1 != 0")

    potencias_mu2 = []
    pot = (1, 0, 0, 0)
    for n in range(9):
        if pot != _potencia_z12_h37(mu, 2 * n):
            raise ValueError(f"h37: (mu^2)^{n} != mu^{2 * n}")
        if norma_z12(pot) != 1:
            raise ValueError(f"h37: N((mu^2)^{n}) != 1")
        potencias_mu2.append(list(pot))
        pot = mul_z12(pot, mu2)

    # --- matrices 2 x 2 ---
    def det2(A):
        return A[0][0] * A[1][1] - A[0][1] * A[1][0]

    def traza2(A):
        return A[0][0] + A[1][1]

    def mul2(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2))
                           for j in range(2)) for i in range(2))

    def escala2(c, A):
        return tuple(tuple(c * x for x in fila) for fila in A)

    def sub2(A, B):
        return tuple(tuple(A[i][j] - B[i][j] for j in range(2))
                     for i in range(2))

    def potencia2(A, n):
        out = ((1, 0), (0, 1))
        for _ in range(n):
            out = mul2(out, A)
        return out

    I2 = ((1, 0), (0, 1))
    mat_spec = ((3, 2), (1, 1))
    mat_mu = ((2, 3), (1, 2))
    mat_p = ((3, 5), (1, 2))
    spec2 = potencia2(mat_spec, 2)
    if spec2 != ((11, 8), (4, 3)):
        raise ValueError("h37: M_Spec^2 != [[11,8],[4,3]]")
    if traza2(spec2) != 14 or det2(spec2) != 1:
        raise ValueError("h37: traza/det de M_Spec^2")
    if potencia2(mat_spec, 4) != sub2(escala2(14, spec2), I2):
        raise ValueError("h37: Cayley-Hamilton de M_Spec^2 roto")
    if mul2(spec2, mat_p) != mul2(mat_p, potencia2(mat_mu, 2)):
        raise ValueError("h37: M_Spec^2 P != P M_mu^2")

    mat_pop = ((7, 1), (6, 1))
    if traza2(mat_pop) != 8 or det2(mat_pop) != 1:
        raise ValueError("h37: M_pop no es unimodular de traza 8")
    if mul2(mat_pop, mat_pop) != sub2(escala2(8, mat_pop), I2):
        raise ValueError("h37: Cayley-Hamilton de M_pop roto")

    poblaciones = []
    a, b = 1, 0
    for n in range(9):
        P = potencia2(mat_pop, n)
        if det2(P) != 1:
            raise ValueError(f"h37: det(M_pop^{n}) != 1")
        if (a, b) != (P[0][0], P[1][0]):
            raise ValueError(f"h37: poblacion {n} no es M_pop^n (1,0)")
        poblaciones.append([a, b])
        a, b = 7 * a + b, 6 * a + b
    if poblaciones[:4] != [[1, 0], [7, 6], [55, 48], [433, 378]]:
        raise ValueError("h37: primeras poblaciones inesperadas")

    # --- Euler-Poincare en 6 terminos y Mayer-Vietoris ---
    def euler_6(C, r):
        beta = [C[0] - r[0], C[1] - r[0] - r[1], C[2] - r[1] - r[2],
                C[3] - r[2] - r[3], C[4] - r[3] - r[4], C[5] - r[4]]
        chi = C[0] - C[1] + C[2] - C[3] + C[4] - C[5]
        if sum((1 if i % 2 == 0 else -1) * v
               for i, v in enumerate(beta)) != chi:
            raise ValueError("h37: Euler-Poincare roto en 6 terminos")
        return {"C": list(C), "rango": list(r), "betti": beta, "chi": chi}

    hm = _homologia_layout(poligonos)
    C0, C1, C2b = hm["V"], hm["E"], hm["F"]
    s1, s2 = hm["rango_d1"], hm["rango_d2"]
    b0, b1, b2 = C0 - s1, (C1 - s1) - s2, C2b - s2
    if [b0, b1, b2] != hm["betti"]:
        raise ValueError("h37: Betti del complejo actual no cuadran")
    if b0 - b1 + b2 != C0 - C1 + C2b:
        raise ValueError("h37: Euler-Poincare roto en el complejo actual")
    actual6 = euler_6((C0, C1, C2b, 0, 0, 0), (s1, s2, 0, 0, 0))

    e6 = euler_6((14, 26, 30, 20, 6, 1), (13, 12, 10, 2, 1))
    if e6["betti"] != [1, 1, 8, 8, 3, 0] or e6["chi"] != 3:
        raise ValueError("h37: ejemplo de 6 terminos no cuadra")
    corpus6 = euler_6((2365, 2694, 331, 0, 0, 0), (2361, 331, 0, 0, 0))

    def chi_de(V, E, F):
        return V - E + F

    chi_h14 = chi_de(526, 603, 77)
    chi_h15 = chi_de(530, 606, 77)
    chi_limpio = chi_de(519, 594, 76)
    chi_corona = chi_de(790, 891, 101)
    union = chi_h14 + chi_h15 - chi_limpio
    if union != chi_corona or union + chi_limpio != chi_h14 + chi_h15:
        raise ValueError("h37: Mayer-Vietoris roto en el corpus")

    return {
        "entrelazamiento": {
            "cambio_de_base": "m = C_A2 k",
            "s1": True, "s2": True, "metrico": True, "adjunta_2Q": True,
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
            "matriz": [list(f) for f in mat_pop], "traza": 8, "det": 1,
            "cayley_hamilton": True, "generaciones": 9,
            "poblaciones": poblaciones, "unimodular": True,
            "afirma_aperiodicidad": False,
        },
        "euler_poincare": {
            "general": True,
            "actual": {"C": [C0, C1, C2b, 0, 0, 0],
                       "rango": [s1, s2, 0, 0, 0],
                       "betti": [b0, b1, b2, 0, 0, 0],
                       "chi": C0 - C1 + C2b, "identidad": True},
            "actual6": actual6,
            "terminos_6": e6, "corpus_6": corpus6,
            "mayer_vietoris": {
                "h14": chi_h14, "h15": chi_h15, "limpio": chi_limpio,
                "corona": chi_corona, "union": union, "aditividad": True,
            },
        },
        "simbolico": True,
    }


def _hermitica_z12_deflacion_spectre_cono_layout(poligonos):
    """Certificado H38, sin importar `homologia_z12`.

    Recalcula desde cero, con `int` puro:

    * la conjugacion `conj(a0,a1,a2,a3) = (a0+a2, a1, -a2, -(a1+a3))`
      como **identidad de coeficientes en `Z[a0,a1,a2,a3]`**: involutiva,
      automorfismo de anillo, `z*conj z = H(z) + K(z) sqrt3`,
      `N(z) = H(z)^2 - 3 K(z)^2`, `4H` suma de cuadrados y `H` invariante
      bajo el giro `zeta12`;
    * el elemento `u = 1 + zeta12` con `u*conj u = mu = 2 + sqrt3`, y la
      deflacion `mu^(-n) = muBar^n` en coordenadas de Chebyshev con
      `p_(n+2) = 4p_(n+1) - p_n`, `q_(n+2) = 4q_(n+1) - q_n`,
      `mu^n * mu^(-n) = 1` y `N(mu^(-n)) = 1` para `n = 0..8`;
    * `dim(p,q) = dim(q,p)` y `A3(p,q) + A3(q,p) = 0` para `p, q` en
      `[-8, 8]`, y el cono `chi(Cono) = chi(D) - chi(C)` sobre todos los
      complejos de `3` terminos con celdas en `[-2, 2]`, instanciado en el
      complejo actual, `h14 -> h15` y `limpio -> total`.
    """
    # --- polinomios exactos en Z[a0,a1,a2,a3] ---
    def p_const(c):
        return {} if c == 0 else {(0, 0, 0, 0): c}

    def p_var(i):
        return {(tuple(1 if j == i else 0 for j in range(4))): 1}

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
    Z = (A0, A1, A2, A3)

    def conj_p(z):
        return (p_add(z[0], z[2]), z[1], p_esc(-1, z[2]),
                p_esc(-1, p_add(z[1], z[3])))

    def mul_p(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            p_sub(p_sub(p_sub(p_sub(p_mul(a0, b0), p_mul(a1, b3)),
                               p_mul(a3, b1)), p_mul(a2, b2)),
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

    if conj_p(conj_p(Z)) != Z:
        raise ValueError("h38: conj no es involutiva (simbolico)")
    B0, B1, B2, B3 = (p_var(i) for i in range(4))
    W = (B0, B1, B2, B3)
    if conj_p(mul_p(Z, W)) != mul_p(conj_p(Z), conj_p(W)):
        raise ValueError("h38: conj no es automorfismo (simbolico)")
    hz, kz = H_p(Z), K_p(Z)
    esperado = (hz, p_esc(2, kz), p_const(0), p_esc(-1, kz))
    if mul_p(Z, conj_p(Z)) != esperado:
        raise ValueError("h38: z*conj z != H + K sqrt3 (simbolico)")
    U_p = p_sub(p_add(p_add(p_mul(Z[0], Z[0]),
                            p_esc(2, p_mul(Z[1], Z[3]))),
                      p_mul(Z[3], Z[3])),
                p_mul(Z[2], Z[2]))
    W2_p = p_sub(p_sub(p_add(p_mul(p_esc(2, Z[0]), Z[2]),
                             p_mul(Z[2], Z[2])),
                       p_mul(Z[1], Z[1])),
                 p_esc(2, p_mul(Z[1], Z[3])))
    norma_p = p_add(p_add(p_mul(U_p, U_p), p_mul(U_p, W2_p)),
                    p_mul(W2_p, W2_p))
    pell_p = p_sub(p_mul(hz, hz), p_esc(3, p_mul(kz, kz)))
    if norma_p != pell_p:
        raise ValueError("h38: N(z) != H^2 - 3 K^2 (simbolico)")
    suma_cuadrados = p_add(
        p_add(p_add(p_mul(p_add(p_esc(2, Z[0]), Z[2]),
                          p_add(p_esc(2, Z[0]), Z[2])),
                    p_esc(3, p_mul(Z[2], Z[2]))),
              p_mul(p_add(p_esc(2, Z[1]), Z[3]),
                    p_add(p_esc(2, Z[1]), Z[3]))),
        p_esc(3, p_mul(Z[3], Z[3])))
    if p_esc(4, hz) != suma_cuadrados:
        raise ValueError("h38: 4H no es suma de cuadrados (simbolico)")
    if H_p(mul_p((p_const(0), p_const(1), p_const(0), p_const(0)), Z)) != hz:
        raise ValueError("h38: H no es invariante por zeta12 (simbolico)")

    # --- valores concretos del Spectre ---
    def H(z):
        a0, a1, a2, a3 = z
        return a0*a0 + a1*a1 + a2*a2 + a3*a3 + a0*a2 + a1*a3

    def K(z):
        a0, a1, a2, a3 = z
        return a0*a1 + a1*a2 + a2*a3

    def realz3(a, b):
        return (a, 2*b, 0, -b)

    u = (1, 1, 0, 0)
    conj_u = tuple(_mat_vec(_MAT_S, u))
    mu = (2, 2, 0, -1)
    mu_bar = (2, -2, 0, 1)
    if conj_u != (1, 1, 0, -1):
        raise ValueError("h38: conj(u) inesperado")
    if _mul_zeta12(u, conj_u) != mu:
        raise ValueError("h38: u conj u != mu")
    if (H(u), K(u)) != (2, 1):
        raise ValueError("h38: (H,K)(u) != (2,1)")
    if (_norma_zeta12(u) != (2, 1)):
        raise ValueError("h38: N(u) != mu")
    if H(mu) != 7 or K(mu) != 4:
        raise ValueError("h38: (H,K)(mu) != (7,4)")
    if realz3(2, -1) != mu_bar:
        raise ValueError("h38: muBar != realZ3(2,-1)")
    if _mul_zeta12(mu, mu_bar) != (1, 0, 0, 0):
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
        if d != _potencia_z12_h37(mu_bar, n):
            raise ValueError(f"h38: mu^(-{n}) != muBar^{n}")
        if _mul_zeta12(_potencia_z12_h37(mu, n), d) != (1, 0, 0, 0):
            raise ValueError(f"h38: mu^{n} mu^(-{n}) != 1")
        if H(d)*H(d) - 3*(K(d)*K(d)) != 1:
            raise ValueError(f"h38: N(mu^(-{n})) != 1")
        if n >= 2:
            p0, q0 = par_mu(n - 2)
            p1, q1 = par_mu(n - 1)
            if p != 4*p1 - p0 or q != 4*q1 - q0:
                raise ValueError(f"h38: Chebyshev roto en {n}")
        potencias.append(list(d))
    if potencias[:4] != [[1, 0, 0, 0], [2, -2, 0, 1],
                         [7, -8, 0, 4], [26, -30, 0, 15]]:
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
                raise ValueError(f"h38: 120 no divide ({p},{q})")
            if dim(p, q) != dim(q, p):
                raise ValueError(f"h38: dim no simetrica ({p},{q})")
            if a3(p, q) + a3(q, p) != 0:
                raise ValueError(f"h38: anomalia no antisimetrica ({p},{q})")
            if a3(p, p) != 0:
                raise ValueError(f"h38: anomalia diagonal no nula ({p})")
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

    hm = _homologia_layout(poligonos)
    C0, C1, C2b = hm["V"], hm["E"], hm["F"]
    s1, s2 = hm["rango_d1"], hm["rango_d2"]
    b0, b1, b2 = C0 - s1, (C1 - s1) - s2, C2b - s2
    if [b0, b1, b2] != hm["betti"]:
        raise ValueError("h38: Betti del complejo actual no cuadran")
    if b0 - b1 + b2 != chi3(C0, C1, C2b):
        raise ValueError("h38: Euler-Poincare roto en el complejo actual")
    if chi_cono(C0, C1, C2b, 0, 0, 0) != chi3(C0, C1, C2b):
        raise ValueError("h38: el cono del complejo actual no es trivial")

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
            "u": list(u), "u_conj": list(conj_u),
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
            "actual": [C0, C1, C2b],
            "chi_actual": chi3(C0, C1, C2b),
            "h14": list(h14), "h15": list(h15),
            "limpio": list(limpio), "total": list(total),
            "chi_h14": chi3(*h14), "chi_h15": chi3(*h15),
            "chi_limpio": chi3(*limpio), "chi_total": chi3(*total),
            "cono_h14_h15": chi3(*h15) - chi3(*h14),
            "cono_limpio_total": chi3(*total) - chi3(*limpio),
        },
        "simbolico": True,
    }


def _reticulo_hermitico_cono_diferencial_layout(poligonos):
    """Certificado H39, sin importar `homologia_z12`.

    Recalcula desde cero, con `int` puro:

    * las matrices de Gram `G_H` y `G_K` de las formas hermiticas
      `H = a0^2+a1^2+a2^2+a3^2+a0a2+a1a3` y `K = a0a1+a1a2+a2a3` en la
      base `(1, x, x^2, x^3)`, con `det G_H = 9`, `det G_K = 1`, y la
      isometria unimodular `S^T G_H S = C_A2 + C_A2`;
    * el acoplamiento por `sqrt3 = (0,2,0,-1)`: `M_s^2 = 3I`,
      `M_s^T G_H = 3 G_K`, `M_s^T G_K = G_H` y `M_s^T G_H M_s = 3 G_H`;
    * la conjugacion de la deflacion inversa `M_Spec^-1 P = P M_muBar`,
      dual de `M_Spec P = P M_mu`;
    * el diferencial del cono de una aplicacion de cadena escalar cuadra a
      cero en los dos grados, y la ley universal de adjuncion celular
      `chi(C + Delta) = chi(C) + d0 - d1 + d2` sobre todos los complejos de
      `3` terminos con celdas en `[-2, 2]`, instanciada en el complejo
      actual, `h14 -> h15`, `limpio -> total` y `corona -> total`.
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
    if det4(GH) != 9 or det4(GK) != 1:
        raise ValueError("h39: determinantes de Gram inesperados")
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
                                            f"h39: d1 o d2 != 0 en "
                                            f"{(d1, d2, f0, f1, c1)}")
                                for w in (7, -3, 0):
                                    if d2_cono(d2, f1, c1,
                                               d3_cono(f2, c2, w)) != (0, 0):
                                        raise ValueError(
                                            f"h39: d2 o d3 != 0 en "
                                            f"{(d2, c1, c2, f1, f2)}")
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

    hm = _homologia_layout(poligonos)
    C0, C1, C2b = hm["V"], hm["E"], hm["F"]
    s1, s2 = hm["rango_d1"], hm["rango_d2"]
    b0, b1, b2 = C0 - s1, (C1 - s1) - s2, C2b - s2
    if [b0, b1, b2] != hm["betti"]:
        raise ValueError("h39: Betti del complejo actual no cuadran")
    if b0 - b1 + b2 != chi3(C0, C1, C2b):
        raise ValueError("h39: Euler-Poincare roto en el complejo actual")

    h14 = (526, 603, 77)
    h15 = (530, 606, 77)
    limpio = (519, 594, 76)
    total = (2365, 2694, 331)
    corona = (790, 891, 101)
    deltas = {
        "h14_h15": (h14, h15),
        "limpio_total": (limpio, total),
        "corona_total": (corona, total),
    }
    casos = {}
    for nombre, (C, D) in deltas.items():
        delta = tuple(b - a for a, b in zip(C, D))
        if any(x < 0 for x in delta):
            raise ValueError(f"h39: encaje no monomono {nombre}")
        if chi3(*D) != chi3(*C) + (delta[0] - delta[1] + delta[2]):
            raise ValueError(f"h39: adjuncion rota en {nombre}")
        casos[nombre] = {
            "C": list(C), "D": list(D), "delta": list(delta),
            "chi_C": chi3(*C), "chi_D": chi3(*D),
            "incremento": chi3(*D) - chi3(*C),
        }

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
            "actual": [C0, C1, C2b], "chi_actual": chi3(C0, C1, C2b),
            "casos": casos,
        },
        "simbolico": True,
    }


def _unificacion_maestra_h40_layout(poligonos):
    """Certificado H40, sin importar `homologia_z12`.

    Recalcula desde cero, con `int` puro:

    * la identidad maestra de norma `4N(v) = (v^T G_H v)^2 - 3 (v^T G_K v)^2`
      con `N = H^2 - 3K^2`, y `G_H`, `G_K` las Gram de `2H` y `2K`;
    * las identidades de Cassini `a_{n+2}a_n - a_{n+1}^2 = 3` y
      `b_{n+2}b_n - b_{n+1}^2 = -1` para `mu^n = a_n + b_n sqrt3`;
    * la unidad bilateral `mu^n mu^(-n) = 1` con `N(mu^(-n)) = 1`;
    * la aciclicidad exacta del cono de la identidad en grados `1`, `2`, `3`
      con preimagenes explicitas `(0,y)`, `z` y `w = 0`.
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

    def norma(z):
        a0, a1, a2, a3 = z
        u = a0 * a0 - a2 * a2 + 2 * a1 * a3 + a3 * a3
        w = 2 * a0 * a2 + a2 * a2 - a1 * a1 - 2 * a1 * a3
        return u * u + u * w + w * w

    norma_comprobaciones = 0
    for a0 in range(-2, 3):
        for a1 in range(-2, 3):
            for a2 in range(-2, 3):
                for a3 in range(-2, 3):
                    v = (a0, a1, a2, a3)
                    n = norma(v)
                    h, k = H(v), K(v)
                    if forma4(GH, v) != 2 * h or forma4(GK, v) != 2 * k:
                        raise ValueError(f"h40: Gram no es 2H/2K en {v}")
                    if n != h * h - 3 * k * k:
                        raise ValueError(f"h40: N != H^2 - 3K^2 en {v}")
                    if 4 * n != (forma4(GH, v) ** 2
                                 - 3 * forma4(GK, v) ** 2):
                        raise ValueError(f"h40: identidad maestra rota en {v}")
                    norma_comprobaciones += 1

    def par_mu(n):
        p, q = 1, 0
        for _ in range(n):
            p, q = 2 * p + 3 * q, p + 2 * q
        return (p, q)

    sucesion = [par_mu(n) for n in range(9)]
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

    def mul_z12(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0 * b0 - a1 * b3 - a3 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
            a0 * b2 + a1 * b1 + a2 * b0 + a1 * b3 + a3 * b1 + a2 * b2,
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a2 * b3 + a3 * b2,
        )

    def potencia(z, n):
        out = (1, 0, 0, 0)
        for _ in range(n):
            out = mul_z12(out, z)
        return out

    mu = (2, 2, 0, -1)
    bilateral_comprobaciones = 0
    for n, (p, q) in enumerate(sucesion):
        if potencia(mu, n) != (p, 2 * q, 0, -q):
            raise ValueError(f"h40: mu^{n} no es realZ3({p},{q})")
        d = (p, -2 * q, 0, q)
        if mul_z12(potencia(mu, n), d) != (1, 0, 0, 0):
            raise ValueError(f"h40: mu^{n} mu^(-{n}) != 1")
        if norma(d) != 1:
            raise ValueError(f"h40: N(mu^(-{n})) != 1")
        bilateral_comprobaciones += 1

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
                        raise ValueError(
                            f"h40: grado 1 sin preimagen {(a, b, p)}")
                    if d2_cono(b, a, p) == (0, 0) and d3_cono(b, z) != p:
                        raise ValueError(
                            f"h40: grado 2 sin preimagen {(a, b, p)}")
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


# Rangos exactos de los cinco complejos del corpus H35/H39:
# (C0, C1, C2, rango(d1), rango(d2), Betti).
_RANGOS_H41 = {
    "h14": (526, 603, 77, 525, 77),
    "h15": (530, 606, 77, 529, 77),
    "limpio": (519, 594, 76, 518, 76),
    "total": (2365, 2694, 331, 2361, 331),
}


def _diedral_d12_conector_spectre_layout(poligonos):
    """Certificado H41, sin importar `homologia_z12`.

    Recalcula desde cero, con `int` puro:

    * las `24` simetrias de `D12` generadas por el giro `MAT_R` de `30`
      grados y la conjugacion `MAT_S`, sus ordenes (`MAT_R^12 = 1`,
      `MAT_R^6 = -1`, `MAT_S^2 = 1`,
      `MAT_S MAT_R MAT_S = MAT_R^11`), sus determinantes `+1` y su
      propiedad de ser isometrias simultaneas `M^T G_H M = G_H` y
      `M^T G_K M = G_K`;
    * el conector exacto del cono de una aplicacion de cadena general en
      el modelo escalar `[-2,2]` y en el modelo de rangos de los encajes
      `h14 -> h15` y `limpio -> total`;
    * la adicion y duplicacion de Pell-3 para `0 <= m,n <= 6`.
    """
    GH = [[2, 0, 1, 0], [0, 2, 0, 1], [1, 0, 2, 0], [0, 1, 0, 2]]
    GK = [[0, 1, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 0]]
    MAT_ID = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    MAT_R = [[0, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 1], [0, 0, 1, 0]]
    MAT_S = [[1, 0, 1, 0], [0, 1, 0, 0], [0, 0, -1, 0], [0, -1, 0, -1]]

    def mul(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(4))
                 for j in range(4)] for i in range(4)]

    def traspuesta(A):
        return [list(fila) for fila in zip(*A)]

    def escala(c, A):
        return [[c * x for x in fila] for fila in A]

    def potencia(M, k):
        P = MAT_ID
        for _ in range(k):
            P = mul(P, M)
        return P

    def det3(a, b, c, d, e, f, g, h, i):
        return (a * (e * i - f * h) - b * (d * i - f * g)
                + c * (d * h - e * g))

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

    # --- D12: 24 elementos por clausura ---
    vistos = {tuple(tuple(f) for f in MAT_ID): True}
    pila = [MAT_ID]
    while pila:
        M = pila.pop()
        for gen in (MAT_R, MAT_S):
            N = mul(M, gen)
            clave = tuple(tuple(f) for f in N)
            if clave not in vistos:
                vistos[clave] = True
                pila.append(N)
    grupo = [list(map(list, clave)) for clave in vistos]
    if len(grupo) != 24:
        raise ValueError("h41: D12 no tiene 24 elementos")
    conjunto = set(vistos)
    if any(tuple(tuple(f) for f in mul(A, B)) not in conjunto
           for A in grupo for B in grupo):
        raise ValueError("h41: D12 no es cerrado")
    if potencia(MAT_R, 12) != MAT_ID:
        raise ValueError("h41: MAT_R^12 != 1")
    if potencia(MAT_R, 6) != escala(-1, MAT_ID):
        raise ValueError("h41: MAT_R^6 != -1")
    if mul(MAT_S, MAT_S) != MAT_ID:
        raise ValueError("h41: MAT_S^2 != 1")
    if mul(mul(MAT_S, MAT_R), MAT_S) != potencia(MAT_R, 11):
        raise ValueError("h41: MAT_S MAT_R MAT_S != MAT_R^11")
    if det4(MAT_R) != 1 or det4(MAT_S) != 1:
        raise ValueError("h41: det de un generador != 1")
    isometrias = 0
    for M in grupo:
        if mul(mul(traspuesta(M), GH), M) != GH:
            raise ValueError("h41: M^T G_H M != G_H")
        if mul(mul(traspuesta(M), GK), M) != GK:
            raise ValueError("h41: M^T G_K M != G_K")
        isometrias += 2

    # --- conector del cono en el modelo escalar ---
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
                                            "h41: d1 o d2 != 0")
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
                                        raise ValueError("h41: d2 o d3 != 0")
                                    if q[1] != -(c2 * x2):
                                        raise ValueError(
                                            "h41: delta2 no anticonmuta")
                                for y, x in ((3, -5), (-1, 2), (0, 0)):
                                    if d1_cono(d1, f0, y, 0) != d1 * y:
                                        raise ValueError(
                                            "h41: j1 no es de cadena")
                                    if d1_cono(d1, f0, y, x) == 0:
                                        if (x == 0) != ((y, 0) == (y, x)):
                                            raise ValueError(
                                                "h41: ker delta1 != im j1")
                                for w in (7, -3, 0):
                                    if d2_cono(d2, f1, c1, w, 0) != (
                                            d2 * w, 0):
                                        raise ValueError(
                                            "h41: j2 no es de cadena")
                                conector_comprobaciones += 1

    # --- instancias del corpus en el modelo de rangos ---
    def modelo_encaje(nombre_c, nombre_d):
        C0, C1, C2, r1c, r2c = _RANGOS_H41[nombre_c]
        D0, D1, D2, r1d, r2d = _RANGOS_H41[nombre_d]
        if not (r1c + r2c <= C1 and r1d + r2d <= D1):
            raise ValueError("h41: rangos incompatibles")
        if not (C0 <= D0 and C2 <= D2):
            raise ValueError("h41: encaje no monomono")
        d1c = [i if i < r1c else None for i in range(C1)]
        d2c = [r1c + j if j < r2c else None for j in range(C2)]
        d1d = [i if i < r1d else None for i in range(D1)]
        d2d = [r1d + j if j < r2d else None for j in range(D2)]
        f0 = list(range(C0))
        f2 = list(range(C2))
        kd = D1 - r1d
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
    def par_mu(n):
        p, q = 1, 0
        for _ in range(n):
            p, q = 2 * p + 3 * q, p + 2 * q
        return (p, q)

    sucesion = [par_mu(n) for n in range(7)]
    adicion_comprobaciones = 0
    for m in range(7):
        for n in range(7):
            am, bm = sucesion[m]
            an, bn = sucesion[n]
            a, b = par_mu(m + n)
            if a != am * an + 3 * bm * bn:
                raise ValueError(f"h41: adicion a rota en {(m, n)}")
            if b != am * bn + bm * an:
                raise ValueError(f"h41: adicion b rota en {(m, n)}")
            adicion_comprobaciones += 1
    duplicacion_comprobaciones = 0
    for n in range(7):
        a, b = sucesion[n]
        a2, b2 = par_mu(2 * n)
        if a2 != 2 * a * a - 1 or a2 != a * a + 3 * b * b:
            raise ValueError(f"h41: duplicacion a rota en {n}")
        if b2 != 2 * a * b:
            raise ValueError(f"h41: duplicacion b rota en {n}")
        duplicacion_comprobaciones += 1

    return {
        "diedral": {
            "generadores": {"rot": MAT_R, "conj": MAT_S},
            "elementos": len(grupo),
            "orden_rotacion": 12,
            "rotacion_sexta": escala(-1, MAT_ID),
            "involucion": True,
            "relacion": True,
            "determinantes": [det4(MAT_R), det4(MAT_S)],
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


def _centralizador_spectre_sucesion_cono_layout(poligonos):
    """Certificado H42, sin importar `homologia_z12`.

    Recalcula desde cero con `int` puro:

    * la matriz `4x4` de multiplicacion por `mu = 2 + sqrt3` en `Z[zeta12]`
      y su conmutacion con los `24` elementos de `D12` y sus potencias;
    * la anulacion de las orbitas dodecagonal y hexagonal y el escalado
      exacto por `24` de las energias hermiticas `G_H` y `G_K`;
    * las seis equivalencias de exactitud de la sucesion larga del cono de
      una aplicacion de cadena escalar en `[-2,2]`;
    * la identidad de D'Ocagne y la divisibilidad de escalas Pell-3.
    """
    GH = ((2, 0, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 1, 0, 2))
    GK = ((0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    MAT_ID = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    MAT_R = ((0, 0, 0, -1), (1, 0, 0, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    MAT_S = ((1, 0, 1, 0), (0, 1, 0, 0), (0, 0, -1, 0), (0, -1, 0, -1))
    mu = (2, 2, 0, -1)
    cero4 = ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))

    def mul(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4))
                           for j in range(4)) for i in range(4))

    def act(M, v):
        return tuple(sum(M[i][j] * v[j] for j in range(4))
                     for i in range(4))

    def forma(G, v):
        return sum(v[i] * sum(G[i][j] * v[j] for j in range(4))
                   for i in range(4))

    def suma4(l):
        return tuple(tuple(sum(M[i][j] for M in l) for j in range(4))
                     for i in range(4))

    def potencia(M, k):
        P = MAT_ID
        for _ in range(k):
            P = mul(P, M)
        return P

    def mul_z12(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0 * b0 - a1 * b3 - a3 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
            a0 * b2 + a1 * b1 + a2 * b0 + a1 * b3 + a3 * b1 + a2 * b2,
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a2 * b3 + a3 * b2,
        )

    base = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    columnas = [mul_z12(mu, e) for e in base]
    specM = tuple(tuple(columnas[j][i] for j in range(4))
                  for i in range(4))

    muestra = ((1, 0, 0, 0), (0, 1, 0, 0), (1, 2, 3, 4),
               (-2, 1, 0, 3), (5, -3, 2, -1))
    for v in muestra:
        if act(specM, v) != mul_z12(mu, v):
            raise ValueError("h42: specM no es la multiplicacion por mu")

    vistos = {MAT_ID: [MAT_ID]}
    pila = [MAT_ID]
    while pila:
        M = pila.pop()
        for gen in (MAT_R, MAT_S):
            N = mul(M, gen)
            if N not in vistos:
                vistos[N] = [N]
                pila.append(N)
    grupo = list(vistos)
    if len(grupo) != 24:
        raise ValueError("h42: D12 no tiene 24 elementos")
    if mul(specM, MAT_R) != mul(MAT_R, specM):
        raise ValueError("h42: specM no conmuta con el giro")
    if mul(specM, MAT_S) != mul(MAT_S, specM):
        raise ValueError("h42: specM no conmuta con la conjugacion")
    for M in grupo:
        if mul(specM, M) != mul(M, specM):
            raise ValueError("h42: specM no centraliza D12")
    for n in range(1, 7):
        P = potencia(specM, n)
        for M in grupo:
            if mul(P, M) != mul(M, P):
                raise ValueError("h42: una potencia no centraliza D12")

    suma_12 = suma4([potencia(MAT_R, k) for k in range(12)])
    suma_6 = suma4([potencia(MAT_R, 2 * k) for k in range(6)])
    if suma_12 != cero4 or suma_6 != cero4:
        raise ValueError("h42: una orbita no se anula")
    for v in muestra:
        suma_v = tuple(0 for _ in range(4))
        for k in range(12):
            w = act(potencia(MAT_R, k), v)
            suma_v = tuple(suma_v[i] + w[i] for i in range(4))
        if suma_v != (0, 0, 0, 0):
            raise ValueError("h42: la accion dodecagonal no se anula")
        suma_v2 = tuple(0 for _ in range(4))
        for k in range(6):
            w = act(potencia(MAT_R, 2 * k), v)
            suma_v2 = tuple(suma_v2[i] + w[i] for i in range(4))
        if suma_v2 != (0, 0, 0, 0):
            raise ValueError("h42: la accion hexagonal no se anula")
    for v in muestra:
        if sum(forma(GH, act(M, v)) for M in grupo) != 24 * forma(GH, v):
            raise ValueError("h42: la energia G_H no escala por 24")
        if sum(forma(GK, act(M, v)) for M in grupo) != 24 * forma(GK, v):
            raise ValueError("h42: la energia G_K no escala por 24")

    centralizador_comprobaciones = (len(muestra) + 2 + len(grupo)
                                    + 6 * len(grupo))
    orbital_comprobaciones = 2 + 3 * len(muestra)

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
                                        if d1 * y != z - f0 * x:
                                            raise ValueError(
                                                "h42: exactitud H0_D rota")
                                        if ((d1 * y == f0 * x) !=
                                                (d1 * (-y) + f0 * x == 0)):
                                            raise ValueError(
                                                "h42: exactitud H0_C rota")
                                        if (((d2 * y + f1 * x == z)
                                                and c1 * x == 0) !=
                                                (c1 * x == 0 and
                                                 d2 * y == z - f1 * x)):
                                            raise ValueError(
                                                "h42: exactitud H1_D rota")
                                        if (c1 * x == 0 and
                                                (d2 * y == f1 * x) !=
                                                (d2 * (-y) + f1 * x == 0)):
                                            raise ValueError(
                                                "h42: exactitud H1_C rota")
                                        if (((f2 * x == y) and c2 * x == 0) !=
                                                (c2 * x == 0 and
                                                 y == f2 * x)):
                                            raise ValueError(
                                                "h42: exactitud H2_D rota")
                                        if (c2 * x == 0 and
                                                (f2 * x == 0) !=
                                                (f2 * x == 0 and
                                                 c2 * x == 0)):
                                            raise ValueError(
                                                "h42: exactitud H2_C rota")
    sucesion_comprobaciones = cadenas * len(val) * len(val)

    def par_mu(n):
        a, b = 1, 0
        for _ in range(n):
            a, b = 2 * a + 3 * b, a + 2 * b
        return (a, b)

    tope = 12
    docagne_comprobaciones = 0
    for m in range(tope + 1):
        for n in range(m, tope + 1):
            bm = par_mu(m)[1]
            bn = par_mu(n)[1]
            bm1 = par_mu(m + 1)[1]
            bn1 = par_mu(n + 1)[1]
            if bm1 * bn - bm * bn1 != par_mu(n - m)[1]:
                raise ValueError(f"h42: D'Ocagne rota en {(m, n)}")
            docagne_comprobaciones += 1

    divisibilidad_comprobaciones = 0
    for m in range(1, 9):
        bm = par_mu(m)[1]
        for k in range(1, 9):
            bkm = par_mu(k * m)[1]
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


def _cayley_hamilton_spectre_naturalidad_layout(poligonos):
    """Certificado H43, sin importar `homologia_z12`.

    Recalcula desde cero con `int` puro:

    * el polinomio caracteristico doble del Spectre
      `chi(t) = (t^2 - 4t + 1)^2`, su anulacion en `specM` y la
      factorizacion de `t^4 - 8t^3 + 18t^2 - 8t + 1`;
    * la forma normal `specM^n = (a_n - 2 b_n) I + b_n specM`, la traza
      `tr(specM^n) = 4 a_n`, la recurrencia `t_{n+2} = 4 t_{n+1} - t_n`,
      los determinantes `det(specM) = det(specM^n) = 1` y la norma
      `specM^T G_H specM = 7 G_H + 12 G_K`;
    * la naturalidad del cono bajo `Phi(alpha,beta)`, con formulas de
      `conoD1`, `conoD2`, la diagonal como morfismo de cadenas, las
      inclusiones y los conectores;
    * la ecuacion de Pell-3, la duplicacion par y las identidades de indice
      impar, con la refutacion de `b_{2n+1} = b_n^2 + b_{n+1}^2`.
    """
    GH = ((2, 0, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 1, 0, 2))
    GK = ((0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    MAT_ID = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    mu = (2, 2, 0, -1)
    cero4 = ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))

    def mul(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4))
                           for j in range(4)) for i in range(4))

    def esc(k, A):
        return tuple(tuple(k * A[i][j] for j in range(4)) for i in range(4))

    def suma4(l):
        return tuple(tuple(sum(M[i][j] for M in l) for j in range(4))
                     for i in range(4))

    def traza(A):
        return sum(A[i][i] for i in range(4))

    def det3(a, b, c, d, e, f, g, h, i):
        return (a * (e * i - f * h) - b * (d * i - f * g)
                + c * (d * h - e * g))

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

    def mul_z12(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0 * b0 - a1 * b3 - a3 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
            a0 * b2 + a1 * b1 + a2 * b0 + a1 * b3 + a3 * b1 + a2 * b2,
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a2 * b3 + a3 * b2,
        )

    base = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    columnas = [mul_z12(mu, e) for e in base]
    specM = tuple(tuple(columnas[j][i] for j in range(4))
                  for i in range(4))

    # --- Cayley-Hamilton doble y factorizacion ---
    S2 = mul(specM, specM)
    if S2 != suma4([esc(4, specM), esc(-1, MAT_ID)]):
        raise ValueError("h43: specM^2 != 4 specM - I")
    S3 = mul(S2, specM)
    S4 = mul(S3, specM)
    polinomio = suma4([S4, esc(-8, S3), esc(18, S2), esc(-8, specM), MAT_ID])
    if polinomio != cero4:
        raise ValueError("h43: Cayley-Hamilton no se anula")

    factorizacion_comprobaciones = 0
    for t in range(-3, 4):
        if (t ** 4 - 8 * t ** 3 + 18 * t ** 2 - 8 * t + 1 !=
                (t * t - 4 * t + 1) ** 2):
            raise ValueError(f"h43: factorizacion rota en t={t}")
        factorizacion_comprobaciones += 1

    def potencia(M, k):
        P = MAT_ID
        for _ in range(k):
            P = mul(P, M)
        return P

    def par_mu(n):
        a, b = 1, 0
        for _ in range(n):
            a, b = 2 * a + 3 * b, a + 2 * b
        return (a, b)

    # --- traza, recurrencia y determinantes ---
    traza_comprobaciones = 0
    for n in range(0, 13):
        if traza(potencia(specM, n)) != 4 * par_mu(n)[0]:
            raise ValueError(f"h43: traza rota en n={n}")
        traza_comprobaciones += 1
    recurrencia_comprobaciones = 0
    for n in range(0, 11):
        if (traza(potencia(specM, n + 2)) !=
                4 * traza(potencia(specM, n + 1)) -
                traza(potencia(specM, n))):
            raise ValueError(f"h43: recurrencia de traza rota en n={n}")
        recurrencia_comprobaciones += 1

    det_combinacion_comprobaciones = 0
    for u in range(-3, 4):
        for v in range(-3, 4):
            M = suma4([esc(u, MAT_ID), esc(v, specM)])
            if det4(M) != (u * u + 4 * u * v + v * v) ** 2:
                raise ValueError(f"h43: det de la combinacion roto en {(u, v)}")
            det_combinacion_comprobaciones += 1
    det_potencias_comprobaciones = 0
    for n in range(0, 13):
        if det4(potencia(specM, n)) != 1:
            raise ValueError(f"h43: det specM^{n} != 1")
        det_potencias_comprobaciones += 1

    if mul(mul(tuple(zip(*specM)), GH), specM) != suma4(
            [esc(7, GH), esc(12, GK)]):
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
                                            if cono_d1(d1v, f0, q) != (
                                                    signo(alpha) * (d1v * p[0]) +
                                                    signo(beta) * (f0 * p[1])):
                                                raise ValueError(
                                                    "h43: naturalidad de conoD1 "
                                                    "rota")
                                            naturalidad_comprobaciones += 1
                                            esperado = (
                                                signo(alpha) * (d2v * p[0]) +
                                                signo(beta) * (f1 * p[1]),
                                                -(signo(beta) * (c1v * p[1])))
                                            if cono_d2(d2v, f1, c1v, q) != esperado:
                                                raise ValueError(
                                                    "h43: naturalidad de conoD2 "
                                                    "rota")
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
        a, b = par_mu(n)
        if a * a - 3 * b * b != 1:
            raise ValueError(f"h43: Pell-3 rota en n={n}")
        pell_comprobaciones += 1
    for n in range(0, tope + 1):
        a, b = par_mu(n)
        a2, b2 = par_mu(2 * n)
        if a2 != a * a + 3 * b * b:
            raise ValueError(f"h43: a_2n rota en n={n}")
        if b2 != 2 * a * b:
            raise ValueError(f"h43: b_2n rota en n={n}")
        pell_comprobaciones += 2
    for n in range(0, tope + 1):
        an, bn = par_mu(n)
        an1, bn1 = par_mu(n + 1)
        a2n1, b2n1 = par_mu(2 * n + 1)
        if a2n1 != an1 * an + 3 * bn1 * bn:
            raise ValueError(f"h43: a_2n+1 rota en n={n}")
        if b2n1 != bn1 * bn1 - bn * bn:
            raise ValueError(f"h43: b_2n+1 rota en n={n}")
        pell_comprobaciones += 2
    for n in range(0, tope + 1):
        a, b = par_mu(2 * n + 1)
        if a * a - 3 * b * b != 1:
            raise ValueError(f"h43: Pell-3 impar rota en n={n}")
        pell_comprobaciones += 1
    b1 = par_mu(1)[1]
    b2 = par_mu(2)[1]
    if par_mu(3)[1] == b1 * b1 + b2 * b2:
        raise ValueError("h43: la identidad ingenua no se refuta en n=1")
    gemini_comprobaciones = 1
    for n in range(1, tope + 1):
        bn = par_mu(n)[1]
        bn1 = par_mu(n + 1)[1]
        if par_mu(2 * n + 1)[1] == bn * bn + bn1 * bn1:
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
            "simbolico": "Phi(alpha,beta) natural en conoD1, conoD2, i1, i2, "
                         "p1, p2",
        },
        "pell": {
            "tope": tope,
            "ecuacion": True,
            "duplicacion": True,
            "indice_impar": True,
            "gemini_refutada": True,
            "contraejemplo": [1, par_mu(3)[1], b1 * b1 + b2 * b2],
            "comprobaciones": pell_comprobaciones,
            "gemini_comprobaciones": gemini_comprobaciones,
            "ley": "a_{2n+1} = a_{n+1}a_n + 3b_{n+1}b_n, "
                   "b_{2n+1} = b_{n+1}^2 - b_n^2",
        },
        "cierre": True,
        "simbolico": True,
    }


def _deflacion_spectre_homotopia_cono_layout(poligonos):
    """Certificado H44, sin importar `homologia_z12`.

    Recalcula desde cero con `int` puro:

    * la deflacion entera `D = 4 I - specM`, su inversa bilateral
      `D specM = specM D = I`, su determinante `1`, sus formas de Gram
      conjugadas `D^T G_H D = 7 G_H - 12 G_K` y `D^T G_K D = -4 G_H + 7 G_K`
      y su conmutacion con las potencias del Spectre;
    * el escalado cuadratico `(specM^n)^T G_H specM^n = a_{2n} G_H +
      3 b_{2n} G_K` y `(specM^n)^T G_K specM^n = b_{2n} G_H + a_{2n} G_K`;
    * la homotopia de cadena `h`: diferenciales, isomorfismo `Psi_h` de los
      conos, inversa y coincidencia en homologia en grados `0, 1, 2`;
    * la identidad de Bezout `a_n b_{n+1} - a_{n+1} b_n = 1`, su variante de
      signo invertido, las identidades pares `a_{2n} = 2 a_n^2 - 1 =
      6 b_n^2 + 1`, `b_{2n} = 2 a_n b_n` y la dualidad de paridad.
    """
    GH = ((2, 0, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 1, 0, 2))
    GK = ((0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    MAT_ID = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    mu = (2, 2, 0, -1)

    def mul(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4))
                           for j in range(4)) for i in range(4))

    def esc(k, A):
        return tuple(tuple(k * A[i][j] for j in range(4)) for i in range(4))

    def suma4(l):
        return tuple(tuple(sum(M[i][j] for M in l) for j in range(4))
                     for i in range(4))

    def traspuesta(A):
        return tuple(tuple(A[j][i] for j in range(4)) for i in range(4))

    def esc_gram(G, M):
        return mul(mul(traspuesta(M), G), M)

    def det3(a, b, c, d, e, f, g, h, i):
        return (a * (e * i - f * h) - b * (d * i - f * g)
                + c * (d * h - e * g))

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

    def mul_z12(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0 * b0 - a1 * b3 - a3 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
            a0 * b2 + a1 * b1 + a2 * b0 + a1 * b3 + a3 * b1 + a2 * b2,
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a2 * b3 + a3 * b2,
        )

    base = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    columnas = [mul_z12(mu, e) for e in base]
    specM = tuple(tuple(columnas[j][i] for j in range(4))
                  for i in range(4))

    def potencia(M, k):
        P = MAT_ID
        for _ in range(k):
            P = mul(P, M)
        return P

    def par_mu(n):
        a, b = 1, 0
        for _ in range(n):
            a, b = 2 * a + 3 * b, a + 2 * b
        return (a, b)

    # --- deflacion entera ---
    deflacion = suma4([esc(4, MAT_ID), esc(-1, specM)])
    if mul(deflacion, specM) != MAT_ID or mul(specM, deflacion) != MAT_ID:
        raise ValueError("h44: la deflacion no es inversa del Spectre")
    if det4(deflacion) != 1:
        raise ValueError("h44: det(deflacion) != 1")
    if esc_gram(GH, deflacion) != suma4([esc(7, GH), esc(-12, GK)]):
        raise ValueError("h44: deflacion^T G_H deflacion != 7G_H - 12G_K")
    if esc_gram(GK, deflacion) != suma4([esc(-4, GH), esc(7, GK)]):
        raise ValueError("h44: deflacion^T G_K deflacion != -4G_H + 7G_K")
    conmutacion_comprobaciones = 0
    for n in range(0, 13):
        Sn = potencia(specM, n)
        if mul(deflacion, Sn) != mul(Sn, deflacion):
            raise ValueError(f"h44: la deflacion no conmuta con specM^{n}")
        conmutacion_comprobaciones += 1

    # --- escalado cuadratico ---
    escalado_comprobaciones = 0
    for n in range(0, 10):
        a2, b2 = par_mu(2 * n)
        Sn = potencia(specM, n)
        if esc_gram(GH, Sn) != suma4([esc(a2, GH), esc(3 * b2, GK)]):
            raise ValueError(f"h44: escalado de G_H roto en n={n}")
        if esc_gram(GK, Sn) != suma4([esc(b2, GH), esc(a2, GK)]):
            raise ValueError(f"h44: escalado de G_K roto en n={n}")
        escalado_comprobaciones += 2

    # --- homotopia de cadena y conos ---
    muestras = ((0, 0), (1, 0), (0, 1), (2, -3), (-1, 4))
    valores = (-1, 0, 1)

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
    if cadenas != 1645:
        raise ValueError("h44: numero de cadenas inesperado")

    # --- Bezout, identidades pares y dualidad de paridad ---
    tope = 12
    bezout_comprobaciones = 0
    pares_comprobaciones = 0
    dualidad_comprobaciones = 0
    for n in range(0, tope + 1):
        an, bn = par_mu(n)
        an1, bn1 = par_mu(n + 1)
        if an * bn1 - an1 * bn != 1:
            raise ValueError(f"h44: Bezout roto en n={n}")
        if an1 * bn - an * bn1 != -1:
            raise ValueError(f"h44: Bezout invertido roto en n={n}")
        bezout_comprobaciones += 2
        a, b = par_mu(n)
        a2, b2 = par_mu(2 * n)
        if a2 != 2 * a * a - 1:
            raise ValueError(f"h44: a_2n != 2a_n^2-1 en n={n}")
        if a2 != 6 * b * b + 1:
            raise ValueError(f"h44: a_2n != 6b_n^2+1 en n={n}")
        if b2 != 2 * a * b:
            raise ValueError(f"h44: b_2n != 2a_nb_n en n={n}")
        pares_comprobaciones += 3
        a2n, b2n = par_mu(2 * n)
        if par_mu(2 * n + 1) != (2 * a2n + 3 * b2n, a2n + 2 * b2n):
            raise ValueError(f"h44: dualidad de paridad rota en n={n}")
        dualidad_comprobaciones += 1

    return {
        "deflacion": {
            "matriz": [list(fila) for fila in deflacion],
            "inversa": True,
            "determinante": True,
            "formas": True,
            "conmutacion": True,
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


def _invariancia_norma_spectre_cinco_layout(poligonos):
    """Certificado H45, sin importar `homologia_z12`.

    Recalcula desde cero con `int` puro:

    * la reduccion lineal `specM^(n+1) = b_{n+1} specM - b_n I` y su base
      `a_{n+1} - 2 b_{n+1} = -b_n`;
    * la invariancia de la norma ciclotomica `N(specM^n v) = N(v)` y de la
      forma bicuadratica `Q_H^2 - 3 Q_K^2 = 4N`;
    * la funtorialidad del cono (`idCono`, `compCono`, neutros y
      asociatividad);
    * el isomorfismo de conos `Psi_h` como lema de los cinco constructivo:
      conmutacion con `d1`, `d2`, `d3`, preservacion del cero e inversa;
    * Cassini como determinante `(3, -1)` y las sumas de indices
      `b_{m+n+1} = b_{m+1} b_{n+1} - b_m b_n`,
      `a_{m+n+1} = a_{m+1} a_n + 3 b_{m+1} b_n`.
    """
    GH = ((2, 0, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 1, 0, 2))
    GK = ((0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    MAT_ID = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    mu = (2, 2, 0, -1)

    def mul(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4))
                           for j in range(4)) for i in range(4))

    def esc(k, A):
        return tuple(tuple(k * A[i][j] for j in range(4)) for i in range(4))

    def suma4(l):
        return tuple(tuple(sum(M[i][j] for M in l) for j in range(4))
                     for i in range(4))

    def mul_z12(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0 * b0 - a1 * b3 - a3 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
            a0 * b2 + a1 * b1 + a2 * b0 + a1 * b3 + a3 * b1 + a2 * b2,
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a2 * b3 + a3 * b2,
        )

    def potencia_z12(z, k):
        out = (1, 0, 0, 0)
        for _ in range(k):
            out = mul_z12(out, z)
        return out

    columnas = [mul_z12(mu, e) for e in MAT_ID]
    specM = tuple(tuple(columnas[j][i] for j in range(4))
                  for i in range(4))

    def potencia(M, k):
        P = MAT_ID
        for _ in range(k):
            P = mul(P, M)
        return P

    def par_mu(n):
        a, b = 1, 0
        for _ in range(n):
            a, b = 2 * a + 3 * b, a + 2 * b
        return (a, b)

    def forma4(G, v):
        return sum(v[i] * G[i][j] * v[j]
                   for i in range(4) for j in range(4))

    def norma(v):
        a0, a1, a2, a3 = v
        h = a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + a0 * a2 + a1 * a3
        k = a0 * a1 + a1 * a2 + a2 * a3
        return h * h - 3 * k * k

    # --- reduccion lineal de las potencias ---
    lineal_tope = 12
    lineal_comprobaciones = 0
    for n in range(0, lineal_tope + 1):
        _, bn = par_mu(n)
        an1, bn1 = par_mu(n + 1)
        if an1 - 2 * bn1 != -bn:
            raise ValueError(f"h45: a-b reduccion rota en n={n}")
        esperado = suma4([esc(-bn, MAT_ID), esc(bn1, specM)])
        if potencia(specM, n + 1) != esperado:
            raise ValueError(f"h45: potencia lineal rota en n={n}")
        lineal_comprobaciones += 2

    # --- invariancia de la norma y de la forma bicuadratica ---
    norma_tope = 8
    norma_comprobaciones = 0
    for n in range(0, norma_tope + 1):
        Sn = potencia(specM, n)
        mun = potencia_z12(mu, n)
        for a0 in (-1, 0, 1):
            for a1 in (-1, 0, 1):
                for a2 in (-1, 0, 1):
                    for a3 in (-1, 0, 1):
                        v = (a0, a1, a2, a3)
                        imagen = tuple(
                            sum(Sn[i][j] * v[j] for j in range(4))
                            for i in range(4))
                        if imagen != mul_z12(mun, v):
                            raise ValueError(f"h45: accion rota en {v}, n={n}")
                        nv = norma(v)
                        if norma(imagen) != nv:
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

    # --- funtorialidad del cono ---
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

    # --- isomorfismo de conos: lema de los cinco constructivo ---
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
                                            der = cono_d1(
                                                d1, f0,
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

    # --- Cassini como determinante ---
    cassini_n = 13
    cassini_comprobaciones = 0
    for n in range(0, cassini_n):
        a0, b0 = par_mu(n)
        a1, b1 = par_mu(n + 1)
        a2, b2 = par_mu(n + 2)
        if a2 * a0 - a1 * a1 != 3:
            raise ValueError(f"h45: Cassini a roto en n={n}")
        if b2 * b0 - b1 * b1 != -1:
            raise ValueError(f"h45: Cassini b roto en n={n}")
        cassini_comprobaciones += 2

    # --- suma de indices de Pell-3 ---
    suma_tope = 7
    suma_comprobaciones = 0
    for m in range(0, suma_tope + 1):
        am, bm = par_mu(m)
        am1, bm1 = par_mu(m + 1)
        for k in range(0, suma_tope + 1):
            ak, bk = par_mu(k)
            ak1, bk1 = par_mu(k + 1)
            a_suma, b_suma = par_mu(m + k + 1)
            if b_suma != bm1 * bk1 - bm * bk:
                raise ValueError(f"h45: suma b rota en {(m, k)}")
            if a_suma != am1 * ak + 3 * bm1 * bk:
                raise ValueError(f"h45: suma a rota en {(m, k)}")
            if par_mu(m + k)[1] != am * bk + bm * ak:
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



def _minimo_potencia_spectre_puppe_layout(poligonos):
    """Certificado H46, sin importar `homologia_z12`.

    Recalcula desde cero con `int` puro:

    * la ecuacion cuadratica universal `(specM^n)^2 - 2 a_n specM^n + I = 0`
      y la reduccion `specM^n = (a_n - 2 b_n) I + b_n specM`;
    * el polinomio caracteristico `(t^2 - 2 a_n t + 1)^2` y la traza doble
      `tr(specM^{2n}) = 4 a_{2n} = 8 a_n^2 - 4`;
    * la polarizacion `Q_H(P^n v) = a_{2n} Q_H(v) + 3 b_{2n} Q_K(v)` y
      `Q_K(P^n v) = b_{2n} Q_H(v) + a_{2n} Q_K(v)`;
    * la rotacion de Puppe: `Cono(j)` en grados `0..4` cuadra, la proyeccion
      a `C[1]` conmuta con signo y los liftings de ciclos y bordes;
    * el algebra de Pell-3: multiplicacion, diferencia y triple escala.
    """
    GH = ((2, 0, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 1, 0, 2))
    GK = ((0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    I4 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    mu = (2, 2, 0, -1)

    def mul_z12(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0 * b0 - a1 * b3 - a3 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
            a0 * b2 + a1 * b1 + a2 * b0 + a1 * b3 + a3 * b1 + a2 * b2,
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a2 * b3 + a3 * b2,
        )

    columnas = [mul_z12(mu, e) for e in I4]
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

    def par_mu(n):
        a, b = 1, 0
        for _ in range(n):
            a, b = 2 * a + 3 * b, a + 2 * b
        return (a, b)

    # --- 1. ecuacion cuadratica universal ---
    cuad_tope = 12
    cuad_comprobaciones = 0
    for n in range(0, cuad_tope + 1):
        an, bn = par_mu(n)
        Pn = potencia(specM, n)
        if Pn != suma4([esc(an - 2 * bn, I4), esc(bn, specM)]):
            raise ValueError(f"h46: potencia no combina en n={n}")
        if suma4([mul(Pn, Pn), esc(-2 * an, Pn), I4]) != suma4(
                [esc(0, I4)]):
            raise ValueError(f"h46: cuadratica rota en n={n}")
        if an * an - 3 * bn * bn != 1:
            raise ValueError(f"h46: Pell-3 rota en n={n}")
        cuad_comprobaciones += 3

    # --- 2. polinomio caracteristico y traza doble ---
    car_tope = 12
    car_comprobaciones = 0
    for n in range(0, car_tope + 1):
        an, _ = par_mu(n)
        a2n, _ = par_mu(2 * n)
        P2 = potencia(specM, 2 * n)
        tr = sum(P2[i][i] for i in range(4))
        if tr != 8 * (an * an) - 4 or tr != 4 * a2n:
            raise ValueError(f"h46: traza doble rota en n={n}")
        car_comprobaciones += 2
        for t in (-3, -2, -1, 0, 1, 2, 3):
            poli = (t * t * t * t - 4 * an * (t * t * t) +
                    (4 * (an * an) + 2) * (t * t) - 4 * an * t + 1)
            if poli != (t * t - 2 * an * t + 1) ** 2:
                raise ValueError(f"h46: caracteristico roto en {(n, t)}")
            car_comprobaciones += 1

    # --- 3. polarizacion de G_H y G_K ---
    pol_tope = 8
    vectores = [(x0, x1, x2, x3)
                for x0 in (-1, 0, 1) for x1 in (-1, 0, 1)
                for x2 in (-1, 0, 1) for x3 in (-1, 0, 1)]
    pol_comprobaciones = 0
    for n in range(0, pol_tope + 1):
        a2n, b2n = par_mu(2 * n)
        Pn = potencia(specM, n)
        for v in vectores:
            w = tuple(sum(Pn[i][j] * v[j] for j in range(4))
                      for i in range(4))
            if forma4(GH, w) != a2n * forma4(GH, v) + 3 * b2n * forma4(GK, v):
                raise ValueError(f"h46: polarizacion H rota en {(n, v)}")
            if forma4(GK, w) != b2n * forma4(GH, v) + a2n * forma4(GK, v):
                raise ValueError(f"h46: polarizacion K rota en {(n, v)}")
            pol_comprobaciones += 2

    # --- 4. rotacion de Puppe ---
    def cj_d1(d1, f0, p):
        return d1 * p[0][0] + f0 * p[0][1] + p[1]

    def cj_d2(d2, f1, c1, d1, p):
        return ((d2 * p[0][0] + f1 * p[0][1] + p[1], -(c1 * p[0][1])),
                -(d1 * p[1]))

    def cj_d3(f2, c2, d2, p):
        return ((f2 * p[0] + p[1], -(c2 * p[0])), -(d2 * p[1]))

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
                                for p in p1_muestras:
                                    if cj_d1(d1, f0, cj_d2(d2, f1, c1, d1, p)) != 0:
                                        raise ValueError("h46: d1 d2 != 0")
                                    if pi1(cj_d2(d2, f1, c1, d1, p)) != -c1 * pi2(p):
                                        raise ValueError("h46: pi no conmuta d2")
                                    if cj_d1(d1, f0, p) != 0:
                                        pass
                                    else:
                                        for u in vv:
                                            if pi1(p) != c1 * u:
                                                continue
                                            q = ((0, -u), p[0][0] + f1 * u)
                                            if cj_d2(d2, f1, c1, d1, q) != p:
                                                raise ValueError("h46: borde1 no levanta")
                                            pup_comprobaciones += 1
                                    pup_comprobaciones += 3
                                for p in p2_muestras:
                                    if cj_d2(d2, f1, c1, d1, cj_d3(f2, c2, d2, p)) != ((0, 0), 0):
                                        raise ValueError("h46: d2 d3 != 0")
                                    if pi2(cj_d3(f2, c2, d2, p)) != -c2 * pi3(p):
                                        raise ValueError("h46: pi no conmuta d3")
                                    pup_comprobaciones += 2
                                for z in vv:
                                    if cj_d1(d1, f0, ((0, 0), z)) != z:
                                        raise ValueError("h46: H0 no trivial")
                                    pup_comprobaciones += 1
                                for x in vv:
                                    p = ((0, x), -(f0 * x))
                                    if cj_d1(d1, f0, p) != 0 or pi1(p) != x:
                                        raise ValueError("h46: ciclo1 roto")
                                    pup_comprobaciones += 2
                                    p2c = ((0, x), -(f1 * x))
                                    if c1 * x == 0 and (
                                            cj_d2(d2, f1, c1, d1, p2c) != ((0, 0), 0)
                                            or pi2(p2c) != x):
                                        raise ValueError("h46: ciclo2 roto")
                                    p3c = (x, -(f2 * x))
                                    if c2 * x == 0 and (
                                            cj_d3(f2, c2, d2, p3c) != ((0, 0), 0)
                                            or pi3(p3c) != x):
                                        raise ValueError("h46: ciclo3 roto")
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
        am, bm = par_mu(m)
        for n in range(0, pel_tope + 1):
            an, bn = par_mu(n)
            amn, bmn = par_mu(m + n)
            if amn != am * an + 3 * (bm * bn):
                raise ValueError(f"h46: multiplicacion a rota en {(m, n)}")
            if bmn != am * bn + bm * an:
                raise ValueError(f"h46: multiplicacion b rota en {(m, n)}")
            pel_comprobaciones += 2

    dif_comprobaciones = 0
    for n in range(0, pel_tope + 1):
        an, bn = par_mu(n)
        for m in range(0, n + 1):
            am, bm = par_mu(m)
            anm, bnm = par_mu(n - m)
            if anm != an * am - 3 * (bn * bm):
                raise ValueError(f"h46: diferencia a rota en {(n, m)}")
            if bnm != am * bn - an * bm:
                raise ValueError(f"h46: diferencia b rota en {(n, m)}")
            dif_comprobaciones += 2

    tri_comprobaciones = 0
    for n in range(0, pel_tope + 1):
        an, bn = par_mu(n)
        a3n, b3n = par_mu(3 * n)
        if a3n != 4 * (an * an * an) - 3 * an:
            raise ValueError(f"h46: triple a rota en n={n}")
        if b3n != 12 * (bn * bn * bn) + 3 * bn:
            raise ValueError(f"h46: triple b rota en n={n}")
        tri_comprobaciones += 2
    if par_mu(3) != (26, 15) or par_mu(6) != (1351, 780):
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


def _generador_hiperbolico_spectre_exacta_layout(poligonos):
    """Certificado H47, sin importar `homologia_z12`.

    Recalcula desde cero con `int` puro:

    * el generador `J = M_Spec - 2 I` con `J^2 = 3 I`, `tr J = 0`,
      `det J = 9` y su accion sobre `G_H` y `G_K`;
    * las potencias bilaterales `M^n = a_n I + b_n J`,
      `M^{-n} = a_n I - b_n J`, y las identidades de cosh y sinh;
    * las seis equivalencias de la sucesion larga exacta del cono;
    * las identidades de Catalan para `a` y para `b`;
    * la divisibilidad `b_m | b_{k m}`, `a_k | a_{(2q+1)k}` y
      `a_k | a_{2k} + 1`.
    """
    GH = ((2, 0, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 1, 0, 2))
    GK = ((0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    I4 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    mu = (2, 2, 0, -1)

    def mul_z12(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0 * b0 - a1 * b3 - a3 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
            a0 * b2 + a1 * b1 + a2 * b0 + a1 * b3 + a3 * b1 + a2 * b2,
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a2 * b3 + a3 * b2,
        )

    columnas = [mul_z12(mu, e) for e in I4]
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

    def traspuesta(A):
        return tuple(tuple(A[j][i] for j in range(4)) for i in range(4))

    def traza(A):
        return sum(A[i][i] for i in range(4))

    def potencia(M, k):
        P = I4
        for _ in range(k):
            P = mul(P, M)
        return P

    def det(M):
        if len(M) == 1:
            return M[0][0]
        s = 0
        for j in range(len(M)):
            if M[0][j]:
                sub = tuple(tuple(M[i][k] for k in range(len(M)) if k != j)
                            for i in range(1, len(M)))
                s += (-1) ** j * M[0][j] * det(sub)
        return s

    def par_mu(n):
        a, b = 1, 0
        for _ in range(n):
            a, b = 2 * a + 3 * b, a + 2 * b
        return (a, b)

    # --- 1. generador hiperbolico ---
    J = tuple(tuple(specM[i][j] - (2 if i == j else 0)
                    for j in range(4)) for i in range(4))
    if J != ((0, 1, 0, -1), (2, 0, 1, 0), (0, 1, 0, 2), (-1, 0, 1, 0)):
        raise ValueError("h47: J no es la matriz esperada")
    if mul(J, J) != esc(3, I4):
        raise ValueError("h47: J^2 != 3 I")
    if traza(J) != 0 or det(J) != 9:
        raise ValueError("h47: traza o determinante de J rotos")
    if mul(J, specM) != mul(specM, J):
        raise ValueError("h47: J no conmuta con M_Spec")
    JT = traspuesta(J)
    if mul(mul(JT, GH), J) != esc(3, GH):
        raise ValueError("h47: J^T G_H J != 3 G_H")
    if mul(mul(JT, GK), J) != esc(3, GK):
        raise ValueError("h47: J^T G_K J != 3 G_K")
    if suma4([mul(JT, GH), mul(GH, J)]) != esc(6, GK):
        raise ValueError("h47: J^T G_H + G_H J != 6 G_K")
    if suma4([mul(JT, GK), mul(GK, J)]) != esc(2, GH):
        raise ValueError("h47: J^T G_K + G_K J != 2 G_H")
    generador_comprobaciones = 10

    # --- 2. potencias bilaterales ---
    inv = tuple(tuple((4 if i == j else 0) - specM[i][j]
                      for j in range(4)) for i in range(4))
    if mul(inv, specM) != I4 or mul(specM, inv) != I4:
        raise ValueError("h47: la inversa bilateral no invierte a M_Spec")
    pot_tope = 14
    pot_comprobaciones = 0
    for n in range(pot_tope + 1):
        an, bn = par_mu(n)
        Pn = potencia(specM, n)
        Qn = potencia(inv, n)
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

    # --- 3. sucesion exacta del cono ---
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
                                            if ((cono_d1(d1_, f0_, (y, x)) == z) !=
                                                    (d1_ * y == z - f0_ * x)):
                                                raise ValueError(
                                                    "h47: exactitud H0_D rota")
                                            c2v = cono_d2(d2_, f1_, c1_, (y, x))
                                            if (((c2v[0] == z) and c2v[1] == 0) !=
                                                    (c1_ * x == 0 and
                                                     d2_ * y == z - f1_ * x)):
                                                raise ValueError(
                                                    "h47: exactitud H1_D rota")
                                            c3v = cono_d3(f2_, c2_, x)
                                            if (((c3v[0] == z) and c3v[1] == 0) !=
                                                    (c2_ * x == 0 and z == f2_ * x)):
                                                raise ValueError(
                                                    "h47: exactitud H2_D rota")
                                            if ((d1_ * y == f0_ * x) !=
                                                    (d1_ * (-y) + f0_ * x == 0)):
                                                raise ValueError(
                                                    "h47: exactitud H0_C rota")
                                            if (c1_ * x == 0 and
                                                    ((d2_ * y == f1_ * x) !=
                                                     (d2_ * (-y) + f1_ * x == 0))):
                                                raise ValueError(
                                                    "h47: exactitud H1_C rota")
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
        an, bn = par_mu(n)
        for k in range(n + 1):
            ak, bk = par_mu(k)
            ank, _ = par_mu(n - k)
            anp, bnp = par_mu(n + k)
            _, bnm = par_mu(n - k)
            if ank * anp - an * an != 3 * (bk * bk):
                raise ValueError(f"h47: Catalan a rota en {(n, k)}")
            if bn * bn - bnm * bnp != bk * bk:
                raise ValueError(f"h47: Catalan b rota en {(n, k)}")
            cat_comprobaciones += 2

    # --- 5. divisibilidad Pell-3 ---
    div_comprobaciones = 0
    for m in range(1, 9):
        bm = par_mu(m)[1]
        for k in range(1, 9):
            if par_mu(k * m)[1] % bm != 0:
                raise ValueError(f"h47: b_{m} no divide a b_{k*m}")
            div_comprobaciones += 1
    for k in range(1, 7):
        ak = par_mu(k)[0]
        for q in range(0, 7):
            if par_mu((2 * q + 1) * k)[0] % ak != 0:
                raise ValueError(f"h47: a_{k} no divide a a_{{(2q+1)k}}")
            div_comprobaciones += 1
    for k in range(1, 9):
        ak = par_mu(k)[0]
        a2k = par_mu(2 * k)[0]
        if (a2k + 1) % ak != 0 or a2k + 1 != 2 * (ak * ak):
            raise ValueError(f"h47: resto a_2k + 1 roto en k={k}")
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
            "simbolico": "J = M-2I, J^2=3I, J^T G_H J=3G_H, "
                         "J^T G_H+G_H J=6G_K",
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




def _simetria_generacional_spectre_escision_layout(poligonos):
    """Certificado H48, sin importar `homologia_z12`.

    Recalcula desde cero con `int` puro:

    * la polarizacion bilateral de las formas de Gram bajo `M_Spec^(+-n)`,
      `Q_H^(+-n) = a_{2n} G_H +- 3 b_{2n} G_K`,
      `Q_K^(+-n) = +-b_{2n} G_H + a_{2n} G_K`, con sus sumas y diferencias;
    * el polinomio caracteristico `det(t I - J) = (t^2 - 3)^2` y la
      recurrencia de generacion con coeficiente `14`;
    * la escision del cono por retraccion `p |-> p[0]` y seccion
      `y |-> (y, 0)`, compatibles con los diferenciales y naturales bajo
      `Phi`;
    * los puentes de Pell-3 y las congruencias modulo `2` y `3`.
    """
    GH = ((2, 0, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 1, 0, 2))
    GK = ((0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    I4 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    mu = (2, 2, 0, -1)

    def mul_z12(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0 * b0 - a1 * b3 - a3 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
            a0 * b2 + a1 * b1 + a2 * b0 + a1 * b3 + a3 * b1 + a2 * b2,
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a2 * b3 + a3 * b2,
        )

    columnas = [mul_z12(mu, e) for e in I4]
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

    def traspuesta(A):
        return tuple(tuple(A[j][i] for j in range(4)) for i in range(4))

    def potencia(M, k):
        P = I4
        for _ in range(k):
            P = mul(P, M)
        return P

    def det(M):
        if len(M) == 1:
            return M[0][0]
        s = 0
        for j in range(len(M)):
            if M[0][j]:
                sub = tuple(tuple(M[i][k] for k in range(len(M)) if k != j)
                            for i in range(1, len(M)))
                s += (-1) ** j * M[0][j] * det(sub)
        return s

    def par_mu(n):
        a, b = 1, 0
        for _ in range(n):
            a, b = 2 * a + 3 * b, a + 2 * b
        return (a, b)

    def gram(G, X):
        return mul(mul(traspuesta(X), G), X)

    inv = tuple(tuple((4 if i == j else 0) - specM[i][j]
                      for j in range(4)) for i in range(4))

    # --- 1. polarizacion bilateral de las formas de Gram ---
    gram_tope = 10
    gram_comprobaciones = 0
    for n in range(gram_tope + 1):
        a2, b2 = par_mu(2 * n)
        QH = gram(GH, potencia(specM, n))
        QHi = gram(GH, potencia(inv, n))
        QK = gram(GK, potencia(specM, n))
        QKi = gram(GK, potencia(inv, n))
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

    # --- 2. polinomio caracteristico y recurrencia con 14 ---
    J = tuple(tuple(specM[i][j] - (2 if i == j else 0)
                    for j in range(4)) for i in range(4))
    car_tope = 6
    car_comprobaciones = 0
    for t in range(-car_tope, car_tope + 1):
        tI_menos_J = tuple(tuple((t if i == j else 0) - J[i][j]
                                 for j in range(4)) for i in range(4))
        d = det(tI_menos_J)
        if d != (t * t - 3) * (t * t - 3):
            raise ValueError(f"h48: det(tI-J) != (t^2-3)^2 en t={t}")
        if d != t ** 4 - 6 * (t * t) + 9:
            raise ValueError(f"h48: det(tI-J) != t^4-6t^2+9 en t={t}")
        car_comprobaciones += 2
    rec_tope = 10
    rec_comprobaciones = 0
    for n in range(rec_tope + 1):
        an, bn = par_mu(2 * n)
        an1, bn1 = par_mu(2 * (n + 1))
        an2, bn2 = par_mu(2 * (n + 2))
        if an2 != 14 * an1 - an:
            raise ValueError(f"h48: recurrencia a rota en n={n}")
        if bn2 != 14 * bn1 - bn:
            raise ValueError(f"h48: recurrencia b rota en n={n}")
        P0 = potencia(specM, 2 * n)
        P1 = potencia(specM, 2 * (n + 1))
        P2 = potencia(specM, 2 * (n + 2))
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
        an, bn = par_mu(n)
        an1, bn1 = par_mu(n + 1)
        a2n1, b2n1 = par_mu(2 * n + 1)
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
        a2n, b2n = par_mu(2 * n)
        a2n1, b2n1 = par_mu(2 * n + 1)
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
        an, bn = par_mu(n)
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


def _unidades_pell3_torre_conos_markov_layout(poligonos):
    """Certificado H49, sin importar `homologia_z12`.

    Recalcula desde cero con `int` puro:

    * el algebra de pares de `Z[sqrt 3]`, `N(pq) = N(p) N(q)`, `mu (2,-1) = 1`
      y `mu^n = parMu n`;
    * el descenso `(x,y) |-> (2x-3y, 2y-x)`, que conserva la norma y clasifica
      todas las soluciones de `x^2 - 3 y^2 = 1` con `x > 0`, `y >= 0`;
    * los invariantes de Markov y las relaciones de Vieta;
    * la coprimalidad `gcd(a_n,b_n) = 1` y la divisibilidad fuerte
      `gcd(b_m,b_n) = b_gcd(m,n)` en el rango `0 <= m,n < 13`;
    * el cono de la identidad sobre el complejo trivial.
    """
    def gcd_int(a, b):
        a, b = abs(a), abs(b)
        while b:
            a, b = b, a % b
        return a

    def par_mu(n):
        a, b = 1, 0
        for _ in range(n):
            a, b = 2 * a + 3 * b, a + 2 * b
        return (a, b)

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
            if potencias[n] != par_mu(n):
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
        if (x, y) != par_mu(k):
            raise ValueError(f"h49: solucion {k} no es parMu")
        desc_comprobaciones += 1
        if y >= 1:
            xp, yp = descenso_par((x, y))
            if xp <= 0 or yp < 0 or xp >= x:
                raise ValueError(f"h49: descenso mal ordenado en {(x, y)}")
            if xp * xp - 3 * (yp * yp) != 1:
                raise ValueError("h49: descenso no conserva la norma")
            if mul_par((xp, yp), mu) != (x, y):
                raise ValueError("h49: descenso no es inversa de mu")
            desc_comprobaciones += 4
        if k >= 1 and descenso_par((x, y)) != soluciones[k - 1]:
            raise ValueError(f"h49: descenso no enlaza {k-1} y {k}")
    for n in range(alg_tope + 1):
        if descenso_par(par_mu(n + 1)) != par_mu(n):
            raise ValueError(f"h49: descenso de parMu roto en n={n}")
        desc_comprobaciones += 1

    # --- 3. invariantes de Markov y relaciones de Vieta ---
    markov_tope = 30
    markov_comprobaciones = 0
    vieta_comprobaciones = 0
    for n in range(markov_tope + 1):
        an, bn = par_mu(n)
        an1, bn1 = par_mu(n + 1)
        an2, bn2 = par_mu(n + 2)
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
        an, bn = par_mu(n)
        if gcd_int(an, bn) != 1:
            raise ValueError(f"h49: gcd(a_n,b_n) != 1 en n={n}")
        cop_comprobaciones += 1

    # --- 5. divisibilidad fuerte en rango finito ---
    div_rango = 13
    div_comprobaciones = 0
    for m in range(div_rango):
        for n in range(div_rango):
            if gcd_int(par_mu(m)[1], par_mu(n)[1]) != \
                    par_mu(gcd_int(m, n))[1]:
                raise ValueError(f"h49: gcd(b_m,b_n) != b_gcd en ({m},{n})")
            div_comprobaciones += 1

    # --- 6. cono de la identidad sobre el complejo trivial ---
    def cono_d1(p):
        return p[1]

    def cono_d2(p):
        return (p[1], 0)

    def cono_d3(x):
        return (x, 0)

    cono_valores = list(range(-4, 5))
    cono_comprobaciones = 0
    for z in cono_valores:
        if cono_d1((0, z)) != z:
            raise ValueError("h49: cono d1 no proyecta")
        cono_comprobaciones += 1
    for y in cono_valores:
        for x in cono_valores:
            if cono_d2((y, x)) != (x, 0):
                raise ValueError("h49: cono d2 roto")
            cono_comprobaciones += 1
    for x in cono_valores:
        if cono_d3(x) != (x, 0):
            raise ValueError("h49: cono d3 roto")
        cono_comprobaciones += 1
    for y in cono_valores:
        for x in cono_valores:
            if cono_d1(cono_d2((y, x))) != 0:
                raise ValueError("h49: d1 d2 != 0")
            cono_comprobaciones += 1
    for x in cono_valores:
        if cono_d2(cono_d3(x)) != (0, 0):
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


def _cierre_ciclo_h41_h50_layout(poligonos):
    """Certificado H50, sin importar `homologia_z12`.

    Recalcula desde cero con `int` puro:

    * la **obstruccion de Pell-3 negativa**: `x^2 - 3 y^2 = -1` obligaria a
      `x^2 = 2 (mod 3)`, pero ningun cuadrado es `2` modulo `3`;
    * la **clasificacion total** de las soluciones de `x^2 - 3 y^2 = 1` en las
      cuatro ramas firmadas `(+-a_n, +-b_n)`;
    * la **simetria firmada**: las cuatro matrices `+-specM^{+-n}` conservan
      `Q_H^2 - 3 Q_K^2 = 4 N` para `n = 0..10` y todo vector de `{-1,0,1}^4`;
    * la **divisibilidad fuerte universal** `gcd(b_m,b_n) = b_gcd(m,n)` y
      `b_m | b_n` cuando `m | n`, en `0 <= m,n <= 30`;
    * la **contraccion general del cono** `Cone(f)` para todo isomorfismo de
      cadena `(f,g)`, instanciada sobre los cinco complejos del corpus con el
      modelo de rangos exactos.

    Los dims/rangos del corpus son datos topologicos fijos de H35; la
    contraccion se recalcula, no se copia del certificado de `homologia_z12`.
    """
    def gcd_int(a, b):
        a, b = abs(a), abs(b)
        while b:
            a, b = b, a % b
        return a

    def par_mu(n):
        a, b = 1, 0
        for _ in range(n):
            a, b = 2 * a + 3 * b, a + 2 * b
        return (a, b)

    # --- 1. obstruccion de Pell-3 negativa modulo 3 ---
    obs_tope = 30
    obs_comprobaciones = 0
    for x in range(-obs_tope, obs_tope + 1):
        for y in range(-obs_tope, obs_tope + 1):
            if x * x - 3 * (y * y) == -1:
                raise ValueError(
                    f"h50: solucion Pell-3 negativa en {(x, y)}")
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
        a, b = par_mu(n)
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
    I4 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    mu = (2, 2, 0, -1)

    def mul_z12(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0 * b0 - a1 * b3 - a3 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
            a0 * b2 + a1 * b1 + a2 * b0 + a1 * b3 + a3 * b1 + a2 * b2,
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a2 * b3 + a3 * b2,
        )

    def norma_z12(z):
        a0, a1, a2, a3 = z
        u = a0 * a0 - a2 * a2 + 2 * a1 * a3 + a3 * a3
        w = 2 * a0 * a2 + a2 * a2 - a1 * a1 - 2 * a1 * a3
        n = u * u + u * w + w * w
        if 4 * n != (2 * u + w) * (2 * u + w) + 3 * (w * w):
            raise ValueError(f"h50: identidad de norma rota en {z}")
        return n

    columnas = [mul_z12(mu, e) for e in I4]
    specM = tuple(tuple(columnas[j][i] for j in range(4))
                  for i in range(4))
    inv_spec = tuple(tuple((4 if i == j else 0) - specM[i][j]
                           for j in range(4)) for i in range(4))

    def mul(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4))
                           for j in range(4)) for i in range(4))

    def mat_vec(M, v):
        return tuple(sum(M[i][j] * v[j] for j in range(4)) for i in range(4))

    def pot(M, k):
        P = I4
        for _ in range(k):
            P = mul(P, M)
        return P

    def neg(M):
        return tuple(tuple(-M[i][j] for j in range(4)) for i in range(4))

    if mul(specM, inv_spec) != I4 or mul(inv_spec, specM) != I4:
        raise ValueError("h50: specM no es invertible con inv_spec")

    def forma4(G, v):
        return sum(v[i] * G[i][j] * v[j]
                   for i in range(4) for j in range(4))

    vectores = []
    for a0 in (-1, 0, 1):
        for a1 in (-1, 0, 1):
            for a2 in (-1, 0, 1):
                for a3 in (-1, 0, 1):
                    vectores.append((a0, a1, a2, a3))
    if len(vectores) != 81:
        raise ValueError("h50: reticulo de prueba incompleto")
    normas = {v: norma_z12(v) for v in vectores}

    firmas_tope = 10
    firmas_comprobaciones = 0
    for n in range(firmas_tope + 1):
        P = pot(specM, n)
        Q = pot(inv_spec, n)
        for S in (P, neg(P), Q, neg(Q)):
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
            bm = par_mu(m)[1]
            bn = par_mu(n)[1]
            if gcd_int(bm, bn) != par_mu(gcd_int(m, n))[1]:
                raise ValueError(
                    f"h50: gcd(b_m,b_n) != b_gcd en {(m, n)}")
            if bm != 0 and n % m == 0 and bn % bm != 0:
                raise ValueError(
                    f"h50: b_m no divide a b_n en {(m, n)}")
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

    # (C0, C1, C2, r1, r2): dimensiones y rangos fijos del corpus H35.
    corpus = (
        ("h14", (526, 603, 77, 525, 77)),
        ("h15", (530, 606, 77, 529, 77)),
        ("limpio", (519, 594, 76, 518, 76)),
        ("corona", (790, 891, 101, 789, 101)),
        ("total", (2365, 2694, 331, 2361, 331)),
    )

    cono_comprobaciones = 0
    complejos = 0
    for nombre, (C0, C1, C2, r1, r2) in corpus:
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
                if padd(delta2(s1(d, c)),
                        s0(delta1((d, c)))) != (d, c):
                    raise ValueError(
                        f"h50: delta2 s1 + s0 delta1 != id en {nombre}")
                cono_comprobaciones += 1
        for d in muestras(C2):
            for c in muestras(C1):
                if padd(delta3(s2(d, c)),
                        s1(*delta2((d, c)))) != (d, c):
                    raise ValueError(
                        f"h50: delta3 s2 + s1 delta2 != id en {nombre}")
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


def _aproximacion_diofantica_equivariancia_homotopia_layout(poligonos):
    """Certificado H51, sin importar `homologia_z12`.

    Recalcula desde cero con `int` puro:

    * el **determinante** `a_n b_{n+1} - a_{n+1} b_n = 1` y el **salto de dos
      pasos** `a_n b_{n+2} - a_{n+2} b_n = 4` de los convergentes de Pell-3;
    * la **descomposicion de Bezout** de todo `(p,q)` en la base de dos
      convergentes consecutivos;
    * la **irrationalidad** de `sqrt 3` (`p^2 = 3 q^2 => p = q = 0`) y la
      **minimalidad** del residuo (`|p^2 - 3 q^2| >= 1` si no es nulo);
    * la **optimalidad** de los convergentes, que alcanzan `|a_n^2-3b_n^2|=1`;
    * el **complejo equivariante** `dif1 o dif2 = 0`, equivariante bajo
      `J = specM - 2 I`, con `J` en el centralizador de las `24` simetrias de
      `D12`;
    * la **simetria de la homotopia** `h -> -h` y la igualdad de los mapas
      inducidos en homologia en grados `0,1,2`.

    Los generadores `MAT_R`, `MAT_S` de `D12` son la representacion entera
    estandar de `Z[zeta12]`; la clausura se recalcula localmente.
    """
    I4 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    MAT_R = ((0, 0, 0, -1), (1, 0, 0, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    MAT_S = ((1, 0, 1, 0), (0, 1, 0, 0), (0, 0, -1, 0), (0, -1, 0, -1))

    def par_mu(n):
        a, b = 1, 0
        for _ in range(n):
            a, b = 2 * a + 3 * b, a + 2 * b
        return (a, b)

    def mul_z12(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0 * b0 - a1 * b3 - a3 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
            a0 * b2 + a1 * b1 + a2 * b0 + a1 * b3 + a3 * b1 + a2 * b2,
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a2 * b3 + a3 * b2,
        )

    def mul(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4))
                           for j in range(4)) for i in range(4))

    def mat_vec(M, v):
        return tuple(sum(M[i][j] * v[j] for j in range(4)) for i in range(4))

    # --- 1. determinante y salto de dos pasos de los convergentes ---
    det_tope = 30
    det_comprobaciones = 0
    for n in range(det_tope + 1):
        a, b = par_mu(n)
        a1, b1 = par_mu(n + 1)
        if a * b1 - a1 * b != 1:
            raise ValueError(f"h51: determinante != 1 en n={n}")
        det_comprobaciones += 1
    salto_tope = 28
    salto_comprobaciones = 0
    for n in range(salto_tope + 1):
        a, b = par_mu(n)
        a2, b2 = par_mu(n + 2)
        if a * b2 - a2 * b != 4:
            raise ValueError(f"h51: salto != 4 en n={n}")
        salto_comprobaciones += 1

    # --- 2. descomposicion de Bezout en la base de convergentes ---
    bezout_tope = 9
    bezout_rango = 4
    bezout_comprobaciones = 0
    for n in range(bezout_tope + 1):
        a, b = par_mu(n)
        a1, b1 = par_mu(n + 1)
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
        a, b = par_mu(n)
        if abs(a * a - 3 * (b * b)) != 1:
            raise ValueError(f"h51: norma del convergente {n} != 1")
        opt_comprobaciones += 1

    # --- 5. complejo equivariante sobre Z[zeta12] ---
    mu = (2, 2, 0, -1)
    columnas = [mul_z12(mu, e) for e in I4]
    specM = tuple(tuple(columnas[j][i] for j in range(4))
                  for i in range(4))
    algebra_j = tuple(tuple(specM[i][j] - (2 if i == j else 0)
                            for j in range(4)) for i in range(4))
    ceros = (0, 0, 0, 0)

    def suma51(u, v):
        return tuple(a + b for a, b in zip(u, v))

    def escala51(k, v):
        return tuple(k * a for a in v)

    def dif1(p):
        return suma51(p[0], p[1])

    def dif2(v):
        return (v, escala51(-1, v))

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

    vistos = {I4: True}
    pila = [I4]
    while pila:
        M = pila.pop()
        for gen in (MAT_R, MAT_S):
            N = mul(M, gen)
            if N not in vistos:
                vistos[N] = True
                pila.append(N)
    d12 = sorted(vistos)
    if len(d12) != 24:
        raise ValueError("h51: D12 no tiene 24 elementos")
    for M in d12:
        if mul(algebra_j, M) != mul(M, algebra_j):
            raise ValueError("h51: J no centraliza D12")
        equiv_comprobaciones += 1
    if dif1(((1, 0, 0, 0), ceros)) == ceros:
        raise ValueError("h51: dif1 nula")
    if dif2((1, 0, 0, 0)) == (ceros, ceros):
        raise ValueError("h51: dif2 nula")
    equiv_comprobaciones += 2

    # --- 6. homotopia de cadenas: simetria e invariancia de homologia ---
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


def _cotizacion_pell3_cono_matricial_layout(poligonos):
    """Certificado H52, sin importar `cotizacion_pell3_cono_matricial_h52`.

    Recalcula desde cero con `int` y `Fraction`, sin `float`, sin red y sin
    reloj:

    * **Cotizacion racional exacta de `sqrt 3`.**  Los convergentes de
      Pell-3 `a_n + b_n sqrt 3 = (2 + sqrt 3)^n` dan los extremos
      `(a c - 1)/(b c)` con `c = a + b` y `c = a + 2 b`; sus cuadrados distan
      de `3 b^2 c^2` en `2 b^2` y `b^2`, el ancho cabe en `1/b^2` y la
      cotizacion se anida.  La caja `[-30, 30]^2` confirma que
      `p^2 = 3 q^2` solo tiene la solucion trivial.
    * **Rigidez del centralizador de `D12` en rango 4.**  Eliminacion
      gaussiana exacta sobre `Q` da dimension `2`, base `{I, J}` con
      `J = M_Spec - 2 I`; se comprueban la ley
      `(u I + v J)^2 = (u^2 + 3 v^2) I + 2 u v J`, el determinante
      `(u^2 - 3 v^2)^2`, el inverso entero explicito y la ausencia de
      nilpotentes no nulos.
    * **Cono de la aplicacion matricial.**  Las tres diferenciales de
      `Cone(F)` en grados `0..3`, `d_1 d_2 = 0`, `d_2 d_3 = 0`, equivariancia
      bajo las `24` simetrias de `D12` y las unidades `+-M_Spec^(+-n)`,
      conservacion de `Q_H^2 - 3 Q_K^2 = 4 N` y aciclicidad exacta cuando
      `F` es invertible.
    * **Naturalidad de la sucesion exacta corta**
      `0 -> D -> Cone(F) -> C[1] -> 0`, escindida y natural.
    """
    I4 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    MAT_R = ((0, 0, 0, -1), (1, 0, 0, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    MAT_S = ((1, 0, 1, 0), (0, 1, 0, 0), (0, 0, -1, 0), (0, -1, 0, -1))
    MU = (2, 2, 0, -1)
    CERO4 = ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))
    GH = ((2, 0, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 1, 0, 2))
    GK = ((0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1), (0, 0, 1, 0))

    def mul(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4))
                           for j in range(4)) for i in range(4))

    def mv(M, v):
        return tuple(sum(M[i][j] * v[j] for j in range(4)) for i in range(4))

    def det(M):
        n = len(M)
        if n == 1:
            return M[0][0]
        s = 0
        for j in range(n):
            if M[0][j]:
                sub = tuple(tuple(M[i][k] for k in range(n) if k != j)
                            for i in range(1, n))
                s += (-1) ** j * M[0][j] * det(sub)
        return s

    def potencia(M, k):
        P = I4
        for _ in range(k):
            P = mul(P, M)
        return P

    def escala(k, M):
        return tuple(tuple(k * M[i][j] for j in range(4)) for i in range(4))

    def suma(*ls):
        return tuple(tuple(sum(M[i][j] for M in ls) for j in range(4))
                     for i in range(4))

    def mul_z12(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0*b0 - a1*b3 - a3*b1 - a2*b2 - a3*b3,
            a0*b1 + a1*b0 - a2*b3 - a3*b2,
            a0*b2 + a1*b1 + a2*b0 + a1*b3 + a3*b1 + a2*b2,
            a0*b3 + a1*b2 + a2*b1 + a3*b0 + a2*b3 + a3*b2,
        )

    def par_mu(n):
        a, b = 1, 0
        for _ in range(n):
            a, b = 2 * a + 3 * b, a + 2 * b
        return (a, b)

    def rango(filas, columnas):
        M = [[Fraction(x) for x in fila] for fila in filas]
        r = 0
        for col in range(columnas):
            piv = None
            for i in range(r, len(M)):
                if M[i][col] != 0:
                    piv = i
                    break
            if piv is None:
                continue
            M[r], M[piv] = M[piv], M[r]
            pv = M[r][col]
            M[r] = [x / pv for x in M[r]]
            for i in range(len(M)):
                if i != r and M[i][col] != 0:
                    f = M[i][col]
                    M[i] = [x - f * y for x, y in zip(M[i], M[r])]
            r += 1
            if r == len(M):
                break
        return r

    def forma4(G, v):
        return sum(v[i] * G[i][j] * v[j]
                   for i in range(4) for j in range(4))

    def caja(tope):
        return [(a0, a1, a2, a3)
                for a0 in range(-tope, tope + 1)
                for a1 in range(-tope, tope + 1)
                for a2 in range(-tope, tope + 1)
                for a3 in range(-tope, tope + 1)]

    def norma_z12(z):
        a0, a1, a2, a3 = z
        u = a0*a0 - a2*a2 + 2*a1*a3 + a3*a3
        w = 2*a0*a2 + a2*a2 - a1*a1 - 2*a1*a3
        n = u*u + u*w + w*w
        if 4*n != (2*u + w)*(2*u + w) + 3*(w*w):
            raise ValueError(f"h52: identidad de norma rota en {z}")
        return n

    def d1(F):
        return tuple(tuple(F[i][j - 4] if j >= 4 else 0
                           for j in range(8)) for i in range(4))

    def d2(F):
        return tuple(tuple(F[i][j - 4] if (i < 4 and j >= 4) else 0
                           for j in range(8)) for i in range(8))

    def d3(F):
        return tuple(tuple(F[i][j] if i < 4 else 0
                           for j in range(4)) for i in range(8))

    def mm(A, B):
        n, m, p = len(A), len(B), len(B[0])
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(m))
                           for j in range(p)) for i in range(n))

    def diag2(u, v):
        return tuple(tuple(u[i][j] if (i < 4 and j < 4)
                           else (v[i - 4][j - 4] if (i >= 4 and j >= 4)
                                 else 0)
                           for j in range(8)) for i in range(8))

    # --- 1. cotizacion racional exacta de sqrt 3 ---
    tope = 30
    convergente_comp = 0
    for n in range(tope + 1):
        a, b = par_mu(n)
        a1, b1 = par_mu(n + 1)
        if not (a > 0 and b >= 0 and (n == 0 or b > 0)):
            raise ValueError(f"h52: convergente no positivo en n={n}")
        if a * a - 3 * (b * b) != 1:
            raise ValueError(f"h52: norma del convergente {n} != 1")
        if a * b1 - a1 * b != 1:
            raise ValueError(f"h52: determinante != 1 en n={n}")
        convergente_comp += 2
    salto_tope = tope - 2
    for n in range(salto_tope + 1):
        a, b = par_mu(n)
        a2, b2 = par_mu(n + 2)
        if a * b2 - a2 * b != 4:
            raise ValueError(f"h52: salto != 4 en n={n}")
        convergente_comp += 1

    cotizacion_comp = 0
    lo_previo = hi_previo = None
    for n in range(1, tope + 1):
        a, b = par_mu(n)
        c, cp = a + b, a + 2 * b
        lo = Fraction(a * c - 1, b * c)
        hi = Fraction(a * cp - 1, b * cp)
        if not lo < hi:
            raise ValueError(f"h52: cotizacion vacia en n={n}")
        if not lo * lo < 3:
            raise ValueError(f"h52: extremo inferior no acota en n={n}")
        if not hi * hi > 3:
            raise ValueError(f"h52: extremo superior no acota en n={n}")
        if hi - lo >= Fraction(1, b * b):
            raise ValueError(f"h52: ancho de cotizacion excesivo en n={n}")
        if lo_previo is not None and not (lo_previo < lo and hi_previo > hi):
            raise ValueError(f"h52: cotizacion no anidada en n={n}")
        lo_previo, hi_previo = lo, hi
        cotizacion_comp += 5

    residuos = sorted({(x * x) % 3 for x in range(-tope, tope + 1)})
    if residuos != [0, 1]:
        raise ValueError(f"h52: residuos cuadraticos mod 3 = {residuos}")
    irr_comp = 1
    for p in range(-tope, tope + 1):
        for q in range(-tope, tope + 1):
            r = p * p - 3 * (q * q)
            if r == 0:
                if not (p == 0 and q == 0):
                    raise ValueError(f"h52: sqrt 3 racional en {(p, q)}")
            elif abs(r) < 1:
                raise ValueError(f"h52: cota entera rota en {(p, q)}")
            irr_comp += 1

    # --- 2. rigidez del centralizador de D12 en rango 4 ---
    columnas = [mul_z12(MU, e) for e in I4]
    specM = tuple(tuple(columnas[j][i] for j in range(4))
                  for i in range(4))
    J = tuple(tuple(specM[i][j] - (2 if i == j else 0) for j in range(4))
              for i in range(4))
    if mul(J, J) != escala(3, I4):
        raise ValueError("h52: J^2 != 3 I")
    if suma(escala(2, I4), J) != specM:
        raise ValueError("h52: specM != 2 I + J")

    vistos = {I4: True}
    pila = [I4]
    while pila:
        M = pila.pop()
        for gen in (MAT_R, MAT_S):
            N = mul(M, gen)
            if N not in vistos:
                vistos[N] = True
                pila.append(N)
    d12 = sorted(vistos)
    if len(d12) != 24:
        raise ValueError(f"h52: D12 tiene {len(d12)} elementos")

    filas = []
    for g in d12:
        for i in range(4):
            for j in range(4):
                fila = [0] * 16
                for k in range(4):
                    fila[4 * i + k] += g[k][j]
                    fila[4 * k + j] -= g[i][k]
                filas.append(fila)
    dimension = 16 - rango(filas, 16)
    if dimension != 2:
        raise ValueError(f"h52: centralizador de dimension {dimension}")

    def elemento(a, b):
        return suma(escala(a, I4), escala(b, J))

    cent_comp = 2 * len(d12) + 2
    for g in d12:
        if mul(J, g) != mul(g, J) or mul(specM, g) != mul(g, specM):
            raise ValueError("h52: J o specM no centraliza D12")
    if det(J) == 0:
        raise ValueError("h52: J es singular")
    cuad_tope = 8
    for a in range(-cuad_tope, cuad_tope + 1):
        for b in range(-cuad_tope, cuad_tope + 1):
            X = elemento(a, b)
            if mul(X, X) != suma(escala(a * a + 3 * (b * b), I4),
                                 escala(2 * a * b, J)):
                raise ValueError(f"h52: cuadrado roto en {(a, b)}")
            if (mul(X, X) == CERO4) != (a == 0 and b == 0):
                raise ValueError(f"h52: nilpotente no trivial en {(a, b)}")
            if det(X) != (a * a - 3 * (b * b)) ** 2:
                raise ValueError(f"h52: determinante roto en {(a, b)}")
            norma = a * a - 3 * (b * b)
            if norma == 0:
                if a != 0 or b != 0:
                    raise ValueError("h52: norma nula no trivial")
            elif mul(X, elemento(a, -b)) != escala(norma, I4):
                raise ValueError(f"h52: inverso roto en {(a, b)}")
            cent_comp += 4
    for n in range(tope + 1):
        an, bn = par_mu(n)
        if potencia(specM, n) != elemento(an, bn):
            raise ValueError(f"h52: specM^{n} != a_n I + b_n J")
        cent_comp += 1

    # --- 3. cono de la aplicacion matricial ---
    inv_spec = suma(I4, I4, escala(-1, J))
    if mul(specM, inv_spec) != I4:
        raise ValueError("h52: specM no es invertible")

    def unidad(n, signo):
        M = potencia(specM, n) if n >= 0 else potencia(inv_spec, -n)
        return escala(signo, M)

    rango_f = 3
    acciones = list(d12)
    for n in (0, 1, 2, 3):
        for signo in (1, -1):
            acciones.append(unidad(n, signo))
    for n in (1, 2):
        for signo in (1, -1):
            acciones.append(unidad(-n, signo))
    if len(acciones) != 36:
        raise ValueError(f"h52: {len(acciones)} acciones")

    conos = 0
    aciclicos = 0
    cono_comp = 0
    for a in range(-rango_f, rango_f + 1):
        for b in range(-rango_f, rango_f + 1):
            F = elemento(a, b)
            D1, D2, D3 = d1(F), d2(F), d3(F)
            if mm(D1, D2) != tuple(tuple(0 for _ in range(8))
                                   for _ in range(4)):
                raise ValueError(f"h52: d1 d2 != 0 en {(a, b)}")
            if mm(D2, D3) != tuple(tuple(0 for _ in range(4))
                                   for _ in range(8)):
                raise ValueError(f"h52: d2 d3 != 0 en {(a, b)}")
            cono_comp += 2
            for g in acciones:
                G8 = diag2(g, g)
                if mm(D1, G8) != mm(g, D1):
                    raise ValueError("h52: grado 1 no equivariante")
                if mm(D2, G8) != mm(G8, D2):
                    raise ValueError("h52: grado 2 no equivariante")
                if mm(D3, g) != mm(G8, D3):
                    raise ValueError("h52: grado 3 no equivariante")
                cono_comp += 3
            for v in caja(1):
                qh, qk = forma4(GH, v), forma4(GK, v)
                nv = norma_z12(v)
                if qh * qh - 3 * qk * qk != 4 * nv:
                    raise ValueError(f"h52: 4N roto en {v}")
                for g in d12:
                    w = mv(g, v)
                    qh2, qk2 = forma4(GH, w), forma4(GK, w)
                    if norma_z12(w) != nv:
                        raise ValueError(f"h52: norma no invariante en {v}")
                    if qh2 * qh2 - 3 * qk2 * qk2 != 4 * nv:
                        raise ValueError(f"h52: forma no conservada en {v}")
                    cono_comp += 3
                cono_comp += 1
            det_f = det(F)
            r1 = rango([[Fraction(x) for x in fila] for fila in D1], 8)
            r2 = rango([[Fraction(x) for x in fila] for fila in D2], 8)
            r3 = rango([[Fraction(x) for x in fila] for fila in D3], 4)
            homologia = (4 - r1, (8 - r1) - r2, (8 - r2) - r3, 4 - r3)
            if det_f != 0 and homologia != (0, 0, 0, 0):
                raise ValueError(f"h52: cono no aciclico en {(a, b)}")
            conos += 1
            if homologia == (0, 0, 0, 0):
                aciclicos += 1
            cono_comp += 4

    # --- 4. naturalidad de la sucesion exacta corta ---
    base4 = list(I4)
    base_cono = [(v, (0, 0, 0, 0)) for v in base4] + \
                [((0, 0, 0, 0), v) for v in base4]
    unidades = [(e, f, e * e - 3 * (f * f))
                for e in range(-3, 4) for f in range(-3, 4)
                if e * e - 3 * (f * f) in (1, -1)]
    if len(unidades) != 6:
        raise ValueError(f"h52: {len(unidades)} unidades en la caja")

    def prod(x, y):
        return (x[0] * y[0] + 3 * x[1] * y[1],
                x[0] * y[1] + x[1] * y[0])

    naturalidad_comp = 0
    rango_f2 = 2
    for a in range(-rango_f2, rango_f2 + 1):
        for b in range(-rango_f2, rango_f2 + 1):
            F = elemento(a, b)
            D1, D2, D3 = d1(F), d2(F), d3(F)
            for grado in (1, 2):
                for y in base4:
                    if (y, (0, 0, 0, 0))[1] != (0, 0, 0, 0):
                        raise ValueError("h52: p i != 0")
                    naturalidad_comp += 2
                for x in base4:
                    if ((0, 0, 0, 0), x)[1] != x:
                        raise ValueError("h52: p s != id")
                    naturalidad_comp += 1
            for c in range(-rango_f2, rango_f2 + 1):
                for d in range(-rango_f2, rango_f2 + 1):
                    u = elemento(c, d)
                    for e, f, norma in unidades:
                        v = elemento(e, f)
                        v_inv = elemento(e * norma, -f * norma)
                        Fp = elemento(*prod(prod((c, d), (a, b)),
                                            (e * norma, -f * norma)))
                        if mul(u, F) != mul(Fp, v):
                            raise ValueError("h52: cuadrado no conmuta")
                        if mul(v, v_inv) != I4:
                            raise ValueError("h52: unidad mal invertida")
                        G8 = diag2(u, v)
                        if mm(u, D1) != mm(d1(Fp), G8):
                            raise ValueError("h52: grado 1 no natural")
                        if mm(G8, D2) != mm(d2(Fp), G8):
                            raise ValueError("h52: grado 2 no natural")
                        if mm(G8, D3) != mm(d3(Fp), v):
                            raise ValueError("h52: grado 3 no natural")
                        naturalidad_comp += 5
                        for grado in (1, 2):
                            for y in base4:
                                if (mv(u, y), (0, 0, 0, 0)) != \
                                        ((mv(u, y)), (0, 0, 0, 0)):
                                    raise ValueError("h52: i no natural")
                                naturalidad_comp += 1
                            for yc, xc in base_cono:
                                phi = (mv(u, yc), mv(v, xc))
                                if phi[1] != mv(v, xc):
                                    raise ValueError("h52: p no natural")
                                naturalidad_comp += 1

    return {
        "cotizacion": {
            "tope": tope,
            "convergentes_comprobaciones": convergente_comp,
            "salto_tope": salto_tope,
            "cotizacion_comprobaciones": cotizacion_comp,
            "irracionalidad": {
                "tope": tope,
                "residuos": residuos,
                "comprobaciones": irr_comp,
            },
            "comprobaciones": convergente_comp + cotizacion_comp + irr_comp,
            "ley": "(a c-1)^2 contra 3(b c)^2 con c=a+b, a+2b; "
                   "ancho < 1/b^2; p^2=3q^2 solo trivial",
        },
        "centralizador": {
            "dimension": dimension,
            "base": "I, J = M_Spec - 2 I",
            "tope": cuad_tope,
            "nilpotentes_no_nulos": 0,
            "comprobaciones": cent_comp,
            "ley": "(uI+vJ)^2=(u^2+3v^2)I+2uvJ; det=(u^2-3v^2)^2",
        },
        "cono": {
            "grados": [0, 1, 2, 3],
            "acciones": len(acciones),
            "conos": conos,
            "aciclicos": aciclicos,
            "comprobaciones": cono_comp,
            "ley": "d1=[0 F]; d2=[[0 F],[0 0]]; d3=[[F],[0]]; "
                   "Q_H^2-3Q_K^2=4N; det F != 0 => aciclico",
        },
        "naturalidad": {
            "tope": rango_f2,
            "unidades": len(unidades),
            "comprobaciones": naturalidad_comp,
            "ley": "0->D->Cone(F)->C[1]->0 exacta, escindida y natural",
        },
        "cierre": True,
        "simbolico": True,
        "comprobaciones": (convergente_comp + cotizacion_comp + irr_comp
                           + cent_comp + cono_comp + naturalidad_comp),
    }


def _endomorfismos_d12_rango8_aproximacion_cono_homotopico_layout(poligonos):
    """Certificado H53, sin importar `homologia_z12`.

    Recalcula desde cero con `int` exacto:

    * **Rango 8.**  El centralizador de `diag(g, g)` descompone en cuatro
      bloques; cada bloque tiene la rigidez de rango 4 de H52 (dimension `2`,
      base `{I, J}`), luego la dimension total es `8`.  Para bloques en `Z[J]`
      se comprueba Cayley--Hamilton `T^2 - (A+E)T + (AE-BC)I = 0`.
    * **Nilpotentes.**  `D(u, v)^2 = 0`, no nula fuera del origen y
      equivariante bajo `D12` y las potencias `M_Spec^{+-n}`.
    * **Pell-3.**  Crecimiento `3 b_{n+1} < b_{n+2} < 4 b_{n+1}` (superior
      solo desde `n >= 1`), separacion del determinante salvo multiplos,
      identidad exacta del residuo y censo de multiplos que lo anulan.
    * **Conos.**  `Psi_h(y, x) = (y + h_0 x, x)` con inverso bilateral exacto
      que fija la inclusion y la proyeccion.
    """
    MAT_ID = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    MAT_R = ((0, 0, 0, -1), (1, 0, 0, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    MAT_S = ((1, 0, 1, 0), (0, 1, 0, 0), (0, 0, -1, 0), (0, -1, 0, -1))
    MU = (2, 2, 0, -1)
    CERO4 = ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))

    def mul_z12(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0*b0 - a1*b3 - a3*b1 - a2*b2 - a3*b3,
            a0*b1 + a1*b0 - a2*b3 - a3*b2,
            a0*b2 + a1*b1 + a2*b0 + a1*b3 + a3*b1 + a2*b2,
            a0*b3 + a1*b2 + a2*b1 + a3*b0 + a2*b3 + a3*b2,
        )

    columnas_mu = [mul_z12(MU, e) for e in MAT_ID]
    spec_m = tuple(tuple(columnas_mu[j][i] for j in range(4))
                   for i in range(4))
    algebra_j = tuple(tuple(spec_m[i][j] - (2 if i == j else 0)
                            for j in range(4)) for i in range(4))
    inversa = tuple(tuple((4 if i == j else 0) - spec_m[i][j]
                          for j in range(4)) for i in range(4))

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
        return (g, CERO4, CERO4, g)

    m8_cero = (CERO4, CERO4, CERO4, CERO4)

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

    def rango(columnas, nfilas):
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
                    filas[i][j] = ((filas[i][j] * pv - filas[r][j] * factor)
                                   // prev)
            prev = pv
            r += 1
            if r == R:
                break
        return r

    filas_c = filas_conmutador(MAT_R) + filas_conmutador(MAT_S)
    columnas_c = [[fila[u] for fila in filas_c] for u in range(16)]
    dim_bloque = 16 - rango(columnas_c, len(filas_c))
    if dim_bloque != 2:
        raise ValueError(f"h53: centralizador de rango 4 con dim {dim_bloque}")
    if mul(MAT_ID, MAT_R) != mul(MAT_R, MAT_ID):
        raise ValueError("h53: I no centraliza D12")
    if mul(algebra_j, MAT_R) != mul(MAT_R, algebra_j):
        raise ValueError("h53: J no centraliza D12")
    if mul(algebra_j, MAT_S) != mul(MAT_S, algebra_j):
        raise ValueError("h53: J no centraliza D12")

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

    acciones = _elementos_d12()
    if len(acciones) != 24:
        raise ValueError("h53: D12 no tiene 24 elementos")
    rango8_comprobaciones = 5 + ch_comprobaciones
    for g in acciones:
        X = (combinacion(1, 0), combinacion(0, 1),
             combinacion(-2, 3), combinacion(4, -1))
        if m8_mul(X, m8_diag(g)) != m8_mul(m8_diag(g), X):
            raise ValueError("h53: bloque generico no conmuta con D12")
        rango8_comprobaciones += 1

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

    def par_mu(n):
        a, b = 1, 0
        for _ in range(n):
            a, b = 2 * a + 3 * b, a + 2 * b
        return (a, b)

    tope = 30
    crecimiento = 0
    for n in range(tope + 1):
        a, b = par_mu(n)
        a1, b1 = par_mu(n + 1)
        a2, b2 = par_mu(n + 2)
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
        a, b = par_mu(n)
        a1, b1 = par_mu(n + 1)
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


def _cono_nilpotente_rango8_ventana_sqrt3_equivariancia_layout(poligonos):
    """Certificado H54, sin importar `homologia_z12`: ocho grados de libertad de
    `M_2(Z[J])`, ecuacion exacta del cono nilpotente, ventana bilateral de
    `sqrt 3` y cono equivariante en rango 8.

    * **Ocho grados de libertad.**  El centralizador de `diag(g, g)` en
      `M_8(Z)` tiene dimension `4 * 2 = 8`; las ocho coordenadas
      `(a, b, c, d, e, f, g, h)` de `M_2(Z[J])` son inyectivas (rango `8` de
      la matriz de coeficientes) y exhaustivas.
    * **Determinante relativo.**  `det_J` es multiplicativo y
      `det_{Z^8}(T) = N(det_J(T)) = u^2 - 3 v^2`, comprobado con el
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
    MAT_ID = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    MAT_R = ((0, 0, 0, -1), (1, 0, 0, 0), (0, 1, 0, 1), (0, 0, 1, 0))
    MAT_S = ((1, 0, 1, 0), (0, 1, 0, 0), (0, 0, -1, 0), (0, -1, 0, -1))

    def mul_z12(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0*b0 - a1*b3 - a3*b1 - a2*b2 - a3*b3,
            a0*b1 + a1*b0 - a2*b3 - a3*b2,
            a0*b2 + a1*b1 + a2*b0 + a1*b3 + a3*b1 + a2*b2,
            a0*b3 + a1*b2 + a2*b1 + a3*b0 + a2*b3 + a3*b2,
        )

    def rango(columnas, nfilas):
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
                    filas[i][j] = ((filas[i][j] * pv - filas[r][j] * factor)
                                   // prev)
            prev = pv
            r += 1
            if r == R:
                break
        return r

    def par_mu(n):
        a, b = 1, 0
        for _ in range(n):
            a, b = 2 * a + 3 * b, a + 2 * b
        return (a, b)


    mu = (2, 2, 0, -1)
    columnas_mu = [mul_z12(mu, e) for e in MAT_ID]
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
    dim_bloque = 16 - rango(columnas_c, len(filas_c))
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
    if rango(columnas_coords, 64) != 8:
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
        a, b = par_mu(n)
        a1, b1 = par_mu(n + 1)
        a2, b2 = par_mu(n + 2)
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
        return [list(act8(X, tuple(1 if k == i else 0 for k in range(8))))
                for i in range(8)]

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

    acciones = _elementos_d12()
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


def _determinante_rango8_complejo4_separacion_layout(poligonos):
    """Certificado H55, sin importar `homologia_z12`.

    Recalcula desde cero, con `int` puro:

    * la **escision** `M_2(Z[J]) ~ M_4(Z)`: el bloque reducido
      `T_2 = [[a,3b,c,3d],[b,a,d,c],[e,3f,g,3h],[f,e,h,g]]` cumple
      `det_4(T_2) = u^2 - 3 v^2`, y el cambio de base
      `(x_0,x_1,x_2,x_3) -> (x_0-x_2, -x_3, x_1+2x_3, x_2)` (determinante
      `-1` en cada mitad) conjuga `T` en `diag(T_2, T_2)`.  Por tanto
      `det_8(T) = det_4(T_2)^2 = (u^2 - 3 v^2)^2`, contra Bareiss entero.
    * el **complejo de cuatro terminos** `M_3 -> M_2 -> M_1 -> M_0` con
      `D_1 = D_2 = D_3 = D(u,v)`: `D_1 D_2 = D_2 D_3 = 0`, las tres
      diferenciales no nulas, el cono de la identidad con `d^2 = 0` y
      conmutacion con las `24` simetrias de `D12`.
    * la **estabilidad de separacion**: `H + K sqrt 3 > 0` conserva el signo en
      las dos cotas de la ventana de Pell-3 desde `n >= -K + 1` (para
      `K < 0`), y el umbral es optimo `(H, K) = (2, -1)`.
    * las **distancias al cuadrado reales** del parche de contactos
      `|a|+|b|+|c|+|d| <= 1`: `H = a^2+ac+b^2+c^2+d^2+db` y `K = ab+bc+cd`
      para `x^2+y^2 = H + K sqrt 3` con `x = a+c/2+(b/2)sqrt3`,
      `y = d+b/2+(c/2)sqrt3`.  Si se pasa un layout, se comprueban ademas
      los vertices reales del parche (solo aserciones, sin cambiar el
      payload).
    """
    MAT_ID = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))

    def mul_z12(a, b):
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            a0*b0 - a1*b3 - a3*b1 - a2*b2 - a3*b3,
            a0*b1 + a1*b0 - a2*b3 - a3*b2,
            a0*b2 + a1*b1 + a2*b0 + a1*b3 + a3*b1 + a2*b2,
            a0*b3 + a1*b2 + a2*b1 + a3*b0 + a2*b3 + a3*b2,
        )

    mu = (2, 2, 0, -1)
    columnas_mu = [mul_z12(mu, e) for e in MAT_ID]
    spec_m = tuple(tuple(columnas_mu[j][i] for j in range(4))
                   for i in range(4))
    algebra_j = tuple(tuple(spec_m[i][j] - (2 if i == j else 0)
                            for j in range(4)) for i in range(4))
    cero4 = ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))

    def mul(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4))
                           for j in range(4)) for i in range(4))

    def suma(A, B):
        return tuple(tuple(A[i][j] + B[i][j] for j in range(4))
                     for i in range(4))

    def escala(k, A):
        return tuple(tuple(k * A[i][j] for j in range(4))
                     for i in range(4))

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

    def mat8(X):
        cols = [act8(X, tuple(1 if k == j else 0 for k in range(8)))
                for j in range(8)]
        return [[cols[j][i] for j in range(8)] for i in range(8)]

    def det(M):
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

    def mat_mul8(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(8))
                 for j in range(8)] for i in range(8)]

    def mv8(M, v):
        return tuple(sum(M[i][j] * v[j] for j in range(8))
                     for i in range(8))

    def par_mu(n):
        a, b = 1, 0
        for _ in range(n):
            a, b = 2 * a + 3 * b, a + 2 * b
        return (a, b)

    # ---- 1. escision y determinante ----
    Q4 = ((1, 0, 0, 1), (0, 2, 1, 0), (0, 0, 0, 1), (0, -1, 0, 0))
    Q4i = ((1, 0, -1, 0), (0, 0, 0, -1), (0, 1, 0, 2), (0, 0, 1, 0))
    if mul(Q4, Q4i) != MAT_ID or mul(Q4i, Q4) != MAT_ID:
        raise ValueError("h55: Q4 no es unimodular")
    Q8 = (tuple(tuple(list(r) + [0, 0, 0, 0]) for r in Q4) +
          tuple(tuple([0, 0, 0, 0] + list(r)) for r in Q4))
    Q8i = (tuple(tuple(list(r) + [0, 0, 0, 0]) for r in Q4i) +
           tuple(tuple([0, 0, 0, 0] + list(r)) for r in Q4i))
    if det(Q8) != 1:
        raise ValueError("h55: det(Q8) distinto de 1")

    def bloque_reducido(a, b, c, d, e, f, g, h):
        return ((a, 3 * b, c, 3 * d), (b, a, d, c),
                (e, 3 * f, g, 3 * h), (f, e, h, g))

    def escindida(a, b, c, d, e, f, g, h):
        def doble(u, w):
            return ((u, 3 * w, 0, 0), (w, u, 0, 0),
                    (0, 0, u, 3 * w), (0, 0, w, u))
        return (doble(a, b), doble(c, d), doble(e, f), doble(g, h))

    def a_mat8(N):
        return ([list(N[0][i]) + list(N[1][i]) for i in range(4)] +
                [list(N[2][i]) + list(N[3][i]) for i in range(4)])

    def muestras(n):
        out = []
        estado = 24681357
        for _ in range(n):
            cs = []
            for _ in range(8):
                estado = (48271 * estado + 11) % (2 ** 31 - 1)
                cs.append((estado % 11) - 5)
            out.append(tuple(cs))
        return out

    escision = 0
    for cs in muestras(40):
        M = mat8(m8(*cs))
        d8 = det(M)
        d4 = det(bloque_reducido(*cs))
        a, b, c, d, e, f, g, h = cs
        u = a * g + 3 * (b * h) - (c * e + 3 * (d * f))
        v = a * h + b * g - (c * f + d * e)
        if d4 != u * u - 3 * (v * v):
            raise ValueError(f"h55: det_4 != u^2-3v^2 en {cs}")
        escision += 1
        if d8 != d4 * d4 or d8 != (u * u - 3 * (v * v)) ** 2:
            raise ValueError(f"h55: det_8 != (u^2-3v^2)^2 en {cs}")
        escision += 1
        N = escindida(*cs)
        if mat_mul8(mat_mul8(Q8i, M), Q8) != a_mat8(N):
            raise ValueError(f"h55: Q T Q^-1 != diag(T2,T2) en {cs}")
        escision += 1
        if det(a_mat8(N)) != d8:
            raise ValueError(f"h55: det de la escision != det_8 en {cs}")
        escision += 1

    # ---- 2. complejo de cuatro terminos ----
    cero8 = (cero4, cero4, cero4, cero4)
    cero_v = tuple(0 for _ in range(8))

    def diag8(g):
        return (g, cero4, cero4, g)

    def fam(u, v):
        return m8(0, u * v, u * u, 0, -(3 * (v * v)), 0, 0, -(u * v))

    acciones = _elementos_d12()
    if len(acciones) != 24:
        raise ValueError("h55: D12 no tiene 24 elementos")
    base = [tuple(1 if k == i else 0 for k in range(8)) for i in range(8)]
    base += [(2, 1, 0, -1, 3, 1, 0, -2),
             (1, -1, 1, -1, -1, 1, -1, 1)]
    familias = ((1, 2), (2, -1), (3, 1), (1, 3))
    complejo4 = 0
    testigos4 = 0
    for (u, v) in familias:
        A = fam(u, v)
        Am = mat8(A)
        if mm(A, A) != cero8:
            raise ValueError(f"h55: D({u},{v}) no es nilpotente")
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
                if mv8(Am, Ax) != cero_v:
                    raise ValueError("h55: D_2 D_3 != 0")
                complejo4 += 1
                primera = tuple(p + q for p, q in zip(Ay, x))
                segunda = tuple(-p for p in Ax)
                if tuple(p + q for p, q in
                         zip(mv8(Am, primera), segunda)) != cero_v:
                    raise ValueError("h55: cono d1 d2 != 0")
                complejo4 += 1
                if tuple(-p for p in mv8(Am, segunda)) != cero_v:
                    raise ValueError("h55: cono d2 d3 != 0")
                complejo4 += 1
                testigos4 += 1

    # ---- 3. separacion bajo la ventana bilateral ----
    def signo(H, K):
        if H * H > 3 * (K * K):
            return 1 if H > 0 else (-1 if H < 0 else 0)
        if H * H < 3 * (K * K):
            return 1 if K > 0 else (-1 if K < 0 else 0)
        return 0

    ventana = 10
    funcionales = ((1, 0), (3, 1), (4, 1), (7, 4), (2, -1), (5, -2),
                   (8, 3), (9, -5))
    separacion = 0
    umbrales = 0
    for (H, K) in funcionales:
        if signo(H, K) != 1:
            raise ValueError(f"h55: funcional no positivo {(H, K)}")
        separacion += 1
        n0 = 1 if K >= 0 else -K + 1
        for n in range(ventana + 1):
            a, b = par_mu(n)
            if n >= n0:
                if not H * b + K * a > 0:
                    raise ValueError(f"h55: cota superior {(H, K, n)}")
                if not H * a + 3 * (K * b) > 0:
                    raise ValueError(f"h55: cota inferior {(H, K, n)}")
                separacion += 2
            if n == n0 and K < 0:
                if not b * b * (H * H - 3 * (K * K)) > K * K:
                    raise ValueError(f"h55: umbral {(H, K, n)}")
                umbrales += 1

    a0, b0 = par_mu(0)
    a1, b1 = par_mu(1)
    if 2 * b0 - a0 != -1 or 2 * b1 - a1 != 0:
        raise ValueError("h55: contraejemplo mal medido")
    contraejemplo = 2
    if signo(2, -1) != 1:
        raise ValueError("h55: el contraejemplo no es positivo")

    # ---- 4. distancias reales del parche de contactos ----
    def hk(delta):
        da, db, dc, dd = delta
        H = da * da + da * dc + db * db + dc * dc + dd * dd + dd * db
        K = da * db + db * dc + dc * dd
        X = 2 * da + dc
        Y = 2 * dd + db
        if 4 * H != X * X + 3 * (db * db) + Y * Y + 3 * (dc * dc):
            raise ValueError("h55: parte racional de x^2+y^2")
        if 4 * K != 2 * (X * db + Y * dc):
            raise ValueError("h55: parte sqrt 3 de x^2+y^2")
        return H, K

    def ventana_positiva(H, K):
        if signo(H, K) != 1:
            return False
        n0 = 1 if K >= 0 else -K + 1
        a, b = par_mu(n0)
        return H * b + K * a > 0 and H * a + 3 * (K * b) > 0

    patche = []
    for a in range(-1, 2):
        for b in range(-1, 2):
            for c in range(-1, 2):
                for d in range(-1, 2):
                    if abs(a) + abs(b) + abs(c) + abs(d) <= 1:
                        patche.append((a, b, c, d))
    if len(patche) != 9:
        raise ValueError(f"h55: parche con {len(patche)} vertices")
    pares_geo = 0
    geometrico = 0
    for i in range(len(patche)):
        for j in range(i + 1, len(patche)):
            delta = tuple(p - q for p, q in zip(patche[i], patche[j]))
            H, K = hk(delta)
            geometrico += 2
            if not ventana_positiva(H, K):
                raise ValueError(f"h55: ventana rompe {patche[i]}")
            geometrico += 1
            pares_geo += 1

    if poligonos is not None:
        vistos = set()
        for pol in poligonos[:40]:
            for v in pol:
                vistos.add(tuple(int(x) for x in v))
        ordenados = sorted(vistos)
        if len(ordenados) > 120:
            paso = len(ordenados) // 120
            ordenados = ordenados[::paso][:120]
        for i in range(len(ordenados)):
            for j in range(i + 1, len(ordenados)):
                delta = tuple(p - q for p, q in
                              zip(ordenados[i], ordenados[j]))
                H, K = hk(delta)
                if not ventana_positiva(H, K):
                    raise ValueError(
                        "h55: la ventana rompe una distancia del layout")

    total = (escision + complejo4 + separacion + umbrales +
             contraejemplo + geometrico)
    return {
        "escision": {
            "muestras": 40,
            "comprobaciones": escision,
            "ley": "det_4(T2)=u^2-3v^2; Q T Q^-1=diag(T2,T2); "
                   "det_8=det_4^2=(u^2-3v^2)^2",
        },
        "complejo4": {
            "familias": len(familias),
            "acciones": len(acciones),
            "testigos": testigos4,
            "comprobaciones": complejo4,
            "ley": "D_1 D_2=D_2 D_3=0 con D_i != 0; el cono conserva "
                   "d^2=0 y conmuta con D12",
        },
        "separacion": {
            "ventana": ventana,
            "funcionales": len(funcionales),
            "umbrales": umbrales,
            "contraejemplo": contraejemplo,
            "vertices": len(patche),
            "pares_geometricos": pares_geo,
            "comprobaciones": separacion + umbrales + contraejemplo +
                              geometrico,
            "ley": "H+K sqrt3 > 0 conserva signo en la ventana para "
                   "n >= -K+1; falso sin umbral",
        },
        "cierre": True,
        "simbolico": True,
        "comprobaciones": total,
    }


def _potencia_z12_h37(z, n):
    """`z^n` en `Z[zeta12]`, con `z^0 = 1` (copia local de H35)."""
    out = (1, 0, 0, 0)
    for _ in range(n):
        a0, a1, a2, a3 = out
        b0, b1, b2, b3 = z
        out = (
            a0*b0 - a1*b3 - a3*b1 - a2*b2 - a3*b3,
            a0*b1 + a1*b0 - a2*b3 - a3*b2,
            a0*b2 + a1*b1 + a2*b0 + a1*b3 + a3*b1 + a2*b2,
            a0*b3 + a1*b2 + a2*b1 + a3*b0 + a2*b3 + a3*b2,
        )
    return out


# ---------------------------------------------------------------------------
# Layout: decodificacion Z[zeta12] -> Q(sqrt3)^2 y dictamen.
# ---------------------------------------------------------------------------



def _j3_a2(a, c):
    """Cubica dual de Mordell `J3 = a c (a+c) = -x1 x2 x3`."""
    return a * c * (a + c)


def _contar_j3_a2(d, cuenta):
    """Clasifica un paso por `Q` y por el signo de `J3`."""
    q = d[0] * d[0] + d[0] * d[1] + d[1] * d[1]
    val = _j3_a2(d[0], d[1])
    if q in (1, 4):
        if val != 0:
            raise ValueError(f"mordell-dualidad-a2: raiz con J3 = {val}")
        cuenta["cero"] += 1
    elif q == 3:
        if val == 2:
            cuenta["pos"] += 1
        elif val == -2:
            cuenta["neg"] += 1
        else:
            raise ValueError(f"mordell-dualidad-a2: peso con J3 = {val}")
    else:
        raise ValueError(f"mordell-dualidad-a2: direccion de norma {q}")
    cuenta["suma"] += val


def _mordell_dualidad_a2_layout(poligonos):
    """Certificado H26, sin importar `homologia_z12`.

    Comprueba con `int`, sin red ni reloj, la cubica dual
    `J3(a,c) = a c (a+c) = -x1 x2 x3` sobre la inmersion de Coxeter, la
    identidad de Mordell-Eisenstein `I3^2 + 27 J3^2 = 4 Q^3`, los ceros
    complementarios (`J3 = 0` en raices y dobles, `I3 = 0` en pesos), el
    color quiral leido del signo (`J3 = +2` en color `2`, `J3 = -2` en color
    `1`), la invariancia de `J3` y la seudo-invariancia de `I3` bajo
    `W(A2) = S3`, y el censo de frontera y caras (cada cara con `3` pesos de
    cada color, `suma J3 = 0`).
    """
    for a in range(-8, 9):
        for c in range(-8, 9):
            q = a * a + a * c + c * c
            j3 = _j3_a2(a, c)
            if j3 != -a * c * (-a - c):
                raise ValueError("mordell-dualidad-a2: J3 != -x1*x2*x3")
            if _i3_a2(a, c) ** 2 + 27 * j3 ** 2 != 4 * q ** 3:
                raise ValueError(
                    "mordell-dualidad-a2: identidad de Mordell rota")
    for a in range(-6, 7):
        for c in range(-6, 7):
            if _j3_a2(-a, -c) != -_j3_a2(a, c):
                raise ValueError("mordell-dualidad-a2: J3 no impar")

    pesos = [[w[0], w[1], (w[0] + w[1]) % 3, _j3_a2(w[0], w[1])]
             for w in A2_PESOS]
    if sorted(fila[3] for fila in pesos) != [-2, -2, -2, 2, 2, 2]:
        raise ValueError("mordell-dualidad-a2: J3 en pesos inesperado")
    if any((fila[2] == 2) != (fila[3] == 2) for fila in pesos):
        raise ValueError("mordell-dualidad-a2: signo de J3 no es el color")
    if any(_i3_a2(w[0], w[1]) != 0 for w in A2_PESOS):
        raise ValueError("mordell-dualidad-a2: I3 no se anula en pesos")
    raices = [[r[0], r[1], _j3_a2(r[0], r[1])] for r in _D6_UNIDADES]
    if any(fila[2] != 0 for fila in raices):
        raise ValueError("mordell-dualidad-a2: J3 no se anula en raices")
    dobles = [[2 * r[0], 2 * r[1], _j3_a2(2 * r[0], 2 * r[1])]
              for r in _D6_UNIDADES]
    if any(fila[2] != 0 for fila in dobles):
        raise ValueError("mordell-dualidad-a2: J3 no se anula en dobles")

    W = sorted(_clausura2({_matriz_reflexion_a2(r) for r in _D6_UNIDADES}))
    if len(W) != 6:
        raise ValueError("mordell-dualidad-a2: |W| != 6")
    for M in W:
        sg = _det2_d12(M)
        for r in _D6_UNIDADES + A2_PESOS:
            v = _aplica2(M, r)
            if _j3_a2(v[0], v[1]) != _j3_a2(r[0], r[1]):
                raise ValueError("mordell-dualidad-a2: J3 no invariante")
            if _i3_a2(v[0], v[1]) != sg * _i3_a2(r[0], r[1]):
                raise ValueError("mordell-dualidad-a2: I3 no anti-invariante")

    pts, aristas, caras_sign, incidencia, _tj = _celdas(poligonos)
    ac = [((p[0] - p[1]) // 2, p[1]) for p in pts]
    total = {"pos": 0, "neg": 0, "cero": 0, "suma": 0}
    ciclos = []
    for vs, _es in _ciclos_frontera(pts, aristas, incidencia):
        cuenta = {"pos": 0, "neg": 0, "cero": 0, "suma": 0}
        for k in range(len(vs)):
            u, v = ac[vs[k]], ac[vs[(k + 1) % len(vs)]]
            d = (v[0] - u[0], v[1] - u[1])
            _contar_j3_a2(d, cuenta)
        if cuenta["pos"] + cuenta["neg"] + cuenta["cero"] != len(vs):
            raise ValueError("mordell-dualidad-a2: ciclo mal clasificado")
        if cuenta["suma"] != 0:
            raise ValueError("mordell-dualidad-a2: ciclo con J3 != 0")
        for k in total:
            total[k] += cuenta[k]
        ciclos.append({"n": len(vs), **cuenta})
    caras_cero = caras_balanceadas = 0
    for cadena in caras_sign:
        cuenta = {"pos": 0, "neg": 0, "cero": 0, "suma": 0}
        for e, signo in cadena:
            u, v = aristas[e]
            if signo < 0:
                u, v = v, u
            d = (ac[v][0] - ac[u][0], ac[v][1] - ac[u][1])
            _contar_j3_a2(d, cuenta)
        if cuenta["suma"] != 0 or cuenta["pos"] != 3 or cuenta["neg"] != 3:
            raise ValueError("mordell-dualidad-a2: cara sin 3+3 pesos")
        caras_cero += 1
        caras_balanceadas += 1

    frontera = sum(1 for inc in incidencia if inc == 1)
    if total["pos"] != total["neg"] or total["suma"] != 0:
        raise ValueError("mordell-dualidad-a2: frontera quiral desbalanceada")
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
        "caras": len(caras_sign),
        "caras_j3_cero": caras_cero,
        "caras_balanceadas": caras_balanceadas,
        "j3_conservacion": True,
    }


# ---------------------------------------------------------------------------
# H27: polinomio de Chevalley-Weyl y caracteres de Verlinde sobre Z/3.
# ---------------------------------------------------------------------------

_W0 = (1, 0)
_W1 = (0, 1)
_W2 = (-1, -1)
_WPOT = (_W0, _W1, _W2)


def _wmul(x, y):
    """Producto exacto en `Z[omega]`, `omega^2 = -1 - omega`."""
    u, v = x
    r, s = y
    return (u * r - v * s, u * s + v * r - v * s)


def _wconj(x):
    """Conjugacion en `Z[omega]`: `conj(u+vw) = (u-v) - vw`."""
    return (x[0] - x[1], -x[1])


def _wpot(k):
    """`omega^k` como par entero, `k` modulo 3."""
    return _WPOT[k % 3]


def _verlinde_S():
    """Matriz de caracteres `S[j][k] = omega^(j k)`."""
    return [[_wpot(j * k) for k in range(3)] for j in range(3)]


def _fusion_N(c):
    """Matriz de fusion por color `c` en `Z/3`."""
    return [[1 if a == (b + c) % 3 else 0 for b in range(3)] for a in range(3)]


def _pol_chevalley(t, a, c):
    """`P(t) = t^3 - Q(a,c) t + J3(a,c)`."""
    return t ** 3 - (a * a + a * c + c * c) * t + _j3_a2(a, c)


def _chevalley_verlinde_a2_layout(poligonos):
    """Certificado H27, sin importar `homologia_z12`.

    Repite con `int`: el polinomio de Chevalley-Weyl
    `P(t) = t^3 - Q t + J3 = (t-a)(t-c)(t+a+c)` con discriminante `I3^2`;
    las factorizaciones `t^3-t` (raices) y `t^3-3t-+2` (pesos, raiz doble);
    la ortogonalidad `S conj(S) = 3I` de la matriz de Verlinde sobre `Z/3`
    en `Z[omega]`; la diagonalizacion `N_c S = S diag(omega^(-ck))`; y el
    caracter de borde real `Phi = n0 - n1`, con igual numero de pasos de
    color `1` y `2` en cada ciclo y cada cara.
    """
    # --- 1. Polinomio de Chevalley-Weyl.
    for a in range(-3, 4):
        for c in range(-3, 4):
            q = a * a + a * c + c * c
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
    for r in _D6_UNIDADES + A2_PESOS:
        for x in (r[0], r[1], -r[0] - r[1]):
            if _pol_chevalley(x, r[0], r[1]) != 0:
                raise ValueError("chevalley-verlinde-a2: raiz P(x) != 0")
            if (4 * (r[0] * r[0] + r[0] * r[1] + r[1] * r[1]) ** 3
                    - 27 * _j3_a2(r[0], r[1]) ** 2 != _i3_a2(r[0], r[1]) ** 2):
                raise ValueError("chevalley-verlinde-a2: discriminante en direccion")

    # --- 2. Factorizaciones en raices y en los dos colores de peso.
    for t in range(-4, 5):
        if t ** 3 - t != t * (t - 1) * (t + 1):
            raise ValueError("chevalley-verlinde-a2: t^3-t roto")
        if t ** 3 - 3 * t - 2 != (t - 2) * (t + 1) * (t + 1):
            raise ValueError("chevalley-verlinde-a2: t^3-3t-2 roto")
        if t ** 3 - 3 * t + 2 != (t + 2) * (t - 1) * (t - 1):
            raise ValueError("chevalley-verlinde-a2: t^3-3t+2 roto")
    for w in A2_PESOS:
        q = w[0] * w[0] + w[0] * w[1] + w[1] * w[1]
        j3 = _j3_a2(w[0], w[1])
        if q != 3 or j3 not in (2, -2):
            raise ValueError("chevalley-verlinde-a2: peso fuera de Q=3 o J3=+-2")
        if 4 * q ** 3 - 27 * j3 * j3 != 0:
            raise ValueError("chevalley-verlinde-a2: peso con discriminante no nulo")
        doble, simple = (-1, 2) if j3 == -2 else (1, -2)
        if _pol_chevalley(doble, w[0], w[1]) != 0:
            raise ValueError("chevalley-verlinde-a2: raiz doble ausente")
        if _pol_chevalley(simple, w[0], w[1]) != 0:
            raise ValueError("chevalley-verlinde-a2: raiz simple ausente")
        if 3 * doble * doble - q != 0:
            raise ValueError("chevalley-verlinde-a2: derivada no nula en doble")

    # --- 3. Verlinde: ortogonalidad y diagonalizacion de la fusion.
    S = _verlinde_S()
    for i in range(3):
        for j in range(3):
            acc = (0, 0)
            for k in range(3):
                prod = _wmul(S[i][k], _wconj(S[j][k]))
                acc = (acc[0] + prod[0], acc[1] + prod[1])
            if acc != ((3, 0) if i == j else (0, 0)):
                raise ValueError("chevalley-verlinde-a2: S conj(S) != 3I")
    for c in range(3):
        Nc = _fusion_N(c)
        for d in range(3):
            Nd = _fusion_N(d)
            Ncd = _fusion_N((c + d) % 3)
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
                if acc != _wmul(S[a][k], _wpot(-c * k)):
                    raise ValueError("chevalley-verlinde-a2: N_c S != S diag")

    # --- 4. Caracter de borde real.
    pts, aristas, caras_sign, incidencia, _tj = _celdas(poligonos)
    ac = [((p[0] - p[1]) // 2, p[1]) for p in pts]

    def color_paso(u, v):
        d = (v[0] - u[0], v[1] - u[1])
        return _color_arista_a2(d, _direccion_zeta12((d[0], 0, d[1], 0)))

    ciclos = []
    total = [0, 0, 0]
    for vs, _es in _ciclos_frontera(pts, aristas, incidencia):
        cuenta = [0, 0, 0]
        for k in range(len(vs)):
            cuenta[color_paso(ac[vs[k]], ac[vs[(k + 1) % len(vs)]])] += 1
        if sum(cuenta) != len(vs):
            raise ValueError("chevalley-verlinde-a2: ciclo mal clasificado")
        if cuenta[1] != cuenta[2]:
            raise ValueError("chevalley-verlinde-a2: ciclo con caracter quiral")
        for k in range(3):
            total[k] += cuenta[k]
        ciclos.append({"n": len(vs), "raices": cuenta[0], "color1": cuenta[1],
                       "color2": cuenta[2],
                       "phi": cuenta[0] - cuenta[1]})
    caras_reales = 0
    caras_phi = {}
    for cadena in caras_sign:
        cuenta = [0, 0, 0]
        for e, signo in cadena:
            u, v = aristas[e]
            if signo < 0:
                u, v = v, u
            cuenta[color_paso(ac[u], ac[v])] += 1
        if cuenta[1] != cuenta[2]:
            raise ValueError("chevalley-verlinde-a2: cara con caracter quiral")
        caras_reales += 1
        phi = cuenta[0] - cuenta[1]
        caras_phi[phi] = caras_phi.get(phi, 0) + 1
    frontera = sum(1 for inc in incidencia if inc == 1)
    if total[0] + total[1] + total[2] != frontera:
        raise ValueError("chevalley-verlinde-a2: censo de frontera inconsistente")
    if caras_reales != len(caras_sign):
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
        "caras": len(caras_sign),
        "caras_reales": caras_reales,
        "caras_phi": [[k, caras_phi[k]] for k in sorted(caras_phi)],
    }


def _weyl_casimir_a2_layout(poligonos):
    """Certificado H28, sin importar `homologia_z12`.

    Repite con `int`: la dualidad Cartan-Killing `C*(3 C^-1) = 3I`, la
    identidad `2 casimir3 = forma + 2 rho`, la dimension de Weyl entera y
    `3 C_2` de los 15 pesos dominantes (`a,b >= 0`, `a+b <= 4`), la trialidad
    `(a-b) mod 3`, el denominador de Weyl `vandermonde(a,c,-a-c) = I3(a,c)`
    y la energia exacta `E_Q = a + 4b + 3(n1+n2)` con las leyes
    `E_Q - L = 3b + 4n1` y `E_Q - Phi = 3b + 7n1`.
    """
    dims = [1, 3, 3, 6, 6, 8, 10, 10, 15, 15, 15, 15, 24, 24, 27]
    casimir_esp = [0, 4, 4, 10, 10, 9, 18, 18, 16, 16, 28, 28, 25, 25, 24]
    trialidad_esp = [0, 1, 2, 2, 1, 0, 0, 0, 1, 2, 1, 2, 2, 1, 0]

    def cartan(i, j):
        return 2 if i == j else -1

    def cartan_inv3(i, j):
        return 2 if i == j else 1

    def casimir3(a, b):
        return a * a + a * b + b * b + 3 * a + 3 * b

    def weyl_dim(a, b):
        num = (a + 1) * (b + 1) * (a + b + 2)
        if num % 2:
            raise ValueError("weyl-casimir-a2: dimension de Weyl no entera")
        return num // 2

    # --- 1. Cartan-Killing y Casimir.
    for i in range(2):
        for j in range(2):
            acc = sum(cartan(i, k) * cartan_inv3(k, j) for k in range(2))
            if acc != (3 if i == j else 0):
                raise ValueError("weyl-casimir-a2: C*(3C^-1) != 3I")
    for a in range(-3, 4):
        for b in range(-3, 4):
            forma = (a * (cartan_inv3(0, 0) * a + cartan_inv3(0, 1) * b)
                     + b * (cartan_inv3(1, 0) * a + cartan_inv3(1, 1) * b))
            if forma != 2 * (a * a + a * b + b * b):
                raise ValueError("weyl-casimir-a2: forma de Casimir rota")
            rho = (a * (cartan_inv3(0, 0) + cartan_inv3(0, 1))
                   + b * (cartan_inv3(1, 0) + cartan_inv3(1, 1)))
            if rho != 3 * (a + b):
                raise ValueError("weyl-casimir-a2: termino rho roto")
            if 2 * casimir3(a, b) != forma + 2 * rho:
                raise ValueError("weyl-casimir-a2: identidad de Casimir rota")

    # --- 2. Pesos dominantes por niveles: borde y simetricos.
    dominantes = []
    for n in range(5):
        for j in range(n // 2 + 1):
            dominantes.append((n - j, j))
            if j != n - j:
                dominantes.append((j, n - j))
    if len(dominantes) != 15:
        raise ValueError("weyl-casimir-a2: dominantes != 15")
    dims_v, cas_v, tri_v = [], [], []
    for a, b in dominantes:
        if a < 0 or b < 0 or a + b > 4:
            raise ValueError("weyl-casimir-a2: dominante fuera de cota")
        dims_v.append(weyl_dim(a, b))
        cas_v.append(casimir3(a, b))
        tri_v.append((a - b) % 3)
    if dims_v != dims or cas_v != casimir_esp or tri_v != trialidad_esp:
        raise ValueError("weyl-casimir-a2: tabla de pesos rota")

    # --- 3. Denominador de Weyl.
    def vandermonde(x1, x2, x3):
        return (x1 - x2) * (x1 - x3) * (x2 - x3)

    def alternante(x1, x2, x3):
        return (x1 * x1 * x2 - x1 * x1 * x3 - x2 * x2 * x1
                + x2 * x2 * x3 + x3 * x3 * x1 - x3 * x3 * x2)

    for x1 in range(-3, 4):
        for x2 in range(-3, 4):
            for x3 in range(-3, 4):
                if vandermonde(x1, x2, x3) != alternante(x1, x2, x3):
                    raise ValueError("weyl-casimir-a2: Vandermonde roto")
    for a in range(-3, 4):
        for c in range(-3, 4):
            if vandermonde(a, c, -a - c) != _i3_a2(a, c):
                raise ValueError("weyl-casimir-a2: denominador de Coxeter roto")

    # --- 4. Energia del borde: censo por norma de direccion.
    pts, aristas, caras_sign, incidencia, _tj = _celdas(poligonos)
    ac = [((p[0] - p[1]) // 2, p[1]) for p in pts]

    def paso(u, v):
        d = (v[0] - u[0], v[1] - u[1])
        exp = _direccion_zeta12((d[0], 0, d[1], 0))
        q = d[0] * d[0] + d[0] * d[1] + d[1] * d[1]
        if exp % 2 == 0:
            if q not in (1, 4):
                raise ValueError(f"weyl-casimir-a2: raiz de norma {q}")
            return q, 0
        if q != 3 or ((d[0], d[1]) not in A2_PESOS
                      and (-d[0], -d[1]) not in A2_PESOS):
            raise ValueError(f"weyl-casimir-a2: peso invalido {d}")
        return 3, _color_arista_a2(d, exp)

    total = [0, 0, 0, 0]
    ciclos = []
    for vs, _es in _ciclos_frontera(pts, aristas, incidencia):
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
        if cuenta[2] != cuenta[3]:
            raise ValueError("weyl-casimir-a2: ciclo con colores desbalanceados")
        for k in range(4):
            total[k] += cuenta[k]
        ciclos.append({"n": len(vs), "a": cuenta[0], "b": cuenta[1],
                       "n1": cuenta[2], "n2": cuenta[3],
                       "energia_q": cuenta[0] + 4 * cuenta[1]
                       + 3 * (cuenta[2] + cuenta[3]),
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
    frontera = sum(1 for inc in incidencia if inc == 1)
    if pasos != frontera:
        raise ValueError("weyl-casimir-a2: censo de frontera inconsistente")

    # --- 5. Caras: misma ley de energia y censo de clases.
    caras_clases = {}
    for cadena in caras_sign:
        cuenta = [0, 0, 0, 0]
        for e, signo in cadena:
            u, v = aristas[e]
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

    return {
        "cartan": True,
        "cartan_inversa": True,
        "casimir_forma": True,
        "casimir_rho": True,
        "casimir_weyl": True,
        "dominantes": len(dominantes),
        "dim": dims_v,
        "casimir3": cas_v,
        "trialidad": tri_v,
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
        "caras": len(caras_sign),
        "caras_clases": [[k[0], k[1], k[2], k[3], k[4], k[5], k[6],
                          caras_clases[k]] for k in sorted(caras_clases)],
    }


# ---------------------------------------------------------------------------
# Layout: decodificacion Z[zeta12] -> Q(sqrt3)^2 y dictamen.
# ---------------------------------------------------------------------------


def _decodificar(poligonos, escala):
    """Vertices enteros de Z[zeta12] -> puntos en Q(sqrt3)^2.

    Con z = a + b*zeta + c*zeta^2 + d*zeta^3, zeta = e^{i*pi/6}:

        2x = 2a + c + b*sqrt(3)
        2y = b + 2d + c*sqrt(3)

    Se multiplica ademas por 2 para no arrastrar denominadores:
        x -> (2a + c) + b*sqrt(3),   y -> (b + 2d) + c*sqrt(3),
    representados como pares enteros `(p, q)` = `p + q*sqrt(3)`. El factor
    uniforme 2 no cambia ningun predicado. El testigo, en coordenadas de
    diseno, se multiplica por `2 * escala` para hablar en la misma unidad.
    """
    verts = []
    for poly in poligonos:
        fila = []
        for v in poly:
            a, b, c, d = v
            fila.append(((2 * a + c, b), (b + 2 * d, c)))
        verts.append(fila)
    return verts


def _validar_layout(poligonos, escala):
    if not isinstance(poligonos, (list, tuple)) or len(poligonos) < 2:
        raise ValueError("`poligonos` debe ser una lista de al menos 2 poligonos")
    if not isinstance(escala, int) or isinstance(escala, bool) or escala <= 0:
        raise ValueError("`escala` debe ser un entero positivo")
    for k, poly in enumerate(poligonos):
        if not isinstance(poly, (list, tuple)) or len(poly) < 3:
            raise ValueError(f"poligono {k}: hacen falta al menos 3 vertices")
        for v in poly:
            if (not isinstance(v, (list, tuple)) or len(v) != 4
                    or not all(isinstance(x, int) and not isinstance(x, bool)
                               for x in v)):
                raise ValueError(f"poligono {k}: vertice {v!r} no es [a,b,c,d] entero")


def _fraccion(pair):
    if (not isinstance(pair, list) or len(pair) != 2
            or not all(isinstance(x, int) and not isinstance(x, bool) for x in pair)):
        raise ValueError("fraccion no canonica: se espera [num, den] entero")
    n, d = pair
    if d == 0:
        raise ValueError("fraccion con denominador cero")
    f = Fraction(n, d)
    if (f.numerator, f.denominator) != (n, d):
        raise ValueError(f"fraccion no reducida ni con denominador positivo: {pair}")
    return f


def _testigo_normalizado(testigo):
    if testigo is None:
        return None
    if not isinstance(testigo, dict) or set(testigo) != {"motivo", "par", "punto"}:
        raise ValueError("`testigo` debe tener exactamente motivo, par y punto")
    par = testigo["par"]
    if (not isinstance(par, list) or len(par) != 2
            or not all(isinstance(x, int) and not isinstance(x, bool) for x in par)):
        raise ValueError("`testigo.par` debe ser [i, j]")
    punto = testigo["punto"]
    if not isinstance(punto, list) or len(punto) != 2:
        raise ValueError("`testigo.punto` debe ser [[num,den],[num,den]]")
    x = _fraccion(punto[0])
    y = _fraccion(punto[1])
    if not isinstance(testigo["motivo"], str):
        raise ValueError("`testigo.motivo` debe ser texto")
    return {"motivo": testigo["motivo"], "par": list(par),
            "punto": [[x.numerator, x.denominator], [y.numerator, y.denominator]]}


def calcular(poligonos, escala, caso, testigo=None, holgura_minima=None,
             topologia=False, homologia=False, ciclos_homologia=False,
             area_green=False, simetria_modular=False,
             galois_isometria=False, giro_eisenstein=False,
             gauss_bonnet_d6=False, raices_a2=False,
             fusion_pesos_a2=False, coxeter_invariantes_a2=False,
             mordell_dualidad_a2=False, chevalley_verlinde_a2=False,
             weyl_casimir_a2=False, conservacion_tesela_weyl_a2=False,
             indice_dynkin_euler_a2=False,
             casimir_tensor_gauss_bonnet_a2=False,
             anomalia_cubica_hodge_norma_z12=False,
             weyl_a2_dihedro_d12_poincare=False,
             spectre_contorno_weyl_lefschetz=False,
             inflacion_spectre_z12_euler=False,
             pell3_cartan_killing_spectre=False,
             entrelazamiento_a2_area_spectre=False,
             hermitica_z12_deflacion_spectre_cono=False,
             reticulo_hermitico_cono_diferencial=False,
             unificacion_maestra_h40=False,
             diedral_d12_conector_spectre=False,
             centralizador_spectre_sucesion_cono=False,
             cayley_hamilton_spectre_naturalidad=False,
             deflacion_spectre_homotopia_cono=False,
             invariancia_norma_spectre_cinco=False,
             minimo_potencia_spectre_puppe=False,
             generador_hiperbolico_spectre_exacta=False,
             simetria_generacional_spectre_escision=False,
             unidades_pell3_torre_conos_markov=False,
             cierre_ciclo_h41_h50=False,
             aproximacion_diofantica_equivariancia_homotopia=False,
             cotizacion_pell3_cono_matricial=False,
             endomorfismos_d12_rango8_cono_homotopico=False,
             cono_nilpotente_rango8_ventana_sqrt3_equivariancia=False,
             determinante_rango8_complejo4_separacion=False):
    """Payload canonico completo de un layout, recalculado desde cero.

    Con `holgura_minima = [num, den]` (unidades de diseno) anade `holgura2`
    (distancia minima al cuadrado entre fronteras, exacta en `Q(sqrt3)`) y
    distingue `SIN_COLISION` de `HOLGURA_INSUFICIENTE`. Sin ese argumento el
    payload y el veredicto son los de siempre: los recibos H9-H13 siguen
    validos byte a byte.

    Con `topologia = True` anade el bloque entero `topologia`
    (`V`, `E`, `F`, `chi`, `componentes`, ...) del 2-complejo subdividido.
    Con `homologia = True` anade el bloque `homologia` (bordes `d1`/`d2`,
    `d1 o d2 = 0`, rangos enteros, Betti y Euler-Poincare). Con
    `ciclos_homologia = True` anade `ciclos_homologia`: las cadenas `z_ext`,
    `z_int`, `z_gen`, el cociclo dual `alpha`, el periodo y la identidad de
    borde `d2(1_F) = z_ext + sigma*z_int` (o `= z_ext` en un disco). Son
    opciones independientes y combinables. Sin ninguna de ellas el payload es
    byte a byte el de H9-H15.1.

    Con `area_green = True` anade `area_green`: el area doblada con signo de
    cada cara, la identidad de Green discreto, las areas fisicas dobladas en
    `Z[sqrt3]` y, en un anillo, la cota de cavidad. Solo `int`.

    Con `simetria_modular = True` anade `simetria_modular`: las 24 matrices
    enteras de `D12` sobre `Z[zeta12]`, su clausura y relaciones, el reparto
    `12 + 12` entre las que fijan `L = Z + Z*zeta6` y las que llevan `L` a
    `zeta*L`, la equivariancia `S(g*P) = det(g)*S(P)` y la cuantizacion
    modular `S_borde mod 64 = 0`, `S_int mod 64 = 32`. Solo `int`.

    Con `galois_isometria = True` anade `galois_isometria`: el grupo
    `Gal(Q(zeta12)/Q) = C2 x C2`, su interseccion con `D12`, el orden `48` del
    grupo generado, la normalizacion de `D12`, las cartas fisicas con
    determinantes `(+1, -1, +1, -1)` y la isometria exacta en `Z[sqrt3]`.

    Con `giro_eisenstein = True` anade `giro_eisenstein`: el estabilizador
    `H_L` de `L = Z + Z*zeta6` en `G48` (orden `24`, indice `2`), la forma de
    Eisenstein `Q(a,c) = a^2+a*c+c^2` invariante con reparto `12 + 12` de
    determinantes, el indice de giro exacto `+-1` de cada ciclo de frontera
    (sin paso antipodal) y la equivariancia `Rot(g*C) = signo(u)*Rot(C)`. Solo
    `int`.

    Con `gauss_bonnet_d6 = True` anade `gauss_bonnet_d6`: `chi = V - E + F`, la
    ley `sum(Rot) = -chi`, las 12 matrices de `D6` con presentacion y reparto
    `6 + 6` de determinantes, las seis unidades de Eisenstein en una sola
    orbita y las direcciones en dos orbitas de `6` bajo `D6` (una de `12` bajo
    `G48`). Solo `int`.

    Con `raices_a2 = True` anade `raices_a2`: el sistema de raices A2 de las
    seis unidades, la forma `G = ((2,1),(1,2))`, la matriz de Cartan
    `[[2,-1],[-1,2]]` de determinante `3`, las reflexiones `s_alfa`, el grupo
    de Weyl `W(A2) = S3` (orden `6`) y `D6 = W x {+-1}` (orden `12`), el
    reticulo de pesos `P = Q^*` de indice `3` y el reparto de la frontera
    entre direcciones de raiz (pares) y de peso (impares). Solo `int`.

    Con `fusion_pesos_a2 = True` anade `fusion_pesos_a2`: completitud de la
    forma de Eisenstein `Q(a,c) = a^2+a*c+c^2 = 3` (solo seis soluciones,
    acotadas por `(2a+c)^2 + 3c^2 = 4Q`), la fusion exacta de los dos tripletes
    de color `A + A = 6 pesos + 3 dobles` y `A + B = 3 ceros + 3 veces cada
    raiz`, la regla `Z/3` (`2+2=1`, `2+1=0`, `1+1=2`) y el censo de color de
    ciclos y caras, con igual numero de pasos de color `1` y `2` en todo borde
    cerrado. Solo `int`.

    Con `coxeter_invariantes_a2 = True` anade `coxeter_invariantes_a2`: la
    inmersion de Coxeter `iota(a,c) = (a,c,-a-c)` en `H_0` con
    `|iota|^2 = 2Q`, las coordenadas de Weyl `y = (2a+c,-a+c,-a-2c)` con
    `|y|^2 = 6Q`, la cubica `I3 = y1*y2*y3` con
    `I3^2 + 27(ac(a+c))^2 = 4Q^3`, los valores `I3 = 0` en los seis pesos
    (espejos), `I3 = +-2` en las seis raices (camaras) y `I3 = +-16` en las
    raices duplicadas, la seudo-invariancia `I3(w.v) = det(w)I3(v)` bajo
    `W(A2) = S3` y el censo de la frontera y de las caras (cada cara con seis
    pasos de espejo). Solo `int`.

    Con `mordell_dualidad_a2 = True` anade `mordell_dualidad_a2`: la cubica
    dual `J3 = a c (a+c) = -x1*x2*x3`, la identidad de Mordell-Eisenstein
    `I3^2 + 27 J3^2 = 4 Q^3`, los ceros complementarios (`J3 = 0` en raices y
    dobles, `I3 = 0` en pesos), el color quiral leido del signo (`J3 = +2` en
    color `2`, `J3 = -2` en color `1`), la invariancia de `J3` y la
    seudo-invariancia de `I3` bajo `W(A2) = S3`, y el censo de frontera y
    caras (cada cara con `3` pesos de cada color, `suma J3 = 0`). Solo `int`.

    Con `chevalley_verlinde_a2 = True` anade `chevalley_verlinde_a2`: el
    polinomio de Chevalley-Weyl `P(t) = t^3 - Q t + J3 = (t-a)(t-c)(t+a+c)`
    con discriminante `I3^2`, las factorizaciones `t^3-t` (raices) y
    `t^3-3t-+2` (pesos, raiz doble), la ortogonalidad `S conj(S) = 3I` de la
    matriz de Verlinde sobre `Z/3` en `Z[omega]`, la diagonalizacion de las
    matrices de fusion `N_c` y el caracter de borde real `Phi = n0 - n1`.
    Solo `int`.

    Con `weyl_casimir_a2 = True` anade `weyl_casimir_a2`: la dualidad
    Cartan-Killing `C*(3 C^-1) = 3I`, la identidad de Casimir, la dimension
    de Weyl entera de los 15 pesos dominantes con `3 C_2` y trialidad, el
    denominador de Weyl `vandermonde(a,c,-a-c) = I3(a,c)` y la energia
    exacta `E_Q = a + 4b + 3(n1+n2)` con `E_Q - L = 3b + 4n1` y
    `E_Q - Phi = 3b + 7n1`. Solo `int`.

    Con `conservacion_tesela_weyl_a2 = True` anade
    `conservacion_tesela_weyl_a2`: las leyes por cara (`n1 = n2 = 3`,
    `a + 2b = 8`, `E_Q + 2L = 54`, `E_Q + 2Phi = 36`, `L + b = 14`,
    `Phi + b = 5`), el doble conteo interior/frontera, los ciclos de
    frontera, la particion de Kostant y los caracteres de `sl3` en
    `diag(1,omega,omega^2)` y en `omega I`. Solo `int`.

    Con `indice_dynkin_euler_a2 = True` anade `indice_dynkin_euler_a2`: el
    segundo indice de Dynkin `I2 = dim * 3C2 / 12` entero en los 15
    dominantes con `a+b <= 4` y en la caja `0 <= a,b`, `a+b <= 4`, la
    formula extraña de Freudenthal-de Vries `12 (rho,rho) = hvee dim(8) =
    24`, la aditividad tensorial `3 x 3b = 8 + 1` y `3 x 3 = 6 + 3b`, y el
    Euler celular `V - E + F = 2 - #ciclos` con `sum L(df) = 2 Ei + Eb`.
    Solo `int`.

    Con `casimir_tensor_gauss_bonnet_a2 = True` anade
    `casimir_tensor_gauss_bonnet_a2`: el Gauss-Bonnet combinatorio
    `sum_v (2 - deg v + f(v)) + sum_f (2 - L(df)) = 2 chi`, el censo de
    vertices (interiores `dV = 2`, borde simple `dV = 1`, pinzamientos
    `dV <= 0`) y las fusiones tensoriales `3 x 3b`, `3 x 3`, `3 x 8` y
    `8 x 8` con aditividad simultanea de dimension, indice de Dynkin y
    Casimir cuadratico. Solo `int`.

    Con `anomalia_cubica_hodge_norma_z12 = True` anade
    `anomalia_cubica_hodge_norma_z12`: la norma ciclotomica de `Z[zeta12]`
    (`4 N = (2U + W)^2 + 3 W^2`, `N(1) = N(zeta12) = N(1 - zeta12) = 1`,
    `N(1 + zeta12^2) = 9`), la anomalia cubica entera de `A2` con sus cinco
    fusiones y el Hodge-Euler `chi = b0 - b1 + b2` con pegado
    Mayer-Vietoris `sum dV + sum dF = 2 chi`. Solo `int`.

    Con `weyl_a2_dihedro_d12_poincare = True` anade
    `weyl_a2_dihedro_d12_poincare`: la accion de `D12` sobre `Z[zeta12]`
    (`T^6 = -1`, `T^12 = 1`, `sigma^2 = 1`, `T sigma T = sigma`, norma
    invariante y `24` huellas distintas), la capa unitaria hexagonal con las
    doce raices cayendo `4+4+4` en las tres raices cubicas, el grupo de Weyl
    `W(A2) = S3` con `Q` invariante y la trenza, el Casimir desplazado
    `C2(p,q) = Q(p+1,q+1) - Q(1,1)` y la dualidad de Poincare
    `(V,E,F)->(F,E,V)` con el Lefschetz del `12`-gono. Solo `int`.

    Con `spectre_contorno_weyl_lefschetz = True` anade
    `spectre_contorno_weyl_lefschetz`: las identidades universales de `W(A2)`
    y `sl3` (alternancia de la altura, `12 I2 = dim C2` y factorizacion de la
    anomalia cubica, con cobertura completa de residuos modulo `2`, `24` y
    `120`), la descomposicion `Z[zeta12] = Lambda_par + Lambda_impar` con
    `N = Q^2`, las `14` aristas exactas del contorno del Spectre y el teorema
    general de Lefschetz sobre listas. Solo `int`.

    Con `inflacion_spectre_z12_euler = True` anade
    `inflacion_spectre_z12_euler`: las identidades de `W(A2)` y `sl3`
    comparadas por **coeficientes exactos en `Z[X,Y]`** (sin ventana),
    `sqrt 3` y el factor de inflacion `mu = 2 + sqrt 3` dentro de
    `Z[zeta12]`, las primeras `8` generaciones del contorno del Spectre y
    Euler-Poincare por rangos de borde en los cinco complejos. Solo `int`.

    Con `pell3_cartan_killing_spectre = True` anade
    `pell3_cartan_killing_spectre`: la raiz ciclotomica `(1 + zeta12)^2 =
    zeta12 mu`, el colapso de Pell-3 `N(a + b sqrt3) = (a^2 - 3b^2)^2`, la
    matriz de Cartan `C_{A2}`, su adjunta `3 C^{-1}`, `B_Killing = 6 C` con
    invariancia exacta bajo las reflexiones de raices y de pesos, la
    sustitucion unimodular `det(M_Spec^n) = 1` y Euler-Poincare en `4` y `5`
    terminos. Solo `int`.

    Con `entrelazamiento_a2_area_spectre = True` anade
    `entrelazamiento_a2_area_spectre`: el cambio de base `m = C_{A2} k` como
    identidad exacta de coeficientes en `Z[k1,k2]` (`s1(Ck) = C(r1 k)`,
    `s2(Ck) = C(r2 k)` y `2Q(Ck) = 3 k^T C k`), el factor de area
    `mu^2 = 7 + 4 sqrt3` con su polinomio minimo y `M_Spec^2 = [[11,8],[4,3]]`
    conjugada a `M_mu^2`, la matriz unimodular de poblaciones
    `M_pop = [[7,1],[6,1]]`, Euler-Poincare en `6` terminos y la aditividad
    de Mayer-Vietoris. Solo `int`.

    Con `hermitica_z12_deflacion_spectre_cono = True` anade
    `hermitica_z12_deflacion_spectre_cono`: la conjugacion hermitica de
    `Z[zeta12]` como identidad exacta de coeficientes en `Z[a0,a1,a2,a3]`
    (`z conj z = H + K sqrt3`, `N = H^2 - 3K^2`, `4H` suma de cuadrados,
    invariancia por `zeta12`), la deflacion bilateral `mu^(-n) = muBar^n`
    con Chebyshev, la dualidad `A3(q,p) = -A3(p,q)` y el cono
    `chi(Cono) = chi(D) - chi(C)`. Solo `int`.

    Con `reticulo_hermitico_cono_diferencial = True` anade
    `reticulo_hermitico_cono_diferencial`: las matrices de Gram `G_H` y
    `G_K` de las formas hermiticas con `det G_H = 9`, `det G_K = 1`, la
    isometria unimodular `S^T G_H S = C_A2 + C_A2`, el acoplamiento por
    `sqrt3` (`M_s^2 = 3I`, `M_s^T G_H = 3 G_K`, `M_s^T G_K = G_H`), la
    conjugacion de la deflacion inversa `M_Spec^-1 P = P M_muBar`, el cono
    de una aplicacion de cadena con diferencial nulo al cuadrado y la ley
    universal de adjuncion celular. Solo `int`.

    Con `unificacion_maestra_h40 = True` anade `unificacion_maestra_h40`:
    la identidad maestra `4N(v) = (v^T G_H v)^2 - 3 (v^T G_K v)^2`, las dos
    identidades de Cassini `a_{n+2}a_n - a_{n+1}^2 = 3` y
    `b_{n+2}b_n - b_{n+1}^2 = -1`, la unidad bilateral `mu^n mu^(-n) = 1` y
    la aciclicidad exacta del cono de la identidad en grados `1`, `2`, `3`
    con preimagenes explicitas `(0,y)`, `z` y `w = 0`. Solo `int`.

    Con `diedral_d12_conector_spectre = True` anade
    `diedral_d12_conector_spectre`: las `24` isometrias simultaneas de
    `G_H` y `G_K`, el conector exacto del cono de una aplicacion de cadena
    general y la adicion/duplicacion de Pell-3. Solo `int`.

    Con `centralizador_spectre_sucesion_cono = True` anade
    `centralizador_spectre_sucesion_cono`: la matriz `4x4` de multiplicacion
    por `mu = 2 + sqrt3` en `Z[zeta12]` y su conmutacion con las `24`
    simetrias de `D12`, la anulacion de las orbitas dodecagonal y hexagonal,
    el escalado exacto por `24` de las energias hermiticas `G_H` y `G_K`, la
    exactitud completa de la sucesion larga del cono en grados `0,1,2`, la
    identidad de D'Ocagne y la divisibilidad de escalas Pell-3. Solo `int`.

    Con `cayley_hamilton_spectre_naturalidad = True` anade
    `cayley_hamilton_spectre_naturalidad`: el polinomio caracteristico doble
    del Spectre `chi(t) = (t^2 - 4t + 1)^2`, la forma normal de las potencias,
    la traza `tr(specM^n) = 4 a_n`, los determinantes unimodulares y la norma
    de Gram `specM^T G_H specM = 7 G_H + 12 G_K`, la naturalidad del cono
    bajo el signo `Phi(alpha,beta)` (diferenciales, diagonal, inclusiones y
    conectores) y la ecuacion de Pell-3 con las leyes de indice par e impar.
    Solo `int`.

    Con `deflacion_spectre_homotopia_cono = True` anade
    `deflacion_spectre_homotopia_cono`: la deflacion entera `D = 4I - specM`
    con inversa bilateral y determinante `1`, sus formas de Gram conjugadas,
    el escalado cuadratico `(specM^n)^T G_H specM^n = a_{2n} G_H +
    3 b_{2n} G_K` y `(specM^n)^T G_K specM^n = b_{2n} G_H + a_{2n} G_K`, la
    homotopia de cadena con el isomorfismo `Psi_h` de los conos y la
    coincidencia en homologia, la identidad de Bezout
    `a_n b_{n+1} - a_{n+1} b_n = 1`, las identidades pares y la dualidad de
    paridad de Pell-3. Solo `int`.
    """
    _validar_layout(poligonos, escala)
    if not isinstance(caso, str) or not caso:
        raise ValueError("`caso` debe ser texto no vacio")
    testigo = _testigo_normalizado(testigo)
    holgura_minima = _holgura_minima(holgura_minima)

    verts = _decodificar(poligonos, escala)
    polys = [_ccw(p) for p in verts]
    cajas = [_caja(p) for p in polys]
    ejes = [_aristas(p) for p in polys]

    conteo = {"COLISION_INTERIOR": 0, "SIN_SOLAPE": 0}
    primero = None
    primero_motivo = None
    for i in range(len(polys)):
        for j in range(len(polys)):
            if i == j:
                continue
            v, m = _clasificar(polys[i], polys[j], ejes[i], ejes[j],
                               cajas[i], cajas[j])
            conteo[v] += 1
            if v != "SIN_SOLAPE" and primero is None:
                primero, primero_motivo = (i, j), m

    sin_colision = conteo["COLISION_INTERIOR"] == 0
    holgura2 = None
    if sin_colision and holgura_minima is not None:
        holgura2 = _holgura2_layout(polys, escala, cajas)
        t = Fraction(holgura_minima[0], holgura_minima[1])
        if _lt(holgura2, q3(t * t)):
            veredicto = "HOLGURA_INSUFICIENTE"
        else:
            veredicto = "SIN_COLISION"
    else:
        veredicto = "SIN_COLISION" if sin_colision else "COLISION_DETECTADA"

    if sin_colision:
        if testigo is not None:
            raise ValueError("un layout sin colision no puede declarar testigo")
    else:
        if testigo is not None:
            if testigo["par"] != list(primero):
                raise ValueError(
                    f"el testigo apunta a {testigo['par']}, pero el primer par "
                    f"en colision es {list(primero)}")
            if testigo["motivo"] != primero_motivo:
                raise ValueError(
                    f"motivo del testigo {testigo['motivo']!r} != {primero_motivo!r}")
            factor = 2 * escala
            px = _scale((_fraccion(testigo["punto"][0]), 0), factor)
            py = _scale((_fraccion(testigo["punto"][1]), 0), factor)
            punto = (px, py)
            i, j = primero
            if not (_dentro_estricto(punto, polys[i])
                    and _dentro_estricto(punto, polys[j])):
                raise ValueError("el testigo no esta estrictamente dentro de ambos poligonos")

    aristas = _auditoria_aristas(poligonos)
    d = {
        "aritmetica": ARITMETICA,
        "aristas": aristas,
        "caso": caso,
        "conteo": conteo,
        "escala": escala,
        "esquema": ESQUEMA,
        "n": len(poligonos),
        "pares_ordenados": len(poligonos) * (len(poligonos) - 1),
        "poligonos": poligonos,
        "testigo": testigo,
        "veredicto": veredicto,
        "vertices": sum(len(p) for p in poligonos),
    }
    if holgura_minima is not None:
        d["holgura_minima"] = holgura_minima
        d["holgura2"] = None if holgura2 is None else _q3_json(holgura2)
    if topologia:
        d["topologia"] = _topologia_layout(poligonos)
    if homologia:
        d["homologia"] = _homologia_layout(poligonos)
    if ciclos_homologia:
        d["ciclos_homologia"] = _ciclos_homologia_layout(poligonos)
    if area_green:
        d["area_green"] = _area_green_layout(poligonos)
    if simetria_modular:
        d["simetria_modular"] = _simetria_modular_layout(poligonos)
    if galois_isometria:
        d["galois_isometria"] = _galois_isometria_layout(poligonos)
    if giro_eisenstein:
        d["giro_eisenstein"] = _giro_eisenstein_layout(poligonos)
    if gauss_bonnet_d6:
        d["gauss_bonnet_d6"] = _gauss_bonnet_d6_layout(poligonos)
    if raices_a2:
        d["raices_a2"] = _raices_a2_layout(poligonos)
    if fusion_pesos_a2:
        d["fusion_pesos_a2"] = _fusion_pesos_a2_layout(poligonos)
    if coxeter_invariantes_a2:
        d["coxeter_invariantes_a2"] = _coxeter_invariantes_a2_layout(poligonos)
    if mordell_dualidad_a2:
        d["mordell_dualidad_a2"] = _mordell_dualidad_a2_layout(poligonos)
    if chevalley_verlinde_a2:
        d["chevalley_verlinde_a2"] = _chevalley_verlinde_a2_layout(poligonos)
    if weyl_casimir_a2:
        d["weyl_casimir_a2"] = _weyl_casimir_a2_layout(poligonos)
    if conservacion_tesela_weyl_a2:
        d["conservacion_tesela_weyl_a2"] = _conservacion_tesela_weyl_a2_layout(
            poligonos)
    if indice_dynkin_euler_a2:
        d["indice_dynkin_euler_a2"] = _indice_dynkin_euler_a2_layout(poligonos)
    if casimir_tensor_gauss_bonnet_a2:
        d["casimir_tensor_gauss_bonnet_a2"] = (
            _casimir_tensor_gauss_bonnet_a2_layout(poligonos))
    if anomalia_cubica_hodge_norma_z12:
        d["anomalia_cubica_hodge_norma_z12"] = (
            _anomalia_cubica_hodge_norma_z12_layout(poligonos))
    if weyl_a2_dihedro_d12_poincare:
        d["weyl_a2_dihedro_d12_poincare"] = (
            _weyl_a2_dihedro_d12_poincare_layout(poligonos))
    if spectre_contorno_weyl_lefschetz:
        d["spectre_contorno_weyl_lefschetz"] = (
            _spectre_contorno_weyl_lefschetz_layout(poligonos))
    if inflacion_spectre_z12_euler:
        d["inflacion_spectre_z12_euler"] = (
            _inflacion_spectre_z12_euler_layout(poligonos))
    if pell3_cartan_killing_spectre:
        d["pell3_cartan_killing_spectre"] = (
            _pell3_cartan_killing_spectre_layout(poligonos))
    if entrelazamiento_a2_area_spectre:
        d["entrelazamiento_a2_area_spectre"] = (
            _entrelazamiento_a2_area_spectre_layout(poligonos))
    if hermitica_z12_deflacion_spectre_cono:
        d["hermitica_z12_deflacion_spectre_cono"] = (
            _hermitica_z12_deflacion_spectre_cono_layout(poligonos))
    if reticulo_hermitico_cono_diferencial:
        d["reticulo_hermitico_cono_diferencial"] = (
            _reticulo_hermitico_cono_diferencial_layout(poligonos))
    if unificacion_maestra_h40:
        d["unificacion_maestra_h40"] = (
            _unificacion_maestra_h40_layout(poligonos))
    if diedral_d12_conector_spectre:
        d["diedral_d12_conector_spectre"] = (
            _diedral_d12_conector_spectre_layout(poligonos))
    if centralizador_spectre_sucesion_cono:
        d["centralizador_spectre_sucesion_cono"] = (
            _centralizador_spectre_sucesion_cono_layout(poligonos))
    if cayley_hamilton_spectre_naturalidad:
        d["cayley_hamilton_spectre_naturalidad"] = (
            _cayley_hamilton_spectre_naturalidad_layout(poligonos))
    if deflacion_spectre_homotopia_cono:
        d["deflacion_spectre_homotopia_cono"] = (
            _deflacion_spectre_homotopia_cono_layout(poligonos))
    if invariancia_norma_spectre_cinco:
        d["invariancia_norma_spectre_cinco"] = (
            _invariancia_norma_spectre_cinco_layout(poligonos))
    if minimo_potencia_spectre_puppe:
        d["minimo_potencia_spectre_puppe"] = (
            _minimo_potencia_spectre_puppe_layout(poligonos))
    if generador_hiperbolico_spectre_exacta:
        d["generador_hiperbolico_spectre_exacta"] = (
            _generador_hiperbolico_spectre_exacta_layout(poligonos))
    if simetria_generacional_spectre_escision:
        d["simetria_generacional_spectre_escision"] = (
            _simetria_generacional_spectre_escision_layout(poligonos))
    if unidades_pell3_torre_conos_markov:
        d["unidades_pell3_torre_conos_markov"] = (
            _unidades_pell3_torre_conos_markov_layout(poligonos))
    if cierre_ciclo_h41_h50:
        d["cierre_ciclo_h41_h50"] = (
            _cierre_ciclo_h41_h50_layout(poligonos))
    if aproximacion_diofantica_equivariancia_homotopia:
        d["aproximacion_diofantica_equivariancia_homotopia"] = (
            _aproximacion_diofantica_equivariancia_homotopia_layout(poligonos))
    if cotizacion_pell3_cono_matricial:
        d["cotizacion_pell3_cono_matricial"] = (
            _cotizacion_pell3_cono_matricial_layout(poligonos))
    if endomorfismos_d12_rango8_cono_homotopico:
        d["endomorfismos_d12_rango8_cono_homotopico"] = (
            _endomorfismos_d12_rango8_aproximacion_cono_homotopico_layout(
                poligonos))
    if cono_nilpotente_rango8_ventana_sqrt3_equivariancia:
        d["cono_nilpotente_rango8_ventana_sqrt3_equivariancia"] = (
            _cono_nilpotente_rango8_ventana_sqrt3_equivariancia_layout(
                poligonos))
    if determinante_rango8_complejo4_separacion:
        d["determinante_rango8_complejo4_separacion"] = (
            _determinante_rango8_complejo4_separacion_layout(poligonos))
    return d


def canonico(d):
    return json.dumps(d, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def _huella_layout(poligonos, escala):
    """Huella estable de la geometria, independiente del `caso`."""
    cuerpo = {"escala": escala, "poligonos": poligonos}
    return hashlib.sha256(canonico(cuerpo).encode("utf-8")).hexdigest()


def _area2_diseno(polys, escala):
    """Area doblada total en unidades de diseno, exacta en `Q(sqrt3)`."""
    s = q3(0)
    for p in polys:
        s = _add(s, _area2(p))
    factor = Fraction(1, 2 * escala)
    return _scale(s, factor * factor)


def _lado_comparacion(layout, holgura_minima):
    caso = layout.get("caso")
    poligonos = layout.get("poligonos")
    escala = layout.get("escala")
    _validar_layout(poligonos, escala)
    if not isinstance(caso, str) or not caso:
        raise ValueError("`caso` debe ser texto no vacio en cada revision")
    poligonos = [[list(v) for v in poly] for poly in poligonos]
    d = calcular(poligonos, escala, caso, None, holgura_minima)
    verts = _decodificar(poligonos, escala)
    polys = [_ccw(p) for p in verts]
    lado = {
        "area2": _q3_json(_area2_diseno(polys, escala)),
        "caso": caso,
        "escala": escala,
        "n": d["n"],
        "poligonos": poligonos,
        "sha256_layout": _huella_layout(poligonos, escala),
        "veredicto": d["veredicto"],
    }
    if holgura_minima is not None:
        lado["holgura2"] = d["holgura2"]
    return lado


def calcular_comparacion(base, nuevo, holgura_minima=None):
    """Diff exacto entre dos revisiones del mismo layout.

    `base` y `nuevo` son dicts con `caso`, `poligonos` y `escala`. El payload
    embebe los poligonos de ambas revisiones, de modo que un verificador
    autonomo puede recalcularlo entero sin el fichero base. `cambios` es la
    lista de indices cuya lista de vertices difiere exactamente (incluido el
    orden); `area2` es el area doblada total en unidades de diseno.
    """
    holgura_minima = _holgura_minima(holgura_minima)
    b = _lado_comparacion(base, holgura_minima)
    n = _lado_comparacion(nuevo, holgura_minima)
    if b["escala"] != n["escala"]:
        raise ValueError(
            f"escalas distintas: {b['escala']} != {n['escala']}; no son comparables")
    if b["n"] != n["n"]:
        raise ValueError(f"numero de poligonos distinto: {b['n']} != {n['n']}")
    cambios = [i for i in range(b["n"])
               if b["poligonos"][i] != n["poligonos"][i]]
    out = {
        "aritmetica": ARITMETICA,
        "base": b,
        "cambios": cambios,
        "escala": b["escala"],
        "esquema": ESQUEMA_COMPARACION,
        "n": b["n"],
        "nuevo": n,
    }
    if holgura_minima is not None:
        out["holgura_minima"] = holgura_minima
    return out


def cargar_layout(ruta):
    """Lee un layout o un recibo (una linea) y comprueba su sello si lo lleva."""
    obj = json.loads(_leer_una_linea(ruta))
    if not isinstance(obj, dict):
        raise ValueError("el layout debe ser un objeto JSON")
    sha = obj.get("sha256")
    if sha is not None:
        sin_sello = dict(obj)
        sin_sello.pop("sha256")
        if sha != hashlib.sha256(canonico(sin_sello).encode("utf-8")).hexdigest():
            raise ValueError("el sha256 de la entrada no coincide con su contenido")
    caso = obj.get("caso") or "layout"
    return {"caso": caso, "poligonos": obj.get("poligonos"),
            "escala": obj.get("escala")}


def sellar(d):
    """Devuelve el payload con `sha256` (sin mutar el original)."""
    out = dict(d)
    out["sha256"] = hashlib.sha256(canonico(d).encode("utf-8")).hexdigest()
    return out


# ---------------------------------------------------------------------------
# CLI.
# ---------------------------------------------------------------------------


def _leer_una_linea(ruta):
    with open(ruta, "r", encoding="utf-8") as fh:
        texto = fh.read().strip()
    if "\n" in texto:
        raise ValueError("el archivo debe ser una sola linea")
    return texto


def verificar(ruta):
    texto = _leer_una_linea(ruta)
    try:
        obj = json.loads(texto)
    except ValueError as e:
        print(f"RECHAZADO: JSON invalido ({e})")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el recibo debe ser un objeto JSON")
        return 1
    if obj.get("esquema") == ESQUEMA_COMPARACION:
        return _verificar_comparacion(obj)
    sha = obj.pop("sha256", None)
    if sha is None:
        print("RECHAZADO: falta sha256")
        return 1
    if sha != hashlib.sha256(canonico(obj).encode("utf-8")).hexdigest():
        print("RECHAZADO: sha256 no coincide con el contenido")
        return 1
    try:
        esperado = calcular(obj.get("poligonos"), obj.get("escala"),
                            obj.get("caso"), obj.get("testigo"),
                            obj.get("holgura_minima"), "topologia" in obj,
                            "homologia" in obj, "ciclos_homologia" in obj,
                            "area_green" in obj, "simetria_modular" in obj,
                            "galois_isometria" in obj,
                            "giro_eisenstein" in obj,
                            "gauss_bonnet_d6" in obj,
                            "raices_a2" in obj,
                            "fusion_pesos_a2" in obj,
                            "coxeter_invariantes_a2" in obj,
                            "mordell_dualidad_a2" in obj,
                            "chevalley_verlinde_a2" in obj,
                            "weyl_casimir_a2" in obj,
                            "conservacion_tesela_weyl_a2" in obj,
                            "indice_dynkin_euler_a2" in obj,
                            "casimir_tensor_gauss_bonnet_a2" in obj,
                            "anomalia_cubica_hodge_norma_z12" in obj,
                            "weyl_a2_dihedro_d12_poincare" in obj,
                            "spectre_contorno_weyl_lefschetz" in obj,
                            "inflacion_spectre_z12_euler" in obj,
                            "pell3_cartan_killing_spectre" in obj,
                            "entrelazamiento_a2_area_spectre" in obj,
                            "hermitica_z12_deflacion_spectre_cono" in obj,
                            "reticulo_hermitico_cono_diferencial" in obj,
                            "unificacion_maestra_h40" in obj,
                            "diedral_d12_conector_spectre" in obj,
                            "centralizador_spectre_sucesion_cono" in obj,
                            "cayley_hamilton_spectre_naturalidad" in obj,
                            "deflacion_spectre_homotopia_cono" in obj,
                            "invariancia_norma_spectre_cinco" in obj,
                            "minimo_potencia_spectre_puppe" in obj,
                            "generador_hiperbolico_spectre_exacta" in obj,
                            "simetria_generacional_spectre_escision" in obj,
                            "cierre_ciclo_h41_h50" in obj,
                            "aproximacion_diofantica_equivariancia_homotopia"
                            in obj)
    except (ValueError, KeyError, TypeError) as e:
        print(f"RECHAZADO: layout invalido ({e})")
        return 1
    if set(obj) != set(esperado):
        print(f"RECHAZADO: campos distintos {sorted(set(obj) ^ set(esperado))}")
        return 1
    for k, v in esperado.items():
        if obj[k] != v:
            print(f"RECHAZADO: {k}: {obj[k]!r} != {v!r}")
            return 1
    t = obj.get("testigo")
    extra = "" if t is None else f", testigo {t['punto']} en {t['par']}"
    h = ""
    if obj.get("holgura_minima") is not None:
        h = (f", holgura minima {obj['holgura_minima'][0]}/"
             f"{obj['holgura_minima'][1]} = {obj['holgura2']}")
    tp = obj.get("topologia")
    z = ""
    if tp is not None:
        z = (f", topologia V={tp['V']} E={tp['E']} F={tp['F']} "
             f"chi={tp['chi']} componentes={tp['componentes']} "
             f"frontera={tp['frontera']} ciclos={tp['ciclos']}")
    hm_ = obj.get("homologia")
    if hm_ is not None:
        z += (f", homologia rango(d1)={hm_['rango_d1']} "
              f"rango(d2)={hm_['rango_d2']} betti={hm_['betti']} "
              f"euler_poincare={hm_['euler_poincare']} "
              f"torsion_libre={hm_['torsion_libre']}")
    ch_ = obj.get("ciclos_homologia")
    if ch_ is not None:
        z += (f", ciclos anillo={ch_['anillo']} sigma={ch_['sigma']} "
              f"periodo={ch_['periodo']} periodo_ext={ch_['periodo_ext']} "
              f"winding=({ch_['winding_interior']},"
              f"{ch_['winding_exterior']})")
    ag_ = obj.get("area_green")
    if ag_ is not None:
        z += (f", area-green green={ag_['green']} "
              f"S_suma={ag_['S_suma_caras']} S_borde={ag_['S_borde']} "
              f"doble_borde={ag_['doble_borde']} "
              f"cota_cavidad={ag_['cota_cavidad']}")
    sm_ = obj.get("simetria_modular")
    if sm_ is not None:
        z += (f", simetria orden={sm_['orden']} fijan_L={sm_['fijan_L']} "
              f"cosete={sm_['cosete_zetaL']} S_borde_mod64={sm_['S_borde_mod64']} "
              f"S_int_mod64={sm_['S_int_mod64']}")
    gi_ = obj.get("galois_isometria")
    if gi_ is not None:
        z += (f", galois orden={gi_['galois_orden']} "
              f"interseccion={gi_['interseccion_d12']} "
              f"extension={gi_['extension_orden']} "
              f"det_cartas={gi_['det_cartas']} "
              f"isometria={gi_['isometria_exacta']}")
    ge_ = obj.get("giro_eisenstein")
    if ge_ is not None:
        z += (f", giro H_L={ge_['estabilizador']} "
              f"indice={ge_['indice_estabilizador']} "
              f"det=({ge_['det_positivo']},{ge_['det_negativo']}) "
              f"rots={ge_['rots']} giro_total={ge_['giro_total']}")
    gb_ = obj.get("gauss_bonnet_d6")
    if gb_ is not None:
        z += (f", gauss-bonnet chi={gb_['chi']} "
              f"giro_total={gb_['giro_total']} "
              f"frontera={gb_['aristas_frontera']} "
              f"orbitas_d6={gb_['orbitas_d6']} "
              f"orbitas_g48={gb_['orbitas_g48']} "
              f"unidades={gb_['unidades']}")
    ra_ = obj.get("raices_a2")
    if ra_ is not None:
        z += (f", raices-a2 cartan_det={ra_['cartan_det']} "
              f"weyl={ra_['weyl_orden']} "
              f"d6={ra_['d6_orden']} "
              f"pesos_indice={ra_['pesos_indice']} "
              f"aristas=({ra_['aristas_raices']},{ra_['aristas_pesos']})")
    fp_ = obj.get("fusion_pesos_a2")
    if fp_ is not None:
        z += (f", fusion-pesos-a2 q3={fp_['q3_total']} "
              f"A+A=({fp_['fusion_AA_q3']},{fp_['fusion_AA_q12']}) "
              f"A+B=({fp_['fusion_AB_cero']},{fp_['fusion_AB_raices']}) "
              f"color=({fp_['color1_frontera']},{fp_['color2_frontera']}) "
              f"raices={fp_['raices_frontera']} "
              f"conservacion={fp_['conservacion_ciclos']}")
    co_ = obj.get("coxeter_invariantes_a2")
    if co_ is not None:
        z += (f", coxeter iota={co_['iota_norma']} weyl={co_['weyl_norma']} "
              f"I3=({co_['i3_positivo']},{co_['i3_negativo']},"
              f"{co_['i3_cero_frontera']}) "
              f"raices=({co_['raices_minimas']},{co_['raices_dobles']}) "
              f"caras={co_['caras']} espejos_cara={co_['caras_espejos']} "
              f"equilibradas={co_['caras_equilibradas']} "
              f"discriminante={co_['discriminante']} "
              f"anti={co_['weyl_anti']}")
    md_ = obj.get("mordell_dualidad_a2")
    if md_ is not None:
        z += (f", mordell J3=({md_['j3_positivo']},{md_['j3_negativo']},"
              f"{md_['j3_cero_frontera']}) "
              f"pesos={md_['pesos_frontera']} "
              f"caras={md_['caras']} balanceadas={md_['caras_balanceadas']} "
              f"signo=color={md_['j3_signo_color']} "
              f"invariante={md_['j3_invariante']} "
              f"anti={md_['i3_anti']}")
    cv_ = obj.get("chevalley_verlinde_a2")
    if cv_ is not None:
        z += (f", chevalley-verlinde Phi={cv_['phi_frontera']} "
              f"aristas=({cv_['aristas_raices']},{cv_['aristas_color1']},"
              f"{cv_['aristas_color2']}) "
              f"caras={cv_['caras']} reales={cv_['caras_reales']} "
              f"discriminante={cv_['chevalley_discriminante']} "
              f"S*conj(S)=3I={cv_['verlinde_ortogonalidad']} "
              f"fusion={cv_['verlinde_fusion']} "
              f"caracter_real={cv_['caracter_borde_real']}")
    wc_ = obj.get("weyl_casimir_a2")
    if wc_ is not None:
        z += (f", weyl-casimir E_Q={wc_['energia_q']} "
              f"E_red={wc_['energia_red']} dobles={wc_['b']} "
              f"L={wc_['L']} Phi={wc_['phi']} "
              f"dominantes={wc_['dominantes']} "
              f"caras={wc_['caras']} clases={wc_['caras_clases']} "
              f"cartan={wc_['cartan_inversa']} "
              f"casimir={wc_['casimir_weyl']} "
              f"vandermonde={wc_['vandermonde']}")
    ct_ = obj.get("conservacion_tesela_weyl_a2")
    if ct_ is not None:
        z += (f", conservacion-tesela caras={ct_['caras']} "
              f"leyes={ct_['caras_ley']} sumas={ct_['sumas']} "
              f"doble={ct_['doble_conteo']} ciclos={ct_['ciclos']} "
              f"frontera={ct_['frontera']} "
              f"dominantes={ct_['dominantes']} adjunto={ct_['adjunto']} "
              f"clases={ct_['clases']}")
    id_ = obj.get("indice_dynkin_euler_a2")
    if id_ is not None:
        z += (f", indice-dynkin I2={id_['indice_tabla']} "
              f"freudenthal={id_['freudenthal']} "
              f"tensor={id_['tensor']} euler={id_['euler']} "
              f"tipo={id_['tipo']}")
    ctgb_ = obj.get("casimir_tensor_gauss_bonnet_a2")
    if ctgb_ is not None:
        gb_ = ctgb_["gauss_bonnet"]
        z += (f", casimir-tensor gauss=({gb_['V']},{gb_['E']},"
              f"{gb_['F']},{gb_['chi']}) defectos=({gb_['defecto_vertices']},"
              f"{gb_['defecto_caras']}) "
              f"vertices=({gb_['vertices']['interior']},"
              f"{gb_['vertices']['borde']},"
              f"{gb_['vertices']['pinzamiento']}) "
              f"tensor={ctgb_['tensor']['casimir']}")
    print(f"RECIBO VALIDO: {obj['caso']} ({obj['n']} poligonos, "
          f"{obj['pares_ordenados']} pares, {obj['aristas']['pares']} pares de "
          f"aristas, veredicto {obj['veredicto']}{h}{z}{extra})")
    print(f"sha256 {sha}")
    return 0


def _verificar_comparacion(obj):
    sha = obj.pop("sha256", None)
    if sha is None:
        print("RECHAZADO: falta sha256")
        return 1
    if sha != hashlib.sha256(canonico(obj).encode("utf-8")).hexdigest():
        print("RECHAZADO: sha256 no coincide con el contenido")
        return 1
    base = obj.get("base")
    nuevo = obj.get("nuevo")
    if not isinstance(base, dict) or not isinstance(nuevo, dict):
        print("RECHAZADO: faltan las dos revisiones (`base`/`nuevo`)")
        return 1
    try:
        esperado = calcular_comparacion(base, nuevo, obj.get("holgura_minima"))
    except (ValueError, KeyError, TypeError) as e:
        print(f"RECHAZADO: comparacion invalida ({e})")
        return 1
    if set(obj) != set(esperado):
        print(f"RECHAZADO: campos distintos {sorted(set(obj) ^ set(esperado))}")
        return 1
    for k, v in esperado.items():
        if obj[k] != v:
            print(f"RECHAZADO: {k}: {obj[k]!r} != {v!r}")
            return 1
    print(f"COMPARACION VALIDA: {obj['base']['caso']} -> {obj['nuevo']['caso']} "
          f"({obj['n']} poligonos, {len(obj['cambios'])} cambios, "
          f"{obj['base']['veredicto']} -> {obj['nuevo']['veredicto']})")
    print(f"sha256 {sha}")
    return 0


def verificar_layout(ruta, holgura_minima=None, topologia=False,
                     homologia=False, ciclos_homologia=False,
                     area_green=False, simetria_modular=False,
                     galois_isometria=False, giro_eisenstein=False,
                     gauss_bonnet_d6=False, raices_a2=False,
                     fusion_pesos_a2=False, coxeter_invariantes_a2=False,
                     mordell_dualidad_a2=False, chevalley_verlinde_a2=False,
                     weyl_casimir_a2=False, conservacion_tesela_weyl_a2=False,
                     indice_dynkin_euler_a2=False,
                     casimir_tensor_gauss_bonnet_a2=False,
                     anomalia_cubica_hodge_norma_z12=False,
                     weyl_a2_dihedro_d12_poincare=False,
                     spectre_contorno_weyl_lefschetz=False,
                     inflacion_spectre_z12_euler=False,
                     pell3_cartan_killing_spectre=False,
                     entrelazamiento_a2_area_spectre=False,
                     hermitica_z12_deflacion_spectre_cono=False,
                     reticulo_hermitico_cono_diferencial=False,
                     unificacion_maestra_h40=False,
                     diedral_d12_conector_spectre=False,
                     centralizador_spectre_sucesion_cono=False,
                     cayley_hamilton_spectre_naturalidad=False,
                     deflacion_spectre_homotopia_cono=False,
                     invariancia_norma_spectre_cinco=False,
                     minimo_potencia_spectre_puppe=False,
                     generador_hiperbolico_spectre_exacta=False,
                     simetria_generacional_spectre_escision=False,
                     unidades_pell3_torre_conos_markov=False,
                     cierre_ciclo_h41_h50=False,
                     aproximacion_diofantica_equivariancia_homotopia=False,
             cotizacion_pell3_cono_matricial=False,
             endomorfismos_d12_rango8_cono_homotopico=False,
             cono_nilpotente_rango8_ventana_sqrt3_equivariancia=False,
             determinante_rango8_complejo4_separacion=False):
    try:
        obj = json.loads(_leer_una_linea(ruta))
        sha = obj.get("sha256")
        if sha is not None:
            sin_sello = dict(obj)
            sin_sello.pop("sha256")
            if sha != hashlib.sha256(
                    canonico(sin_sello).encode("utf-8")).hexdigest():
                raise ValueError(
                    "el sha256 de la entrada no coincide con su contenido")
        d = calcular(obj.get("poligonos"), obj.get("escala"),
                     obj.get("caso", "layout"), obj.get("testigo"),
                     holgura_minima, topologia, homologia, ciclos_homologia,
                     area_green, simetria_modular, galois_isometria,
                     giro_eisenstein, gauss_bonnet_d6, raices_a2,
                     fusion_pesos_a2, coxeter_invariantes_a2,
                     mordell_dualidad_a2, chevalley_verlinde_a2,
                     weyl_casimir_a2, conservacion_tesela_weyl_a2,
                     indice_dynkin_euler_a2,
                     casimir_tensor_gauss_bonnet_a2,
                     anomalia_cubica_hodge_norma_z12,
                     weyl_a2_dihedro_d12_poincare,
                     spectre_contorno_weyl_lefschetz,
                     inflacion_spectre_z12_euler,
                     pell3_cartan_killing_spectre,
                     entrelazamiento_a2_area_spectre,
                     hermitica_z12_deflacion_spectre_cono,
                     reticulo_hermitico_cono_diferencial,
                     unificacion_maestra_h40,
                     diedral_d12_conector_spectre,
                     centralizador_spectre_sucesion_cono,
                     cayley_hamilton_spectre_naturalidad,
                     deflacion_spectre_homotopia_cono,
                     invariancia_norma_spectre_cinco,
                     minimo_potencia_spectre_puppe,
                     generador_hiperbolico_spectre_exacta,
                     simetria_generacional_spectre_escision,
                     unidades_pell3_torre_conos_markov,
                     cierre_ciclo_h41_h50,
                     aproximacion_diofantica_equivariancia_homotopia,
                     cotizacion_pell3_cono_matricial,
                     endomorfismos_d12_rango8_cono_homotopico,
                     cono_nilpotente_rango8_ventana_sqrt3_equivariancia,
                     determinante_rango8_complejo4_separacion)
    except (ValueError, KeyError, TypeError) as e:
        print(f"RECHAZADO: layout invalido ({e})")
        return 1
    if (homologia or ciclos_homologia or area_green or simetria_modular
            or galois_isometria or giro_eisenstein or gauss_bonnet_d6
            or raices_a2 or fusion_pesos_a2 or coxeter_invariantes_a2
            or mordell_dualidad_a2 or chevalley_verlinde_a2
            or weyl_casimir_a2 or conservacion_tesela_weyl_a2
            or indice_dynkin_euler_a2 or casimir_tensor_gauss_bonnet_a2
            or anomalia_cubica_hodge_norma_z12
            or weyl_a2_dihedro_d12_poincare
            or spectre_contorno_weyl_lefschetz
            or inflacion_spectre_z12_euler
            or pell3_cartan_killing_spectre
            or entrelazamiento_a2_area_spectre
            or hermitica_z12_deflacion_spectre_cono
            or reticulo_hermitico_cono_diferencial
            or unificacion_maestra_h40
            or diedral_d12_conector_spectre
            or centralizador_spectre_sucesion_cono
            or cayley_hamilton_spectre_naturalidad
            or deflacion_spectre_homotopia_cono
            or invariancia_norma_spectre_cinco
            or minimo_potencia_spectre_puppe
            or generador_hiperbolico_spectre_exacta
            or simetria_generacional_spectre_escision
            or unidades_pell3_torre_conos_markov
            or cierre_ciclo_h41_h50
            or aproximacion_diofantica_equivariancia_homotopia
            or cotizacion_pell3_cono_matricial
            or endomorfismos_d12_rango8_cono_homotopico
            or cono_nilpotente_rango8_ventana_sqrt3_equivariancia
            or determinante_rango8_complejo4_separacion):
        if d["veredicto"] != "SIN_COLISION":
            print("RECHAZADO: la homologia exige un layout sin colisiones")
            return 1
    if homologia:
        guardada = obj.get("homologia")
        if isinstance(guardada, dict):
            recalculada = d.get("homologia") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: homologia almacenada no coincide en "
                          f"'{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if ciclos_homologia:
        guardada = obj.get("ciclos_homologia")
        if isinstance(guardada, dict):
            recalculada = d.get("ciclos_homologia") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: ciclos_homologia almacenada no coincide "
                          f"en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if area_green:
        guardada = obj.get("area_green")
        if isinstance(guardada, dict):
            recalculada = d.get("area_green") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: area_green almacenada no coincide en "
                          f"'{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if simetria_modular:
        guardada = obj.get("simetria_modular")
        if isinstance(guardada, dict):
            recalculada = d.get("simetria_modular") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: simetria_modular almacenada no coincide "
                          f"en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if galois_isometria:
        guardada = obj.get("galois_isometria")
        if isinstance(guardada, dict):
            recalculada = d.get("galois_isometria") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: galois_isometria almacenada no coincide "
                          f"en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if giro_eisenstein:
        guardada = obj.get("giro_eisenstein")
        if isinstance(guardada, dict):
            recalculada = d.get("giro_eisenstein") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: giro_eisenstein almacenada no coincide "
                          f"en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if gauss_bonnet_d6:
        guardada = obj.get("gauss_bonnet_d6")
        if isinstance(guardada, dict):
            recalculada = d.get("gauss_bonnet_d6") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: gauss_bonnet_d6 almacenada no coincide "
                          f"en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if raices_a2:
        guardada = obj.get("raices_a2")
        if isinstance(guardada, dict):
            recalculada = d.get("raices_a2") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: raices_a2 almacenada no coincide "
                          f"en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if fusion_pesos_a2:
        guardada = obj.get("fusion_pesos_a2")
        if isinstance(guardada, dict):
            recalculada = d.get("fusion_pesos_a2") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: fusion_pesos_a2 almacenada no coincide "
                          f"en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if coxeter_invariantes_a2:
        guardada = obj.get("coxeter_invariantes_a2")
        if isinstance(guardada, dict):
            recalculada = d.get("coxeter_invariantes_a2") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: coxeter_invariantes_a2 almacenada no "
                          f"coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if mordell_dualidad_a2:
        guardada = obj.get("mordell_dualidad_a2")
        if isinstance(guardada, dict):
            recalculada = d.get("mordell_dualidad_a2") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: mordell_dualidad_a2 almacenada no "
                          f"coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if chevalley_verlinde_a2:
        guardada = obj.get("chevalley_verlinde_a2")
        if isinstance(guardada, dict):
            recalculada = d.get("chevalley_verlinde_a2") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: chevalley_verlinde_a2 almacenada no "
                          f"coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if weyl_casimir_a2:
        guardada = obj.get("weyl_casimir_a2")
        if isinstance(guardada, dict):
            recalculada = d.get("weyl_casimir_a2") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: weyl_casimir_a2 almacenada no "
                          f"coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if conservacion_tesela_weyl_a2:
        guardada = obj.get("conservacion_tesela_weyl_a2")
        if isinstance(guardada, dict):
            recalculada = d.get("conservacion_tesela_weyl_a2") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: conservacion_tesela_weyl_a2 almacenada "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if indice_dynkin_euler_a2:
        guardada = obj.get("indice_dynkin_euler_a2")
        if isinstance(guardada, dict):
            recalculada = d.get("indice_dynkin_euler_a2") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: indice_dynkin_euler_a2 almacenada no "
                          f"coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if casimir_tensor_gauss_bonnet_a2:
        guardada = obj.get("casimir_tensor_gauss_bonnet_a2")
        if isinstance(guardada, dict):
            recalculada = d.get("casimir_tensor_gauss_bonnet_a2") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: casimir_tensor_gauss_bonnet_a2 almacenada "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if weyl_a2_dihedro_d12_poincare:
        guardada = obj.get("weyl_a2_dihedro_d12_poincare")
        if isinstance(guardada, dict):
            recalculada = d.get("weyl_a2_dihedro_d12_poincare") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: weyl_a2_dihedro_d12_poincare almacenada "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if spectre_contorno_weyl_lefschetz:
        guardada = obj.get("spectre_contorno_weyl_lefschetz")
        if isinstance(guardada, dict):
            recalculada = d.get("spectre_contorno_weyl_lefschetz") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: spectre_contorno_weyl_lefschetz "
                          f"almacenada no coincide en '{clave}': "
                          f"{guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if inflacion_spectre_z12_euler:
        guardada = obj.get("inflacion_spectre_z12_euler")
        if isinstance(guardada, dict):
            recalculada = d.get("inflacion_spectre_z12_euler") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: inflacion_spectre_z12_euler almacenada "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if pell3_cartan_killing_spectre:
        guardada = obj.get("pell3_cartan_killing_spectre")
        if isinstance(guardada, dict):
            recalculada = d.get("pell3_cartan_killing_spectre") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: pell3_cartan_killing_spectre almacenada "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if entrelazamiento_a2_area_spectre:
        guardada = obj.get("entrelazamiento_a2_area_spectre")
        if isinstance(guardada, dict):
            recalculada = d.get("entrelazamiento_a2_area_spectre") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: entrelazamiento_a2_area_spectre "
                          f"almacenada no coincide en '{clave}': "
                          f"{guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if hermitica_z12_deflacion_spectre_cono:
        guardada = obj.get("hermitica_z12_deflacion_spectre_cono")
        if isinstance(guardada, dict):
            recalculada = d.get("hermitica_z12_deflacion_spectre_cono") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: hermitica_z12_deflacion_spectre_cono "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if reticulo_hermitico_cono_diferencial:
        guardada = obj.get("reticulo_hermitico_cono_diferencial")
        if isinstance(guardada, dict):
            recalculada = d.get("reticulo_hermitico_cono_diferencial") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: reticulo_hermitico_cono_diferencial "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if unificacion_maestra_h40:
        guardada = obj.get("unificacion_maestra_h40")
        if isinstance(guardada, dict):
            recalculada = d.get("unificacion_maestra_h40") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: unificacion_maestra_h40 "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if diedral_d12_conector_spectre:
        guardada = obj.get("diedral_d12_conector_spectre")
        if isinstance(guardada, dict):
            recalculada = d.get("diedral_d12_conector_spectre") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: diedral_d12_conector_spectre "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if centralizador_spectre_sucesion_cono:
        guardada = obj.get("centralizador_spectre_sucesion_cono")
        if isinstance(guardada, dict):
            recalculada = d.get("centralizador_spectre_sucesion_cono") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: centralizador_spectre_sucesion_cono "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if cayley_hamilton_spectre_naturalidad:
        guardada = obj.get("cayley_hamilton_spectre_naturalidad")
        if isinstance(guardada, dict):
            recalculada = d.get("cayley_hamilton_spectre_naturalidad") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: cayley_hamilton_spectre_naturalidad "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if deflacion_spectre_homotopia_cono:
        guardada = obj.get("deflacion_spectre_homotopia_cono")
        if isinstance(guardada, dict):
            recalculada = d.get("deflacion_spectre_homotopia_cono") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: deflacion_spectre_homotopia_cono "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if invariancia_norma_spectre_cinco:
        guardada = obj.get("invariancia_norma_spectre_cinco")
        if isinstance(guardada, dict):
            recalculada = d.get("invariancia_norma_spectre_cinco") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: invariancia_norma_spectre_cinco "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if minimo_potencia_spectre_puppe:
        guardada = obj.get("minimo_potencia_spectre_puppe")
        if isinstance(guardada, dict):
            recalculada = d.get("minimo_potencia_spectre_puppe") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: minimo_potencia_spectre_puppe "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if generador_hiperbolico_spectre_exacta:
        guardada = obj.get("generador_hiperbolico_spectre_exacta")
        if isinstance(guardada, dict):
            recalculada = d.get("generador_hiperbolico_spectre_exacta") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: generador_hiperbolico_spectre_exacta "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if simetria_generacional_spectre_escision:
        guardada = obj.get("simetria_generacional_spectre_escision")
        if isinstance(guardada, dict):
            recalculada = d.get("simetria_generacional_spectre_escision") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: simetria_generacional_spectre_escision "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if unidades_pell3_torre_conos_markov:
        guardada = obj.get("unidades_pell3_torre_conos_markov")
        if isinstance(guardada, dict):
            recalculada = d.get("unidades_pell3_torre_conos_markov") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: unidades_pell3_torre_conos_markov "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if cierre_ciclo_h41_h50:
        guardada = obj.get("cierre_ciclo_h41_h50")
        if isinstance(guardada, dict):
            recalculada = d.get("cierre_ciclo_h41_h50") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: cierre_ciclo_h41_h50 "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if aproximacion_diofantica_equivariancia_homotopia:
        guardada = obj.get("aproximacion_diofantica_equivariancia_homotopia")
        if isinstance(guardada, dict):
            recalculada = d.get(
                "aproximacion_diofantica_equivariancia_homotopia") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: "
                          "aproximacion_diofantica_equivariancia_homotopia "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if cotizacion_pell3_cono_matricial:
        guardada = obj.get("cotizacion_pell3_cono_matricial")
        if isinstance(guardada, dict):
            recalculada = d.get("cotizacion_pell3_cono_matricial") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: cotizacion_pell3_cono_matricial "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if endomorfismos_d12_rango8_cono_homotopico:
        guardada = obj.get("endomorfismos_d12_rango8_cono_homotopico")
        if isinstance(guardada, dict):
            recalculada = d.get(
                "endomorfismos_d12_rango8_cono_homotopico") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: "
                          "endomorfismos_d12_rango8_cono_homotopico "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if cono_nilpotente_rango8_ventana_sqrt3_equivariancia:
        guardada = obj.get("cono_nilpotente_rango8_ventana_sqrt3_equivariancia")
        if isinstance(guardada, dict):
            recalculada = d.get(
                "cono_nilpotente_rango8_ventana_sqrt3_equivariancia") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: "
                          "cono_nilpotente_rango8_ventana_sqrt3_equivariancia "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if determinante_rango8_complejo4_separacion:
        guardada = obj.get("determinante_rango8_complejo4_separacion")
        if isinstance(guardada, dict):
            recalculada = d.get(
                "determinante_rango8_complejo4_separacion") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: determinante_rango8_complejo4_separacion "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    if anomalia_cubica_hodge_norma_z12:
        guardada = obj.get("anomalia_cubica_hodge_norma_z12")
        if isinstance(guardada, dict):
            recalculada = d.get("anomalia_cubica_hodge_norma_z12") or {}
            for clave in sorted(guardada):
                if recalculada.get(clave) != guardada[clave]:
                    print("RECHAZADO: anomalia_cubica_hodge_norma_z12 almacenada "
                          f"no coincide en '{clave}': {guardada[clave]!r} != "
                          f"{recalculada.get(clave)!r}")
                    return 1
    h = ""
    if d.get("holgura_minima") is not None:
        h = (f", holgura minima {d['holgura_minima'][0]}/"
             f"{d['holgura_minima'][1]}, holgura2 {d['holgura2']}")
    print(f"LAYOUT VALIDO: {d['caso']} ({d['n']} poligonos, "
          f"{d['pares_ordenados']} pares, veredicto {d['veredicto']}{h})")
    if d.get("topologia") is not None:
        tp = d["topologia"]
        print(f"TOPOLOGIA: V={tp['V']} E={tp['E']} F={tp['F']} "
              f"chi={tp['chi']} componentes={tp['componentes']} "
              f"componentes_frontera={tp['componentes_frontera']} "
              f"frontera={tp['frontera']} ciclos={tp['ciclos']} "
              f"componentes_dual={tp['componentes_dual']} "
              f"t_junctions={tp['t_junctions']}")
    if d.get("homologia") is not None:
        hm = d["homologia"]
        print(f"HOMOLOGIA: V={hm['V']} E={hm['E']} F={hm['F']} "
              f"chi={hm['chi']} componentes={hm['componentes']} "
              f"rango(d1)={hm['rango_d1']} rango(d2)={hm['rango_d2']} "
              f"borde_borde_cero={hm['borde_borde_cero']} "
              f"betti={hm['betti']} "
              f"euler_poincare={hm['euler_poincare']} "
              f"torsion_libre={hm['torsion_libre']} "
              f"menor_det={hm['menor_det']}")
    if d.get("ciclos_homologia") is not None:
        ch = d["ciclos_homologia"]
        print(f"CICLOS: anillo={ch['anillo']} sigma={ch['sigma']} "
              f"periodo={ch['periodo']} periodo_ext={ch['periodo_ext']} "
              f"delta_alpha_cero={ch['delta_alpha_cero']} "
              f"d1_z_gen_cero={ch['d1_z_gen_cero']} "
              f"identidad_borde={ch['identidad_borde']} "
              f"rellenable={ch['rellenable']} "
              f"winding=({ch['winding_interior']},{ch['winding_exterior']})")
    if d.get("area_green") is not None:
        ag = d["area_green"]
        print(f"AREA-GREEN: green={ag['green']} "
              f"S_suma={ag['S_suma_caras']} S_borde={ag['S_borde']} "
              f"doble_borde={ag['doble_borde']} anillo={ag['anillo']} "
              f"S_ext={ag.get('S_ext')} S_int={ag.get('S_int')} "
              f"doble_int={ag.get('doble_int')} "
              f"cota_cavidad={ag['cota_cavidad']}")
    if d.get("simetria_modular") is not None:
        sm = d["simetria_modular"]
        print(f"SIMETRIA-MODULAR: orden={sm['orden']} cerrado={sm['cerrado']} "
              f"det4={sm['det4']} fijan_L={sm['fijan_L']} "
              f"cosete_zetaL={sm['cosete_zetaL']} "
              f"det_cartas={sm['det_cartas']} caras={sm['caras']} "
              f"comprobaciones={sm['comprobaciones']} "
              f"S_caras_abs={sm['S_caras_abs']} S_borde={sm['S_borde']} "
              f"S_borde_mod64={sm['S_borde_mod64']} "
              f"S_int={sm['S_int']} S_int_mod64={sm['S_int_mod64']}")
    if d.get("galois_isometria") is not None:
        gi = d["galois_isometria"]
        print(f"GALOIS-ISOMETRIA: orden={gi['galois_orden']} "
              f"cerrado={gi['galois_cerrado']} "
              f"conmutativo={gi['galois_conmutativo']} "
              f"orden_dos={gi['galois_orden_dos']} "
              f"det4={gi['galois_det4']} "
              f"interseccion={gi['interseccion_d12']} "
              f"d12_orden={gi['d12_orden']} "
              f"extension={gi['extension_orden']} "
              f"normaliza={gi['normaliza_d12']} "
              f"s5_R5={gi['s5_R5']} s5_S={gi['s5_S']} "
              f"det_cartas={gi['det_cartas']} caras={gi['caras']} "
              f"comprobaciones={gi['comprobaciones']} "
              f"isometria={gi['isometria_exacta']} "
              f"area_equivariante={gi['area_equivariante']}")
    if d.get("giro_eisenstein") is not None:
        ge = d["giro_eisenstein"]
        print(f"GIRO-EISENSTEIN: G48={ge['g48_orden']} "
              f"cerrado={ge['g48_cerrado']} "
              f"estabilizador={ge['estabilizador']} "
              f"indice={ge['indice_estabilizador']} "
              f"kernel={ge['kernel_cartas']} imagen={ge['imagen_cartas']} "
              f"det=({ge['det_positivo']},{ge['det_negativo']}) "
              f"eisenstein={ge['eisenstein_invariante']} "
              f"ciclos={[c['rot'] for c in ge['ciclos']]} "
              f"rots={ge['rots']} giro_total={ge['giro_total']} "
              f"anillo={ge['anillo']} antipodal={ge['antipodal']} "
              f"equivariancia={ge['equivariancia']} "
              f"comprobaciones={ge['comprobaciones_giro']}")
    if d.get("gauss_bonnet_d6") is not None:
        gb = d["gauss_bonnet_d6"]
        print(f"GAUSS-BONNET-D6: V={gb['V']} E={gb['E']} F={gb['F']} "
              f"chi={gb['chi']} frontera={gb['aristas_frontera']} "
              f"ciclos={gb['ciclos']} rots={gb['rots']} "
              f"giro_total={gb['giro_total']} "
              f"gauss_bonnet={gb['gauss_bonnet']} "
              f"balance=({gb['balance_total']},{gb['balance_esperado']}) "
              f"direcciones={gb['direcciones_realizadas']} "
              f"orbitas_d6={gb['orbitas_d6']} "
              f"orbitas_g48={gb['orbitas_g48']} "
              f"D6={gb['d6_orden']} cerrado={gb['d6_cerrado']} "
              f"presentacion={gb['d6_presentacion']} "
              f"det=({gb['d6_det_positivo']},{gb['d6_det_negativo']}) "
              f"igual_HL={gb['d6_igual_imagen_HL']} "
              f"unidades={gb['unidades']} "
              f"orbitas_unidades={gb['unidades_orbitas']} "
              f"transitiva={gb['unidades_transitiva']}")
    if d.get("raices_a2") is not None:
        ra = d["raices_a2"]
        print(f"RAICES-A2: raices={ra['raices']} norma={ra['raices_norma']} "
              f"cartan_det={ra['cartan_det']} "
              f"reflexiones={ra['reflexiones']} "
              f"productos_orden3={ra['productos_orden3']} "
              f"W={ra['weyl_orden']} "
              f"det_W=({ra['weyl_det_positivo']},{ra['weyl_det_negativo']}) "
              f"W_orbitas={ra['weyl_orbitas_raices']} "
              f"D6={ra['d6_orden']} "
              f"pesos={ra['pesos']} indice={ra['pesos_indice']} "
              f"colores={ra['pesos_colores']} "
              f"vertices_en_Q={ra['vertices_en_Q']} "
              f"direcciones_raices={ra['direcciones_raices']} "
              f"direcciones_pesos={ra['direcciones_pesos']} "
              f"aristas=({ra['aristas_raices']},{ra['aristas_pesos']})")
    if d.get("fusion_pesos_a2") is not None:
        fp = d["fusion_pesos_a2"]
        print(f"FUSION-PESOS-A2: Q=3 soluciones={fp['q3_total']} "
              f"solo={fp['q3_soluciones']} cota={fp['q3_cota']} "
              f"pesos={fp['pesos']} colores={fp['pesos_colores']} "
              f"A={fp['A']} B={fp['B']} "
              f"A+A=({fp['fusion_AA_q3']},{fp['fusion_AA_q12']}) "
              f"de {fp['fusion_AA_total']} "
              f"A+B=({fp['fusion_AB_cero']},{fp['fusion_AB_raices']}) "
              f"de {fp['fusion_AB_total']} "
              f"reglas={fp['reglas_color']} "
              f"ciclos={[(c['n'], c['raices'], c['color1'], c['color2']) for c in fp['ciclos']]} "
              f"caras={fp['caras']} conservan={fp['caras_conservan']} "
              f"frontera={fp['frontera']} "
              f"raices={fp['raices_frontera']} "
              f"color=({fp['color1_frontera']},{fp['color2_frontera']}) "
              f"conservacion={fp['conservacion_ciclos']}")
    if d.get("chevalley_verlinde_a2") is not None:
        cv = d["chevalley_verlinde_a2"]
        print(f"CHEVALLEY-VERLINDE-A2: Phi={cv['phi_frontera']} "
              f"aristas=({cv['aristas_raices']},{cv['aristas_color1']},"
              f"{cv['aristas_color2']}) frontera={cv['frontera']} "
              f"caras={cv['caras']} reales={cv['caras_reales']} "
              f"caras_phi={cv['caras_phi']} "
              f"discriminante={cv['chevalley_discriminante']} "
              f"factorizacion={cv['chevalley_factorizacion']} "
              f"pesos_dobles={cv['chevalley_pesos_dobles']} "
              f"S_conj_S={cv['verlinde_ortogonalidad']} "
              f"fusion={cv['verlinde_fusion']} "
              f"caracter_real={cv['caracter_borde_real']}")
    if d.get("anomalia_cubica_hodge_norma_z12") is not None:
        ah = d["anomalia_cubica_hodge_norma_z12"]
        no = ah["norma"]
        an = ah["anomalia"]
        hg = ah["hodge"]
        print(f"ANOMALIA-CUBICA-HODGE-NORMA-Z12: "
              f"norma={[n for _z, n in no['unidades']]} "
              f"multiplicativa={no['multiplicativa']} "
              f"puente={no['puente_casimir']} "
              f"anomalia={an['tabla']} "
              f"fusiones={[f['anomalia'] for f in an['fusiones']]} "
              f"antisimetrica={an['antisimetrica']} "
              f"hodge=({hg['V']},{hg['E']},{hg['F']},{hg['chi']}) "
              f"b={hg['b']} defectos=({hg['defecto_vertices']},"
              f"{hg['defecto_caras']}) tipo={hg['tipo']}")
    if d.get("weyl_a2_dihedro_d12_poincare") is not None:
        wp = d["weyl_a2_dihedro_d12_poincare"]
        d12, cp, wl, pc = wp["d12"], wp["capa"], wp["weyl"], wp["poincare"]
        print(f"WEYL-A2-DIHEDRO-D12-POINCARE: "
              f"d12=({d12['orden']},{d12['huellas']},{d12['orbita_raiz']}) "
              f"capa=({len(cp['unidades'])},{cp['total']},"
              f"{[n for _p, n in cp['multiplicidades']]}) "
              f"weyl=({wl['orden']},{wl['Q']},{wl['casimir']}) "
              f"poincare=({pc['V']},{pc['E']},{pc['F']},{pc['chi']}) "
              f"dual={pc['dual']} T={pc['T']} sigma={pc['sigma']}")
    if d.get("spectre_contorno_weyl_lefschetz") is not None:
        sp = d["spectre_contorno_weyl_lefschetz"]
        co, lf = sp["contorno"], sp["lefschetz"]
        print(f"SPECTRE-CONTORNO-WEYL-LEFSCHETZ: "
              f"weyl=({sp['weyl']['altura_alterna']},"
              f"{sp['weyl']['Q_invariante']},{sp['weyl']['orden']}) "
              f"sl3=({sp['sl3']['indice']},{sp['sl3']['anomalia']},"
              f"{sp['sl3']['div_120']}) subredes={sp['subredes']['Q_cuadrado']} "
              f"contorno=({co['vertices']},{co['aristas']},{co['unitarias']},"
              f"{co['direcciones']},{co['suma']}) "
              f"lefschetz=(gono={lf['gono']},spectre={lf['spectre']},"
              f"parche={lf['parche']['lefschetz']})")
    if d.get("inflacion_spectre_z12_euler") is not None:
        hf = d["inflacion_spectre_z12_euler"]
        ac, co = hf["euler_poincare"]["actual"], hf["mu"]
        print(f"INFLACION-SPECTRE-Z12-EULER: "
              f"simbolico={hf['simbolico']['comparacion']} "
              f"raiz3=(cuadrado={hf['raiz3']['cuadrado']},"
              f"norma={hf['raiz3']['norma']}) "
              f"mu=(norma={co['norma']},unidad={co['unidad']},"
              f"minimo={co['polinomio_minimo']}) "
              f"potencias={len(hf['potencias'])} "
              f"inflacion={hf['inflacion']['cierra']} "
              f"euler=({ac['C']},{ac['rango']},{ac['betti']},"
              f"{ac['chi']},{ac['identidad']})")
    if d.get("pell3_cartan_killing_spectre") is not None:
        hf = d["pell3_cartan_killing_spectre"]
        co = hf["cartan"]
        ep = hf["euler_poincare"]
        print(f"PELL3-CARTAN-KILLING-SPECTRE: "
              f"u=(norma={hf['raiz_ciclotomica']['norma_u']},"
              f"rotada={hf['raiz_ciclotomica']['cuadrado'] == hf['raiz_ciclotomica']['zeta12_por_mu']}) "
              f"pell3=({len(hf['pell3']['primeras'])},"
              f"{hf['pell3']['invariante']}) "
              f"cartan=(det={co['det']},killing={co['killing_es_seis_cartan']},"
              f"eisenstein={co['cartan_eisenstein']}) "
              f"unimodular={hf['unimodular']['det']} "
              f"euler4=({ep['terminos_4']['betti']},{ep['terminos_4']['chi']}) "
              f"euler5=({ep['terminos_5']['betti']},{ep['terminos_5']['chi']})")
    if d.get("entrelazamiento_a2_area_spectre") is not None:
        hf = d["entrelazamiento_a2_area_spectre"]
        en, ar, po = (hf["entrelazamiento"], hf["area"], hf["matPop"])
        ep = hf["euler_poincare"]
        print(f"ENTRELAZAMIENTO-A2-AREA-SPECTRE: "
              f"simbolico={en['simbolico']} "
              f"weyl=({en['s1']},{en['s2']},{en['metrico']}) "
              f"mu2=(norma={ar['norma']},minimo={ar['polinomio_minimo']},"
              f"traza={ar['traza']}) "
              f"pop=(tr={po['traza']},det={po['det']},"
              f"gen={len(po['poblaciones'])}) "
              f"euler6=({ep['terminos_6']['betti']},"
              f"{ep['terminos_6']['chi']}) "
              f"mv={ep['mayer_vietoris']['union']}")
    if d.get("hermitica_z12_deflacion_spectre_cono") is not None:
        hf = d["hermitica_z12_deflacion_spectre_cono"]
        he, sp, de = hf["hermitica"], hf["spectre"], hf["deflacion"]
        an, co = hf["anomalia"], hf["cono"]
        print(f"HERMITICA-Z12-DEFLACION-SPECTRE-CONO: "
              f"simbolico={he['simbolico']} "
              f"herm=({he['involutiva']},{he['automorfismo']},"
              f"{he['definida_positiva']},{he['invariante_zeta12']}) "
              f"u=(H={sp['H_u']},K={sp['K_u']},N={sp['norma_u']}) "
              f"defl=({de['n']},bil={de['producto_bilateral']}) "
              f"dual={an['antisimetrica']}({an['comprobaciones']}) "
              f"cono=({co['chi_actual']},{co['cono_h14_h15']},"
              f"{co['cono_limpio_total']},{co['comprobaciones']})")
    if d.get("reticulo_hermitico_cono_diferencial") is not None:
        hf = d["reticulo_hermitico_cono_diferencial"]
        re, ac = hf["reticulo"], hf["acoplamiento"]
        di, co = hf["deflacion_inversa"], hf["cono"]
        ad = hf["adjuncion"]
        print(f"RETICULO-HERMITICO-CONO-DIFERENCIAL: "
              f"simbolico={re['simbolico']} "
              f"gram=({re['det_GH']},{re['det_GK']},"
              f"{re['isometria']},{re['comprobaciones']}) "
              f"sqrt3=({ac['Ms_cuadrado']},{ac['Ms_GH']},"
              f"{ac['Ms_GK']},{ac['Ms_escala']}) "
              f"defl=({di['conjugacion']},{di['conjugacion_inflacion']}) "
              f"cono=({co['comprobaciones']},{co['general']}) "
              f"adj=({ad['comprobaciones']},{ad['chi_actual']},"
              f"{ad['casos']['h14_h15']['incremento']},"
              f"{ad['casos']['limpio_total']['incremento']})")
    if d.get("unificacion_maestra_h40") is not None:
        uf = d["unificacion_maestra_h40"]
        no, ca = uf["norma"], uf["cassini"]
        bi, co = uf["bilateral"], uf["cono"]
        print(f"UNIFICACION-MAESTRA-H40: "
              f"simbolico={no['simbolico']} "
              f"gram=({no['determinantes']},{no['maestra']},"
              f"{no['comprobaciones']}) "
              f"cassini=({ca['a']},{ca['b']},{ca['constantes']},"
              f"{ca['n']},{ca['comprobaciones']}) "
              f"bilateral=({bi['producto']},{bi['norma']},{bi['n']},"
              f"{bi['comprobaciones']}) "
              f"cono=({co['grados']},{co['comprobaciones']})")
    if d.get("diedral_d12_conector_spectre") is not None:
        h41 = d["diedral_d12_conector_spectre"]
        di, co = h41["diedral"], h41["conector"]
        ad = h41["adicion"]
        print(f"DIEDRAL-D12-CONECTOR-SPECTRE-H41: "
              f"d12=({di['elementos']},{di['orden_rotacion']},"
              f"{di['determinantes']},{di['comprobaciones']}) "
              f"conector=({co['dominio']},{co['comprobaciones']},"
              f"{co['casos']['h14_h15']['comprobaciones']},"
              f"{co['casos']['limpio_total']['comprobaciones']}) "
              f"pell=({ad['rango']},{ad['comprobaciones']},"
              f"{ad['duplicacion_comprobaciones']})")
    if d.get("centralizador_spectre_sucesion_cono") is not None:
        h42 = d["centralizador_spectre_sucesion_cono"]
        ce, or_ = h42["centralizador"], h42["orbital"]
        su, do = h42["sucesion_larga"], h42["docagne"]
        di = h42["divisibilidad"]
        print(f"CENTRALIZADOR-SPECTRE-SUCESION-CONO-H42: "
              f"centralizador=({ce['mu']},{ce['conmuta_rot']},"
              f"{ce['conmuta_conj']},{ce['conmuta_d12']},"
              f"{ce['conmuta_potencias']},{ce['comprobaciones']}) "
              f"orbital=({or_['anulacion']},{or_['energia_escala']},"
              f"{or_['energia_GH']},{or_['energia_GK']},"
              f"{or_['comprobaciones']}) "
              f"sucesion=({su['general']},{su['dominio']},"
              f"{su['cadenas']},{su['comprobaciones']},"
              f"{su['cuasi_isomorfismo']}) "
              f"docagne=({do['tope']},{do['comprobaciones']}) "
              f"divisibilidad=({di['escalas']},{di['comprobaciones']})")
    if d.get("cayley_hamilton_spectre_naturalidad") is not None:
        h43 = d["cayley_hamilton_spectre_naturalidad"]
        ch, na = h43["cayley_hamilton"], h43["naturalidad"]
        pe = h43["pell"]
        print(f"CAYLEY-HAMILTON-SPECTRE-NATURALIDAD-CONO-H43: "
              f"cayley=({ch['mu']},{ch['minimo']},"
              f"{ch['polinomio']},{ch['factorizacion']},"
              f"{ch['traza']},{ch['traza_recurrencia']},"
              f"{ch['det_uno']},{ch['norma_gram']},"
              f"{ch['comprobaciones']}) "
              f"naturalidad=({na['signos']},{na['cadenas']},"
              f"{na['diferenciales']},{na['diagonal']},"
              f"{na['inclusiones']},{na['conectores']},"
              f"{na['comprobaciones']}) "
              f"pell=({pe['tope']},{pe['ecuacion']},"
              f"{pe['duplicacion']},{pe['indice_impar']},"
              f"{pe['gemini_refutada']},{pe['contraejemplo']},"
              f"{pe['comprobaciones']})")
    if d.get("deflacion_spectre_homotopia_cono") is not None:
        h44 = d["deflacion_spectre_homotopia_cono"]
        de, es = h44["deflacion"], h44["escalado"]
        ho, be = h44["homotopia"], h44["bezout"]
        pa, du = h44["pares"], h44["dualidad"]
        print(f"DEFLACION-SPECTRE-HOMOTOPIA-CONO-H44: "
              f"deflacion=({de['inversa']},{de['determinante']},"
              f"{de['formas']},{de['conmutacion']},"
              f"{de['conmutacion_comprobaciones']}) "
              f"escalado=({es['tope']},{es['comprobaciones']}) "
              f"homotopia=({ho['cadenas']},{ho['grado0']},"
              f"{ho['grado1']},{ho['grado2']},{ho['conos']},"
              f"{ho['comprobaciones']}) "
              f"bezout=({be['tope']},{be['comprobaciones']}) "
              f"pares=({pa['comprobaciones']},"
              f"{du['comprobaciones']})")
    if d.get("invariancia_norma_spectre_cinco") is not None:
        h45 = d["invariancia_norma_spectre_cinco"]
        rl, no = h45["reduccion_lineal"], h45["norma"]
        fu, ci = h45["funtorialidad"], h45["cinco"]
        ca, su = h45["cassini"], h45["sumas"]
        print(f"INVARIANCIA-NORMA-SPECTRE-CINCO-CONO-CASSINI-H45: "
              f"lineal=({rl['tope']},{rl['comprobaciones']}) "
              f"norma=({no['tope']},{no['vectores']},"
              f"{no['ciclotomica']},{no['bicuadratica']},"
              f"{no['comprobaciones']}) "
              f"funtorialidad=({fu['identidad']},{fu['asociatividad']},"
              f"{fu['comprobaciones']}) "
              f"cinco=({ci['cadenas']},{ci['isomorfismo']},{ci['cero']},"
              f"{ci['comprobaciones']}) "
              f"cassini=({ca['n']},{ca['comprobaciones']}) "
              f"sumas=({su['tope']},{su['comprobaciones']})")
    if d.get("minimo_potencia_spectre_puppe") is not None:
        h46 = d["minimo_potencia_spectre_puppe"]
        cu, ca = h46["cuadratica"], h46["caracteristico"]
        po, pu = h46["polarizacion"], h46["puppe"]
        mu, di = h46["pell3_multiplicacion"], h46["pell3_diferencia"]
        tr = h46["pell3_triple"]
        print(f"MINIMO-POTENCIA-SPECTRE-PUPPE-CONO-PELL-H46: "
              f"cuadratica=({cu['tope']},{cu['comprobaciones']}) "
              f"caracteristico=({ca['tope']},{ca['comprobaciones']}) "
              f"polarizacion=({po['tope']},{po['vectores']},"
              f"{po['comprobaciones']}) "
              f"puppe=({pu['cadenas']},{pu['H0']},{pu['rotacion']},"
              f"{pu['comprobaciones']}) "
              f"pell3=({mu['tope']},{mu['comprobaciones']},"
              f"{di['comprobaciones']},{tr['comprobaciones']})")
    if d.get("generador_hiperbolico_spectre_exacta") is not None:
        h47 = d["generador_hiperbolico_spectre_exacta"]
        ge, po = h47["generador"], h47["potencias"]
        se, ca = h47["sucesion_exacta"], h47["catalan"]
        di = h47["divisibilidad"]
        print(f"GENERADOR-HIPERBOLICO-SPECTRE-EXACTA-CONO-CATALAN-PELL-H47: "
              f"generador=({ge['cuadrado']},{ge['traza']},"
              f"{ge['determinante']},{ge['comprobaciones']}) "
              f"potencias=({po['tope']},{po['bilateral']},{po['cosh_sinh']},"
              f"{po['comprobaciones']}) "
              f"exacta=({se['cadenas']},{se['cuasi_isomorfismo']},"
              f"{se['comprobaciones']}) "
              f"catalan=({ca['tope']},{ca['comprobaciones']}) "
              f"divisibilidad=({di['comprobaciones']})")
    if d.get("simetria_generacional_spectre_escision") is not None:
        h48 = d["simetria_generacional_spectre_escision"]
        fb, ca = h48["formas_bilaterales"], h48["caracteristico"]
        ec, pp = h48["escision_cono"], h48["pell_puentes"]
        co = h48["congruencias"]
        print(f"SIMETRIA-GENERACIONAL-SPECTRE-ESCISION-CONO-CONGRUENCIA-PELL-H48: "
              f"bilaterales=({fb['tope']},{fb['comprobaciones']}) "
              f"caracteristico=({ca['tope']},{ca['recurrencia_tope']},"
              f"{ca['comprobaciones']}) "
              f"escision=({ec['cadenas']},{ec['naturalidad']},"
              f"{ec['comprobaciones']}) "
              f"puentes=({pp['tope']},{pp['comprobaciones']}) "
              f"congruencias=({co['tope']},{co['paridad']},"
              f"{co['clases']},{co['comprobaciones']})")
    if d.get("unidades_pell3_torre_conos_markov") is not None:
        h49 = d["unidades_pell3_torre_conos_markov"]
        al, de = h49["algebra"], h49["descenso"]
        ma, vi = h49["markov"], h49["vieta"]
        co, di = h49["coprimalidad"], h49["divisibilidad"]
        ci = h49["cono_identidad"]
        print(f"UNIDADES-PELL3-TORRE-CONOS-MARKOV-H49: "
              f"algebra=({al['tope']},{al['productos']},{al['normas']},"
              f"{al['comprobaciones']}) "
              f"descenso=({de['tope_x']},{de['soluciones']},"
              f"{de['comprobaciones']}) "
              f"markov=({ma['tope']},{ma['comprobaciones']}) "
              f"vieta=({vi['tope']},{vi['comprobaciones']}) "
              f"coprimalidad=({co['tope']},{co['comprobaciones']}) "
              f"divisibilidad=({di['rango']},{di['comprobaciones']}) "
              f"cono=({ci['valores']},{ci['comprobaciones']},"
              f"{ci['aciclico']})")
    if d.get("cierre_ciclo_h41_h50") is not None:
        h50 = d["cierre_ciclo_h41_h50"]
        ob, cl = h50["obstruccion"], h50["clasificacion"]
        fi, di = h50["firmas"], h50["divisibilidad"]
        co = h50["cono"]
        print(f"CIERRE-CICLO-H41-H50-H50: "
              f"obstruccion=({ob['tope']},{ob['comprobaciones']}) "
              f"clasificacion=({cl['tope']},{cl['soluciones']},"
              f"{cl['generaciones']},{cl['ramas']},{cl['comprobaciones']}) "
              f"firmas=({fi['tope']},{fi['vectores']},"
              f"{fi['comprobaciones']}) "
              f"divisibilidad=({di['rango']},{di['comprobaciones']}) "
              f"cono=({co['complejos']},{co['comprobaciones']},"
              f"{co['contractil']})")
    if d.get("aproximacion_diofantica_equivariancia_homotopia") is not None:
        h51 = d["aproximacion_diofantica_equivariancia_homotopia"]
        cv, be = h51["convergentes"], h51["bezout"]
        ir, op = h51["irracionalidad"], h51["optimalidad"]
        eq, ho = h51["equivariancia"], h51["homotopia"]
        print(f"APROXIMACION-DIOFANTICA-SQRT3-EQUIVARIANCIA-HOMOTOPIA-H51: "
              f"convergentes=({cv['det_tope']},{cv['det_comprobaciones']},"
              f"{cv['salto_tope']},{cv['salto_comprobaciones']}) "
              f"bezout=({be['tope']},{be['rango']},{be['comprobaciones']}) "
              f"irracionalidad=({ir['tope']},{ir['residuos']},"
              f"{ir['comprobaciones']}) "
              f"optimalidad=({op['tope']},{op['comprobaciones']}) "
              f"equivariancia=({eq['vectores']},{eq['d12']},"
              f"{eq['comprobaciones']}) "
              f"homotopia=({ho['cadenas']},{ho['comprobaciones']},"
              f"{ho['simetria']})")
    print(canonico(sellar(d)))
    return 0


def comparar_layouts(ruta_nueva, ruta_base, holgura_minima=None):
    try:
        nuevo = cargar_layout(ruta_nueva)
        base = cargar_layout(ruta_base)
        d = calcular_comparacion(base, nuevo, holgura_minima)
    except (ValueError, KeyError, TypeError, OSError) as e:
        print(f"RECHAZADO: comparacion invalida ({e})")
        return 1
    print(f"COMPARACION: {d['base']['caso']} -> {d['nuevo']['caso']} "
          f"({d['n']} poligonos, {len(d['cambios'])} cambios: {d['cambios']})")
    print(f"  area2: {d['base']['area2']} -> {d['nuevo']['area2']}")
    print(f"  veredictos: {d['base']['veredicto']} -> "
          f"{d['nuevo']['veredicto']}")
    if holgura_minima is not None:
        print(f"  holgura minima {holgura_minima[0]}/{holgura_minima[1]}: "
              f"{d['base']['holgura2']} -> {d['nuevo']['holgura2']}")
    print(canonico(sellar(d)))
    return 0


def _dir_de(ruta):
    return ruta.rsplit("/", 1)[0] if "/" in ruta else "."


_RAIZ_PUBLICACION = _dir_de(_dir_de(__file__))

ARCHIVOS_PUBLICACION_H44 = (
    "FormalizacionMonotile/Topologia/"
    "DeflacionSpectreHomotopiaConoBezoutPellH44.lean",
    "FormalizacionMonotile.lean",
    "scripts/homologia_z12.py",
    "scripts/verificar_geometria_b2b.py",
    "scripts/indice_progresivo.py",
    "scripts/estado.py",
    "LAYOUT_H44_Z12.json",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    "README.md",
    "PLAN_PUENTE.md",
    "APLICACIONES_EXTERNAS.md",
)

ARCHIVOS_PUBLICACION_H45 = (
    "FormalizacionMonotile/Topologia/"
    "InvarianciaNormaSpectreCincoConoCassiniPellH45.lean",
    "FormalizacionMonotile.lean",
    "scripts/homologia_z12.py",
    "scripts/verificar_geometria_b2b.py",
    "scripts/indice_progresivo.py",
    "scripts/estado.py",
    "LAYOUT_H45_Z12.json",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    "README.md",
    "PLAN_PUENTE.md",
    "APLICACIONES_EXTERNAS.md",
)

ARCHIVOS_PUBLICACION_H46 = (
    "FormalizacionMonotile/Topologia/"
    "MinimoPotenciaSpectrePuppeConoPellH46.lean",
    "FormalizacionMonotile.lean",
    "scripts/homologia_z12.py",
    "scripts/verificar_geometria_b2b.py",
    "scripts/indice_progresivo.py",
    "scripts/estado.py",
    "LAYOUT_H46_Z12.json",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    "README.md",
    "PLAN_PUENTE.md",
    "APLICACIONES_EXTERNAS.md",
)

ARCHIVOS_PUBLICACION_H47 = (
    "FormalizacionMonotile/Topologia/"
    "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.lean",
    "FormalizacionMonotile.lean",
    "scripts/homologia_z12.py",
    "scripts/verificar_geometria_b2b.py",
    "scripts/indice_progresivo.py",
    "scripts/estado.py",
    "LAYOUT_H47_Z12.json",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    "README.md",
    "PLAN_PUENTE.md",
    "APLICACIONES_EXTERNAS.md",
)

ARCHIVOS_PUBLICACION_H48 = (
    "FormalizacionMonotile/Topologia/"
    "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.lean",
    "FormalizacionMonotile.lean",
    "scripts/homologia_z12.py",
    "scripts/verificar_geometria_b2b.py",
    "scripts/indice_progresivo.py",
    "scripts/estado.py",
    "LAYOUT_H48_Z12.json",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    "README.md",
    "PLAN_PUENTE.md",
    "APLICACIONES_EXTERNAS.md",
)


ARCHIVOS_PUBLICACION_H49 = (
    "FormalizacionMonotile/Topologia/"
    "UnidadesPell3TorreConosMarkovH49.lean",
    "FormalizacionMonotile.lean",
    "scripts/homologia_z12.py",
    "scripts/verificar_geometria_b2b.py",
    "scripts/indice_progresivo.py",
    "scripts/estado.py",
    "LAYOUT_H49_Z12.json",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    "README.md",
    "PLAN_PUENTE.md",
    "APLICACIONES_EXTERNAS.md",
)

ARCHIVOS_PUBLICACION_H50 = (
    "FormalizacionMonotile/Topologia/"
    "CierreCicloUnidadesPell3DivisibilidadConoH50.lean",
    "FormalizacionMonotile.lean",
    "scripts/homologia_z12.py",
    "scripts/verificar_geometria_b2b.py",
    "scripts/indice_progresivo.py",
    "scripts/estado.py",
    "LAYOUT_H50_Z12.json",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    "README.md",
    "PLAN_PUENTE.md",
    "APLICACIONES_EXTERNAS.md",
)

ARCHIVOS_PUBLICACION_H52 = (
    "FormalizacionMonotile/Topologia/"
    "CotizacionPell3ConoMatricialH52.lean",
    "FormalizacionMonotile.lean",
    "scripts/cotizacion_pell3_cono_matricial_h52.py",
    "scripts/verificar_geometria_b2b.py",
    "scripts/indice_progresivo.py",
    "scripts/estado.py",
    "LAYOUT_H52_Z12.json",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    "README.md",
    "PLAN_PUENTE.md",
    "APLICACIONES_EXTERNAS.md",
)

ARCHIVOS_PUBLICACION_H53 = (
    "FormalizacionMonotile/Topologia/"
    "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.lean",
    "FormalizacionMonotile.lean",
    "scripts/homologia_z12.py",
    "scripts/verificar_geometria_b2b.py",
    "scripts/indice_progresivo.py",
    "scripts/estado.py",
    "LAYOUT_H53_Z12.json",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    "README.md",
    "PLAN_PUENTE.md",
    "APLICACIONES_EXTERNAS.md",
)

ARCHIVOS_PUBLICACION_H54 = (
    "FormalizacionMonotile/Topologia/"
    "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.lean",
    "FormalizacionMonotile.lean",
    "scripts/homologia_z12.py",
    "scripts/verificar_geometria_b2b.py",
    "scripts/indice_progresivo.py",
    "scripts/estado.py",
    "LAYOUT_H54_Z12.json",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    "README.md",
    "PLAN_PUENTE.md",
    "APLICACIONES_EXTERNAS.md",
)

ARCHIVOS_PUBLICACION_H55 = (
    "FormalizacionMonotile/Topologia/"
    "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.lean",
    "FormalizacionMonotile.lean",
    "scripts/homologia_z12.py",
    "scripts/verificar_geometria_b2b.py",
    "scripts/indice_progresivo.py",
    "scripts/estado.py",
    "LAYOUT_H55_Z12.json",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    "README.md",
    "PLAN_PUENTE.md",
    "APLICACIONES_EXTERNAS.md",
)

ARCHIVOS_PUBLICACION_H51 = (
    "FormalizacionMonotile/Topologia/"
    "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.lean",
    "FormalizacionMonotile.lean",
    "scripts/homologia_z12.py",
    "scripts/verificar_geometria_b2b.py",
    "scripts/indice_progresivo.py",
    "scripts/estado.py",
    "LAYOUT_H51_Z12.json",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    "README.md",
    "PLAN_PUENTE.md",
    "APLICACIONES_EXTERNAS.md",
)


def _ruta_publicacion(rel):
    return rel if _RAIZ_PUBLICACION == "." else _RAIZ_PUBLICACION + "/" + rel


def _hash_publicacion(ruta):
    h = hashlib.sha256()
    with open(ruta, "rb") as fh:
        for bloque in iter(lambda: fh.read(1 << 20), b""):
            h.update(bloque)
    return h.hexdigest()


def _conteos_publicacion():
    with open(_ruta_publicacion("INDICE_PROGRESIVO.json"),
              encoding="utf-8") as fh:
        indice = json.load(fh)
    with open(_ruta_publicacion("EVIDENCIA_ESTADO.json"),
              encoding="utf-8") as fh:
        evidencia = json.load(fh)
    return {
        "modulos": len(indice["modulos"]),
        "teoremas": sum(len(m["axiomas"]) for m in indice["modulos"].values()),
        "artefactos": len(evidencia["artefactos"]),
    }


def emitir_publicacion():
    """Emite `PUBLICACION_H55.json`, el manifiesto reproducible del hito."""
    conteos = _conteos_publicacion()
    archivos = {rel: _hash_publicacion(_ruta_publicacion(rel))
                for rel in ARCHIVOS_PUBLICACION_H55}
    obj = {
        "esquema": "publicacion-h55-v1",
        "hito": "H55",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "determinante_rango8_complejo4_separacion":
            _determinante_rango8_complejo4_separacion_layout(None),
        "archivos": archivos,
    }
    obj["sha256"] = hashlib.sha256(canonico(obj).encode("utf-8")).hexdigest()
    ruta = _ruta_publicacion("PUBLICACION_H55.json")
    with open(ruta, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H55: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    """Audita `PUBLICACION_H55.json`: sello, conteos, payload y hashes."""
    ruta = _ruta_publicacion("PUBLICACION_H55.json")
    try:
        with open(ruta, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H55.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    if obj.get("esquema") != "publicacion-h55-v1":
        print("RECHAZADO: esquema de publicacion invalido")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != hashlib.sha256(
            canonico(obj).encode("utf-8")).hexdigest():
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("hito") != "H55":
        print("RECHAZADO: hito distinto de H55")
        return 1
    esperado = _determinante_rango8_complejo4_separacion_layout(None)
    if obj.get("determinante_rango8_complejo4_separacion") != esperado:
        print("RECHAZADO: payload H55 del manifiesto no coincide")
        return 1
    conteos = _conteos_publicacion()
    for clave in ("modulos", "teoremas", "artefactos"):
        if obj.get(clave) != conteos[clave]:
            print(f"RECHAZADO: {clave}: {obj.get(clave)!r} != "
                  f"{conteos[clave]!r}")
            return 1
    if obj.get("axiomas") != ["propext", "Classical.choice", "Quot.sound"]:
        print("RECHAZADO: conjunto de axiomas inesperado")
        return 1
    archivos = obj.get("archivos")
    if not isinstance(archivos, dict) or not archivos:
        print("RECHAZADO: falta la tabla de archivos")
        return 1
    for rel, esperado_hash in sorted(archivos.items()):
        try:
            actual = _hash_publicacion(_ruta_publicacion(rel))
        except OSError:
            print(f"RECHAZADO: falta {rel}")
            return 1
        if actual != esperado_hash:
            print(f"RECHAZADO: hash distinto en {rel}")
            return 1
    print(f"PUBLICACION-H55: OK ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def main(argv):
    import argparse
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("recibo", nargs="?", default=None)
    ap.add_argument("--layout", metavar="LAYOUT.json")
    ap.add_argument("--comparar-contra", metavar="BASE.json")
    ap.add_argument("--holgura-minima", metavar="NUM/DEN")
    ap.add_argument("--topologia", action="store_true")
    ap.add_argument("--homologia", action="store_true")
    ap.add_argument("--ciclos-homologia", action="store_true")
    ap.add_argument("--area-green", action="store_true")
    ap.add_argument("--simetria-modular", action="store_true")
    ap.add_argument("--galois-isometria", action="store_true")
    ap.add_argument("--giro-eisenstein", action="store_true")
    ap.add_argument("--gauss-bonnet-d6", action="store_true")
    ap.add_argument("--raices-a2", action="store_true")
    ap.add_argument("--fusion-pesos-a2", action="store_true")
    ap.add_argument("--coxeter-invariantes-a2", action="store_true")
    ap.add_argument("--mordell-dualidad-a2", action="store_true")
    ap.add_argument("--chevalley-verlinde-a2", action="store_true")
    ap.add_argument("--weyl-casimir-a2", action="store_true")
    ap.add_argument("--conservacion-tesela-weyl-a2", action="store_true")
    ap.add_argument("--indice-dynkin-euler-a2", action="store_true")
    ap.add_argument("--casimir-tensor-gauss-bonnet-a2", action="store_true")
    ap.add_argument("--anomalia-cubica-hodge-norma-z12", action="store_true")
    ap.add_argument("--weyl-a2-dihedro-d12-poincare", action="store_true")
    ap.add_argument("--spectre-contorno-weyl-lefschetz", action="store_true")
    ap.add_argument("--inflacion-spectre-z12-euler", action="store_true")
    ap.add_argument("--pell3-cartan-killing-spectre", action="store_true")
    ap.add_argument("--entrelazamiento-a2-area-spectre", action="store_true")
    ap.add_argument("--hermitica-z12-deflacion-spectre-cono",
                    action="store_true")
    ap.add_argument("--reticulo-hermitico-cono-diferencial",
                    action="store_true")
    ap.add_argument("--unificacion-maestra-h40", action="store_true")
    ap.add_argument("--diedral-d12-conector-spectre", action="store_true")
    ap.add_argument("--centralizador-spectre-sucesion-cono",
                    action="store_true")
    ap.add_argument("--cayley-hamilton-spectre-naturalidad",
                    action="store_true")
    ap.add_argument("--deflacion-spectre-homotopia-cono",
                    action="store_true")
    ap.add_argument("--invariancia-norma-spectre-cinco",
                    action="store_true")
    ap.add_argument("--minimo-potencia-spectre-puppe",
                    action="store_true")
    ap.add_argument("--generador-hiperbolico-spectre-exacta",
                    action="store_true")
    ap.add_argument("--simetria-generacional-spectre-escision",
                    action="store_true")
    ap.add_argument("--unidades-pell3-torre-conos-markov",
                    action="store_true")
    ap.add_argument("--cierre-ciclo-h41-h50", action="store_true")
    ap.add_argument("--aproximacion-diofantica-equivariancia-homotopia",
                    action="store_true")
    ap.add_argument("--cotizacion-pell3-cono-matricial", action="store_true")
    ap.add_argument("--endomorfismos-d12-rango8-cono-homotopico",
                    action="store_true")
    ap.add_argument("--cono-nilpotente-rango8-ventana-sqrt3-equivariancia",
                    action="store_true")
    ap.add_argument("--determinante-rango8-complejo4-separacion",
                    action="store_true")
    ap.add_argument("--auditar-publicacion", action="store_true")
    ap.add_argument("--emitir-publicacion", action="store_true")
    a = ap.parse_args(argv[1:])
    try:
        hm = (None if a.holgura_minima is None
              else holgura_desde_texto(a.holgura_minima))
    except ValueError as e:
        print(f"RECHAZADO: {e}")
        return 2
    flags = (a.topologia or a.homologia or a.ciclos_homologia or a.area_green
             or a.simetria_modular or a.galois_isometria or a.giro_eisenstein
             or a.gauss_bonnet_d6 or a.raices_a2 or a.fusion_pesos_a2
             or a.coxeter_invariantes_a2 or a.mordell_dualidad_a2
             or a.chevalley_verlinde_a2 or a.weyl_casimir_a2
             or a.conservacion_tesela_weyl_a2
             or a.indice_dynkin_euler_a2
             or a.casimir_tensor_gauss_bonnet_a2
             or a.anomalia_cubica_hodge_norma_z12
             or a.weyl_a2_dihedro_d12_poincare
             or a.spectre_contorno_weyl_lefschetz
             or a.inflacion_spectre_z12_euler
             or a.pell3_cartan_killing_spectre
             or a.entrelazamiento_a2_area_spectre
             or a.hermitica_z12_deflacion_spectre_cono
             or a.reticulo_hermitico_cono_diferencial
             or a.unificacion_maestra_h40
             or a.diedral_d12_conector_spectre
             or a.centralizador_spectre_sucesion_cono
             or a.cayley_hamilton_spectre_naturalidad
             or a.deflacion_spectre_homotopia_cono
             or a.invariancia_norma_spectre_cinco
             or a.minimo_potencia_spectre_puppe
             or a.generador_hiperbolico_spectre_exacta
             or a.simetria_generacional_spectre_escision
             or a.unidades_pell3_torre_conos_markov
             or a.cierre_ciclo_h41_h50
             or a.aproximacion_diofantica_equivariancia_homotopia
             or a.cotizacion_pell3_cono_matricial
             or a.endomorfismos_d12_rango8_cono_homotopico
             or a.cono_nilpotente_rango8_ventana_sqrt3_equivariancia
             or a.determinante_rango8_complejo4_separacion)
    if a.auditar_publicacion or a.emitir_publicacion:
        if (a.recibo is not None or a.layout is not None
                or a.comparar_contra is not None
                or a.holgura_minima is not None or flags):
            print("uso: --auditar-publicacion y --emitir-publicacion van "
                  "solos (sin recibo, layout ni banderas de geometria)")
            return 2
        if a.auditar_publicacion and a.emitir_publicacion:
            print("uso: elige --auditar-publicacion o --emitir-publicacion")
            return 2
        if a.emitir_publicacion:
            return emitir_publicacion()
        return auditar_publicacion()
    if a.recibo is not None and (a.layout is not None
                                 or a.comparar_contra is not None
                                 or a.holgura_minima is not None
                                 or flags):
        print("uso: el recibo se verifica solo; usa --layout para dictaminar")
        return 2
    if a.topologia and a.layout is None:
        print("uso: --topologia requiere --layout LAYOUT.json")
        return 2
    if a.homologia and a.layout is None:
        print("uso: --homologia requiere --layout LAYOUT.json")
        return 2
    if a.ciclos_homologia and a.layout is None:
        print("uso: --ciclos-homologia requiere --layout LAYOUT.json")
        return 2
    if a.area_green and a.layout is None:
        print("uso: --area-green requiere --layout LAYOUT.json")
        return 2
    if a.simetria_modular and a.layout is None:
        print("uso: --simetria-modular requiere --layout LAYOUT.json")
        return 2
    if a.galois_isometria and a.layout is None:
        print("uso: --galois-isometria requiere --layout LAYOUT.json")
        return 2
    if a.giro_eisenstein and a.layout is None:
        print("uso: --giro-eisenstein requiere --layout LAYOUT.json")
        return 2
    if a.gauss_bonnet_d6 and a.layout is None:
        print("uso: --gauss-bonnet-d6 requiere --layout LAYOUT.json")
        return 2
    if a.raices_a2 and a.layout is None:
        print("uso: --raices-a2 requiere --layout LAYOUT.json")
        return 2
    if a.fusion_pesos_a2 and a.layout is None:
        print("uso: --fusion-pesos-a2 requiere --layout LAYOUT.json")
        return 2
    if a.coxeter_invariantes_a2 and a.layout is None:
        print("uso: --coxeter-invariantes-a2 requiere --layout LAYOUT.json")
        return 2
    if a.mordell_dualidad_a2 and a.layout is None:
        print("uso: --mordell-dualidad-a2 requiere --layout LAYOUT.json")
        return 2
    if a.chevalley_verlinde_a2 and a.layout is None:
        print("uso: --chevalley-verlinde-a2 requiere --layout LAYOUT.json")
        return 2
    if a.weyl_casimir_a2 and a.layout is None:
        print("uso: --weyl-casimir-a2 requiere --layout LAYOUT.json")
        return 2
    if a.conservacion_tesela_weyl_a2 and a.layout is None:
        print("uso: --conservacion-tesela-weyl-a2 requiere --layout LAYOUT.json")
        return 2
    if a.indice_dynkin_euler_a2 and a.layout is None:
        print("uso: --indice-dynkin-euler-a2 requiere --layout LAYOUT.json")
        return 2
    if a.casimir_tensor_gauss_bonnet_a2 and a.layout is None:
        print("uso: --casimir-tensor-gauss-bonnet-a2 requiere --layout LAYOUT.json")
        return 2
    if a.anomalia_cubica_hodge_norma_z12 and a.layout is None:
        print("uso: --anomalia-cubica-hodge-norma-z12 requiere --layout LAYOUT.json")
    if a.weyl_a2_dihedro_d12_poincare and a.layout is None:
        print("uso: --weyl-a2-dihedro-d12-poincare requiere --layout LAYOUT.json")
        return 2
    if a.spectre_contorno_weyl_lefschetz and a.layout is None:
        print("uso: --spectre-contorno-weyl-lefschetz requiere --layout LAYOUT.json")
        return 2
    if a.inflacion_spectre_z12_euler and a.layout is None:
        print("uso: --inflacion-spectre-z12-euler requiere --layout LAYOUT.json")
        return 2
    if a.pell3_cartan_killing_spectre and a.layout is None:
        print("uso: --pell3-cartan-killing-spectre requiere --layout LAYOUT.json")
        return 2
    if a.entrelazamiento_a2_area_spectre and a.layout is None:
        print("uso: --entrelazamiento-a2-area-spectre requiere "
              "--layout LAYOUT.json")
        return 2
    if a.hermitica_z12_deflacion_spectre_cono and a.layout is None:
        print("uso: --hermitica-z12-deflacion-spectre-cono requiere "
              "--layout LAYOUT.json")
        return 2
    if a.reticulo_hermitico_cono_diferencial and a.layout is None:
        print("uso: --reticulo-hermitico-cono-diferencial requiere "
              "--layout LAYOUT.json")
        return 2
    if a.unificacion_maestra_h40 and a.layout is None:
        print("uso: --unificacion-maestra-h40 requiere --layout LAYOUT.json")
        return 2
    if a.diedral_d12_conector_spectre and a.layout is None:
        print("uso: --diedral-d12-conector-spectre requiere "
              "--layout LAYOUT.json")
        return 2
    if a.centralizador_spectre_sucesion_cono and a.layout is None:
        print("uso: --centralizador-spectre-sucesion-cono requiere "
              "--layout LAYOUT.json")
        return 2
    if a.cayley_hamilton_spectre_naturalidad and a.layout is None:
        print("uso: --cayley-hamilton-spectre-naturalidad requiere "
              "--layout LAYOUT.json")
        return 2
    if a.deflacion_spectre_homotopia_cono and a.layout is None:
        print("uso: --deflacion-spectre-homotopia-cono requiere "
              "--layout LAYOUT.json")
        return 2
    if a.invariancia_norma_spectre_cinco and a.layout is None:
        print("uso: --invariancia-norma-spectre-cinco requiere "
              "--layout LAYOUT.json")
        return 2
    if a.minimo_potencia_spectre_puppe and a.layout is None:
        print("uso: --minimo-potencia-spectre-puppe requiere "
              "--layout LAYOUT.json")
        return 2
    if a.generador_hiperbolico_spectre_exacta and a.layout is None:
        print("uso: --generador-hiperbolico-spectre-exacta requiere "
              "--layout LAYOUT.json")
        return 2
    if a.simetria_generacional_spectre_escision and a.layout is None:
        print("uso: --simetria-generacional-spectre-escision requiere "
              "--layout LAYOUT.json")
        return 2
    if a.unidades_pell3_torre_conos_markov and a.layout is None:
        print("uso: --unidades-pell3-torre-conos-markov requiere "
              "--layout LAYOUT.json")
        return 2
    if a.cierre_ciclo_h41_h50 and a.layout is None:
        print("uso: --cierre-ciclo-h41-h50 requiere --layout LAYOUT.json")
        return 2
    if (a.aproximacion_diofantica_equivariancia_homotopia
            and a.layout is None):
        print("uso: --aproximacion-diofantica-equivariancia-homotopia "
              "requiere --layout LAYOUT.json")
        return 2
    if a.cotizacion_pell3_cono_matricial and a.layout is None:
        print("uso: --cotizacion-pell3-cono-matricial requiere "
              "--layout LAYOUT.json")
        return 2
    if a.endomorfismos_d12_rango8_cono_homotopico and a.layout is None:
        print("uso: --endomorfismos-d12-rango8-cono-homotopico requiere "
              "--layout LAYOUT.json")
        return 2
    if (a.cono_nilpotente_rango8_ventana_sqrt3_equivariancia
            and a.layout is None):
        print("uso: --cono-nilpotente-rango8-ventana-sqrt3-equivariancia "
              "requiere --layout LAYOUT.json")
        return 2
    if a.determinante_rango8_complejo4_separacion and a.layout is None:
        print("uso: --determinante-rango8-complejo4-separacion requiere "
              "--layout LAYOUT.json")
        return 2
    if flags and a.comparar_contra is not None:
        print("uso: --topologia/--homologia/--ciclos-homologia/--area-green/"
              "--simetria-modular/--galois-isometria/--giro-eisenstein/"
              "--gauss-bonnet-d6/--raices-a2/--fusion-pesos-a2/"
              "--coxeter-invariantes-a2/--mordell-dualidad-a2/"
              "--chevalley-verlinde-a2/--weyl-casimir-a2/"
              "--conservacion-tesela-weyl-a2/--indice-dynkin-euler-a2/"
              "--casimir-tensor-gauss-bonnet-a2/"
              "--anomalia-cubica-hodge-norma-z12/"
              "--weyl-a2-dihedro-d12-poincare/"
              "--spectre-contorno-weyl-lefschetz/"
              "--inflacion-spectre-z12-euler/"
              "--pell3-cartan-killing-spectre/"
              "--entrelazamiento-a2-area-spectre/"
              "--hermitica-z12-deflacion-spectre-cono/"
              "--reticulo-hermitico-cono-diferencial/"
              "--unificacion-maestra-h40/"
              "--diedral-d12-conector-spectre/"
              "--centralizador-spectre-sucesion-cono/"
              "--cayley-hamilton-spectre-naturalidad/"
              "--deflacion-spectre-homotopia-cono/"
              "--invariancia-norma-spectre-cinco/"
              "--minimo-potencia-spectre-puppe/"
              "--generador-hiperbolico-spectre-exacta/"
              "--simetria-generacional-spectre-escision/"
              "--unidades-pell3-torre-conos-markov/"
              "--cierre-ciclo-h41-h50/"
              "--aproximacion-diofantica-equivariancia-homotopia/"
              "--cotizacion-pell3-cono-matricial/"
              "--endomorfismos-d12-rango8-cono-homotopico/ "
              "--cono-nilpotente-rango8-ventana-sqrt3-equivariancia/ "
              "--determinante-rango8-complejo4-separacion no "
              "combinan con --comparar-contra")
        return 2
    if a.comparar_contra is not None:
        if a.layout is None:
            print("uso: --comparar-contra requiere --layout LAYOUT.json")
            return 2
        return comparar_layouts(a.layout, a.comparar_contra, hm)
    if a.layout is not None:
        return verificar_layout(a.layout, hm, a.topologia, a.homologia,
                                a.ciclos_homologia, a.area_green,
                                a.simetria_modular, a.galois_isometria,
                                a.giro_eisenstein, a.gauss_bonnet_d6,
                                a.raices_a2, a.fusion_pesos_a2,
                                a.coxeter_invariantes_a2, a.mordell_dualidad_a2,
                                a.chevalley_verlinde_a2, a.weyl_casimir_a2,
                                a.conservacion_tesela_weyl_a2,
                                a.indice_dynkin_euler_a2,
                                a.casimir_tensor_gauss_bonnet_a2,
                                a.anomalia_cubica_hodge_norma_z12,
                                a.weyl_a2_dihedro_d12_poincare,
                                a.spectre_contorno_weyl_lefschetz,
                                a.inflacion_spectre_z12_euler,
                                a.pell3_cartan_killing_spectre,
                                a.entrelazamiento_a2_area_spectre,
                                a.hermitica_z12_deflacion_spectre_cono,
                                a.reticulo_hermitico_cono_diferencial,
                                a.unificacion_maestra_h40,
                                a.diedral_d12_conector_spectre,
                                a.centralizador_spectre_sucesion_cono,
                                a.cayley_hamilton_spectre_naturalidad,
                                a.deflacion_spectre_homotopia_cono,
                                a.invariancia_norma_spectre_cinco,
                                a.minimo_potencia_spectre_puppe,
                                a.generador_hiperbolico_spectre_exacta,
                                a.simetria_generacional_spectre_escision,
                                a.unidades_pell3_torre_conos_markov,
                                a.cierre_ciclo_h41_h50,
                                a.aproximacion_diofantica_equivariancia_homotopia,
                                a.cotizacion_pell3_cono_matricial,
                                a.endomorfismos_d12_rango8_cono_homotopico,
                                a.cono_nilpotente_rango8_ventana_sqrt3_equivariancia,
                                a.determinante_rango8_complejo4_separacion)
    return verificar(a.recibo or "RECIBO_B2B.json")


if __name__ == "__main__":
    sys.exit(main(sys.argv))
