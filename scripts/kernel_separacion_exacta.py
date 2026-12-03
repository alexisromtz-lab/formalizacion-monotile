#!/usr/bin/env python3
"""Motor de geometria exacta en Z[zeta12]: la misma logica que `ContactoZ12.lean`.

  python3 scripts/kernel_separacion_exacta.py --self-test   # RC 0 si el motor y Lean dicen lo mismo
  python3 scripts/kernel_separacion_exacta.py --benchmark   # poda por doble sombra medida

Por que existe
--------------
`FormalizacionMonotile/Spectre/ContactoZ12.lean` certifica, sin Mathlib y sin
`sorry`, que dos aristas del reticulo de 12 pliegues no se tocan si sus cajas se
separan en **alguna** de las dos sombras enteras `(a,c)` y `(b,d)`. Este script
exporta esa misma decision a Python de stdlib pura, con `int` exacto, para que un
consumidor externo (CI, CAD, nesting textil) pueda usarla sin instalar Lean.

Que comprueba `--self-test`
---------------------------
No re-demuestra nada: verifica **paridad** contra los casos del modulo Lean.

* `proj_injective`: las dos sombras juntas no colapsan puntos distintos.
* `h0/h1` y `v0/v1`: los dos testigos no vacuos del modulo se separan.
* `hexagono_sin_cruces`: los tres pares de lados no adyacentes no se cruzan.
* `spectre_contorno_simple`: las 77 parejas no adyacentes de las 14 aristas.
* `spectre_par_sin_contacto`: las 196 parejas Spectre / copia girada 30° + zeta.
* `onSegZ`: paridad con la pertenencia racional exacta al segmento cerrado.
* `no_contact_of_either_shadow_boxDisj`: sobre las parejas separadas, ningun
  punto entero de la caja comun cae en ambos segmentos.

Cero `float` en la geometria. El benchmark usa nanosegundos enteros y
`fractions.Fraction` para el porcentaje y el cociente de tiempos.
"""
import argparse
import json
import sys
import time
from fractions import Fraction
from itertools import product

# ---------------------------------------------------------------------------
# Z[zeta12]: a + b*zeta + c*zeta^2 + d*zeta^3, con zeta^4 = zeta^2 - 1.
# ---------------------------------------------------------------------------


def rot30(p):
    """Multiplicar por zeta (giro de 30 grados)."""
    a, b, c, d = p
    return (-d, a, b + d, c)


def rot60(p):
    """Multiplicar por zeta^2 (giro de 60 grados)."""
    a, b, c, d = p
    return (-c, -d, a + c, b + d)


def add(p, q):
    return tuple(x + y for x, y in zip(p, q))


def neg(p):
    return tuple(-x for x in p)


def proj(p):
    """Primera sombra: (a, c)."""
    return (p[0], p[2])


def proj2(p):
    """Segunda sombra: (b, d)."""
    return (p[1], p[3])


# ---------------------------------------------------------------------------
# Cajas y separacion (espejo de Geometria/SeparacionZ2.lean).
# ---------------------------------------------------------------------------


def bbox(points):
    xs = [p[0] for p in points]
    ys = [p[1] for p in points]
    return (min(xs), max(xs), min(ys), max(ys))


def box_disj(A, B):
    """Desigualdad estricta, igual que `boxDisj` en Lean."""
    return A[1] < B[0] or B[1] < A[0] or A[3] < B[2] or B[3] < A[2]


# Cajas memorizadas por arista: el kernel las calcula una vez por arista y luego
# solo compara enteros. Aqui se replica esa ventaja para que el benchmark mida
# el algoritmo, no el coste de reconstruir la caja en cada pareja.
_BOX1 = {}
_BOX2 = {}


def edge_box(e):
    A = _BOX1.get(e)
    if A is None:
        A = bbox([proj(e[0]), proj(e[1])])
        _BOX1[e] = A
    return A


def edge_box2(e):
    A = _BOX2.get(e)
    if A is None:
        A = bbox([proj2(e[0]), proj2(e[1])])
        _BOX2[e] = A
    return A


def edge_disj(e1, e2):
    A, B = edge_box(e1), edge_box(e2)
    return A[1] < B[0] or B[1] < A[0] or A[3] < B[2] or B[3] < A[2]


def edge_disj2(e1, e2):
    A, B = edge_box2(e1), edge_box2(e2)
    return A[1] < B[0] or B[1] < A[0] or A[3] < B[2] or B[3] < A[2]


def edge_disj_either(e1, e2):
    A, B = edge_box(e1), edge_box(e2)
    if A[1] < B[0] or B[1] < A[0] or A[3] < B[2] or B[3] < A[2]:
        return True
    A, B = edge_box2(e1), edge_box2(e2)
    return A[1] < B[0] or B[1] < A[0] or A[3] < B[2] or B[3] < A[2]


# ---------------------------------------------------------------------------
# Pertenencia exacta al segmento cerrado en Z[zeta12].
# ---------------------------------------------------------------------------


def between(a, b, q):
    return min(a, b) <= q <= max(a, b)


def on_seg_z(a, b, q):
    """Espejo literal de `ContactoZ12.onSegZ`."""
    if not (between(a[0], b[0], q[0]) and between(a[1], b[1], q[1])
            and between(a[2], b[2], q[2]) and between(a[3], b[3], q[3])):
        return False
    return (
        (q[0] - a[0]) * (b[1] - a[1]) == (q[1] - a[1]) * (b[0] - a[0])
        and (q[0] - a[0]) * (b[2] - a[2]) == (q[2] - a[2]) * (b[0] - a[0])
        and (q[0] - a[0]) * (b[3] - a[3]) == (q[3] - a[3]) * (b[0] - a[0])
        and (q[1] - a[1]) * (b[2] - a[2]) == (q[2] - a[2]) * (b[1] - a[1])
        and (q[1] - a[1]) * (b[3] - a[3]) == (q[3] - a[3]) * (b[1] - a[1])
        and (q[2] - a[2]) * (b[3] - a[3]) == (q[3] - a[3]) * (b[2] - a[2])
    )


def on_seg_frac(a, b, q):
    """Pertenencia racional exacta, para contrastar `on_seg_z`."""
    if a == b:
        return q == a
    eje = next(i for i in range(4) if b[i] != a[i])
    t = Fraction(q[eje] - a[eje], b[eje] - a[eje])
    if not (0 <= t <= 1):
        return False
    return all(Fraction(q[i] - a[i]) == t * (b[i] - a[i]) for i in range(4))


# ---------------------------------------------------------------------------
# properCross, espejo de SeparacionZ2.
# ---------------------------------------------------------------------------


def cross(a, b, p):
    return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])


def sign(z):
    return -1 if z < 0 else (1 if z > 0 else 0)


def proper_cross(a, b, c, d):
    s1 = sign(cross(a, b, c))
    s2 = sign(cross(a, b, d))
    s3 = sign(cross(c, d, a))
    s4 = sign(cross(c, d, b))
    return s1 * s2 < 0 and s3 * s4 < 0


# ---------------------------------------------------------------------------
# Las 14 aristas del Spectre (espejo de ContactoZ12).
# ---------------------------------------------------------------------------

SPECTRE_VERTS = [
    (0, 0, 0, 0), (0, -1, 0, 0), (1, -1, -1, 0), (2, -1, -1, 0),
    (3, -1, -1, 0), (3, -1, 0, 0), (3, 0, 0, -1), (3, 1, 0, -1),
    (2, 1, 1, -1), (1, 1, 1, -1), (1, 1, 1, 0), (1, 0, 1, 1),
    (1, 0, 0, 1), (0, 0, 0, 1),
]
SPECTRE_SHIFT = (0, 1, 0, 0)


def spectre_vert(i):
    return SPECTRE_VERTS[i % 14]


def spectre_edge(i):
    return (spectre_vert(i), spectre_vert(i + 1))


def spectre_copy_edge(j):
    e = spectre_edge(j)
    return (add(rot30(e[0]), SPECTRE_SHIFT), add(rot30(e[1]), SPECTRE_SHIFT))


def adjacent(i, j):
    return j == i + 1 or (i == 0 and j == 13)


# ---------------------------------------------------------------------------
# Self-test.
# ---------------------------------------------------------------------------


class Falla(Exception):
    pass


def _check(cond, nombre, detalle=""):
    if not cond:
        raise Falla(f"{nombre}: {detalle}" if detalle else nombre)


def prueba_proj_injective():
    puntos = list(product(range(-2, 3), repeat=4))
    vistos = {}
    for p in puntos:
        clave = (proj(p), proj2(p))
        if clave in vistos and vistos[clave] != p:
            raise Falla(f"proj_injective: {vistos[clave]} y {p} comparten sombras")
        vistos[clave] = p
    return len(puntos)


def prueba_testigos():
    h0 = ((0, 0, 0, 0), (1, 0, 0, 0))
    h1 = ((3, 0, 0, 0), (4, 0, 0, 0))
    v0 = ((0, 0, 0, 0), (0, 0, 1, 0))
    v1 = ((0, 0, 3, 0), (0, 0, 4, 0))
    _check(edge_disj(h0, h1), "h0_h1_disjuntas")
    _check(edge_disj(v0, v1), "v0_v1_disjuntas")
    return 2


def prueba_hexagono():
    pares = [
        ((1, 0), (0, 1), (-1, 0), (0, -1)),
        ((0, 1), (-1, 1), (0, -1), (1, -1)),
        ((-1, 1), (-1, 0), (1, -1), (1, 0)),
    ]
    for par in pares:
        _check(not proper_cross(*par), "hexagono_sin_cruces", str(par))
    return len(pares)


def prueba_contorno():
    total = 0
    for i in range(14):
        for j in range(i + 1, 14):
            if adjacent(i, j):
                continue
            total += 1
            _check(edge_disj_either(spectre_edge(i), spectre_edge(j)),
                   "spectre_contorno_simple", f"aristas {i},{j}")
    _check(total == 77, "spectre_contorno_simple", f"pares={total}")
    return total


def prueba_par():
    total = 0
    for i in range(14):
        for j in range(14):
            total += 1
            _check(edge_disj_either(spectre_edge(i), spectre_copy_edge(j)),
                   "spectre_par_sin_contacto", f"aristas {i},{j}")
    _check(total == 196, "spectre_par_sin_contacto", f"pares={total}")
    return total


def prueba_on_seg_z():
    """Paridad con la pertenencia racional sobre una muestra determinista."""
    segmentos = list(product(range(-1, 2), repeat=4))[:81]
    puntos = list(product(range(-1, 3), repeat=4))
    casos = 0
    for a in segmentos:
        for b in segmentos:
            for q in puntos:
                casos += 1
                if on_seg_z(a, b, q) != on_seg_frac(a, b, q):
                    raise Falla("onSegZ",
                                f"a={a} b={b} q={q} int={on_seg_z(a,b,q)} "
                                f"rac={on_seg_frac(a,b,q)}")
    return casos


def _puntos_caja(A, B):
    """Enteros de la interseccion de las cajas 2D A y B (puede ser vacia)."""
    x0, x1 = max(A[0], B[0]), min(A[1], B[1])
    y0, y1 = max(A[2], B[2]), min(A[3], B[3])
    if x0 > x1 or y0 > y1:
        return []
    return list(product(range(x0, x1 + 1), range(y0, y1 + 1)))


def prueba_no_contacto():
    """La conclusion del teorema, comprobada sobre las parejas separadas."""
    parejas = [(spectre_edge(i), spectre_edge(j)) for i in range(14) for j in range(14)]
    parejas += [(spectre_edge(i), spectre_copy_edge(j)) for i in range(14) for j in range(14)]
    casos = 0
    for e1, e2 in parejas:
        if not edge_disj_either(e1, e2):
            continue
        # La caja 4D es el producto de las dos sombras. Si una sombra ya es
        # disjunta no hay punto entero que probar; si no, se enumeran solo las
        # dos cajas 2D comunes, que son pequenas.
        caja1 = _puntos_caja(edge_box(e1), edge_box(e2))
        caja2 = _puntos_caja(edge_box2(e1), edge_box2(e2))
        for x, y in caja1:
            for u, v in caja2:
                q = (x, u, y, v)
                if on_seg_z(e1[0], e1[1], q) and on_seg_z(e2[0], e2[1], q):
                    raise Falla("no_contact_of_either_shadow_boxDisj",
                                f"{e1} y {e2} comparten {q}")
        casos += 1
    return casos


def self_test():
    pruebas = [
        ("proj_injective", prueba_proj_injective),
        ("h0/h1 y v0/v1", prueba_testigos),
        ("hexagono_sin_cruces", prueba_hexagono),
        ("spectre_contorno_simple (77 pares)", prueba_contorno),
        ("spectre_par_sin_contacto (196 pares)", prueba_par),
        ("onSegZ (paridad racional)", prueba_on_seg_z),
        ("no_contact_of_either_shadow_boxDisj", prueba_no_contacto),
    ]
    total = 0
    for nombre, fn in pruebas:
        n = fn()
        total += n
        print(f"[ok] {nombre}: {n}")
    print(f"self-test: {len(pruebas)} grupos, {total} casos, RC 0")
    return 0


# ---------------------------------------------------------------------------
# Benchmark.
# ---------------------------------------------------------------------------


def _orient(a, b, c):
    return cross(a, b, c)


def _on_seg2(a, b, p):
    return (min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])
            and _orient(a, b, p) == 0)


def segmentos_se_cruzan(a, b, c, d):
    """Interseccion de segmentos cerrados en Z^2, exacta y sin divisiones."""
    o1, o2 = _orient(a, b, c), _orient(a, b, d)
    o3, o4 = _orient(c, d, a), _orient(c, d, b)
    if ((o1 > 0 and o2 < 0) or (o1 < 0 and o2 > 0)) and \
       ((o3 > 0 and o4 < 0) or (o3 < 0 and o4 > 0)):
        return True
    return ((o1 == 0 and _on_seg2(a, b, c)) or (o2 == 0 and _on_seg2(a, b, d))
            or (o3 == 0 and _on_seg2(c, d, a)) or (o4 == 0 and _on_seg2(c, d, b)))


def _familias():
    """Cinco copias del contorno: original, girada 30 grados y trasladada, y tres
    traslaciones enteras cercanas. Asi la poda ve cajas que a veces se solapan."""
    base = [spectre_edge(i) for i in range(14)]
    copia = [spectre_copy_edge(i) for i in range(14)]
    traslaciones = [(2, 0, 0, 0), (0, 0, 2, 0), (0, 2, 0, 0)]
    familias = [base, copia]
    for t in traslaciones:
        familias.append([(add(e[0], t), add(e[1], t)) for e in base])
    return familias


def benchmark():
    familias = _familias()
    parejas = []
    for F in familias:
        for G in familias:
            for e in F:
                for f in G:
                    parejas.append((e, f))

    t0 = time.perf_counter_ns()
    poda = [edge_disj_either(e1, e2) for e1, e2 in parejas]
    t_poda = time.perf_counter_ns() - t0
    podados = sum(1 for v in poda if v)

    # Coste del decisor completo que la poda evita: `properCross` en la sombra.
    t0 = time.perf_counter_ns()
    for e1, e2 in parejas:
        proper_cross(proj(e1[0]), proj(e1[1]), proj(e2[0]), proj(e2[1]))
    t_completo = time.perf_counter_ns() - t0

    # Coste real de la ruta podada: decidir la caja y solo entonces el decisor.
    t0 = time.perf_counter_ns()
    for (e1, e2), podado in zip(parejas, poda):
        if not podado:
            proper_cross(proj(e1[0]), proj(e1[1]), proj(e2[0]), proj(e2[1]))
    t_podado = t_poda + (time.perf_counter_ns() - t0)

    total = len(parejas)
    tasa = Fraction(100 * podados, total)
    speedup = Fraction(t_completo, t_podado) if t_podado else Fraction(0)
    cociente = f"{speedup.numerator // speedup.denominator}." \
               f"{100 * (speedup.numerator % speedup.denominator) // speedup.denominator:02d}x"
    salida = {
        "esquema": "kernel-separacion-exacta-v1",
        "pares": total,
        "podados": podados,
        "poda_por_ciento": f"{tasa.numerator // tasa.denominator}."
                           f"{100 * (tasa.numerator % tasa.denominator) // tasa.denominator:02d}",
        "cpu_poda_ms": t_poda // 1_000_000,
        "cpu_completo_ms": t_completo // 1_000_000,
        "cpu_podado_ms": t_podado // 1_000_000,
        "speedup": cociente,
        "error_redondeo": 0,
        "aritmetica": "int exacto, sin float en geometria",
    }
    print(json.dumps(salida, indent=2, ensure_ascii=False))
    return 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true",
                    help="paridad con los casos de ContactoZ12.lean")
    ap.add_argument("--benchmark", action="store_true",
                    help="mide poda por doble sombra y coste frente al test exacto")
    a = ap.parse_args()
    if a.benchmark:
        return benchmark()
    if a.self_test:
        return self_test()
    ap.error("usa --self-test o --benchmark")


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Falla as exc:
        print(f"FALLA: {exc}", file=sys.stderr)
        sys.exit(1)
