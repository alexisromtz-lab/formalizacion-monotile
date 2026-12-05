#!/usr/bin/env python3
"""Motor de geometria exacta en Z[zeta12]: la misma logica que `ContactoZ12.lean`.

  python3 scripts/kernel_separacion_exacta.py --self-test   # RC 0 si el motor y Lean dicen lo mismo
  python3 scripts/kernel_separacion_exacta.py --benchmark   # poda por doble sombra medida
  python3 scripts/kernel_separacion_exacta.py --recibo-b2b  # recibo canonico de un caso de nesting
  python3 scripts/kernel_separacion_exacta.py --recibo-parche   # recibos de layout H11
  python3 scripts/kernel_separacion_exacta.py --recibo-anillo   # anillo en b2b-layout-v1
  python3 scripts/kernel_separacion_exacta.py --verificar-recibo [ARCHIVO]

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
* `testigo de no-contencion`: cada baldosa del anillo tiene un vertice
  estrictamente fuera de la otra; el bloque Q/T recuerda que ese testigo **no**
  implica interiores disjuntos.
* `recibo B2B`: el recibo canonico del anillo (12 936 pares) se reparsea y su
  `sha256` se comprueba.

`--recibo-b2b` escribe `RECIBO_B2B.json`: una sola linea JSON con el caso, los
pares, la poda exacta como enteros, el veredicto `SIN_COLISION`/`COLISION` y un
`sha256` del contenido. `--verificar-recibo` recalcula el caso desde cero y
compara hash y todos los campos, sin Lean, sin red y sin `float`.

Los esquemas de H11 (`b2b-layout-v1`) incluyen el layout entero (`poligonos` en
Z[zeta12] y `escala`) y no solo recuentos: `--recibo-parche` sella el parche de
77 fichas (con su solape colineal `(55, 57)` y testigo racional exacto) y su
sub-parche limpio de 76; `--recibo-anillo` sella el anillo bajo el mismo
esquema. Ambos los verifica `scripts/verificar_geometria_b2b.py`, que no importa
nada de este repositorio. `--verificar-recibo` despacha por `esquema`.

Cero `float` en la geometria. El benchmark usa nanosegundos enteros y
`fractions.Fraction` para el porcentaje y el cociente de tiempos.
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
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


# ---------------------------------------------------------------------------
# Geometria exacta en el plano Q(sqrt3), para el testigo y el recibo.
#
# Los puntos del reticulo se escriben `(2a+c, b) + (2d+b, c)*sqrt3` en cada
# coordenada (doblado comun para no salir de `int`). El signo de `z0 + z1*sqrt3`
# se decide comparando `z0*z0` con `3*z1*z1`: cero `float`.
# ---------------------------------------------------------------------------


def _mul2(u, v):
    return (u[0] * v[0] + 3 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def _sub2(u, v):
    return (u[0] - v[0], u[1] - v[1])


def _sgn2(z):
    z0, z1 = z
    if z1 == 0:
        return (z0 > 0) - (z0 < 0)
    t = z0 * z0 - 3 * z1 * z1
    if z1 > 0:
        if z0 >= 0:
            return 1
        return -1 if t > 0 else (1 if t < 0 else 0)
    if z0 <= 0:
        return -1
    return 1 if t > 0 else (-1 if t < 0 else 0)


def _coords(p):
    a, b, c, d = p
    return ((2 * a + c, b), (2 * d + b, c))


def _orient_p(p, q, r):
    px, py = _coords(p)
    qx, qy = _coords(q)
    rx, ry = _coords(r)
    u = (_sub2(qx, px), _sub2(qy, py))
    v = (_sub2(rx, px), _sub2(ry, py))
    return _sgn2(_sub2(_mul2(u[0], v[1]), _mul2(u[1], v[0])))


def _le2(u, v):
    return _sgn2(_sub2(v, u)) >= 0


def _between2(a, b, t):
    return (_le2(a, t) and _le2(t, b)) or (_le2(b, t) and _le2(t, a))


def _on_seg_p(p, q, r):
    if _orient_p(p, q, r) != 0:
        return False
    px, py = _coords(p)
    qx, qy = _coords(q)
    rx, ry = _coords(r)
    return _between2(px, qx, rx) and _between2(py, qy, ry)


def _inside_p(p, poly):
    """Winding exacto de `p` en `poly`, con el mismo criterio que `inside`."""
    w = 0
    n = len(poly)
    for i in range(n):
        a, b = poly[i], poly[(i + 1) % n]
        ya = _sgn2(_sub2(_coords(a)[1], _coords(p)[1]))
        yb = _sgn2(_sub2(_coords(b)[1], _coords(p)[1]))
        if ya <= 0:
            if yb > 0 and _orient_p(a, b, p) > 0:
                w += 1
        else:
            if yb <= 0 and _orient_p(a, b, p) < 0:
                w -= 1
    return w != 0


def _fuera_estricto(p, poly):
    """`p` no esta en el interior ni en la frontera de `poly`."""
    if _inside_p(p, poly):
        return False
    n = len(poly)
    return not any(_on_seg_p(poly[i], poly[(i + 1) % n], p) for i in range(n))


# ---------------------------------------------------------------------------
# Recibo B2B: un caso concreto de nesting, sin epsilon y sin dependencias.
#
# Caso: el anillo de 12 copias quirales del Spectre de radio 5 (el mismo de
# `EVIDENCIA_PODA_SPECTRE_Z12.json`). Se cuentan todos los pares de aristas
# entre baldosas distintas, cuantos cierra `proj1`, cuantos cierra
# `proj1 || proj2`, y cuantos comparten de verdad un punto entero del reticulo.
# El veredicto es `SIN_COLISION` si ese ultimo recuento es cero.
# ---------------------------------------------------------------------------

RADIO_B2B = 5
BALDOSAS_B2B = 12
RECIBO_B2B = "RECIBO_B2B.json"

# H11: recibos de layout completo (`b2b-layout-v1`). El parche de 77 fichas es
# el de H10; su unico solape colineal es el par (55, 57), con este testigo
# racional exacto (coordenadas de diseno, sin escalar).
TESTIGO_PARCHE = {
    "motivo": "borde colineal compartido con interiores del mismo lado",
    "par": [55, 57],
    "punto": [[15, 1], [-43, 10]],
}
LAYOUTS_H11 = {
    "anillo": ("LAYOUT_ANILLO_Z12.json", "RECIBO_ANILLO_Z12.json", None),
    "parche": ("LAYOUT_PARCHE_Z12.json", "RECIBO_PARCHE_Z12.json",
               TESTIGO_PARCHE),
    "limpio": ("LAYOUT_LIMPIO_Z12.json", "RECIBO_LIMPIO_Z12.json", None),
}
CLI_H11 = {"anillo": "--recibo-anillo", "parche": "--recibo-parche",
           "limpio": "--recibo-parche"}
_V = None


def _zeta_pow(k, radio=1):
    p = (radio, 0, 0, 0)
    for _ in range(k % 12):
        p = rot30(p)
    return p


def _baldosa(k):
    """Copia k: contorno girado zeta^k y trasladado RADIO*zeta^k."""
    verts = SPECTRE_VERTS
    for _ in range(k % 12):
        verts = [rot30(v) for v in verts]
    t = _zeta_pow(k, RADIO_B2B)
    return [add(v, t) for v in verts]


def _aristas(t):
    return [(t[i], t[(i + 1) % len(t)]) for i in range(len(t))]


def _contacto_reticulo(e1, e2):
    """Comparten `e1` y `e2` algun punto entero de Z[zeta12]?

    Si `edge_disj_either` los separa, el teorema de `ContactoZ12.lean` dice que
    no. Si no, se enumeran solo las dos cajas 2D comunes de cada sombra.
    """
    if edge_disj_either(e1, e2):
        return False
    for x, y in _puntos_caja(edge_box(e1), edge_box(e2)):
        for u, v in _puntos_caja(edge_box2(e1), edge_box2(e2)):
            q = (x, u, y, v)
            if on_seg_z(e1[0], e1[1], q) and on_seg_z(e2[0], e2[1], q):
                return True
    return False


def _caso_b2b():
    baldosas = [_baldosa(k) for k in range(BALDOSAS_B2B)]
    aristas = [_aristas(t) for t in baldosas]
    pares = poda_proj1 = poda_doble = contactos = 0
    for i in range(len(baldosas)):
        for j in range(i + 1, len(baldosas)):
            for e1 in aristas[i]:
                for e2 in aristas[j]:
                    pares += 1
                    if edge_disj(e1, e2):
                        poda_proj1 += 1
                    if edge_disj_either(e1, e2):
                        poda_doble += 1
                    elif _contacto_reticulo(e1, e2):
                        contactos += 1
    return (pares, poda_proj1, poda_doble, contactos)


def recibo_payload():
    pares, poda_proj1, poda_doble, contactos = _caso_b2b()
    return {
        "aritmetica": "int exacto en Z[zeta12]; sin float; sin red",
        "baldosas": BALDOSAS_B2B,
        "caso": "anillo-spectre-z12-radio-5",
        "contactos": contactos,
        "esquema": "recibo-b2b-v1",
        "pares": pares,
        "poda": f"{poda_doble}/{pares}",
        "poda_den": pares,
        "poda_num": poda_doble,
        "poda_proj1": poda_proj1,
        "poda_proj1_den": pares,
        "veredicto": "SIN_COLISION" if contactos == 0 else "COLISION",
    }


def canonico(d):
    return json.dumps(d, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def recibo_b2b(ruta=None):
    """Emite el recibo canonico de una linea y lo escribe en `ruta`."""
    d = recibo_payload()
    d["sha256"] = hashlib.sha256(canonico(d).encode("utf-8")).hexdigest()
    linea = canonico(d)
    if ruta:
        with open(ruta, "w", encoding="utf-8") as fh:
            fh.write(linea + "\n")
    print(linea)
    return 0


def _verificador():
    """Carga `verificar_geometria_b2b.py` por ruta, sin depender del sys.path."""
    global _V
    if _V is None:
        import importlib.util
        ruta = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            "verificar_geometria_b2b.py")
        spec = importlib.util.spec_from_file_location("verificar_geometria_b2b",
                                                      ruta)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        _V = mod
    return _V


def _leer_json(ruta):
    with open(ruta, "r", encoding="utf-8") as fh:
        texto = fh.read().strip()
    if "\n" in texto:
        raise Falla("layout", f"{os.path.basename(ruta)} debe ser una sola linea")
    return json.loads(texto)


def recibo_layout(clave):
    """Sella un layout de H11 con el verificador autonomo y lo escribe."""
    ruta_layout, ruta_recibo, testigo = LAYOUTS_H11[clave]
    L = _leer_json(ruta_layout)
    V = _verificador()
    d = V.sellar(V.calcular(L["poligonos"], L["escala"], L["caso"], testigo))
    linea = canonico(d)
    with open(ruta_recibo, "w", encoding="utf-8") as fh:
        fh.write(linea + "\n")
    extra = "" if d["testigo"] is None else f", testigo {d['testigo']['punto']}"
    print(f"escrito: {os.path.basename(ruta_recibo)} ({d['n']} poligonos, "
          f"{d['pares_ordenados']} pares, {d['aristas']['pares']} pares de "
          f"aristas, veredicto {d['veredicto']}{extra}, "
          f"sha256 {d['sha256']})")
    return 0


def verificar_recibo_layout(ruta):
    """Verifica un recibo `b2b-layout-v1` con el verificador autonomo."""
    return _verificador().verificar(ruta)


def verificar_recibo(ruta):
    """Recalcula el caso y comprueba el hash y todos los campos del recibo."""
    with open(ruta, "r", encoding="utf-8") as fh:
        texto = fh.read().strip()
    if "\n" in texto:
        raise Falla("recibo", "el recibo debe ser una sola linea")
    obj = json.loads(texto)
    esquema = obj.get("esquema")
    if esquema == "b2b-layout-v1":
        return verificar_recibo_layout(ruta)
    _check(esquema == "recibo-b2b-v1", "recibo",
           f"esquema desconocido: {esquema!r}")
    sha = obj.pop("sha256", None)
    _check(sha is not None, "recibo", "falta sha256")
    _check(sha == hashlib.sha256(canonico(obj).encode("utf-8")).hexdigest(),
           "recibo", "sha256 no coincide con el contenido")
    esperado = recibo_payload()
    _check(set(obj) == set(esperado), "recibo",
           f"campos distintos: {sorted(set(obj) ^ set(esperado))}")
    for k, v in esperado.items():
        _check(obj[k] == v, "recibo", f"{k}: {obj[k]!r} != {v!r}")
    print(f"recibo valido: {obj['caso']} ({obj['pares']} pares, "
          f"poda {obj['poda']}, veredicto {obj['veredicto']})")
    return 0


# ---------------------------------------------------------------------------
# Testigo extremo de no-contencion.
# ---------------------------------------------------------------------------


def prueba_testigo_no_contencion():
    """Cada baldosa del anillo tiene un vertice estrictamente fuera de la otra.

    Es la forma debil y comprobable de H9a: un vertice exterior es un testigo de
    que una pieza **no** esta contenida en la otra. NO prueba interiores
    disjuntos; el ultimo bloque lo deja escrito con el contraejemplo Q/T.
    """
    baldosas = [_baldosa(k) for k in range(BALDOSAS_B2B)]
    casos = 0
    for i in range(len(baldosas)):
        for j in range(len(baldosas)):
            if i == j:
                continue
            casos += 1
            if not any(_fuera_estricto(v, baldosas[j]) for v in baldosas[i]):
                raise Falla("testigo_no_contencion",
                            f"baldosa {i} sin vertice fuera de la {j}")

    Q = [(Fraction(0), Fraction(0)), (Fraction(2), Fraction(0)), (Fraction(2), Fraction(2)), (Fraction(0), Fraction(2))]
    T = [(Fraction(0), Fraction(1)), (Fraction(0), Fraction(3)), (Fraction(1), Fraction(2))]
    solape = (Fraction(1, 2), Fraction(8, 5))

    def cruce(a, b, p):
        return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])

    def dentro(p, poli):
        w = 0
        n = len(poli)
        for k in range(n):
            a, b = poli[k], poli[(k + 1) % n]
            if a[1] <= p[1]:
                if b[1] > p[1] and cruce(a, b, p) > 0:
                    w += 1
            else:
                if b[1] <= p[1] and cruce(a, b, p) < 0:
                    w -= 1
        return w != 0

    def testigo(p1, p2):
        for n in [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (1, -1), (-1, 1)]:
            m = max(n[0] * w[0] + n[1] * w[1] for w in p2)
            if any(n[0] * v[0] + n[1] * v[1] >= m for v in p1):
                return True
        return False

    _check(dentro(solape, Q) and dentro(solape, T),
           "testigo_no_contencion", "el solape Q/T no cae en ambos interiores")
    _check(testigo(Q, T) and testigo(T, Q),
           "testigo_no_contencion", "el par Q/T deberia tener testigo en ambas direcciones")
    return casos + 1


def prueba_recibo_b2b():
    d = recibo_payload()
    _check(d["veredicto"] == "SIN_COLISION", "recibo_b2b", "hay contactos en el anillo")
    _check(d["poda_num"] == d["pares"], "recibo_b2b",
           f"poda incompleta: {d['poda']}")
    _check(d["poda_proj1"] < d["pares"], "recibo_b2b",
           "proj1 sola ya cerraria todo; el caso no mide proj2")
    h = hashlib.sha256(canonico(d).encode("utf-8")).hexdigest()
    obj = json.loads(canonico({**d, "sha256": h}))
    _check(obj.pop("sha256") == h, "recibo_b2b", "hash perdido al reparsear")
    _check(canonico(obj) == canonico(d), "recibo_b2b", "canonico no es estable")
    return d["pares"]


def prueba_b2b_autonomo():
    """Extremo a extremo: el verificador empaquetable acepta un recibo de layout
    canonico y rechaza la misma linea con un solo byte cambiado."""
    script = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                          "verificar_geometria_b2b.py")
    _check(os.path.exists(script), "b2b_autonomo", "falta el verificador autonomo")
    ruta = LAYOUTS_H11["anillo"][1]
    _check(os.path.exists(ruta), "b2b_autonomo",
           f"falta {ruta}; ejecuta --recibo-anillo")
    with open(ruta, "r", encoding="utf-8") as fh:
        linea = fh.read().strip()
    with tempfile.TemporaryDirectory() as tmp:
        bueno = os.path.join(tmp, "recibo.json")
        with open(bueno, "w", encoding="utf-8") as fh:
            fh.write(linea + "\n")
        r = subprocess.run([sys.executable, "-B", script, bueno],
                           capture_output=True, text=True)
        _check(r.returncode == 0, "b2b_autonomo",
               f"recibo valido rechazado: {r.stdout}{r.stderr}")
        _check("RECIBO VALIDO" in r.stdout, "b2b_autonomo", r.stdout)

        b = bytearray((linea + "\n").encode("utf-8"))
        i = bytes(b).index(b'"poda_proj1":12044') + len(b'"poda_proj1":1204')
        b[i] = ord("5") if b[i] != ord("5") else ord("4")
        malo = os.path.join(tmp, "malo.json")
        with open(malo, "wb") as fh:
            fh.write(bytes(b))
        r = subprocess.run([sys.executable, "-B", script, malo],
                           capture_output=True, text=True)
        _check(r.returncode == 1 and "RECHAZADO" in r.stdout, "b2b_autonomo",
               f"mutacion de 1 byte aceptada: {r.stdout}{r.stderr}")
    return 3


def prueba_layouts_h11():
    """Los tres recibos `b2b-layout-v1` se verifican solos; la mutacion se rechaza.

    No se generan aqui: se verifican los ficheros canonicos versionados, que
    produce `--recibo-parche` / `--recibo-anillo`. Asi el self-test comprueba
    exactamente el artefacto que se entrega a un tercero.
    """
    script = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                          "verificar_geometria_b2b.py")
    _check(os.path.exists(script), "layouts_h11", "falta el verificador autonomo")
    casos = 0
    for clave, (_, ruta_recibo, _) in LAYOUTS_H11.items():
        _check(os.path.exists(ruta_recibo), "layouts_h11",
               f"falta {ruta_recibo}; ejecuta {CLI_H11[clave]}")
        r = subprocess.run([sys.executable, "-B", script, ruta_recibo],
                           capture_output=True, text=True)
        _check(r.returncode == 0, "layouts_h11",
               f"{ruta_recibo} rechazado: {r.stdout}{r.stderr}")
        _check("RECIBO VALIDO" in r.stdout, "layouts_h11", r.stdout)
        casos += 1

    d = _leer_json(LAYOUTS_H11["parche"][1])
    _check(d["veredicto"] == "COLISION_DETECTADA", "layouts_h11",
           "el parche de 77 fichas deberia declarar colision")
    _check(d["conteo"]["COLISION_INTERIOR"] == 2, "layouts_h11",
           f"pares en colision: {d['conteo']}")
    _check(d["n"] == 77 and d["pares_ordenados"] == 5852, "layouts_h11",
           f"tamano del parche: {d['n']} fichas, {d['pares_ordenados']} pares")
    _check(d["testigo"]["par"] == [55, 57]
           and d["testigo"]["punto"] == [[15, 1], [-43, 10]], "layouts_h11",
           f"testigo del parche: {d['testigo']}")
    casos += 4

    d = _leer_json(LAYOUTS_H11["limpio"][1])
    _check(d["veredicto"] == "SIN_COLISION", "layouts_h11",
           "el sub-parche de 76 fichas no deberia tener colision")
    _check(d["conteo"]["COLISION_INTERIOR"] == 0, "layouts_h11",
           f"colisiones en el sub-parche limpio: {d['conteo']}")
    _check(d["n"] == 76 and d["pares_ordenados"] == 5700, "layouts_h11",
           f"tamano del sub-parche: {d['n']} fichas, {d['pares_ordenados']} pares")
    casos += 3

    # Compatibilidad con el recibo audit-only del anillo (`recibo-b2b-v1`).
    leg = recibo_payload()
    d = _leer_json(LAYOUTS_H11["anillo"][1])
    for k in ("pares", "poda_proj1", "poda_num", "contactos"):
        _check(d["aristas"][k] == leg[k], "layouts_h11",
               f"anillo: {k} {d['aristas'][k]!r} != recibo-b2b-v1 {leg[k]!r}")
    _check(d["veredicto"] == leg["veredicto"], "layouts_h11",
           f"anillo: veredicto {d['veredicto']!r} != {leg['veredicto']!r}")
    casos += 5

    with tempfile.TemporaryDirectory() as tmp:
        # 1) Un byte cambiado: el sha256 ya no cuadra.
        ruta = LAYOUTS_H11["anillo"][1]
        b = bytearray(open(ruta, "rb").read())
        i = bytes(b).index(b'"poda_proj1":12044') + len(b'"poda_proj1":1204')
        b[i] = ord("5") if b[i] != ord("5") else ord("4")
        malo = os.path.join(tmp, "byte.json")
        with open(malo, "wb") as fh:
            fh.write(bytes(b))
        r = subprocess.run([sys.executable, "-B", script, malo],
                           capture_output=True, text=True)
        _check(r.returncode == 1 and "RECHAZADO" in r.stdout, "layouts_h11",
               f"mutacion de 1 byte aceptada: {r.stdout}{r.stderr}")
        casos += 1

        # 2) Veredicto manipulado con sha256 recalculado: la geometria manda.
        obj = _leer_json(LAYOUTS_H11["parche"][1])
        obj.pop("sha256")
        obj["veredicto"] = "SIN_COLISION"
        obj["sha256"] = hashlib.sha256(canonico(obj).encode("utf-8")).hexdigest()
        malo = os.path.join(tmp, "veredicto.json")
        with open(malo, "w", encoding="utf-8") as fh:
            fh.write(canonico(obj) + "\n")
        r = subprocess.run([sys.executable, "-B", script, malo],
                           capture_output=True, text=True)
        _check(r.returncode == 1 and "veredicto" in r.stdout, "layouts_h11",
               f"veredicto manipulado aceptado: {r.stdout}{r.stderr}")
        casos += 1
    return casos


def prueba_ingesta_b2b():
    """Ingesta JSON/SVG -> layout -> recibo -> verificacion -> mutacion.

    Se ejecuta el adaptador como lo haria un tercero (`subprocess`, rutas
    explicitas) y se compara byte a byte con los dos ficheros versionados. El
    SVG ejercita `polygon`, `polyline` y `path` absoluto; se rechazan comandos
    relativos, que desplazarian el dibujo sin avisar.
    """
    script = os.path.join("scripts", "ingestar_layout_b2b.py")
    ejemplo = "EJEMPLO_INGESTA_VERTICES.json"
    layout_ok = "LAYOUT_INGESTA_B2B.json"
    recibo_ok = "RECIBO_INGESTA_B2B.json"
    for ruta in (script, ejemplo, layout_ok, recibo_ok):
        _check(os.path.exists(ruta), "ingesta_b2b", f"falta {ruta}")
    casos = 0
    with tempfile.TemporaryDirectory() as tmp:
        out_l = os.path.join(tmp, "layout.json")
        out_r = os.path.join(tmp, "recibo.json")
        base = [sys.executable, "-B", script, "--formato"]
        r = subprocess.run(base + ["json-vertices", "--entrada", ejemplo,
                                   "--salida", out_l, "--recibo", out_r],
                           capture_output=True, text=True)
        _check(r.returncode == 0, "ingesta_b2b",
               f"ingesta rechazada: {r.stdout}{r.stderr}")
        for generado, versionado in ((out_l, layout_ok), (out_r, recibo_ok)):
            with open(generado, "rb") as fh:
                a = fh.read()
            with open(versionado, "rb") as fh:
                b = fh.read()
            _check(a == b, "ingesta_b2b",
                   f"{versionado} no coincide con la ingesta")
            casos += 1
        r = subprocess.run(base + ["json-vertices", "--entrada", ejemplo,
                                        "--salida", out_l, "--recibo", out_r,
                                        "--verificar"],
                           capture_output=True, text=True)
        _check(r.returncode == 0 and "RC 0" in r.stdout, "ingesta_b2b",
               f"verificacion rechazada: {r.stdout}{r.stderr}")
        casos += 1

        # Un byte cambiado en el recibo: la ingesta ya no lo reproduce.
        b = bytearray(open(out_r, "rb").read())
        b[40] = ord("9") if b[40] != ord("9") else ord("8")
        with open(out_r, "wb") as fh:
            fh.write(bytes(b))
        r = subprocess.run(base + ["json-vertices", "--entrada", ejemplo,
                                        "--salida", out_l, "--recibo", out_r,
                                        "--verificar"],
                           capture_output=True, text=True)
        _check(r.returncode == 1 and "no es el que produce" in r.stdout,
               "ingesta_b2b", f"mutacion de 1 byte aceptada: {r.stdout}")
        casos += 1

        # SVG: polygon + polyline + path (M con pares implicitos, H, V, Z).
        svg = os.path.join(tmp, "dibujo.svg")
        with open(svg, "w", encoding="utf-8") as fh:
            fh.write('<svg><polygon points="0,0 1.5,0 0,1.5"/>'
                     '<polyline points="2.5,0 4,0 2.5,1.5"/>'
                     '<path d="M 10 0 L 11 0 L 10 1 Z M 20 0 H 21 V 1 Z"/></svg>')
        r = subprocess.run(base + ["svg", "--entrada", svg,
                                   "--salida", out_l, "--recibo", out_r],
                           capture_output=True, text=True)
        _check(r.returncode == 0, "ingesta_b2b",
               f"SVG rechazado: {r.stdout}{r.stderr}")
        d = _leer_json(out_l)
        _check(d["n"] == 4 and d["escala"] == 2, "ingesta_b2b",
               f"SVG mal decodificado: n={d['n']} escala={d['escala']}")
        _check(d["poligonos"][0] == [[0, 0, 0, 0], [3, 0, 0, 0], [0, 0, 0, 3]],
               "ingesta_b2b", f"primer triangulo: {d['poligonos'][0]}")
        _check(d["poligonos"][3] == [[40, 0, 0, 0], [42, 0, 0, 0], [42, 0, 0, 2]],
               "ingesta_b2b", f"path H/V: {d['poligonos'][3]}")
        casos += 3

        # Comando relativo: se rechaza en vez de desplazar el dibujo.
        svg_rel = os.path.join(tmp, "relativo.svg")
        with open(svg_rel, "w", encoding="utf-8") as fh:
            fh.write('<svg><path d="m 0 0 l 2 0 l 0 2 z"/></svg>')
        r = subprocess.run(base + ["svg", "--entrada", svg_rel,
                                   "--salida", out_l, "--recibo", out_r],
                           capture_output=True, text=True)
        _check(r.returncode == 1 and "relativo" in r.stdout, "ingesta_b2b",
               f"comando relativo aceptado: {r.stdout}")
        casos += 1
    return casos


def prueba_paquete_b2b():
    """Paquete autonomo de 4 ficheros: determinismo, sello y mutacion.

    Se genera dos veces desde el layout reparado de H13 y se exige `cmp` byte a
    byte. El paquete se verifica con su propia copia de
    `verificar_geometria_b2b.py` (sin imports del repositorio) y se comprueba
    que no filtre rutas absolutas. Un byte cambiado en el recibo debe dar RC 1.
    """
    script = os.path.join("scripts", "ingestar_layout_b2b.py")
    layout = "LAYOUT_H12_77_Z12.json"
    esperados = {"recibo_layout.json", "verificar_geometria_b2b.py",
                 "DICTAMEN_GEOMETRICO.md", "MANIFIESTO_SHA256.txt"}
    for ruta in (script, layout):
        _check(os.path.exists(ruta), "paquete_b2b", f"falta {ruta}")
    casos = 0
    with tempfile.TemporaryDirectory() as tmp:
        a = os.path.join(tmp, "a")
        b = os.path.join(tmp, "b")
        base = [sys.executable, "-B", script, "--paquete-b2b",
                "--entrada", layout, "--caso", "h13-parche-reparado-77"]
        for destino in (a, b):
            r = subprocess.run(base + ["--salida-dir", destino],
                               capture_output=True, text=True)
            _check(r.returncode == 0 and "RC 0" in r.stdout, "paquete_b2b",
                   f"paquete rechazado: {r.stdout}{r.stderr}")
            casos += 1
        _check(set(os.listdir(a)) == esperados, "paquete_b2b",
               f"ficheros del paquete: {sorted(os.listdir(a))}")
        for nombre in sorted(esperados):
            with open(os.path.join(a, nombre), "rb") as fh:
                x = fh.read()
            with open(os.path.join(b, nombre), "rb") as fh:
                y = fh.read()
            _check(x == y, "paquete_b2b", f"{nombre} no es determinista")
            _check(b"/Users/" not in x and b"/home/" not in x, "paquete_b2b",
                   f"{nombre} filtra una ruta absoluta")
            casos += 1
        manifiesto = os.path.join(a, "MANIFIESTO_SHA256.txt")
        for linea in open(manifiesto, encoding="utf-8"):
            h, nombre = linea.split()
            with open(os.path.join(a, nombre), "rb") as fh:
                _check(hashlib.sha256(fh.read()).hexdigest() == h,
                       "paquete_b2b", f"{nombre} no coincide con el manifiesto")
            casos += 1
        verificador = os.path.join(a, "verificar_geometria_b2b.py")
        recibo = os.path.join(a, "recibo_layout.json")
        r = subprocess.run([sys.executable, "-B", verificador, recibo],
                           capture_output=True, text=True)
        _check(r.returncode == 0 and "SIN_COLISION" in r.stdout, "paquete_b2b",
               f"el recibo del paquete no verifica: {r.stdout}{r.stderr}")
        casos += 1
        with open(recibo, "rb") as fh:
            original = fh.read()
        mutado = bytearray(original)
        mutado[30] = ord("0") if mutado[30] != ord("0") else ord("1")
        with open(recibo, "wb") as fh:
            fh.write(bytes(mutado))
        r = subprocess.run([sys.executable, "-B", verificador, recibo],
                           capture_output=True, text=True)
        _check(r.returncode == 1 and "RECHAZADO" in r.stdout, "paquete_b2b",
               f"mutacion de 1 byte aceptada: {r.stdout}{r.stderr}")
        casos += 1
        with open(recibo, "wb") as fh:
            fh.write(original)
    return casos


def _cuadrado(x, y, lado, escala=10):
    """Cuadrado de lado `lado` (diseno) con esquina `(x,y)`, en `[a,b,c,d]`.

    Sobre el eje racional el vertice de diseno `(x,y)` se codifica como
    `[escala*x, 0, 0, escala*y]`, de modo que un desplazamiento de `1/escala`
    en diseno es exactamente una unidad entera de `a` (o de `d`).
    """
    ax, dy = escala * x, escala * y
    al, dl = escala * (x + lado), escala * (y + lado)
    return [[ax, 0, 0, dy], [al, 0, 0, dy], [al, 0, 0, dl], [ax, 0, 0, dl]]


def prueba_holgura_y_comparacion():
    """Holgura exacta en unidades de diseno y diff entre revisiones.

    Los tres fixtures son cuadrados de lado 2 con `escala=10` y huecos
    disenados de 0.1, 1.0 y 0: la holgura al cuadrado es 1/100, 1 y 0, sin
    ninguna aproximacion. Se comprueba que el umbral distingue
    `SIN_COLISION` de `HOLGURA_INSUFICIENTE`, que un contacto da holgura 0 y
    que el recibo `b2b-comparacion-v1` es reproducible y rechaza un byte
    cambiado.
    """
    V = _verificador()
    escala = 10
    # Cuadrado 0..2 y cuadrado 2.1..4.1: hueco 1/10 en unidades de diseno.
    cerca = [_cuadrado(0, 0, 2, escala),
             [[21, 0, 0, 0], [41, 0, 0, 0], [41, 0, 0, 20],
              [21, 0, 0, 20]]]
    lejos = [_cuadrado(0, 0, 2, escala), _cuadrado(3, 0, 2, escala)]
    tocan = [_cuadrado(0, 0, 2, escala), _cuadrado(2, 0, 2, escala)]

    casos = 0
    d = V.calcular(cerca, escala, "holgura-pasa", None, [1, 10])
    _check(d["veredicto"] == "SIN_COLISION", "holgura",
           f"holgura 0.1 con minimo 0.1: {d['veredicto']}")
    _check(d["holgura2"] == [1, 100, 0, 1], "holgura",
           f"holgura2 de 0.1: {d['holgura2']}")
    casos += 2

    d = V.calcular(cerca, escala, "holgura-falla", None, [1, 2])
    _check(d["veredicto"] == "HOLGURA_INSUFICIENTE", "holgura",
           f"holgura 0.1 con minimo 0.5: {d['veredicto']}")
    _check(d["holgura2"] == [1, 100, 0, 1], "holgura",
           f"holgura2 no cambia con el umbral: {d['holgura2']}")
    casos += 2

    d = V.calcular(lejos, escala, "holgura-holada", None, [1, 1])
    _check(d["veredicto"] == "SIN_COLISION" and d["holgura2"] == [1, 1, 0, 1],
           "holgura", f"holgura 1.0 con minimo 1.0: {d['veredicto']} {d['holgura2']}")
    casos += 1

    d = V.calcular(tocan, escala, "holgura-contacto", None, [1, 100])
    _check(d["veredicto"] == "HOLGURA_INSUFICIENTE", "holgura",
           f"contacto con minimo positivo: {d['veredicto']}")
    _check(d["holgura2"] == [0, 1, 0, 1], "holgura",
           f"holgura de dos fronteras que se tocan: {d['holgura2']}")
    casos += 2

    # Sin umbral el payload es el de H9-H13: ni `holgura_minima` ni `holgura2`.
    d = V.calcular(lejos, escala, "holgura-sin-umbral")
    _check("holgura2" not in d and "holgura_minima" not in d, "holgura",
           f"campos de holgura sin umbral: {sorted(d)}")
    casos += 1

    # Comparacion de revisiones: v1 (hueco 0.1) -> v2 (hueco 1.0).
    base = {"caso": "v1", "escala": escala, "poligonos": cerca}
    nuevo = {"caso": "v2", "escala": escala, "poligonos": lejos}
    c = V.calcular_comparacion(base, nuevo)
    _check(c["cambios"] == [1], "comparacion", f"cambios: {c['cambios']}")
    _check(c["n"] == 2 and c["escala"] == escala, "comparacion",
           f"identidad: n={c['n']} escala={c['escala']}")
    _check(c["base"]["sha256_layout"] != c["nuevo"]["sha256_layout"],
           "comparacion", "las huellas de dos revisiones distintas coinciden")
    _check(c["base"]["area2"] == c["nuevo"]["area2"], "comparacion",
           f"area2 deberia conservarse: {c['base']['area2']} {c['nuevo']['area2']}")
    _check(c["base"]["veredicto"] == "SIN_COLISION"
           and c["nuevo"]["veredicto"] == "SIN_COLISION", "comparacion",
           f"veredictos: {c['base']['veredicto']} {c['nuevo']['veredicto']}")
    casos += 5

    c2 = V.calcular_comparacion(base, dict(nuevo, poligonos=cerca))
    _check(c2["cambios"] == [], "comparacion",
           f"revision identica con cambios: {c2['cambios']}")
    casos += 1

    # Distinta `escala` o distinto numero de poligonos no son comparables.
    try:
        V.calcular_comparacion(base, {"caso": "v2", "escala": 4,
                                      "poligonos": lejos})
        _check(False, "comparacion", "acepto escalas distintas")
    except ValueError:
        casos += 1
    try:
        V.calcular_comparacion(base, {"caso": "v2", "escala": escala,
                                      "poligonos": lejos + [tocan[0]]})
        _check(False, "comparacion", "acepto distinto numero de poligonos")
    except ValueError:
        casos += 1

    # Recibos sellados: verifican y rechazan una mutacion de un byte.
    import contextlib
    import io

    def _rc_silencioso(ruta):
        with contextlib.redirect_stdout(io.StringIO()):
            return V.verificar(ruta)

    with tempfile.TemporaryDirectory() as tmp:
        ruta_h = os.path.join(tmp, "holgura.json")
        with open(ruta_h, "w", encoding="utf-8") as fh:
            fh.write(V.canonico(V.sellar(
                V.calcular(cerca, escala, "recibo-holgura", None, [1, 10])))
                + "\n")
        _check(_rc_silencioso(ruta_h) == 0, "holgura",
               "el recibo con holgura no verifica")
        casos += 1
        with open(ruta_h, "rb") as fh:
            original = fh.read()
        mutado = bytearray(original)
        mutado[len(mutado) // 2] ^= 1
        with open(ruta_h, "wb") as fh:
            fh.write(bytes(mutado))
        _check(_rc_silencioso(ruta_h) == 1, "holgura",
               "mutacion de 1 byte en recibo de holgura aceptada")
        casos += 1
        with open(ruta_h, "wb") as fh:
            fh.write(original)

        ruta_c = os.path.join(tmp, "comparacion.json")
        with open(ruta_c, "w", encoding="utf-8") as fh:
            fh.write(V.canonico(V.sellar(c)) + "\n")
        _check(_rc_silencioso(ruta_c) == 0, "comparacion",
               "el recibo de comparacion no verifica")
        casos += 1
        with open(ruta_c, "rb") as fh:
            original = fh.read()
        mutado = bytearray(original)
        mutado[len(mutado) // 2] ^= 1
        with open(ruta_c, "wb") as fh:
            fh.write(bytes(mutado))
        _check(_rc_silencioso(ruta_c) == 1, "comparacion",
               "mutacion de 1 byte en recibo de comparacion aceptada")
        casos += 1
    return casos


def _z12(X, Y):
    """Punto entero de la rejilla afin -> vertice `[a, 0, c, 0]` de Z[zeta12].

    La rejilla de la topologia es `(a, c) -> (2a + c, c)`. La inversa exige
    `X - Y` par: `c = Y`, `a = (X - Y) / 2`. Asi los fixtures se escriben en
    coordenadas de rejilla (donde se ve el complejo) sin perder exactitud.
    """
    if (X - Y) % 2 != 0:
        raise ValueError(f"({X}, {Y}) no es imagen de un vertice Z[zeta12]")
    return [(X - Y) // 2, 0, Y, 0]


def _celda(i, j):
    """Celda unidad `[2i+1, 2i+3] x [2j+1, 2j+3]` de la rejilla, en Z[zeta12]."""
    x, y = 2 * i + 1, 2 * j + 1
    return [_z12(x, y), _z12(x + 2, y), _z12(x + 2, y + 2), _z12(x, y + 2)]


def prueba_topologia():
    """Topologia exacta del 2-complejo subdividido (`--topologia`).

    Tres fixtures disenados en la rejilla afin de la topologia, con invariantes
    contables a mano:

    * disco: dos celdas contiguas -> `V=6, E=7, F=2, chi=1`, una frontera de
      6 aristas;
    * anillo: las 8 celdas de una rejilla 3x3 sin la central -> `V=16, E=24,
      F=8, chi=0`, dos fronteras de 12 y 4 aristas;
    * islas: dos celdas separadas -> `V=8, E=8, F=2, chi=2`, dos componentes.

    Ademas: sin el flag el payload no lleva `topologia` (compatibilidad byte a
    byte), un vertice fuera de la rejilla se rechaza, y un recibo topologico
    sella, verifica y rechaza una mutacion de 1 byte.
    """
    V = _verificador()
    escala = 1
    disco = [_celda(0, 0), _celda(1, 0)]
    anillo = [_celda(i, j) for i in range(3) for j in range(3)
              if (i, j) != (1, 1)]
    islas = [_celda(0, 0), _celda(5, 0)]
    casos = 0

    d = V.calcular(disco, escala, "disco", None, None, True)
    tp = d["topologia"]
    _check((tp["V"], tp["E"], tp["F"], tp["chi"]) == (6, 7, 2, 1), "topologia",
           f"disco: V={tp['V']} E={tp['E']} F={tp['F']} chi={tp['chi']}")
    _check(tp["componentes"] == 1 and tp["componentes_frontera"] == 1
           and tp["frontera"] == 6 and tp["ciclos"] == [6]
           and tp["componentes_dual"] == 1 and tp["t_junctions"] == 0,
           "topologia", f"disco: {tp}")
    casos += 2

    d = V.calcular(anillo, escala, "anillo", None, None, True)
    tp = d["topologia"]
    _check((tp["V"], tp["E"], tp["F"], tp["chi"]) == (16, 24, 8, 0), "topologia",
           f"anillo: V={tp['V']} E={tp['E']} F={tp['F']} chi={tp['chi']}")
    _check(tp["componentes"] == 1 and tp["componentes_frontera"] == 2
           and tp["frontera"] == 16 and tp["ciclos"] == [12, 4]
           and tp["componentes_dual"] == 1 and tp["t_junctions"] == 0,
           "topologia", f"anillo: {tp}")
    casos += 2

    d = V.calcular(islas, escala, "islas", None, None, True)
    tp = d["topologia"]
    _check((tp["V"], tp["E"], tp["F"], tp["chi"]) == (8, 8, 2, 2), "topologia",
           f"islas: V={tp['V']} E={tp['E']} F={tp['F']} chi={tp['chi']}")
    _check(tp["componentes"] == 2 and tp["componentes_frontera"] == 2
           and tp["ciclos"] == [4, 4] and tp["componentes_dual"] == 2,
           "topologia", f"islas: {tp}")
    casos += 2

    # Euler entero: chi = V - E + F en los tres casos, sin `float`.
    _check(all(c["topologia"]["chi"] == c["topologia"]["V"]
               - c["topologia"]["E"] + c["topologia"]["F"]
               for c in (V.calcular(disco, escala, "d", None, None, True),
                         V.calcular(anillo, escala, "a", None, None, True),
                         V.calcular(islas, escala, "i", None, None, True))),
           "topologia", "chi != V - E + F en algun fixture")
    casos += 1

    # Sin el flag el payload es el de antes: no hay clave `topologia`.
    _check("topologia" not in V.calcular(disco, escala, "disco"), "topologia",
           "el payload sin flag lleva `topologia`")
    casos += 1

    # Fuera de la rejilla afin no hay certificado posible.
    try:
        V.calcular([_cuadrado(0, 0, 2, 10)], 10, "fuera", None, None, True)
        _check(False, "topologia", "acepto un vertice con b o d no nulos")
    except ValueError:
        casos += 1

    # Recibo topologico sellado: verifica y rechaza una mutacion de 1 byte.
    import contextlib
    import io

    def _rc_silencioso(ruta):
        with contextlib.redirect_stdout(io.StringIO()):
            return V.verificar(ruta)

    with tempfile.TemporaryDirectory() as tmp:
        ruta = os.path.join(tmp, "topologia.json")
        recibo = V.sellar(V.calcular(anillo, escala, "recibo-topologia",
                                     None, None, True))
        with open(ruta, "w", encoding="utf-8") as fh:
            fh.write(V.canonico(recibo) + "\n")
        _check(_rc_silencioso(ruta) == 0, "topologia",
               "el recibo con topologia no verifica")
        casos += 1
        if recibo["topologia"]["chi"] != 0:
            _check(False, "topologia", "el recibo del anillo no da chi=0")
        casos += 1
        with open(ruta, "rb") as fh:
            original = fh.read()
        mutado = bytearray(original)
        mutado[len(mutado) // 2] ^= 1
        with open(ruta, "wb") as fh:
            fh.write(bytes(mutado))
        _check(_rc_silencioso(ruta) == 1, "topologia",
               "mutacion de 1 byte en recibo topologico aceptada")
        casos += 1
        with open(ruta, "wb") as fh:
            fh.write(original)
        _check(_rc_silencioso(ruta) == 0, "topologia",
               "el recibo restaurado no verifica")
        casos += 1
    return casos


def prueba_homologia():
    """Homologia celular exacta sobre `Z` (`--homologia`).

    Los mismos tres fixtures de `prueba_topologia`, con Betti contables a mano:

    * disco (2 celdas): `(beta0, beta1, beta2) = (1, 0, 0)`;
    * anillo (8 celdas de una rejilla 3x3 sin la central): `(1, 1, 0)`;
    * islas (2 celdas separadas): `(2, 0, 0)`.

    Se comprueba ademas `d1 o d2 = 0`, `rango_d1 = V - componentes`,
    `rango_d2`, Euler-Poincare entero y `torsion_libre`. Sobre los layouts
    versionados, los Betti preregistrados: H14 `(1, 1, 0)`, H15 `(1, 0, 0)` y
    el sub-layout limpio de 76 `(1, 0, 0)`. Un recibo con homologia se sella,
    se verifica, rechaza una mutacion de 1 byte y **rechaza un Betti
    manipulado con el sha256 recalculado**: el verificador recomputa, no
    confia en el campo.
    """
    V = _verificador()
    escala = 1
    disco = [_celda(0, 0), _celda(1, 0)]
    anillo = [_celda(i, j) for i in range(3) for j in range(3)
              if (i, j) != (1, 1)]
    islas = [_celda(0, 0), _celda(5, 0)]
    casos = 0

    esperado = {
        "disco": (disco, [1, 0, 0], 5, 2),
        "anillo": (anillo, [1, 1, 0], 15, 8),
        "islas": (islas, [2, 0, 0], 6, 2),
    }
    for caso, (fixture, betti, r1, r2) in esperado.items():
        d = V.calcular(fixture, escala, caso, None, None, False, True)
        h = d["homologia"]
        _check(h["betti"] == betti, "homologia",
               f"{caso}: Betti {h['betti']} != {betti}")
        _check((h["rango_d1"], h["rango_d2"]) == (r1, r2), "homologia",
               f"{caso}: rangos {h['rango_d1']},{h['rango_d2']} != {r1},{r2}")
        _check(h["borde_borde_cero"] and h["euler_poincare"], "homologia",
               f"{caso}: {h}")
        # `torsion_libre` se certifica por el arbol del dual: solo tiene sentido
        # cuando el dual es conexo (una componente de caras). En `islas` son dos,
        # asi que el campo baja a `false` en vez de mentir.
        if h["componentes"] == 1:
            _check(h["torsion_libre"], "homologia", f"{caso}: {h}")
        else:
            _check(not h["torsion_libre"], "homologia", f"{caso}: {h}")
        _check(h["betti"][0] - h["betti"][1] + h["betti"][2]
               == h["V"] - h["E"] + h["F"] == h["chi"], "homologia",
               f"{caso}: Euler-Poincare")
        casos += 3

    # Sin el flag no hay bloque `homologia` (payload de siempre).
    _check("homologia" not in V.calcular(disco, escala, "disco"), "homologia",
           "el payload sin flag lleva `homologia`")

    # Layouts versionados: los Betti preregistrados en README.
    for nombre, betti in (("LAYOUT_H14_77_Z12.json", [1, 1, 0]),
                          ("LAYOUT_H15_77_Z12.json", [1, 0, 0]),
                          ("LAYOUT_LIMPIO_Z12.json", [1, 0, 0])):
        _check(os.path.exists(nombre), "homologia", f"falta {nombre}")
        L = _leer_json(nombre)
        h = V.calcular(L["poligonos"], L["escala"], L["caso"], None, None,
                       False, True)["homologia"]
        _check(h["betti"] == betti, "homologia",
               f"{nombre}: Betti {h['betti']} != {betti}")
        _check(h["euler_poincare"] and h["torsion_libre"], "homologia",
               f"{nombre}: {h}")
        casos += 1

    # Recibo con homologia: sella, verifica, y no se fia del campo `betti`.
    import contextlib
    import io

    def _rc_silencioso(ruta):
        with contextlib.redirect_stdout(io.StringIO()):
            return V.verificar(ruta)

    with tempfile.TemporaryDirectory() as tmp:
        ruta = os.path.join(tmp, "homologia.json")
        recibo = V.sellar(V.calcular(anillo, escala, "recibo-homologia",
                                     None, None, True, True))
        _check(recibo["homologia"]["betti"] == [1, 1, 0], "homologia",
               "el recibo del anillo no da Betti (1,1,0)")
        with open(ruta, "w", encoding="utf-8") as fh:
            fh.write(V.canonico(recibo) + "\n")
        _check(_rc_silencioso(ruta) == 0, "homologia",
               "el recibo con homologia no verifica")
        casos += 1

        original = open(ruta, "rb").read()
        mutado = bytearray(original)
        mutado[len(mutado) // 2] ^= 1
        with open(ruta, "wb") as fh:
            fh.write(bytes(mutado))
        _check(_rc_silencioso(ruta) == 1, "homologia",
               "mutacion de 1 byte en recibo con homologia aceptada")
        casos += 1
        with open(ruta, "wb") as fh:
            fh.write(original)

        falso = json.loads(original.decode("utf-8"))
        falso.pop("sha256")
        falso["homologia"]["betti"] = [2, 0, 0]
        falso["sha256"] = hashlib.sha256(
            canonico(falso).encode("utf-8")).hexdigest()
        with open(ruta, "w", encoding="utf-8") as fh:
            fh.write(canonico(falso) + "\n")
        _check(_rc_silencioso(ruta) == 1, "homologia",
               "Betti manipulado con sha256 recalculado aceptado")
        casos += 1
        with open(ruta, "wb") as fh:
            fh.write(original)
        _check(_rc_silencioso(ruta) == 0, "homologia",
               "el recibo restaurado no verifica")
        casos += 1
    return casos


def prueba_ciclos_homologia():
    """Generadores de `H1`, cociclo dual y Stokes discreto.

    Con `--ciclos-homologia`:

    * disco (2 celdas): `beta1 = 0`, `z_gen = z_ext = d2(1_F)` y sin `alpha`;
    * anillo 3x3: `beta1 = 1`, `alpha` cierra (`delta^1 alpha = 0`), tiene
      periodo `+-1` y enrollamiento `+-1` dentro / `0` fuera;
    * H14 y corona: `sigma = 1`, periodo `1`, periodo exterior `-1`,
      enrollamiento `(1, 0)`, `alpha` de 7 entradas y `z_gen` de 10.

    Ademas un bloque almacenado se recalcula: mutar `alpha`, `z_gen` o
    `borde_total` da RC 1, y un recibo con el bloque se sella, verifica y
    rechaza el mismo tipo de mutacion con el sha256 recalculado.
    """
    V = _verificador()
    escala = 1
    disco = [_celda(0, 0), _celda(1, 0)]
    anillo = [_celda(i, j) for i in range(3) for j in range(3)
              if (i, j) != (1, 1)]
    casos = 0

    d = V.calcular(disco, escala, "disco", None, None,
                   False, False, True)["ciclos_homologia"]
    _check(not d["anillo"] and d["rellenable"], "ciclos",
           f"disco: {d['anillo']}, {d['rellenable']}")
    _check(d["z_gen"] == d["z_ext"] == d["borde_total"], "ciclos",
           "disco: z_gen != z_ext != d2(1_F)")
    _check(d["alpha"] is None and d["periodo"] == 0, "ciclos",
           "disco: lleva cociclo o periodo")
    _check(d["delta_alpha_cero"] and d["d1_z_gen_cero"], "ciclos",
           "disco: borde/coborde no nulo")
    casos += 4

    a = V.calcular(anillo, escala, "anillo", None, None,
                   False, False, True)["ciclos_homologia"]
    _check(a["anillo"] and not a["rellenable"], "ciclos",
           f"anillo: {a['anillo']}, {a['rellenable']}")
    _check(a["sigma"] in (1, -1) and a["identidad_borde"], "ciclos",
           f"anillo: sigma={a['sigma']}")
    _check(abs(a["periodo"]) == 1
           and a["periodo_ext"] == -a["sigma"] * a["periodo"],
           "ciclos", f"anillo: periodos {a['periodo']}, {a['periodo_ext']}")
    _check(abs(a["winding_interior"]) == 1 and a["winding_exterior"] == 0,
           "ciclos", f"anillo: winding {a['winding_interior']}, "
           f"{a['winding_exterior']}")
    _check(a["delta_alpha_cero"] and a["d1_z_gen_cero"], "ciclos",
           "anillo: delta alpha o d1 z_gen no nulos")
    casos += 5

    for nombre in ("LAYOUT_H14_77_Z12.json", "LAYOUT_CORONA_Z12.json"):
        _check(os.path.exists(nombre), "ciclos", f"falta {nombre}")
        L = _leer_json(nombre)
        c = V.calcular(L["poligonos"], L["escala"], L["caso"], None, None,
                       False, False, True)["ciclos_homologia"]
        _check(c["anillo"] and not c["rellenable"], "ciclos",
               f"{nombre}: no es un anillo rellenable")
        _check((c["sigma"], c["periodo"], c["periodo_ext"]) == (1, 1, -1),
               "ciclos", f"{nombre}: sigma/periodos "
               f"{c['sigma']}/{c['periodo']}/{c['periodo_ext']}")
        _check((c["winding_interior"], c["winding_exterior"]) == (1, 0)
               and c["delta_alpha_cero"] and c["d1_z_gen_cero"]
               and c["identidad_borde"], "ciclos", f"{nombre}: {c}")
        _check(len(c["alpha"]) == 7 and len(c["z_gen"]) == 10, "ciclos",
               f"{nombre}: alpha={len(c['alpha'])} z_gen={len(c['z_gen'])}")
        casos += 1

    _check("ciclos_homologia" not in V.calcular(disco, escala, "disco"),
           "ciclos", "el payload sin flag lleva `ciclos_homologia`")

    import contextlib
    import io

    def _rc_layout(ruta):
        with contextlib.redirect_stdout(io.StringIO()):
            return V.verificar_layout(ruta, None, False, False, True)

    def _rc_recibo(ruta):
        with contextlib.redirect_stdout(io.StringIO()):
            return V.verificar(ruta)

    L = _leer_json("LAYOUT_H14_77_Z12.json")
    L.pop("sha256", None)
    L["ciclos_homologia"] = V.calcular(
        L["poligonos"], L["escala"], L["caso"], None, None,
        False, False, True)["ciclos_homologia"]
    with tempfile.TemporaryDirectory() as tmp:
        ruta = os.path.join(tmp, "layout-ciclos.json")
        with open(ruta, "w", encoding="utf-8") as fh:
            fh.write(V.canonico(L) + "\n")
        _check(_rc_layout(ruta) == 0, "ciclos",
               "el layout con bloque almacenado no verifica")
        casos += 1
        for clave in ("alpha", "z_gen", "borde_total"):
            mutado = json.loads(V.canonico(L))
            mutado["ciclos_homologia"][clave][0][1] *= -1
            with open(ruta, "w", encoding="utf-8") as fh:
                fh.write(V.canonico(mutado) + "\n")
            _check(_rc_layout(ruta) == 1, "ciclos",
                   f"mutacion de 1 byte en {clave} aceptada")
            casos += 1

        ruta_r = os.path.join(tmp, "recibo-ciclos.json")
        recibo = V.sellar(V.calcular(anillo, escala, "recibo-ciclos",
                                     None, None, False, False, True))
        with open(ruta_r, "w", encoding="utf-8") as fh:
            fh.write(V.canonico(recibo) + "\n")
        _check(_rc_recibo(ruta_r) == 0, "ciclos",
               "el recibo con ciclos no verifica")
        casos += 1
        falso = json.loads(V.canonico(recibo))
        falso.pop("sha256")
        falso["ciclos_homologia"]["z_gen"][0][1] *= -1
        falso["sha256"] = hashlib.sha256(
            canonico(falso).encode("utf-8")).hexdigest()
        with open(ruta_r, "w", encoding="utf-8") as fh:
            fh.write(V.canonico(falso) + "\n")
        _check(_rc_recibo(ruta_r) == 1, "ciclos",
               "z_gen manipulado con sha256 recalculado aceptado")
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
        ("testigo de no-contencion (anillo + Q/T)", prueba_testigo_no_contencion),
        ("recibo B2B (anillo radio 5)", prueba_recibo_b2b),
        ("verificador B2B autonomo + mutacion", prueba_b2b_autonomo),
        ("recibos de layout H11 (anillo, parche, limpio)", prueba_layouts_h11),
        ("ingesta JSON/SVG -> recibo -> mutacion", prueba_ingesta_b2b),
        ("paquete B2B autonomo (4 ficheros)", prueba_paquete_b2b),
        ("holgura exacta y comparacion de revisiones", prueba_holgura_y_comparacion),
        ("topologia exacta (disco, anillo, islas)", prueba_topologia),
        ("homologia exacta sobre Z (Betti, d1 o d2, torsion)",
         prueba_homologia),
        ("ciclos de H1, cociclo dual y Stokes discreto",
         prueba_ciclos_homologia),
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
    ap.add_argument("--recibo-b2b", action="store_true",
                    help="emite el recibo canonico del caso de nesting, una linea")
    ap.add_argument("--recibo-parche", action="store_true",
                    help="sella los recibos H11 del parche (77) y del sub-parche limpio (76)")
    ap.add_argument("--recibo-anillo", action="store_true",
                    help="sella el anillo en el esquema b2b-layout-v1")
    ap.add_argument("--verificar-recibo", nargs="?", const=RECIBO_B2B,
                    metavar="ARCHIVO",
                    help=f"verifica un recibo B2B (por defecto {RECIBO_B2B})")
    ap.add_argument("--recibo-salida", default=RECIBO_B2B,
                    help=f"ruta del recibo a escribir (por defecto {RECIBO_B2B})")
    a = ap.parse_args()
    if a.benchmark:
        return benchmark()
    if a.self_test:
        return self_test()
    if a.recibo_b2b:
        return recibo_b2b(a.recibo_salida)
    if a.recibo_parche:
        for clave in ("parche", "limpio"):
            recibo_layout(clave)
        return 0
    if a.recibo_anillo:
        return recibo_layout("anillo")
    if a.verificar_recibo:
        return verificar_recibo(a.verificar_recibo)
    ap.error("usa --self-test, --benchmark, --recibo-b2b, --recibo-parche, "
             "--recibo-anillo o --verificar-recibo")


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Falla as exc:
        print(f"FALLA: {exc}", file=sys.stderr)
        sys.exit(1)
