#!/usr/bin/env python3
"""Mide la poda bi-sombra de `Z[zeta12]` sobre un anillo de 12 baldosas Spectre.

  python3 scripts/poda_spectre_z12.py --generar    # escribe EVIDENCIA_PODA_SPECTRE_Z12.json
  python3 scripts/poda_spectre_z12.py --verificar  # RC 0 si la evidencia es la recalculada
  python3 scripts/poda_spectre_z12.py --json       # misma evidencia, a stdout

Que se mide
-----------
El contorno de `Tile(1,1)` son 14 vertices enteros de `Z[zeta12]` (los mismos de
`Spectre/ContactoZ12.lean`). Se toman 12 copias quirales: la copia `k` es el contorno
girado `zeta^k` y trasladado `5*zeta^k`, con `k = 0..11`. El anillo de radio 5 es el
primer radio que deja las 12 copias sin contacto; radios 2, 3 y 4 si tocan.

Para cada par de aristas de baldosas distintas se decide:

1. contacto exacto por interseccion de segmentos en `Q(sqrt3)^2`, con enteros
   duplicados para no salir de `int`;
2. cierre por la sombra `proj1 (a,b,c,d) = (a,c)`;
3. cierre por la sombra doble `proj1 || proj2`, `proj2 (a,b,c,d) = (b,d)`.

La pregunta es si `proj2` rescata los falsos solapamientos de `proj1` sin tocar
ningun par que realmente se toque. `CONFIRMADA` exige cierre bi-sombra estricto
mayor que 95/100 de los pares disjuntos y resolucion del 100/100 de los falsos
solapamientos de `proj1`; en cualquier otro caso `REFUTADA`.

Aritmetica: solo `int`. El punto `a + b*zeta + c*zeta^2 + d*zeta^3` se representa
por el par doblado `(2a+c, b) + ((2d+b), c)*sqrt3`, y el signo de `z0 + z1*sqrt3`
se decide comparando `z0*z0` con `3*z1*z1`. Cero `float`, cero red, cero reloj.
"""
import argparse
import hashlib
import json
import math
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DESTINO = os.path.join(ROOT, "EVIDENCIA_PODA_SPECTRE_Z12.json")
RADIO = 5
BALDOSAS = 12

# Los 14 vertices de Tile(1,1) en Z[zeta12]; cierran con suma cero.
VERTICES = [
    (0, 0, 0, 0),
    (0, -1, 0, 0),
    (1, -1, -1, 0),
    (2, -1, -1, 0),
    (3, -1, -1, 0),
    (3, -1, 0, 0),
    (3, 0, 0, -1),
    (3, 1, 0, -1),
    (2, 1, 1, -1),
    (1, 1, 1, -1),
    (1, 1, 1, 0),
    (1, 0, 1, 1),
    (1, 0, 0, 1),
    (0, 0, 0, 1),
]


# --- aritmetica exacta en Z[zeta12] y en Z[sqrt3] -------------------------

def rot(p):
    """Multiplicacion por zeta = exp(i*pi/6)."""
    a, b, c, d = p
    return (-d, a, b + d, c)


def add(p, q):
    return tuple(x + y for x, y in zip(p, q))


def sub(p, q):
    return tuple(x - y for x, y in zip(p, q))


def zeta_pow(k, radio=1):
    """`radio * zeta^k` como punto de Z[zeta12]."""
    p = (radio, 0, 0, 0)
    for _ in range(k % 12):
        p = rot(p)
    return p


def mul2(u, v):
    """Producto en Z[sqrt3]: (u0 + u1*s)(v0 + v1*s)."""
    u0, u1 = u
    v0, v1 = v
    return (u0 * v0 + 3 * u1 * v1, u0 * v1 + u1 * v0)


def sub2(u, v):
    return (u[0] - v[0], u[1] - v[1])


def sgn2(z):
    """Signo exacto de z0 + z1*sqrt3, con enteros."""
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


def coords(p):
    """Coordenadas dobladas de p: real (2a+c) + b*sqrt3, imag (2d+b) + c*sqrt3."""
    a, b, c, d = p
    return ((2 * a + c, b), (2 * d + b, c))


def orient(p, q, r):
    """Signo del producto cruz (q-p) x (r-p) en Q(sqrt3)."""
    px, py = coords(p)
    qx, qy = coords(q)
    rx, ry = coords(r)
    u = (sub2(qx, px), sub2(qy, py))
    v = (sub2(rx, px), sub2(ry, py))
    return sgn2(sub2(mul2(u[0], v[1]), mul2(u[1], v[0])))


def le2(u, v):
    return sgn2(sub2(v, u)) >= 0


def between(a, b, t):
    return (le2(a, t) and le2(t, b)) or (le2(b, t) and le2(t, a))


def on_seg(p, q, r):
    """r pertenece al segmento cerrado [p,q], con comparaciones exactas."""
    if orient(p, q, r) != 0:
        return False
    px, py = coords(p)
    qx, qy = coords(q)
    rx, ry = coords(r)
    return between(px, qx, rx) and between(py, qy, ry)


def seg_intersect(p, q, r, s):
    """Interseccion cerrada de [p,q] y [r,s]; incluye toques y colinealidad."""
    d1 = orient(p, q, r)
    d2 = orient(p, q, s)
    d3 = orient(r, s, p)
    d4 = orient(r, s, q)
    if d1 * d2 < 0 and d3 * d4 < 0:
        return True
    return ((d1 == 0 and on_seg(p, q, r))
            or (d2 == 0 and on_seg(p, q, s))
            or (d3 == 0 and on_seg(r, s, p))
            or (d4 == 0 and on_seg(r, s, q)))


# --- sombras, cajas y parche ----------------------------------------------

def proj1(p):
    return (p[0], p[2])


def proj2(p):
    return (p[1], p[3])


def bbox(ps):
    xs = [p[0] for p in ps]
    ys = [p[1] for p in ps]
    return (min(xs), max(xs), min(ys), max(ys))


def box_disj(a, b):
    return a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or b[3] < a[2]


def baldosa(k):
    """Copia k: rota el contorno por zeta^k y lo traslada 5*zeta^k."""
    base = VERTICES
    for _ in range(k % 12):
        base = [rot(p) for p in base]
    t = zeta_pow(k, RADIO)
    return [add(p, t) for p in base]


def aristas(t):
    return [(t[i], t[(i + 1) % len(t)]) for i in range(len(t))]


def parche():
    return [baldosa(k) for k in range(BALDOSAS)]


# --- medicion --------------------------------------------------------------

def sanity():
    """Chequeos que deben pasar antes de creer cualquier recuento."""
    fallos = []

    # El giro tiene orden 12 y las traslaciones son las esperadas.
    muestra = (3, -1, 2, 7)
    p = muestra
    for _ in range(12):
        p = rot(p)
    if p != muestra:
        fallos.append("rot^12 no es la identidad")
    if zeta_pow(0, RADIO) != (RADIO, 0, 0, 0):
        fallos.append("zeta_pow(0) no es el eje real")

    # Casos de sanidad del decisor exacto.
    casos = [
        ("identicas", ((0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 0), (1, 0, 0, 0)), True),
        ("disjuntas", ((0, 0, 0, 0), (1, 0, 0, 0), (2, 0, 0, 0), (3, 0, 0, 0)), False),
        ("toque_extremo", ((0, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), (1, 0, 1, 0)), True),
        ("cruce_propio", ((0, 0, 0, 0), (2, 0, 0, 0), (1, -1, 0, 0), (1, 1, 0, 0)), True),
        ("paralelas", ((0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1), (1, 0, 0, 1)), False),
    ]
    for nombre, (a, b, c, d), esperado in casos:
        if seg_intersect(a, b, c, d) != esperado:
            fallos.append("decisor exacto falla en " + nombre)

    # Cada contorno cierra, tiene 14 aristas unitarias y vertices distintos.
    unitarias = {zeta_pow(j) for j in range(12)} | {tuple(-x for x in zeta_pow(j)) for j in range(12)}
    for k in range(BALDOSAS):
        t = baldosa(k)
        if len(set(t)) != len(t):
            fallos.append(f"baldosa {k} repite vertices")
        cierre = (0, 0, 0, 0)
        for i in range(len(t)):
            cierre = add(cierre, sub(t[(i + 1) % len(t)], t[i]))
        if cierre != (0, 0, 0, 0):
            fallos.append(f"baldosa {k} no cierra")
        for i in range(len(t)):
            if sub(t[(i + 1) % len(t)], t[i]) not in unitarias:
                fallos.append(f"baldosa {k} arista {i} no es unitaria")
                break

    # Las dos sombras juntas reconstruyen el punto.
    for p in VERTICES:
        if (proj1(p)[0], proj2(p)[0], proj1(p)[1], proj2(p)[1]) != p:
            fallos.append("(proj1, proj2) no reconstruye un vertice")
            break

    return {"casos": 5, "baldosas": BALDOSAS, "fallos": fallos}


def medir():
    tiles = parche()
    E = [aristas(t) for t in tiles]
    total = disjuntos = contacto = c1 = c2 = cbi = falsos1 = resueltos = 0
    sin_resolver = []

    for x in range(len(tiles)):
        for y in range(x + 1, len(tiles)):
            for i, (a, b) in enumerate(E[x]):
                for j, (c, d) in enumerate(E[y]):
                    total += 1
                    if seg_intersect(a, b, c, d):
                        contacto += 1
                        continue
                    disjuntos += 1
                    q1 = box_disj(bbox([proj1(a), proj1(b)]), bbox([proj1(c), proj1(d)]))
                    q2 = box_disj(bbox([proj2(a), proj2(b)]), bbox([proj2(c), proj2(d)]))
                    if q1:
                        c1 += 1
                    if q2:
                        c2 += 1
                    if q1 or q2:
                        cbi += 1
                    if not q1:
                        falsos1 += 1
                        if q2:
                            resueltos += 1
                        else:
                            sin_resolver.append([x, y, i, j])

    return {
        "total": total,
        "disjuntos": disjuntos,
        "contacto": contacto,
        "c1": c1,
        "c2": c2,
        "cbi": cbi,
        "falsos1": falsos1,
        "resueltos": resueltos,
        "sin_resolver": sin_resolver,
    }


def fraccion(n, d):
    if d == 0:
        return [0, 1]
    g = math.gcd(n, d)
    return [n // g, d // g]


def evidencia():
    san = sanity()
    if san["fallos"]:
        raise SystemExit("sanity falla: " + "; ".join(san["fallos"]))
    m = medir()

    # Criterio exacto: cbi/disjuntos > 95/100  y  resueltos == falsos1.
    supera_95 = m["cbi"] * 100 > 95 * m["disjuntos"]
    resuelve_todo = m["falsos1"] > 0 and m["resueltos"] == m["falsos1"]
    adjudicacion = "CONFIRMADA" if (supera_95 and resuelve_todo) else "REFUTADA"

    patch = {
        "baldosas": BALDOSAS,
        "radio": RADIO,
        "rotaciones": "zeta^k, k=0..11",
        "traslaciones": "5*zeta^k",
        "aristas_por_baldosa": len(VERTICES),
        "pares_de_aristas": m["total"],
        "sha256_contorno": hashlib.sha256(
            json.dumps(VERTICES, separators=(",", ":")).encode("ascii")).hexdigest(),
    }
    return {
        "version": 1,
        "pregunta": (
            "¿La sombra doble (proj1, proj2) cierra los falsos solapamientos de proj1 "
            "sobre 12 copias quirales del Spectre, sin ocultar contactos reales?"
        ),
        "parche": patch,
        "contacto_exacto": {
            "método": "intersección cerrada de segmentos en Q(sqrt3)^2, solo int",
            "pares": m["total"],
            "disjuntos": m["disjuntos"],
            "con_contacto": m["contacto"],
        },
        "sombra_proj1": {
            "cerrados": m["c1"],
            "cierre_sobre_disjuntos": fraccion(m["c1"], m["disjuntos"]),
            "falsos_solapamientos": m["falsos1"],
        },
        "sombra_doble": {
            "cerrados": m["cbi"],
            "cierre_sobre_disjuntos": fraccion(m["cbi"], m["disjuntos"]),
            "resueltos_por_proj2": m["resueltos"],
            "sin_resolver": m["sin_resolver"],
            "todos_los_falsos_resueltos": resuelve_todo,
        },
        "criterio": {
            "cierre_doble_mayor_que": [95, 100],
            "resolucion_falsos": [1, 1],
            "supera_95": supera_95,
        },
        "adjudicacion": adjudicacion,
        "sanity": san,
        "nota_metodo": (
            "El anillo de radio 5 es el primero con las 12 copias sin contacto. "
            "La evidencia es determinista: no hay reloj, red ni float; dos corridas "
            "producen el mismo archivo byte a byte."
        ),
    }


def serializar(d):
    return json.dumps(d, indent=1, ensure_ascii=False, sort_keys=True) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--generar", action="store_true")
    ap.add_argument("--verificar", action="store_true")
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args()

    d = evidencia()
    texto = serializar(d)
    if a.json:
        sys.stdout.write(texto)

    if a.generar:
        with open(DESTINO, "w") as fh:
            fh.write(texto)
        m = d["sombra_doble"]
        print(f"escrito: {os.path.relpath(DESTINO, ROOT)}")
        print(f"  {d['adjudicacion']}: {m['cerrados']}/{d['contacto_exacto']['disjuntos']} "
              f"cerrados por sombra doble; {d['sombra_proj1']['falsos_solapamientos']} "
              f"falsos de proj1, {len(m['sin_resolver'])} sin resolver")

    if a.verificar:
        if not os.path.exists(DESTINO):
            print("FALLA: falta " + os.path.relpath(DESTINO, ROOT))
            print("RC 1")
            return 1
        with open(DESTINO) as fh:
            guardado = fh.read()
        if guardado != texto:
            print("FALLA: la evidencia no coincide con el recálculo")
            print("RC 1")
            return 1
        print(f"OK: {d['adjudicacion']}, evidencia determinista")
        print("RC 0")
        return 0

    if not (a.generar or a.json):
        ap.print_help()
    return 0


if __name__ == "__main__":
    sys.exit(main())
