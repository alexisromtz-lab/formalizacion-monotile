#!/usr/bin/env python3
"""H10: oraculo exacto de solape de interiores en Q(sqrt 3). Cero `float`.

  python3 -B scripts/testigos_h10_exacto.py --generar    # escribe EVIDENCIA_H10_EXACTO.json
  python3 -B scripts/testigos_h10_exacto.py --verificar  # recalcula y compara campo a campo
  python3 -B scripts/testigos_h10_exacto.py --json       # imprime el JSON canonico

Que decide
----------
`clasificar(P1, P2)` devuelve `COLISION_INTERIOR` o `SIN_SOLAPE`. Para poligonos
simples y orientados en sentido antihorario, los interiores se solapan si y solo
si se cumple alguna de estas cuatro condiciones:

  1. alguna arista de P1 cruza **propiamente** a alguna de P2;
  2. dos aristas son colineales, se solapan en un tramo de longitud positiva y,
     tras normalizar ambas al mismo sentido, apuntan en la **misma** direccion
     (los interiores quedan del mismo lado de la recta);
  3. algun vertice de P1 esta estrictamente dentro de P2 (o al reves);
  4. un punto interior exacto de P1 esta estrictamente dentro de P2.

La condicion 2 cierra el contraejemplo de H9: el cuadrado Q y el triangulo T
comparten el tramo `x = 0, 1/2 <= y <= 1` con los interiores del mismo lado, sin
ningun cruce propio y sin ningun vertice estrictamente dentro del otro. El punto
`(1/4, 4/5)` cae en ambos interiores pero **no es vertice de ninguno**, de modo
que un test de vertices -- el de H9a -- no lo ve.

Resultado de H10 (honesto)
--------------------------
El oraculo funciona: clasifica Q/T como `COLISION_INTERIOR` y deja el anillo de
12 copias del Spectre en `SIN_SOLAPE`. Pero al aplicarlo al parche de 77 fichas
que construyen las reglas de emparejamiento aparece **un solape real** entre las
fichas 55 y 57, que la pre-registracion de H10 daba por inexistente:

  * comparten la arista `A2` de la ficha 55, que contiene a la `B11` de la 57 en
    el mismo sentido (interiores del mismo lado);
  * el punto exacto `(15, -43/10)` esta estrictamente dentro de ambas;
  * por eso `pairOK` (que solo mira cruces propios y un testigo interior) dice
    `true` y `pairOK_sound` es **falso en este parche**, no solo indemostrado.

El mismo par de vertices y el mismo solape aparecen en la implementacion de
referencia `isohedral/hatviz` (`constructPatch`), de la que este repositorio es
un port fiel: no es un bug del port. La consecuencia se documenta en
`PLAN_PUENTE.md` §13 y en `README.md`; H10 queda como oraculo exacto validado y
como refutacion de la lectura geometrica del parche, no como confirmacion.

Aritmetica: `q3.Q3`/`q3.Pt` (Fraction exacta en Q(sqrt 3)) y `area2_z12` en
enteros puros sobre Z[zeta12]. Cero `float`, cero red, cero reloj.
"""
import argparse
import hashlib
import json
import os
import sys

from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import q3  # noqa: E402
from q3 import (Q3, ZERO, area2, cross3, interior_point, point_in_poly,  # noqa: E402
                pt, seg_proper_cross, transPt)
from hat import base_metatiles, construct_patch  # noqa: E402

SALIDA = os.path.join(ROOT, "EVIDENCIA_H10_EXACTO.json")

# ---------------------------------------------------------------------------
# Z[zeta12] entero: 14 vertices del Spectre y anillo de radio 5.
# ---------------------------------------------------------------------------


def rot30(p):
    a, b, c, d = p
    return (-d, a, b + d, c)


def add(p, q):
    return tuple(x + y for x, y in zip(p, q))


SPECTRE = [
    (0, 0, 0, 0), (0, -1, 0, 0), (1, -1, -1, 0), (2, -1, -1, 0),
    (3, -1, -1, 0), (3, -1, 0, 0), (3, 0, 0, -1), (3, 1, 0, -1),
    (2, 1, 1, -1), (1, 1, 1, -1), (1, 1, 1, 0), (1, 0, 1, 1),
    (1, 0, 0, 1), (0, 0, 0, 1),
]
RADIO = 5
TOTAL_BALDOSAS = 12


def baldosa(k):
    """Copia quiral k: contorno girado zeta^k y trasladado RADIO*zeta^k."""
    vs = SPECTRE
    for _ in range(k % 12):
        vs = [rot30(v) for v in vs]
    t = (RADIO, 0, 0, 0)
    for _ in range(k % 12):
        t = rot30(t)
    return [add(v, t) for v in vs]


def a_puntos(t):
    """Vertices de Z[zeta12] (a,b,c,d) como puntos exactos de C.

    z = a + b*zeta + c*zeta^2 + d*i con zeta = sqrt3/2 + i/2, luego
    x = a + c/2 + (b/2)*sqrt3 e y = d + b/2 + (c/2)*sqrt3.
    """
    return [pt(Q3(a + F(c, 2), F(b, 2)), Q3(d + F(b, 2), F(c, 2)))
            for a, b, c, d in t]


# ---------------------------------------------------------------------------
# Area doblada exacta en Z[zeta12], en enteros.
#
# z = a + b*zeta + c*zeta^2 + d*zeta^3 con zeta = sqrt3/2 + i/2, asi que
# 2*Re(z) = 2a + c + b*sqrt3 y 2*Im(z) = b + 2d + c*sqrt3. Cada coordenada
# doblada es un par (u,v) de enteros que vale u + v*sqrt3, y
# 4*area = suma de X_i*Y_{i+1} - X_{i+1}*Y_i se queda en Z[sqrt3].
# ---------------------------------------------------------------------------


def coords(p):
    a, b, c, d = p
    return ((2 * a + c, b), (2 * d + b, c))


def mul2(u, v):
    return (u[0] * v[0] + 3 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def sub2(u, v):
    return (u[0] - v[0], u[1] - v[1])


def area2_z12(poly):
    """(u,v) entero con 4*area = u + v*sqrt3; invariante bajo giro y traslacion."""
    s = (0, 0)
    n = len(poly)
    for i in range(n):
        ax, ay = coords(poly[i])
        bx, by = coords(poly[(i + 1) % n])
        t = sub2(mul2(ax, by), mul2(bx, ay))
        s = (s[0] + t[0], s[1] + t[1])
    return s


# ---------------------------------------------------------------------------
# El oraculo, sobre puntos exactos de Q(sqrt 3).
# ---------------------------------------------------------------------------


def aristas(poly):
    return [(poly[i], poly[(i + 1) % len(poly)]) for i in range(len(poly))]


def en_arista(p, a, b):
    """p en el segmento cerrado [a,b], sin divisiones."""
    if not cross3(a, b, p).is_zero():
        return False
    return ((p.x - a.x) * (p.x - b.x) + (p.y - a.y) * (p.y - b.y)) <= ZERO


def dentro_estricto(p, poly):
    return point_in_poly(p, poly) and not any(en_arista(p, a, b) for a, b in aristas(poly))


def ccw(poly):
    s = area2(poly)
    if s.sign() == 0:
        raise ValueError("poligono degenerado: area doblada cero")
    return list(poly) if s.sign() > 0 else list(reversed(poly))


def intervalo(a, b):
    if (a.x - b.x).is_zero():
        u, v = a.y, b.y
    else:
        u, v = a.x, b.x
    return (u, v) if u <= v else (v, u)


def solapan(a, b, c, d):
    """Solape de longitud positiva. Tocar en un solo punto no cuenta: dos aristas
    colineales del mismo sentido que solo comparten un extremo dejan los
    interiores en cuartos de plano disjuntos."""
    a1, a2 = intervalo(a, b)
    b1, b2 = intervalo(c, d)
    return a2 > b1 and b2 > a1


def colineal_mismo_lado(e1, e2):
    (a, b), (c, d) = e1, e2
    if not (cross3(a, b, c).is_zero() and cross3(a, b, d).is_zero()):
        return False
    if not solapan(a, b, c, d):
        return False
    dot = (b.x - a.x) * (d.x - c.x) + (b.y - a.y) * (d.y - c.y)
    return dot.sign() > 0


def bbox(poly):
    xs = [p.x for p in poly]
    ys = [p.y for p in poly]
    return (min(xs), max(xs), min(ys), max(ys))


def cajas_disjuntas(a, b):
    """Cajas de vertices disjuntas: los interiores no pueden tocarse."""
    return a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or b[3] < a[2]


def _clasificar(A, B, E1, E2, boxA, boxB):
    """Nucleo del oraculo; recibe poligonos ya en CCW y sus aristas/cajas."""
    if cajas_disjuntas(boxA, boxB):
        return "SIN_SOLAPE", "cajas de vertices disjuntas"
    for e in E1:
        for f in E2:
            if seg_proper_cross(*e, *f):
                return "COLISION_INTERIOR", "cruce propio de aristas"
    for e in E1:
        for f in E2:
            if colineal_mismo_lado(e, f):
                return "COLISION_INTERIOR", "borde colineal compartido con interiores del mismo lado"
    for v in A:
        if dentro_estricto(v, B):
            return "COLISION_INTERIOR", "vertice de P1 estrictamente dentro de P2"
    for v in B:
        if dentro_estricto(v, A):
            return "COLISION_INTERIOR", "vertice de P2 estrictamente dentro de P1"
    p = interior_point(A)
    if dentro_estricto(p, B):
        return "COLISION_INTERIOR", "punto interior de P1 dentro de P2"
    return "SIN_SOLAPE", "sin cruce propio, sin borde colineal del mismo lado, sin contencion"


def clasificar(p1, p2):
    """(veredicto, motivo). Veredicto en {COLISION_INTERIOR, SIN_SOLAPE}."""
    A, B = ccw(p1), ccw(p2)
    return _clasificar(A, B, aristas(A), aristas(B), bbox(A), bbox(B))


def contacto_aristas(e, f):
    """Motivo de contacto entre dos aristas, o None. Para el anillo de aristas."""
    a, b = e
    c, d = f
    if seg_proper_cross(a, b, c, d):
        return "cruce propio"
    if cross3(a, b, c).is_zero() and cross3(a, b, d).is_zero() and solapan(a, b, c, d):
        return "tramo colineal compartido"
    if a == c or a == d or b == c or b == d:
        return "vertice compartido"
    return None


# ---------------------------------------------------------------------------
# Los casos.
# ---------------------------------------------------------------------------

QT_Q = [pt(0, 0), pt(1, 0), pt(1, 1), pt(0, 1)]
QT_T = [pt(0, F(1, 2)), pt(0, F(3, 2)), pt(F(1, 2), 1)]
QT_SOLAPE = pt(F(1, 4), F(4, 5))


def parche():
    """Las 77 fichas del parche de media escala, en Q(sqrt 3) exacto."""
    H, T, P, Fa = base_metatiles()
    patch = construct_patch(H, T, P, Fa)
    return [[transPt(q3.mul(Tr, cT), v) for v in cg.shape]
            for Tr, g in patch.children for cT, cg in g.children]


def _resumen_pares(tiles):
    """Clasifica las parejas ordenadas de una lista de poligonos."""
    polys = [ccw(t) for t in tiles]
    cajas = [bbox(p) for p in polys]
    ejes = [aristas(p) for p in polys]
    n = len(polys)
    conteo = {"COLISION_INTERIOR": 0, "SIN_SOLAPE": 0}
    por_caja = 0
    motivos = {}
    fallos = []
    casos = 0
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            casos += 1
            if cajas_disjuntas(cajas[i], cajas[j]):
                por_caja += 1
            v, m = _clasificar(polys[i], polys[j], ejes[i], ejes[j], cajas[i], cajas[j])
            conteo[v] += 1
            motivos[m] = motivos.get(m, 0) + 1
            if v != "SIN_SOLAPE":
                fallos.append({"i": i, "j": j, "veredicto": v, "motivo": m})
    return {
        "tiles": n,
        "pares": n * (n - 1) // 2,
        "casos_ordenados": casos,
        "conteo": conteo,
        "resueltos_por_caja": por_caja,
        "motivos": motivos,
        "fallos": fallos[:20],
        "n_fallos": len(fallos),
        "sin_solape": conteo["SIN_SOLAPE"] == casos,
    }


def _resumen_aristas(pts):
    """Pares de aristas entre baldosas distintas: contactos exactos."""
    n = len(pts)
    ejes = [aristas(p) for p in pts]
    pares = contactos = 0
    motivos = {}
    muestra = []
    for i in range(n):
        for j in range(i + 1, n):
            for e in ejes[i]:
                for f in ejes[j]:
                    pares += 1
                    k = contacto_aristas(e, f)
                    if k is not None:
                        contactos += 1
                        motivos[k] = motivos.get(k, 0) + 1
                        if len(muestra) < 10:
                            muestra.append({"i": i, "j": j, "motivo": k})
    return {
        "pares": pares,
        "contactos": contactos,
        "motivos": motivos,
        "muestra": muestra,
        "sin_contacto": contactos == 0,
    }


def _arista_compartida(A, B):
    """Primera pareja de aristas colineales del mismo lado, si existe."""
    for i, e in enumerate(aristas(A)):
        for j, f in enumerate(aristas(B)):
            if colineal_mismo_lado(e, f):
                return i, j, e, f
    return None


def _pairOK(t1, t2):
    """Replica la definicion de `pairOK` de P1_Kernel.lean (sin Jordan)."""
    if cajas_disjuntas(bbox(t1), bbox(t2)):
        return True
    if any(seg_proper_cross(*e, *f) for e in aristas(t1) for f in aristas(t2)):
        return False
    w1 = interior_point(t1)
    w2 = interior_point(t2)
    return not (point_in_poly(w1, t2) or point_in_poly(w2, t1))


def _detalle_par(tiles, i, j):
    A, B = tiles[i], tiles[j]
    v, m = clasificar(A, B)
    p = pt(Q3(15, 0), Q3(F(-43, 10), 0))
    dentro = dentro_estricto(p, A) and dentro_estricto(p, B)
    comp = _arista_compartida(ccw(A), ccw(B))
    if comp is None:
        arista = None
    else:
        k, l, e, f = comp
        arista = {
            "indice_en_A": k,
            "indice_en_B": l,
            "A": [[str(e[0].x), str(e[0].y)], [str(e[1].x), str(e[1].y)]],
            "B": [[str(f[0].x), str(f[0].y)], [str(f[1].x), str(f[1].y)]],
            "B_contenida_en_A": solapan(e[0], e[1], f[0], f[1]),
        }
    return {
        "par": [i, j],
        "veredicto": v,
        "motivo": m,
        "punto_en_ambos_interiores": [str(p.x), str(p.y)],
        "punto_verificado_en_ambos": dentro,
        "arista_compartida": arista,
        "pairOK_diria": _pairOK(A, B),
        "area2_A": [str(area2(A).u), str(area2(A).v)],
        "area2_B": [str(area2(B).u), str(area2(B).v)],
    }


def calcular():
    v_qt, m_qt = clasificar(QT_Q, QT_T)
    v_tq, m_tq = clasificar(QT_T, QT_Q)
    solape_en_ambos = dentro_estricto(QT_SOLAPE, QT_Q) and dentro_estricto(QT_SOLAPE, QT_T)

    baldosas = [baldosa(k) for k in range(TOTAL_BALDOSAS)]
    pts_anillo = [a_puntos(t) for t in baldosas]
    areas = [area2_z12(t) for t in baldosas]
    area_giro = area2_z12([rot30(v) for v in baldosas[0]])
    area_tras = area2_z12([add(v, (7, -2, 3, 1)) for v in baldosas[0]])

    anillo = _resumen_pares(pts_anillo)
    anillo_aristas = _resumen_aristas(pts_anillo)

    tiles = parche()
    areas_parche = [area2(t) for t in tiles]
    signos = {a.sign() for a in areas_parche}
    abs_areas = {a if a.sign() > 0 else -a for a in areas_parche}
    parche_h10 = _resumen_pares(tiles)
    hallazgo = _detalle_par(tiles, 55, 57) if len(tiles) > 57 else None

    c1 = (v_qt == "COLISION_INTERIOR" and v_tq == "COLISION_INTERIOR" and solape_en_ambos)
    c2 = (anillo["sin_solape"] and anillo_aristas["sin_contacto"] and parche_h10["sin_solape"])
    area_ok = (len(set(areas)) == 1 and area_giro == areas[0]
               and area_tras == areas[0] and len(abs_areas) == 1)

    oraculo_validado = bool(c1 and anillo["sin_solape"] and anillo_aristas["sin_contacto"] and area_ok)
    confirmada = bool(c1 and c2 and area_ok)

    if confirmada:
        estado = "CONFIRMADA"
    elif oraculo_validado and not parche_h10["sin_solape"]:
        estado = "REFUTADA_EN_EL_PARCHE"
    else:
        estado = "NO_CONCLUYENTE"

    return {
        "esquema": "h10-oraculo-exacto-v1",
        "aritmetica": "Q(sqrt3) exacto (Fraction) y Z[zeta12] entero; cero float; cero red",
        "pregunta": ("¿decide un oraculo exacto de 4 condiciones el solape de interiores, "
                     "incluido el contraejemplo Q/T de H9?"),
        "preregistro": {
            "c1_qt_colision": c1,
            "c2_parch_anillo_sin_colision": c2,
            "c3_determinista": "externo: dos procesos distintos deben dar el mismo sha256",
            "regla": "CONFIRMADA solo si c1 y c2 y c3; H10 no la cumple.",
        },
        "contraejemplo_h9": {
            "Q": [[str(p.x), str(p.y)] for p in QT_Q],
            "T": [[str(p.x), str(p.y)] for p in QT_T],
            "punto_en_ambos_interiores": [str(QT_SOLAPE.x), str(QT_SOLAPE.y)],
            "punto_verificado_en_ambos": solape_en_ambos,
            "veredicto_Q_contra_T": v_qt,
            "motivo_Q_contra_T": m_qt,
            "veredicto_T_contra_Q": v_tq,
            "motivo_T_contra_Q": m_tq,
            "lectura": ("el punto de solape no es vertice de ninguno: un test de vertices "
                        "no lo ve. Lo delata el tramo colineal x=0 con los interiores del "
                        "mismo lado. H9a queda refutada como criterio de decision."),
        },
        "anillo": {
            **anillo,
            "aristas": anillo_aristas,
            "area2_z12_baldosa0": list(areas[0]),
            "area2_z12_unica": len(set(areas)) == 1,
        },
        "parche": parche_h10,
        "hallazgo_parche": hallazgo,
        "area": {
            "area2_z12_baldosa0": list(areas[0]),
            "area2_z12_unica_en_anillo": len(set(areas)) == 1,
            "area2_z12_invariante_giro": area_giro == areas[0],
            "area2_z12_invariante_traslacion": area_tras == areas[0],
            "area2_parche_constante_en_valor_absoluto": len(abs_areas) == 1,
            "signos_parche": sorted(signos),
            "lectura": ("las 12 copias del anillo tienen la misma area doblada entera y "
                        "las 77 fichas del parche la misma area exacta en valor absoluto: "
                        "entre copias de igual area, un solape sin cruce de bordes solo "
                        "puede ser identidad, no contencion estricta."),
        },
        "h10_oraculo_validado": oraculo_validado,
        "h10_confirmada": confirmada,
        "h10_estado": estado,
        "nota": ("la completitud del criterio invoca Jordan para poligonos y NO esta en Lean; "
                 "el oraculo es exacto y deterministico, no un teorema nuevo. El parche de "
                 "77 fichas contiene un solape real (55/57) que pairOK no ve: `pairOK_sound` "
                 "es falso en este parche. Ver PLAN_PUENTE.md §13."),
    }


def canonico(d):
    return json.dumps(d, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def _sha(d):
    return hashlib.sha256(canonico(d).encode("utf-8")).hexdigest()


def generar(ruta=SALIDA):
    d = calcular()
    d["sha256"] = _sha(d)
    with open(ruta, "w", encoding="utf-8") as fh:
        fh.write(canonico(d) + "\n")
    print(f"escrito {ruta}")
    print(f"sha256 {d['sha256']}")
    print(f"h10_confirmada {str(d['h10_confirmada']).lower()} ({d['h10_estado']})")
    return 0


def verificar(ruta=SALIDA, exigir=False):
    with open(ruta, "r", encoding="utf-8") as fh:
        texto = fh.read().strip()
    if "\n" in texto:
        raise SystemExit("verificar: el archivo debe ser una sola linea")
    obj = json.loads(texto)
    sha = obj.pop("sha256", None)
    if sha is None:
        raise SystemExit("verificar: falta sha256")
    if sha != _sha(obj):
        raise SystemExit("verificar: sha256 no coincide con el contenido")
    esperado = calcular()
    if set(obj) != set(esperado):
        raise SystemExit(f"verificar: campos distintos {sorted(set(obj) ^ set(esperado))}")
    for k, v in esperado.items():
        if obj[k] != v:
            raise SystemExit(f"verificar: {k} difiere")
    print(f"evidencia valida: {obj['esquema']} sha256 {sha[:16]}...")
    print(f"anillo {obj['anillo']['casos_ordenados']} ordenados / "
          f"{obj['anillo']['aristas']['pares']} aristas, "
          f"parche {obj['parche']['casos_ordenados']} ordenados, Q/T "
          f"{obj['contraejemplo_h9']['veredicto_Q_contra_T']}")
    print(f"h10_confirmada {str(obj['h10_confirmada']).lower()} ({obj['h10_estado']})")
    if exigir and not obj["h10_confirmada"]:
        return 1
    return 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--generar", action="store_true")
    ap.add_argument("--verificar", action="store_true")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--exigir-confirmacion", action="store_true",
                    help="RC 1 si h10_confirmada es false")
    ap.add_argument("--salida", default=SALIDA)
    a = ap.parse_args()
    if a.generar:
        return generar(a.salida)
    if a.verificar:
        return verificar(a.salida, exigir=a.exigir_confirmacion)
    d = calcular()
    print(canonico(d))
    return 1 if (a.exigir_confirmacion and not d["h10_confirmada"]) else 0


if __name__ == "__main__":
    sys.exit(main())
