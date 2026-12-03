#!/usr/bin/env python3
"""Falsador de H9: testigos lineales extremos para no-contencion de poligonos.

  python3 scripts/testigos_h9.py            # RC 0 si H9a se confirma sobre los casos
  python3 scripts/testigos_h9.py --json     # escribe EVIDENCIA_H9_TESTIGOS.json

Que se mide
-----------
H9a (propuesta): para toda pareja de copias del Spectre con bordes disjuntos,
existe un funcional real-lineal `l` (una de las 12 direcciones de 30 grados) y un
vertice `v` de P1 con `l(v) >= max_{w en P2} l(w)` (o el simetrico).

Ese testigo, si existe, prueba que `v` no esta en el interior de P2 **si** se sabe
que el interior de un poligono esta contenido en la caja de sus vertices. NO
prueba por si solo que los interiores sean disjuntos: el ultimo paso es el
teorema de Jordan para poligonos. El script incluye un contraejemplo explicito
(de los mismos que `contraejemplo_pairOK.py`) donde el testigo existe y los
interiores se solapan, para que nadie confunda "testigo hallado" con "deuda
cerrada".

Aritmetica: `fractions.Fraction` sobre Q(sqrt 3) (modulo `q3`) y pares de Q3 para
C. Cero `float`.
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
from q3 import Q3, Pt, pt, area2, point_in_poly, transPt  # noqa: E402
from hat import base_metatiles, construct_patch  # noqa: E402

SALIDA = os.path.join(ROOT, "EVIDENCIA_H9_TESTIGOS.json")

# ---------------------------------------------------------------------------
# Las 12 direcciones de 30 grados, exactas en Q(sqrt 3).
# cos(k*pi/6), sin(k*pi/6) para k = 0..11.
# ---------------------------------------------------------------------------
C30 = Q3(0, F(1, 2))   # sqrt(3)/2
S30 = Q3(F(1, 2))      # 1/2
C60 = Q3(F(1, 2))      # 1/2
S60 = Q3(0, F(1, 2))   # sqrt(3)/2
DIRS = [
    (Q3(1), Q3(0)),          # 0
    (C30, S30),              # 30
    (C60, S60),              # 60
    (Q3(0), Q3(1)),          # 90
    (-C60, S60),             # 120
    (-C30, S30),             # 150
    (Q3(-1), Q3(0)),         # 180
    (-C30, -S30),            # 210
    (-C60, -S60),            # 240
    (Q3(0), Q3(-1)),         # 270
    (C60, -S60),             # 300
    (C30, -S30),             # 330
]


def dot(n, p):
    return n[0] * p.x + n[1] * p.y


def testigo(poly1, poly2):
    """(k, v) con dot_k(v) >= max sobre poly2, o None."""
    for k, n in enumerate(DIRS):
        m = max(dot(n, w) for w in poly2)
        for v in poly1:
            if dot(n, v) >= m:
                return k, v, m
    return None


# ---------------------------------------------------------------------------
# El Spectre en Z[zeta12] -> C, con Q(sqrt 3) exacto.
# z = a + b*zeta + c*zeta^2 + d*zeta^3, zeta = sqrt3/2 + i/2.
# ---------------------------------------------------------------------------


class C3:
    """a + b*i con a, b en Q(sqrt 3)."""

    __slots__ = ("re", "im")

    def __init__(self, re, im):
        self.re = q3.asq3(re)
        self.im = q3.asq3(im)

    @property
    def x(self):
        return self.re

    @property
    def y(self):
        return self.im

    def __add__(self, o):
        return C3(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        return C3(self.re - o.re, self.im - o.im)

    def __eq__(self, o):
        return self.re == o.re and self.im == o.im

    def __hash__(self):
        return hash((self.re.u, self.re.v, self.im.u, self.im.v))

    def __repr__(self):
        return f"({self.re})+({self.im})i"


ZETA = C3(Q3(0, F(1, 2)), Q3(F(1, 2)))
ZETA2 = C3(Q3(F(1, 2)), Q3(0, F(1, 2)))
ZETA3 = C3(Q3(0), Q3(1))


def z12(a, b, c, d):
    z = C3(Q3(a), Q3(0))
    z = z + C3(ZETA.re * b, ZETA.im * b)
    z = z + C3(ZETA2.re * c, ZETA2.im * c)
    z = z + C3(ZETA3.re * d, ZETA3.im * d)
    return z


def rot30c(z):
    return C3(ZETA.re * z.re - ZETA.im * z.im, ZETA.re * z.im + ZETA.im * z.re)


def addc(z, w):
    return C3(z.re + w.re, z.im + w.im)


SPECTRE = [
    (0, 0, 0, 0), (0, -1, 0, 0), (1, -1, -1, 0), (2, -1, -1, 0),
    (3, -1, -1, 0), (3, -1, 0, 0), (3, 0, 0, -1), (3, 1, 0, -1),
    (2, 1, 1, -1), (1, 1, 1, -1), (1, 1, 1, 0), (1, 0, 1, 1),
    (1, 0, 0, 1), (0, 0, 0, 1),
]
SHIFT = (0, 1, 0, 0)


def spectre_pair():
    original = [z12(*v) for v in SPECTRE]
    copia = [addc(rot30c(z12(*v)), z12(*SHIFT)) for v in SPECTRE]
    return original, copia


# ---------------------------------------------------------------------------
# El parche de 77 sombreros, en las coordenadas reales de Q(sqrt 3).
# ---------------------------------------------------------------------------


def parche():
    """Los 77 sombreros de media escala, en las coordenadas reales de Q(sqrt 3)."""
    H, T, P, Fa = base_metatiles()
    patch = construct_patch(H, T, P, Fa)
    return [[transPt(q3.mul(Tr, cT), v) for v in cg.shape]
            for Tr, g in patch.children for cT, cg in g.children]


# ---------------------------------------------------------------------------
# Contraejemplo a la *suficiencia* del testigo (mismo par que pairOK).
# ---------------------------------------------------------------------------


def cruce(a, b, p):
    return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])


def aristas(poli):
    return [(poli[i], poli[(i + 1) % len(poli)]) for i in range(len(poli))]


def dentro(p, poli):
    w = 0
    for a, b in aristas(poli):
        if a[1] <= p[1]:
            if b[1] > p[1] and cruce(a, b, p) > 0:
                w += 1
        else:
            if b[1] <= p[1] and cruce(a, b, p) < 0:
                w -= 1
    return w != 0


def contraejemplo_suficiencia():
    Q = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(0), F(1))]
    T = [(F(0), F(1, 2)), (F(0), F(3, 2)), (F(1, 2), F(1))]
    solape = (F(1, 4), F(4, 5))

    def testigo_exacto(p1, p2):
        # direcciones enteras: basta R2 con proyecciones sobre (1,0),(0,1),(1,1),(1,-1)
        for n in [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (1, -1), (-1, 1)]:
            m = max(n[0] * w[0] + n[1] * w[1] for w in p2)
            for v in p1:
                if n[0] * v[0] + n[1] * v[1] >= m:
                    return n, v, m
        return None

    t_q = testigo_exacto(Q, T)
    t_t = testigo_exacto(T, Q)
    return {
        "Q": [[str(x) for x in p] for p in Q],
        "T": [[str(x) for x in p] for p in T],
        "punto_en_ambos_interiores": [str(x) for x in solape],
        "interiores_se_solapan": dentro(solape, Q) and dentro(solape, T),
        "testigo_Q_contra_T": None if t_q is None else {
            "direccion": list(t_q[0]),
            "vertice": [str(x) for x in t_q[1]],
            "max_T": str(t_q[2]),
        },
        "testigo_T_contra_Q": None if t_t is None else {
            "direccion": list(t_t[0]),
            "vertice": [str(x) for x in t_t[1]],
            "max_Q": str(t_t[2]),
        },
        "lectura": ("el testigo existe en las dos direcciones y los interiores se solapan: "
                    "el testigo extremo es condicion necesaria de no-contencion, no un "
                    "certificado de interiores disjuntos. El paso que falta es Jordan."),
    }


# ---------------------------------------------------------------------------


def calcular():
    orig, copia = spectre_pair()
    s_orig = testigo(orig, copia)
    s_copia = testigo(copia, orig)

    tiles = parche()
    fallos = []
    verificados = 0
    for i in range(len(tiles)):
        for j in range(i + 1, len(tiles)):
            for (a, b, tag) in ((tiles[i], tiles[j], "i⊄j"), (tiles[j], tiles[i], "j⊄i")):
                verificados += 1
                if testigo(a, b) is None:
                    fallos.append({"i": i, "j": j, "orden": tag})

    cont = contraejemplo_suficiencia()
    h9a = s_orig is not None and s_copia is not None and not fallos
    return {
        "pregunta": "¿hay un funcional de 30 grados y un vertice extremo por pareja?",
        "spectre": {
            "aristas": len(orig),
            "direcciones": len(DIRS),
            "ordenes": 2,
            "original_contra_copia": None if s_orig is None else {
                "direccion_k": s_orig[0],
                "vertice": repr(s_orig[1]),
            },
            "copia_contra_original": None if s_copia is None else {
                "direccion_k": s_copia[0],
                "vertice": repr(s_copia[1]),
            },
            "confirmada": s_orig is not None and s_copia is not None,
        },
        "parche": {
            "tiles": len(tiles),
            "pares": len(tiles) * (len(tiles) - 1) // 2,
            "casos_ordenados": verificados,
            "fallos": fallos[:20],
            "n_fallos": len(fallos),
            "confirmada": not fallos,
        },
        "suficiencia": cont,
        "h9a_confirmada": h9a,
        "nota": ("H9a se mide sobre casos concretos: no es una prueba. Su valor es "
                 "refutar o sostener la hipotesis antes de escribir Lean. El bloque "
                 "`suficiencia` documenta por que el testigo no cierra `pairOK_sound`."),
    }


def canonico(d):
    return json.dumps(d, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args()
    d = calcular()
    if args.json:
        open(SALIDA, "w").write(canonico(d) + "\n")
        print(f"escrito {SALIDA}")
    else:
        print(f"spectre: testigo {'SI' if d['spectre']['confirmada'] else 'NO'}")
        print(f"parche : {d['parche']['casos_ordenados']} casos ordenados, "
              f"{d['parche']['n_fallos']} fallos")
        print(f"H9a    : {'CONFIRMADA' if d['h9a_confirmada'] else 'REFUTADA'}")
        print(f"suficiencia: interiores solapados={d['suficiencia']['interiores_se_solapan']} "
              f"testigo_Q={d['suficiencia']['testigo_Q_contra_T'] is not None} "
              f"testigo_T={d['suficiencia']['testigo_T_contra_Q'] is not None}")
        print("sha256 :", hashlib.sha256(canonico(d).encode()).hexdigest())
    return 0 if d["h9a_confirmada"] else 1


if __name__ == "__main__":
    sys.exit(main())
