#!/usr/bin/env python3
"""Contraejemplo exacto a `pairOK = true ⇒ interiores disjuntos`.

  python3 scripts/contraejemplo_pairOK.py            # comprueba y escribe evidencia
  python3 scripts/contraejemplo_pairOK.py --json     # solo imprime

El enunciado que el kernel **no** demuestra
------------------------------------------
`HatP1.pairOK` devuelve `true` cuando, entre dos poligonos con cajas solapadas,
ninguna arista cruza propiamente a otra (`properCross`) y ningun testigo interno
cae dentro del otro. De ahi se suele saltar a «interiores disjuntos». Ese salto
necesita el teorema de Jordan para poligonos y, tal como esta escrito el decisor,
**es falso**. Este script exhibe el fallo con aritmetica racional exacta.

El par
------
cuadrado  Q = (0,0) (1,0) (1,1) (0,1)              testigo (1/2, 1/2)
triangulo T = (0,1/2) (0,3/2) (1/2,1)               testigo (1/6, 7/6)

* Los interiores se solapan: (1/4, 4/5) esta estrictamente en ambos.
* `properCross` es falso en las 12 parejas de aristas: el unico contacto es el
  tramo colineal `x = 0, 1/2 ≤ y ≤ 1` y el vertice `(1/2,1)` sobre `y = 1`.
* Ningun testigo cae dentro del otro.

Que certifica y que no
----------------------
No es Lean: es el falsador de la afirmacion semantica, con las mismas
definiciones (determinantes y numero de vueltas) evaluadas sobre `Fraction`.
Si algun dia el decisor se refuerza con un test de contacto colineal, este
script debe pasar a RC 1: ahi dejaria de haber contraejemplo y habria que
reescribir la deuda `pairOK_sound`.
"""
import argparse
import json
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TARGET = os.path.join(ROOT, "EVIDENCIA_CONTRAEJEMPLO_PAIRK.json")

Q = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(0), F(1))]
T = [(F(0), F(1, 2)), (F(0), F(3, 2)), (F(1, 2), F(1))]
WQ = (F(1, 2), F(1, 2))
WT = (F(1, 6), F(7, 6))
SOLAPE = (F(1, 4), F(4, 5))


def cruz(a, b, p):
    return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])


def aristas(poli):
    return [(poli[i], poli[(i + 1) % len(poli)]) for i in range(len(poli))]


def cruce_propio(a, b, c, d):
    d1, d2 = cruz(a, b, c), cruz(a, b, d)
    d3, d4 = cruz(c, d, a), cruz(c, d, b)
    return (((d1 > 0 and d2 < 0) or (d1 < 0 and d2 > 0)) and
            ((d3 > 0 and d4 < 0) or (d3 < 0 and d4 > 0)))


def dentro(p, poli):
    """Numero de vueltas != 0, sin divisiones: el mismo criterio que `inside`."""
    w = 0
    for a, b in aristas(poli):
        if a[1] <= p[1]:
            if b[1] > p[1] and cruz(a, b, p) > 0:
                w += 1
        else:
            if b[1] <= p[1] and cruz(a, b, p) < 0:
                w -= 1
    return w != 0


def frac(x):
    return f"{x.numerator}/{x.denominator}"


def comprobar():
    cruces = [(i, j) for i, e in enumerate(aristas(Q))
              for j, f in enumerate(aristas(T)) if cruce_propio(*e, *f)]
    solapan = dentro(SOLAPE, Q) and dentro(SOLAPE, T)
    testigos = {
        "testigo_Q_dentro_de_T": dentro(WQ, T),
        "testigo_T_dentro_de_Q": dentro(WT, Q),
        "testigo_Q_dentro_de_Q": dentro(WQ, Q),
        "testigo_T_dentro_de_T": dentro(WT, T),
    }
    # pairOK = sin cruce propio y ningun testigo contenido en el *otro*.
    cruzados = testigos["testigo_Q_dentro_de_T"] or testigos["testigo_T_dentro_de_Q"]
    pairOK_diria_true = not cruces and not cruzados
    return {
        "pregunta": "¿hay un par con `pairOK = true` cuyos interiores se solapan?",
        "Q": [list(map(frac, p)) for p in Q],
        "T": [list(map(frac, p)) for p in T],
        "testigo_Q": list(map(frac, WQ)),
        "testigo_T": list(map(frac, WT)),
        "punto_en_ambos_interiores": list(map(frac, SOLAPE)),
        "cruces_propios": len(cruces),
        "interiores_se_solapan": solapan,
        **testigos,
        "pairOK_diria_true": pairOK_diria_true,
        "contraejemplo_valido": bool(
            pairOK_diria_true and solapan
            and not testigos["testigo_Q_dentro_de_T"]
            and not testigos["testigo_T_dentro_de_Q"]
            and testigos["testigo_Q_dentro_de_Q"]
            and testigos["testigo_T_dentro_de_T"]
        ),
        "nota": ("Aritmetica racional exacta con las mismas definiciones que el kernel "
                 "(determinantes y numero de vueltas). No es una prueba Lean: es el "
                 "falsador de la afirmacion semantica y la razon por la que "
                 "`pairOK_sound` figura como deuda en `HatP3.huecos`."),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args()
    datos = comprobar()
    if not a.json:
        with open(TARGET, "w") as fh:
            json.dump(datos, fh, indent=1, ensure_ascii=False, sort_keys=True)
            fh.write("\n")
    print(json.dumps(datos, indent=1, ensure_ascii=False, sort_keys=True))
    return 0 if datos["contraejemplo_valido"] else 1


if __name__ == "__main__":
    sys.exit(main())
