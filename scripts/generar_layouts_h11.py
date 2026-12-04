#!/usr/bin/env python3
"""Genera los tres layouts exactos de H11 en Z[zeta12] (`b2b-layout-v1`).

  python3 -B scripts/generar_layouts_h11.py             # escribe los 3 layouts
  python3 -B scripts/generar_layouts_h11.py --verificar # RC 0 si son los generados

Salidas (una sola linea JSON canonica cada una):

* `LAYOUT_ANILLO_Z12.json`  - 12 copias quirales del Spectre, radio 5.
* `LAYOUT_PARCHE_Z12.json`  - las 77 fichas del parche del Hat, escala 2.
* `LAYOUT_LIMPIO_Z12.json`  - el mismo parche sin la ficha 57 (76 fichas).

Codificacion (zeta = e^{i*pi/6}, z = a + b*zeta + c*zeta^2 + d*zeta^3):

    2x = 2a + c + b*sqrt(3),   2y = b + 2d + c*sqrt(3)
    a = s(u - v2),  b = 2s v,  c = 2s v2,  d = s(u2 - v)

con `x = u + v*sqrt(3)` e `y = u2 + v2*sqrt(3)`. El parche necesita s = 2 para
que los 1 001 vertices sean enteros; el anillo ya es entero con s = 1. El
generador comprueba la ida y vuelta exacta de cada vertice antes de escribir.

Los tres ficheros los sella `scripts/verificar_geometria_b2b.py --layout` y los
verifica `scripts/kernel_separacion_exacta.py --self-test`.
"""
import argparse
import json
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import testigos_h10_exacto as T  # noqa: E402
import kernel_separacion_exacta as K  # noqa: E402

PARCHE = os.path.join(ROOT, "LAYOUT_PARCHE_Z12.json")
LIMPIO = os.path.join(ROOT, "LAYOUT_LIMPIO_Z12.json")
ANILLO = os.path.join(ROOT, "LAYOUT_ANILLO_Z12.json")

# La ficha que se retira para el sub-parche limpio: cualquiera de las dos del
# unico solape colineal de H10 sirve; se fija 57 para que el testigo del parche
# `(55, 57)` deje de existir y el sub-parche quede con 76 fichas.
FICHA_RETIRADA = 57


def codificar(p, escala):
    u, v = p.x.u, p.x.v
    u2, v2 = p.y.u, p.y.v
    valores = (escala * (u - v2), 2 * escala * v, 2 * escala * v2,
               escala * (u2 - v))
    if any(Fraction(x).denominator != 1 for x in valores):
        raise SystemExit(f"RC 1: vertice no entero en Z[zeta12]: {p} -> {valores}")
    return [int(x) for x in valores]


def decodificar(v):
    a, b, c, d = v
    x = (Fraction(2 * a + c, 2), Fraction(b, 2))
    y = (Fraction(b + 2 * d, 2), Fraction(c, 2))
    return x, y


def _layout(caso, poligonos, escala, verificar_escala=None):
    d = {
        "caso": caso,
        "escala": escala,
        "esquema": "b2b-layout-v1",
        "n": len(poligonos),
        "poligonos": poligonos,
        "vertices": sum(len(p) for p in poligonos),
    }
    texto = json.dumps(d, sort_keys=True, separators=(",", ":"),
                       ensure_ascii=False) + "\n"
    return texto, d


def parche():
    """Las 77 fichas del parche de H10 codificadas en Z[zeta12] con escala 2."""
    escala = 2
    tiles = T.parche()
    poligonos = [[codificar(p, escala) for p in poly] for poly in tiles]
    for poly_in, poly_out in zip(tiles, poligonos):
        for p, v in zip(poly_in, poly_out):
            if decodificar(v) != ((escala * p.x.u, escala * p.x.v),
                                  (escala * p.y.u, escala * p.y.v)):
                raise SystemExit(f"RC 1: ida y vuelta rota en {p} -> {v}")
    return _layout("parche-hat-77-z12-escala-2", poligonos, escala)


def limpio(texto_parche, d_parche):
    """El parche sin la ficha 57: 76 fichas, sin ningun solape."""
    poligonos = [p for k, p in enumerate(d_parche["poligonos"])
                 if k != FICHA_RETIRADA]
    if len(poligonos) != d_parche["n"] - 1:
        raise SystemExit("RC 1: no se retiro exactamente una ficha")
    return _layout(f"parche-hat-76-z12-escala-2-sin-{FICHA_RETIRADA}",
                   poligonos, d_parche["escala"])


def anillo():
    """El anillo de 12 copias quirales del Spectre, radio 5, ya entero."""
    poligonos = [[list(v) for v in K._baldosa(k)] for k in range(K.BALDOSAS_B2B)]
    return _layout("anillo-spectre-z12-radio-5", poligonos, 1)


def generar():
    texto_p, d_p = parche()
    texto_l, d_l = limpio(texto_p, d_p)
    texto_a, d_a = anillo()
    return [(ANILLO, texto_a, d_a), (PARCHE, texto_p, d_p), (LIMPIO, texto_l, d_l)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--verificar", action="store_true")
    a = ap.parse_args()
    salidas = generar()
    if a.verificar:
        for ruta, texto, d in salidas:
            rel = os.path.relpath(ruta, ROOT)
            if not os.path.exists(ruta):
                print(f"RC 1: falta {rel}")
                return 1
            if open(ruta, encoding="utf-8").read() != texto:
                print(f"RC 1: {rel} no es el que produce el generador")
                return 1
            print(f"layout valido: {rel} ({d['n']} poligonos, "
                  f"{d['vertices']} vertices, escala {d['escala']}, "
                  f"{len(texto.encode('utf-8'))} bytes)")
        print("RC 0")
        return 0
    for ruta, texto, d in salidas:
        with open(ruta, "w", encoding="utf-8") as fh:
            fh.write(texto)
        print(f"escrito: {os.path.relpath(ruta, ROOT)} ({d['n']} poligonos, "
              f"{d['vertices']} vertices, {len(texto.encode('utf-8'))} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
