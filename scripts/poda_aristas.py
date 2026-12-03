#!/usr/bin/env python3
"""Mide la poda por caja de arista sobre el parche del Hat y la somete a falsacion.

  python3 scripts/poda_aristas.py --verificar     # RC 0 si la poda es sonora en el parche
  python3 scripts/poda_aristas.py --json          # escribe EVIDENCIA_PODA.json

Que mide
--------
`pairOK` de P1 ya descarta un par de sombreros cuando sus cajas envolventes no se
solapan, pero cuando se solapan compara las 13x13 parejas de aristas. La poda que
este script mide es la de *arista contra arista*: si las cajas de dos aristas no se
solapan, `properCross` no puede valer verdadero.

El interes no es el numero, es el lema: "cajas disjuntas => sin cruce propio". Ese
lema es lo que permite podar sin perder la pureza del kernel, y este script lo
falsifica empiricamente antes de que nadie escriba 200 lineas de Lean.

Por que se puede falsificar aqui y no en Lean
---------------------------------------------
`properCross` es una funcion total: se puede *evaluar* la pareja podada y
comprobar que da falso. Eso no demuestra el lema, pero si lo refuta en cuanto un
solo caso lo incumpla. Ausencia de refutacion en 40 624 casos acotados es
evidencia, no prueba: el lema está demostrado en el kernel
(`HatP1.properCross_false_of_boxDisj`), y esta sonda lo falsifica empiricamente
sobre el parche antes/despues de esa demostracion.
"""
import argparse
import json
import os
import sys
import time
from fractions import Fraction
from math import lcm

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

from generar_p0_hat import build, verificar
import certificado_p1 as C

TARGET = os.path.join(ROOT, "EVIDENCIA_PODA.json")


def caja(poly):
    xs = [q[0] for q in poly]
    ys = [q[1] for q in poly]
    return (min(xs), max(xs), min(ys), max(ys))


def solapan(a, b):
    return not (a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or b[3] < a[2])


def datos(exacto=False):
    """Modelo entero del parche.

    Por defecto NO re-ejecuta la validacion exacta en Q(sqrt3): eso cuesta 133 s
    medidos (77 tiles x 253 pares con aritmetica racional) y duplica lo que ya
    hace `certificado_p1.py --verificar`. Aqui solo se construye el mismo modelo
    entero que ve el kernel, con una autocomprobacion entera barata.
    """
    tiles = build()
    if exacto:
        from generar_p0_hat import interior_point
        ok, tiles, wits = verificar(tiles)
        if not ok:
            raise SystemExit("RC 1: el parche no verifica en aritmetica exacta.")
    else:
        from generar_p0_hat import interior_point
        wits = [interior_point(t) for t in tiles]
    den = 1
    for p in tiles:
        for q in p:
            for z in (q.x.u, q.x.v, q.y.u, q.y.v):
                den = lcm(den, int(Fraction(z).denominator))
    for w in wits:
        for z in (w.x.u, w.x.v, w.y.u, w.y.v):
            den = lcm(den, int(Fraction(z).denominator))
    pts, ws = C.integer_data(tiles, wits, den)
    # autocomprobacion entera: area no nula y testigo dentro (mismo criterio que selfOK)
    for i, (poly, w) in enumerate(zip(pts, ws)):
        if len(poly) < 3 or C._sg(C._area2(poly)) == 0 or not C._inside(w, poly):
            raise SystemExit(f"RC 1: el tile {i} no pasa la autocomprobacion entera.")
    return pts, ws


def medir(pts):
    n = len(pts)
    cajas = [caja(p) for p in pts]
    pares = productos = podados = evaluados = cruces = 0
    sonora = True
    for i in range(n):
        for j in range(i + 1, n):
            if not solapan(cajas[i], cajas[j]):
                continue
            pares += 1
            for e1 in C._edges(pts[i]):
                b1 = caja(list(e1))
                for e2 in C._edges(pts[j]):
                    productos += 1
                    if not solapan(b1, caja(list(e2))):
                        podados += 1
                        # la pareja se poda: properCross DEBE dar falso
                        if C._proper_cross(e1[0], e1[1], e2[0], e2[1]):
                            sonora = False
                        continue
                    evaluados += 1
                    if C._proper_cross(e1[0], e1[1], e2[0], e2[1]):
                        cruces += 1
    return {
        "tiles": n,
        "pares_con_caja_solapada": pares,
        "productos_arista": productos,
        "podados_por_caja_de_arista": podados,
        "evaluados_por_el_kernel_si_poda": evaluados,
        "fraccion_podada": round(podados / productos, 6) if productos else 0.0,
        "factor_de_poda": round(productos / evaluados, 4) if evaluados else 0.0,
        "cruces_propios_reales": cruces,
        "poda_sonora_en_el_parche": sonora,
    }


def falsador(pts):
    """Desplaza un vertice: el conjunto podado debe cambiar (la medida es sensible)."""
    base = medir(pts)["podados_por_caja_de_arista"]
    roto = [list(p) for p in pts]
    roto[0][2] = (roto[0][2][0] + 60, roto[0][2][1] + 60)
    tras = medir(roto)["podados_por_caja_de_arista"]
    return {"podados_base": base, "podados_tras_desplazar_t0_v2": tras,
            "dispara": tras != base}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--verificar", action="store_true")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--con-verificacion-exacta", action="store_true",
                    help="re-ejecuta la validacion en Q(sqrt3): 133 s, no necesaria")
    a = ap.parse_args()
    t0 = time.time()
    pts, _ws = datos(a.con_verificacion_exacta)
    m = medir(pts)
    f = falsador(pts)
    m["falsador"] = f
    m["segundos"] = round(time.time() - t0, 2)
    for k, v in m.items():
        if k != "falsador":
            print(f"{k:34s}: {v}")
    print(f"{'falsador':34s}: podados {f['podados_base']} -> "
          f"{f['podados_tras_desplazar_t0_v2']} (dispara: {f['dispara']})")
    print(f"{'segundos':34s}: {m['segundos']}")
    if a.json:
        with open(TARGET, "w") as fh:
            json.dump(m, fh, indent=1, ensure_ascii=False, sort_keys=True)
            fh.write("\n")
        print(f"escrito: {os.path.relpath(TARGET, ROOT)}")
    if a.verificar:
        fallos = []
        if not m["poda_sonora_en_el_parche"]:
            fallos.append("la poda NO es sonora: hay un cruce propio en una pareja podada")
        if m["cruces_propios_reales"] != 0:
            fallos.append(f"{m['cruces_propios_reales']} cruces propios reales")
        if m["factor_de_poda"] < 15.0:
            fallos.append(f"factor de poda {m['factor_de_poda']} < 15: no compensa el riesgo")
        if not f["dispara"]:
            fallos.append("el falsador no dispara: la medida no es sensible a los datos")
        for x in fallos:
            print(f"FALLA: {x}")
        print("RC " + ("1" if fallos else "0"))
        return 1 if fallos else 0
    return 0


if __name__ == "__main__":
    sys.exit(main())
