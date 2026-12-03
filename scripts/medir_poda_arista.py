#!/usr/bin/env python3
"""Mide la palanca de la poda por caja **de arista** dentro del producto 13 x 13.

  python3 scripts/medir_poda_arista.py              # corrida pareada A/B, escribe evidencia
  python3 scripts/medir_poda_arista.py --json       # solo imprime el JSON resultante

Que compara
-----------
Dos emisiones del **mismo** modulo `P1_Podado.lean`, que solo difieren en como se
cierra cada una de las 253 parejas con caja solapada:

* `completo` — `pairOK_of_edges`: el `decide` evalua los 169 `properCross` de la pareja.
* `podado`   — `pairOK_of_edges_pruned`: cada producto mira primero la caja de sus dos
  aristas y solo evalua `properCross` si esas cajas se solapan.

El enunciado certificado es identico en las dos variantes (`Disjuntos`), y la sonoridad
del atajo es un teorema (`HatP1.edgeOK_sound`, axiomas `[propext, Quot.sound]`).

Prediccion pre-registrada
-------------------------
Antes de cronometrar se midio el recorte **aritmetico** (no temporal): 40 624 de 42 757
productos (95.01 %) tienen cajas de arista disjuntas y se cierran sin `properCross`.
La caja de dos puntos cuesta cuatro comparaciones enteras; `properCross` cuesta cuatro
determinantes. Hipotesis: esa sustitucion debe dejar el costo propio del modulo podado
al menos un 25 % por debajo del completo.

* prediccion: reduccion del **40 %** (`BANDA` 15 puntos)
* `CONFIRMADA` si reduccion >= 25 %
* `INTERMEDIA` si 10 % <= reduccion < 25 %
* `REFUTADA`  si reduccion < 10 %: el costo esta dominado por estructura de terminos y
  la palanca aritmetica no paga; en ese caso se revierte el generador a `completo`.

El falsador es lo que hace util el experimento: las dos ramas dejan una conclusion.
"""
import argparse
import json
import os
import shutil
import statistics
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import generar_p1_podado as G
import poda_aristas as P
import certificado_p1 as C

TARGET = os.path.join(ROOT, "EVIDENCIA_PODA_ARISTA.json")
WORK = os.path.join(ROOT, ".lake", "medir_poda_arista")

PREDICHO = 0.40
BANDA = 0.15
UMBRAL_CONFIRMA = 0.25
UMBRAL_REFUTA = 0.10


def recorte_aritmetico():
    """Cuantos de los 169 productos por pareja se cierran sin `properCross`."""
    pts, _ = P.datos()
    cajas = [P.caja(p) for p in pts]
    total = podados = 0
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            if not P.solapan(cajas[i], cajas[j]):
                continue
            for e1 in C._edges(pts[i]):
                b1 = P.caja(list(e1))
                for e2 in C._edges(pts[j]):
                    total += 1
                    if not P.solapan(b1, P.caja(list(e2))):
                        podados += 1
    return {
        "productos": total,
        "cerrados_por_caja_de_arista": podados,
        "fraccion": round(podados / total, 5),
        "properCross_restantes": total - podados,
    }


def emitir_variantes():
    os.makedirs(WORK, exist_ok=True)
    rutas = {}
    for nombre, podar in (("completo", False), ("podado", True)):
        texto, cifras = G.generar(podar_aristas=podar)
        ruta = os.path.join(WORK, f"P1_Podado_{nombre}.lean")
        with open(ruta, "w") as fh:
            fh.write(texto)
        rutas[nombre] = {
            "ruta": os.path.relpath(ruta, ROOT),
            "bytes": cifras["bytes"],
            "lineas": texto.count("\n"),
        }
    return rutas


def adjudicar(reduccion):
    if reduccion >= UMBRAL_CONFIRMA:
        return "CONFIRMADA"
    if reduccion >= UMBRAL_REFUTA:
        return "INTERMEDIA"
    return "REFUTADA"


def medir(repeticiones=2):
    recorte = recorte_aritmetico()
    rutas = emitir_variantes()
    corridas = {"completo": [], "podado": []}
    # Alternancia ABBA: si la maquina se calienta o se satura, el sesgo no cae
    # siempre sobre la misma variante.
    for rep in range(repeticiones):
        orden = ("completo", "podado") if rep % 2 == 0 else ("podado", "completo")
        for nombre in orden:
            corridas[nombre].append(G.correr(rutas[nombre]["ruta"]))
    limpio = all(G.limpio(r) for rs in corridas.values() for r in rs)
    cpu = {n: statistics.median(r["cpu_s"] for r in corridas[n]) for n in corridas}
    wall = {n: statistics.median(r["wall_s"] for r in corridas[n]) for n in corridas}
    reduccion = (cpu["completo"] - cpu["podado"]) / cpu["completo"]
    return {
        "pregunta": "¿paga la poda por caja de arista dentro del producto 13x13?",
        "prediccion_reduccion": PREDICHO,
        "banda": BANDA,
        "umbrales": {"confirma": UMBRAL_CONFIRMA, "refuta": UMBRAL_REFUTA},
        "recorte_aritmetico": recorte,
        "variantes": rutas,
        "rc_limpio_ambas": limpio,
        "cpu_s": cpu,
        "wall_s": wall,
        "reduccion_cpu": round(reduccion, 4),
        "speedup_cpu": round(cpu["completo"] / cpu["podado"], 4),
        "adjudicacion": adjudicar(reduccion),
        "repeticiones": repeticiones,
        "axiomas": {n: [r["axiomas"] for r in corridas[n]] for n in corridas},
        "nota_metodo": (
            "Cada variante se compila sola con `lake env lean -o <temporal>` y su "
            "`cpu_s` (user+sys) se toma con `/usr/bin/time -p`. El olean va a un "
            "temporal: medir no escribe en el arbol. El archivo generado se borra al "
            "terminar; el JSON queda como evidencia."
        ),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args()
    try:
        datos = medir()
        if not a.json:
            with open(TARGET, "w") as fh:
                json.dump(datos, fh, indent=1, ensure_ascii=False, sort_keys=True)
                fh.write("\n")
    finally:
        shutil.rmtree(WORK, ignore_errors=True)
    texto = json.dumps(datos, indent=1, ensure_ascii=False, sort_keys=True)
    print(texto)
    return 0 if datos["rc_limpio_ambas"] else 1


if __name__ == "__main__":
    sys.exit(main())
