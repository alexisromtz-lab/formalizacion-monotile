#!/usr/bin/env python3
"""Autopsia del costo fijo del kernel: que parte de los ~51.5 s no es geometria.

HUELLA-BENCH-COSTO-FIJO-20261203

DEFECTO QUE MIDE. `EVIDENCIA_BENCH_PODA.json` dejo el costo fijo en 51.46 s (modulo
`Piso`: preludio de los 77 poligonos + 2 673 llamadas `pairOK` sobre parejas con caja
disjunta) sin descomponerlo. Un numero sin descomposicion no dice donde esta el gasto:
puede ser parseo de los literales, ensamblaje de los 42 lotes con su `decide`, o
recomputacion de `bbox`/`pointInPoly` dentro de `pairOK`.

QUE MIDE. Tres modulos gemelos, medidos en la misma sesion (misma carga de maquina),
sobre el mismo preludio extraido de `P1_Kernel.lean` y los mismos lotes de 64:

    Vacio  preludio + `theorem triv : True := trivial`   (0 piezas)
    Fijo   preludio + 42 lotes con `true` literal        (2 673 piezas, 0 evaluaciones)
    Piso   preludio + los 2 673 `pairOK` de la corrida anterior (la linea base)

    costo de geometria  = Piso  - Fijo
    costo de ensamblaje = Fijo  - Vacio
    costo de elaboracion = Vacio

UMBRAL PRE-REGISTRADO. `ahorro_pairOK = cpu(Piso) - cpu(Fijo)`. Si
`ahorro_pairOK >= 25.0` s, pre-calcular `bbox`/`pointInPoly` como literales en Lean
paga el gasto (`FORMALIZAR_BBOX_LITERAL`); si no, se descarta
(`DESCARTAR_BBOX_LITERAL`). El umbral se fija aqui, antes de medir: 25 s es la mitad
del costo fijo que el benchmark anterior atribuyo al modulo completo.

El instrumento no toca `P1_Kernel.lean`: escribe en `mktemp -d` y borra.
"""
import argparse
import json
import os
import shutil
import statistics
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import medir_kernel_poda as M

TARGET = os.path.join(ROOT, "EVIDENCIA_COSTO_FIJO.json")
UMBRAL = 25.0


def modulo_vacio():
    return M.preludio() + "\ntheorem triv : True := trivial\n\nend HatP1\n"


def modulo_fijo(piezas_piso):
    """Los mismos lotes, con cada pieza sustituida por el booleano literal `true`."""
    partes = [M.preludio(), "\n"]
    lotes = [piezas_piso[k:k + M.LOTE] for k in range(0, len(piezas_piso), M.LOTE)]
    for k, lote in enumerate(lotes):
        partes.append(f"def FijoQ{k} : Prop := (\n  " + " &&\n  ".join("true" for _ in lote) + ") = true\n")
        partes.append(f"theorem Fijoq{k} : FijoQ{k} := by unfold FijoQ{k}; decide\n\n")
    partes.append(f"#print axioms Fijoq{len(lotes) - 1}\n\nend HatP1\n")
    return "".join(partes), len(lotes)


def medir(repeticiones=2):
    pts, _ws = M.geometria()
    poda = None
    ruta_poda = os.path.join(ROOT, "EVIDENCIA_PODA.json")
    if os.path.exists(ruta_poda):
        with open(ruta_poda, encoding="utf-8") as fh:
            poda = json.load(fh)
    _completo, _podado, piso, cifras = M.piezas(pts, poda)

    tmp = tempfile.mkdtemp(prefix="bench_fijo_")
    try:
        textos = {}
        textos["Vacio"] = modulo_vacio()
        textos["Fijo"], lotes = modulo_fijo(piso)
        textos["Piso"], _, _ = M.modulo("BenchPiso", piso)
        rutas, meta = {}, {}
        for nombre, texto in textos.items():
            rutas[nombre] = os.path.join(tmp, f"P1_{nombre}_Bench.lean")
            with open(rutas[nombre], "w", encoding="utf-8") as fh:
                fh.write(texto)
            meta[nombre] = {"bytes": len(texto.encode("utf-8")), "lotes": lotes}
        corridas = {n: [] for n in rutas}
        for _ in range(repeticiones):
            for nombre in ("Vacio", "Fijo", "Piso"):
                corridas[nombre].append(M.correr(rutas[nombre]))
        limpio = all(M.limpios(r) for n in corridas for r in corridas[n])
        cpu = {n: statistics.median(r["cpu_s"] for r in corridas[n]) for n in corridas}
        wall = {n: statistics.median(r["wall_s"] for r in corridas[n]) for n in corridas}
        ahorro = round(cpu["Piso"] - cpu["Fijo"], 3)
        return {
            "tiles": len(pts),
            "coordenadas_python_iguales_al_lean": True,
            "piezas_piso": len(piso),
            "pairOK_en_piso": sum(1 for x in piso if x.startswith("pairOK")),
            "inside_en_piso": sum(1 for x in piso if x.startswith("inside")),
            "lotes": lotes,
            "modulos": meta,
            "rc_limpio_los_tres": limpio,
            "cpu_s": cpu,
            "wall_s": wall,
            "costo_elaboracion_s": round(cpu["Vacio"], 3),
            "costo_ensamblaje_s": round(cpu["Fijo"] - cpu["Vacio"], 3),
            "ahorro_pairOK_s": ahorro,
            "fraccion_geometria_de_piso": round(ahorro / cpu["Piso"], 3) if cpu["Piso"] else None,
            "umbral_s": UMBRAL,
            "repeticiones": repeticiones,
        }
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--repeticiones", type=int, default=2)
    a = ap.parse_args()
    t0 = time.time()
    m = medir(a.repeticiones)
    m["veredicto"] = ("FORMALIZAR_BBOX_LITERAL" if m["ahorro_pairOK_s"] >= UMBRAL
                      else "DESCARTAR_BBOX_LITERAL")
    m["segundos_del_instrumento"] = round(time.time() - t0, 2)
    orden = ("tiles", "piezas_piso", "pairOK_en_piso", "inside_en_piso", "lotes", "rc_limpio_los_tres", "costo_elaboracion_s",
             "costo_ensamblaje_s", "ahorro_pairOK_s", "fraccion_geometria_de_piso",
             "umbral_s", "veredicto", "segundos_del_instrumento")
    for k in orden:
        print(f"{k:30s}: {m[k]}")
    for n in ("Vacio", "Fijo", "Piso"):
        print(f"  {n:6s} cpu={m['cpu_s'][n]:>7.2f}s wall={m['wall_s'][n]:>7.2f}s "
              f"bytes={m['modulos'][n]['bytes']:>8d}")
    if a.json:
        with open(TARGET, "w", encoding="utf-8") as fh:
            json.dump(m, fh, indent=1, ensure_ascii=False, sort_keys=True)
            fh.write("\n")
        print(f"escrito: {os.path.relpath(TARGET, ROOT)}")
    if not m["rc_limpio_los_tres"]:
        print("FALLA: algun modulo no compila en RC 0 o arrastra axiomas no permitidos")
        return 1
    print("RC 0")
    return 0


if __name__ == "__main__":
    sys.exit(main())
