#!/usr/bin/env python3
"""Sonda: por que el `by decide` del `check` monolitico de P0 no termina.

  python3 scripts/sonda_decide_p0.py            # mide la curva, escribe evidencia
  python3 scripts/sonda_decide_p0.py --json     # solo imprime el JSON

La pregunta
-----------
`P0.lean` cierra `patch_disjoint` con `native_decide`. La evidencia previa dice que
el mismo enunciado por kernel puro (`maxRecDepth 4000000`, `maxHeartbeats 0`) no
termina en 20 min 43 s y llega a 333 MB. Este script no repite esa corrida: mide
**donde** se va el tiempo, sobre prefijos del parche que si terminan.

Que mide
--------
Para k sombreros, `allOK [t0, …, t(k-1)]` evalua C(k,2) parejas encadenadas con
`&&`. Se cronometra `by decide` de ese prefijo para k in {4, 8, 16}, con k=1 como
base de costo fijo (importar P0 y elaborar un sombrero), y se reporta
`cpu_propio / pareja`. Si el costo por pareja **crece con k**, el costo total
es superlineal en el numero de parejas y la extrapolacion a 77 sombreros queda
explicada por estructura de terminos, no por aritmetica.

Adjudicacion pre-registrada
---------------------------
Hipotesis: el `&&` encadenado copia el termino y el costo total crece
**superlinealmente** en el numero de parejas (exponente > 1.2). Se ajusta
`log(cpu_propio) = a + b·log(parejas)` con los prefijos k >= 4; k=2 se excluye
porque su costo (0.03 s) esta dominado por el costo fijo de importar P0.

* `CONFIRMADA` si b >= 1.35 (superlineal: la cadena es el problema).
* `INTERMEDIA`  si 1.15 <= b < 1.35.
* `REFUTADA`    si b <= 1.15: el costo es ~lineal por pareja y las 2 926 parejas
  del parche explican los ~20 min sin invocar copia de terminos; entonces la
  palanca es reducir productos por pareja, no la forma de la conjuncion.

Nada de esto certifica: es una sonda de rendimiento. Lo certificado es P1.
"""
import argparse
import json
import math
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
WORK = os.path.join(ROOT, ".lake", "sonda_decide")
TARGET = os.path.join(ROOT, "EVIDENCIA_DECIDE_P0.json")

TAMANOS = (2, 4, 8, 16)
CAP_S = 300
UMBRAL_CONFIRMA = 1.35
UMBRAL_REFUTA = 1.15
PREVIO = {
    "enunciado": "HatP0.check HatP0.tiles = true",
    "metodo": "by decide, maxHeartbeats 0, maxRecDepth 4000000",
    "resultado": "no termina en 20 min 43 s; 333 MB de RSS",
    "fuente": "PLAN_PUENTE.md §7.3 y README.md §4 (medicion previa, no repetida aqui)",
}


def emitir(k):
    nombres = ", ".join(f"t{i}" for i in range(k))
    return (
        "import FormalizacionMonotile.Hat.P0\n\n"
        "open HatP0\n\n"
        "set_option maxHeartbeats 0\n"
        "set_option maxRecDepth 4000000\n\n"
        f"theorem probe : allOK [{nombres}] = true := by decide\n"
    )


def correr(ruta):
    """Compila y devuelve cpu (user+sys), wall y maxrss via /usr/bin/time -lp."""
    try:
        p = subprocess.run(
            ["/usr/bin/time", "-lp", "lake", "env", "lean", ruta],
            cwd=ROOT, capture_output=True, text=True, timeout=CAP_S,
        )
    except subprocess.TimeoutExpired:
        return {"rc": "TIMEOUT", "cpu_s": None, "wall_s": CAP_S, "maxrss_mb": None}
    err = p.stderr
    # `/usr/bin/time -lp` en macOS imprime "real X / user Y / sys Z" (sin sufijo),
    # no el "X real" de `-p`; se aceptan las dos formas.
    real = (re.search(r"^\s*([\d.]+) real", err, re.M)
            or re.search(r"^real\s+([\d.]+)", err, re.M))
    user = (re.search(r"^\s*([\d.]+) user", err, re.M)
            or re.search(r"^user\s+([\d.]+)", err, re.M))
    syss = (re.search(r"^\s*([\d.]+) sys", err, re.M)
            or re.search(r"^sys\s+([\d.]+)", err, re.M))
    rss = re.search(r"(\d+)\s+maximum resident set size", err)
    cpu = (float(user.group(1)) if user else 0.0) + (float(syss.group(1)) if syss else 0.0)
    errores = [l for l in err.splitlines() if "error" in l.lower()]
    return {
        "rc": p.returncode,
        "cpu_s": round(cpu, 2),
        "wall_s": round(float(real.group(1)), 2) if real else None,
        "maxrss_mb": round(int(rss.group(1)) / (1024 * 1024), 1) if rss else None,
        "error": errores[0] if errores else None,
    }


def medir():
    os.makedirs(WORK, exist_ok=True)
    filas = []
    # base: importar P0 y elaborar `allOK [t0]` (0 parejas) aisla el costo fijo.
    base = None
    for k in (1,) + TAMANOS:
        ruta = os.path.join(WORK, f"probe_{k}.lean")
        with open(ruta, "w") as fh:
            fh.write(emitir(k))
        r = correr(ruta)
        parejas = k * (k - 1) // 2
        r.update({"sombreros": k, "parejas": parejas})
        if k == 1:
            base = r
            r["rol"] = "base (import + un sombrero, 0 parejas)"
        else:
            r["rol"] = "prefijo"
        filas.append(r)
    propias = {f["sombreros"]: round((f["cpu_s"] or 0.0) - (base["cpu_s"] or 0.0), 3)
               for f in filas if f["sombreros"] != 1}
    for f in filas:
        if f["sombreros"] == 1:
            continue
        propio = propias[f["sombreros"]]
        f["cpu_propio_s"] = propio
        f["cpu_por_pareja_s"] = round(propio / f["parejas"], 3)
        f["rss_por_pareja_mb"] = round(
            ((f["maxrss_mb"] or 0.0) - (base["maxrss_mb"] or 0.0)) / f["parejas"], 2)
    # Ajuste log-log del costo propio contra el numero de parejas, con k >= 4.
    puntos = [(f["parejas"], f["cpu_propio_s"]) for f in filas
              if f["sombreros"] >= 4 and (f["cpu_propio_s"] or 0) > 0]
    exponente = None
    if len(puntos) >= 2:
        xs = [math.log(p) for p, _ in puntos]
        ys = [math.log(c) for _, c in puntos]
        mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
        num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
        den = sum((x - mx) ** 2 for x in xs)
        exponente = round(num / den, 3) if den else None
    if exponente is None:
        veredicto = "NO_MEDIDO"
    elif exponente >= UMBRAL_CONFIRMA:
        veredicto = "CONFIRMADA"
    elif exponente >= UMBRAL_REFUTA:
        veredicto = "INTERMEDIA"
    else:
        veredicto = "REFUTADA"
    # Extrapolacion declarada como tal: si el costo por pareja del prefijo mayor
    # se mantuviera, cuanto costarian las 2 926 parejas del parche.
    ultimo = [f for f in filas if f["sombreros"] == 16][0]
    por_pareja = ultimo["cpu_por_pareja_s"]
    extrapolado = round(por_pareja * 2926 / 60, 1) if por_pareja else None
    return {
        "pregunta": "¿el costo de `by decide` sobre `allOK` crece superlinealmente con la cantidad de parejas?",
        "prediccion": f"exponente log-log >= {UMBRAL_CONFIRMA} (copia de terminos)",
        "umbrales": {"confirma": UMBRAL_CONFIRMA, "refuta": UMBRAL_REFUTA},
        "filas": filas,
        "exponente_loglog": exponente,
        "cpu_por_pareja_k16_s": por_pareja,
        "extrapolacion_2926_parejas_min": extrapolado,
        "extrapolacion_es_medicion": False,
        "adjudicacion": veredicto,
        "previo_no_repetido": PREVIO,
        "nota_metodo": (
            "Cada prefijo se compila solo con `lake env lean`, sin escribir olean. "
            "cpu = user+sys de /usr/bin/time -lp; el cap por corrida es %d s y un "
            "timeout se reporta como TIMEOUT, no como exito." % CAP_S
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
    print(json.dumps(datos, indent=1, ensure_ascii=False, sort_keys=True))
    return 0 if all(f["rc"] == 0 for f in datos["filas"]) else 1


if __name__ == "__main__":
    sys.exit(main())
