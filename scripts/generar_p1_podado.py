#!/usr/bin/env python3
"""Genera `FormalizacionMonotile/Hat/P1_Podado.lean`: el parche certificado por cajas.

  python3 scripts/generar_p1_podado.py            # escribe el modulo
  python3 scripts/generar_p1_podado.py --verificar # RC 0 si el archivo es el generado
  python3 scripts/generar_p1_podado.py --medir     # corrida pareada + adjudicacion

Que sustituye
-------------
`P1_Kernel.lean` decide cada lote `Q_i` con un `decide` monolitico sobre 64 llamadas
`pairOK`. Cada `pairOK` reconstruye `bbox t.verts` (un `foldl` sobre 13 vertices) y,
cuando las cajas se solapan, `edgesOf t.verts` (13 aristas) dentro de cada uno de los
169 productos: 5 346 bbox y 85 514 `edgesOf` para un parche que solo tiene 77 sombreros.
La autopsia (`EVIDENCIA_COSTO_FIJO.json`) midio esa geometria en 54.6 s de 58.2 s.

Este generador fija cada valor intermedio **una vez por sombrero** y lo publica como
teorema citable:

    bbox_t{i}   : bbox t{i}.verts = <|<x0> <x1> <y0> <y1>|>       (77)
    edges_t{i}  : edgesOf t{i}.verts = [<|.. ..|>, ... 13 aristas] (77)
    par_i_j     : pairOK t{i} t{j} = true                          (2 926)

Las 2 673 parejas con cajas disjuntas se cierran **sin tocar una arista**: solo citan
`bbox_t{i}` y `bbox_t{j}` y el kernel reduce el `if` de `pairOK`. Las 253 parejas con
caja solapada citan ademas `edges_t`, pero el producto 13 × 13 se decide con `edgeOK`:
cada arista mira primero su caja de dos puntos y solo evalua `properCross` cuando las
cajas se solapan (`properCross_false_of_boxDisj` hace sonora esa poda). Los 46 lotes
`Q_i` se rearman por reescritura sobre `par_i_j`, y `patch77_disjoint_podado` cierra
el mismo `Disjuntos`.

El modulo no toca `P1_Kernel.lean` ni ninguno de los siete modulos sellados.
"""
import argparse
import json
import os
import re
import statistics
import subprocess
import tempfile
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import poda_aristas as P
import medir_kernel_poda as M

FUENTE = os.path.join(ROOT, "FormalizacionMonotile", "Hat", "P1_Kernel.lean")
TARGET_LEAN = os.path.join(ROOT, "FormalizacionMonotile", "Hat", "P1_Podado.lean")
TARGET_JSON = os.path.join(ROOT, "EVIDENCIA_P1_PODADO.json")

# Prediccion pre-registrada en README §15 y adjudicada aqui, sin cambiar el umbral.
PREDICHO_S = 24.0
BANDA_S = 6.0
TRUNCADOR_S = 60.0


# --------------------------------------------------------------------------- datos
def lotes():
    """Los 46 lotes `Q_i` de `P1_Kernel`, con las parejas que cada uno afirma."""
    texto = open(FUENTE, encoding="utf-8").read()
    out = []
    for m in re.finditer(r"def Q(\d+) : Prop := \((.*?)\) = true", texto, re.S):
        k, cuerpo = int(m.group(1)), m.group(2)
        pares = re.findall(r"pairOK (t\d+) (t\d+)", cuerpo)
        out.append((k, pares))
    out.sort()
    return out


def clasificar(pts):
    """(disjuntas, solapadas) sobre C(77,2), con la MISMA caja entera que el kernel."""
    cajas = [P.caja([(int(x), int(y)) for x, y in p]) for p in pts]
    disjuntas, solapadas = [], []
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            (disjuntas if not P.solapan(cajas[i], cajas[j]) else solapadas).append((i, j))
    return disjuntas, solapadas


def caja_lit(c):
    return "\u27e8%d, %d, %d, %d\u27e9" % c


def arista_lit(a, b):
    return "(P (%d) (%d), P (%d) (%d))" % (a[0], a[1], b[0], b[1])


def aristas(verts):
    n = len(verts)
    return [(verts[k], verts[(k + 1) % n]) for k in range(n)]


# ----------------------------------------------------------------------- generador
def generar(limite=None, podar_aristas=True):
    pts, _ws = M.geometria()
    disjuntas, solapadas = clasificar(pts)
    grupos = lotes()

    partes = []
    A = partes.append
    A("import FormalizacionMonotile.Hat.P1_Poda_BBox\n\n")
    A("/-! # P1 — el parche de 77 sombreros, certificado con cajas envolventes literales\n\n")
    A("Generado por `scripts/generar_p1_podado.py`; `--verificar` lo regenera y compara.\n")
    A("No editar a mano. Cada valor intermedio se fija una vez por sombrero y se cita:\n\n")
    A("* `bbox_t{i}`  — la caja envolvente de cada sombrero, en enteros literales;\n")
    A("* `edges_t{i}` — sus 13 aristas, en enteros literales;\n")
    A("* `par_i_j`    — `pairOK t{i} t{j} = true`, con aristas solo si las cajas se solapan;\n")
    A("* `patch77_disjoint_podado` — el mismo `Disjuntos` de `P1_Kernel`, por lotes.\n\n")
    A("Sin Mathlib, sin `sorry`, sin `native_decide`, sin axiomas nuevos.\n-/\n\n")
    A("namespace HatP1\n\n")

    A("-- cajas envolventes: 77 calculos, no 5 346\n")
    for i, p in enumerate(pts):
        c = P.caja([(int(x), int(y)) for x, y in p])
        A(f"theorem bbox_t{i} : bbox t{i}.verts = {caja_lit(c)} :=\n")
        A("  box_eq_mk (by decide) (by decide) (by decide) (by decide)\n\n")

    A("-- aristas: 77 calculos, no 85 514\n")
    for i, p in enumerate(pts):
        vs = [(int(x), int(y)) for x, y in p]
        lista = ",\n    ".join(arista_lit(a, b) for a, b in aristas(vs))
        A(f"theorem edges_t{i} : edgesOf t{i}.verts = [\n    {lista}] := by decide\n\n")

    A("-- las 2 673 parejas con caja disjunta: cero aristas, cero vertices\n")
    for i, j in disjuntas:
        A(f"theorem par_{i}_{j} : pairOK t{i} t{j} = true :=\n")
        A(f"  pairOK_of_boxLits bbox_t{i} bbox_t{j} (by decide)\n\n")

    A("-- las 253 parejas con caja solapada: 169 productos, podados por caja de arista\n")
    for i, j in solapadas:
        A(f"theorem par_{i}_{j} : pairOK t{i} t{j} = true :=\n")
        forma = "pairOK_of_edges_pruned" if podar_aristas else "pairOK_of_edges"
        A(f"  {forma} bbox_t{i} bbox_t{j} edges_t{i} edges_t{j} (by decide)\n\n")

    A("-- los 46 lotes, rearmados por reescritura sobre las parejas ya probadas\n")
    for k, pares in grupos:
        cuerpo = ",\n  ".join(f"par_{a[1:]}_{b[1:]}" for a, b in pares)
        A(f"theorem q{k}_podado : Q{k} := by\n  unfold Q{k}\n  rw [{cuerpo}]\n  rfl\n\n")

    A("/-- El mismo enunciado que `patch_disjoint_kernel`, sin geometria por pareja. -/\n")
    A("theorem patch77_disjoint_podado : Disjuntos := by\n  exact ⟨")
    A(", ".join(["selfs"] + [f"q{k}_podado" for k, _ in grupos]) + "⟩\n\n")
    A("#print axioms HatP1.patch77_disjoint_podado\n\n")
    A("end HatP1\n")

    texto = "".join(partes)
    cifras = {
        "tiles": len(pts),
        "pares_totales": len(disjuntas) + len(solapadas),
        "pares_con_caja_disjunta": len(disjuntas),
        "pares_con_caja_solapada": len(solapadas),
        "lotes": len(grupos),
        "bytes": len(texto.encode("utf-8")),
    }
    return texto, cifras


# ----------------------------------------------------------------------- medicion
def correr(ruta_rel, reintentos=1):
    """Un pase de `lean` bajo `lake env` (el modulo importa) con `/usr/bin/time -p`.

    `-o` manda el olean a un temporal: medir no debe escribir dentro del arbol.
    Un rc distinto de 0 se reintenta una vez: la maquina puede matar el proceso
    por presion de memoria sin que el modulo tenga un error de prueba."""
    entorno = dict(os.environ)
    entorno["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + entorno.get("PATH", "")
    res = None
    for intento in range(reintentos + 1):
        with tempfile.TemporaryDirectory() as tmp:
            t = subprocess.run(["/usr/bin/time", "-p", "lake", "env", "lean",
                                "-o", os.path.join(tmp, "out.olean"), ruta_rel],
                               cwd=ROOT, capture_output=True, text=True, env=entorno)
        salida = t.stdout + t.stderr
        nums = dict(re.findall(r"(real|user|sys) (-?[\d.]+)", salida))
        cpu = float(nums.get("user", 0)) + float(nums.get("sys", 0))
        axiomas = re.search(r"depends on axioms: \[(.*?)\]", salida)
        res = {
            "rc": t.returncode,
            "wall_s": float(nums.get("real", 0)),
            "cpu_s": round(cpu, 3),
            "axiomas": axiomas.group(1) if axiomas else None,
            "salida": salida,
            "intentos": intento + 1,
        }
        if t.returncode == 0:
            break
    return res


def limpio(res):
    if res["rc"] != 0:
        return False
    permitidos = {"propext", "Classical.choice", "Quot.sound"}
    return res["axiomas"] is None or set(a.strip() for a in res["axiomas"].split(",")) <= permitidos


def adjudicar(cpu):
    if cpu <= PREDICHO_S + BANDA_S:
        return "CONFIRMADA"
    if cpu <= TRUNCADOR_S:
        return "INTERMEDIA"
    return "REFUTADA"


def medir(repeticiones=2):
    modulos = {
        "Kernel": os.path.join("FormalizacionMonotile", "Hat", "P1_Kernel.lean"),
        "Podado": os.path.join("FormalizacionMonotile", "Hat", "P1_Podado.lean"),
    }
    corridas = {n: [] for n in modulos}
    for _ in range(repeticiones):
        for nombre in ("Kernel", "Podado"):
            corridas[nombre].append(correr(modulos[nombre]))
    ok = all(limpio(r) for n in corridas for r in corridas[n])
    cpu = {n: statistics.median(r["cpu_s"] for r in corridas[n]) for n in corridas}
    wall = {n: statistics.median(r["wall_s"] for r in corridas[n]) for n in corridas}
    _, cifras = generar()
    pts, _ws = M.geometria()
    poda = P.medir(pts)
    return {
        **cifras,
        "poda_arista": poda,
        "variante_del_podado": "poda por caja de arista (`pairOK_of_edges_pruned`)",
        "rc_limpio_ambos": ok,
        "cpu_s": cpu,
        "wall_s": wall,
        "speedup_cpu": round(cpu["Kernel"] / cpu["Podado"], 3) if cpu["Podado"] else None,
        "speedup_wall": round(wall["Kernel"] / wall["Podado"], 3) if wall["Podado"] else None,
        "prediccion_s": PREDICHO_S,
        "banda_s": BANDA_S,
        "truncador_s": TRUNCADOR_S,
        "adjudicacion": adjudicar(cpu["Podado"]),
        "repeticiones": repeticiones,
        "axiomas": {n: [r["axiomas"] for r in corridas[n]] for n in corridas},
    }


def autopsia():
    """Descompone los `Podado` medidos sin repetir la corrida pareada de 4 pases.

    Mide el costo de **solo importar** los dos modulos (un modulo de una linea bajo
    `mktemp -d`) y lo compara contra `cpu_s` del JSON ya sellado: lo que queda por
    encima del import es elaboracion propia del modulo podado.
    """
    previo = json.load(open(TARGET_JSON, encoding="utf-8")) if os.path.exists(TARGET_JSON) else {}
    caja = os.path.join(ROOT, ".lake", "medicion_import")
    os.makedirs(caja, exist_ok=True)
    mod = os.path.join(caja, "SoloImport.lean")
    try:
        with open(mod, "w", encoding="utf-8") as fh:
            fh.write("import FormalizacionMonotile.Hat.P1_Kernel\n"
                     "import FormalizacionMonotile.Hat.P1_Poda_BBox\n\n"
                     "theorem solo_import : True := trivial\n")
        res = correr(os.path.relpath(mod, ROOT))
    finally:
        subprocess.run(["rm", "-rf", caja], check=False)
    if res["rc"] != 0:
        print(res["salida"][:800])
        print("RC 1: la sonda de import no compilo; no hay medicion")
        return 1
    cpu_imp = res["cpu_s"]
    cpu_pod = previo.get("cpu_s", {}).get("Podado")
    _, cifras = generar()
    pts, _ws = M.geometria()
    poda = P.medir(pts)
    datos = {
        **previo,
        **cifras,
        "poda_arista": poda,
        "cpu_import_s": cpu_imp,
        "cpu_import_rc": res["rc"],
        "productos_pareja_de_caja_solapada": cifras["pares_con_caja_solapada"] * 169,
        "productos_tras_poda_arista": poda["evaluados_por_el_kernel_si_poda"],
        "eleboracion_propia_del_podado_s": round(cpu_pod - cpu_imp, 3) if cpu_pod else None,
        "nota_reloj_pared": ("`wall_s` es la espera del proceso, no su duracion: la maquina comparte "
                             "nucleos y el reloj de pared varia con la carga. La adjudicacion usa "
                             "`cpu_s` = user + sys, que es lo que el instrumento mide de forma estable."),
        "palanca_medida": ("de los %d productos arista x arista de las %d parejas con caja solapada, "
                           "la poda por caja de arista deja %d con cajas solapadas: `edgeOK` cierra "
                           "los otros %d citando `properCross_false_of_boxDisj`. Medido en la misma "
                           "corrida: el modulo podado cuesta %.1f s CPU frente a %.1f s del kernel "
                           "(%.2fx). La prediccion de %.0f s sigue REFUTADA: su reloj de pared baja a "
                           "%.1f s, pero la adjudicacion usa CPU."
                           % (poda["productos_arista"],
                              cifras["pares_con_caja_solapada"],
                              poda["evaluados_por_el_kernel_si_poda"],
                              poda["podados_por_caja_de_arista"],
                              cpu_pod or 0.0,
                              (previo.get("cpu_s") or {}).get("Kernel") or 0.0,
                              previo.get("speedup_cpu") or 0.0,
                              PREDICHO_S,
                              (previo.get("wall_s") or {}).get("Podado") or 0.0)),
    }
    with open(TARGET_JSON, "w", encoding="utf-8") as fh:
        json.dump(datos, fh, indent=1, sort_keys=True, ensure_ascii=False)
        fh.write("\n")
    print(f"cpu_import_s                      : {cpu_imp}")
    print(f"eleboracion_propia_del_podado_s   : {datos['eleboracion_propia_del_podado_s']}")
    print(f"productos_pareja_de_caja_solapada : {datos['productos_pareja_de_caja_solapada']}")
    print("RC 0")
    return 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--verificar", action="store_true")
    ap.add_argument("--medir", action="store_true")
    ap.add_argument("--autopsia", action="store_true")
    ap.add_argument("--repeticiones", type=int, default=2)
    a = ap.parse_args()

    if a.autopsia:
        return autopsia()
    texto, cifras = generar()
    if a.verificar:
        if not os.path.exists(TARGET_LEAN):
            print(f"RC 1: falta {os.path.relpath(TARGET_LEAN, ROOT)}")
            return 1
        actual = open(TARGET_LEAN, encoding="utf-8").read()
        if actual != texto:
            print("RC 1: el modulo en disco no es el que produce el generador")
            return 1
        for k in ("pares_totales", "pares_con_caja_disjunta", "pares_con_caja_solapada", "lotes"):
            print(f"{k:26s}: {cifras[k]}")
        print(f"{'bytes':26s}: {len(actual.encode('utf-8'))}")
        print("RC 0")
        return 0

    with open(TARGET_LEAN, "w", encoding="utf-8") as fh:
        fh.write(texto)
    print(f"escrito: {os.path.relpath(TARGET_LEAN, ROOT)} ({cifras['bytes']} B)")

    if not a.medir:
        return 0

    t0 = time.time()
    m = medir(a.repeticiones)
    m["segundos_del_instrumento"] = round(time.time() - t0, 2)
    for k in ("pares_con_caja_disjunta", "pares_con_caja_solapada", "rc_limpio_ambos",
              "speedup_cpu", "speedup_wall", "adjudicacion", "segundos_del_instrumento"):
        print(f"{k:26s}: {m[k]}")
    for n in ("Kernel", "Podado"):
        axs = sorted(set(a if a is not None else "SIN_AXIOMAS" for a in m["axiomas"][n]))
        print(f"  {n:7s} cpu={m['cpu_s'][n]:>7.2f}s wall={m['wall_s'][n]:>7.2f}s "
              f"axiomas={axs}")
    with open(TARGET_JSON, "w", encoding="utf-8") as fh:
        json.dump({k: v for k, v in m.items()}, fh, indent=1, ensure_ascii=False, sort_keys=True)
        fh.write("\n")
    print(f"escrito: {os.path.relpath(TARGET_JSON, ROOT)}")
    if not m["rc_limpio_ambos"]:
        print("FALLA: algun modulo no compila en RC 0 o arrastra axiomas no permitidos")
        return 1
    print("RC 0")
    return 0


if __name__ == "__main__":
    sys.exit(main())
