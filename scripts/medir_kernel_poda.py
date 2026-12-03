#!/usr/bin/env python3
"""Benchmark pareado del kernel de Lean: la obligacion completa contra la podada.

  python3 scripts/medir_kernel_poda.py            # mide y emite veredicto
  python3 scripts/medir_kernel_poda.py --json     # escribe EVIDENCIA_BENCH_PODA.json

Que decide
----------
`P1_Kernel.lean` ya descarta un par de sombreros cuando sus cajas envolventes no se
solapan, pero cuando se solapan compara las 13x13 parejas de aristas. El lema
"cajas de arista disjuntas => sin cruce propio" permitiria evaluar solo las parejas
que sobreviven al filtro de arista. Escribir ese lema cuesta 150-250 lineas de Lean.

Este script no opina: mide si el lema compra tiempo de kernel. Genera en un
directorio temporal dos modulos autonomos con la MISMA geometria entera y la misma
conjuncion en lotes de 64 que `P1_Kernel.lean`, y que difieren SOLO en las parejas
de arista que se evaluan:

  completo : 2926 llamadas a `pairOK` (las mismas de P1_Kernel) -> 42 757 productos
  podado   : las mismas 2673 llamadas con cajas disjuntas, y para los 253 pares con
             caja solapada solo los 2 133 productos que sobreviven al filtro de arista

El delta aisla el beneficio MARGINAL del lema de arista: la poda por caja de sombrero
que ya existe en `pairOK` se conserva en ambos modulos, asi que no se le abona nada.

Tres guardas antes de creer el numero
-------------------------------------
1. Las 77 colocaciones de Python deben coincidir vertice a vertice con las del Lean
   (si no, se cronometra otra geometria).
2. El modulo podado debe compilar en RC 0: los 2 133 productos tienen que dar falso
   en el kernel, no solo en Python.
3. Los dos modulos deben correr uno tras otro bajo la misma carga, y se publica
   `user+sys` junto al reloj: en una maquina de 8 GB el reloj miente.

Un factor se mide con CPU. Si `speedup_cpu < 3.0`, el lema no paga su coste y se
descarta: la poda queda como instrumento de Python y se declara asi.
"""
import argparse
import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import poda_aristas as P
import certificado_p1 as C

FUENTE = os.path.join(ROOT, "FormalizacionMonotile", "Hat", "P1_Kernel.lean")
TARGET = os.path.join(ROOT, "EVIDENCIA_BENCH_PODA.json")
LOTE = 64
UMBRAL = 3.0


def preludio():
    """Geometria importada y los 77 sombreros de P1_Kernel, listos para un modulo
    autonomo. La geometria ya no se copia en `P1_Kernel.lean`: vive en
    `Geometria.SeparacionZ2`, que se importa aqui. Asi el benchmark mide el mismo
    codigo que el proyecto y no una copia que pueda envejecer."""
    src = open(FUENTE, encoding="utf-8").read().splitlines(True)
    ini = next(i for i, l in enumerate(src) if l.startswith("namespace HatP1"))
    fin = next(i for i, l in enumerate(src) if l.startswith("def toXY"))
    return ("import FormalizacionMonotile.Geometria.SeparacionZ2\n\n"
            + "".join(src[ini:fin]))


def bloques_lean(texto):
    """Las 77 colocaciones tal como estan escritas en el Lean."""
    out = {}
    for m in re.finditer(
        r"def (t\d+) : Tile := \{(.*?)\n  wit := P \((-?\d+)\) \((-?\d+)\) \}",
        texto, re.S):
        name, cuerpo, wx, wy = m.groups()
        verts = [(int(a), int(b)) for a, b in
                 re.findall(r"P \((-?\d+)\) \((-?\d+)\)", cuerpo)]
        out[name] = (verts, (int(wx), int(wy)))
    return out


def geometria():
    """Modelo entero del parche, comprobado contra el Lean vertice a vertice."""
    pts, ws = P.datos()
    lean = bloques_lean(open(FUENTE, encoding="utf-8").read())
    orden = [f"t{i}" for i in range(len(pts))]
    if len(lean) != len(pts):
        raise SystemExit(f"RC 1: el Lean tiene {len(lean)} tiles y Python {len(pts)}.")
    for k, n in enumerate(orden):
        lv, lw = lean[n]
        if lv != [(int(a), int(b)) for a, b in pts[k]] or lw != (int(ws[k][0]), int(ws[k][1])):
            raise SystemExit(f"RC 1: el tile {n} difiere entre Python y Lean.")
    return pts, ws


def piezas(pts, poda):
    """Devuelve (completo, podado) como listas de expresiones Bool de Lean."""
    cajas = [P.caja(p) for p in pts]
    completo, podado = [], []
    pares_solapados = productos = supervivientes = 0
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            if not P.solapan(cajas[i], cajas[j]):
                completo.append(f"pairOK t{i} t{j}")
                podado.append(f"pairOK t{i} t{j}")
                continue
            pares_solapados += 1
            completo.append(f"pairOK t{i} t{j}")
            podado.append(f"inside t{i}.wit t{j}.verts == false")
            podado.append(f"inside t{j}.wit t{i}.verts == false")
            for e1 in C._edges(pts[i]):
                b1 = P.caja(list(e1))
                for e2 in C._edges(pts[j]):
                    productos += 1
                    if not P.solapan(b1, P.caja(list(e2))):
                        if C._proper_cross(e1[0], e1[1], e2[0], e2[1]):
                            raise SystemExit("RC 1: una pareja podada cruza: la poda no es sonora.")
                        continue
                    supervivientes += 1
                    (ax, ay), (bx, by) = e1[0], e1[1]
                    (cx, cy), (dx, dy) = e2[0], e2[1]
                    podado.append(
                        f"properCross (P ({ax}) ({ay})) (P ({bx}) ({by})) "
                        f"(P ({cx}) ({cy})) (P ({dx}) ({dy})) == false")
    if poda:
        if (pares_solapados != poda["pares_con_caja_solapada"]
                or productos != poda["productos_arista"]
                or supervivientes != poda["evaluados_por_el_kernel_si_poda"]):
            raise SystemExit("RC 1: el benchmark no reproduce las cifras de EVIDENCIA_PODA.json.")
    piso = [x for x in podado if "properCross" not in x]
    return completo, podado, piso, {
        "pares_con_caja_solapada": pares_solapados,
        "productos_arista": productos,
        "productos_supervivientes": supervivientes,
    }


def modulo(nombre, piezas_mod):
    partes = [preludio(), "\n"]
    lotes = [piezas_mod[k:k + LOTE] for k in range(0, len(piezas_mod), LOTE)]
    for k, lote in enumerate(lotes):
        partes.append(f"def {nombre}Q{k} : Prop := (\n  " + " &&\n  ".join(lote) + ") = true\n")
        partes.append(f"theorem {nombre}q{k} : {nombre}Q{k} := by unfold {nombre}Q{k}; decide\n\n")
    partes.append(f"#print axioms {nombre}q{len(lotes) - 1}\n")
    partes.append("\nend HatP1\n")
    return "".join(partes), len(lotes), len(piezas_mod)


def correr(ruta):
    """Un pase de `lean` con /usr/bin/time -p, sin tocar el arbol del proyecto."""
    t = subprocess.run(["/usr/bin/time", "-p", "lean", ruta],
                       cwd=ROOT, capture_output=True, text=True)
    salida = t.stdout + t.stderr
    nums = dict(re.findall(r"(real|user|sys) (-?[\d.]+)", salida))
    cpu = float(nums.get("user", 0)) + float(nums.get("sys", 0))
    axiomas = re.search(r"depends on axioms: \[(.*?)\]", salida)
    return {
        "rc": t.returncode,
        "wall_s": float(nums.get("real", 0)),
        "cpu_s": round(cpu, 3),
        "axiomas": axiomas.group(1) if axiomas else None,
        "salida": salida,
    }


def limpios(res):
    if res["rc"] != 0:
        return False
    permitidos = {"propext", "Classical.choice", "Quot.sound"}
    return res["axiomas"] is None or set(a.strip() for a in res["axiomas"].split(",")) <= permitidos


def medir(repeticiones=2):
    pts, ws = geometria()
    evidencia_poda = None
    ruta_poda = os.path.join(ROOT, "EVIDENCIA_PODA.json")
    if os.path.exists(ruta_poda):
        evidencia_poda = json.load(open(ruta_poda, encoding="utf-8"))
    completo, podado, piso, cifras = piezas(pts, evidencia_poda)

    tmp = tempfile.mkdtemp(prefix="bench_poda_")
    try:
        mods, meta = {}, {}
        for nombre, ps in (("Completo", completo), ("Podado", podado), ("Piso", piso)):
            texto, lotes, npiezas = modulo(f"Bench{nombre}", ps)
            ruta = os.path.join(tmp, f"P1_{nombre}_Bench.lean")
            with open(ruta, "w", encoding="utf-8") as fh:
                fh.write(texto)
            mods[nombre] = ruta
            meta[nombre] = {"lotes": lotes, "piezas": npiezas,
                            "bytes": len(texto.encode("utf-8"))}
        corridas = {"Completo": [], "Podado": [], "Piso": []}
        for _ in range(repeticiones):
            for nombre in ("Completo", "Podado", "Piso"):
                corridas[nombre].append(correr(mods[nombre]))
        veredicto_ok = all(limpios(r) for n in corridas for r in corridas[n])
        cpu = {n: statistics.median(r["cpu_s"] for r in corridas[n]) for n in corridas}
        wall = {n: statistics.median(r["wall_s"] for r in corridas[n]) for n in corridas}
        return {
            "tiles": len(pts),
            "coordenadas_python_iguales_al_lean": True,
            "pares_con_caja_solapada": cifras["pares_con_caja_solapada"],
            "productos_arista": cifras["productos_arista"],
            "productos_supervivientes": cifras["productos_supervivientes"],
            "productos_podados": cifras["productos_arista"] - cifras["productos_supervivientes"],
            "modulos": meta,
            "rc_limpio_ambos": veredicto_ok,
            "cpu_s": cpu,
            "wall_s": wall,
            "speedup_cpu": round(cpu["Completo"] / cpu["Podado"], 3) if cpu["Podado"] else None,
            "speedup_wall": round(wall["Completo"] / wall["Podado"], 3) if wall["Podado"] else None,
            "cota_estructural": round(cpu["Completo"] / cpu["Piso"], 3) if cpu["Piso"] else None,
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
    m["veredicto"] = ("FORMALIZAR_PODA" if m["speedup_cpu"] and m["speedup_cpu"] >= UMBRAL
                      else "DESCARTAR_PODA_EN_LEAN")
    if m["cota_estructural"] is not None and m["cota_estructural"] < UMBRAL:
        m["veredicto"] = "DESCARTAR_PODA_ESTRUCTURAL"
        m["razon"] = ("el costo fijo (preludio + parejas con caja disjunta) ya consume la mayor "
                      "parte del kernel: ni con cero productos se alcanza el umbral")
    m["umbral_speedup_cpu"] = UMBRAL
    m["segundos_del_instrumento"] = round(time.time() - t0, 2)
    for k in ("tiles", "pares_con_caja_solapada", "productos_arista",
              "productos_supervivientes", "productos_podados", "rc_limpio_ambos",
              "speedup_cpu", "speedup_wall", "cota_estructural", "veredicto",
              "segundos_del_instrumento"):
        print(f"{k:32s}: {m[k]}")
    for n in ("Completo", "Podado", "Piso"):
        print(f"  {n:9s} cpu={m['cpu_s'][n]:>7.2f}s wall={m['wall_s'][n]:>7.2f}s "
              f"lotes={m['modulos'][n]['lotes']:>3d} piezas={m['modulos'][n]['piezas']:>5d}")
    if a.json:
        with open(TARGET, "w", encoding="utf-8") as fh:
            json.dump(m, fh, indent=1, ensure_ascii=False, sort_keys=True)
            fh.write("\n")
        print(f"escrito: {os.path.relpath(TARGET, ROOT)}")
    if not m["rc_limpio_ambos"]:
        print("FALLA: algun modulo no compila en RC 0 o arrastra axiomas no permitidos")
        return 1
    print("RC 0")
    return 0


if __name__ == "__main__":
    sys.exit(main())
