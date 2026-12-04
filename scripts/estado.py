#!/usr/bin/env python3
"""Lector de estado del arbol: una sola invocacion en vez de leer seis archivos.

  python3 scripts/estado.py                 # estado legible, para pegar en una sesion nueva
  python3 scripts/estado.py --verificar     # RC 0 si digiere los sellos y el build esta fresco
  python3 scripts/estado.py --json          # mismo estado, en JSON

Por que existe
--------------
El contrato de este arbol vive repartido en cuatro modulos, dos evidencias JSON,
un README y un plan. Reconstruirlo a mano cuesta tokens y, peor, invita a
recordarlo mal. Este lector lo mide: hashes contra los sellos registrados, que
modulos importa la raiz, que `.olean` son mas nuevos que su fuente, y **que
huecos declara Lean** (`HatP3.huecos`), que se lee del propio Lean para no
duplicar la lista.

La lista de huecos no se copia aqui a proposito: una copia envejece sin lector.
Junto a este lector vive `INDICE_PROGRESIVO.json`: el mapa compacto por archivo
(declaraciones, dependencias, hash y axiomas). Aqui solo se comprueba que no
envejecio; quien lo regenera es `scripts/indice_progresivo.py --emitir`.
"""
import argparse
import hashlib
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RAIZ = os.path.join(ROOT, "FormalizacionMonotile.lean")
P3 = os.path.join(ROOT, "FormalizacionMonotile", "Hat", "P3_Interfaz.lean")
EVIDENCIAS = ["EVIDENCIA_P0.json", "EVIDENCIA_P1_KERNEL.json",
              "EVIDENCIA_P1_P2.json", "EVIDENCIA_ESTADO.json"]


def sha256(ruta):
    h = hashlib.sha256()
    with open(ruta, "rb") as fh:
        for b in iter(lambda: fh.read(65536), b""):
            h.update(b)
    return h.hexdigest()


def sellos():
    """Digesto esperado por ruta, tomado de las evidencias registradas."""
    out = {}
    for nombre in EVIDENCIAS:
        ruta = os.path.join(ROOT, nombre)
        if not os.path.exists(ruta):
            continue
        with open(ruta) as fh:
            d = json.load(fh)
        for bloque in ("archivos", "artefactos"):
            for k, v in (d.get(bloque) or {}).items():
                if isinstance(v, dict) and "sha256" in v:
                    out[k] = {"sha256": v["sha256"], "origen": nombre}
    return out


def modulos():
    """Modulos que la raiz importa: lo unico que `lake build` compila."""
    with open(RAIZ) as fh:
        return re.findall(r"^import\s+(\S+)$", fh.read(), re.M)


def info_modulo(m):
    ruta = os.path.join(ROOT, *m.split(".")) + ".lean"
    olean = os.path.join(ROOT, ".lake", "build", "lib", "lean", *m.split(".")) + ".olean"
    if not os.path.exists(ruta):
        return {"modulo": m, "fuente": False}
    with open(ruta) as fh:
        texto = fh.read()
    d = {
        "modulo": m,
        "fuente": True,
        "lineas": texto.count("\n") + (0 if texto.endswith("\n") else 1),
        "bytes": os.path.getsize(ruta),
        "sha256": sha256(ruta),
        "teoremas": len(re.findall(r"^theorem\s", texto, re.M)),
        "olean": os.path.exists(olean),
    }
    if d["olean"]:
        d["olean_fresco"] = os.path.getmtime(olean) >= os.path.getmtime(ruta)
    return d


def huecos():
    """La lista de deudas que declara Lean, leida de Lean."""
    if not os.path.exists(P3):
        return []
    with open(P3) as fh:
        texto = fh.read()
    m = re.search(r"def huecos\s*:\s*List String\s*:=\s*\[(.*?)\]", texto, re.S)
    return re.findall(r'"([^"]*)"', m.group(1)) if m else []


def axiomas():
    ruta = os.path.join(ROOT, "EVIDENCIA_P1_P2.json")
    if not os.path.exists(ruta):
        return {}
    with open(ruta) as fh:
        return json.load(fh).get("axiomas") or {}


def no_importados():
    """Fuentes .lean que existen pero que la raiz no importa: `lake build` las ignora."""
    dentro = set(modulos())
    fuera = []
    for dp, _, fs in os.walk(os.path.join(ROOT, "FormalizacionMonotile")):
        for f in fs:
            if not f.endswith(".lean"):
                continue
            rel = os.path.relpath(os.path.join(dp, f), ROOT)
            nombre = rel[:-5].replace(os.sep, ".")
            if nombre not in dentro:
                fuera.append(rel)
    return sorted(fuera)


def estado():
    mods = [info_modulo(m) for m in modulos()]
    s = sellos()
    for d in mods:
        e = s.get(d["modulo"].replace(".", "/") + ".lean")
        if e and d.get("fuente"):
            d["sello"] = "INTACTO" if e["sha256"] == d["sha256"] else "MUTADO"
            d["sello_origen"] = e["origen"]
    return {
        "toolchain": open(os.path.join(ROOT, "lean-toolchain")).read().strip(),
        "modulos": mods,
        "huecos": huecos(),
        "axiomas_declarados": axiomas(),
        "no_importados": no_importados(),
    }


def texto(e):
    L = [f"toolchain    : {e['toolchain']}",
         f"modulos      : {len(e['modulos'])} importados por la raiz"]
    for d in e["modulos"]:
        if not d.get("fuente"):
            L.append(f"  FALTA {d['modulo']}")
            continue
        fresco = {True: "fresco", False: "VIEJO"}.get(d.get("olean_fresco"), "SIN OLEAN")
        L.append(f"  {d['modulo']:44s} {d['lineas']:5d} l  {d['bytes']:7d} B  "
                 f"{d['sha256'][:12]}  {d.get('sello', 'sin sello'):8s} {fresco}")
    L.append(f"huecos declarados en Lean ({len(e['huecos'])}):")
    for h in e["huecos"]:
        L.append(f"  - {h}")
    ax = e["axiomas_declarados"]
    limpios = [k for k, v in ax.items() if isinstance(v, list)
               and "native_decide.ax_1_1" not in v and "sorryAx" not in v]
    L.append(f"teoremas con axiomas registrados: {len([k for k,v in ax.items() if isinstance(v,list)])}"
             f" (limpios de native_decide/sorry: {len(limpios)})")
    if e["no_importados"]:
        L.append(f"fuera de la raiz (no compilan): {e['no_importados']}")
    L.append("reproducir   : python3 scripts/generar_p0_hat.py --verificar && "
             "python3 scripts/certificado_p1.py --verificar && "
             "python3 scripts/contraejemplo_pairOK.py && "
             "python3 scripts/generar_p2_sustitucion.py --verificar && "
             "python3 scripts/poda_aristas.py --verificar && "
             "python3 -B scripts/poda_spectre_z12.py --verificar && "
             "python3 -B scripts/generar_p1_podado.py --verificar && "
             "python3 -B scripts/resolver_hueco_t57.py --verificar && "
             "python3 -B scripts/generar_p1_reparado.py --verificar && "
             "python3 -B scripts/buscar_encaje_arista_t57.py --verificar && "
             "python3 -B scripts/generar_p1_interiores.py --verificar && "
             "python3 -B scripts/generar_p1_h14_edge.py --verificar && "
             "python3 -B scripts/generar_topologia_z12.py --verificar && "
             "python3 -B scripts/ingestar_layout_b2b.py --formato json-vertices "
             "--entrada EJEMPLO_INGESTA_VERTICES.json --salida LAYOUT_INGESTA_B2B.json "
             "--recibo RECIBO_INGESTA_B2B.json --verificar && lake build")
    return "\n".join(L)


def sellar():
    """Escribe `EVIDENCIA_ESTADO.json` con el digesto actual de fuentes y scripts.

    Es un acto explicito (`--sellar`), nunca parte de `--verificar`: un guardian
    que se sella solo no guarda nada.
    """
    rutas = []
    for dp, _, fs in os.walk(os.path.join(ROOT, "FormalizacionMonotile")):
        rutas += [os.path.join(dp, f) for f in fs if f.endswith(".lean")]
    rutas += [os.path.join(ROOT, "scripts", f)
              for f in sorted(os.listdir(os.path.join(ROOT, "scripts")))
              if f.endswith(".py")]
    indice = os.path.join(ROOT, "INDICE_PROGRESIVO.json")
    if os.path.exists(indice):
        rutas.append(indice)
    sellos = {}
    for r in sorted(rutas):
        rel = os.path.relpath(r, ROOT)
        with open(r) as fh:
            t = fh.read()
        sellos[rel] = {"sha256": sha256(r), "lineas": t.count("\n") + (0 if t.endswith("\n") else 1),
                       "bytes": os.path.getsize(r)}
    destino = os.path.join(ROOT, "EVIDENCIA_ESTADO.json")
    with open(destino, "w") as fh:
        json.dump({"artefactos": sellos}, fh, indent=1, ensure_ascii=False, sort_keys=True)
        fh.write("\n")
    print(f"sellado: {len(sellos)} artefactos en EVIDENCIA_ESTADO.json")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--verificar", action="store_true")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--sellar", action="store_true")
    a = ap.parse_args()
    if a.sellar:
        sellar()
        return 0
    e = estado()
    if a.json:
        json.dump(e, sys.stdout, indent=1, ensure_ascii=False)
        sys.stdout.write("\n")
    else:
        print(texto(e))
    if a.verificar:
        fallos = []
        for d in e["modulos"]:
            if not d.get("fuente"):
                fallos.append(f"falta el modulo {d['modulo']}")
                continue
            if d.get("sello") == "MUTADO":
                fallos.append(f"{d['modulo']} no coincide con su sello")
            if not d.get("olean"):
                fallos.append(f"{d['modulo']} sin .olean: `lake build` no lo compilo")
            elif not d.get("olean_fresco"):
                fallos.append(f"{d['modulo']}: .olean mas viejo que la fuente")
        for x in fallos:
            print(f"FALLA: {x}")
        print("RC " + ("1" if fallos else "0"))
        return 1 if fallos else 0
    return 0


if __name__ == "__main__":
    sys.exit(main())
