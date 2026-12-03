#!/usr/bin/env python3
"""Indice progresivo del arbol: leer ~18 KB antes que 14 000 lineas de Lean.

  python3 scripts/indice_progresivo.py --emitir      # escribe INDICE_PROGRESIVO.json
  python3 scripts/indice_progresivo.py --verificar   # RC 0 si el indice no envejecio

Por que existe
--------------
Una sesion nueva no necesita leer `P1_Podado.lean` (13 000 lineas) para saber que
contiene. Necesita saber que declaraciones publicas expone, de que depende y con
que axiomas se demuestran sus teoremas principales. Eso es exactamente lo que se
sella aqui, por archivo y sin timestamps: el JSON es determinista, asi que dos
emisiones seguidas son byte a byte iguales.

Los axiomas no se copian a mano: se piden a Lean con `#print axioms` sobre un
probe generado, y se guarda la linea exacta que imprime el kernel. Un indice que
declara axiomas sin preguntarselos a Lean es una copia que envejece.

`--verificar` recalcula todo (fuentes + axiomas) y compara con el JSON sellado:
RC 1 si algo se movio, nombrando el campo. No reescribe nada; sellar es un acto
explicito, no un efecto secundario de verificar.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DESTINO = os.path.join(ROOT, "INDICE_PROGRESIVO.json")
PROBE_DIR = os.path.join(ROOT, ".lake", "indice_probe")

# Teoremas principales por archivo. La lista es corta a proposito: el indice
# sirve para decidir que abrir, no para duplicar el arbol de pruebas.
AXIOMAS = {
    "FormalizacionMonotile/Hat/P0.lean": [
        "HatP0.patch_disjoint",
    ],
    "FormalizacionMonotile/Hat/P1_Kernel.lean": [
        "HatP1.patch_disjoint_kernel",
        "HatP1.puente",
    ],
    "FormalizacionMonotile/Hat/P1_Reescala.lean": [
        "HatP1b.bridge_en_el_parche",
    ],
    "FormalizacionMonotile/Hat/P1_Poda_BBox.lean": [
        "HatP1.pairOK_of_boxDisj",
        "HatP1.properCross_false_of_boxDisj",
        "HatP1.segIntersect_false_of_bbox_disjoint",
        "HatP1.edgeOK_sound",
        "HatP1.pairOK_of_edges_pruned",
        "HatP1.not_exists_onSeg_of_boxDisj",
    ],
    "FormalizacionMonotile/Hat/P1_Podado.lean": [
        "HatP1.patch77_disjoint_podado",
    ],
    "FormalizacionMonotile/Hat/P2_Sustitucion.lean": [
        "HatP2.perron_eigen",
        "HatP2.perron_w_pos",
        "HatP2.perron_lower",
        "HatP2.perron_upper",
        "HatP2.hats_growth_10",
    ],
    "FormalizacionMonotile/Hat/P2_Potencias.lean": [
        "HatP2P.hatsF_cota_k3",
    ],
    "FormalizacionMonotile/Hat/P2_Asintotico_K.lean": [
        "HatP2K.totalHats_all_k",
    ],
    "FormalizacionMonotile/Hat/P3_Interfaz.lean": [
        "HatP3.certificado",
        "HatP3.poda_arista",
    ],
}

DECL = re.compile(r"^(theorem|def|structure|inductive|abbrev)\s+([A-Za-z_][\w'.!?]*)")
NS_OPEN = re.compile(r"^namespace\s+(\S+)\s*$")
NS_CLOSE = re.compile(r"^end(?:\s+(\S+))?\s*$")
CABEZA = re.compile(r"^'([^']+)' (depends on axioms:|does not depend on any axioms)")


def sha256(ruta):
    h = hashlib.sha256()
    with open(ruta, "rb") as fh:
        for b in iter(lambda: fh.read(65536), b""):
            h.update(b)
    return h.hexdigest()


def fuentes():
    out = []
    for dp, _, fs in os.walk(os.path.join(ROOT, "FormalizacionMonotile")):
        out += [os.path.join(dp, f) for f in fs if f.endswith(".lean")]
    out.append(os.path.join(ROOT, "FormalizacionMonotile.lean"))
    return sorted(out)


def colapsar(nombres):
    """Colapsa familias numericas consecutivas (`par_0_1`, `par_0_2`, ...).

    P1_Podado declara 3 127 literales; listarlos uno a uno convierte el indice
    en otra copia del arbol. Un rango con su cardinalidad conserva la forma y
    deja el archivo en unos pocos KB.
    """
    salida, i = [], 0
    while i < len(nombres):
        m = re.match(r"^(.*?)(\d+)$", nombres[i])
        if not m:
            salida.append(nombres[i])
            i += 1
            continue
        prefijo, n0 = m.group(1), int(m.group(2))
        j = i + 1
        while j < len(nombres):
            m2 = re.match(r"^(.*?)(\d+)$", nombres[j])
            if not m2 or m2.group(1) != prefijo or int(m2.group(2)) != n0 + (j - i):
                break
            j += 1
        if j - i >= 3:
            salida.append(f"{prefijo}{n0}..{prefijo}{n0 + (j - i) - 1} ({j - i})")
        else:
            salida.extend(nombres[i:j])
        i = j
    return salida


def declaraciones(texto):
    """Declaraciones publicas, agrupadas por tipo y con familias colapsadas."""
    stack, por_tipo = [], {"structure": [], "def": [], "theorem": [], "inductive": [], "abbrev": []}
    for linea in texto.splitlines():
        s = linea.strip()
        m = NS_OPEN.match(s)
        if m:
            stack.append(m.group(1))
            continue
        m = NS_CLOSE.match(s)
        if m:
            if stack:
                stack.pop()
            continue
        m = DECL.match(s)
        if m:
            nombre = ".".join(stack + [m.group(2)]) if stack else m.group(2)
            por_tipo[m.group(1)].append(nombre)
    return {k: colapsar(v) for k, v in por_tipo.items() if v}


def modulo_de(ruta):
    rel = os.path.relpath(ruta, ROOT)[:-5]
    return rel.replace(os.sep, ".")


def unidades():
    salida = {}
    for ruta in fuentes():
        rel = os.path.relpath(ruta, ROOT)
        with open(ruta) as fh:
            texto = fh.read()
        lineas = texto.count("\n") + (0 if texto.endswith("\n") else 1)
        imports = re.findall(r"^import\s+(\S+)\s*$", texto, re.M)
        salida[rel] = {
            "bytes": os.path.getsize(ruta),
            "lineas": lineas,
            "sha256_16": sha256(ruta)[:16],
            "dependencias": imports,
            "declaraciones": declaraciones(texto),
        }
    return salida


def partir_axiomas(texto):
    """Una entrada por `#print axioms`, aunque Lean la envuelva en varias lineas."""
    entradas, actual = [], None
    for linea in texto.splitlines():
        s = linea.strip()
        if not s:
            continue
        if CABEZA.match(s):
            if actual is not None:
                entradas.append(" ".join(actual))
            actual = [s]
        elif actual is not None:
            actual.append(s)
    if actual is not None:
        entradas.append(" ".join(actual))
    return entradas


def axiomas():
    """Pide los axiomas a Lean: el indice no inventa fronteras de confianza."""
    consultas = [(f, t) for f, ts in AXIOMAS.items() for t in ts]
    if not consultas:
        return {}
    os.makedirs(PROBE_DIR, exist_ok=True)
    probe = os.path.join(PROBE_DIR, "probe.lean")
    with open(probe, "w") as fh:
        fh.write("import FormalizacionMonotile\n")
        for _, t in consultas:
            fh.write(f"#print axioms {t}\n")
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")
    r = subprocess.run(["lake", "env", "lean", os.path.relpath(probe, ROOT)],
                       cwd=ROOT, env=env, capture_output=True, text=True)
    if r.returncode != 0:
        sys.stderr.write(r.stdout + r.stderr)
        raise SystemExit("indice: el probe de axiomas no compilo")
    try:
        lineas = partir_axiomas(r.stdout)
    finally:
        try:
            os.remove(probe)
            os.rmdir(PROBE_DIR)
        except OSError:
            pass
    if len(lineas) != len(consultas):
        raise SystemExit(f"indice: esperaba {len(consultas)} salidas de axiomas, "
                         f"Lean imprimio {len(lineas)}")
    salida, i = {}, 0
    for archivo, nombre in consultas:
        linea = lineas[i]
        i += 1
        if f"'{nombre}'" not in linea:
            raise SystemExit(f"indice: desalineado en {nombre}: {linea}")
        salida.setdefault(archivo, []).append(linea)
    return salida


def construir():
    mods = unidades()
    axs = axiomas()
    for archivo, lineas in axs.items():
        if archivo in mods:
            mods[archivo]["axiomas"] = lineas
    for archivo in mods:
        mods[archivo].setdefault("axiomas", [])
    return {
        "leyenda": ("Indice determinista del arbol Lean. Antes de abrir un .lean, "
                    "leer este archivo y EVIDENCIA_ESTADO.json. Regenerar con "
                    "python3 scripts/indice_progresivo.py --emitir; comprobar con --verificar."),
        "modulos": mods,
    }


def diferencias(viejo, nuevo):
    out = []
    vm, nm = viejo.get("modulos", {}), nuevo.get("modulos", {})
    for k in sorted(set(vm) | set(nm)):
        if k not in vm:
            out.append(f"+ {k}")
            continue
        if k not in nm:
            out.append(f"- {k}")
            continue
        for campo in ("bytes", "lineas", "sha256_16", "dependencias", "declaraciones", "axiomas"):
            if vm[k].get(campo) != nm[k].get(campo):
                out.append(f"~ {k}: {campo}")
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--emitir", action="store_true")
    ap.add_argument("--verificar", action="store_true")
    a = ap.parse_args()
    if not (a.emitir or a.verificar):
        ap.error("usa --emitir o --verificar")
    nuevo = construir()
    if a.emitir:
        with open(DESTINO, "w") as fh:
            json.dump(nuevo, fh, separators=(",", ":"), ensure_ascii=False, sort_keys=True)
            fh.write("\n")
        print(f"indice: {len(nuevo['modulos'])} modulos, "
              f"{sum(len(m['axiomas']) for m in nuevo['modulos'].values())} teoremas con axiomas")
        return 0
    if not os.path.exists(DESTINO):
        print("indice: falta INDICE_PROGRESIVO.json")
        return 1
    with open(DESTINO) as fh:
        viejo = json.load(fh)
    ds = diferencias(viejo, nuevo)
    if ds:
        print("indice: MUTADO")
        for d in ds:
            print("  " + d)
        return 1
    print(f"indice: INTACTO ({len(nuevo['modulos'])} modulos)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
