#!/usr/bin/env python3
"""Auditoria completa de axiomas: no una lista curada, todos los teoremas.

  python3 scripts/auditar_axiomas.py            # escribe RECIBO_AUDITORIA_AXIOMAS.json
  python3 scripts/auditar_axiomas.py --stdout   # solo imprime el recibo

Por que existe
--------------
`INDICE_PROGRESIVO.json` pregunta los axiomas de una lista corta de teoremas
principales, elegida a mano en `scripts/indice_progresivo.py`. Eso basta para
decidir que archivo abrir, pero no para responder a la pregunta que un lector de
fuera hace de verdad: "¿que axiomas usa ESTE arbol entero?".

Este script es independiente del indice a proposito: enumera por su cuenta cada
`theorem` del arbol con su nombre cualificado, pide `#print axioms` a Lean en
lotes y resume el resultado en un recibo con conteos, no con las 25 000 lineas.
Dos metodos distintos que coinciden valen mas que uno que se cita a si mismo.

El techo declarado en el README (`[propext, Classical.choice, Quot.sound]`) se
comprueba de verdad aqui; cualquier axioma fuera de `PERMITIDOS` se nombra. La
lista de violaciones no se maquilla: si aparece `sorryAx` o
`native_decide.ax_1_1`, sale con nombre y apellidos.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DESTINO = os.path.join(ROOT, "RECIBO_AUDITORIA_AXIOMAS.json")
PROBE_DIR = os.path.join(ROOT, ".lake", "auditoria_axiomas")

# Techo declarado en README: ningun teorema debe salirse de aqui.
PERMITIDOS = ("propext", "Quot.sound", "Classical.choice")
# Axiomas que no estan fuera del techo pero se cuentan aparte y se avisan:
# `sorryAx` seria un fallo grave; `Classical.choice` esta permitido en el arbol
# historico, aunque el nucleo constructivo (H92 en adelante) no lo usa.
VIGILADOS = ("sorryAx", "Classical.choice")

# `section` no aporta prefijo al nombre, pero su `end` cierra un nivel: sin
# contarlo, un `end Seccion` descoloca la pila y las declaraciones siguientes
# se leen sin cualificar (`lefschetz_general` en vez de `H34.lefschetz_general`).
NS_OPEN = re.compile(r"^namespace\s+(\S+)\s*$")
SEC_OPEN = re.compile(r"^section(?:\s+(\S+))?\s*$")
NS_CLOSE = re.compile(r"^end(?:\s+(\S+))?\s*$")
DECL = re.compile(r"^theorem\s+([A-Za-z_][\w'.!?]*)")
# `(.*?)` y no `[^']+`: hay teoremas cuyo nombre acaba en prima
# (`eval_desplazamiento'`) y Lean imprime `'Nombre'' depends on axioms:`.
CABEZA = re.compile(r"^'(.*?)' (depends on axioms:|does not depend on any axioms)")


def fuentes():
    out = []
    for dp, _, fs in os.walk(os.path.join(ROOT, "FormalizacionMonotile")):
        out += [os.path.join(dp, f) for f in fs if f.endswith(".lean")]
    out.append(os.path.join(ROOT, "FormalizacionMonotile.lean"))
    return sorted(out)


def teoremas(ruta):
    """Nombres cualificados de los `theorem` del archivo, en orden de aparicion."""
    stack, out = [], []
    with open(ruta) as fh:
        for linea in fh:
            s = linea.strip()
            m = NS_OPEN.match(s)
            if m:
                stack.append(m.group(1))
                continue
            if SEC_OPEN.match(s):
                stack.append("")
                continue
            if NS_CLOSE.match(s):
                if stack:
                    stack.pop()
                continue
            m = DECL.match(s)
            if m:
                prefijo = [p for p in stack if p]
                out.append(".".join(prefijo + [m.group(1)]) if prefijo else m.group(1))
    return out


def partir(texto):
    """`#print axioms` -> {nombre: [axiomas]}. Lean parte las listas largas."""
    salida, actual, buf = {}, None, []
    for linea in texto.splitlines():
        s = linea.strip()
        if not s:
            continue
        m = CABEZA.match(s)
        if m:
            if actual is not None:
                salida[actual] = axiomas_de(" ".join(buf))
            actual, buf = m.group(1), [s]
        elif actual is not None:
            buf.append(s)
    if actual is not None:
        salida[actual] = axiomas_de(" ".join(buf))
    return salida


def axiomas_de(linea):
    m = re.search(r"\[(.*?)\]", linea)
    if m:
        return [a.strip() for a in m.group(1).split(",") if a.strip()]
    return []


def consultar(consultas, lote=5000):
    """Pide los axiomas a Lean por lotes; devuelve {nombre: [axiomas]}."""
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")
    os.makedirs(PROBE_DIR, exist_ok=True)
    salida = {}
    try:
        for i in range(0, len(consultas), lote):
            trozo = consultas[i:i + lote]
            probe = os.path.join(PROBE_DIR, f"probe_{i // lote}.lean")
            with open(probe, "w") as fh:
                fh.write("import FormalizacionMonotile\n")
                for nombre in trozo:
                    fh.write(f"#print axioms {nombre}\n")
            r = subprocess.run(["lake", "env", "lean", os.path.relpath(probe, ROOT)],
                               cwd=ROOT, env=env, capture_output=True, text=True)
            if r.returncode != 0:
                # Un nombre que ya no existe no debe tumbar la auditoria entera:
                # el lote baja a consultas sueltas y lo que no resuelva se informa.
                for nombre in trozo:
                    individual = os.path.join(PROBE_DIR, "probe_uno.lean")
                    with open(individual, "w") as fh:
                        fh.write(f"import FormalizacionMonotile\n#print axioms {nombre}\n")
                    r1 = subprocess.run(["lake", "env", "lean", os.path.relpath(individual, ROOT)],
                                        cwd=ROOT, env=env, capture_output=True, text=True)
                    if r1.returncode == 0:
                        salida.update(partir(r1.stdout))
                continue
            salida.update(partir(r.stdout))
    finally:
        for f in os.listdir(PROBE_DIR) if os.path.isdir(PROBE_DIR) else []:
            os.remove(os.path.join(PROBE_DIR, f))
        try:
            os.rmdir(PROBE_DIR)
        except OSError:
            pass
    return salida


def sha256(ruta):
    h = hashlib.sha256()
    with open(ruta, "rb") as fh:
        for b in iter(lambda: fh.read(65536), b""):
            h.update(b)
    return h.hexdigest()


def commit_head():
    r = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True)
    return r.stdout.strip() if r.returncode == 0 else "?"


def auditar():
    por_archivo, pedidos = {}, []
    for ruta in fuentes():
        rel = os.path.relpath(ruta, ROOT)
        nombres = teoremas(ruta)
        por_archivo[rel] = nombres
        pedidos += nombres
    respuesta = consultar(pedidos)

    modulos, violaciones, sin_resolver = {}, [], []
    total = resueltos = 0
    for rel, nombres in por_archivo.items():
        total += len(nombres)
        conjunto, cuenta, fuera = set(), 0, []
        for nombre in nombres:
            if nombre not in respuesta:
                sin_resolver.append(nombre)
                continue
            cuenta += 1
            resueltos += 1
            axs = respuesta[nombre]
            conjunto |= set(axs)
            if not set(axs) <= set(PERMITIDOS):
                fuera.append({"teorema": nombre, "axiomas": axs})
        violaciones += fuera
        modulos[rel] = {
            "teoremas": len(nombres),
            "resueltos": cuenta,
            "sha256": sha256(os.path.join(ROOT, rel)),
            "axiomas_maximo": sorted(conjunto),
            "fuera_de_techo": len(fuera),
            "limpio": not fuera,
        }

    return {
        "esquema": "auditoria-axiomas-v1",
        "arbol": os.path.basename(ROOT),
        "commit": commit_head(),
        "metodo": ("`#print axioms` sobre cada `theorem` declarado en el arbol, "
                   "enumerado por este script y no por la lista curada del indice"),
        "techo_declarado": list(PERMITIDOS),
        "totales": {
            "modulos": len(modulos),
            "teoremas_declarados": total,
            "teoremas_resueltos": resueltos,
            "sin_resolver": len(sin_resolver),
            "fuera_de_techo": len(violaciones),
            "modulos_limpios": sum(1 for m in modulos.values() if m["limpio"]),
        },
        "por_axioma": _por_axioma(respuesta),
        "modulos": modulos,
        "violaciones": violaciones,
        "sin_resolver": sin_resolver,
    }


def _por_axioma(respuesta):
    cuenta = {}
    for axs in respuesta.values():
        for a in axs:
            cuenta[a] = cuenta.get(a, 0) + 1
    return dict(sorted(cuenta.items()))


def resumen(recibo):
    t = recibo["totales"]
    lineas = [
        f"auditoria: {t['modulos']} modulos, {t['teoremas_declarados']} teoremas declarados, "
        f"{t['teoremas_resueltos']} resueltos",
        f"  fuera del techo {recibo['techo_declarado']}: {t['fuera_de_techo']}",
        f"  sin resolver: {t['sin_resolver']}",
        "  axiomas vistos: " + (", ".join(f"{k}={v}" for k, v in recibo["por_axioma"].items())
                               or "ninguno"),
    ]
    for ax in VIGILADOS:
        if ax in recibo["por_axioma"]:
            lineas.append(f"  AVISO: {ax} aparece en {recibo['por_axioma'][ax]} teoremas")
    return "\n".join(lineas)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--stdout", action="store_true", help="imprime el recibo en vez de escribirlo")
    a = ap.parse_args()
    recibo = auditar()
    texto = json.dumps(recibo, indent=1, sort_keys=True, ensure_ascii=False) + "\n"
    if a.stdout:
        sys.stdout.write(texto)
    else:
        with open(DESTINO, "w", encoding="utf-8") as fh:
            fh.write(texto)
        print(resumen(recibo))
        print(f"recibo: {os.path.relpath(DESTINO, ROOT)}")
    return 0 if recibo["totales"]["fuera_de_techo"] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
