#!/usr/bin/env python3
"""Auditoria completa de axiomas: no una lista curada, todas las constantes.

  python3 scripts/auditar_axiomas.py            # escribe RECIBO_AUDITORIA_AXIOMAS.json
  python3 scripts/auditar_axiomas.py --stdout   # solo imprime el recibo

Por que existe
--------------
`INDICE_PROGRESIVO.json` pregunta los axiomas de una lista corta de teoremas
principales, elegida a mano en `scripts/indice_progresivo.py`. Eso basta para
decidir que archivo abrir, pero no para responder a la pregunta que un lector de
fuera hace de verdad: "¿que axiomas usa ESTE arbol entero?".

Este script es independiente del indice a proposito y hace DOS pasadas:

1. **Textual.** Enumera cada `theorem` del arbol con su nombre cualificado, pide
   `#print axioms` a Lean en lotes y resume el resultado en un recibo con
   conteos, no con las 30 000 lineas. Es la pasada que se puede ejecutar sin
   `.olean` frescos, y la que fija el numero de teoremas que cita el README.
2. **Entorno compilado.** Pregunta al propio Lean, via `env.constants`, que
   constantes existen de verdad en los `.olean` y a que modulo pertenece cada
   una: cubre `lemma`, `instance` y las declaraciones que generan las tacticas y
   los `def` (los auxiliares `._f`, `._proof_1`, `match_1`), que un regex sobre
   el texto no ve. Los axiomas los calcula `Lean.collectAxioms`, el mismo
   colector que usa `#print axioms`, asi que las constantes privadas
   (`_private...`, que `#print` no sabe parsear) entran tambien. Requiere
   `lake build` previo; si el entorno no carga, la pasada falla con el motivo en
   vez de devolver un cero comodo, y si la sonda no devuelve tantas filas como
   constantes declara, tambien.

Dos metodos distintos que coinciden valen mas que uno que se cita a si mismo.
Cuando discrepan, el recibo publica la discrepancia: no se elige el numero
bonito.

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
# Cadena H del nombre del modulo (`...ClaseUnoModCuatroH115` -> 115).
# El sufijo opcional (`H123b`) cubre los modulos de refuerzo: sin el, un
# cierre constructivo como `TercerCasoCompletoH123b` quedaba fuera del nucleo.
MODULO_H = re.compile(r"H(\d+)[a-z]?$")
NUCLEO = 92

# Sonda de entorno: el unico juez de que existe compilado y de donde viene.
# `getModuleIdxFor?` da el indice en `header.moduleNames`, no una conjetura por
# prefijo del nombre: un `_private` o un `_f` heredan el modulo de su fuente.
# Los axiomas los da `Lean.collectAxioms` (el colector de `#print axioms`) en vez
# de `#print axioms X`: ese comando no sabe parsear `_private.Nombre.0.foo` y
# tumbaba el lote entero. La ultima linea cierra la cuenta: si no cuadra con las
# filas leidas, el script falla en vez de auditar un subconjunto en silencio.
SONDA = '''import FormalizacionMonotile
import Lean.Elab.Command
open Lean
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut n := 0
  for (c, info) in env.constants.toList do
    let m := match env.getModuleIdxFor? c with
      | some i => mods[i]!.toString
      | none => "?"
    if m.startsWith "FormalizacionMonotile" then
      let k := match info with
        | .axiomInfo _ => "axiom"
        | .defnInfo _ => "def"
        | .thmInfo _ => "thm"
        | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quot"
        | .inductInfo _ => "induct"
        | .ctorInfo _ => "ctor"
        | .recInfo _ => "rec"
      let axs ← Lean.collectAxioms c
      n := n + 1
      IO.println s!"{m}\\t{k}\\t{c}\\t{",".intercalate (axs.toList.map toString)}"
  IO.println s!"TOTAL\\t{n}"
'''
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


def _entorno_path():
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")
    return env


def constantes():
    """``[(modulo, clase, nombre, [axiomas])]`` de todo lo compilado del arbol.

    La fuente es el `.olean`, no el `.lean`: si el arbol no compila, esto falla
    con el error de Lean en la mano, que es lo que debe hacer.
    """
    os.makedirs(PROBE_DIR, exist_ok=True)
    sonda = os.path.join(PROBE_DIR, "entorno.lean")
    with open(sonda, "w", encoding="utf-8") as fh:
        fh.write(SONDA)
    try:
        r = subprocess.run(["lake", "env", "lean", os.path.relpath(sonda, ROOT)],
                           cwd=ROOT, env=_entorno_path(), capture_output=True, text=True)
    finally:
        os.remove(sonda)
    if r.returncode != 0:
        raise SystemExit("auditoria: el entorno no carga (¿`lake build`?)\n" + r.stdout[-4000:])
    filas, total = [], None
    for linea in r.stdout.splitlines():
        partes = linea.rstrip("\n").split("\t")
        if partes[0] == "TOTAL":
            total = int(partes[1])
        elif len(partes) == 4:
            filas.append((partes[0], partes[1], partes[2],
                          [a for a in partes[3].split(",") if a]))
    if total != len(filas):
        raise SystemExit(f"auditoria: la sonda declaro {total} constantes y se leyeron "
                         f"{len(filas)}; el recibo no se escribe a medias")
    return filas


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
                # Un nombre que ya no existe —o que `#print` no sabe parsear— no
                # debe tumbar la auditoria entera: el lote se biseca.
                salida.update(_bisecar(trozo, env))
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


def _bisecar(nombres, env):
    """Axiomas de un lote que falla, partiendo por la mitad hasta aislar.

    Antes esto bajaba a consultas sueltas: con 5 000 nombres y uno solo que Lean
    no parsea son 5 000 procesos de ~2 s. Bisecar cuesta `log2(n)` por culpable
    y produce el mismo recibo.
    """
    probe = os.path.join(PROBE_DIR, "probe_bisecta.lean")
    with open(probe, "w", encoding="utf-8") as fh:
        fh.write("import FormalizacionMonotile\n")
        for nombre in nombres:
            fh.write(f"#print axioms {nombre}\n")
    r = subprocess.run(["lake", "env", "lean", os.path.relpath(probe, ROOT)],
                       cwd=ROOT, env=env, capture_output=True, text=True)
    if r.returncode == 0:
        return partir(r.stdout)
    if len(nombres) == 1:
        return {}
    mitad = len(nombres) // 2
    salida = _bisecar(nombres[:mitad], env)
    salida.update(_bisecar(nombres[mitad:], env))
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
        "entorno_compilado": entorno(),
    }


def entorno():
    """Segunda pasada: axiomas de cada constante que existe compilada."""
    cons = constantes()
    sin_resolver = []

    modulos, violaciones = {}, []
    por_clase = {}
    nucleo = {"desde": f"H{NUCLEO}", "modulos": 0, "constantes": 0,
              "con_classical_choice": 0, "fuera_de_techo": 0}
    for modulo, clase, nombre, axs in cons:
        info = modulos.setdefault(modulo, {
            "constantes": 0, "por_clase": {}, "resueltas": 0,
            "axiomas_maximo": [], "con_classical_choice": 0,
            "fuera_de_techo": 0, "limpio": True,
        })
        info["constantes"] += 1
        info["por_clase"][clase] = info["por_clase"].get(clase, 0) + 1
        g = por_clase.setdefault(clase, {"constantes": 0, "fuera_de_techo": 0,
                                         "con_classical_choice": 0})
        g["constantes"] += 1
        info["resueltas"] += 1
        info["axiomas_maximo"] = sorted(set(info["axiomas_maximo"]) | set(axs))
        if "Classical.choice" in axs:
            info["con_classical_choice"] += 1
            g["con_classical_choice"] += 1
        if not set(axs) <= set(PERMITIDOS):
            violaciones.append({"constante": nombre, "modulo": modulo,
                                "clase": clase, "axiomas": axs})
            info["fuera_de_techo"] += 1
            info["limpio"] = False
            g["fuera_de_techo"] += 1

    for modulo, info in modulos.items():
        m = MODULO_H.search(modulo.rsplit(".", 1)[-1])
        if m and int(m.group(1)) >= NUCLEO:
            nucleo["modulos"] += 1
            nucleo["constantes"] += info["constantes"]
            nucleo["con_classical_choice"] += info["con_classical_choice"]
            nucleo["fuera_de_techo"] += info["fuera_de_techo"]

    total = len(cons)
    return {
        "metodo": ("`env.constants` del entorno compilado: cada constante con el modulo que "
                   "Lean le asigna (`header.moduleNames`) y axiomas via `Lean.collectAxioms`"),
        "requiere": "lake build previo; la sonda falla con el error de Lean si no carga",
        "totales": {
            "modulos": len(modulos),
            "constantes": total,
            "constantes_resueltas": total - len(sin_resolver),
            "sin_resolver": len(sin_resolver),
            "fuera_de_techo": len(violaciones),
            "modulos_limpios": sum(1 for m in modulos.values() if m["limpio"]),
            "con_classical_choice": sum(1 for _, _, _, axs in cons if "Classical.choice" in axs),
        },
        "por_clase": dict(sorted(por_clase.items())),
        "por_axioma": _por_axioma({nombre: axs for _, _, nombre, axs in cons}),
        "nucleo_constructivo": nucleo,
        "modulos": dict(sorted(modulos.items())),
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
    e = recibo.get("entorno_compilado")
    if e:
        et = e["totales"]
        lineas += [
            f"entorno compilado: {et['constantes']} constantes en {et['modulos']} modulos, "
            f"{et['constantes_resueltas']} con respuesta",
            "  por clase: " + ", ".join(f"{k}={v['constantes']}"
                                        for k, v in e["por_clase"].items()),
            f"  fuera del techo: {et['fuera_de_techo']}  sin resolver: {et['sin_resolver']}",
        ]
        n = e["nucleo_constructivo"]
        lineas.append(f"  nucleo {n['desde']}+: {n['modulos']} modulos, {n['constantes']} "
                      f"constantes, {n['con_classical_choice']} con Classical.choice")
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
    limpio = recibo["totales"]["fuera_de_techo"] == 0
    e = recibo["entorno_compilado"]["totales"]
    return 0 if limpio and e["fuera_de_techo"] == 0 and e["sin_resolver"] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
