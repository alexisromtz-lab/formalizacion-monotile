#!/usr/bin/env python3
"""Frontera de axiomas del nucleo constructivo H92+.

Lee los `theorem` declarados del subconjunto H92+ en
`RECIBO_AUDITORIA_AXIOMAS.json`, pide sus axiomas con el mismo motor de
`scripts/auditar_axiomas.py` y escribe la tabla por modulo y el recibo JSON.
"""
from __future__ import annotations

import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))

import auditar_axiomas as auditor  # noqa: E402

NUCLEO = 92
RECIBO = os.path.join(ROOT, "RECIBO_AUDITORIA_AXIOMAS.json")
DESTINO_MD = os.path.join(ROOT, "docs", "FRONTERA_AXIOMAS_H92.md")
DESTINO_JSON = os.path.join(ROOT, "RECIBO_FRONTERA_AXIOMAS_H92.json")

CATEGORIAS = {
    (): "[]",
    ("propext",): "[propext]",
    ("propext", "Quot.sound"): "[propext, Quot.sound]",
}
ORDEN = {"propext": 0, "Quot.sound": 1, "Classical.choice": 2}


def hnumero(rel):
    m = re.search(r"H(\d+)", rel)
    return int(m.group(1)) if m else -1


def categoria(axs):
    t = tuple(sorted(axs, key=lambda a: ORDEN.get(a, 99)))
    return CATEGORIAS.get(t, "otros: [" + ", ".join(t) + "]")


def modulo_corto(rel):
    return os.path.basename(rel).removesuffix(".lean")


def main():
    with open(RECIBO, encoding="utf-8") as fh:
        recibo = json.load(fh)

    rels = sorted(
        (rel for rel in recibo["modulos"] if hnumero(rel) >= NUCLEO),
        key=lambda rel: (hnumero(rel), rel),
    )
    por_archivo = {}
    pedidos = []
    for rel in rels:
        nombres = auditor.teoremas(os.path.join(ROOT, rel))
        por_archivo[rel] = nombres
        pedidos.extend(nombres)

    respuesta = auditor.consultar(pedidos)
    filas = {}
    totales = {"teoremas": 0, "[]": 0, "[propext]": 0,
               "[propext, Quot.sound]": 0, "otros": 0, "sin_resolver": 0}
    for rel in rels:
        cuenta = {"teoremas": 0, "[]": 0, "[propext]": 0,
                  "[propext, Quot.sound]": 0, "otros": 0, "sin_resolver": 0}
        detalle = {}
        for nombre in por_archivo[rel]:
            cuenta["teoremas"] += 1
            axs = respuesta.get(nombre)
            if axs is None:
                cat = "sin_resolver"
            else:
                cat = categoria(axs)
            if cat.startswith("otros:"):
                cuenta["otros"] += 1
            else:
                cuenta[cat] += 1
            detalle[nombre] = axs if axs is not None else None
        filas[rel] = {"cuenta": cuenta, "axiomas": detalle}
        for clave, valor in cuenta.items():
            totales[clave] += valor

    sin_quot = []
    con_quot = []
    candidatos = []
    all_quot = []
    for rel, fila in filas.items():
        usa = any(axs and "Quot.sound" in axs for axs in fila["axiomas"].values())
        if usa:
            con_quot.append(rel)
            if fila["cuenta"]["[]"] or fila["cuenta"]["[propext]"]:
                candidatos.append(rel)
            else:
                all_quot.append(rel)
        else:
            sin_quot.append(rel)

    cabecera = [
        "| modulo | teoremas | `[]` | `[propext]` | `[propext, Quot.sound]` | otros | sin resolver |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    cuerpo = []
    for rel in rels:
        c = filas[rel]["cuenta"]
        cuerpo.append(
            f"| `{modulo_corto(rel)}` | {c['teoremas']} | {c['[]']} | "
            f"{c['[propext]']} | {c['[propext, Quot.sound]']} | "
            f"{c['otros']} | {c['sin_resolver']} |"
        )
    total = (
        f"| **total** | **{totales['teoremas']}** | **{totales['[]']}** | "
        f"**{totales['[propext]']}** | **{totales['[propext, Quot.sound]']}** | "
        f"**{totales['otros']}** | **{totales['sin_resolver']}** |"
    )

    lineas = [
        "# Frontera de axiomas del núcleo constructivo (`H92`+)",
        "",
        f"Commit auditado: `{auditor.commit_head()}`. "
        f"Fuente: `{os.path.relpath(RECIBO, ROOT)}` + `#print axioms` por teorema.",
        "",
        f"Módulos: **{len(rels)}**. Teoremas declarados: **{totales['teoremas']}**. "
        f"Constantes compiladas del núcleo: **1 267**.",
        "",
        *cabecera,
        *cuerpo,
        total,
        "",
        "## Lectura",
        "",
        f"- Módulos ya sin `Quot.sound`: **{len(sin_quot)}** "
        f"({', '.join(f'`{modulo_corto(r)}`' for r in sin_quot) or 'ninguno'}).",
        f"- Módulos con `Quot.sound`: **{len(con_quot)}** "
        f"({', '.join(f'`{modulo_corto(r)}`' for r in con_quot) or 'ninguno'}).",
        f"- Candidatos a eliminar `Quot.sound` (tienen teoremas `[]` o `[propext]` "
        f"además de teoremas con `Quot.sound`): **{len(candidatos)}** "
        f"({', '.join(f'`{modulo_corto(r)}`' for r in candidatos) or 'ninguno'}).",
        f"- Sin ningún teorema libre de `Quot.sound`: **{len(all_quot)}** "
        f"({', '.join(f'`{modulo_corto(r)}`' for r in all_quot) or 'ninguno'}).",
        "",
        "Un módulo de la lista de candidatos no queda libre de `Quot.sound` por "
        "editar la tabla: hay que re-probar los teoremas que lo usan. La tabla "
        "sólo localiza la frontera; no afirma una eliminación.",
        "",
    ]

    with open(DESTINO_MD, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lineas))

    recibo_json = {
        "commit": auditor.commit_head(),
        "nucleo": f"H{NUCLEO}+",
        "modulos": len(rels),
        "totales": totales,
        "sin_quot_sound": sin_quot,
        "con_quot_sound": con_quot,
        "candidatos_sin_quot_sound": candidatos,
        "detalle": filas,
    }
    with open(DESTINO_JSON, "w", encoding="utf-8") as fh:
        json.dump(recibo_json, fh, indent=1, sort_keys=True, ensure_ascii=False)
        fh.write("\n")

    print(f"frontera: {len(rels)} modulos, {totales['teoremas']} teoremas")
    print(f"  []={totales['[]']}  [propext]={totales['[propext]']}  "
          f"[propext, Quot.sound]={totales['[propext, Quot.sound]']}  "
          f"otros={totales['otros']}  sin_resolver={totales['sin_resolver']}")
    print(f"  sin Quot.sound: {len(sin_quot)}; con Quot.sound: {len(con_quot)}; "
          f"candidatos: {len(candidatos)}")
    print(f"  escrito: {os.path.relpath(DESTINO_MD, ROOT)}, "
          f"{os.path.relpath(DESTINO_JSON, ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
