#!/usr/bin/env python3
"""Genera `FormalizacionMonotile/Hat/P1_H14_Edge.lean` (H15_1).

  python3 -B scripts/generar_p1_h14_edge.py             # escribe el modulo
  python3 -B scripts/generar_p1_h14_edge.py --verificar # RC 0 si es el generado

Que certifica
-------------
El layout H14 de 77 fichas (`LAYOUT_H14_77_Z12.json`) decodificado a `Pt`
entero con escala 26. Sus fichas 0..56 y 58..76 coinciden vertice a vertice
con las de `P1_Kernel`; la ficha 57 es la imagen congruente de `t57` por la
reflexion `(x, y) -> (x, -y)` y la traslacion `(156, -572)` (el "encaje de
arista" de H14), con testigo `(1704, -272)`.

* `winding_t{i}` / `winding_u57`: los 77 enteros propios, todos `+1` o `-1`.
* `disjRow_*` + `winding_disjoint_H14`: las 5 852 parejas ordenadas ajenas dan
  entero `0`.
* `exacto_i_j` (alias de `P1_Exacto` para las 5 700 parejas sin la ficha 57),
  `h14exacto_*_57` / `h14exacto_57_*` (152 parejas nuevas por `decide`) y
  `separacion_H14`: `pairOK_exacto` es `true` en las 5 852 parejas ordenadas.
* `arista_57_62_k`: las 4 aristas que la ficha 57 comparte con `t62`
  (incidencia exacta, misma orientacion, interiores opuestos: el encaje).

Falsadores
----------
- Si el layout no tiene 77 fichas de 13 vertices, o alguna ficha distinta de
  la 57 no coincide con `P1_Kernel`, aborta.
- Si alguna pareja no pasa `pairOK_exacto`, o hay un solape colineal
  concordante, aborta.
- Si la ficha 57 no comparte exactamente 4 aristas con `t62`, aborta.
- El encabezado cita los `sha256` de `P1_Kernel.lean` y
  `LAYOUT_H14_77_Z12.json`: si cambian, `--verificar` falla hasta regenerar.

Sin `sorry`, sin `native_decide`, sin axiomas nuevos.
"""
import argparse
import hashlib
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import generar_p1_exacto as E  # noqa: E402

KERNEL = os.path.join(ROOT, "FormalizacionMonotile", "Hat", "P1_Kernel.lean")
LAYOUT = os.path.join(ROOT, "LAYOUT_H14_77_Z12.json")
TARGET = os.path.join(ROOT, "FormalizacionMonotile", "Hat", "P1_H14_Edge.lean")

N = 77
VERTICES = 13
PARES = N * (N - 1)
NUEVA = 57
ESCALA = 26
# Congruencia de la ficha 57: reflexion horizontal + traslacion.
TRASLACION = (156, -572)
WITNESS = (1704, -272)
# Aristas de `u57` compartidas con `t62` (indices de arista de `u57`).
ARISTAS_62 = [0, 10, 11, 12]


# --------------------------------------------------------------------------- datos
def decodificar(p):
    a, b, c, d = p
    return (ESCALA * (2 * a + c), ESCALA * c)


def leer_kernel():
    src = open(KERNEL, encoding="utf-8").read()
    patron = re.compile(
        r"def t(\d+) : Tile := \{\n  verts := \[(.*?)\]\n  wit := "
        r"P \((-?\d+)\) \((-?\d+)\) \}", re.S)
    fichas = {}
    for m in patron.finditer(src):
        i = int(m.group(1))
        verts = [(int(a), int(b))
                 for a, b in re.findall(r"P \((-?\d+)\) \((-?\d+)\)", m.group(2))]
        fichas[i] = (verts, (int(m.group(3)), int(m.group(4))))
    return fichas


def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def sgn(x):
    return (x > 0) - (x < 0)


def proper_cross(a, b, c, d):
    s1, s2 = sgn(cross(a, b, c)), sgn(cross(a, b, d))
    s3, s4 = sgn(cross(c, d, a)), sgn(cross(c, d, b))
    return s1 * s2 < 0 and s3 * s4 < 0


def wind_step(p, a, b):
    if a[1] - p[1] <= 0:
        return 1 if (b[1] - p[1] > 0 and cross(a, b, p) > 0) else 0
    return -1 if (b[1] - p[1] <= 0 and cross(a, b, p) < 0) else 0


def winding(p, verts):
    return sum(wind_step(p, verts[k], verts[(k + 1) % len(verts)])
               for k in range(len(verts)))


def inside(p, verts):
    return winding(p, verts) != 0


def edges(poly):
    return [(poly[k], poly[(k + 1) % len(poly)]) for k in range(len(poly))]


def bbox(poly):
    xs = [p[0] for p in poly]
    ys = [p[1] for p in poly]
    return (min(xs), max(xs), min(ys), max(ys))


def box_disj(A, B):
    return A[1] < B[0] or B[1] < A[0] or A[3] < B[2] or B[3] < A[2]


def col_overlap(poly, qoly, oa, ob):
    return any(E.col_overlap(a, b, c, d, oa, ob)
               for a, b in edges(poly) for c, d in edges(qoly))


def geometria():
    layout = json.load(open(LAYOUT, encoding="utf-8"))
    polys = [[decodificar(p) for p in f] for f in layout["poligonos"]]
    assert len(polys) == N, len(polys)
    for i, f in enumerate(polys):
        assert len(f) == VERTICES, (i, len(f))
    kernel = leer_kernel()
    assert set(kernel) == set(range(N)), sorted(set(kernel))
    for i in range(N):
        if i == NUEVA:
            continue
        assert polys[i] == kernel[i][0], f"ficha {i} distinta de P1_Kernel"
    # La ficha 57 es la imagen congruente de t57 por reflexion + traslacion.
    tx, ty = TRASLACION
    imagen = [(x + tx, -y + ty) for x, y in kernel[NUEVA][0]]
    assert imagen == polys[NUEVA], polys[NUEVA]
    wit57 = (WITNESS[0], WITNESS[1])

    wit = {i: (wit57 if i == NUEVA else kernel[i][1]) for i in range(N)}

    propios = {i: winding(wit[i], polys[i]) for i in range(N)}
    for i, v in propios.items():
        assert v in (1, -1), f"winding propio de {i} = {v}"

    signos = [1 if E.area2(p) > 0 else -1 for p in polys]
    solapadas, colineales = [], []
    for i in range(N):
        for j in range(N):
            if i == j:
                continue
            A, B = bbox(polys[i]), bbox(polys[j])
            if not box_disj(A, B):
                solapadas.append((i, j))
            if any(proper_cross(a, b, c, d)
                   for a, b in edges(polys[i]) for c, d in edges(polys[j])):
                raise SystemExit(f"RC 1: cruce propio en ({i}, {j})")
            if inside(wit[j], polys[i]) or inside(wit[i], polys[j]):
                raise SystemExit(f"RC 1: testigo dentro en ({i}, {j})")
            if col_overlap(polys[i], polys[j], signos[i], signos[j]):
                colineales.append((i, j))
    assert not colineales, colineales
    ajenos = sum(1 for i in range(N) for j in range(N)
                 if i != j and winding(wit[i], polys[j]) == 0)
    assert ajenos == PARES, ajenos

    # Incidencia exacta de aristas entre la ficha 57 y t62.
    e57, e62 = edges(polys[NUEVA]), edges(polys[62])
    compartidas = []
    for a, (p, q) in enumerate(e57):
        for b, (r, s) in enumerate(e62):
            if (p, q) == (r, s) or (p, q) == (s, r):
                compartidas.append((a, b, (p, q), (r, s), (p, q) == (r, s)))
    assert [c[0] for c in compartidas] == ARISTAS_62, compartidas
    assert all(c[4] for c in compartidas), "orientaciones distintas"

    return {
        "polys": polys,
        "wit": wit,
        "propios": propios,
        "solapadas": solapadas,
        "compartidas": compartidas,
        "positivos": sum(1 for v in propios.values() if v == 1),
        "negativos": sum(1 for v in propios.values() if v == -1),
        "pares": ajenos,
        "sha_kernel": hashlib.sha256(open(KERNEL, "rb").read()).hexdigest(),
        "sha_layout": hashlib.sha256(open(LAYOUT, "rb").read()).hexdigest(),
    }


# --------------------------------------------------------------------------- Lean
PRELUDIO = '''import FormalizacionMonotile.Hat.P1_Exacto
import FormalizacionMonotile.Hat.P1_Interiores

/-! # P1_H14_Edge — el layout H14 de 77 fichas sobre `Pt` entero

Generado por `scripts/generar_p1_h14_edge.py`; `--verificar` lo regenera y
compara. No editar a mano.

El layout `LAYOUT_H14_77_Z12.json` decodificado a `Pt` con escala 26 tiene 77
fichas de 13 vertices: las 76 fichas que no son la 57 coinciden con
`P1_Kernel`; la ficha 57 es su imagen por la reflexion `(x, y) -> (x, -y)` y
la traslacion `(156, -572)`, el encaje de arista de H14. Su testigo es
`(1704, -272)`.

Se certifica, con aritmetica entera pura:

* `winding_self_H14`: el testigo de cada ficha enrolle `+1` o `-1`;
* `winding_disjoint_H14`: las 5 852 parejas ordenadas ajenas dan `0`;
* `separacion_H14`: `pairOK_exacto` es `true` en las 5 852 parejas ordenadas
  (alias de `P1_Exacto` para las 5 700 sin la ficha 57; 152 `decide` nuevos);
* `arista_57_62_k`: las 4 aristas que la ficha 57 comparte con `t62`.

`winding2Z12 p l = 0` no significa «`p` esta fuera de `l`»: faltan Jordan y
simplicidad. Lo certificado es el valor del entero. La no-contencion y la
clausula colineal se certifican con `pairOK_exacto`.

`sha256` de `P1_Kernel.lean`: `__SHA_KERNEL__`.
`sha256` de `LAYOUT_H14_77_Z12.json`: `__SHA_LAYOUT__`.

Axiomas esperados: `[propext, Classical.choice, Quot.sound]`.
-/

namespace HatP1H14

open HatP1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- Vertices de la ficha 57 del layout H14 (escala 26). -/
def vertsU57 : List Pt := __VERTS57__

/-- La ficha 57 del layout H14. -/
def u57 : Tile := { verts := vertsU57, wit := P (__WX__) (__WY__) }

/-- Las 77 fichas del layout H14 como `Tile`. -/
def tilesH14 : List Tile := [__TILES__]

/-- `true` si el entero propio de `t` es `+1` o `-1`. -/
def selfRow (t : Tile) : Bool :=
  winding2Z12 t.wit t.verts == 1 || winding2Z12 t.wit t.verts == -1

/-- `true` si el testigo de `t` tiene entero `0` respecto de cada otra ficha. -/
def disjRow (t : Tile) : Bool :=
  tilesH14.all (fun s => (s == t) || (winding2Z12 t.wit s.verts == 0))

/-- `true` si `pairOK_exacto` vale para `t` y cada otra ficha. -/
def exactoRow (t : Tile) : Bool :=
  tilesH14.all (fun s => (s == t) || pairOK_exacto t s)

/-- Pares ordenados de fichas distintas: `77 * 76`. -/
def paresOrdenados : Nat := tilesH14.length * (tilesH14.length - 1)
'''


def punto(p):
    return f"P ({p[0]}) ({p[1]})"


def emitir(d):
    polys, wit = d["polys"], d["wit"]
    propios = d["propios"]
    L = [PRELUDIO
         .replace("__SHA_KERNEL__", d["sha_kernel"])
         .replace("__SHA_LAYOUT__", d["sha_layout"])
         .replace("__VERTS57__", "\n    [" + ",\n     ".join(
             punto(p) for p in polys[NUEVA]) + "]")
         .replace("__WX__", str(wit[NUEVA][0]))
         .replace("__WY__", str(wit[NUEVA][1]))
         .replace("__TILES__", ", ".join(
             ("u57" if i == NUEVA else f"t{i}") for i in range(N)))]

    L.append("-- 77 valores propios: 76 citados de P1_Interiores, 1 nuevo\n")
    for i in range(N):
        if i == NUEVA:
            L.append(f"theorem winding_u57 : winding2Z12 u57.wit u57.verts = "
                     f"{propios[i]} := by decide")
        else:
            L.append(f"theorem winding_t{i} : winding2Z12 t{i}.wit t{i}.verts = "
                     f"{propios[i]} := HatP1I.winding_t{i}")

    L.append("")
    L.append("/-- Las 77 filas propias. -/")
    L.append("theorem selfRow_all : tilesH14.all selfRow = true := by")
    L.append("  simp [tilesH14, selfRow, "
             + ", ".join((f"winding_u57" if i == NUEVA else f"winding_t{i}")
                         for i in range(N)) + "]")
    L.append("")
    L.append("/-- **Enrollamiento propio**: `+1` o `-1` para cada ficha. -/")
    L.append("theorem winding_self_H14 :\n"
             "    ∀ t ∈ tilesH14, winding2Z12 t.wit t.verts = 1 ∨ "
             "winding2Z12 t.wit t.verts = -1 := by\n"
             "  intro t ht\n"
             "  have h : selfRow t = true := (List.all_eq_true.mp selfRow_all) t ht\n"
             "  simpa [selfRow, Bool.or_eq_true, beq_iff_eq] using h")
    L.append("")

    L.append("-- 77 filas ajenas: el testigo de cada ficha no enrolle a las otras 76\n")
    for i in range(N):
        nombre = "u57" if i == NUEVA else f"t{i}"
        L.append(f"theorem disjRow_{nombre} : disjRow {nombre} = true := by decide")
    L.append("")
    L.append("theorem disjRow_all : tilesH14.all disjRow = true := by")
    L.append("  simp [tilesH14, "
             + ", ".join((f"disjRow_u57" if i == NUEVA else f"disjRow_t{i}")
                         for i in range(N)) + "]")
    L.append("")
    L.append("/-- **Enrollamiento ajeno nulo**: las 5 852 parejas ordenadas. -/")
    L.append("theorem winding_disjoint_H14 :\n"
             "    ∀ t ∈ tilesH14, ∀ s ∈ tilesH14, t ≠ s → "
             "winding2Z12 t.wit s.verts = 0 := by\n"
             "  intro t ht s hs hne\n"
             "  have h1 : disjRow t = true := (List.all_eq_true.mp disjRow_all) t ht\n"
             "  have h2 : ((s == t) || (winding2Z12 t.wit s.verts == 0)) = true :=\n"
             "    (List.all_eq_true.mp h1) s hs\n"
             "  rcases (Bool.or_eq_true _ _).mp h2 with hst | h0\n"
             "  · exact absurd (beq_iff_eq.mp hst).symm hne\n"
             "  · exact beq_iff_eq.mp h0")
    L.append("")
    L.append("theorem paresOrdenados_eq : paresOrdenados = 5852 := by decide")
    L.append("")

    L.append("-- 5 700 parejas sin la ficha 57: alias de P1_Exacto\n")
    for i in range(N):
        if i == NUEVA:
            continue
        for j in range(N):
            if j == NUEVA or i == j:
                continue
            L.append(f"theorem exacto_{i}_{j} : pairOK_exacto t{i} t{j} = true :=\n"
                     f"  HatP1.exacto_{i}_{j}")
    L.append("")

    L.append("-- 152 parejas nuevas con la ficha 57\n")
    for j in range(N):
        if j == NUEVA:
            continue
        L.append(f"theorem h14exacto_57_{j} : pairOK_exacto u57 t{j} = true := by decide")
        L.append(f"theorem h14exacto_{j}_57 : pairOK_exacto t{j} u57 = true := by decide")
    L.append("")

    L.append("-- las 77 filas de separacion exacta, por reescritura\n")
    for i in range(N):
        nombre = "u57" if i == NUEVA else f"t{i}"
        hechos = []
        for j in range(N):
            if i == j:
                continue
            hechos.append(f"h14exacto_{i}_{j}" if j == NUEVA else
                          (f"h14exacto_57_{j}" if i == NUEVA else f"exacto_{i}_{j}"))
        L.append(f"theorem exactoRow_{nombre} : exactoRow {nombre} = true := by")
        L.append("  simp [tilesH14, exactoRow, " + ", ".join(hechos) + "]")
    L.append("")
    L.append("theorem exactoRow_all : tilesH14.all exactoRow = true := by")
    L.append("  simp [tilesH14, "
             + ", ".join((f"exactoRow_u57" if i == NUEVA else f"exactoRow_t{i}")
                         for i in range(N)) + "]")
    L.append("")
    L.append("/-- **Separacion exacta**: las 5 852 parejas ordenadas. -/")
    L.append("theorem separacion_H14 :\n"
             "    ∀ t ∈ tilesH14, ∀ s ∈ tilesH14, t ≠ s → "
             "pairOK_exacto t s = true := by\n"
             "  intro t ht s hs hne\n"
             "  have h1 : exactoRow t = true := (List.all_eq_true.mp exactoRow_all) t ht\n"
             "  have h2 : ((s == t) || pairOK_exacto t s) = true :=\n"
             "    (List.all_eq_true.mp h1) s hs\n"
             "  rcases (Bool.or_eq_true _ _).mp h2 with hst | h0\n"
             "  · exact absurd (beq_iff_eq.mp hst).symm hne\n"
             "  · exact h0")
    L.append("")

    L.append("/-- Las 4 aristas que la ficha 57 comparte con `t62` (misma\n"
             "orientacion: los interiores quedan a lados opuestos). -/")
    for k, (a, b, (p, q), (r, s), misma) in enumerate(d["compartidas"]):
        assert misma and (p, q) == (r, s)
        L.append(f"theorem arista_57_62_{k} :\n"
                 f"    ({punto(p)}, {punto(q)}) ∈ edgesOf u57.verts ∧\n"
                 f"    ({punto(p)}, {punto(q)}) ∈ edgesOf t62.verts := by decide")
    L.append("")
    L.append("theorem aristas_57_62_cuatro :\n"
             "    ((edgesOf u57.verts).filter (fun e => e ∈ edgesOf t62.verts)).length = 4 :=\n"
             "  by decide")
    L.append("")
    for nombre in ("winding_self_H14", "winding_disjoint_H14", "separacion_H14",
                   "aristas_57_62_cuatro"):
        L.append(f"#print axioms HatP1H14.{nombre}")
    L.append("")
    L.append("end HatP1H14")
    return "\n".join(L) + "\n"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--verificar", action="store_true")
    a = ap.parse_args(argv)
    d = geometria()
    texto = emitir(d)
    if a.verificar:
        if not os.path.exists(TARGET):
            print("RC 1: falta P1_H14_Edge.lean")
            return 1
        actual = open(TARGET, encoding="utf-8").read()
        if actual != texto:
            print("RC 1: P1_H14_Edge.lean no es el que produce el generador")
            return 1
        print("RC 0")
        return 0
    with open(TARGET, "w", encoding="utf-8") as fh:
        fh.write(texto)
    print(f"fichas                 : {N}")
    print(f"winding propio +1      : {d['positivos']}")
    print(f"winding propio -1      : {d['negativos']}")
    print(f"pares ordenados        : {d['pares']}")
    print(f"pares con caja solapada: {len(d['solapadas'])}")
    print(f"aristas 57-62          : {len(d['compartidas'])}")
    print(f"sha256 P1_Kernel.lean  : {d['sha_kernel']}")
    print(f"sha256 LAYOUT_H14      : {d['sha_layout']}")
    print(f"bytes                  : {len(texto.encode())}")
    print("escrito: FormalizacionMonotile/Hat/P1_H14_Edge.lean")
    return 0


if __name__ == "__main__":
    sys.exit(main())
