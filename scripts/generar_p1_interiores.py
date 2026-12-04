#!/usr/bin/env python3
"""Genera `FormalizacionMonotile/Hat/P1_Interiores.lean` (H14).

  python3 -B scripts/generar_p1_interiores.py             # escribe el modulo
  python3 -B scripts/generar_p1_interiores.py --verificar # RC 0 si es el generado

Que certifica
-------------
El entero de enrollamiento (`HatP1.winding2Z12`) de las 77 fichas enteras de
`P1_Kernel`:

* `winding_tN`: el valor concreto, `+1` o `-1`, del testigo de cada ficha
  respecto de su propia frontera (77 valores; 67 positivas y 10 negativas, que
  son las copias reflejadas);
* `winding_self`: para toda ficha de `tilesL`, el entero es `+1` o `-1`;
* `winding_disjoint`: para todo par ordenado de fichas distintas (77 * 76 =
  5 852 pares), el entero es `0`.

Por que el parche entero y no el layout H13/H14
-----------------------------------------------
H13 reinserta la ficha 57 en `Q(sqrt3)^2`: su traslacion en `Z[zeta12]` tiene
`c != 0`, de modo que **no** es un punto de `2Z[zeta12]`. `winding2Z12` trabaja
sobre `Pt` entero, asi que el unico parche de 77 fichas que puede consumir es el
de `P1_Kernel` (H9/H10), que si vive en el reticulado entero. La separacion del
layout H13/H14 se certifica en `P1_Reparado`, en `Q(sqrt3)`, no aqui.

Que NO certifica
----------------
`winding2Z12 p l = 0` **no** significa «`p` esta fuera de `l`»: eso exige la
equivalencia enrollamiento/cruces (Jordan + simplicidad), que no se demuestra
aqui. Lo que se certifica es el valor exacto del entero. El parche entero de
`P1_Kernel` satisface el predicado debil `pairOK` (testigos fuera de la otra
ficha) y sus enteros son los de arriba, aunque el par `(55, 57)` tenga
interiores solapados: un solape no obliga al testigo a caer dentro.

Falsadores
----------
- Si `P1_Kernel.lean` no tiene 77 fichas de 13 vertices, aborta.
- Si algun valor propio no es `+1`/`-1`, o algun par da distinto de `0`, aborta.
- El encabezado cita el `sha256` de `P1_Kernel.lean`: si ese archivo cambia,
  `--verificar` falla hasta regenerar.
"""
import argparse
import hashlib
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KERNEL = os.path.join(ROOT, "FormalizacionMonotile", "Hat", "P1_Kernel.lean")
TARGET = os.path.join(ROOT, "FormalizacionMonotile", "Hat", "P1_Interiores.lean")
N = 77
VERTICES = 13
PARES = N * (N - 1)


# ---------------------------------------------------------------------------
# Datos: literales de `P1_Kernel` (la fuente de verdad del parche entero).
# ---------------------------------------------------------------------------
PATRON = re.compile(
    r"def t(\d+) : Tile := \{\n  verts := \[(.*?)\]\n  wit := "
    r"P \((-?\d+)\) \((-?\d+)\) \}", re.S)


def leer_kernel():
    with open(KERNEL, encoding="utf-8") as fh:
        src = fh.read()
    fichas = {}
    for m in PATRON.finditer(src):
        i = int(m.group(1))
        verts = [(int(a), int(b))
                 for a, b in re.findall(r"P \((-?\d+)\) \((-?\d+)\)", m.group(2))]
        wit = (int(m.group(3)), int(m.group(4)))
        fichas[i] = (verts, wit)
    return fichas


def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def wind_step(p, e):
    a, b = e
    if a[1] - p[1] <= 0:
        if b[1] - p[1] > 0 and cross(a, b, p) > 0:
            return 1
        return 0
    if b[1] - p[1] <= 0 and cross(a, b, p) < 0:
        return -1
    return 0


def winding(p, verts):
    return sum(wind_step(p, (verts[k], verts[(k + 1) % len(verts)]))
               for k in range(len(verts)))


def geometria():
    fichas = leer_kernel()
    assert set(fichas) == set(range(N)), sorted(set(fichas))
    for i in range(N):
        verts, _ = fichas[i]
        assert len(verts) == VERTICES, (i, len(verts))
        assert len(set(verts)) == len(verts), f"ficha {i}: vertice repetido"
    propios = {i: winding(fichas[i][1], fichas[i][0]) for i in range(N)}
    for i, v in propios.items():
        assert v in (1, -1), f"winding propio de {i} = {v}"
    ajenos = 0
    for i in range(N):
        for j in range(N):
            if i == j:
                continue
            v = winding(fichas[i][1], fichas[j][0])
            assert v == 0, f"winding de {i} respecto de {j} = {v}"
            ajenos += 1
    assert ajenos == PARES, ajenos
    return {
        "fichas": fichas,
        "propios": propios,
        "positivos": sum(1 for v in propios.values() if v == 1),
        "negativos": sum(1 for v in propios.values() if v == -1),
        "pares": ajenos,
        "sha256_kernel": hashlib.sha256(open(KERNEL, "rb").read()).hexdigest(),
    }


# ---------------------------------------------------------------------------
# Emision Lean.
# ---------------------------------------------------------------------------
PRELUDIO = '''import FormalizacionMonotile.Hat.P1_Kernel

/-! # P1_Interiores — el entero de enrollamiento de las 77 fichas

Generado por `scripts/generar_p1_interiores.py`; `--verificar` lo regenera y
compara. No editar a mano.

`P1_Kernel` decide con `inside` (un `Bool`): «el entero de cruces no es cero».
Aqui se expone el **entero** con `HatP1.winding2Z12` y se certifica ficha a ficha:
`+1` o `-1` para el testigo propio, `0` para el testigo de una ficha respecto de
cualquier otra (77 * 76 = 5 852 pares ordenados).

El parche es el de `P1_Kernel` (el unico de 77 fichas que vive en `2Z[zeta12]`;
el layout H13/H14 tiene la ficha 57 en `Q(sqrt3)^2` y se certifica en
`P1_Reparado`). `winding2Z12 p l = 0` **no** significa «`p` esta fuera de `l`»:
faltan Jordan y simplicidad. Lo certificado es el valor del entero, no esa
equivalencia. El parche satisface el predicado debil `pairOK` y puede tener
interiores solapados: un solape no obliga al testigo a caer dentro.

`sha256` de `P1_Kernel.lean` al generar: `__SHA_KERNEL__`.

Axiomas esperados: `[propext, Classical.choice, Quot.sound]`.
-/

namespace HatP1I

open HatP1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- `true` si el entero propio de `t` es `+1` o `-1`. -/
def selfRow (t : Tile) : Bool :=
  winding2Z12 t.wit t.verts == 1 || winding2Z12 t.wit t.verts == -1

/-- `true` si el testigo de `t` tiene entero `0` respecto de cada otra ficha. -/
def disjRow (t : Tile) : Bool :=
  tilesL.all (fun s => (s == t) || (winding2Z12 t.wit s.verts == 0))

/-- Pares ordenados de fichas distintas: `77 * 76`. -/
def paresOrdenados : Nat := tilesL.length * (tilesL.length - 1)
'''


def emitir(d):
    propios = d["propios"]
    L = [PRELUDIO.replace("__SHA_KERNEL__", d["sha256_kernel"])]
    L.append("-- valores propios: 77 decisiones pequenas, una por ficha")
    for i in range(N):
        L.append(f"theorem winding_t{i} : winding2Z12 t{i}.wit t{i}.verts = "
                 f"{propios[i]} := by decide")
    L.append("")
    L.append("/-- Cada fila: el testigo de `t` no enrolla alrededor de las otras 76. -/")
    for i in range(N):
        L.append(f"theorem disjRow_t{i} : disjRow t{i} = true := by decide")
    L.append("")
    L.append("/-- Las 77 filas propias, reducidas con los valores anteriores. -/")
    L.append("theorem selfRow_all : tilesL.all selfRow = true := by")
    L.append("  simp [tilesL, selfRow, "
             + ", ".join(f"winding_t{i}" for i in range(N)) + "]")
    L.append("")
    L.append("theorem disjRow_all : tilesL.all disjRow = true := by")
    L.append("  simp [tilesL, "
             + ", ".join(f"disjRow_t{i}" for i in range(N)) + "]")
    L.append("")
    L.append("/-- **Enrollamiento propio**: el testigo de cada ficha enrolle `+1` o")
    L.append("`-1` alrededor de su propia frontera; nunca `0` ni un entero mayor. -/")
    L.append("theorem winding_self :\n"
             "    ∀ t ∈ tilesL, winding2Z12 t.wit t.verts = 1 ∨ "
             "winding2Z12 t.wit t.verts = -1 := by\n"
             "  intro t ht\n"
             "  have h : selfRow t = true := (List.all_eq_true.mp selfRow_all) t ht\n"
             "  simpa [selfRow, Bool.or_eq_true, beq_iff_eq] using h")
    L.append("")
    L.append("/-- **Enrollamiento ajeno nulo**: para las 5 852 parejas ordenadas de")
    L.append("fichas distintas, el testigo de una no enrolla alrededor de la otra.")
    L.append("")
    L.append("Ojo: `0` es el valor del entero, no una prueba de que el punto este")
    L.append("fuera. La no-contencion se certifica con `pairOK`; la disjuncion estricta")
    L.append("de interiores necesita Jordan y no se afirma aqui. -/")
    L.append("theorem winding_disjoint :\n"
             "    ∀ t ∈ tilesL, ∀ s ∈ tilesL, t ≠ s → "
             "winding2Z12 t.wit s.verts = 0 := by\n"
             "  intro t ht s hs hne\n"
             "  have h1 : disjRow t = true := (List.all_eq_true.mp disjRow_all) t ht\n"
             "  have h2 : ((s == t) || (winding2Z12 t.wit s.verts == 0)) = true :=\n"
             "    (List.all_eq_true.mp h1) s hs\n"
             "  rcases (Bool.or_eq_true _ _).mp h2 with hst | h0\n"
             "  · exact absurd (beq_iff_eq.mp hst).symm hne\n"
             "  · exact beq_iff_eq.mp h0")
    L.append("")
    L.append("/-- El recuento que cubre `winding_disjoint`. -/")
    L.append("theorem paresOrdenados_eq : paresOrdenados = 5852 := by decide")
    L.append("")
    L.append("#print axioms HatP1I.winding_self")
    L.append("#print axioms HatP1I.winding_disjoint")
    L.append("#print axioms HatP1I.paresOrdenados_eq")
    L.append("")
    L.append("end HatP1I")
    return "\n".join(L) + "\n"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--verificar", action="store_true")
    a = ap.parse_args(argv)
    d = geometria()
    texto = emitir(d)
    if a.verificar:
        if not os.path.exists(TARGET):
            print("RC 1: falta P1_Interiores.lean")
            return 1
        with open(TARGET, encoding="utf-8") as fh:
            actual = fh.read()
        if actual != texto:
            print("RC 1: P1_Interiores.lean no es el que produce el generador")
            return 1
        print("RC 0")
        return 0
    with open(TARGET, "w", encoding="utf-8") as fh:
        fh.write(texto)
    print(f"fichas                 : {N}")
    print(f"vertices por ficha     : {VERTICES}")
    print(f"winding propio +1      : {d['positivos']}")
    print(f"winding propio -1      : {d['negativos']}")
    print(f"pares ordenados        : {d['pares']}")
    print(f"sha256 P1_Kernel.lean  : {d['sha256_kernel']}")
    print(f"lineas                 : {texto.count(chr(10))}")
    print(f"bytes                  : {len(texto.encode())}")
    print("escrito: FormalizacionMonotile/Hat/P1_Interiores.lean")
    return 0


if __name__ == "__main__":
    sys.exit(main())
