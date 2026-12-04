#!/usr/bin/env python3
"""Genera `FormalizacionMonotile/Hat/P1_Exacto.lean`: el parche certificado por
la clausula exacta de solape colineal.

  python3 scripts/generar_p1_exacto.py             # escribe el modulo
  python3 scripts/generar_p1_exacto.py --verificar  # RC 0 si el archivo es el generado

Que anade
---------
`pairOK` solo mira cruces propios y dos testigos `inside`; no ve dos aristas
colineales del mismo sentido que comparten un tramo. El oraculo de H10
(`scripts/testigos_h10_exacto.py`) encontro un unico par del parche de 77 fichas
donde esa clausula importa: `(55, 57)`, con la arista `A2` de `t55` conteniendo
a `B11` de `t57`.

Este modulo define, sin Mathlib:

    colOverlapTile t s  := alguna pareja de aristas se solapa de forma colineal
                           y concordante, tras normalizar por la orientacion
                           declarada de cada ficha (signo del area doblada);
    pairOK_exacto t s   := si las cajas se separan, `true`; si no,
                           `pairOK t s && (colOverlapTile t s == false)`.

y prueba, para las 5 852 parejas ordenadas con `i != j`:

    exacto_i_j : pairOK_exacto t{i} t{j} = true

salvo `(55, 57)` y `(57, 55)`, que se refutan:

    exacto_55_57 : pairOK_exacto t55 t57 = false
    exacto_57_55 : pairOK_exacto t57 t55 = false

El generador no confia en esos indices: recalcula el conjunto de pares con
solape colineal con la misma formula entera y exige que sea exactamente
`{(55,57), (57,55)}`. Si la geometria cambiara, falla con RC 1 en vez de
escribir un modulo con una refutacion caduca.

Sin `sorry`, sin `native_decide`, sin axiomas nuevos. Los `decide` son sobre
`Bool` y listas literales de puntos enteros.
"""
import argparse
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import generar_p1_podado as G  # noqa: E402
import medir_kernel_poda as M  # noqa: E402

TARGET = os.path.join(ROOT, "FormalizacionMonotile", "Hat", "P1_Exacto.lean")

# Pre-registro H11: el unico par con solape colineal concordante del parche.
PAR_REFUTADO = {(55, 57), (57, 55)}


# --------------------------------------------------------------------------- datos
def area2(poly):
    s = 0
    for k in range(len(poly)):
        a, b = poly[k], poly[(k + 1) % len(poly)]
        s += a[0] * b[1] - a[1] * b[0]
    return s


def cross(o, p, q):
    return (p[0] - o[0]) * (q[1] - o[1]) - (p[1] - o[1]) * (q[0] - o[0])


def dot(p, q):
    return p[0] * q[0] + p[1] * q[1]


def col_overlap(a, b, c, d, oa, ob):
    """Transcripcion entera de `colSameSideOverlap` (SeparacionZ2)."""
    ex, ey = b[0] - a[0], b[1] - a[1]
    fx, fy = d[0] - c[0], d[1] - c[1]
    if not (ex or ey) or not (fx or fy):
        return False
    if cross(a, b, c) or cross(a, b, d):
        return False
    if not (oa * ob * (ex * fx + ey * fy) > 0):
        return False
    return max(dot((c[0] - a[0], c[1] - a[1]), (ex, ey)), 0) < min(
        dot((d[0] - a[0], d[1] - a[1]), (ex, ey)),
        dot((ex, ey), (ex, ey)),
    )


def edges(poly):
    return [(poly[k], poly[(k + 1) % len(poly)]) for k in range(len(poly))]


def datos():
    """(parejas con caja solapada, pares con solape colineal), todo por indice."""
    pts, _ = M.geometria()
    _, solapadas = G.clasificar(pts)
    signos = [1 if area2(p) > 0 else -1 for p in pts]
    colineales = set()
    for i, poly in enumerate(pts):
        for j, qoly in enumerate(pts):
            if i == j:
                continue
            if any(col_overlap(a, b, c, d, signos[i], signos[j])
                   for a, b in edges(poly) for c, d in edges(qoly)):
                colineales.add((i, j))
    return pts, set(solapadas), colineales


# --------------------------------------------------------------------------- Lean
PRELUDIO = """import FormalizacionMonotile.Hat.P1_Podado

/-! # P1 — el parche de 77 sombreros con la clausula exacta de solape colineal

Generado por `scripts/generar_p1_exacto.py`; `--verificar` lo regenera y compara.
No editar a mano.

`pairOK` no ve dos aristas colineales del mismo sentido que comparten un tramo:
ninguna cruza propiamente a la otra y los dos testigos `inside` no lo detectan.
`pairOK_exacto` anade esa clausula con enteros puros. Sobre el parche de 77
fichas refuta `(55, 57)` y su inverso, y certifica las 5 850 parejas ordenadas
restantes.

Sin `sorry`, sin `native_decide`, sin axiomas nuevos.
-/

namespace HatP1

/-- `true` si alguna arista de `t` y alguna de `s` son colineales, apuntan al
mismo lado tras normalizar por la orientacion declarada de cada ficha, y
comparten un tramo de longitud positiva. -/
def colOverlapTile (t s : Tile) : Bool :=
  let oa := (area2 t.verts).sign
  let ob := (area2 s.verts).sign
  (edgesOf t.verts).any (fun e1 =>
    (edgesOf s.verts).any (fun e2 =>
      colSameSideOverlap oa ob e1.1 e1.2 e2.1 e2.2))

/-- Separacion exacta: cajas disjuntas, o `pairOK` y ninguna arista colineal
solapada. -/
def pairOK_exacto (t s : Tile) : Bool :=
  let A := bbox t.verts
  let B := bbox s.verts
  if A.x1 < B.x0 || B.x1 < A.x0 || A.y1 < B.y0 || B.y1 < A.y0 then true
  else pairOK t s && (colOverlapTile t s == false)

theorem all_all_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Bool) :
    (l₁.all fun a => l₂.all fun b => f a b) = (l₂.all fun b => l₁.all fun a => f a b) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  constructor
  · intro h b hb
    rw [List.all_eq_true]
    intro a ha
    have := h a ha
    rw [List.all_eq_true] at this
    exact this b hb
  · intro h a ha
    rw [List.all_eq_true]
    intro b hb
    have := h b hb
    rw [List.all_eq_true] at this
    exact this a ha

theorem properCross_comm (a b c d : Pt) : properCross a b c d = properCross c d a b := by
  unfold properCross
  exact Bool.and_comm _ _

theorem properCross_false_comm (a b c d : Pt) :
    (properCross a b c d == false) = (properCross c d a b == false) := by
  rw [properCross_comm]

/-- `pairOK` es simetrico. Lo necesitamos para reutilizar `par_i_j` en la
direccion inversa sin volver a decidir 169 productos por pareja. -/
theorem pairOK_comm (t s : Tile) : pairOK t s = pairOK s t := by
  unfold pairOK
  dsimp only
  simp only [Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]
  have hA : (edgesOf t.verts).all (fun e1 => (edgesOf s.verts).all (fun e2 =>
        (properCross e1.1 e1.2 e2.1 e2.2 == false)))
      = (edgesOf s.verts).all (fun e1 => (edgesOf t.verts).all (fun e2 =>
        (properCross e1.1 e1.2 e2.1 e2.2 == false))) := by
    rw [all_all_comm]
    apply List.all_congr rfl
    intro e1
    apply List.all_congr rfl
    intro e2
    exact properCross_false_comm e2.1 e2.2 e1.1 e1.2
  rw [hA]
  simp only [Bool.and_comm, Bool.and_left_comm]

/-- Si las cajas se separan, `pairOK_exacto` es `true` sin tocar una arista. -/
theorem pairOK_exacto_of_box (t s : Tile) (A B : Box)
    (hA : bbox t.verts = A) (hB : bbox s.verts = B)
    (h : (decide (A.x1 < B.x0) || decide (B.x1 < A.x0)
          || decide (A.y1 < B.y0) || decide (B.y1 < A.y0)) = true) :
    pairOK_exacto t s = true := by
  unfold pairOK_exacto
  dsimp only
  rw [hA, hB, h]
  rfl

/-- Si `pairOK` y la clausula colineal se cumplen, `pairOK_exacto` es `true`. -/
theorem pairOK_exacto_of_edges (t s : Tile) (A B : Box)
    (hA : bbox t.verts = A) (hB : bbox s.verts = B)
    (h : (pairOK t s && (colOverlapTile t s == false)) = true) :
    pairOK_exacto t s = true := by
  unfold pairOK_exacto
  dsimp only
  rw [hA, hB]
  split
  · rfl
  · exact h
"""


def generar():
    pts, solapadas, colineales = datos()
    n = len(pts)
    if colineales != PAR_REFUTADO:
        raise SystemExit(
            "RC 1: el conjunto de pares con solape colineal cambio: "
            f"{sorted(colineales)} != {sorted(PAR_REFUTADO)}"
        )

    lineas = [PRELUDIO]

    # 1. La clausula colineal es falsa en las parejas solapadas que no son el parche.
    lineas.append("\n-- la clausula colineal es falsa en las 504 parejas verdaderas\n")
    verdaderas = []
    for i in range(n):
        for j in range(n):
            if i == j or (i, j) in colineales:
                continue
            if (min(i, j), max(i, j)) not in solapadas:
                continue
            lineas.append(
                f"theorem colf_{i}_{j} : colOverlapTile t{i} t{j} = false := by\n"
                f"  unfold colOverlapTile\n"
                f"  rw [edges_t{i}, edges_t{j}]\n"
                f"  decide\n")
            verdaderas.append((i, j))

    # 2. El par refutado: la clausula colineal dispara en ambos ordenes.
    lineas.append("\n-- el unico solape colineal del parche: (55, 57), en ambos ordenes\n")
    for i, j in sorted(colineales):
        lineas.append(
            f"theorem col_{i}_{j} : colOverlapTile t{i} t{j} = true := by\n"
            f"  unfold colOverlapTile\n"
            f"  rw [edges_t{i}, edges_t{j}]\n"
            f"  decide\n")

    # 3. Las 5 850 parejas ordenadas verdaderas.
    lineas.append("\n-- las 5 850 parejas ordenadas que sobreviven a la clausula exacta\n")
    total = 0
    for i in range(n):
        for j in range(n):
            if i == j or (i, j) in colineales:
                continue
            if (min(i, j), max(i, j)) in solapadas:
                if i < j:
                    prueba = (f"  pairOK_exacto_of_edges t{i} t{j} "
                              f"(bbox t{i}.verts) (bbox t{j}.verts) rfl rfl (by\n"
                              f"    rw [par_{i}_{j}]\n"
                              f"    simp [colf_{i}_{j}])")
                else:
                    prueba = (f"  pairOK_exacto_of_edges t{i} t{j} "
                              f"(bbox t{i}.verts) (bbox t{j}.verts) rfl rfl (by\n"
                              f"    rw [pairOK_comm, par_{j}_{i}]\n"
                              f"    simp [colf_{i}_{j}])")
            else:
                prueba = (f"  pairOK_exacto_of_box t{i} t{j} "
                          f"(bbox t{i}.verts) (bbox t{j}.verts) rfl rfl (by decide)")
            lineas.append(f"theorem exacto_{i}_{j} : pairOK_exacto t{i} t{j} = true :=\n{prueba}\n")
            total += 1

    # 4. La refutacion formal.
    lineas.append("\n-- refutacion formal del parche actual en el par (55, 57)\n")
    for i, j in sorted(colineales):
        lineas.append(
            f"theorem exacto_{i}_{j} : pairOK_exacto t{i} t{j} = false := by\n"
            f"  decide\n")

    lineas.append("\nend HatP1\n")
    cifras = {
        "tiles": n,
        "pares_ordenados": n * (n - 1),
        "pares_verdaderos": total,
        "pares_refutados": len(colineales),
        "pares_con_caja_solapada": len(verdaderas) + len(colineales),
    }
    return "".join(lineas), cifras


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--verificar", action="store_true")
    a = ap.parse_args()

    texto, cifras = generar()
    if a.verificar:
        if not os.path.exists(TARGET):
            print(f"RC 1: falta {os.path.relpath(TARGET, ROOT)}")
            return 1
        actual = open(TARGET, encoding="utf-8").read()
        if actual != texto:
            print("RC 1: el modulo en disco no es el que produce el generador")
            return 1
        for k, v in cifras.items():
            print(f"{k:26s}: {v}")
        print(f"{'bytes':26s}: {len(actual.encode('utf-8'))}")
        print("RC 0")
        return 0

    with open(TARGET, "w", encoding="utf-8") as fh:
        fh.write(texto)
    print(f"escrito: {os.path.relpath(TARGET, ROOT)} ({cifras['bytes'] if 'bytes' in cifras else len(texto.encode('utf-8'))} B)")
    for k, v in cifras.items():
        print(f"{k:26s}: {v}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
