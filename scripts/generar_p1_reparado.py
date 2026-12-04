#!/usr/bin/env python3
"""Genera `FormalizacionMonotile/Hat/P1_Reparado.lean` (H13).

  python3 -B scripts/generar_p1_reparado.py            # escribe el modulo
  python3 -B scripts/generar_p1_reparado.py --verificar # RC 0 si es el generado

Que certifica
-------------
Toma el layout `b2b-layout-v1` de `LAYOUT_H12_77_Z12.json` (las 77 fichas del
parche del Hat con la ficha 57 reinsertada por busqueda entera exacta) y emite
en Lean 4, sobre la aritmetica exacta `Q = u + v*sqrt3` de `Hat.P0`:

* `parche_reparado`: las 5 852 parejas ordenadas de las 77 fichas satisfacen
  `pairOK_exacto` (cajas disjuntas, o sin cruce propio, sin testigo anidado y
  sin borde colineal del mismo lado con tramo positivo);
* `parche_area`: las 77 fichas tienen el mismo valor absoluto de area doblada,
  `|area2| = 10816*sqrt3` (en el shadow entero de `P1_Kernel` eso es 43 264).

Las 76 fichas que no son la 57 son *definicionalmente* las de `Hat.P0`; por eso
las parejas que no tocan a la 57 reutilizan `HatP0.par_i_j` sin volver a decidir
169 productos. Solo se decide lo nuevo: la ficha 57 y los bordes de las 250
parejas con caja solapada.

Por que el layout es racional y no entero
------------------------------------------
La busqueda de H12 encontro 89 reubicaciones `SIN_COLISION`, todas de giro 0 y
todas con traslacion `(da, db, dc, dd)` con `dc != 0`: la ficha 57 sale del
reticulo `2x, 2y` de `P1_Kernel` y entra en `Q(sqrt3)^2`. Por eso el certificado
vive en `Hat.P0` y no en `P1_Kernel`: `pairOK_exacto` se decide sobre `Q` con la
misma regla de signo (`u*u` contra `3*v*v`), sin `float` y sin `native_decide`.

Falsadores
----------
- Si la geometria exacta no da `SIN_COLISION`, el generador aborta.
- Si alguna de las 76 fichas no coincide con su literal de `Hat.P0`, aborta.
- Si `lake build` mostrara axioms fuera de `[propext, Classical.choice,
  Quot.sound]`, el certificado no vale.
"""
import argparse
import os
import re
import sys
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TARGET = os.path.join(ROOT, "FormalizacionMonotile", "Hat", "P1_Reparado.lean")
P0 = os.path.join(ROOT, "FormalizacionMonotile", "Hat", "P0.lean")
LAYOUT = os.path.join(ROOT, "LAYOUT_H12_77_Z12.json")
PARCHE = os.path.join(ROOT, "LAYOUT_PARCHE_Z12.json")
N = 77
LIBRE = 57
AREA_ABS = (0, 10816)  # |area2| en la escala de Hat.P0 (10816*sqrt3)


# ---------------------------------------------------------------------------
# Aritmetica exacta en Q(sqrt3): (u, v) representa u + v*sqrt3.
# ---------------------------------------------------------------------------
def sub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def add(p, q):
    return (p[0] + q[0], p[1] + q[1])


def mul(p, q):
    return (p[0] * q[0] + 3 * (p[1] * q[1]), p[0] * q[1] + p[1] * q[0])


def sign(a):
    u, v = a
    if u >= 0:
        if v >= 0:
            return 0 if (u == 0 and v == 0) else 1
        d = u * u - 3 * (v * v)
        return 1 if d > 0 else (-1 if d < 0 else 0)
    if v <= 0:
        return -1
    d = u * u - 3 * (v * v)
    return -1 if d > 0 else (1 if d < 0 else 0)


def lt(a, b):
    return sign(sub(a, b)) < 0


ZERO = (0, 0)


def cross(o, a, b):
    return sub(mul(sub(a[0], o[0]), sub(b[1], o[1])),
               mul(sub(a[1], o[1]), sub(b[0], o[0])))


def dot(p, q):
    return add(mul(p[0], q[0]), mul(p[1], q[1]))


def edges(poly):
    return [(poly[k], poly[(k + 1) % len(poly)]) for k in range(len(poly))]


def area2(poly):
    acc = ZERO
    for a, b in edges(poly):
        acc = add(acc, cross((ZERO, ZERO), a, b))
    return acc


def bbox(poly):
    xs = [p[0] for p in poly]
    ys = [p[1] for p in poly]

    def mn(l):
        m = l[0]
        for x in l[1:]:
            if lt(x, m):
                m = x
        return m

    def mx(l):
        m = l[0]
        for x in l[1:]:
            if lt(m, x):
                m = x
        return m

    return (mn(xs), mx(xs), mn(ys), mx(ys))


def box_disj(A, B):
    return lt(A[1], B[0]) or lt(B[1], A[0]) or lt(A[3], B[2]) or lt(B[3], A[2])


def proper_cross(a, b, c, d):
    s1, s2 = sign(cross(a, b, c)), sign(cross(a, b, d))
    s3, s4 = sign(cross(c, d, a)), sign(cross(c, d, b))
    return s1 * s2 < 0 and s3 * s4 < 0


def col_overlap(a, b, c, d, oa, ob):
    """Transcripcion a Q(sqrt3) de `colSameSideOverlap` (H10/P1_Exacto)."""
    ex, ey = sub(b[0], a[0]), sub(b[1], a[1])
    fx, fy = sub(d[0], c[0]), sub(d[1], c[1])
    if (ex == ZERO and ey == ZERO) or (fx == ZERO and fy == ZERO):
        return False
    if cross(a, b, c) != ZERO or cross(a, b, d) != ZERO:
        return False
    if not (oa * ob * sign(add(mul(ex, fx), mul(ey, fy))) > 0):
        return False
    ca = (sub(c[0], a[0]), sub(c[1], a[1]))
    da = (sub(d[0], a[0]), sub(d[1], a[1]))
    e = (ex, ey)
    lhs = max_q(dot(ca, e), ZERO)
    rhs = min_q(dot(da, e), dot(e, e))
    return lt(lhs, rhs)


def max_q(a, b):
    return a if lt(b, a) else b


def min_q(a, b):
    return a if lt(a, b) else b


def wind_step(p, e):
    """Fiel a `windStep` de P0, que compara coordenadas y no puntos."""
    if sign(sub(e[0][1], p[1])) <= 0:
        if sign(sub(e[1][1], p[1])) > 0:
            return 1 if sign(cross(e[0], e[1], p)) > 0 else 0
        return 0
    if sign(sub(e[1][1], p[1])) <= 0:
        return -1 if sign(cross(e[0], e[1], p)) < 0 else 0
    return 0


def inside(p, poly):
    w = 0
    for e in edges(poly):
        w += wind_step(p, e)
    return w != 0


# ---------------------------------------------------------------------------
# Datos
# ---------------------------------------------------------------------------
def decodificar(v):
    """`[a, b, c, d]` de Z[zeta12] -> `HatP0.P` (escala 13).

    Con z = a + b*zeta + c*zeta^2 + d*zeta^3:
        2x = 2a + c + b*sqrt3,  2y = b + 2d + c*sqrt3
    y `Hat.P0` guarda `(x.u, x.v, y.u, y.v)` = 13 * (2x, 2y).
    """
    a, b, c, d = v
    return (((13 * (2 * a + c), 13 * b), (13 * (b + 2 * d), 13 * c)))


def leer_layout(ruta):
    import json
    with open(ruta, encoding="utf-8") as fh:
        obj = json.load(fh, parse_float=str)
    return [[decodificar(v) for v in p] for p in obj["poligonos"]]


def leer_p0():
    """Literales (verts, wit) de `Hat.P0`, para comprobar que las 76 coinciden."""
    with open(P0, encoding="utf-8") as fh:
        src = fh.read()
    out = {}
    pat = re.compile(
        r"def t(\d+) : Tile := \{\n  verts := \[(.*?)\]\n  wit := "
        r"P \((-?\d+)\) \((-?\d+)\) \((-?\d+)\) \((-?\d+)\) \}", re.S)
    for m in pat.finditer(src):
        i = int(m.group(1))
        pts = re.findall(r"P \((-?\d+)\) \((-?\d+)\) \((-?\d+)\) \((-?\d+)\)",
                         m.group(2))
        verts = [((int(a), int(b)), (int(c), int(d))) for a, b, c, d in pts]
        wit = tuple(int(m.group(k)) for k in (3, 4, 5, 6))
        out[i] = (verts, ((wit[0], wit[1]), (wit[2], wit[3])))
    return out


def geometria():
    polys = leer_layout(LAYOUT)
    parche = leer_layout(PARCHE)
    assert len(polys) == N, len(polys)
    for i in range(N):
        if i != LIBRE:
            assert polys[i] == parche[i], f"la ficha {i} cambio sin ser la 57"
    p0 = leer_p0()
    assert set(p0) == set(range(N)), sorted(set(p0))
    for i in range(N):
        if i != LIBRE:
            assert p0[i][0] == polys[i], f"ficha {i} no coincide con Hat.P0"
    assert p0[LIBRE][0] != polys[LIBRE]
    # traslacion exacta de la ficha 57 (constante en x y en y)
    dx = sub(polys[LIBRE][0][0], p0[LIBRE][0][0][0])
    dy = sub(polys[LIBRE][0][1], p0[LIBRE][0][0][1])
    for k in range(len(polys[LIBRE])):
        assert sub(polys[LIBRE][k][0], p0[LIBRE][0][k][0]) == dx
        assert sub(polys[LIBRE][k][1], p0[LIBRE][0][k][1]) == dy
    wit = (add(p0[LIBRE][1][0], dx), add(p0[LIBRE][1][1], dy))
    wits = [p0[i][1] for i in range(N)]
    wits[LIBRE] = wit
    areas = [area2(p) for p in polys]
    boxes = [bbox(p) for p in polys]
    signs = [sign(a) for a in areas]
    for i in range(N):
        assert signs[i] != 0, i
        assert areas[i] in ((0, 10816), (0, -10816)), i
    overlap = [(i, j) for i in range(N) for j in range(i + 1, N)
               if not box_disj(boxes[i], boxes[j])]
    col = []
    cruces = []
    anid = []
    productos = 0
    for i, j in overlap:
        for a, b in edges(polys[i]):
            for c, d in edges(polys[j]):
                productos += 1
                if proper_cross(a, b, c, d):
                    cruces.append((i, j))
                if col_overlap(a, b, c, d, signs[i], signs[j]):
                    col.append((i, j))
        if inside(wits[i], polys[j]) or inside(wits[j], polys[i]):
            anid.append((i, j))
    assert not cruces, cruces
    assert not col, col
    assert not anid, anid
    for i in range(N):
        assert inside(wits[i], polys[i]), f"testigo de {i} fuera"
        assert sign(area2(polys[i])) == signs[i]
    for i in range(N):
        for j in range(i + 1, N):
            if (i, j) not in overlap:
                assert box_disj(boxes[i], boxes[j])
    return {
        "polys": polys, "parche": parche, "p0": p0, "wits": wits,
        "areas": areas, "boxes": boxes, "signs": signs,
        "overlap": overlap, "productos": productos,
    }


# ---------------------------------------------------------------------------
# Emision Lean
# ---------------------------------------------------------------------------
def fmt_q(q):
    return f"⟨{q[0]}, {q[1]}⟩"


def fmt_pt(p):
    return f"P ({p[0][0]}) ({p[0][1]}) ({p[1][0]}) ({p[1][1]})"


def fmt_box(b):
    return (f"⟨{fmt_q(b[0])}, {fmt_q(b[1])}, {fmt_q(b[2])}, {fmt_q(b[3])}⟩")


def cond_box(B, C):
    return (f"{fmt_q(B[1])}.lt {fmt_q(C[0])} || {fmt_q(C[1])}.lt {fmt_q(B[0])} || "
            f"{fmt_q(B[3])}.lt {fmt_q(C[2])} || {fmt_q(C[3])}.lt {fmt_q(B[2])}")


PRELUDIO = '''import FormalizacionMonotile.Hat.P0

/-! # P1 — parche reparado de 77 fichas: separacion exacta y area

Generado por `scripts/generar_p1_reparado.py`; `--verificar` lo regenera y compara.
No editar a mano.

La ficha 57 del parche del Hat se reinserta en la posicion `SIN_COLISION` que
encontro la busqueda entera de H12 (`LAYOUT_H12_77_Z12.json`). Las otras 76
fichas son, definicionalmente, las de `Hat.P0`; por eso cada pareja que no toca
a la 57 cita `HatP0.par_i_j` y no vuelve a decidir 169 productos.

El certificado vive en `Hat.P0` y no en `P1_Kernel` porque la reubicacion saca a
la ficha 57 del reticulado entero `2x, 2y`: su traslacion tiene componente
`c != 0` en `Z[zeta12]`, es decir, entra en `Q(sqrt3)^2`. La aritmetica sigue
siendo exacta: `Q = u + v*sqrt3` y el signo se decide comparando `u*u` con
`3*v*v`. Sin `float`, sin `sorry`, sin `native_decide`.

Axiomas esperados: `[propext, Classical.choice, Quot.sound]`.
-/

namespace HatP1R

open HatP0

set_option maxRecDepth 100000

/-- `true` si alguna arista de `t` y alguna de `s` son colineales, apuntan al
mismo lado tras normalizar por la orientacion de cada ficha, y comparten un
tramo de longitud positiva. Version `Q(sqrt3)` de `HatP1.colSameSideOverlap`. -/
def colSameSideOverlapQ (oa ob : Int) (a b c d : Pt) : Bool :=
  let ex := b.x.sub a.x
  let ey := b.y.sub a.y
  let fx := d.x.sub c.x
  let fy := d.y.sub c.y
  (ex.u != 0 || ex.v != 0 || ey.u != 0 || ey.v != 0) &&
  (fx.u != 0 || fx.v != 0 || fy.u != 0 || fy.v != 0) &&
  decide (cross a b c = (⟨0, 0⟩ : Q)) &&
  decide (cross a b d = (⟨0, 0⟩ : Q)) &&
  decide (0 < oa * ob * (Q.add (Q.mul ex fx) (Q.mul ey fy)).sign) &&
  (Q.max (Q.add (Q.mul (Q.sub c.x a.x) ex) (Q.mul (Q.sub c.y a.y) ey)) ⟨0, 0⟩).lt
    (Q.min (Q.add (Q.mul (Q.sub d.x a.x) ex) (Q.mul (Q.sub d.y a.y) ey))
           (Q.add (Q.mul ex ex) (Q.mul ey ey)))

def colOverlapTile (t s : Tile) : Bool :=
  let oa := (area2 t.verts).sign
  let ob := (area2 s.verts).sign
  (edgesOf t.verts).any (fun e1 =>
    (edgesOf s.verts).any (fun e2 =>
      colSameSideOverlapQ oa ob e1.1 e1.2 e2.1 e2.2))

/-- Separacion exacta en `Q(sqrt3)`: cajas disjuntas, o `pairOK` y ningun borde
colineal del mismo lado con tramo comun. -/
def pairOK_exacto (t s : Tile) : Bool :=
  let A := bbox t.verts
  let B := bbox s.verts
  if A.x1.lt B.x0 || B.x1.lt A.x0 || A.y1.lt B.y0 || B.y1.lt A.y0 then true
  else pairOK t s && (colOverlapTile t s == false)

theorem pairOK_exacto_of_boxP {t s : Tile} {A B : Box}
    (hA : bbox t.verts = A) (hB : bbox s.verts = B)
    (h : (A.x1.lt B.x0 || B.x1.lt A.x0 || A.y1.lt B.y0 || B.y1.lt A.y0) = true) :
    pairOK_exacto t s = true := by
  unfold pairOK_exacto
  dsimp only
  simp [hA, hB, h]

theorem pairOK_exacto_of_edgesP {t s : Tile} {A B : Box}
    (hA : bbox t.verts = A) (hB : bbox s.verts = B)
    (hP : pairOK t s = true) (hC : colOverlapTile t s = false)
    (h : (A.x1.lt B.x0 || B.x1.lt A.x0 || A.y1.lt B.y0 || B.y1.lt A.y0) = false) :
    pairOK_exacto t s = true := by
  unfold pairOK_exacto
  dsimp only
  simp [hA, hB, h, hP, hC]

theorem colOverlap_false_of_edgesP {t s : Tile} {e1 e2 : List (Pt × Pt)}
    {oa ob : Int}
    (hE1 : edgesOf t.verts = e1) (hE2 : edgesOf s.verts = e2)
    (hA : (area2 t.verts).sign = oa) (hB : (area2 s.verts).sign = ob)
    (h : (e1.any (fun x => e2.any (fun y =>
      colSameSideOverlapQ oa ob x.1 x.2 y.1 y.2))) = false) :
    colOverlapTile t s = false := by
  unfold colOverlapTile
  dsimp only
  simp only [hA, hB, hE1, hE2]
  exact h

/-- Area doblada sin signo: `|area2 t.verts|` en `Q(sqrt3)`. -/
def areaAbs (t : Tile) : Q :=
  if (area2 t.verts).sign < 0 then Q.sub ⟨0, 0⟩ (area2 t.verts) else area2 t.verts

def areaOK (t : Tile) : Bool :=
  decide (areaAbs t = (⟨0, 10816⟩ : Q))

def allExacto : List Tile → Bool
  | [] => true
  | t :: rest => rest.all (fun s => pairOK_exacto t s) && allExacto rest

theorem allExacto_cons (t : Tile) (rest : List Tile) :
    allExacto (t :: rest) = (rest.all (fun s => pairOK_exacto t s) && allExacto rest) :=
  rfl
'''


def emitir(d):
    polys, wits, boxes, signs = d["polys"], d["wits"], d["boxes"], d["signs"]
    areas = d["areas"]
    overlap = set(d["overlap"])
    L = [PRELUDIO]
    L.append("\n-- fichas: las 76 de Hat.P0, mas la 57 reinsertada")
    for i in range(N):
        if i == LIBRE:
            verts = ",\n".join("      " + fmt_pt(p) for p in polys[i])
            L.append(f"def t57 : Tile := {{\n  verts := [\n{verts}]\n"
                     f"  wit := {fmt_pt(wits[57])} }}")
        else:
            L.append(f"abbrev t{i} : Tile := HatP0.t{i}")
    L.append("\ndef tiles : List Tile := [")
    L.append(",\n".join(f"  t{i}" for i in range(N)))
    L.append("]\n")
    L.append("-- una caja y una lista de aristas por ficha: 77 calculos")
    for i in range(N):
        B = boxes[i]
        L.append(f"theorem bbox_t{i} : bbox t{i}.verts = {fmt_box(B)} :=")
        L.append("  box_eq_mkP (by decide) (by decide) (by decide) (by decide)")
    for i in range(N):
        es = edges(polys[i])
        cuerpo = ",\n".join(f"    ({fmt_pt(a)}, {fmt_pt(b)})" for a, b in es)
        L.append(f"theorem edges_t{i} : edgesOf t{i}.verts = [\n{cuerpo}] := by decide")
    for i in range(N):
        L.append(f"theorem self_t{i} : selfOK t{i} = true := by decide")
    for i in range(N):
        a = areas[i]
        L.append(f"theorem area_t{i} : area2 t{i}.verts = {fmt_q(a)} := by decide")
        L.append(f"theorem area_sign_t{i} : (area2 t{i}.verts).sign = {signs[i]} := by decide")
        L.append(f"theorem area_ok_t{i} : areaOK t{i} = true := by decide")
    L.append("\n-- parejas con caja solapada: borde colineal descartado y pairOK")
    for i, j in sorted(overlap):
        L.append(f"theorem colf_{i}_{j} : colOverlapTile t{i} t{j} = false :=")
        L.append(f"  colOverlap_false_of_edgesP edges_t{i} edges_t{j} "
                 f"area_sign_t{i} area_sign_t{j} (by decide)")
        if i != LIBRE and j != LIBRE:
            L.append(f"theorem par_{i}_{j} : pairOK t{i} t{j} = true :=")
            L.append(f"  HatP0.par_{i}_{j}")
        else:
            L.append(f"theorem par_{i}_{j} : pairOK t{i} t{j} = true :=")
            L.append(f"  pairOK_of_edgesP bbox_t{i} bbox_t{j} edges_t{i} edges_t{j} "
                     f"(by decide)")
    L.append("\n-- las 5 852 parejas ordenadas (i < j)")
    for i in range(N):
        for j in range(i + 1, N):
            if (i, j) in overlap:
                L.append(f"theorem exacto_{i}_{j} : pairOK_exacto t{i} t{j} = true :=")
                L.append(f"  pairOK_exacto_of_edgesP bbox_t{i} bbox_t{j} "
                         f"par_{i}_{j} colf_{i}_{j} (by decide)")
            else:
                L.append(f"theorem exacto_{i}_{j} : pairOK_exacto t{i} t{j} = true :=")
                L.append(f"  pairOK_exacto_of_boxP bbox_t{i} bbox_t{j} (by decide)")
    L.append("\n-- sufijos: cada ficha contra todas las siguientes")
    L.append("theorem allExacto_76 : allExacto [t76] = true := by")
    L.append("  rw [allExacto_cons]\n  simp [allExacto]")
    for i in range(N - 2, -1, -1):
        nombres = ", ".join(f"exacto_{i}_{j}" for j in range(i + 1, N))
        L.append(f"theorem allExacto_{i} : allExacto ["
                 + ", ".join(f"t{j}" for j in range(i, N)) + "] = true := by")
        L.append("  rw [allExacto_cons]")
        L.append(f"  simp [{nombres}, allExacto_{i + 1}]")
    L.append("\n/-- El parche reparado: las 77 fichas, sin colision exacta. -/")
    L.append("theorem parche_reparado : allExacto tiles = true := by")
    L.append("  show allExacto [" + ", ".join(f"t{i}" for i in range(N)) + "] = true")
    L.append("  rw [allExacto_cons]")
    L.append("  simp [" + ", ".join(f"exacto_0_{j}" for j in range(1, N))
             + ", allExacto_1]")
    L.append("\n/-- Las 77 fichas tienen el mismo |area doblada|. -/")
    L.append("theorem parche_area : tiles.all areaOK = true := by")
    L.append("  show [" + ", ".join(f"t{i}" for i in range(N))
             + "].all areaOK = true")
    L.append("  simp [" + ", ".join(f"area_ok_t{i}" for i in range(N)) + "]")
    L.append("\n/-- Las 77 fichas son poligonos no degenerados con testigo dentro. -/")
    L.append("theorem parche_selfs : tiles.all selfOK = true := by")
    L.append("  show [" + ", ".join(f"t{i}" for i in range(N))
             + "].all selfOK = true")
    L.append("  simp [" + ", ".join(f"self_t{i}" for i in range(N)) + "]")
    L.append("\n#print axioms HatP1R.parche_reparado")
    L.append("#print axioms HatP1R.parche_area")
    L.append("#print axioms HatP1R.parche_selfs")
    L.append("\nend HatP1R")
    return "\n".join(L) + "\n"


def construir():
    d = geometria()
    return emitir(d), d


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--verificar", action="store_true")
    a = ap.parse_args(argv)
    texto, d = construir()
    if a.verificar:
        if not os.path.exists(TARGET):
            print("RC 1: falta P1_Reparado.lean")
            return 1
        with open(TARGET, encoding="utf-8") as fh:
            actual = fh.read()
        if actual != texto:
            print("RC 1: P1_Reparado.lean no es el que produce el generador")
            return 1
        print("RC 0")
        return 0
    with open(TARGET, "w", encoding="utf-8") as fh:
        fh.write(texto)
    print(f"fichas                 : {N}")
    print(f"parejas i<j            : {N * (N - 1) // 2}")
    print(f"parejas ordenadas      : {N * (N - 1)}")
    print(f"parejas con caja solapada: {len(d['overlap'])}")
    print(f"productos de aristas   : {d['productos']}")
    print(f"lineas                 : {texto.count(chr(10))}")
    print(f"bytes                  : {len(texto.encode())}")
    print("escrito: FormalizacionMonotile/Hat/P1_Reparado.lean")
    return 0


if __name__ == "__main__":
    sys.exit(main())
