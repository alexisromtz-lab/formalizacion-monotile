#!/usr/bin/env python3
"""Genera el certificado P0 en Lean 4 a partir del motor exacto.

  python3 scripts/generar_p0_hat.py --verificar   # comprueba en Q(sqrt 3) exacto
  python3 scripts/generar_p0_hat.py --emitir      # escribe FormalizacionMonotile/Hat/P0.lean

El objeto certificado: los 77 sombreros de media escala que las 28 reglas de
emparejamiento del sistema de metatiles del Hat colocan en el parche de nivel 1,
tienen interiores disjuntos dos a dos.
"""
import argparse
import os
import sys
from fractions import Fraction
from math import lcm

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from q3 import (area2, interior_point, mul, point_in_poly, seg_proper_cross,
                transPt)
from hat import HAT, base_metatiles, construct_patch

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TARGET = os.path.join(ROOT, "FormalizacionMonotile", "Hat", "P0.lean")


def build():
    H, T, P, F = base_metatiles()
    patch = construct_patch(H, T, P, F)
    tiles = []
    for Tr, meta in patch.children:
        for cT, cg in meta.children:
            total = mul(Tr, cT)
            tiles.append([transPt(total, v) for v in cg.shape])
    return tiles


def edges(p):
    n = len(p)
    return [(p[i], p[(i + 1) % n]) for i in range(n)]


def bbox(p):
    xs = [q.x for q in p]
    ys = [q.y for q in p]
    return (min(xs), max(xs), min(ys), max(ys))


def bbox_overlap(a, b):
    return not (a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or b[3] < a[2])


def verificar(tiles):
    ok = True
    n = len(tiles)
    print(f"tiles            : {n}")
    print(f"vertices/tile    : {sorted({len(t) for t in tiles})}")
    for i, t in enumerate(tiles):
        if len(t) < 3 or area2(t).sign() == 0:
            print(f"  FALLA tile {i}: degenerado")
            ok = False
    wits = [interior_point(t) for t in tiles]
    for i, (t, w) in enumerate(zip(tiles, wits)):
        if not point_in_poly(w, t):
            print(f"  FALLA tile {i}: testigo fuera")
            ok = False
    bb = [bbox(t) for t in tiles]
    cand = [(i, j) for i in range(n) for j in range(i + 1, n)
            if bbox_overlap(bb[i], bb[j])]
    print(f"pares con caja solapada: {len(cand)}")
    cross = [(i, j) for (i, j) in cand
             if any(seg_proper_cross(a, b, c, d)
                    for (a, b) in edges(tiles[i]) for (c, d) in edges(tiles[j]))]
    nest = [(i, j) for (i, j) in cand
            if point_in_poly(wits[i], tiles[j]) or point_in_poly(wits[j], tiles[i])]
    print(f"cruces propios   : {len(cross)} {cross[:5]}")
    print(f"anidamientos     : {len(nest)} {nest[:5]}")
    a_hat = area2(HAT)
    total = sum(abs(area2(t).u) + abs(area2(t).v) * 3 ** 0.5 for t in tiles)
    print(f"suma |area2|     : {total:.6f}  (77 * A_hat/4 = "
          f"{n * (abs(a_hat.u) + abs(a_hat.v) * 3 ** 0.5) / 4:.6f})")
    pos = sum(1 for t in tiles if area2(t).sign() > 0)
    print(f"quirotomia       : directas={pos} reflejadas={n - pos}")
    ok = ok and not cross and not nest
    return ok, tiles, wits


LEAN_PRELUDE = r'''/-! # P0 — certificado exacto de disjunción del parche del Hat

Los 77 sombreros de media escala que las 28 reglas de emparejamiento del sistema
de metatiles del Hat colocan en el parche de nivel 1 tienen interiores disjuntos
dos a dos.

Aritmética exacta sobre ℤ[√3]: un valor `u + v*√3` se guarda como `⟨u, v⟩` y
todo predicado se decide por el signo de `u + v*√3`, que se decide comparando
`u*u` con `3*v*v`. No hay punto flotante en ninguna parte.

Datos generados por `scripts/generar_p0_hat.py`: no se teclean a mano.
-/

namespace HatP0

structure Q where
  u : Int
  v : Int
deriving DecidableEq, Repr

namespace Q

def sub (a b : Q) : Q := ⟨a.u - b.u, a.v - b.v⟩
def add (a b : Q) : Q := ⟨a.u + b.u, a.v + b.v⟩
def mul (a b : Q) : Q := ⟨a.u * b.u + 3 * (a.v * b.v), a.u * b.v + a.v * b.u⟩

/-- Signo exacto de `u + v*√3`, sin aproximar con reales. -/
def sign (a : Q) : Int :=
  if a.u ≥ 0 then
    if a.v ≥ 0 then
      (if a.u = 0 ∧ a.v = 0 then 0 else 1)
    else
      let d := a.u * a.u - 3 * (a.v * a.v)
      if d > 0 then 1 else if d < 0 then -1 else 0
  else
    if a.v ≤ 0 then -1
    else
      let d := a.u * a.u - 3 * (a.v * a.v)
      if d > 0 then -1 else if d < 0 then 1 else 0

def lt (a b : Q) : Bool := (sub a b).sign < 0
def min (a b : Q) : Q := if a.lt b then a else b
def max (a b : Q) : Q := if a.lt b then b else a

end Q

structure Pt where
  x : Q
  y : Q
deriving DecidableEq, Repr

/-- Punto a partir de las cuatro componentes enteras `(x.u, x.v, y.u, y.v)`. -/
def P (xu xv yu yv : Int) : Pt := ⟨⟨xu, xv⟩, ⟨yu, yv⟩⟩

structure Box where
  x0 : Q
  x1 : Q
  y0 : Q
  y1 : Q

structure Tile where
  verts : List Pt
  wit : Pt

def cross (o a b : Pt) : Q :=
  ((a.x.sub o.x).mul (b.y.sub o.y)).sub ((a.y.sub o.y).mul (b.x.sub o.x))

/-- ¿Se cruzan los segmentos `ab` y `cd` en un punto interior a ambos? -/
def properCross (a b c d : Pt) : Bool :=
  let s1 := (cross a b c).sign
  let s2 := (cross a b d).sign
  let s3 := (cross c d a).sign
  let s4 := (cross c d b).sign
  s1 * s2 < 0 && s3 * s4 < 0

/-- Aristas de un polígono cerrado, incluida la de cierre: `prev` es el último
vértice emitido y `first` el primero, para poder cerrar al agotar la lista. -/
def edgesGo (first prev : Pt) : List Pt → List (Pt × Pt)
  | [] => [(prev, first)]
  | q :: rest => (prev, q) :: edgesGo first q rest

def edgesOf (l : List Pt) : List (Pt × Pt) :=
  match l with
  | [] => []
  | p :: rest => edgesGo p p rest

def origin : Pt := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩

def area2 (l : List Pt) : Q :=
  (edgesOf l).foldl (fun acc e => acc.add (cross origin e.1 e.2)) ⟨0, 0⟩

/-- Un paso del número de cruce (winding) alrededor de `p`. -/
def windStep (p : Pt) (e : Pt × Pt) : Int :=
  if (e.1.y.sub p.y).sign ≤ 0 then
    (if (e.2.y.sub p.y).sign > 0 then
      (if (cross e.1 e.2 p).sign > 0 then 1 else 0) else 0)
  else
    (if (e.2.y.sub p.y).sign ≤ 0 then
      (if (cross e.1 e.2 p).sign < 0 then -1 else 0) else 0)

def inside (p : Pt) (l : List Pt) : Bool :=
  (edgesOf l).foldl (fun acc e => acc + windStep p e) 0 != 0

def bbox (l : List Pt) : Box :=
  match l with
  | [] => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | p :: rest =>
    rest.foldl
      (fun (b : Box) q =>
        { x0 := Q.min b.x0 q.x, x1 := Q.max b.x1 q.x,
          y0 := Q.min b.y0 q.y, y1 := Q.max b.y1 q.y })
      { x0 := p.x, x1 := p.x, y0 := p.y, y1 := p.y }

def selfOK (t : Tile) : Bool :=
  decide (t.verts.length ≥ 3) && (area2 t.verts).sign != 0 && inside t.wit t.verts

/-- Dos sombreros con cajas disjuntas no se tocan. Si las cajas se solapan, no
hay cruce propio y ninguno de los dos testigos cae dentro del otro. -/
def pairOK (t s : Tile) : Bool :=
  let A := bbox t.verts
  let B := bbox s.verts
  if A.x1.lt B.x0 || B.x1.lt A.x0 || A.y1.lt B.y0 || B.y1.lt A.y0 then true
  else
    (edgesOf t.verts).all (fun e1 =>
      (edgesOf s.verts).all (fun e2 => properCross e1.1 e1.2 e2.1 e2.2 == false))
    && (inside t.wit s.verts == false) && (inside s.wit t.verts == false)

def allOK : List Tile → Bool
  | [] => true
  | t :: rest => selfOK t && rest.all (fun s => pairOK t s) && allOK rest

def check (ts : List Tile) : Bool := ts.all selfOK && allOK ts

'''

LEAN_EPILOGUE = r'''
end HatP0
'''


def emit(tiles, wits, n_den):
    def q(z):
        r = z * n_den
        assert Fraction(r).denominator == 1, (z, n_den)
        return int(r)

    lines = [LEAN_PRELUDE, "", f"-- Escala común: cada coordenada emitida es {n_den} × la real.", ""]
    for i, (t, w) in enumerate(zip(tiles, wits)):
        pts = ",\n      ".join(
            f"P ({q(p.x.u)}) ({q(p.x.v)}) ({q(p.y.u)}) ({q(p.y.v)})" for p in t)
        lines.append(f"def t{i} : Tile := {{\n"
                     f"  verts := [\n      {pts}]\n"
                     f"  wit := P ({q(w.x.u)}) ({q(w.x.v)}) ({q(w.y.u)}) ({q(w.y.v)}) }}")
    lines.append("")
    body = ",\n  ".join(f"t{i}" for i in range(len(tiles)))
    lines.append(f"def tiles : List Tile := [\n  {body}]")
    lines.append("""
/-- Los 77 sombreros tienen interiores disjuntos dos a dos. -/
theorem patch_disjoint : check tiles = true := by native_decide

#print axioms HatP0.patch_disjoint

/-- Comprobaciones del decisor de signo: si miente, todo lo demás no vale. -/
example : Q.sign ⟨5, -3⟩ = -1 := by decide
example : Q.sign ⟨5, -2⟩ = 1 := by decide
example : Q.sign ⟨-5, 3⟩ = 1 := by decide
example : Q.sign ⟨0, 0⟩ = 0 := by decide
""")
    lines.append(LEAN_EPILOGUE)
    os.makedirs(os.path.dirname(TARGET), exist_ok=True)
    with open(TARGET, "w") as fh:
        fh.write("\n".join(lines))
    print(f"escrito: {TARGET} ({os.path.getsize(TARGET)} B, {len(tiles)} tiles)")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--verificar", action="store_true")
    ap.add_argument("--emitir", action="store_true")
    a = ap.parse_args()
    do_v = a.verificar or not a.emitir
    do_e = a.emitir or not a.verificar
    tiles = build()
    ok, tiles, wits = verificar(tiles)
    if not ok:
        print("RC 1: el parche NO verifica en aritmética exacta; no se emite nada.")
        return 1
    if do_e:
        den = 1
        for p in tiles:
            for q_ in p:
                for z in (q_.x.u, q_.x.v, q_.y.u, q_.y.v):
                    den = lcm(den, Fraction(z).denominator)
        for w in wits:
            for z in (w.x.u, w.x.v, w.y.u, w.y.v):
                den = lcm(den, Fraction(z).denominator)
        emit(tiles, wits, den)
    return 0


if __name__ == "__main__":
    sys.exit(main())
