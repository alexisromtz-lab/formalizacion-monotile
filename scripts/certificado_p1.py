#!/usr/bin/env python3
"""Genera el certificado P1: la misma disjuncion de P0, decidida solo por el kernel.

  python3 scripts/certificado_p1.py --verificar   # comprueba en enteros exactos
  python3 scripts/certificado_p1.py --emitir      # escribe FormalizacionMonotile/Hat/P1_Kernel.lean

Por que existe
--------------
P0 demuestra `check tiles = true` con `native_decide`, que anade un axioma
(`native_decide.ax_1_1`) y por tanto exige confiar en el compilador. P1 elimina
ese axioma: el kernel de Lean reduce la misma afirmacion por si mismo.

Las dos palancas, ambas medidas
-------------------------------
1. Coordenadas enteras. Todo vertice de P0 es de la forma (u, v*sqrt3), con u y v
   racionales de denominador 52. El mapa (X, Y) = (2*xu, 2*yv) es aritmetica
   entera pura, y en esas coordenadas el producto cruz es un determinante de
   enteros: no hay sqrt3, ni u*u contra 3*v*v. El signo del cruz coincide con el
   cartesiano porque (X, Y) es una reescala positiva fija (X = 104*x, Y = 104*y/sqrt3),
   y una reescala positiva multiplica el area por una constante positiva.
2. Cadenas acotadas. `check` encadenaba todos los pares en un solo `&&` y
   compartia la cola (`allOK (t :: rest) ... && allOK rest`), lo que copia el
   termino y cuesta O(profundidad^2) en el kernel. Aqui la conjuncion va en
   lotes de BATCH pares: el kernel ve cadenas cortas.

El puente con P0 no es una promesa: `Mapeo` demuestra en Lean que cada `t{i}` de
P1 es exactamente el `t{i}` de P0 bajo `toXY`, y `Cero` demuestra que todos los
vertices de P0 tienen x.v = 0 e y.u = 0 (si no, `toXY` perderia informacion).
"""
import argparse
import os
import sys
from fractions import Fraction
from math import lcm

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from generar_p0_hat import build, verificar

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TARGET = os.path.join(ROOT, "FormalizacionMonotile", "Hat", "P1_Kernel.lean")
BATCH = 64

PRELUDE = r'''import FormalizacionMonotile.Hat.P0

/-! # P1 — la misma disjuncion, decidida solo por el kernel

Los 77 sombreros de media escala de P0, en coordenadas enteras, con interiores
disjuntos dos a dos. A diferencia de `Hat.P0`, aqui no se usa `native_decide`:
`#print axioms` no debe mostrar ningun axioma de compilacion.

Coordenadas: si P0 guarda el vertice como (xu, xv, yu, yv) escalado por 52, P1
usa X = 2*xu, Y = 2*yv. `Cero` demuestra que xv = 0 e y.u = 0 para todo vertice,
asi que (X, Y) no pierde informacion, y `Mapeo` demuestra que la lista de
vertices es exactamente esa imagen.

En (X, Y) el producto cruz es un determinante entero. Su signo coincide con el
del cruz cartesiano porque X = 104*x e Y = 104*y/sqrt3 son reescalas positivas
fijas: el area queda multiplicada por una constante positiva.
-/

namespace HatP1

structure Pt where
  x : Int
  y : Int
deriving DecidableEq, Repr

def P (x y : Int) : Pt := ⟨x, y⟩

def cross (o a b : Pt) : Int :=
  (a.x - o.x) * (b.y - o.y) - (a.y - o.y) * (b.x - o.x)

def properCross (a b c d : Pt) : Bool :=
  let s1 := (cross a b c).sign
  let s2 := (cross a b d).sign
  let s3 := (cross c d a).sign
  let s4 := (cross c d b).sign
  s1 * s2 < 0 && s3 * s4 < 0

/-- Aristas de un poligono cerrado. `first` y `prev` se hilan para no perder la
arista de cierre al agotar la lista (perderla deja el area y el winding sobre una
cadena abierta, y el certificado se vuelve falso en silencio). -/
def edgesGo (first prev : Pt) : List Pt → List (Pt × Pt)
  | [] => [(prev, first)]
  | q :: rest => (prev, q) :: edgesGo first q rest

def edgesOf (l : List Pt) : List (Pt × Pt) :=
  match l with
  | [] => []
  | p :: rest => edgesGo p p rest

def origin : Pt := ⟨0, 0⟩

def area2 (l : List Pt) : Int :=
  (edgesOf l).foldl (fun acc e => acc + cross origin e.1 e.2) 0

def windStep (p : Pt) (e : Pt × Pt) : Int :=
  if e.1.y - p.y ≤ 0 then
    (if e.2.y - p.y > 0 then (if (cross e.1 e.2 p).sign > 0 then 1 else 0) else 0)
  else
    (if e.2.y - p.y ≤ 0 then (if (cross e.1 e.2 p).sign < 0 then -1 else 0) else 0)

def inside (p : Pt) (l : List Pt) : Bool :=
  (edgesOf l).foldl (fun acc e => acc + windStep p e) 0 != 0

structure Box where
  x0 : Int
  x1 : Int
  y0 : Int
  y1 : Int

def bbox (l : List Pt) : Box :=
  match l with
  | [] => ⟨0, 0, 0, 0⟩
  | p :: rest =>
    rest.foldl
      (fun (b : Box) q =>
        { x0 := if q.x < b.x0 then q.x else b.x0
          x1 := if b.x1 < q.x then q.x else b.x1
          y0 := if q.y < b.y0 then q.y else b.y0
          y1 := if b.y1 < q.y then q.y else b.y1 })
      { x0 := p.x, x1 := p.x, y0 := p.y, y1 := p.y }

structure Tile where
  verts : List Pt
  wit : Pt
deriving DecidableEq, Repr

def selfOK (t : Tile) : Bool :=
  decide (t.verts.length >= 3) && (area2 t.verts != 0) && inside t.wit t.verts

def pairOK (t s : Tile) : Bool :=
  let A := bbox t.verts
  let B := bbox s.verts
  if A.x1 < B.x0 || B.x1 < A.x0 || A.y1 < B.y0 || B.y1 < A.y0 then true
  else
    (edgesOf t.verts).all (fun e1 =>
      (edgesOf s.verts).all (fun e2 => properCross e1.1 e1.2 e2.1 e2.2 == false))
    && (inside t.wit s.verts == false) && (inside s.wit t.verts == false)

'''

EPILOGUE = r'''
end HatP1
'''


def integer_data(tiles, wits, den):
    def i(z):
        r = z * den
        assert Fraction(r).denominator == 1, (z, den)
        return int(r)

    pts = []
    for t in tiles:
        row = []
        for p in t:
            assert p.x.v == 0 and p.y.u == 0, ("vertice con componente mixta", p)
            row.append((2 * i(p.x.u), 2 * i(p.y.v)))
        pts.append(row)
    ws = []
    for w in wits:
        assert w.x.v == 0 and w.y.u == 0, ("testigo con componente mixta", w)
        ws.append((2 * i(w.x.u), 2 * i(w.y.v)))
    return pts, ws


# ---------------------------------------------------------------- modelo entero

def _cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def _sg(x):
    return (x > 0) - (x < 0)


def _proper_cross(a, b, c, d):
    s1, s2 = _sg(_cross(a, b, c)), _sg(_cross(a, b, d))
    s3, s4 = _sg(_cross(c, d, a)), _sg(_cross(c, d, b))
    return s1 * s2 < 0 and s3 * s4 < 0


def _edges(poly):
    n = len(poly)
    return [(poly[k], poly[(k + 1) % n]) for k in range(n)]


def _inside(p, poly):
    w = 0
    for (a, b) in _edges(poly):
        if a[1] - p[1] <= 0:
            if b[1] - p[1] > 0 and _sg(_cross(a, b, p)) > 0:
                w += 1
        else:
            if b[1] - p[1] <= 0 and _sg(_cross(a, b, p)) < 0:
                w -= 1
    return w != 0


def _bbox(poly):
    xs = [q[0] for q in poly]
    ys = [q[1] for q in poly]
    return (min(xs), max(xs), min(ys), max(ys))


def _pair_ok(A, wa, B, wb):
    a, b = _bbox(A), _bbox(B)
    if a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or b[3] < a[2]:
        return True
    for e1 in _edges(A):
        for e2 in _edges(B):
            if _proper_cross(e1[0], e1[1], e2[0], e2[1]):
                return False
    return not _inside(wa, B) and not _inside(wb, A)


def verificar_modelo(pts, ws):
    n = len(pts)
    print(f"modelo entero    : {n} tiles, {sum(len(p) for p in pts)} vertices")
    for i, p in enumerate(pts):
        if len(p) < 3 or _sg(_area2(p)) == 0 or not _inside(ws[i], p):
            print(f"  FALLA selfOK tile {i}")
            return False
    malos = 0
    for i in range(n):
        for j in range(i + 1, n):
            if not _pair_ok(pts[i], ws[i], pts[j], ws[j]):
                malos += 1
                if malos <= 3:
                    print(f"  FALLA pairOK {i},{j}")
    print(f"pares malos      : {malos}")
    return malos == 0


def _area2(poly):
    s = 0
    o = (0, 0)
    for (a, b) in _edges(poly):
        s += _cross(o, a, b)
    return s


def falsador(pts, ws):
    """Mueve un vertice de un solo sombrero: el certificado debe romperse."""
    i = 0
    j = next(k for k in range(1, len(pts)) if _bbox_overlap(_bbox(pts[0]), _bbox(pts[k])))
    roto = [list(p) for p in pts[i]]
    roto[2] = (roto[2][0] + 60, roto[2][1] + 60)
    malo = not _pair_ok(roto, ws[i], pts[j], ws[j])
    print(f"falsador         : desplazado 1 vertice de t{i} hacia t{j} -> pairOK={not malo}")
    return malo


def _bbox_overlap(a, b):
    return not (a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or b[3] < a[2])


# ------------------------------------------------------------------- emision

def emit(pts, ws):
    def ip(v):
        return f"({v})"

    lines = [PRELUDE, ""]
    for i, (poly, w) in enumerate(zip(pts, ws)):
        body = ",\n      ".join(f"P {ip(x)} {ip(y)}" for x, y in poly)
        lines.append(f"def t{i} : Tile := {{")
        lines.append(f"  verts := [")
        lines.append(f"      {body}]")
        lines.append(f"  wit := P {ip(w[0])} {ip(w[1])} }}")
    lines.append("")
    names = ",\n  ".join(f"t{i}" for i in range(len(pts)))
    lines.append(f"def tilesL : List Tile := [\n  {names}]")
    lines.append("")

    lines.append("/-- Puente con P0: (X, Y) = (2*xu, 2*yv), sin perdida de informacion. -/")
    lines.append("def toXY (p : HatP0.Pt) : Pt := ⟨2 * p.x.u, 2 * p.y.v⟩")
    lines.append("")
    lines.append("def Mapeo : Prop :=")
    lines.append("  (HatP0.tiles.map (fun t => t.verts.map toXY)) =")
    lines.append("    (tilesL.map (fun t => t.verts))")
    lines.append("theorem mapeo : Mapeo := by unfold Mapeo; decide")
    lines.append("")
    lines.append("/-- Ningun vertice de P0 tiene componente sqrt3 en x ni racional en y. -/")
    lines.append("def Cero : Prop :=")
    lines.append("  (HatP0.tiles.all (fun t => t.verts.all "
                 "(fun p => p.x.v == 0 && p.y.u == 0))) = true")
    lines.append("theorem cero : Cero := by unfold Cero; decide")
    lines.append("")

    lines.append("set_option maxRecDepth 4000000")
    lines.append("set_option maxHeartbeats 0")
    lines.append("")
    selfs = " &&\n  ".join(f"selfOK t{i}" for i in range(len(pts)))
    lines.append(f"def Selfs : Prop := (\n  {selfs}) = true")
    lines.append("theorem selfs : Selfs := by unfold Selfs; decide")
    lines.append("")

    pairs = [(i, j) for i in range(len(pts)) for j in range(i + 1, len(pts))]
    batches = [pairs[k:k + BATCH] for k in range(0, len(pairs), BATCH)]
    for bi, b in enumerate(batches):
        chain = " &&\n  ".join(f"pairOK t{i} t{j}" for i, j in b)
        lines.append(f"def Q{bi} : Prop := (\n  {chain}) = true")
        lines.append(f"theorem q{bi} : Q{bi} := by unfold Q{bi}; decide")
    lines.append("")

    conj = " ∧ ".join(["Selfs"] + [f"Q{i}" for i in range(len(batches))])
    proofs = ", ".join(["selfs"] + [f"q{i}" for i in range(len(batches))])
    lines.append("/-- Los 77 sombreros tienen interiores disjuntos dos a dos. -/")
    lines.append(f"def Disjuntos : Prop :=\n  {conj}")
    lines.append(f"theorem patch_disjoint_kernel : Disjuntos := by\n  exact ⟨{proofs}⟩")
    lines.append("")
    lines.append("theorem puente : Mapeo ∧ Cero := ⟨mapeo, cero⟩")
    lines.append("")
    lines.append("#print axioms HatP1.patch_disjoint_kernel")
    lines.append("#print axioms HatP1.puente")
    lines.append(EPILOGUE)

    os.makedirs(os.path.dirname(TARGET), exist_ok=True)
    with open(TARGET, "w") as fh:
        fh.write("\n".join(lines))
    print(f"escrito          : {TARGET} ({os.path.getsize(TARGET)} B, "
          f"{len(lines)} lineas, {len(batches)} lotes)")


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
        print("RC 1: el parche no verifica en aritmetica exacta; no se emite nada.")
        return 1
    den = 1
    for p in tiles:
        for q in p:
            for z in (q.x.u, q.x.v, q.y.u, q.y.v):
                den = lcm(den, Fraction(z).denominator)
    for w in wits:
        for z in (w.x.u, w.x.v, w.y.u, w.y.v):
            den = lcm(den, Fraction(z).denominator)
    pts, ws = integer_data(tiles, wits, den)
    if do_v:
        print(f"escala           : denominador {den}")
        if not verificar_modelo(pts, ws):
            print("RC 1: el modelo entero no certifica la disjuncion.")
            return 1
        if not falsador(pts, ws):
            print("RC 1: el certificado no es falsable; no vale como prueba.")
            return 1
    if do_e:
        emit(pts, ws)
    return 0


if __name__ == "__main__":
    sys.exit(main())
