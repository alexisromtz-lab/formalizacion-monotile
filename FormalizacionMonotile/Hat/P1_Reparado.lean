import FormalizacionMonotile.Hat.P0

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


-- fichas: las 76 de Hat.P0, mas la 57 reinsertada
abbrev t0 : Tile := HatP0.t0
abbrev t1 : Tile := HatP0.t1
abbrev t2 : Tile := HatP0.t2
abbrev t3 : Tile := HatP0.t3
abbrev t4 : Tile := HatP0.t4
abbrev t5 : Tile := HatP0.t5
abbrev t6 : Tile := HatP0.t6
abbrev t7 : Tile := HatP0.t7
abbrev t8 : Tile := HatP0.t8
abbrev t9 : Tile := HatP0.t9
abbrev t10 : Tile := HatP0.t10
abbrev t11 : Tile := HatP0.t11
abbrev t12 : Tile := HatP0.t12
abbrev t13 : Tile := HatP0.t13
abbrev t14 : Tile := HatP0.t14
abbrev t15 : Tile := HatP0.t15
abbrev t16 : Tile := HatP0.t16
abbrev t17 : Tile := HatP0.t17
abbrev t18 : Tile := HatP0.t18
abbrev t19 : Tile := HatP0.t19
abbrev t20 : Tile := HatP0.t20
abbrev t21 : Tile := HatP0.t21
abbrev t22 : Tile := HatP0.t22
abbrev t23 : Tile := HatP0.t23
abbrev t24 : Tile := HatP0.t24
abbrev t25 : Tile := HatP0.t25
abbrev t26 : Tile := HatP0.t26
abbrev t27 : Tile := HatP0.t27
abbrev t28 : Tile := HatP0.t28
abbrev t29 : Tile := HatP0.t29
abbrev t30 : Tile := HatP0.t30
abbrev t31 : Tile := HatP0.t31
abbrev t32 : Tile := HatP0.t32
abbrev t33 : Tile := HatP0.t33
abbrev t34 : Tile := HatP0.t34
abbrev t35 : Tile := HatP0.t35
abbrev t36 : Tile := HatP0.t36
abbrev t37 : Tile := HatP0.t37
abbrev t38 : Tile := HatP0.t38
abbrev t39 : Tile := HatP0.t39
abbrev t40 : Tile := HatP0.t40
abbrev t41 : Tile := HatP0.t41
abbrev t42 : Tile := HatP0.t42
abbrev t43 : Tile := HatP0.t43
abbrev t44 : Tile := HatP0.t44
abbrev t45 : Tile := HatP0.t45
abbrev t46 : Tile := HatP0.t46
abbrev t47 : Tile := HatP0.t47
abbrev t48 : Tile := HatP0.t48
abbrev t49 : Tile := HatP0.t49
abbrev t50 : Tile := HatP0.t50
abbrev t51 : Tile := HatP0.t51
abbrev t52 : Tile := HatP0.t52
abbrev t53 : Tile := HatP0.t53
abbrev t54 : Tile := HatP0.t54
abbrev t55 : Tile := HatP0.t55
abbrev t56 : Tile := HatP0.t56
def t57 : Tile := {
  verts := [
      P (689) (78) (-52) (-65),
      P (650) (78) (-52) (-52),
      P (637) (78) (-52) (-65),
      P (663) (78) (-52) (-91),
      P (689) (78) (-52) (-91),
      P (689) (78) (-52) (-117),
      P (728) (78) (-52) (-130),
      P (741) (78) (-52) (-117),
      P (728) (78) (-52) (-104),
      P (767) (78) (-52) (-91),
      P (767) (78) (-52) (-65),
      P (741) (78) (-52) (-65),
      P (728) (78) (-52) (-52)]
  wit := P (709) (78) (-52) (-85) }
abbrev t58 : Tile := HatP0.t58
abbrev t59 : Tile := HatP0.t59
abbrev t60 : Tile := HatP0.t60
abbrev t61 : Tile := HatP0.t61
abbrev t62 : Tile := HatP0.t62
abbrev t63 : Tile := HatP0.t63
abbrev t64 : Tile := HatP0.t64
abbrev t65 : Tile := HatP0.t65
abbrev t66 : Tile := HatP0.t66
abbrev t67 : Tile := HatP0.t67
abbrev t68 : Tile := HatP0.t68
abbrev t69 : Tile := HatP0.t69
abbrev t70 : Tile := HatP0.t70
abbrev t71 : Tile := HatP0.t71
abbrev t72 : Tile := HatP0.t72
abbrev t73 : Tile := HatP0.t73
abbrev t74 : Tile := HatP0.t74
abbrev t75 : Tile := HatP0.t75
abbrev t76 : Tile := HatP0.t76

def tiles : List Tile := [
  t0,
  t1,
  t2,
  t3,
  t4,
  t5,
  t6,
  t7,
  t8,
  t9,
  t10,
  t11,
  t12,
  t13,
  t14,
  t15,
  t16,
  t17,
  t18,
  t19,
  t20,
  t21,
  t22,
  t23,
  t24,
  t25,
  t26,
  t27,
  t28,
  t29,
  t30,
  t31,
  t32,
  t33,
  t34,
  t35,
  t36,
  t37,
  t38,
  t39,
  t40,
  t41,
  t42,
  t43,
  t44,
  t45,
  t46,
  t47,
  t48,
  t49,
  t50,
  t51,
  t52,
  t53,
  t54,
  t55,
  t56,
  t57,
  t58,
  t59,
  t60,
  t61,
  t62,
  t63,
  t64,
  t65,
  t66,
  t67,
  t68,
  t69,
  t70,
  t71,
  t72,
  t73,
  t74,
  t75,
  t76
]

-- una caja y una lista de aristas por ficha: 77 calculos
theorem bbox_t0 : bbox t0.verts = ⟨⟨-26, 0⟩, ⟨91, 0⟩, ⟨0, 0⟩, ⟨0, 78⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t1 : bbox t1.verts = ⟨⟨130, 0⟩, ⟨247, 0⟩, ⟨0, 0⟩, ⟨0, 78⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t2 : bbox t2.verts = ⟨⟨52, 0⟩, ⟨182, 0⟩, ⟨0, 65⟩, ⟨0, 143⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t3 : bbox t3.verts = ⟨⟨52, 0⟩, ⟨169, 0⟩, ⟨0, 0⟩, ⟨0, 78⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t4 : bbox t4.verts = ⟨⟨91, 0⟩, ⟨247, 0⟩, ⟨0, -52⟩, ⟨0, 13⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t5 : bbox t5.verts = ⟨⟨0, 0⟩, ⟨130, 0⟩, ⟨0, -65⟩, ⟨0, 13⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t6 : bbox t6.verts = ⟨⟨78, 0⟩, ⟨208, 0⟩, ⟨0, -195⟩, ⟨0, -117⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t7 : bbox t7.verts = ⟨⟨156, 0⟩, ⟨286, 0⟩, ⟨0, -117⟩, ⟨0, -39⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t8 : bbox t8.verts = ⟨⟨13, 0⟩, ⟨169, 0⟩, ⟨0, -117⟩, ⟨0, -52⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t9 : bbox t9.verts = ⟨⟨91, 0⟩, ⟨247, 0⟩, ⟨0, -130⟩, ⟨0, -65⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t10 : bbox t10.verts = ⟨⟨247, 0⟩, ⟨364, 0⟩, ⟨0, -156⟩, ⟨0, -78⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t11 : bbox t11.verts = ⟨⟨169, 0⟩, ⟨325, 0⟩, ⟨0, -182⟩, ⟨0, -117⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t12 : bbox t12.verts = ⟨⟨403, 0⟩, ⟨559, 0⟩, ⟨0, -208⟩, ⟨0, -143⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t13 : bbox t13.verts = ⟨⟨325, 0⟩, ⟨481, 0⟩, ⟨0, -130⟩, ⟨0, -65⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t14 : bbox t14.verts = ⟨⟨286, 0⟩, ⟨403, 0⟩, ⟨0, -208⟩, ⟨0, -130⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t15 : bbox t15.verts = ⟨⟨364, 0⟩, ⟨494, 0⟩, ⟨0, -195⟩, ⟨0, -117⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t16 : bbox t16.verts = ⟨⟨403, 0⟩, ⟨559, 0⟩, ⟨0, -260⟩, ⟨0, -195⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t17 : bbox t17.verts = ⟨⟨312, 0⟩, ⟨442, 0⟩, ⟨0, -273⟩, ⟨0, -195⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t18 : bbox t18.verts = ⟨⟨-104, 0⟩, ⟨13, 0⟩, ⟨0, 26⟩, ⟨0, 104⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t19 : bbox t19.verts = ⟨⟨-65, 0⟩, ⟨91, 0⟩, ⟨0, 65⟩, ⟨0, 130⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t20 : bbox t20.verts = ⟨⟨0, 0⟩, ⟨130, 0⟩, ⟨0, -221⟩, ⟨0, -143⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t21 : bbox t21.verts = ⟨⟨-26, 0⟩, ⟨91, 0⟩, ⟨0, -156⟩, ⟨0, -78⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t22 : bbox t22.verts = ⟨⟨325, 0⟩, ⟨481, 0⟩, ⟨0, -78⟩, ⟨0, -13⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t23 : bbox t23.verts = ⟨⟨234, 0⟩, ⟨364, 0⟩, ⟨0, -91⟩, ⟨0, -13⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t24 : bbox t24.verts = ⟨⟨208, 0⟩, ⟨325, 0⟩, ⟨0, -26⟩, ⟨0, 52⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t25 : bbox t25.verts = ⟨⟨364, 0⟩, ⟨481, 0⟩, ⟨0, -26⟩, ⟨0, 52⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t26 : bbox t26.verts = ⟨⟨286, 0⟩, ⟨416, 0⟩, ⟨0, 39⟩, ⟨0, 117⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t27 : bbox t27.verts = ⟨⟨286, 0⟩, ⟨403, 0⟩, ⟨0, -26⟩, ⟨0, 52⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t28 : bbox t28.verts = ⟨⟨390, 0⟩, ⟨520, 0⟩, ⟨0, 13⟩, ⟨0, 91⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t29 : bbox t29.verts = ⟨⟨364, 0⟩, ⟨481, 0⟩, ⟨0, 78⟩, ⟨0, 156⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t30 : bbox t30.verts = ⟨⟨403, 0⟩, ⟨559, 0⟩, ⟨0, 117⟩, ⟨0, 182⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t31 : bbox t31.verts = ⟨⟨481, 0⟩, ⟨637, 0⟩, ⟨0, 39⟩, ⟨0, 104⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t32 : bbox t32.verts = ⟨⟨559, 0⟩, ⟨676, 0⟩, ⟨0, 104⟩, ⟨0, 182⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t33 : bbox t33.verts = ⟨⟨468, 0⟩, ⟨598, 0⟩, ⟨0, 91⟩, ⟨0, 169⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t34 : bbox t34.verts = ⟨⟨403, 0⟩, ⟨559, 0⟩, ⟨0, 169⟩, ⟨0, 234⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t35 : bbox t35.verts = ⟨⟨520, 0⟩, ⟨650, 0⟩, ⟨0, 169⟩, ⟨0, 247⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t36 : bbox t36.verts = ⟨⟨442, 0⟩, ⟨572, 0⟩, ⟨0, 299⟩, ⟨0, 377⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t37 : bbox t37.verts = ⟨⟨364, 0⟩, ⟨494, 0⟩, ⟨0, 221⟩, ⟨0, 299⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t38 : bbox t38.verts = ⟨⟨481, 0⟩, ⟨637, 0⟩, ⟨0, 234⟩, ⟨0, 299⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t39 : bbox t39.verts = ⟨⟨403, 0⟩, ⟨559, 0⟩, ⟨0, 247⟩, ⟨0, 312⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t40 : bbox t40.verts = ⟨⟨286, 0⟩, ⟨403, 0⟩, ⟨0, 260⟩, ⟨0, 338⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t41 : bbox t41.verts = ⟨⟨325, 0⟩, ⟨481, 0⟩, ⟨0, 299⟩, ⟨0, 364⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t42 : bbox t42.verts = ⟨⟨286, 0⟩, ⟨416, 0⟩, ⟨0, 195⟩, ⟨0, 273⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t43 : bbox t43.verts = ⟨⟨325, 0⟩, ⟨442, 0⟩, ⟨0, 130⟩, ⟨0, 208⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t44 : bbox t44.verts = ⟨⟨208, 0⟩, ⟨338, 0⟩, ⟨0, 169⟩, ⟨0, 247⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t45 : bbox t45.verts = ⟨⟨130, 0⟩, ⟨260, 0⟩, ⟨0, 91⟩, ⟨0, 169⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t46 : bbox t46.verts = ⟨⟨247, 0⟩, ⟨403, 0⟩, ⟨0, 104⟩, ⟨0, 169⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t47 : bbox t47.verts = ⟨⟨169, 0⟩, ⟨325, 0⟩, ⟨0, 117⟩, ⟨0, 182⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t48 : bbox t48.verts = ⟨⟨442, 0⟩, ⟨559, 0⟩, ⟨0, -52⟩, ⟨0, 26⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t49 : bbox t49.verts = ⟨⟨481, 0⟩, ⟨637, 0⟩, ⟨0, -13⟩, ⟨0, 52⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t50 : bbox t50.verts = ⟨⟨598, 0⟩, ⟨728, 0⟩, ⟨0, -13⟩, ⟨0, 65⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t51 : bbox t51.verts = ⟨⟨520, 0⟩, ⟨650, 0⟩, ⟨0, -91⟩, ⟨0, -13⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t52 : bbox t52.verts = ⟨⟨637, 0⟩, ⟨793, 0⟩, ⟨0, -78⟩, ⟨0, -13⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t53 : bbox t53.verts = ⟨⟨559, 0⟩, ⟨715, 0⟩, ⟨0, -65⟩, ⟨0, 0⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t54 : bbox t54.verts = ⟨⟨559, 0⟩, ⟨715, 0⟩, ⟨0, -143⟩, ⟨0, -78⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t55 : bbox t55.verts = ⟨⟨676, 0⟩, ⟨806, 0⟩, ⟨0, -143⟩, ⟨0, -65⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t56 : bbox t56.verts = ⟨⟨624, 0⟩, ⟨754, 0⟩, ⟨0, -273⟩, ⟨0, -195⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t57 : bbox t57.verts = ⟨⟨637, 78⟩, ⟨767, 78⟩, ⟨-52, -130⟩, ⟨-52, -52⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t58 : bbox t58.verts = ⟨⟨559, 0⟩, ⟨715, 0⟩, ⟨0, -195⟩, ⟨0, -130⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t59 : bbox t59.verts = ⟨⟨637, 0⟩, ⟨793, 0⟩, ⟨0, -208⟩, ⟨0, -143⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t60 : bbox t60.verts = ⟨⟨546, 0⟩, ⟨676, 0⟩, ⟨0, -299⟩, ⟨0, -221⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t61 : bbox t61.verts = ⟨⟨520, 0⟩, ⟨637, 0⟩, ⟨0, -234⟩, ⟨0, -156⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t62 : bbox t62.verts = ⟨⟨793, 0⟩, ⟨910, 0⟩, ⟨0, -234⟩, ⟨0, -156⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t63 : bbox t63.verts = ⟨⟨715, 0⟩, ⟨871, 0⟩, ⟨0, -260⟩, ⟨0, -195⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t64 : bbox t64.verts = ⟨⟨949, 0⟩, ⟨1105, 0⟩, ⟨0, -286⟩, ⟨0, -221⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t65 : bbox t65.verts = ⟨⟨871, 0⟩, ⟨1027, 0⟩, ⟨0, -208⟩, ⟨0, -143⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t66 : bbox t66.verts = ⟨⟨832, 0⟩, ⟨949, 0⟩, ⟨0, -286⟩, ⟨0, -208⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t67 : bbox t67.verts = ⟨⟨910, 0⟩, ⟨1040, 0⟩, ⟨0, -273⟩, ⟨0, -195⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t68 : bbox t68.verts = ⟨⟨949, 0⟩, ⟨1105, 0⟩, ⟨0, -338⟩, ⟨0, -273⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t69 : bbox t69.verts = ⟨⟨858, 0⟩, ⟨988, 0⟩, ⟨0, -351⟩, ⟨0, -273⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t70 : bbox t70.verts = ⟨⟨988, 0⟩, ⟨1118, 0⟩, ⟨0, -195⟩, ⟨0, -117⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t71 : bbox t71.verts = ⟨⟨1027, 0⟩, ⟨1144, 0⟩, ⟨0, -260⟩, ⟨0, -182⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t72 : bbox t72.verts = ⟨⟨52, 0⟩, ⟨169, 0⟩, ⟨0, 130⟩, ⟨0, 208⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t73 : bbox t73.verts = ⟨⟨91, 0⟩, ⟨247, 0⟩, ⟨0, 169⟩, ⟨0, 234⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t74 : bbox t74.verts = ⟨⟨169, 0⟩, ⟨325, 0⟩, ⟨0, 39⟩, ⟨0, 104⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t75 : bbox t75.verts = ⟨⟨442, 0⟩, ⟨572, 0⟩, ⟨0, -117⟩, ⟨0, -39⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem bbox_t76 : bbox t76.verts = ⟨⟨481, 0⟩, ⟨598, 0⟩, ⟨0, -182⟩, ⟨0, -104⟩⟩ :=
  box_eq_mkP (by decide) (by decide) (by decide) (by decide)
theorem edges_t0 : edgesOf t0.verts = [
    (P (52) (0) (0) (52), P (52) (0) (0) (78)),
    (P (52) (0) (0) (78), P (26) (0) (0) (78)),
    (P (26) (0) (0) (78), P (0) (0) (0) (52)),
    (P (0) (0) (0) (52), P (13) (0) (0) (39)),
    (P (13) (0) (0) (39), P (-26) (0) (0) (26)),
    (P (-26) (0) (0) (26), P (-26) (0) (0) (0)),
    (P (-26) (0) (0) (0), P (0) (0) (0) (0)),
    (P (0) (0) (0) (0), P (13) (0) (0) (13)),
    (P (13) (0) (0) (13), P (52) (0) (0) (0)),
    (P (52) (0) (0) (0), P (91) (0) (0) (13)),
    (P (91) (0) (0) (13), P (78) (0) (0) (26)),
    (P (78) (0) (0) (26), P (91) (0) (0) (39)),
    (P (91) (0) (0) (39), P (52) (0) (0) (52))] := by decide
theorem edges_t1 : edgesOf t1.verts = [
    (P (208) (0) (0) (52), P (208) (0) (0) (78)),
    (P (208) (0) (0) (78), P (182) (0) (0) (78)),
    (P (182) (0) (0) (78), P (156) (0) (0) (52)),
    (P (156) (0) (0) (52), P (169) (0) (0) (39)),
    (P (169) (0) (0) (39), P (130) (0) (0) (26)),
    (P (130) (0) (0) (26), P (130) (0) (0) (0)),
    (P (130) (0) (0) (0), P (156) (0) (0) (0)),
    (P (156) (0) (0) (0), P (169) (0) (0) (13)),
    (P (169) (0) (0) (13), P (208) (0) (0) (0)),
    (P (208) (0) (0) (0), P (247) (0) (0) (13)),
    (P (247) (0) (0) (13), P (234) (0) (0) (26)),
    (P (234) (0) (0) (26), P (247) (0) (0) (39)),
    (P (247) (0) (0) (39), P (208) (0) (0) (52))] := by decide
theorem edges_t2 : edgesOf t2.verts = [
    (P (130) (0) (0) (78), P (169) (0) (0) (65)),
    (P (169) (0) (0) (65), P (182) (0) (0) (78)),
    (P (182) (0) (0) (78), P (156) (0) (0) (104)),
    (P (156) (0) (0) (104), P (130) (0) (0) (104)),
    (P (130) (0) (0) (104), P (130) (0) (0) (130)),
    (P (130) (0) (0) (130), P (91) (0) (0) (143)),
    (P (91) (0) (0) (143), P (78) (0) (0) (130)),
    (P (78) (0) (0) (130), P (91) (0) (0) (117)),
    (P (91) (0) (0) (117), P (52) (0) (0) (104)),
    (P (52) (0) (0) (104), P (52) (0) (0) (78)),
    (P (52) (0) (0) (78), P (78) (0) (0) (78)),
    (P (78) (0) (0) (78), P (91) (0) (0) (65)),
    (P (91) (0) (0) (65), P (130) (0) (0) (78))] := by decide
theorem edges_t3 : edgesOf t3.verts = [
    (P (130) (0) (0) (26), P (130) (0) (0) (0)),
    (P (130) (0) (0) (0), P (104) (0) (0) (0)),
    (P (104) (0) (0) (0), P (78) (0) (0) (26)),
    (P (78) (0) (0) (26), P (91) (0) (0) (39)),
    (P (91) (0) (0) (39), P (52) (0) (0) (52)),
    (P (52) (0) (0) (52), P (52) (0) (0) (78)),
    (P (52) (0) (0) (78), P (78) (0) (0) (78)),
    (P (78) (0) (0) (78), P (91) (0) (0) (65)),
    (P (91) (0) (0) (65), P (130) (0) (0) (78)),
    (P (130) (0) (0) (78), P (169) (0) (0) (65)),
    (P (169) (0) (0) (65), P (156) (0) (0) (52)),
    (P (156) (0) (0) (52), P (169) (0) (0) (39)),
    (P (169) (0) (0) (39), P (130) (0) (0) (26))] := by decide
theorem edges_t4 : edgesOf t4.verts = [
    (P (130) (0) (0) (-26), P (91) (0) (0) (-39)),
    (P (91) (0) (0) (-39), P (104) (0) (0) (-52)),
    (P (104) (0) (0) (-52), P (156) (0) (0) (-52)),
    (P (156) (0) (0) (-52), P (169) (0) (0) (-39)),
    (P (169) (0) (0) (-39), P (208) (0) (0) (-52)),
    (P (208) (0) (0) (-52), P (247) (0) (0) (-39)),
    (P (247) (0) (0) (-39), P (234) (0) (0) (-26)),
    (P (234) (0) (0) (-26), P (208) (0) (0) (-26)),
    (P (208) (0) (0) (-26), P (208) (0) (0) (0)),
    (P (208) (0) (0) (0), P (169) (0) (0) (13)),
    (P (169) (0) (0) (13), P (156) (0) (0) (0)),
    (P (156) (0) (0) (0), P (130) (0) (0) (0)),
    (P (130) (0) (0) (0), P (130) (0) (0) (-26))] := by decide
theorem edges_t5 : edgesOf t5.verts = [
    (P (52) (0) (0) (0), P (13) (0) (0) (13)),
    (P (13) (0) (0) (13), P (0) (0) (0) (0)),
    (P (0) (0) (0) (0), P (26) (0) (0) (-26)),
    (P (26) (0) (0) (-26), P (52) (0) (0) (-26)),
    (P (52) (0) (0) (-26), P (52) (0) (0) (-52)),
    (P (52) (0) (0) (-52), P (91) (0) (0) (-65)),
    (P (91) (0) (0) (-65), P (104) (0) (0) (-52)),
    (P (104) (0) (0) (-52), P (91) (0) (0) (-39)),
    (P (91) (0) (0) (-39), P (130) (0) (0) (-26)),
    (P (130) (0) (0) (-26), P (130) (0) (0) (0)),
    (P (130) (0) (0) (0), P (104) (0) (0) (0)),
    (P (104) (0) (0) (0), P (91) (0) (0) (13)),
    (P (91) (0) (0) (13), P (52) (0) (0) (0))] := by decide
theorem edges_t6 : edgesOf t6.verts = [
    (P (130) (0) (0) (-130), P (91) (0) (0) (-117)),
    (P (91) (0) (0) (-117), P (78) (0) (0) (-130)),
    (P (78) (0) (0) (-130), P (104) (0) (0) (-156)),
    (P (104) (0) (0) (-156), P (130) (0) (0) (-156)),
    (P (130) (0) (0) (-156), P (130) (0) (0) (-182)),
    (P (130) (0) (0) (-182), P (169) (0) (0) (-195)),
    (P (169) (0) (0) (-195), P (182) (0) (0) (-182)),
    (P (182) (0) (0) (-182), P (169) (0) (0) (-169)),
    (P (169) (0) (0) (-169), P (208) (0) (0) (-156)),
    (P (208) (0) (0) (-156), P (208) (0) (0) (-130)),
    (P (208) (0) (0) (-130), P (182) (0) (0) (-130)),
    (P (182) (0) (0) (-130), P (169) (0) (0) (-117)),
    (P (169) (0) (0) (-117), P (130) (0) (0) (-130))] := by decide
theorem edges_t7 : edgesOf t7.verts = [
    (P (208) (0) (0) (-52), P (169) (0) (0) (-39)),
    (P (169) (0) (0) (-39), P (156) (0) (0) (-52)),
    (P (156) (0) (0) (-52), P (182) (0) (0) (-78)),
    (P (182) (0) (0) (-78), P (208) (0) (0) (-78)),
    (P (208) (0) (0) (-78), P (208) (0) (0) (-104)),
    (P (208) (0) (0) (-104), P (247) (0) (0) (-117)),
    (P (247) (0) (0) (-117), P (260) (0) (0) (-104)),
    (P (260) (0) (0) (-104), P (247) (0) (0) (-91)),
    (P (247) (0) (0) (-91), P (286) (0) (0) (-78)),
    (P (286) (0) (0) (-78), P (286) (0) (0) (-52)),
    (P (286) (0) (0) (-52), P (260) (0) (0) (-52)),
    (P (260) (0) (0) (-52), P (247) (0) (0) (-39)),
    (P (247) (0) (0) (-39), P (208) (0) (0) (-52))] := by decide
theorem edges_t8 : edgesOf t8.verts = [
    (P (130) (0) (0) (-78), P (169) (0) (0) (-65)),
    (P (169) (0) (0) (-65), P (156) (0) (0) (-52)),
    (P (156) (0) (0) (-52), P (104) (0) (0) (-52)),
    (P (104) (0) (0) (-52), P (91) (0) (0) (-65)),
    (P (91) (0) (0) (-65), P (52) (0) (0) (-52)),
    (P (52) (0) (0) (-52), P (13) (0) (0) (-65)),
    (P (13) (0) (0) (-65), P (26) (0) (0) (-78)),
    (P (26) (0) (0) (-78), P (52) (0) (0) (-78)),
    (P (52) (0) (0) (-78), P (52) (0) (0) (-104)),
    (P (52) (0) (0) (-104), P (91) (0) (0) (-117)),
    (P (91) (0) (0) (-117), P (104) (0) (0) (-104)),
    (P (104) (0) (0) (-104), P (130) (0) (0) (-104)),
    (P (130) (0) (0) (-104), P (130) (0) (0) (-78))] := by decide
theorem edges_t9 : edgesOf t9.verts = [
    (P (208) (0) (0) (-104), P (247) (0) (0) (-117)),
    (P (247) (0) (0) (-117), P (234) (0) (0) (-130)),
    (P (234) (0) (0) (-130), P (182) (0) (0) (-130)),
    (P (182) (0) (0) (-130), P (169) (0) (0) (-117)),
    (P (169) (0) (0) (-117), P (130) (0) (0) (-130)),
    (P (130) (0) (0) (-130), P (91) (0) (0) (-117)),
    (P (91) (0) (0) (-117), P (104) (0) (0) (-104)),
    (P (104) (0) (0) (-104), P (130) (0) (0) (-104)),
    (P (130) (0) (0) (-104), P (130) (0) (0) (-78)),
    (P (130) (0) (0) (-78), P (169) (0) (0) (-65)),
    (P (169) (0) (0) (-65), P (182) (0) (0) (-78)),
    (P (182) (0) (0) (-78), P (208) (0) (0) (-78)),
    (P (208) (0) (0) (-78), P (208) (0) (0) (-104))] := by decide
theorem edges_t10 : edgesOf t10.verts = [
    (P (286) (0) (0) (-130), P (286) (0) (0) (-156)),
    (P (286) (0) (0) (-156), P (312) (0) (0) (-156)),
    (P (312) (0) (0) (-156), P (338) (0) (0) (-130)),
    (P (338) (0) (0) (-130), P (325) (0) (0) (-117)),
    (P (325) (0) (0) (-117), P (364) (0) (0) (-104)),
    (P (364) (0) (0) (-104), P (364) (0) (0) (-78)),
    (P (364) (0) (0) (-78), P (338) (0) (0) (-78)),
    (P (338) (0) (0) (-78), P (325) (0) (0) (-91)),
    (P (325) (0) (0) (-91), P (286) (0) (0) (-78)),
    (P (286) (0) (0) (-78), P (247) (0) (0) (-91)),
    (P (247) (0) (0) (-91), P (260) (0) (0) (-104)),
    (P (260) (0) (0) (-104), P (247) (0) (0) (-117)),
    (P (247) (0) (0) (-117), P (286) (0) (0) (-130))] := by decide
theorem edges_t11 : edgesOf t11.verts = [
    (P (208) (0) (0) (-156), P (169) (0) (0) (-169)),
    (P (169) (0) (0) (-169), P (182) (0) (0) (-182)),
    (P (182) (0) (0) (-182), P (234) (0) (0) (-182)),
    (P (234) (0) (0) (-182), P (247) (0) (0) (-169)),
    (P (247) (0) (0) (-169), P (286) (0) (0) (-182)),
    (P (286) (0) (0) (-182), P (325) (0) (0) (-169)),
    (P (325) (0) (0) (-169), P (312) (0) (0) (-156)),
    (P (312) (0) (0) (-156), P (286) (0) (0) (-156)),
    (P (286) (0) (0) (-156), P (286) (0) (0) (-130)),
    (P (286) (0) (0) (-130), P (247) (0) (0) (-117)),
    (P (247) (0) (0) (-117), P (234) (0) (0) (-130)),
    (P (234) (0) (0) (-130), P (208) (0) (0) (-130)),
    (P (208) (0) (0) (-130), P (208) (0) (0) (-156))] := by decide
theorem edges_t12 : edgesOf t12.verts = [
    (P (442) (0) (0) (-182), P (403) (0) (0) (-195)),
    (P (403) (0) (0) (-195), P (416) (0) (0) (-208)),
    (P (416) (0) (0) (-208), P (468) (0) (0) (-208)),
    (P (468) (0) (0) (-208), P (481) (0) (0) (-195)),
    (P (481) (0) (0) (-195), P (520) (0) (0) (-208)),
    (P (520) (0) (0) (-208), P (559) (0) (0) (-195)),
    (P (559) (0) (0) (-195), P (546) (0) (0) (-182)),
    (P (546) (0) (0) (-182), P (520) (0) (0) (-182)),
    (P (520) (0) (0) (-182), P (520) (0) (0) (-156)),
    (P (520) (0) (0) (-156), P (481) (0) (0) (-143)),
    (P (481) (0) (0) (-143), P (468) (0) (0) (-156)),
    (P (468) (0) (0) (-156), P (442) (0) (0) (-156)),
    (P (442) (0) (0) (-156), P (442) (0) (0) (-182))] := by decide
theorem edges_t13 : edgesOf t13.verts = [
    (P (364) (0) (0) (-104), P (325) (0) (0) (-117)),
    (P (325) (0) (0) (-117), P (338) (0) (0) (-130)),
    (P (338) (0) (0) (-130), P (390) (0) (0) (-130)),
    (P (390) (0) (0) (-130), P (403) (0) (0) (-117)),
    (P (403) (0) (0) (-117), P (442) (0) (0) (-130)),
    (P (442) (0) (0) (-130), P (481) (0) (0) (-117)),
    (P (481) (0) (0) (-117), P (468) (0) (0) (-104)),
    (P (468) (0) (0) (-104), P (442) (0) (0) (-104)),
    (P (442) (0) (0) (-104), P (442) (0) (0) (-78)),
    (P (442) (0) (0) (-78), P (403) (0) (0) (-65)),
    (P (403) (0) (0) (-65), P (390) (0) (0) (-78)),
    (P (390) (0) (0) (-78), P (364) (0) (0) (-78)),
    (P (364) (0) (0) (-78), P (364) (0) (0) (-104))] := by decide
theorem edges_t14 : edgesOf t14.verts = [
    (P (364) (0) (0) (-156), P (364) (0) (0) (-130)),
    (P (364) (0) (0) (-130), P (338) (0) (0) (-130)),
    (P (338) (0) (0) (-130), P (312) (0) (0) (-156)),
    (P (312) (0) (0) (-156), P (325) (0) (0) (-169)),
    (P (325) (0) (0) (-169), P (286) (0) (0) (-182)),
    (P (286) (0) (0) (-182), P (286) (0) (0) (-208)),
    (P (286) (0) (0) (-208), P (312) (0) (0) (-208)),
    (P (312) (0) (0) (-208), P (325) (0) (0) (-195)),
    (P (325) (0) (0) (-195), P (364) (0) (0) (-208)),
    (P (364) (0) (0) (-208), P (403) (0) (0) (-195)),
    (P (403) (0) (0) (-195), P (390) (0) (0) (-182)),
    (P (390) (0) (0) (-182), P (403) (0) (0) (-169)),
    (P (403) (0) (0) (-169), P (364) (0) (0) (-156))] := by decide
theorem edges_t15 : edgesOf t15.verts = [
    (P (442) (0) (0) (-130), P (481) (0) (0) (-117)),
    (P (481) (0) (0) (-117), P (494) (0) (0) (-130)),
    (P (494) (0) (0) (-130), P (468) (0) (0) (-156)),
    (P (468) (0) (0) (-156), P (442) (0) (0) (-156)),
    (P (442) (0) (0) (-156), P (442) (0) (0) (-182)),
    (P (442) (0) (0) (-182), P (403) (0) (0) (-195)),
    (P (403) (0) (0) (-195), P (390) (0) (0) (-182)),
    (P (390) (0) (0) (-182), P (403) (0) (0) (-169)),
    (P (403) (0) (0) (-169), P (364) (0) (0) (-156)),
    (P (364) (0) (0) (-156), P (364) (0) (0) (-130)),
    (P (364) (0) (0) (-130), P (390) (0) (0) (-130)),
    (P (390) (0) (0) (-130), P (403) (0) (0) (-117)),
    (P (403) (0) (0) (-117), P (442) (0) (0) (-130))] := by decide
theorem edges_t16 : edgesOf t16.verts = [
    (P (442) (0) (0) (-234), P (403) (0) (0) (-247)),
    (P (403) (0) (0) (-247), P (416) (0) (0) (-260)),
    (P (416) (0) (0) (-260), P (468) (0) (0) (-260)),
    (P (468) (0) (0) (-260), P (481) (0) (0) (-247)),
    (P (481) (0) (0) (-247), P (520) (0) (0) (-260)),
    (P (520) (0) (0) (-260), P (559) (0) (0) (-247)),
    (P (559) (0) (0) (-247), P (546) (0) (0) (-234)),
    (P (546) (0) (0) (-234), P (520) (0) (0) (-234)),
    (P (520) (0) (0) (-234), P (520) (0) (0) (-208)),
    (P (520) (0) (0) (-208), P (481) (0) (0) (-195)),
    (P (481) (0) (0) (-195), P (468) (0) (0) (-208)),
    (P (468) (0) (0) (-208), P (442) (0) (0) (-208)),
    (P (442) (0) (0) (-208), P (442) (0) (0) (-234))] := by decide
theorem edges_t17 : edgesOf t17.verts = [
    (P (364) (0) (0) (-208), P (325) (0) (0) (-195)),
    (P (325) (0) (0) (-195), P (312) (0) (0) (-208)),
    (P (312) (0) (0) (-208), P (338) (0) (0) (-234)),
    (P (338) (0) (0) (-234), P (364) (0) (0) (-234)),
    (P (364) (0) (0) (-234), P (364) (0) (0) (-260)),
    (P (364) (0) (0) (-260), P (403) (0) (0) (-273)),
    (P (403) (0) (0) (-273), P (416) (0) (0) (-260)),
    (P (416) (0) (0) (-260), P (403) (0) (0) (-247)),
    (P (403) (0) (0) (-247), P (442) (0) (0) (-234)),
    (P (442) (0) (0) (-234), P (442) (0) (0) (-208)),
    (P (442) (0) (0) (-208), P (416) (0) (0) (-208)),
    (P (416) (0) (0) (-208), P (403) (0) (0) (-195)),
    (P (403) (0) (0) (-195), P (364) (0) (0) (-208))] := by decide
theorem edges_t18 : edgesOf t18.verts = [
    (P (-26) (0) (0) (78), P (-26) (0) (0) (104)),
    (P (-26) (0) (0) (104), P (-52) (0) (0) (104)),
    (P (-52) (0) (0) (104), P (-78) (0) (0) (78)),
    (P (-78) (0) (0) (78), P (-65) (0) (0) (65)),
    (P (-65) (0) (0) (65), P (-104) (0) (0) (52)),
    (P (-104) (0) (0) (52), P (-104) (0) (0) (26)),
    (P (-104) (0) (0) (26), P (-78) (0) (0) (26)),
    (P (-78) (0) (0) (26), P (-65) (0) (0) (39)),
    (P (-65) (0) (0) (39), P (-26) (0) (0) (26)),
    (P (-26) (0) (0) (26), P (13) (0) (0) (39)),
    (P (13) (0) (0) (39), P (0) (0) (0) (52)),
    (P (0) (0) (0) (52), P (13) (0) (0) (65)),
    (P (13) (0) (0) (65), P (-26) (0) (0) (78))] := by decide
theorem edges_t19 : edgesOf t19.verts = [
    (P (52) (0) (0) (104), P (91) (0) (0) (117)),
    (P (91) (0) (0) (117), P (78) (0) (0) (130)),
    (P (78) (0) (0) (130), P (26) (0) (0) (130)),
    (P (26) (0) (0) (130), P (13) (0) (0) (117)),
    (P (13) (0) (0) (117), P (-26) (0) (0) (130)),
    (P (-26) (0) (0) (130), P (-65) (0) (0) (117)),
    (P (-65) (0) (0) (117), P (-52) (0) (0) (104)),
    (P (-52) (0) (0) (104), P (-26) (0) (0) (104)),
    (P (-26) (0) (0) (104), P (-26) (0) (0) (78)),
    (P (-26) (0) (0) (78), P (13) (0) (0) (65)),
    (P (13) (0) (0) (65), P (26) (0) (0) (78)),
    (P (26) (0) (0) (78), P (52) (0) (0) (78)),
    (P (52) (0) (0) (78), P (52) (0) (0) (104))] := by decide
theorem edges_t20 : edgesOf t20.verts = [
    (P (52) (0) (0) (-156), P (13) (0) (0) (-143)),
    (P (13) (0) (0) (-143), P (0) (0) (0) (-156)),
    (P (0) (0) (0) (-156), P (26) (0) (0) (-182)),
    (P (26) (0) (0) (-182), P (52) (0) (0) (-182)),
    (P (52) (0) (0) (-182), P (52) (0) (0) (-208)),
    (P (52) (0) (0) (-208), P (91) (0) (0) (-221)),
    (P (91) (0) (0) (-221), P (104) (0) (0) (-208)),
    (P (104) (0) (0) (-208), P (91) (0) (0) (-195)),
    (P (91) (0) (0) (-195), P (130) (0) (0) (-182)),
    (P (130) (0) (0) (-182), P (130) (0) (0) (-156)),
    (P (130) (0) (0) (-156), P (104) (0) (0) (-156)),
    (P (104) (0) (0) (-156), P (91) (0) (0) (-143)),
    (P (91) (0) (0) (-143), P (52) (0) (0) (-156))] := by decide
theorem edges_t21 : edgesOf t21.verts = [
    (P (52) (0) (0) (-104), P (52) (0) (0) (-78)),
    (P (52) (0) (0) (-78), P (26) (0) (0) (-78)),
    (P (26) (0) (0) (-78), P (0) (0) (0) (-104)),
    (P (0) (0) (0) (-104), P (13) (0) (0) (-117)),
    (P (13) (0) (0) (-117), P (-26) (0) (0) (-130)),
    (P (-26) (0) (0) (-130), P (-26) (0) (0) (-156)),
    (P (-26) (0) (0) (-156), P (0) (0) (0) (-156)),
    (P (0) (0) (0) (-156), P (13) (0) (0) (-143)),
    (P (13) (0) (0) (-143), P (52) (0) (0) (-156)),
    (P (52) (0) (0) (-156), P (91) (0) (0) (-143)),
    (P (91) (0) (0) (-143), P (78) (0) (0) (-130)),
    (P (78) (0) (0) (-130), P (91) (0) (0) (-117)),
    (P (91) (0) (0) (-117), P (52) (0) (0) (-104))] := by decide
theorem edges_t22 : edgesOf t22.verts = [
    (P (364) (0) (0) (-52), P (325) (0) (0) (-65)),
    (P (325) (0) (0) (-65), P (338) (0) (0) (-78)),
    (P (338) (0) (0) (-78), P (390) (0) (0) (-78)),
    (P (390) (0) (0) (-78), P (403) (0) (0) (-65)),
    (P (403) (0) (0) (-65), P (442) (0) (0) (-78)),
    (P (442) (0) (0) (-78), P (481) (0) (0) (-65)),
    (P (481) (0) (0) (-65), P (468) (0) (0) (-52)),
    (P (468) (0) (0) (-52), P (442) (0) (0) (-52)),
    (P (442) (0) (0) (-52), P (442) (0) (0) (-26)),
    (P (442) (0) (0) (-26), P (403) (0) (0) (-13)),
    (P (403) (0) (0) (-13), P (390) (0) (0) (-26)),
    (P (390) (0) (0) (-26), P (364) (0) (0) (-26)),
    (P (364) (0) (0) (-26), P (364) (0) (0) (-52))] := by decide
theorem edges_t23 : edgesOf t23.verts = [
    (P (286) (0) (0) (-26), P (247) (0) (0) (-13)),
    (P (247) (0) (0) (-13), P (234) (0) (0) (-26)),
    (P (234) (0) (0) (-26), P (260) (0) (0) (-52)),
    (P (260) (0) (0) (-52), P (286) (0) (0) (-52)),
    (P (286) (0) (0) (-52), P (286) (0) (0) (-78)),
    (P (286) (0) (0) (-78), P (325) (0) (0) (-91)),
    (P (325) (0) (0) (-91), P (338) (0) (0) (-78)),
    (P (338) (0) (0) (-78), P (325) (0) (0) (-65)),
    (P (325) (0) (0) (-65), P (364) (0) (0) (-52)),
    (P (364) (0) (0) (-52), P (364) (0) (0) (-26)),
    (P (364) (0) (0) (-26), P (338) (0) (0) (-26)),
    (P (338) (0) (0) (-26), P (325) (0) (0) (-13)),
    (P (325) (0) (0) (-13), P (286) (0) (0) (-26))] := by decide
theorem edges_t24 : edgesOf t24.verts = [
    (P (286) (0) (0) (26), P (286) (0) (0) (52)),
    (P (286) (0) (0) (52), P (260) (0) (0) (52)),
    (P (260) (0) (0) (52), P (234) (0) (0) (26)),
    (P (234) (0) (0) (26), P (247) (0) (0) (13)),
    (P (247) (0) (0) (13), P (208) (0) (0) (0)),
    (P (208) (0) (0) (0), P (208) (0) (0) (-26)),
    (P (208) (0) (0) (-26), P (234) (0) (0) (-26)),
    (P (234) (0) (0) (-26), P (247) (0) (0) (-13)),
    (P (247) (0) (0) (-13), P (286) (0) (0) (-26)),
    (P (286) (0) (0) (-26), P (325) (0) (0) (-13)),
    (P (325) (0) (0) (-13), P (312) (0) (0) (0)),
    (P (312) (0) (0) (0), P (325) (0) (0) (13)),
    (P (325) (0) (0) (13), P (286) (0) (0) (26))] := by decide
theorem edges_t25 : edgesOf t25.verts = [
    (P (442) (0) (0) (26), P (442) (0) (0) (52)),
    (P (442) (0) (0) (52), P (416) (0) (0) (52)),
    (P (416) (0) (0) (52), P (390) (0) (0) (26)),
    (P (390) (0) (0) (26), P (403) (0) (0) (13)),
    (P (403) (0) (0) (13), P (364) (0) (0) (0)),
    (P (364) (0) (0) (0), P (364) (0) (0) (-26)),
    (P (364) (0) (0) (-26), P (390) (0) (0) (-26)),
    (P (390) (0) (0) (-26), P (403) (0) (0) (-13)),
    (P (403) (0) (0) (-13), P (442) (0) (0) (-26)),
    (P (442) (0) (0) (-26), P (481) (0) (0) (-13)),
    (P (481) (0) (0) (-13), P (468) (0) (0) (0)),
    (P (468) (0) (0) (0), P (481) (0) (0) (13)),
    (P (481) (0) (0) (13), P (442) (0) (0) (26))] := by decide
theorem edges_t26 : edgesOf t26.verts = [
    (P (364) (0) (0) (52), P (403) (0) (0) (39)),
    (P (403) (0) (0) (39), P (416) (0) (0) (52)),
    (P (416) (0) (0) (52), P (390) (0) (0) (78)),
    (P (390) (0) (0) (78), P (364) (0) (0) (78)),
    (P (364) (0) (0) (78), P (364) (0) (0) (104)),
    (P (364) (0) (0) (104), P (325) (0) (0) (117)),
    (P (325) (0) (0) (117), P (312) (0) (0) (104)),
    (P (312) (0) (0) (104), P (325) (0) (0) (91)),
    (P (325) (0) (0) (91), P (286) (0) (0) (78)),
    (P (286) (0) (0) (78), P (286) (0) (0) (52)),
    (P (286) (0) (0) (52), P (312) (0) (0) (52)),
    (P (312) (0) (0) (52), P (325) (0) (0) (39)),
    (P (325) (0) (0) (39), P (364) (0) (0) (52))] := by decide
theorem edges_t27 : edgesOf t27.verts = [
    (P (364) (0) (0) (0), P (364) (0) (0) (-26)),
    (P (364) (0) (0) (-26), P (338) (0) (0) (-26)),
    (P (338) (0) (0) (-26), P (312) (0) (0) (0)),
    (P (312) (0) (0) (0), P (325) (0) (0) (13)),
    (P (325) (0) (0) (13), P (286) (0) (0) (26)),
    (P (286) (0) (0) (26), P (286) (0) (0) (52)),
    (P (286) (0) (0) (52), P (312) (0) (0) (52)),
    (P (312) (0) (0) (52), P (325) (0) (0) (39)),
    (P (325) (0) (0) (39), P (364) (0) (0) (52)),
    (P (364) (0) (0) (52), P (403) (0) (0) (39)),
    (P (403) (0) (0) (39), P (390) (0) (0) (26)),
    (P (390) (0) (0) (26), P (403) (0) (0) (13)),
    (P (403) (0) (0) (13), P (364) (0) (0) (0))] := by decide
theorem edges_t28 : edgesOf t28.verts = [
    (P (442) (0) (0) (78), P (403) (0) (0) (91)),
    (P (403) (0) (0) (91), P (390) (0) (0) (78)),
    (P (390) (0) (0) (78), P (416) (0) (0) (52)),
    (P (416) (0) (0) (52), P (442) (0) (0) (52)),
    (P (442) (0) (0) (52), P (442) (0) (0) (26)),
    (P (442) (0) (0) (26), P (481) (0) (0) (13)),
    (P (481) (0) (0) (13), P (494) (0) (0) (26)),
    (P (494) (0) (0) (26), P (481) (0) (0) (39)),
    (P (481) (0) (0) (39), P (520) (0) (0) (52)),
    (P (520) (0) (0) (52), P (520) (0) (0) (78)),
    (P (520) (0) (0) (78), P (494) (0) (0) (78)),
    (P (494) (0) (0) (78), P (481) (0) (0) (91)),
    (P (481) (0) (0) (91), P (442) (0) (0) (78))] := by decide
theorem edges_t29 : edgesOf t29.verts = [
    (P (442) (0) (0) (130), P (442) (0) (0) (156)),
    (P (442) (0) (0) (156), P (416) (0) (0) (156)),
    (P (416) (0) (0) (156), P (390) (0) (0) (130)),
    (P (390) (0) (0) (130), P (403) (0) (0) (117)),
    (P (403) (0) (0) (117), P (364) (0) (0) (104)),
    (P (364) (0) (0) (104), P (364) (0) (0) (78)),
    (P (364) (0) (0) (78), P (390) (0) (0) (78)),
    (P (390) (0) (0) (78), P (403) (0) (0) (91)),
    (P (403) (0) (0) (91), P (442) (0) (0) (78)),
    (P (442) (0) (0) (78), P (481) (0) (0) (91)),
    (P (481) (0) (0) (91), P (468) (0) (0) (104)),
    (P (468) (0) (0) (104), P (481) (0) (0) (117)),
    (P (481) (0) (0) (117), P (442) (0) (0) (130))] := by decide
theorem edges_t30 : edgesOf t30.verts = [
    (P (520) (0) (0) (156), P (559) (0) (0) (169)),
    (P (559) (0) (0) (169), P (546) (0) (0) (182)),
    (P (546) (0) (0) (182), P (494) (0) (0) (182)),
    (P (494) (0) (0) (182), P (481) (0) (0) (169)),
    (P (481) (0) (0) (169), P (442) (0) (0) (182)),
    (P (442) (0) (0) (182), P (403) (0) (0) (169)),
    (P (403) (0) (0) (169), P (416) (0) (0) (156)),
    (P (416) (0) (0) (156), P (442) (0) (0) (156)),
    (P (442) (0) (0) (156), P (442) (0) (0) (130)),
    (P (442) (0) (0) (130), P (481) (0) (0) (117)),
    (P (481) (0) (0) (117), P (494) (0) (0) (130)),
    (P (494) (0) (0) (130), P (520) (0) (0) (130)),
    (P (520) (0) (0) (130), P (520) (0) (0) (156))] := by decide
theorem edges_t31 : edgesOf t31.verts = [
    (P (598) (0) (0) (78), P (637) (0) (0) (91)),
    (P (637) (0) (0) (91), P (624) (0) (0) (104)),
    (P (624) (0) (0) (104), P (572) (0) (0) (104)),
    (P (572) (0) (0) (104), P (559) (0) (0) (91)),
    (P (559) (0) (0) (91), P (520) (0) (0) (104)),
    (P (520) (0) (0) (104), P (481) (0) (0) (91)),
    (P (481) (0) (0) (91), P (494) (0) (0) (78)),
    (P (494) (0) (0) (78), P (520) (0) (0) (78)),
    (P (520) (0) (0) (78), P (520) (0) (0) (52)),
    (P (520) (0) (0) (52), P (559) (0) (0) (39)),
    (P (559) (0) (0) (39), P (572) (0) (0) (52)),
    (P (572) (0) (0) (52), P (598) (0) (0) (52)),
    (P (598) (0) (0) (52), P (598) (0) (0) (78))] := by decide
theorem edges_t32 : edgesOf t32.verts = [
    (P (598) (0) (0) (130), P (598) (0) (0) (104)),
    (P (598) (0) (0) (104), P (624) (0) (0) (104)),
    (P (624) (0) (0) (104), P (650) (0) (0) (130)),
    (P (650) (0) (0) (130), P (637) (0) (0) (143)),
    (P (637) (0) (0) (143), P (676) (0) (0) (156)),
    (P (676) (0) (0) (156), P (676) (0) (0) (182)),
    (P (676) (0) (0) (182), P (650) (0) (0) (182)),
    (P (650) (0) (0) (182), P (637) (0) (0) (169)),
    (P (637) (0) (0) (169), P (598) (0) (0) (182)),
    (P (598) (0) (0) (182), P (559) (0) (0) (169)),
    (P (559) (0) (0) (169), P (572) (0) (0) (156)),
    (P (572) (0) (0) (156), P (559) (0) (0) (143)),
    (P (559) (0) (0) (143), P (598) (0) (0) (130))] := by decide
theorem edges_t33 : edgesOf t33.verts = [
    (P (520) (0) (0) (104), P (481) (0) (0) (91)),
    (P (481) (0) (0) (91), P (468) (0) (0) (104)),
    (P (468) (0) (0) (104), P (494) (0) (0) (130)),
    (P (494) (0) (0) (130), P (520) (0) (0) (130)),
    (P (520) (0) (0) (130), P (520) (0) (0) (156)),
    (P (520) (0) (0) (156), P (559) (0) (0) (169)),
    (P (559) (0) (0) (169), P (572) (0) (0) (156)),
    (P (572) (0) (0) (156), P (559) (0) (0) (143)),
    (P (559) (0) (0) (143), P (598) (0) (0) (130)),
    (P (598) (0) (0) (130), P (598) (0) (0) (104)),
    (P (598) (0) (0) (104), P (572) (0) (0) (104)),
    (P (572) (0) (0) (104), P (559) (0) (0) (91)),
    (P (559) (0) (0) (91), P (520) (0) (0) (104))] := by decide
theorem edges_t34 : edgesOf t34.verts = [
    (P (520) (0) (0) (208), P (559) (0) (0) (221)),
    (P (559) (0) (0) (221), P (546) (0) (0) (234)),
    (P (546) (0) (0) (234), P (494) (0) (0) (234)),
    (P (494) (0) (0) (234), P (481) (0) (0) (221)),
    (P (481) (0) (0) (221), P (442) (0) (0) (234)),
    (P (442) (0) (0) (234), P (403) (0) (0) (221)),
    (P (403) (0) (0) (221), P (416) (0) (0) (208)),
    (P (416) (0) (0) (208), P (442) (0) (0) (208)),
    (P (442) (0) (0) (208), P (442) (0) (0) (182)),
    (P (442) (0) (0) (182), P (481) (0) (0) (169)),
    (P (481) (0) (0) (169), P (494) (0) (0) (182)),
    (P (494) (0) (0) (182), P (520) (0) (0) (182)),
    (P (520) (0) (0) (182), P (520) (0) (0) (208))] := by decide
theorem edges_t35 : edgesOf t35.verts = [
    (P (598) (0) (0) (182), P (637) (0) (0) (169)),
    (P (637) (0) (0) (169), P (650) (0) (0) (182)),
    (P (650) (0) (0) (182), P (624) (0) (0) (208)),
    (P (624) (0) (0) (208), P (598) (0) (0) (208)),
    (P (598) (0) (0) (208), P (598) (0) (0) (234)),
    (P (598) (0) (0) (234), P (559) (0) (0) (247)),
    (P (559) (0) (0) (247), P (546) (0) (0) (234)),
    (P (546) (0) (0) (234), P (559) (0) (0) (221)),
    (P (559) (0) (0) (221), P (520) (0) (0) (208)),
    (P (520) (0) (0) (208), P (520) (0) (0) (182)),
    (P (520) (0) (0) (182), P (546) (0) (0) (182)),
    (P (546) (0) (0) (182), P (559) (0) (0) (169)),
    (P (559) (0) (0) (169), P (598) (0) (0) (182))] := by decide
theorem edges_t36 : edgesOf t36.verts = [
    (P (520) (0) (0) (312), P (559) (0) (0) (299)),
    (P (559) (0) (0) (299), P (572) (0) (0) (312)),
    (P (572) (0) (0) (312), P (546) (0) (0) (338)),
    (P (546) (0) (0) (338), P (520) (0) (0) (338)),
    (P (520) (0) (0) (338), P (520) (0) (0) (364)),
    (P (520) (0) (0) (364), P (481) (0) (0) (377)),
    (P (481) (0) (0) (377), P (468) (0) (0) (364)),
    (P (468) (0) (0) (364), P (481) (0) (0) (351)),
    (P (481) (0) (0) (351), P (442) (0) (0) (338)),
    (P (442) (0) (0) (338), P (442) (0) (0) (312)),
    (P (442) (0) (0) (312), P (468) (0) (0) (312)),
    (P (468) (0) (0) (312), P (481) (0) (0) (299)),
    (P (481) (0) (0) (299), P (520) (0) (0) (312))] := by decide
theorem edges_t37 : edgesOf t37.verts = [
    (P (442) (0) (0) (234), P (481) (0) (0) (221)),
    (P (481) (0) (0) (221), P (494) (0) (0) (234)),
    (P (494) (0) (0) (234), P (468) (0) (0) (260)),
    (P (468) (0) (0) (260), P (442) (0) (0) (260)),
    (P (442) (0) (0) (260), P (442) (0) (0) (286)),
    (P (442) (0) (0) (286), P (403) (0) (0) (299)),
    (P (403) (0) (0) (299), P (390) (0) (0) (286)),
    (P (390) (0) (0) (286), P (403) (0) (0) (273)),
    (P (403) (0) (0) (273), P (364) (0) (0) (260)),
    (P (364) (0) (0) (260), P (364) (0) (0) (234)),
    (P (364) (0) (0) (234), P (390) (0) (0) (234)),
    (P (390) (0) (0) (234), P (403) (0) (0) (221)),
    (P (403) (0) (0) (221), P (442) (0) (0) (234))] := by decide
theorem edges_t38 : edgesOf t38.verts = [
    (P (520) (0) (0) (260), P (481) (0) (0) (247)),
    (P (481) (0) (0) (247), P (494) (0) (0) (234)),
    (P (494) (0) (0) (234), P (546) (0) (0) (234)),
    (P (546) (0) (0) (234), P (559) (0) (0) (247)),
    (P (559) (0) (0) (247), P (598) (0) (0) (234)),
    (P (598) (0) (0) (234), P (637) (0) (0) (247)),
    (P (637) (0) (0) (247), P (624) (0) (0) (260)),
    (P (624) (0) (0) (260), P (598) (0) (0) (260)),
    (P (598) (0) (0) (260), P (598) (0) (0) (286)),
    (P (598) (0) (0) (286), P (559) (0) (0) (299)),
    (P (559) (0) (0) (299), P (546) (0) (0) (286)),
    (P (546) (0) (0) (286), P (520) (0) (0) (286)),
    (P (520) (0) (0) (286), P (520) (0) (0) (260))] := by decide
theorem edges_t39 : edgesOf t39.verts = [
    (P (442) (0) (0) (286), P (403) (0) (0) (299)),
    (P (403) (0) (0) (299), P (416) (0) (0) (312)),
    (P (416) (0) (0) (312), P (468) (0) (0) (312)),
    (P (468) (0) (0) (312), P (481) (0) (0) (299)),
    (P (481) (0) (0) (299), P (520) (0) (0) (312)),
    (P (520) (0) (0) (312), P (559) (0) (0) (299)),
    (P (559) (0) (0) (299), P (546) (0) (0) (286)),
    (P (546) (0) (0) (286), P (520) (0) (0) (286)),
    (P (520) (0) (0) (286), P (520) (0) (0) (260)),
    (P (520) (0) (0) (260), P (481) (0) (0) (247)),
    (P (481) (0) (0) (247), P (468) (0) (0) (260)),
    (P (468) (0) (0) (260), P (442) (0) (0) (260)),
    (P (442) (0) (0) (260), P (442) (0) (0) (286))] := by decide
theorem edges_t40 : edgesOf t40.verts = [
    (P (364) (0) (0) (312), P (364) (0) (0) (338)),
    (P (364) (0) (0) (338), P (338) (0) (0) (338)),
    (P (338) (0) (0) (338), P (312) (0) (0) (312)),
    (P (312) (0) (0) (312), P (325) (0) (0) (299)),
    (P (325) (0) (0) (299), P (286) (0) (0) (286)),
    (P (286) (0) (0) (286), P (286) (0) (0) (260)),
    (P (286) (0) (0) (260), P (312) (0) (0) (260)),
    (P (312) (0) (0) (260), P (325) (0) (0) (273)),
    (P (325) (0) (0) (273), P (364) (0) (0) (260)),
    (P (364) (0) (0) (260), P (403) (0) (0) (273)),
    (P (403) (0) (0) (273), P (390) (0) (0) (286)),
    (P (390) (0) (0) (286), P (403) (0) (0) (299)),
    (P (403) (0) (0) (299), P (364) (0) (0) (312))] := by decide
theorem edges_t41 : edgesOf t41.verts = [
    (P (442) (0) (0) (338), P (481) (0) (0) (351)),
    (P (481) (0) (0) (351), P (468) (0) (0) (364)),
    (P (468) (0) (0) (364), P (416) (0) (0) (364)),
    (P (416) (0) (0) (364), P (403) (0) (0) (351)),
    (P (403) (0) (0) (351), P (364) (0) (0) (364)),
    (P (364) (0) (0) (364), P (325) (0) (0) (351)),
    (P (325) (0) (0) (351), P (338) (0) (0) (338)),
    (P (338) (0) (0) (338), P (364) (0) (0) (338)),
    (P (364) (0) (0) (338), P (364) (0) (0) (312)),
    (P (364) (0) (0) (312), P (403) (0) (0) (299)),
    (P (403) (0) (0) (299), P (416) (0) (0) (312)),
    (P (416) (0) (0) (312), P (442) (0) (0) (312)),
    (P (442) (0) (0) (312), P (442) (0) (0) (338))] := by decide
theorem edges_t42 : edgesOf t42.verts = [
    (P (364) (0) (0) (208), P (403) (0) (0) (195)),
    (P (403) (0) (0) (195), P (416) (0) (0) (208)),
    (P (416) (0) (0) (208), P (390) (0) (0) (234)),
    (P (390) (0) (0) (234), P (364) (0) (0) (234)),
    (P (364) (0) (0) (234), P (364) (0) (0) (260)),
    (P (364) (0) (0) (260), P (325) (0) (0) (273)),
    (P (325) (0) (0) (273), P (312) (0) (0) (260)),
    (P (312) (0) (0) (260), P (325) (0) (0) (247)),
    (P (325) (0) (0) (247), P (286) (0) (0) (234)),
    (P (286) (0) (0) (234), P (286) (0) (0) (208)),
    (P (286) (0) (0) (208), P (312) (0) (0) (208)),
    (P (312) (0) (0) (208), P (325) (0) (0) (195)),
    (P (325) (0) (0) (195), P (364) (0) (0) (208))] := by decide
theorem edges_t43 : edgesOf t43.verts = [
    (P (364) (0) (0) (156), P (364) (0) (0) (130)),
    (P (364) (0) (0) (130), P (390) (0) (0) (130)),
    (P (390) (0) (0) (130), P (416) (0) (0) (156)),
    (P (416) (0) (0) (156), P (403) (0) (0) (169)),
    (P (403) (0) (0) (169), P (442) (0) (0) (182)),
    (P (442) (0) (0) (182), P (442) (0) (0) (208)),
    (P (442) (0) (0) (208), P (416) (0) (0) (208)),
    (P (416) (0) (0) (208), P (403) (0) (0) (195)),
    (P (403) (0) (0) (195), P (364) (0) (0) (208)),
    (P (364) (0) (0) (208), P (325) (0) (0) (195)),
    (P (325) (0) (0) (195), P (338) (0) (0) (182)),
    (P (338) (0) (0) (182), P (325) (0) (0) (169)),
    (P (325) (0) (0) (169), P (364) (0) (0) (156))] := by decide
theorem edges_t44 : edgesOf t44.verts = [
    (P (286) (0) (0) (182), P (325) (0) (0) (169)),
    (P (325) (0) (0) (169), P (338) (0) (0) (182)),
    (P (338) (0) (0) (182), P (312) (0) (0) (208)),
    (P (312) (0) (0) (208), P (286) (0) (0) (208)),
    (P (286) (0) (0) (208), P (286) (0) (0) (234)),
    (P (286) (0) (0) (234), P (247) (0) (0) (247)),
    (P (247) (0) (0) (247), P (234) (0) (0) (234)),
    (P (234) (0) (0) (234), P (247) (0) (0) (221)),
    (P (247) (0) (0) (221), P (208) (0) (0) (208)),
    (P (208) (0) (0) (208), P (208) (0) (0) (182)),
    (P (208) (0) (0) (182), P (234) (0) (0) (182)),
    (P (234) (0) (0) (182), P (247) (0) (0) (169)),
    (P (247) (0) (0) (169), P (286) (0) (0) (182))] := by decide
theorem edges_t45 : edgesOf t45.verts = [
    (P (208) (0) (0) (104), P (247) (0) (0) (91)),
    (P (247) (0) (0) (91), P (260) (0) (0) (104)),
    (P (260) (0) (0) (104), P (234) (0) (0) (130)),
    (P (234) (0) (0) (130), P (208) (0) (0) (130)),
    (P (208) (0) (0) (130), P (208) (0) (0) (156)),
    (P (208) (0) (0) (156), P (169) (0) (0) (169)),
    (P (169) (0) (0) (169), P (156) (0) (0) (156)),
    (P (156) (0) (0) (156), P (169) (0) (0) (143)),
    (P (169) (0) (0) (143), P (130) (0) (0) (130)),
    (P (130) (0) (0) (130), P (130) (0) (0) (104)),
    (P (130) (0) (0) (104), P (156) (0) (0) (104)),
    (P (156) (0) (0) (104), P (169) (0) (0) (91)),
    (P (169) (0) (0) (91), P (208) (0) (0) (104))] := by decide
theorem edges_t46 : edgesOf t46.verts = [
    (P (286) (0) (0) (130), P (247) (0) (0) (117)),
    (P (247) (0) (0) (117), P (260) (0) (0) (104)),
    (P (260) (0) (0) (104), P (312) (0) (0) (104)),
    (P (312) (0) (0) (104), P (325) (0) (0) (117)),
    (P (325) (0) (0) (117), P (364) (0) (0) (104)),
    (P (364) (0) (0) (104), P (403) (0) (0) (117)),
    (P (403) (0) (0) (117), P (390) (0) (0) (130)),
    (P (390) (0) (0) (130), P (364) (0) (0) (130)),
    (P (364) (0) (0) (130), P (364) (0) (0) (156)),
    (P (364) (0) (0) (156), P (325) (0) (0) (169)),
    (P (325) (0) (0) (169), P (312) (0) (0) (156)),
    (P (312) (0) (0) (156), P (286) (0) (0) (156)),
    (P (286) (0) (0) (156), P (286) (0) (0) (130))] := by decide
theorem edges_t47 : edgesOf t47.verts = [
    (P (208) (0) (0) (156), P (169) (0) (0) (169)),
    (P (169) (0) (0) (169), P (182) (0) (0) (182)),
    (P (182) (0) (0) (182), P (234) (0) (0) (182)),
    (P (234) (0) (0) (182), P (247) (0) (0) (169)),
    (P (247) (0) (0) (169), P (286) (0) (0) (182)),
    (P (286) (0) (0) (182), P (325) (0) (0) (169)),
    (P (325) (0) (0) (169), P (312) (0) (0) (156)),
    (P (312) (0) (0) (156), P (286) (0) (0) (156)),
    (P (286) (0) (0) (156), P (286) (0) (0) (130)),
    (P (286) (0) (0) (130), P (247) (0) (0) (117)),
    (P (247) (0) (0) (117), P (234) (0) (0) (130)),
    (P (234) (0) (0) (130), P (208) (0) (0) (130)),
    (P (208) (0) (0) (130), P (208) (0) (0) (156))] := by decide
theorem edges_t48 : edgesOf t48.verts = [
    (P (520) (0) (0) (0), P (520) (0) (0) (26)),
    (P (520) (0) (0) (26), P (494) (0) (0) (26)),
    (P (494) (0) (0) (26), P (468) (0) (0) (0)),
    (P (468) (0) (0) (0), P (481) (0) (0) (-13)),
    (P (481) (0) (0) (-13), P (442) (0) (0) (-26)),
    (P (442) (0) (0) (-26), P (442) (0) (0) (-52)),
    (P (442) (0) (0) (-52), P (468) (0) (0) (-52)),
    (P (468) (0) (0) (-52), P (481) (0) (0) (-39)),
    (P (481) (0) (0) (-39), P (520) (0) (0) (-52)),
    (P (520) (0) (0) (-52), P (559) (0) (0) (-39)),
    (P (559) (0) (0) (-39), P (546) (0) (0) (-26)),
    (P (546) (0) (0) (-26), P (559) (0) (0) (-13)),
    (P (559) (0) (0) (-13), P (520) (0) (0) (0))] := by decide
theorem edges_t49 : edgesOf t49.verts = [
    (P (598) (0) (0) (26), P (637) (0) (0) (39)),
    (P (637) (0) (0) (39), P (624) (0) (0) (52)),
    (P (624) (0) (0) (52), P (572) (0) (0) (52)),
    (P (572) (0) (0) (52), P (559) (0) (0) (39)),
    (P (559) (0) (0) (39), P (520) (0) (0) (52)),
    (P (520) (0) (0) (52), P (481) (0) (0) (39)),
    (P (481) (0) (0) (39), P (494) (0) (0) (26)),
    (P (494) (0) (0) (26), P (520) (0) (0) (26)),
    (P (520) (0) (0) (26), P (520) (0) (0) (0)),
    (P (520) (0) (0) (0), P (559) (0) (0) (-13)),
    (P (559) (0) (0) (-13), P (572) (0) (0) (0)),
    (P (572) (0) (0) (0), P (598) (0) (0) (0)),
    (P (598) (0) (0) (0), P (598) (0) (0) (26))] := by decide
theorem edges_t50 : edgesOf t50.verts = [
    (P (676) (0) (0) (0), P (715) (0) (0) (-13)),
    (P (715) (0) (0) (-13), P (728) (0) (0) (0)),
    (P (728) (0) (0) (0), P (702) (0) (0) (26)),
    (P (702) (0) (0) (26), P (676) (0) (0) (26)),
    (P (676) (0) (0) (26), P (676) (0) (0) (52)),
    (P (676) (0) (0) (52), P (637) (0) (0) (65)),
    (P (637) (0) (0) (65), P (624) (0) (0) (52)),
    (P (624) (0) (0) (52), P (637) (0) (0) (39)),
    (P (637) (0) (0) (39), P (598) (0) (0) (26)),
    (P (598) (0) (0) (26), P (598) (0) (0) (0)),
    (P (598) (0) (0) (0), P (624) (0) (0) (0)),
    (P (624) (0) (0) (0), P (637) (0) (0) (-13)),
    (P (637) (0) (0) (-13), P (676) (0) (0) (0))] := by decide
theorem edges_t51 : edgesOf t51.verts = [
    (P (598) (0) (0) (-78), P (637) (0) (0) (-91)),
    (P (637) (0) (0) (-91), P (650) (0) (0) (-78)),
    (P (650) (0) (0) (-78), P (624) (0) (0) (-52)),
    (P (624) (0) (0) (-52), P (598) (0) (0) (-52)),
    (P (598) (0) (0) (-52), P (598) (0) (0) (-26)),
    (P (598) (0) (0) (-26), P (559) (0) (0) (-13)),
    (P (559) (0) (0) (-13), P (546) (0) (0) (-26)),
    (P (546) (0) (0) (-26), P (559) (0) (0) (-39)),
    (P (559) (0) (0) (-39), P (520) (0) (0) (-52)),
    (P (520) (0) (0) (-52), P (520) (0) (0) (-78)),
    (P (520) (0) (0) (-78), P (546) (0) (0) (-78)),
    (P (546) (0) (0) (-78), P (559) (0) (0) (-91)),
    (P (559) (0) (0) (-91), P (598) (0) (0) (-78))] := by decide
theorem edges_t52 : edgesOf t52.verts = [
    (P (676) (0) (0) (-52), P (637) (0) (0) (-65)),
    (P (637) (0) (0) (-65), P (650) (0) (0) (-78)),
    (P (650) (0) (0) (-78), P (702) (0) (0) (-78)),
    (P (702) (0) (0) (-78), P (715) (0) (0) (-65)),
    (P (715) (0) (0) (-65), P (754) (0) (0) (-78)),
    (P (754) (0) (0) (-78), P (793) (0) (0) (-65)),
    (P (793) (0) (0) (-65), P (780) (0) (0) (-52)),
    (P (780) (0) (0) (-52), P (754) (0) (0) (-52)),
    (P (754) (0) (0) (-52), P (754) (0) (0) (-26)),
    (P (754) (0) (0) (-26), P (715) (0) (0) (-13)),
    (P (715) (0) (0) (-13), P (702) (0) (0) (-26)),
    (P (702) (0) (0) (-26), P (676) (0) (0) (-26)),
    (P (676) (0) (0) (-26), P (676) (0) (0) (-52))] := by decide
theorem edges_t53 : edgesOf t53.verts = [
    (P (598) (0) (0) (-26), P (559) (0) (0) (-13)),
    (P (559) (0) (0) (-13), P (572) (0) (0) (0)),
    (P (572) (0) (0) (0), P (624) (0) (0) (0)),
    (P (624) (0) (0) (0), P (637) (0) (0) (-13)),
    (P (637) (0) (0) (-13), P (676) (0) (0) (0)),
    (P (676) (0) (0) (0), P (715) (0) (0) (-13)),
    (P (715) (0) (0) (-13), P (702) (0) (0) (-26)),
    (P (702) (0) (0) (-26), P (676) (0) (0) (-26)),
    (P (676) (0) (0) (-26), P (676) (0) (0) (-52)),
    (P (676) (0) (0) (-52), P (637) (0) (0) (-65)),
    (P (637) (0) (0) (-65), P (624) (0) (0) (-52)),
    (P (624) (0) (0) (-52), P (598) (0) (0) (-52)),
    (P (598) (0) (0) (-52), P (598) (0) (0) (-26))] := by decide
theorem edges_t54 : edgesOf t54.verts = [
    (P (676) (0) (0) (-104), P (715) (0) (0) (-91)),
    (P (715) (0) (0) (-91), P (702) (0) (0) (-78)),
    (P (702) (0) (0) (-78), P (650) (0) (0) (-78)),
    (P (650) (0) (0) (-78), P (637) (0) (0) (-91)),
    (P (637) (0) (0) (-91), P (598) (0) (0) (-78)),
    (P (598) (0) (0) (-78), P (559) (0) (0) (-91)),
    (P (559) (0) (0) (-91), P (572) (0) (0) (-104)),
    (P (572) (0) (0) (-104), P (598) (0) (0) (-104)),
    (P (598) (0) (0) (-104), P (598) (0) (0) (-130)),
    (P (598) (0) (0) (-130), P (637) (0) (0) (-143)),
    (P (637) (0) (0) (-143), P (650) (0) (0) (-130)),
    (P (650) (0) (0) (-130), P (676) (0) (0) (-130)),
    (P (676) (0) (0) (-130), P (676) (0) (0) (-104))] := by decide
theorem edges_t55 : edgesOf t55.verts = [
    (P (754) (0) (0) (-130), P (793) (0) (0) (-143)),
    (P (793) (0) (0) (-143), P (806) (0) (0) (-130)),
    (P (806) (0) (0) (-130), P (780) (0) (0) (-104)),
    (P (780) (0) (0) (-104), P (754) (0) (0) (-104)),
    (P (754) (0) (0) (-104), P (754) (0) (0) (-78)),
    (P (754) (0) (0) (-78), P (715) (0) (0) (-65)),
    (P (715) (0) (0) (-65), P (702) (0) (0) (-78)),
    (P (702) (0) (0) (-78), P (715) (0) (0) (-91)),
    (P (715) (0) (0) (-91), P (676) (0) (0) (-104)),
    (P (676) (0) (0) (-104), P (676) (0) (0) (-130)),
    (P (676) (0) (0) (-130), P (702) (0) (0) (-130)),
    (P (702) (0) (0) (-130), P (715) (0) (0) (-143)),
    (P (715) (0) (0) (-143), P (754) (0) (0) (-130))] := by decide
theorem edges_t56 : edgesOf t56.verts = [
    (P (676) (0) (0) (-208), P (637) (0) (0) (-195)),
    (P (637) (0) (0) (-195), P (624) (0) (0) (-208)),
    (P (624) (0) (0) (-208), P (650) (0) (0) (-234)),
    (P (650) (0) (0) (-234), P (676) (0) (0) (-234)),
    (P (676) (0) (0) (-234), P (676) (0) (0) (-260)),
    (P (676) (0) (0) (-260), P (715) (0) (0) (-273)),
    (P (715) (0) (0) (-273), P (728) (0) (0) (-260)),
    (P (728) (0) (0) (-260), P (715) (0) (0) (-247)),
    (P (715) (0) (0) (-247), P (754) (0) (0) (-234)),
    (P (754) (0) (0) (-234), P (754) (0) (0) (-208)),
    (P (754) (0) (0) (-208), P (728) (0) (0) (-208)),
    (P (728) (0) (0) (-208), P (715) (0) (0) (-195)),
    (P (715) (0) (0) (-195), P (676) (0) (0) (-208))] := by decide
theorem edges_t57 : edgesOf t57.verts = [
    (P (689) (78) (-52) (-65), P (650) (78) (-52) (-52)),
    (P (650) (78) (-52) (-52), P (637) (78) (-52) (-65)),
    (P (637) (78) (-52) (-65), P (663) (78) (-52) (-91)),
    (P (663) (78) (-52) (-91), P (689) (78) (-52) (-91)),
    (P (689) (78) (-52) (-91), P (689) (78) (-52) (-117)),
    (P (689) (78) (-52) (-117), P (728) (78) (-52) (-130)),
    (P (728) (78) (-52) (-130), P (741) (78) (-52) (-117)),
    (P (741) (78) (-52) (-117), P (728) (78) (-52) (-104)),
    (P (728) (78) (-52) (-104), P (767) (78) (-52) (-91)),
    (P (767) (78) (-52) (-91), P (767) (78) (-52) (-65)),
    (P (767) (78) (-52) (-65), P (741) (78) (-52) (-65)),
    (P (741) (78) (-52) (-65), P (728) (78) (-52) (-52)),
    (P (728) (78) (-52) (-52), P (689) (78) (-52) (-65))] := by decide
theorem edges_t58 : edgesOf t58.verts = [
    (P (676) (0) (0) (-156), P (715) (0) (0) (-143)),
    (P (715) (0) (0) (-143), P (702) (0) (0) (-130)),
    (P (702) (0) (0) (-130), P (650) (0) (0) (-130)),
    (P (650) (0) (0) (-130), P (637) (0) (0) (-143)),
    (P (637) (0) (0) (-143), P (598) (0) (0) (-130)),
    (P (598) (0) (0) (-130), P (559) (0) (0) (-143)),
    (P (559) (0) (0) (-143), P (572) (0) (0) (-156)),
    (P (572) (0) (0) (-156), P (598) (0) (0) (-156)),
    (P (598) (0) (0) (-156), P (598) (0) (0) (-182)),
    (P (598) (0) (0) (-182), P (637) (0) (0) (-195)),
    (P (637) (0) (0) (-195), P (650) (0) (0) (-182)),
    (P (650) (0) (0) (-182), P (676) (0) (0) (-182)),
    (P (676) (0) (0) (-182), P (676) (0) (0) (-156))] := by decide
theorem edges_t59 : edgesOf t59.verts = [
    (P (754) (0) (0) (-182), P (793) (0) (0) (-195)),
    (P (793) (0) (0) (-195), P (780) (0) (0) (-208)),
    (P (780) (0) (0) (-208), P (728) (0) (0) (-208)),
    (P (728) (0) (0) (-208), P (715) (0) (0) (-195)),
    (P (715) (0) (0) (-195), P (676) (0) (0) (-208)),
    (P (676) (0) (0) (-208), P (637) (0) (0) (-195)),
    (P (637) (0) (0) (-195), P (650) (0) (0) (-182)),
    (P (650) (0) (0) (-182), P (676) (0) (0) (-182)),
    (P (676) (0) (0) (-182), P (676) (0) (0) (-156)),
    (P (676) (0) (0) (-156), P (715) (0) (0) (-143)),
    (P (715) (0) (0) (-143), P (728) (0) (0) (-156)),
    (P (728) (0) (0) (-156), P (754) (0) (0) (-156)),
    (P (754) (0) (0) (-156), P (754) (0) (0) (-182))] := by decide
theorem edges_t60 : edgesOf t60.verts = [
    (P (598) (0) (0) (-234), P (559) (0) (0) (-221)),
    (P (559) (0) (0) (-221), P (546) (0) (0) (-234)),
    (P (546) (0) (0) (-234), P (572) (0) (0) (-260)),
    (P (572) (0) (0) (-260), P (598) (0) (0) (-260)),
    (P (598) (0) (0) (-260), P (598) (0) (0) (-286)),
    (P (598) (0) (0) (-286), P (637) (0) (0) (-299)),
    (P (637) (0) (0) (-299), P (650) (0) (0) (-286)),
    (P (650) (0) (0) (-286), P (637) (0) (0) (-273)),
    (P (637) (0) (0) (-273), P (676) (0) (0) (-260)),
    (P (676) (0) (0) (-260), P (676) (0) (0) (-234)),
    (P (676) (0) (0) (-234), P (650) (0) (0) (-234)),
    (P (650) (0) (0) (-234), P (637) (0) (0) (-221)),
    (P (637) (0) (0) (-221), P (598) (0) (0) (-234))] := by decide
theorem edges_t61 : edgesOf t61.verts = [
    (P (598) (0) (0) (-182), P (598) (0) (0) (-156)),
    (P (598) (0) (0) (-156), P (572) (0) (0) (-156)),
    (P (572) (0) (0) (-156), P (546) (0) (0) (-182)),
    (P (546) (0) (0) (-182), P (559) (0) (0) (-195)),
    (P (559) (0) (0) (-195), P (520) (0) (0) (-208)),
    (P (520) (0) (0) (-208), P (520) (0) (0) (-234)),
    (P (520) (0) (0) (-234), P (546) (0) (0) (-234)),
    (P (546) (0) (0) (-234), P (559) (0) (0) (-221)),
    (P (559) (0) (0) (-221), P (598) (0) (0) (-234)),
    (P (598) (0) (0) (-234), P (637) (0) (0) (-221)),
    (P (637) (0) (0) (-221), P (624) (0) (0) (-208)),
    (P (624) (0) (0) (-208), P (637) (0) (0) (-195)),
    (P (637) (0) (0) (-195), P (598) (0) (0) (-182))] := by decide
theorem edges_t62 : edgesOf t62.verts = [
    (P (832) (0) (0) (-208), P (832) (0) (0) (-234)),
    (P (832) (0) (0) (-234), P (858) (0) (0) (-234)),
    (P (858) (0) (0) (-234), P (884) (0) (0) (-208)),
    (P (884) (0) (0) (-208), P (871) (0) (0) (-195)),
    (P (871) (0) (0) (-195), P (910) (0) (0) (-182)),
    (P (910) (0) (0) (-182), P (910) (0) (0) (-156)),
    (P (910) (0) (0) (-156), P (884) (0) (0) (-156)),
    (P (884) (0) (0) (-156), P (871) (0) (0) (-169)),
    (P (871) (0) (0) (-169), P (832) (0) (0) (-156)),
    (P (832) (0) (0) (-156), P (793) (0) (0) (-169)),
    (P (793) (0) (0) (-169), P (806) (0) (0) (-182)),
    (P (806) (0) (0) (-182), P (793) (0) (0) (-195)),
    (P (793) (0) (0) (-195), P (832) (0) (0) (-208))] := by decide
theorem edges_t63 : edgesOf t63.verts = [
    (P (754) (0) (0) (-234), P (715) (0) (0) (-247)),
    (P (715) (0) (0) (-247), P (728) (0) (0) (-260)),
    (P (728) (0) (0) (-260), P (780) (0) (0) (-260)),
    (P (780) (0) (0) (-260), P (793) (0) (0) (-247)),
    (P (793) (0) (0) (-247), P (832) (0) (0) (-260)),
    (P (832) (0) (0) (-260), P (871) (0) (0) (-247)),
    (P (871) (0) (0) (-247), P (858) (0) (0) (-234)),
    (P (858) (0) (0) (-234), P (832) (0) (0) (-234)),
    (P (832) (0) (0) (-234), P (832) (0) (0) (-208)),
    (P (832) (0) (0) (-208), P (793) (0) (0) (-195)),
    (P (793) (0) (0) (-195), P (780) (0) (0) (-208)),
    (P (780) (0) (0) (-208), P (754) (0) (0) (-208)),
    (P (754) (0) (0) (-208), P (754) (0) (0) (-234))] := by decide
theorem edges_t64 : edgesOf t64.verts = [
    (P (988) (0) (0) (-260), P (949) (0) (0) (-273)),
    (P (949) (0) (0) (-273), P (962) (0) (0) (-286)),
    (P (962) (0) (0) (-286), P (1014) (0) (0) (-286)),
    (P (1014) (0) (0) (-286), P (1027) (0) (0) (-273)),
    (P (1027) (0) (0) (-273), P (1066) (0) (0) (-286)),
    (P (1066) (0) (0) (-286), P (1105) (0) (0) (-273)),
    (P (1105) (0) (0) (-273), P (1092) (0) (0) (-260)),
    (P (1092) (0) (0) (-260), P (1066) (0) (0) (-260)),
    (P (1066) (0) (0) (-260), P (1066) (0) (0) (-234)),
    (P (1066) (0) (0) (-234), P (1027) (0) (0) (-221)),
    (P (1027) (0) (0) (-221), P (1014) (0) (0) (-234)),
    (P (1014) (0) (0) (-234), P (988) (0) (0) (-234)),
    (P (988) (0) (0) (-234), P (988) (0) (0) (-260))] := by decide
theorem edges_t65 : edgesOf t65.verts = [
    (P (910) (0) (0) (-182), P (871) (0) (0) (-195)),
    (P (871) (0) (0) (-195), P (884) (0) (0) (-208)),
    (P (884) (0) (0) (-208), P (936) (0) (0) (-208)),
    (P (936) (0) (0) (-208), P (949) (0) (0) (-195)),
    (P (949) (0) (0) (-195), P (988) (0) (0) (-208)),
    (P (988) (0) (0) (-208), P (1027) (0) (0) (-195)),
    (P (1027) (0) (0) (-195), P (1014) (0) (0) (-182)),
    (P (1014) (0) (0) (-182), P (988) (0) (0) (-182)),
    (P (988) (0) (0) (-182), P (988) (0) (0) (-156)),
    (P (988) (0) (0) (-156), P (949) (0) (0) (-143)),
    (P (949) (0) (0) (-143), P (936) (0) (0) (-156)),
    (P (936) (0) (0) (-156), P (910) (0) (0) (-156)),
    (P (910) (0) (0) (-156), P (910) (0) (0) (-182))] := by decide
theorem edges_t66 : edgesOf t66.verts = [
    (P (910) (0) (0) (-234), P (910) (0) (0) (-208)),
    (P (910) (0) (0) (-208), P (884) (0) (0) (-208)),
    (P (884) (0) (0) (-208), P (858) (0) (0) (-234)),
    (P (858) (0) (0) (-234), P (871) (0) (0) (-247)),
    (P (871) (0) (0) (-247), P (832) (0) (0) (-260)),
    (P (832) (0) (0) (-260), P (832) (0) (0) (-286)),
    (P (832) (0) (0) (-286), P (858) (0) (0) (-286)),
    (P (858) (0) (0) (-286), P (871) (0) (0) (-273)),
    (P (871) (0) (0) (-273), P (910) (0) (0) (-286)),
    (P (910) (0) (0) (-286), P (949) (0) (0) (-273)),
    (P (949) (0) (0) (-273), P (936) (0) (0) (-260)),
    (P (936) (0) (0) (-260), P (949) (0) (0) (-247)),
    (P (949) (0) (0) (-247), P (910) (0) (0) (-234))] := by decide
theorem edges_t67 : edgesOf t67.verts = [
    (P (988) (0) (0) (-208), P (1027) (0) (0) (-195)),
    (P (1027) (0) (0) (-195), P (1040) (0) (0) (-208)),
    (P (1040) (0) (0) (-208), P (1014) (0) (0) (-234)),
    (P (1014) (0) (0) (-234), P (988) (0) (0) (-234)),
    (P (988) (0) (0) (-234), P (988) (0) (0) (-260)),
    (P (988) (0) (0) (-260), P (949) (0) (0) (-273)),
    (P (949) (0) (0) (-273), P (936) (0) (0) (-260)),
    (P (936) (0) (0) (-260), P (949) (0) (0) (-247)),
    (P (949) (0) (0) (-247), P (910) (0) (0) (-234)),
    (P (910) (0) (0) (-234), P (910) (0) (0) (-208)),
    (P (910) (0) (0) (-208), P (936) (0) (0) (-208)),
    (P (936) (0) (0) (-208), P (949) (0) (0) (-195)),
    (P (949) (0) (0) (-195), P (988) (0) (0) (-208))] := by decide
theorem edges_t68 : edgesOf t68.verts = [
    (P (988) (0) (0) (-312), P (949) (0) (0) (-325)),
    (P (949) (0) (0) (-325), P (962) (0) (0) (-338)),
    (P (962) (0) (0) (-338), P (1014) (0) (0) (-338)),
    (P (1014) (0) (0) (-338), P (1027) (0) (0) (-325)),
    (P (1027) (0) (0) (-325), P (1066) (0) (0) (-338)),
    (P (1066) (0) (0) (-338), P (1105) (0) (0) (-325)),
    (P (1105) (0) (0) (-325), P (1092) (0) (0) (-312)),
    (P (1092) (0) (0) (-312), P (1066) (0) (0) (-312)),
    (P (1066) (0) (0) (-312), P (1066) (0) (0) (-286)),
    (P (1066) (0) (0) (-286), P (1027) (0) (0) (-273)),
    (P (1027) (0) (0) (-273), P (1014) (0) (0) (-286)),
    (P (1014) (0) (0) (-286), P (988) (0) (0) (-286)),
    (P (988) (0) (0) (-286), P (988) (0) (0) (-312))] := by decide
theorem edges_t69 : edgesOf t69.verts = [
    (P (910) (0) (0) (-286), P (871) (0) (0) (-273)),
    (P (871) (0) (0) (-273), P (858) (0) (0) (-286)),
    (P (858) (0) (0) (-286), P (884) (0) (0) (-312)),
    (P (884) (0) (0) (-312), P (910) (0) (0) (-312)),
    (P (910) (0) (0) (-312), P (910) (0) (0) (-338)),
    (P (910) (0) (0) (-338), P (949) (0) (0) (-351)),
    (P (949) (0) (0) (-351), P (962) (0) (0) (-338)),
    (P (962) (0) (0) (-338), P (949) (0) (0) (-325)),
    (P (949) (0) (0) (-325), P (988) (0) (0) (-312)),
    (P (988) (0) (0) (-312), P (988) (0) (0) (-286)),
    (P (988) (0) (0) (-286), P (962) (0) (0) (-286)),
    (P (962) (0) (0) (-286), P (949) (0) (0) (-273)),
    (P (949) (0) (0) (-273), P (910) (0) (0) (-286))] := by decide
theorem edges_t70 : edgesOf t70.verts = [
    (P (1066) (0) (0) (-182), P (1105) (0) (0) (-195)),
    (P (1105) (0) (0) (-195), P (1118) (0) (0) (-182)),
    (P (1118) (0) (0) (-182), P (1092) (0) (0) (-156)),
    (P (1092) (0) (0) (-156), P (1066) (0) (0) (-156)),
    (P (1066) (0) (0) (-156), P (1066) (0) (0) (-130)),
    (P (1066) (0) (0) (-130), P (1027) (0) (0) (-117)),
    (P (1027) (0) (0) (-117), P (1014) (0) (0) (-130)),
    (P (1014) (0) (0) (-130), P (1027) (0) (0) (-143)),
    (P (1027) (0) (0) (-143), P (988) (0) (0) (-156)),
    (P (988) (0) (0) (-156), P (988) (0) (0) (-182)),
    (P (988) (0) (0) (-182), P (1014) (0) (0) (-182)),
    (P (1014) (0) (0) (-182), P (1027) (0) (0) (-195)),
    (P (1027) (0) (0) (-195), P (1066) (0) (0) (-182))] := by decide
theorem edges_t71 : edgesOf t71.verts = [
    (P (1066) (0) (0) (-234), P (1066) (0) (0) (-260)),
    (P (1066) (0) (0) (-260), P (1092) (0) (0) (-260)),
    (P (1092) (0) (0) (-260), P (1118) (0) (0) (-234)),
    (P (1118) (0) (0) (-234), P (1105) (0) (0) (-221)),
    (P (1105) (0) (0) (-221), P (1144) (0) (0) (-208)),
    (P (1144) (0) (0) (-208), P (1144) (0) (0) (-182)),
    (P (1144) (0) (0) (-182), P (1118) (0) (0) (-182)),
    (P (1118) (0) (0) (-182), P (1105) (0) (0) (-195)),
    (P (1105) (0) (0) (-195), P (1066) (0) (0) (-182)),
    (P (1066) (0) (0) (-182), P (1027) (0) (0) (-195)),
    (P (1027) (0) (0) (-195), P (1040) (0) (0) (-208)),
    (P (1040) (0) (0) (-208), P (1027) (0) (0) (-221)),
    (P (1027) (0) (0) (-221), P (1066) (0) (0) (-234))] := by decide
theorem edges_t72 : edgesOf t72.verts = [
    (P (130) (0) (0) (182), P (130) (0) (0) (208)),
    (P (130) (0) (0) (208), P (104) (0) (0) (208)),
    (P (104) (0) (0) (208), P (78) (0) (0) (182)),
    (P (78) (0) (0) (182), P (91) (0) (0) (169)),
    (P (91) (0) (0) (169), P (52) (0) (0) (156)),
    (P (52) (0) (0) (156), P (52) (0) (0) (130)),
    (P (52) (0) (0) (130), P (78) (0) (0) (130)),
    (P (78) (0) (0) (130), P (91) (0) (0) (143)),
    (P (91) (0) (0) (143), P (130) (0) (0) (130)),
    (P (130) (0) (0) (130), P (169) (0) (0) (143)),
    (P (169) (0) (0) (143), P (156) (0) (0) (156)),
    (P (156) (0) (0) (156), P (169) (0) (0) (169)),
    (P (169) (0) (0) (169), P (130) (0) (0) (182))] := by decide
theorem edges_t73 : edgesOf t73.verts = [
    (P (208) (0) (0) (208), P (247) (0) (0) (221)),
    (P (247) (0) (0) (221), P (234) (0) (0) (234)),
    (P (234) (0) (0) (234), P (182) (0) (0) (234)),
    (P (182) (0) (0) (234), P (169) (0) (0) (221)),
    (P (169) (0) (0) (221), P (130) (0) (0) (234)),
    (P (130) (0) (0) (234), P (91) (0) (0) (221)),
    (P (91) (0) (0) (221), P (104) (0) (0) (208)),
    (P (104) (0) (0) (208), P (130) (0) (0) (208)),
    (P (130) (0) (0) (208), P (130) (0) (0) (182)),
    (P (130) (0) (0) (182), P (169) (0) (0) (169)),
    (P (169) (0) (0) (169), P (182) (0) (0) (182)),
    (P (182) (0) (0) (182), P (208) (0) (0) (182)),
    (P (208) (0) (0) (182), P (208) (0) (0) (208))] := by decide
theorem edges_t74 : edgesOf t74.verts = [
    (P (286) (0) (0) (78), P (325) (0) (0) (91)),
    (P (325) (0) (0) (91), P (312) (0) (0) (104)),
    (P (312) (0) (0) (104), P (260) (0) (0) (104)),
    (P (260) (0) (0) (104), P (247) (0) (0) (91)),
    (P (247) (0) (0) (91), P (208) (0) (0) (104)),
    (P (208) (0) (0) (104), P (169) (0) (0) (91)),
    (P (169) (0) (0) (91), P (182) (0) (0) (78)),
    (P (182) (0) (0) (78), P (208) (0) (0) (78)),
    (P (208) (0) (0) (78), P (208) (0) (0) (52)),
    (P (208) (0) (0) (52), P (247) (0) (0) (39)),
    (P (247) (0) (0) (39), P (260) (0) (0) (52)),
    (P (260) (0) (0) (52), P (286) (0) (0) (52)),
    (P (286) (0) (0) (52), P (286) (0) (0) (78))] := by decide
theorem edges_t75 : edgesOf t75.verts = [
    (P (520) (0) (0) (-104), P (559) (0) (0) (-117)),
    (P (559) (0) (0) (-117), P (572) (0) (0) (-104)),
    (P (572) (0) (0) (-104), P (546) (0) (0) (-78)),
    (P (546) (0) (0) (-78), P (520) (0) (0) (-78)),
    (P (520) (0) (0) (-78), P (520) (0) (0) (-52)),
    (P (520) (0) (0) (-52), P (481) (0) (0) (-39)),
    (P (481) (0) (0) (-39), P (468) (0) (0) (-52)),
    (P (468) (0) (0) (-52), P (481) (0) (0) (-65)),
    (P (481) (0) (0) (-65), P (442) (0) (0) (-78)),
    (P (442) (0) (0) (-78), P (442) (0) (0) (-104)),
    (P (442) (0) (0) (-104), P (468) (0) (0) (-104)),
    (P (468) (0) (0) (-104), P (481) (0) (0) (-117)),
    (P (481) (0) (0) (-117), P (520) (0) (0) (-104))] := by decide
theorem edges_t76 : edgesOf t76.verts = [
    (P (520) (0) (0) (-156), P (520) (0) (0) (-182)),
    (P (520) (0) (0) (-182), P (546) (0) (0) (-182)),
    (P (546) (0) (0) (-182), P (572) (0) (0) (-156)),
    (P (572) (0) (0) (-156), P (559) (0) (0) (-143)),
    (P (559) (0) (0) (-143), P (598) (0) (0) (-130)),
    (P (598) (0) (0) (-130), P (598) (0) (0) (-104)),
    (P (598) (0) (0) (-104), P (572) (0) (0) (-104)),
    (P (572) (0) (0) (-104), P (559) (0) (0) (-117)),
    (P (559) (0) (0) (-117), P (520) (0) (0) (-104)),
    (P (520) (0) (0) (-104), P (481) (0) (0) (-117)),
    (P (481) (0) (0) (-117), P (494) (0) (0) (-130)),
    (P (494) (0) (0) (-130), P (481) (0) (0) (-143)),
    (P (481) (0) (0) (-143), P (520) (0) (0) (-156))] := by decide
theorem self_t0 : selfOK t0 = true := by decide
theorem self_t1 : selfOK t1 = true := by decide
theorem self_t2 : selfOK t2 = true := by decide
theorem self_t3 : selfOK t3 = true := by decide
theorem self_t4 : selfOK t4 = true := by decide
theorem self_t5 : selfOK t5 = true := by decide
theorem self_t6 : selfOK t6 = true := by decide
theorem self_t7 : selfOK t7 = true := by decide
theorem self_t8 : selfOK t8 = true := by decide
theorem self_t9 : selfOK t9 = true := by decide
theorem self_t10 : selfOK t10 = true := by decide
theorem self_t11 : selfOK t11 = true := by decide
theorem self_t12 : selfOK t12 = true := by decide
theorem self_t13 : selfOK t13 = true := by decide
theorem self_t14 : selfOK t14 = true := by decide
theorem self_t15 : selfOK t15 = true := by decide
theorem self_t16 : selfOK t16 = true := by decide
theorem self_t17 : selfOK t17 = true := by decide
theorem self_t18 : selfOK t18 = true := by decide
theorem self_t19 : selfOK t19 = true := by decide
theorem self_t20 : selfOK t20 = true := by decide
theorem self_t21 : selfOK t21 = true := by decide
theorem self_t22 : selfOK t22 = true := by decide
theorem self_t23 : selfOK t23 = true := by decide
theorem self_t24 : selfOK t24 = true := by decide
theorem self_t25 : selfOK t25 = true := by decide
theorem self_t26 : selfOK t26 = true := by decide
theorem self_t27 : selfOK t27 = true := by decide
theorem self_t28 : selfOK t28 = true := by decide
theorem self_t29 : selfOK t29 = true := by decide
theorem self_t30 : selfOK t30 = true := by decide
theorem self_t31 : selfOK t31 = true := by decide
theorem self_t32 : selfOK t32 = true := by decide
theorem self_t33 : selfOK t33 = true := by decide
theorem self_t34 : selfOK t34 = true := by decide
theorem self_t35 : selfOK t35 = true := by decide
theorem self_t36 : selfOK t36 = true := by decide
theorem self_t37 : selfOK t37 = true := by decide
theorem self_t38 : selfOK t38 = true := by decide
theorem self_t39 : selfOK t39 = true := by decide
theorem self_t40 : selfOK t40 = true := by decide
theorem self_t41 : selfOK t41 = true := by decide
theorem self_t42 : selfOK t42 = true := by decide
theorem self_t43 : selfOK t43 = true := by decide
theorem self_t44 : selfOK t44 = true := by decide
theorem self_t45 : selfOK t45 = true := by decide
theorem self_t46 : selfOK t46 = true := by decide
theorem self_t47 : selfOK t47 = true := by decide
theorem self_t48 : selfOK t48 = true := by decide
theorem self_t49 : selfOK t49 = true := by decide
theorem self_t50 : selfOK t50 = true := by decide
theorem self_t51 : selfOK t51 = true := by decide
theorem self_t52 : selfOK t52 = true := by decide
theorem self_t53 : selfOK t53 = true := by decide
theorem self_t54 : selfOK t54 = true := by decide
theorem self_t55 : selfOK t55 = true := by decide
theorem self_t56 : selfOK t56 = true := by decide
theorem self_t57 : selfOK t57 = true := by decide
theorem self_t58 : selfOK t58 = true := by decide
theorem self_t59 : selfOK t59 = true := by decide
theorem self_t60 : selfOK t60 = true := by decide
theorem self_t61 : selfOK t61 = true := by decide
theorem self_t62 : selfOK t62 = true := by decide
theorem self_t63 : selfOK t63 = true := by decide
theorem self_t64 : selfOK t64 = true := by decide
theorem self_t65 : selfOK t65 = true := by decide
theorem self_t66 : selfOK t66 = true := by decide
theorem self_t67 : selfOK t67 = true := by decide
theorem self_t68 : selfOK t68 = true := by decide
theorem self_t69 : selfOK t69 = true := by decide
theorem self_t70 : selfOK t70 = true := by decide
theorem self_t71 : selfOK t71 = true := by decide
theorem self_t72 : selfOK t72 = true := by decide
theorem self_t73 : selfOK t73 = true := by decide
theorem self_t74 : selfOK t74 = true := by decide
theorem self_t75 : selfOK t75 = true := by decide
theorem self_t76 : selfOK t76 = true := by decide
theorem area_t0 : area2 t0.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t0 : (area2 t0.verts).sign = 1 := by decide
theorem area_ok_t0 : areaOK t0 = true := by decide
theorem area_t1 : area2 t1.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t1 : (area2 t1.verts).sign = 1 := by decide
theorem area_ok_t1 : areaOK t1 = true := by decide
theorem area_t2 : area2 t2.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t2 : (area2 t2.verts).sign = 1 := by decide
theorem area_ok_t2 : areaOK t2 = true := by decide
theorem area_t3 : area2 t3.verts = ⟨0, -10816⟩ := by decide
theorem area_sign_t3 : (area2 t3.verts).sign = -1 := by decide
theorem area_ok_t3 : areaOK t3 = true := by decide
theorem area_t4 : area2 t4.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t4 : (area2 t4.verts).sign = 1 := by decide
theorem area_ok_t4 : areaOK t4 = true := by decide
theorem area_t5 : area2 t5.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t5 : (area2 t5.verts).sign = 1 := by decide
theorem area_ok_t5 : areaOK t5 = true := by decide
theorem area_t6 : area2 t6.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t6 : (area2 t6.verts).sign = 1 := by decide
theorem area_ok_t6 : areaOK t6 = true := by decide
theorem area_t7 : area2 t7.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t7 : (area2 t7.verts).sign = 1 := by decide
theorem area_ok_t7 : areaOK t7 = true := by decide
theorem area_t8 : area2 t8.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t8 : (area2 t8.verts).sign = 1 := by decide
theorem area_ok_t8 : areaOK t8 = true := by decide
theorem area_t9 : area2 t9.verts = ⟨0, -10816⟩ := by decide
theorem area_sign_t9 : (area2 t9.verts).sign = -1 := by decide
theorem area_ok_t9 : areaOK t9 = true := by decide
theorem area_t10 : area2 t10.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t10 : (area2 t10.verts).sign = 1 := by decide
theorem area_ok_t10 : areaOK t10 = true := by decide
theorem area_t11 : area2 t11.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t11 : (area2 t11.verts).sign = 1 := by decide
theorem area_ok_t11 : areaOK t11 = true := by decide
theorem area_t12 : area2 t12.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t12 : (area2 t12.verts).sign = 1 := by decide
theorem area_ok_t12 : areaOK t12 = true := by decide
theorem area_t13 : area2 t13.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t13 : (area2 t13.verts).sign = 1 := by decide
theorem area_ok_t13 : areaOK t13 = true := by decide
theorem area_t14 : area2 t14.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t14 : (area2 t14.verts).sign = 1 := by decide
theorem area_ok_t14 : areaOK t14 = true := by decide
theorem area_t15 : area2 t15.verts = ⟨0, -10816⟩ := by decide
theorem area_sign_t15 : (area2 t15.verts).sign = -1 := by decide
theorem area_ok_t15 : areaOK t15 = true := by decide
theorem area_t16 : area2 t16.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t16 : (area2 t16.verts).sign = 1 := by decide
theorem area_ok_t16 : areaOK t16 = true := by decide
theorem area_t17 : area2 t17.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t17 : (area2 t17.verts).sign = 1 := by decide
theorem area_ok_t17 : areaOK t17 = true := by decide
theorem area_t18 : area2 t18.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t18 : (area2 t18.verts).sign = 1 := by decide
theorem area_ok_t18 : areaOK t18 = true := by decide
theorem area_t19 : area2 t19.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t19 : (area2 t19.verts).sign = 1 := by decide
theorem area_ok_t19 : areaOK t19 = true := by decide
theorem area_t20 : area2 t20.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t20 : (area2 t20.verts).sign = 1 := by decide
theorem area_ok_t20 : areaOK t20 = true := by decide
theorem area_t21 : area2 t21.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t21 : (area2 t21.verts).sign = 1 := by decide
theorem area_ok_t21 : areaOK t21 = true := by decide
theorem area_t22 : area2 t22.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t22 : (area2 t22.verts).sign = 1 := by decide
theorem area_ok_t22 : areaOK t22 = true := by decide
theorem area_t23 : area2 t23.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t23 : (area2 t23.verts).sign = 1 := by decide
theorem area_ok_t23 : areaOK t23 = true := by decide
theorem area_t24 : area2 t24.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t24 : (area2 t24.verts).sign = 1 := by decide
theorem area_ok_t24 : areaOK t24 = true := by decide
theorem area_t25 : area2 t25.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t25 : (area2 t25.verts).sign = 1 := by decide
theorem area_ok_t25 : areaOK t25 = true := by decide
theorem area_t26 : area2 t26.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t26 : (area2 t26.verts).sign = 1 := by decide
theorem area_ok_t26 : areaOK t26 = true := by decide
theorem area_t27 : area2 t27.verts = ⟨0, -10816⟩ := by decide
theorem area_sign_t27 : (area2 t27.verts).sign = -1 := by decide
theorem area_ok_t27 : areaOK t27 = true := by decide
theorem area_t28 : area2 t28.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t28 : (area2 t28.verts).sign = 1 := by decide
theorem area_ok_t28 : areaOK t28 = true := by decide
theorem area_t29 : area2 t29.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t29 : (area2 t29.verts).sign = 1 := by decide
theorem area_ok_t29 : areaOK t29 = true := by decide
theorem area_t30 : area2 t30.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t30 : (area2 t30.verts).sign = 1 := by decide
theorem area_ok_t30 : areaOK t30 = true := by decide
theorem area_t31 : area2 t31.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t31 : (area2 t31.verts).sign = 1 := by decide
theorem area_ok_t31 : areaOK t31 = true := by decide
theorem area_t32 : area2 t32.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t32 : (area2 t32.verts).sign = 1 := by decide
theorem area_ok_t32 : areaOK t32 = true := by decide
theorem area_t33 : area2 t33.verts = ⟨0, -10816⟩ := by decide
theorem area_sign_t33 : (area2 t33.verts).sign = -1 := by decide
theorem area_ok_t33 : areaOK t33 = true := by decide
theorem area_t34 : area2 t34.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t34 : (area2 t34.verts).sign = 1 := by decide
theorem area_ok_t34 : areaOK t34 = true := by decide
theorem area_t35 : area2 t35.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t35 : (area2 t35.verts).sign = 1 := by decide
theorem area_ok_t35 : areaOK t35 = true := by decide
theorem area_t36 : area2 t36.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t36 : (area2 t36.verts).sign = 1 := by decide
theorem area_ok_t36 : areaOK t36 = true := by decide
theorem area_t37 : area2 t37.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t37 : (area2 t37.verts).sign = 1 := by decide
theorem area_ok_t37 : areaOK t37 = true := by decide
theorem area_t38 : area2 t38.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t38 : (area2 t38.verts).sign = 1 := by decide
theorem area_ok_t38 : areaOK t38 = true := by decide
theorem area_t39 : area2 t39.verts = ⟨0, -10816⟩ := by decide
theorem area_sign_t39 : (area2 t39.verts).sign = -1 := by decide
theorem area_ok_t39 : areaOK t39 = true := by decide
theorem area_t40 : area2 t40.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t40 : (area2 t40.verts).sign = 1 := by decide
theorem area_ok_t40 : areaOK t40 = true := by decide
theorem area_t41 : area2 t41.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t41 : (area2 t41.verts).sign = 1 := by decide
theorem area_ok_t41 : areaOK t41 = true := by decide
theorem area_t42 : area2 t42.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t42 : (area2 t42.verts).sign = 1 := by decide
theorem area_ok_t42 : areaOK t42 = true := by decide
theorem area_t43 : area2 t43.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t43 : (area2 t43.verts).sign = 1 := by decide
theorem area_ok_t43 : areaOK t43 = true := by decide
theorem area_t44 : area2 t44.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t44 : (area2 t44.verts).sign = 1 := by decide
theorem area_ok_t44 : areaOK t44 = true := by decide
theorem area_t45 : area2 t45.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t45 : (area2 t45.verts).sign = 1 := by decide
theorem area_ok_t45 : areaOK t45 = true := by decide
theorem area_t46 : area2 t46.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t46 : (area2 t46.verts).sign = 1 := by decide
theorem area_ok_t46 : areaOK t46 = true := by decide
theorem area_t47 : area2 t47.verts = ⟨0, -10816⟩ := by decide
theorem area_sign_t47 : (area2 t47.verts).sign = -1 := by decide
theorem area_ok_t47 : areaOK t47 = true := by decide
theorem area_t48 : area2 t48.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t48 : (area2 t48.verts).sign = 1 := by decide
theorem area_ok_t48 : areaOK t48 = true := by decide
theorem area_t49 : area2 t49.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t49 : (area2 t49.verts).sign = 1 := by decide
theorem area_ok_t49 : areaOK t49 = true := by decide
theorem area_t50 : area2 t50.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t50 : (area2 t50.verts).sign = 1 := by decide
theorem area_ok_t50 : areaOK t50 = true := by decide
theorem area_t51 : area2 t51.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t51 : (area2 t51.verts).sign = 1 := by decide
theorem area_ok_t51 : areaOK t51 = true := by decide
theorem area_t52 : area2 t52.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t52 : (area2 t52.verts).sign = 1 := by decide
theorem area_ok_t52 : areaOK t52 = true := by decide
theorem area_t53 : area2 t53.verts = ⟨0, -10816⟩ := by decide
theorem area_sign_t53 : (area2 t53.verts).sign = -1 := by decide
theorem area_ok_t53 : areaOK t53 = true := by decide
theorem area_t54 : area2 t54.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t54 : (area2 t54.verts).sign = 1 := by decide
theorem area_ok_t54 : areaOK t54 = true := by decide
theorem area_t55 : area2 t55.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t55 : (area2 t55.verts).sign = 1 := by decide
theorem area_ok_t55 : areaOK t55 = true := by decide
theorem area_t56 : area2 t56.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t56 : (area2 t56.verts).sign = 1 := by decide
theorem area_ok_t56 : areaOK t56 = true := by decide
theorem area_t57 : area2 t57.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t57 : (area2 t57.verts).sign = 1 := by decide
theorem area_ok_t57 : areaOK t57 = true := by decide
theorem area_t58 : area2 t58.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t58 : (area2 t58.verts).sign = 1 := by decide
theorem area_ok_t58 : areaOK t58 = true := by decide
theorem area_t59 : area2 t59.verts = ⟨0, -10816⟩ := by decide
theorem area_sign_t59 : (area2 t59.verts).sign = -1 := by decide
theorem area_ok_t59 : areaOK t59 = true := by decide
theorem area_t60 : area2 t60.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t60 : (area2 t60.verts).sign = 1 := by decide
theorem area_ok_t60 : areaOK t60 = true := by decide
theorem area_t61 : area2 t61.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t61 : (area2 t61.verts).sign = 1 := by decide
theorem area_ok_t61 : areaOK t61 = true := by decide
theorem area_t62 : area2 t62.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t62 : (area2 t62.verts).sign = 1 := by decide
theorem area_ok_t62 : areaOK t62 = true := by decide
theorem area_t63 : area2 t63.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t63 : (area2 t63.verts).sign = 1 := by decide
theorem area_ok_t63 : areaOK t63 = true := by decide
theorem area_t64 : area2 t64.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t64 : (area2 t64.verts).sign = 1 := by decide
theorem area_ok_t64 : areaOK t64 = true := by decide
theorem area_t65 : area2 t65.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t65 : (area2 t65.verts).sign = 1 := by decide
theorem area_ok_t65 : areaOK t65 = true := by decide
theorem area_t66 : area2 t66.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t66 : (area2 t66.verts).sign = 1 := by decide
theorem area_ok_t66 : areaOK t66 = true := by decide
theorem area_t67 : area2 t67.verts = ⟨0, -10816⟩ := by decide
theorem area_sign_t67 : (area2 t67.verts).sign = -1 := by decide
theorem area_ok_t67 : areaOK t67 = true := by decide
theorem area_t68 : area2 t68.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t68 : (area2 t68.verts).sign = 1 := by decide
theorem area_ok_t68 : areaOK t68 = true := by decide
theorem area_t69 : area2 t69.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t69 : (area2 t69.verts).sign = 1 := by decide
theorem area_ok_t69 : areaOK t69 = true := by decide
theorem area_t70 : area2 t70.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t70 : (area2 t70.verts).sign = 1 := by decide
theorem area_ok_t70 : areaOK t70 = true := by decide
theorem area_t71 : area2 t71.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t71 : (area2 t71.verts).sign = 1 := by decide
theorem area_ok_t71 : areaOK t71 = true := by decide
theorem area_t72 : area2 t72.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t72 : (area2 t72.verts).sign = 1 := by decide
theorem area_ok_t72 : areaOK t72 = true := by decide
theorem area_t73 : area2 t73.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t73 : (area2 t73.verts).sign = 1 := by decide
theorem area_ok_t73 : areaOK t73 = true := by decide
theorem area_t74 : area2 t74.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t74 : (area2 t74.verts).sign = 1 := by decide
theorem area_ok_t74 : areaOK t74 = true := by decide
theorem area_t75 : area2 t75.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t75 : (area2 t75.verts).sign = 1 := by decide
theorem area_ok_t75 : areaOK t75 = true := by decide
theorem area_t76 : area2 t76.verts = ⟨0, 10816⟩ := by decide
theorem area_sign_t76 : (area2 t76.verts).sign = 1 := by decide
theorem area_ok_t76 : areaOK t76 = true := by decide

-- parejas con caja solapada: borde colineal descartado y pairOK
theorem colf_0_2 : colOverlapTile t0 t2 = false :=
  colOverlap_false_of_edgesP edges_t0 edges_t2 area_sign_t0 area_sign_t2 (by decide)
theorem par_0_2 : pairOK t0 t2 = true :=
  HatP0.par_0_2
theorem colf_0_3 : colOverlapTile t0 t3 = false :=
  colOverlap_false_of_edgesP edges_t0 edges_t3 area_sign_t0 area_sign_t3 (by decide)
theorem par_0_3 : pairOK t0 t3 = true :=
  HatP0.par_0_3
theorem colf_0_4 : colOverlapTile t0 t4 = false :=
  colOverlap_false_of_edgesP edges_t0 edges_t4 area_sign_t0 area_sign_t4 (by decide)
theorem par_0_4 : pairOK t0 t4 = true :=
  HatP0.par_0_4
theorem colf_0_5 : colOverlapTile t0 t5 = false :=
  colOverlap_false_of_edgesP edges_t0 edges_t5 area_sign_t0 area_sign_t5 (by decide)
theorem par_0_5 : pairOK t0 t5 = true :=
  HatP0.par_0_5
theorem colf_0_18 : colOverlapTile t0 t18 = false :=
  colOverlap_false_of_edgesP edges_t0 edges_t18 area_sign_t0 area_sign_t18 (by decide)
theorem par_0_18 : pairOK t0 t18 = true :=
  HatP0.par_0_18
theorem colf_0_19 : colOverlapTile t0 t19 = false :=
  colOverlap_false_of_edgesP edges_t0 edges_t19 area_sign_t0 area_sign_t19 (by decide)
theorem par_0_19 : pairOK t0 t19 = true :=
  HatP0.par_0_19
theorem colf_1_2 : colOverlapTile t1 t2 = false :=
  colOverlap_false_of_edgesP edges_t1 edges_t2 area_sign_t1 area_sign_t2 (by decide)
theorem par_1_2 : pairOK t1 t2 = true :=
  HatP0.par_1_2
theorem colf_1_3 : colOverlapTile t1 t3 = false :=
  colOverlap_false_of_edgesP edges_t1 edges_t3 area_sign_t1 area_sign_t3 (by decide)
theorem par_1_3 : pairOK t1 t3 = true :=
  HatP0.par_1_3
theorem colf_1_4 : colOverlapTile t1 t4 = false :=
  colOverlap_false_of_edgesP edges_t1 edges_t4 area_sign_t1 area_sign_t4 (by decide)
theorem par_1_4 : pairOK t1 t4 = true :=
  HatP0.par_1_4
theorem colf_1_5 : colOverlapTile t1 t5 = false :=
  colOverlap_false_of_edgesP edges_t1 edges_t5 area_sign_t1 area_sign_t5 (by decide)
theorem par_1_5 : pairOK t1 t5 = true :=
  HatP0.par_1_5
theorem colf_1_24 : colOverlapTile t1 t24 = false :=
  colOverlap_false_of_edgesP edges_t1 edges_t24 area_sign_t1 area_sign_t24 (by decide)
theorem par_1_24 : pairOK t1 t24 = true :=
  HatP0.par_1_24
theorem colf_1_74 : colOverlapTile t1 t74 = false :=
  colOverlap_false_of_edgesP edges_t1 edges_t74 area_sign_t1 area_sign_t74 (by decide)
theorem par_1_74 : pairOK t1 t74 = true :=
  HatP0.par_1_74
theorem colf_2_3 : colOverlapTile t2 t3 = false :=
  colOverlap_false_of_edgesP edges_t2 edges_t3 area_sign_t2 area_sign_t3 (by decide)
theorem par_2_3 : pairOK t2 t3 = true :=
  HatP0.par_2_3
theorem colf_2_19 : colOverlapTile t2 t19 = false :=
  colOverlap_false_of_edgesP edges_t2 edges_t19 area_sign_t2 area_sign_t19 (by decide)
theorem par_2_19 : pairOK t2 t19 = true :=
  HatP0.par_2_19
theorem colf_2_45 : colOverlapTile t2 t45 = false :=
  colOverlap_false_of_edgesP edges_t2 edges_t45 area_sign_t2 area_sign_t45 (by decide)
theorem par_2_45 : pairOK t2 t45 = true :=
  HatP0.par_2_45
theorem colf_2_47 : colOverlapTile t2 t47 = false :=
  colOverlap_false_of_edgesP edges_t2 edges_t47 area_sign_t2 area_sign_t47 (by decide)
theorem par_2_47 : pairOK t2 t47 = true :=
  HatP0.par_2_47
theorem colf_2_72 : colOverlapTile t2 t72 = false :=
  colOverlap_false_of_edgesP edges_t2 edges_t72 area_sign_t2 area_sign_t72 (by decide)
theorem par_2_72 : pairOK t2 t72 = true :=
  HatP0.par_2_72
theorem colf_2_74 : colOverlapTile t2 t74 = false :=
  colOverlap_false_of_edgesP edges_t2 edges_t74 area_sign_t2 area_sign_t74 (by decide)
theorem par_2_74 : pairOK t2 t74 = true :=
  HatP0.par_2_74
theorem colf_3_4 : colOverlapTile t3 t4 = false :=
  colOverlap_false_of_edgesP edges_t3 edges_t4 area_sign_t3 area_sign_t4 (by decide)
theorem par_3_4 : pairOK t3 t4 = true :=
  HatP0.par_3_4
theorem colf_3_5 : colOverlapTile t3 t5 = false :=
  colOverlap_false_of_edgesP edges_t3 edges_t5 area_sign_t3 area_sign_t5 (by decide)
theorem par_3_5 : pairOK t3 t5 = true :=
  HatP0.par_3_5
theorem colf_3_19 : colOverlapTile t3 t19 = false :=
  colOverlap_false_of_edgesP edges_t3 edges_t19 area_sign_t3 area_sign_t19 (by decide)
theorem par_3_19 : pairOK t3 t19 = true :=
  HatP0.par_3_19
theorem colf_3_74 : colOverlapTile t3 t74 = false :=
  colOverlap_false_of_edgesP edges_t3 edges_t74 area_sign_t3 area_sign_t74 (by decide)
theorem par_3_74 : pairOK t3 t74 = true :=
  HatP0.par_3_74
theorem colf_4_5 : colOverlapTile t4 t5 = false :=
  colOverlap_false_of_edgesP edges_t4 edges_t5 area_sign_t4 area_sign_t5 (by decide)
theorem par_4_5 : pairOK t4 t5 = true :=
  HatP0.par_4_5
theorem colf_4_7 : colOverlapTile t4 t7 = false :=
  colOverlap_false_of_edgesP edges_t4 edges_t7 area_sign_t4 area_sign_t7 (by decide)
theorem par_4_7 : pairOK t4 t7 = true :=
  HatP0.par_4_7
theorem colf_4_8 : colOverlapTile t4 t8 = false :=
  colOverlap_false_of_edgesP edges_t4 edges_t8 area_sign_t4 area_sign_t8 (by decide)
theorem par_4_8 : pairOK t4 t8 = true :=
  HatP0.par_4_8
theorem colf_4_23 : colOverlapTile t4 t23 = false :=
  colOverlap_false_of_edgesP edges_t4 edges_t23 area_sign_t4 area_sign_t23 (by decide)
theorem par_4_23 : pairOK t4 t23 = true :=
  HatP0.par_4_23
theorem colf_4_24 : colOverlapTile t4 t24 = false :=
  colOverlap_false_of_edgesP edges_t4 edges_t24 area_sign_t4 area_sign_t24 (by decide)
theorem par_4_24 : pairOK t4 t24 = true :=
  HatP0.par_4_24
theorem colf_5_8 : colOverlapTile t5 t8 = false :=
  colOverlap_false_of_edgesP edges_t5 edges_t8 area_sign_t5 area_sign_t8 (by decide)
theorem par_5_8 : pairOK t5 t8 = true :=
  HatP0.par_5_8
theorem colf_5_9 : colOverlapTile t5 t9 = false :=
  colOverlap_false_of_edgesP edges_t5 edges_t9 area_sign_t5 area_sign_t9 (by decide)
theorem par_5_9 : pairOK t5 t9 = true :=
  HatP0.par_5_9
theorem colf_6_7 : colOverlapTile t6 t7 = false :=
  colOverlap_false_of_edgesP edges_t6 edges_t7 area_sign_t6 area_sign_t7 (by decide)
theorem par_6_7 : pairOK t6 t7 = true :=
  HatP0.par_6_7
theorem colf_6_8 : colOverlapTile t6 t8 = false :=
  colOverlap_false_of_edgesP edges_t6 edges_t8 area_sign_t6 area_sign_t8 (by decide)
theorem par_6_8 : pairOK t6 t8 = true :=
  HatP0.par_6_8
theorem colf_6_9 : colOverlapTile t6 t9 = false :=
  colOverlap_false_of_edgesP edges_t6 edges_t9 area_sign_t6 area_sign_t9 (by decide)
theorem par_6_9 : pairOK t6 t9 = true :=
  HatP0.par_6_9
theorem colf_6_11 : colOverlapTile t6 t11 = false :=
  colOverlap_false_of_edgesP edges_t6 edges_t11 area_sign_t6 area_sign_t11 (by decide)
theorem par_6_11 : pairOK t6 t11 = true :=
  HatP0.par_6_11
theorem colf_6_20 : colOverlapTile t6 t20 = false :=
  colOverlap_false_of_edgesP edges_t6 edges_t20 area_sign_t6 area_sign_t20 (by decide)
theorem par_6_20 : pairOK t6 t20 = true :=
  HatP0.par_6_20
theorem colf_6_21 : colOverlapTile t6 t21 = false :=
  colOverlap_false_of_edgesP edges_t6 edges_t21 area_sign_t6 area_sign_t21 (by decide)
theorem par_6_21 : pairOK t6 t21 = true :=
  HatP0.par_6_21
theorem colf_7_8 : colOverlapTile t7 t8 = false :=
  colOverlap_false_of_edgesP edges_t7 edges_t8 area_sign_t7 area_sign_t8 (by decide)
theorem par_7_8 : pairOK t7 t8 = true :=
  HatP0.par_7_8
theorem colf_7_9 : colOverlapTile t7 t9 = false :=
  colOverlap_false_of_edgesP edges_t7 edges_t9 area_sign_t7 area_sign_t9 (by decide)
theorem par_7_9 : pairOK t7 t9 = true :=
  HatP0.par_7_9
theorem colf_7_10 : colOverlapTile t7 t10 = false :=
  colOverlap_false_of_edgesP edges_t7 edges_t10 area_sign_t7 area_sign_t10 (by decide)
theorem par_7_10 : pairOK t7 t10 = true :=
  HatP0.par_7_10
theorem colf_7_11 : colOverlapTile t7 t11 = false :=
  colOverlap_false_of_edgesP edges_t7 edges_t11 area_sign_t7 area_sign_t11 (by decide)
theorem par_7_11 : pairOK t7 t11 = true :=
  HatP0.par_7_11
theorem colf_7_23 : colOverlapTile t7 t23 = false :=
  colOverlap_false_of_edgesP edges_t7 edges_t23 area_sign_t7 area_sign_t23 (by decide)
theorem par_7_23 : pairOK t7 t23 = true :=
  HatP0.par_7_23
theorem colf_8_9 : colOverlapTile t8 t9 = false :=
  colOverlap_false_of_edgesP edges_t8 edges_t9 area_sign_t8 area_sign_t9 (by decide)
theorem par_8_9 : pairOK t8 t9 = true :=
  HatP0.par_8_9
theorem colf_8_11 : colOverlapTile t8 t11 = false :=
  colOverlap_false_of_edgesP edges_t8 edges_t11 area_sign_t8 area_sign_t11 (by decide)
theorem par_8_11 : pairOK t8 t11 = true :=
  HatP0.par_8_11
theorem colf_8_21 : colOverlapTile t8 t21 = false :=
  colOverlap_false_of_edgesP edges_t8 edges_t21 area_sign_t8 area_sign_t21 (by decide)
theorem par_8_21 : pairOK t8 t21 = true :=
  HatP0.par_8_21
theorem colf_9_10 : colOverlapTile t9 t10 = false :=
  colOverlap_false_of_edgesP edges_t9 edges_t10 area_sign_t9 area_sign_t10 (by decide)
theorem par_9_10 : pairOK t9 t10 = true :=
  HatP0.par_9_10
theorem colf_9_11 : colOverlapTile t9 t11 = false :=
  colOverlap_false_of_edgesP edges_t9 edges_t11 area_sign_t9 area_sign_t11 (by decide)
theorem par_9_11 : pairOK t9 t11 = true :=
  HatP0.par_9_11
theorem colf_9_21 : colOverlapTile t9 t21 = false :=
  colOverlap_false_of_edgesP edges_t9 edges_t21 area_sign_t9 area_sign_t21 (by decide)
theorem par_9_21 : pairOK t9 t21 = true :=
  HatP0.par_9_21
theorem colf_9_23 : colOverlapTile t9 t23 = false :=
  colOverlap_false_of_edgesP edges_t9 edges_t23 area_sign_t9 area_sign_t23 (by decide)
theorem par_9_23 : pairOK t9 t23 = true :=
  HatP0.par_9_23
theorem colf_10_11 : colOverlapTile t10 t11 = false :=
  colOverlap_false_of_edgesP edges_t10 edges_t11 area_sign_t10 area_sign_t11 (by decide)
theorem par_10_11 : pairOK t10 t11 = true :=
  HatP0.par_10_11
theorem colf_10_13 : colOverlapTile t10 t13 = false :=
  colOverlap_false_of_edgesP edges_t10 edges_t13 area_sign_t10 area_sign_t13 (by decide)
theorem par_10_13 : pairOK t10 t13 = true :=
  HatP0.par_10_13
theorem colf_10_14 : colOverlapTile t10 t14 = false :=
  colOverlap_false_of_edgesP edges_t10 edges_t14 area_sign_t10 area_sign_t14 (by decide)
theorem par_10_14 : pairOK t10 t14 = true :=
  HatP0.par_10_14
theorem colf_10_15 : colOverlapTile t10 t15 = false :=
  colOverlap_false_of_edgesP edges_t10 edges_t15 area_sign_t10 area_sign_t15 (by decide)
theorem par_10_15 : pairOK t10 t15 = true :=
  HatP0.par_10_15
theorem colf_10_22 : colOverlapTile t10 t22 = false :=
  colOverlap_false_of_edgesP edges_t10 edges_t22 area_sign_t10 area_sign_t22 (by decide)
theorem par_10_22 : pairOK t10 t22 = true :=
  HatP0.par_10_22
theorem colf_10_23 : colOverlapTile t10 t23 = false :=
  colOverlap_false_of_edgesP edges_t10 edges_t23 area_sign_t10 area_sign_t23 (by decide)
theorem par_10_23 : pairOK t10 t23 = true :=
  HatP0.par_10_23
theorem colf_11_13 : colOverlapTile t11 t13 = false :=
  colOverlap_false_of_edgesP edges_t11 edges_t13 area_sign_t11 area_sign_t13 (by decide)
theorem par_11_13 : pairOK t11 t13 = true :=
  HatP0.par_11_13
theorem colf_11_14 : colOverlapTile t11 t14 = false :=
  colOverlap_false_of_edgesP edges_t11 edges_t14 area_sign_t11 area_sign_t14 (by decide)
theorem par_11_14 : pairOK t11 t14 = true :=
  HatP0.par_11_14
theorem colf_12_14 : colOverlapTile t12 t14 = false :=
  colOverlap_false_of_edgesP edges_t12 edges_t14 area_sign_t12 area_sign_t14 (by decide)
theorem par_12_14 : pairOK t12 t14 = true :=
  HatP0.par_12_14
theorem colf_12_15 : colOverlapTile t12 t15 = false :=
  colOverlap_false_of_edgesP edges_t12 edges_t15 area_sign_t12 area_sign_t15 (by decide)
theorem par_12_15 : pairOK t12 t15 = true :=
  HatP0.par_12_15
theorem colf_12_16 : colOverlapTile t12 t16 = false :=
  colOverlap_false_of_edgesP edges_t12 edges_t16 area_sign_t12 area_sign_t16 (by decide)
theorem par_12_16 : pairOK t12 t16 = true :=
  HatP0.par_12_16
theorem colf_12_17 : colOverlapTile t12 t17 = false :=
  colOverlap_false_of_edgesP edges_t12 edges_t17 area_sign_t12 area_sign_t17 (by decide)
theorem par_12_17 : pairOK t12 t17 = true :=
  HatP0.par_12_17
theorem colf_12_54 : colOverlapTile t12 t54 = false :=
  colOverlap_false_of_edgesP edges_t12 edges_t54 area_sign_t12 area_sign_t54 (by decide)
theorem par_12_54 : pairOK t12 t54 = true :=
  HatP0.par_12_54
theorem colf_12_58 : colOverlapTile t12 t58 = false :=
  colOverlap_false_of_edgesP edges_t12 edges_t58 area_sign_t12 area_sign_t58 (by decide)
theorem par_12_58 : pairOK t12 t58 = true :=
  HatP0.par_12_58
theorem colf_12_61 : colOverlapTile t12 t61 = false :=
  colOverlap_false_of_edgesP edges_t12 edges_t61 area_sign_t12 area_sign_t61 (by decide)
theorem par_12_61 : pairOK t12 t61 = true :=
  HatP0.par_12_61
theorem colf_12_76 : colOverlapTile t12 t76 = false :=
  colOverlap_false_of_edgesP edges_t12 edges_t76 area_sign_t12 area_sign_t76 (by decide)
theorem par_12_76 : pairOK t12 t76 = true :=
  HatP0.par_12_76
theorem colf_13_14 : colOverlapTile t13 t14 = false :=
  colOverlap_false_of_edgesP edges_t13 edges_t14 area_sign_t13 area_sign_t14 (by decide)
theorem par_13_14 : pairOK t13 t14 = true :=
  HatP0.par_13_14
theorem colf_13_15 : colOverlapTile t13 t15 = false :=
  colOverlap_false_of_edgesP edges_t13 edges_t15 area_sign_t13 area_sign_t15 (by decide)
theorem par_13_15 : pairOK t13 t15 = true :=
  HatP0.par_13_15
theorem colf_13_22 : colOverlapTile t13 t22 = false :=
  colOverlap_false_of_edgesP edges_t13 edges_t22 area_sign_t13 area_sign_t22 (by decide)
theorem par_13_22 : pairOK t13 t22 = true :=
  HatP0.par_13_22
theorem colf_13_23 : colOverlapTile t13 t23 = false :=
  colOverlap_false_of_edgesP edges_t13 edges_t23 area_sign_t13 area_sign_t23 (by decide)
theorem par_13_23 : pairOK t13 t23 = true :=
  HatP0.par_13_23
theorem colf_13_75 : colOverlapTile t13 t75 = false :=
  colOverlap_false_of_edgesP edges_t13 edges_t75 area_sign_t13 area_sign_t75 (by decide)
theorem par_13_75 : pairOK t13 t75 = true :=
  HatP0.par_13_75
theorem colf_13_76 : colOverlapTile t13 t76 = false :=
  colOverlap_false_of_edgesP edges_t13 edges_t76 area_sign_t13 area_sign_t76 (by decide)
theorem par_13_76 : pairOK t13 t76 = true :=
  HatP0.par_13_76
theorem colf_14_15 : colOverlapTile t14 t15 = false :=
  colOverlap_false_of_edgesP edges_t14 edges_t15 area_sign_t14 area_sign_t15 (by decide)
theorem par_14_15 : pairOK t14 t15 = true :=
  HatP0.par_14_15
theorem colf_14_16 : colOverlapTile t14 t16 = false :=
  colOverlap_false_of_edgesP edges_t14 edges_t16 area_sign_t14 area_sign_t16 (by decide)
theorem par_14_16 : pairOK t14 t16 = true :=
  HatP0.par_14_16
theorem colf_14_17 : colOverlapTile t14 t17 = false :=
  colOverlap_false_of_edgesP edges_t14 edges_t17 area_sign_t14 area_sign_t17 (by decide)
theorem par_14_17 : pairOK t14 t17 = true :=
  HatP0.par_14_17
theorem colf_15_16 : colOverlapTile t15 t16 = false :=
  colOverlap_false_of_edgesP edges_t15 edges_t16 area_sign_t15 area_sign_t16 (by decide)
theorem par_15_16 : pairOK t15 t16 = true :=
  HatP0.par_15_16
theorem colf_15_17 : colOverlapTile t15 t17 = false :=
  colOverlap_false_of_edgesP edges_t15 edges_t17 area_sign_t15 area_sign_t17 (by decide)
theorem par_15_17 : pairOK t15 t17 = true :=
  HatP0.par_15_17
theorem colf_15_75 : colOverlapTile t15 t75 = false :=
  colOverlap_false_of_edgesP edges_t15 edges_t75 area_sign_t15 area_sign_t75 (by decide)
theorem par_15_75 : pairOK t15 t75 = true :=
  HatP0.par_15_75
theorem colf_15_76 : colOverlapTile t15 t76 = false :=
  colOverlap_false_of_edgesP edges_t15 edges_t76 area_sign_t15 area_sign_t76 (by decide)
theorem par_15_76 : pairOK t15 t76 = true :=
  HatP0.par_15_76
theorem colf_16_17 : colOverlapTile t16 t17 = false :=
  colOverlap_false_of_edgesP edges_t16 edges_t17 area_sign_t16 area_sign_t17 (by decide)
theorem par_16_17 : pairOK t16 t17 = true :=
  HatP0.par_16_17
theorem colf_16_58 : colOverlapTile t16 t58 = false :=
  colOverlap_false_of_edgesP edges_t16 edges_t58 area_sign_t16 area_sign_t58 (by decide)
theorem par_16_58 : pairOK t16 t58 = true :=
  HatP0.par_16_58
theorem colf_16_60 : colOverlapTile t16 t60 = false :=
  colOverlap_false_of_edgesP edges_t16 edges_t60 area_sign_t16 area_sign_t60 (by decide)
theorem par_16_60 : pairOK t16 t60 = true :=
  HatP0.par_16_60
theorem colf_16_61 : colOverlapTile t16 t61 = false :=
  colOverlap_false_of_edgesP edges_t16 edges_t61 area_sign_t16 area_sign_t61 (by decide)
theorem par_16_61 : pairOK t16 t61 = true :=
  HatP0.par_16_61
theorem colf_18_19 : colOverlapTile t18 t19 = false :=
  colOverlap_false_of_edgesP edges_t18 edges_t19 area_sign_t18 area_sign_t19 (by decide)
theorem par_18_19 : pairOK t18 t19 = true :=
  HatP0.par_18_19
theorem colf_19_72 : colOverlapTile t19 t72 = false :=
  colOverlap_false_of_edgesP edges_t19 edges_t72 area_sign_t19 area_sign_t72 (by decide)
theorem par_19_72 : pairOK t19 t72 = true :=
  HatP0.par_19_72
theorem colf_20_21 : colOverlapTile t20 t21 = false :=
  colOverlap_false_of_edgesP edges_t20 edges_t21 area_sign_t20 area_sign_t21 (by decide)
theorem par_20_21 : pairOK t20 t21 = true :=
  HatP0.par_20_21
theorem colf_22_23 : colOverlapTile t22 t23 = false :=
  colOverlap_false_of_edgesP edges_t22 edges_t23 area_sign_t22 area_sign_t23 (by decide)
theorem par_22_23 : pairOK t22 t23 = true :=
  HatP0.par_22_23
theorem colf_22_24 : colOverlapTile t22 t24 = false :=
  colOverlap_false_of_edgesP edges_t22 edges_t24 area_sign_t22 area_sign_t24 (by decide)
theorem par_22_24 : pairOK t22 t24 = true :=
  HatP0.par_22_24
theorem colf_22_25 : colOverlapTile t22 t25 = false :=
  colOverlap_false_of_edgesP edges_t22 edges_t25 area_sign_t22 area_sign_t25 (by decide)
theorem par_22_25 : pairOK t22 t25 = true :=
  HatP0.par_22_25
theorem colf_22_27 : colOverlapTile t22 t27 = false :=
  colOverlap_false_of_edgesP edges_t22 edges_t27 area_sign_t22 area_sign_t27 (by decide)
theorem par_22_27 : pairOK t22 t27 = true :=
  HatP0.par_22_27
theorem colf_22_48 : colOverlapTile t22 t48 = false :=
  colOverlap_false_of_edgesP edges_t22 edges_t48 area_sign_t22 area_sign_t48 (by decide)
theorem par_22_48 : pairOK t22 t48 = true :=
  HatP0.par_22_48
theorem colf_22_49 : colOverlapTile t22 t49 = false :=
  colOverlap_false_of_edgesP edges_t22 edges_t49 area_sign_t22 area_sign_t49 (by decide)
theorem par_22_49 : pairOK t22 t49 = true :=
  HatP0.par_22_49
theorem colf_22_75 : colOverlapTile t22 t75 = false :=
  colOverlap_false_of_edgesP edges_t22 edges_t75 area_sign_t22 area_sign_t75 (by decide)
theorem par_22_75 : pairOK t22 t75 = true :=
  HatP0.par_22_75
theorem colf_23_24 : colOverlapTile t23 t24 = false :=
  colOverlap_false_of_edgesP edges_t23 edges_t24 area_sign_t23 area_sign_t24 (by decide)
theorem par_23_24 : pairOK t23 t24 = true :=
  HatP0.par_23_24
theorem colf_23_25 : colOverlapTile t23 t25 = false :=
  colOverlap_false_of_edgesP edges_t23 edges_t25 area_sign_t23 area_sign_t25 (by decide)
theorem par_23_25 : pairOK t23 t25 = true :=
  HatP0.par_23_25
theorem colf_23_27 : colOverlapTile t23 t27 = false :=
  colOverlap_false_of_edgesP edges_t23 edges_t27 area_sign_t23 area_sign_t27 (by decide)
theorem par_23_27 : pairOK t23 t27 = true :=
  HatP0.par_23_27
theorem colf_24_26 : colOverlapTile t24 t26 = false :=
  colOverlap_false_of_edgesP edges_t24 edges_t26 area_sign_t24 area_sign_t26 (by decide)
theorem par_24_26 : pairOK t24 t26 = true :=
  HatP0.par_24_26
theorem colf_24_27 : colOverlapTile t24 t27 = false :=
  colOverlap_false_of_edgesP edges_t24 edges_t27 area_sign_t24 area_sign_t27 (by decide)
theorem par_24_27 : pairOK t24 t27 = true :=
  HatP0.par_24_27
theorem colf_24_74 : colOverlapTile t24 t74 = false :=
  colOverlap_false_of_edgesP edges_t24 edges_t74 area_sign_t24 area_sign_t74 (by decide)
theorem par_24_74 : pairOK t24 t74 = true :=
  HatP0.par_24_74
theorem colf_25_26 : colOverlapTile t25 t26 = false :=
  colOverlap_false_of_edgesP edges_t25 edges_t26 area_sign_t25 area_sign_t26 (by decide)
theorem par_25_26 : pairOK t25 t26 = true :=
  HatP0.par_25_26
theorem colf_25_27 : colOverlapTile t25 t27 = false :=
  colOverlap_false_of_edgesP edges_t25 edges_t27 area_sign_t25 area_sign_t27 (by decide)
theorem par_25_27 : pairOK t25 t27 = true :=
  HatP0.par_25_27
theorem colf_25_28 : colOverlapTile t25 t28 = false :=
  colOverlap_false_of_edgesP edges_t25 edges_t28 area_sign_t25 area_sign_t28 (by decide)
theorem par_25_28 : pairOK t25 t28 = true :=
  HatP0.par_25_28
theorem colf_25_31 : colOverlapTile t25 t31 = false :=
  colOverlap_false_of_edgesP edges_t25 edges_t31 area_sign_t25 area_sign_t31 (by decide)
theorem par_25_31 : pairOK t25 t31 = true :=
  HatP0.par_25_31
theorem colf_25_48 : colOverlapTile t25 t48 = false :=
  colOverlap_false_of_edgesP edges_t25 edges_t48 area_sign_t25 area_sign_t48 (by decide)
theorem par_25_48 : pairOK t25 t48 = true :=
  HatP0.par_25_48
theorem colf_25_49 : colOverlapTile t25 t49 = false :=
  colOverlap_false_of_edgesP edges_t25 edges_t49 area_sign_t25 area_sign_t49 (by decide)
theorem par_25_49 : pairOK t25 t49 = true :=
  HatP0.par_25_49
theorem colf_26_27 : colOverlapTile t26 t27 = false :=
  colOverlap_false_of_edgesP edges_t26 edges_t27 area_sign_t26 area_sign_t27 (by decide)
theorem par_26_27 : pairOK t26 t27 = true :=
  HatP0.par_26_27
theorem colf_26_28 : colOverlapTile t26 t28 = false :=
  colOverlap_false_of_edgesP edges_t26 edges_t28 area_sign_t26 area_sign_t28 (by decide)
theorem par_26_28 : pairOK t26 t28 = true :=
  HatP0.par_26_28
theorem colf_26_29 : colOverlapTile t26 t29 = false :=
  colOverlap_false_of_edgesP edges_t26 edges_t29 area_sign_t26 area_sign_t29 (by decide)
theorem par_26_29 : pairOK t26 t29 = true :=
  HatP0.par_26_29
theorem colf_26_30 : colOverlapTile t26 t30 = false :=
  colOverlap_false_of_edgesP edges_t26 edges_t30 area_sign_t26 area_sign_t30 (by decide)
theorem par_26_30 : pairOK t26 t30 = true :=
  HatP0.par_26_30
theorem colf_26_46 : colOverlapTile t26 t46 = false :=
  colOverlap_false_of_edgesP edges_t26 edges_t46 area_sign_t26 area_sign_t46 (by decide)
theorem par_26_46 : pairOK t26 t46 = true :=
  HatP0.par_26_46
theorem colf_26_47 : colOverlapTile t26 t47 = false :=
  colOverlap_false_of_edgesP edges_t26 edges_t47 area_sign_t26 area_sign_t47 (by decide)
theorem par_26_47 : pairOK t26 t47 = true :=
  HatP0.par_26_47
theorem colf_26_74 : colOverlapTile t26 t74 = false :=
  colOverlap_false_of_edgesP edges_t26 edges_t74 area_sign_t26 area_sign_t74 (by decide)
theorem par_26_74 : pairOK t26 t74 = true :=
  HatP0.par_26_74
theorem colf_27_28 : colOverlapTile t27 t28 = false :=
  colOverlap_false_of_edgesP edges_t27 edges_t28 area_sign_t27 area_sign_t28 (by decide)
theorem par_27_28 : pairOK t27 t28 = true :=
  HatP0.par_27_28
theorem colf_27_74 : colOverlapTile t27 t74 = false :=
  colOverlap_false_of_edgesP edges_t27 edges_t74 area_sign_t27 area_sign_t74 (by decide)
theorem par_27_74 : pairOK t27 t74 = true :=
  HatP0.par_27_74
theorem colf_28_29 : colOverlapTile t28 t29 = false :=
  colOverlap_false_of_edgesP edges_t28 edges_t29 area_sign_t28 area_sign_t29 (by decide)
theorem par_28_29 : pairOK t28 t29 = true :=
  HatP0.par_28_29
theorem colf_28_31 : colOverlapTile t28 t31 = false :=
  colOverlap_false_of_edgesP edges_t28 edges_t31 area_sign_t28 area_sign_t31 (by decide)
theorem par_28_31 : pairOK t28 t31 = true :=
  HatP0.par_28_31
theorem colf_28_33 : colOverlapTile t28 t33 = false :=
  colOverlap_false_of_edgesP edges_t28 edges_t33 area_sign_t28 area_sign_t33 (by decide)
theorem par_28_33 : pairOK t28 t33 = true :=
  HatP0.par_28_33
theorem colf_28_48 : colOverlapTile t28 t48 = false :=
  colOverlap_false_of_edgesP edges_t28 edges_t48 area_sign_t28 area_sign_t48 (by decide)
theorem par_28_48 : pairOK t28 t48 = true :=
  HatP0.par_28_48
theorem colf_28_49 : colOverlapTile t28 t49 = false :=
  colOverlap_false_of_edgesP edges_t28 edges_t49 area_sign_t28 area_sign_t49 (by decide)
theorem par_28_49 : pairOK t28 t49 = true :=
  HatP0.par_28_49
theorem colf_29_30 : colOverlapTile t29 t30 = false :=
  colOverlap_false_of_edgesP edges_t29 edges_t30 area_sign_t29 area_sign_t30 (by decide)
theorem par_29_30 : pairOK t29 t30 = true :=
  HatP0.par_29_30
theorem colf_29_31 : colOverlapTile t29 t31 = false :=
  colOverlap_false_of_edgesP edges_t29 edges_t31 area_sign_t29 area_sign_t31 (by decide)
theorem par_29_31 : pairOK t29 t31 = true :=
  HatP0.par_29_31
theorem colf_29_33 : colOverlapTile t29 t33 = false :=
  colOverlap_false_of_edgesP edges_t29 edges_t33 area_sign_t29 area_sign_t33 (by decide)
theorem par_29_33 : pairOK t29 t33 = true :=
  HatP0.par_29_33
theorem colf_29_43 : colOverlapTile t29 t43 = false :=
  colOverlap_false_of_edgesP edges_t29 edges_t43 area_sign_t29 area_sign_t43 (by decide)
theorem par_29_43 : pairOK t29 t43 = true :=
  HatP0.par_29_43
theorem colf_29_46 : colOverlapTile t29 t46 = false :=
  colOverlap_false_of_edgesP edges_t29 edges_t46 area_sign_t29 area_sign_t46 (by decide)
theorem par_29_46 : pairOK t29 t46 = true :=
  HatP0.par_29_46
theorem colf_30_32 : colOverlapTile t30 t32 = false :=
  colOverlap_false_of_edgesP edges_t30 edges_t32 area_sign_t30 area_sign_t32 (by decide)
theorem par_30_32 : pairOK t30 t32 = true :=
  HatP0.par_30_32
theorem colf_30_33 : colOverlapTile t30 t33 = false :=
  colOverlap_false_of_edgesP edges_t30 edges_t33 area_sign_t30 area_sign_t33 (by decide)
theorem par_30_33 : pairOK t30 t33 = true :=
  HatP0.par_30_33
theorem colf_30_34 : colOverlapTile t30 t34 = false :=
  colOverlap_false_of_edgesP edges_t30 edges_t34 area_sign_t30 area_sign_t34 (by decide)
theorem par_30_34 : pairOK t30 t34 = true :=
  HatP0.par_30_34
theorem colf_30_35 : colOverlapTile t30 t35 = false :=
  colOverlap_false_of_edgesP edges_t30 edges_t35 area_sign_t30 area_sign_t35 (by decide)
theorem par_30_35 : pairOK t30 t35 = true :=
  HatP0.par_30_35
theorem colf_30_43 : colOverlapTile t30 t43 = false :=
  colOverlap_false_of_edgesP edges_t30 edges_t43 area_sign_t30 area_sign_t43 (by decide)
theorem par_30_43 : pairOK t30 t43 = true :=
  HatP0.par_30_43
theorem colf_30_46 : colOverlapTile t30 t46 = false :=
  colOverlap_false_of_edgesP edges_t30 edges_t46 area_sign_t30 area_sign_t46 (by decide)
theorem par_30_46 : pairOK t30 t46 = true :=
  HatP0.par_30_46
theorem colf_31_32 : colOverlapTile t31 t32 = false :=
  colOverlap_false_of_edgesP edges_t31 edges_t32 area_sign_t31 area_sign_t32 (by decide)
theorem par_31_32 : pairOK t31 t32 = true :=
  HatP0.par_31_32
theorem colf_31_33 : colOverlapTile t31 t33 = false :=
  colOverlap_false_of_edgesP edges_t31 edges_t33 area_sign_t31 area_sign_t33 (by decide)
theorem par_31_33 : pairOK t31 t33 = true :=
  HatP0.par_31_33
theorem colf_31_49 : colOverlapTile t31 t49 = false :=
  colOverlap_false_of_edgesP edges_t31 edges_t49 area_sign_t31 area_sign_t49 (by decide)
theorem par_31_49 : pairOK t31 t49 = true :=
  HatP0.par_31_49
theorem colf_31_50 : colOverlapTile t31 t50 = false :=
  colOverlap_false_of_edgesP edges_t31 edges_t50 area_sign_t31 area_sign_t50 (by decide)
theorem par_31_50 : pairOK t31 t50 = true :=
  HatP0.par_31_50
theorem colf_32_33 : colOverlapTile t32 t33 = false :=
  colOverlap_false_of_edgesP edges_t32 edges_t33 area_sign_t32 area_sign_t33 (by decide)
theorem par_32_33 : pairOK t32 t33 = true :=
  HatP0.par_32_33
theorem colf_32_34 : colOverlapTile t32 t34 = false :=
  colOverlap_false_of_edgesP edges_t32 edges_t34 area_sign_t32 area_sign_t34 (by decide)
theorem par_32_34 : pairOK t32 t34 = true :=
  HatP0.par_32_34
theorem colf_32_35 : colOverlapTile t32 t35 = false :=
  colOverlap_false_of_edgesP edges_t32 edges_t35 area_sign_t32 area_sign_t35 (by decide)
theorem par_32_35 : pairOK t32 t35 = true :=
  HatP0.par_32_35
theorem colf_33_34 : colOverlapTile t33 t34 = false :=
  colOverlap_false_of_edgesP edges_t33 edges_t34 area_sign_t33 area_sign_t34 (by decide)
theorem par_33_34 : pairOK t33 t34 = true :=
  HatP0.par_33_34
theorem colf_33_35 : colOverlapTile t33 t35 = false :=
  colOverlap_false_of_edgesP edges_t33 edges_t35 area_sign_t33 area_sign_t35 (by decide)
theorem par_33_35 : pairOK t33 t35 = true :=
  HatP0.par_33_35
theorem colf_34_35 : colOverlapTile t34 t35 = false :=
  colOverlap_false_of_edgesP edges_t34 edges_t35 area_sign_t34 area_sign_t35 (by decide)
theorem par_34_35 : pairOK t34 t35 = true :=
  HatP0.par_34_35
theorem colf_34_37 : colOverlapTile t34 t37 = false :=
  colOverlap_false_of_edgesP edges_t34 edges_t37 area_sign_t34 area_sign_t37 (by decide)
theorem par_34_37 : pairOK t34 t37 = true :=
  HatP0.par_34_37
theorem colf_34_38 : colOverlapTile t34 t38 = false :=
  colOverlap_false_of_edgesP edges_t34 edges_t38 area_sign_t34 area_sign_t38 (by decide)
theorem par_34_38 : pairOK t34 t38 = true :=
  HatP0.par_34_38
theorem colf_34_42 : colOverlapTile t34 t42 = false :=
  colOverlap_false_of_edgesP edges_t34 edges_t42 area_sign_t34 area_sign_t42 (by decide)
theorem par_34_42 : pairOK t34 t42 = true :=
  HatP0.par_34_42
theorem colf_34_43 : colOverlapTile t34 t43 = false :=
  colOverlap_false_of_edgesP edges_t34 edges_t43 area_sign_t34 area_sign_t43 (by decide)
theorem par_34_43 : pairOK t34 t43 = true :=
  HatP0.par_34_43
theorem colf_34_46 : colOverlapTile t34 t46 = false :=
  colOverlap_false_of_edgesP edges_t34 edges_t46 area_sign_t34 area_sign_t46 (by decide)
theorem par_34_46 : pairOK t34 t46 = true :=
  HatP0.par_34_46
theorem colf_35_38 : colOverlapTile t35 t38 = false :=
  colOverlap_false_of_edgesP edges_t35 edges_t38 area_sign_t35 area_sign_t38 (by decide)
theorem par_35_38 : pairOK t35 t38 = true :=
  HatP0.par_35_38
theorem colf_35_39 : colOverlapTile t35 t39 = false :=
  colOverlap_false_of_edgesP edges_t35 edges_t39 area_sign_t35 area_sign_t39 (by decide)
theorem par_35_39 : pairOK t35 t39 = true :=
  HatP0.par_35_39
theorem colf_36_37 : colOverlapTile t36 t37 = false :=
  colOverlap_false_of_edgesP edges_t36 edges_t37 area_sign_t36 area_sign_t37 (by decide)
theorem par_36_37 : pairOK t36 t37 = true :=
  HatP0.par_36_37
theorem colf_36_38 : colOverlapTile t36 t38 = false :=
  colOverlap_false_of_edgesP edges_t36 edges_t38 area_sign_t36 area_sign_t38 (by decide)
theorem par_36_38 : pairOK t36 t38 = true :=
  HatP0.par_36_38
theorem colf_36_39 : colOverlapTile t36 t39 = false :=
  colOverlap_false_of_edgesP edges_t36 edges_t39 area_sign_t36 area_sign_t39 (by decide)
theorem par_36_39 : pairOK t36 t39 = true :=
  HatP0.par_36_39
theorem colf_36_41 : colOverlapTile t36 t41 = false :=
  colOverlap_false_of_edgesP edges_t36 edges_t41 area_sign_t36 area_sign_t41 (by decide)
theorem par_36_41 : pairOK t36 t41 = true :=
  HatP0.par_36_41
theorem colf_37_38 : colOverlapTile t37 t38 = false :=
  colOverlap_false_of_edgesP edges_t37 edges_t38 area_sign_t37 area_sign_t38 (by decide)
theorem par_37_38 : pairOK t37 t38 = true :=
  HatP0.par_37_38
theorem colf_37_39 : colOverlapTile t37 t39 = false :=
  colOverlap_false_of_edgesP edges_t37 edges_t39 area_sign_t37 area_sign_t39 (by decide)
theorem par_37_39 : pairOK t37 t39 = true :=
  HatP0.par_37_39
theorem colf_37_40 : colOverlapTile t37 t40 = false :=
  colOverlap_false_of_edgesP edges_t37 edges_t40 area_sign_t37 area_sign_t40 (by decide)
theorem par_37_40 : pairOK t37 t40 = true :=
  HatP0.par_37_40
theorem colf_37_41 : colOverlapTile t37 t41 = false :=
  colOverlap_false_of_edgesP edges_t37 edges_t41 area_sign_t37 area_sign_t41 (by decide)
theorem par_37_41 : pairOK t37 t41 = true :=
  HatP0.par_37_41
theorem colf_37_42 : colOverlapTile t37 t42 = false :=
  colOverlap_false_of_edgesP edges_t37 edges_t42 area_sign_t37 area_sign_t42 (by decide)
theorem par_37_42 : pairOK t37 t42 = true :=
  HatP0.par_37_42
theorem colf_38_39 : colOverlapTile t38 t39 = false :=
  colOverlap_false_of_edgesP edges_t38 edges_t39 area_sign_t38 area_sign_t39 (by decide)
theorem par_38_39 : pairOK t38 t39 = true :=
  HatP0.par_38_39
theorem colf_38_41 : colOverlapTile t38 t41 = false :=
  colOverlap_false_of_edgesP edges_t38 edges_t41 area_sign_t38 area_sign_t41 (by decide)
theorem par_38_41 : pairOK t38 t41 = true :=
  HatP0.par_38_41
theorem colf_39_40 : colOverlapTile t39 t40 = false :=
  colOverlap_false_of_edgesP edges_t39 edges_t40 area_sign_t39 area_sign_t40 (by decide)
theorem par_39_40 : pairOK t39 t40 = true :=
  HatP0.par_39_40
theorem colf_39_41 : colOverlapTile t39 t41 = false :=
  colOverlap_false_of_edgesP edges_t39 edges_t41 area_sign_t39 area_sign_t41 (by decide)
theorem par_39_41 : pairOK t39 t41 = true :=
  HatP0.par_39_41
theorem colf_39_42 : colOverlapTile t39 t42 = false :=
  colOverlap_false_of_edgesP edges_t39 edges_t42 area_sign_t39 area_sign_t42 (by decide)
theorem par_39_42 : pairOK t39 t42 = true :=
  HatP0.par_39_42
theorem colf_40_41 : colOverlapTile t40 t41 = false :=
  colOverlap_false_of_edgesP edges_t40 edges_t41 area_sign_t40 area_sign_t41 (by decide)
theorem par_40_41 : pairOK t40 t41 = true :=
  HatP0.par_40_41
theorem colf_40_42 : colOverlapTile t40 t42 = false :=
  colOverlap_false_of_edgesP edges_t40 edges_t42 area_sign_t40 area_sign_t42 (by decide)
theorem par_40_42 : pairOK t40 t42 = true :=
  HatP0.par_40_42
theorem colf_42_43 : colOverlapTile t42 t43 = false :=
  colOverlap_false_of_edgesP edges_t42 edges_t43 area_sign_t42 area_sign_t43 (by decide)
theorem par_42_43 : pairOK t42 t43 = true :=
  HatP0.par_42_43
theorem colf_42_44 : colOverlapTile t42 t44 = false :=
  colOverlap_false_of_edgesP edges_t42 edges_t44 area_sign_t42 area_sign_t44 (by decide)
theorem par_42_44 : pairOK t42 t44 = true :=
  HatP0.par_42_44
theorem colf_43_44 : colOverlapTile t43 t44 = false :=
  colOverlap_false_of_edgesP edges_t43 edges_t44 area_sign_t43 area_sign_t44 (by decide)
theorem par_43_44 : pairOK t43 t44 = true :=
  HatP0.par_43_44
theorem colf_43_46 : colOverlapTile t43 t46 = false :=
  colOverlap_false_of_edgesP edges_t43 edges_t46 area_sign_t43 area_sign_t46 (by decide)
theorem par_43_46 : pairOK t43 t46 = true :=
  HatP0.par_43_46
theorem colf_43_47 : colOverlapTile t43 t47 = false :=
  colOverlap_false_of_edgesP edges_t43 edges_t47 area_sign_t43 area_sign_t47 (by decide)
theorem par_43_47 : pairOK t43 t47 = true :=
  HatP0.par_43_47
theorem colf_44_45 : colOverlapTile t44 t45 = false :=
  colOverlap_false_of_edgesP edges_t44 edges_t45 area_sign_t44 area_sign_t45 (by decide)
theorem par_44_45 : pairOK t44 t45 = true :=
  HatP0.par_44_45
theorem colf_44_46 : colOverlapTile t44 t46 = false :=
  colOverlap_false_of_edgesP edges_t44 edges_t46 area_sign_t44 area_sign_t46 (by decide)
theorem par_44_46 : pairOK t44 t46 = true :=
  HatP0.par_44_46
theorem colf_44_47 : colOverlapTile t44 t47 = false :=
  colOverlap_false_of_edgesP edges_t44 edges_t47 area_sign_t44 area_sign_t47 (by decide)
theorem par_44_47 : pairOK t44 t47 = true :=
  HatP0.par_44_47
theorem colf_44_73 : colOverlapTile t44 t73 = false :=
  colOverlap_false_of_edgesP edges_t44 edges_t73 area_sign_t44 area_sign_t73 (by decide)
theorem par_44_73 : pairOK t44 t73 = true :=
  HatP0.par_44_73
theorem colf_45_46 : colOverlapTile t45 t46 = false :=
  colOverlap_false_of_edgesP edges_t45 edges_t46 area_sign_t45 area_sign_t46 (by decide)
theorem par_45_46 : pairOK t45 t46 = true :=
  HatP0.par_45_46
theorem colf_45_47 : colOverlapTile t45 t47 = false :=
  colOverlap_false_of_edgesP edges_t45 edges_t47 area_sign_t45 area_sign_t47 (by decide)
theorem par_45_47 : pairOK t45 t47 = true :=
  HatP0.par_45_47
theorem colf_45_72 : colOverlapTile t45 t72 = false :=
  colOverlap_false_of_edgesP edges_t45 edges_t72 area_sign_t45 area_sign_t72 (by decide)
theorem par_45_72 : pairOK t45 t72 = true :=
  HatP0.par_45_72
theorem colf_45_73 : colOverlapTile t45 t73 = false :=
  colOverlap_false_of_edgesP edges_t45 edges_t73 area_sign_t45 area_sign_t73 (by decide)
theorem par_45_73 : pairOK t45 t73 = true :=
  HatP0.par_45_73
theorem colf_45_74 : colOverlapTile t45 t74 = false :=
  colOverlap_false_of_edgesP edges_t45 edges_t74 area_sign_t45 area_sign_t74 (by decide)
theorem par_45_74 : pairOK t45 t74 = true :=
  HatP0.par_45_74
theorem colf_46_47 : colOverlapTile t46 t47 = false :=
  colOverlap_false_of_edgesP edges_t46 edges_t47 area_sign_t46 area_sign_t47 (by decide)
theorem par_46_47 : pairOK t46 t47 = true :=
  HatP0.par_46_47
theorem colf_46_73 : colOverlapTile t46 t73 = false :=
  colOverlap_false_of_edgesP edges_t46 edges_t73 area_sign_t46 area_sign_t73 (by decide)
theorem par_46_73 : pairOK t46 t73 = true :=
  HatP0.par_46_73
theorem colf_46_74 : colOverlapTile t46 t74 = false :=
  colOverlap_false_of_edgesP edges_t46 edges_t74 area_sign_t46 area_sign_t74 (by decide)
theorem par_46_74 : pairOK t46 t74 = true :=
  HatP0.par_46_74
theorem colf_47_72 : colOverlapTile t47 t72 = false :=
  colOverlap_false_of_edgesP edges_t47 edges_t72 area_sign_t47 area_sign_t72 (by decide)
theorem par_47_72 : pairOK t47 t72 = true :=
  HatP0.par_47_72
theorem colf_47_73 : colOverlapTile t47 t73 = false :=
  colOverlap_false_of_edgesP edges_t47 edges_t73 area_sign_t47 area_sign_t73 (by decide)
theorem par_47_73 : pairOK t47 t73 = true :=
  HatP0.par_47_73
theorem colf_48_49 : colOverlapTile t48 t49 = false :=
  colOverlap_false_of_edgesP edges_t48 edges_t49 area_sign_t48 area_sign_t49 (by decide)
theorem par_48_49 : pairOK t48 t49 = true :=
  HatP0.par_48_49
theorem colf_48_51 : colOverlapTile t48 t51 = false :=
  colOverlap_false_of_edgesP edges_t48 edges_t51 area_sign_t48 area_sign_t51 (by decide)
theorem par_48_51 : pairOK t48 t51 = true :=
  HatP0.par_48_51
theorem colf_48_53 : colOverlapTile t48 t53 = false :=
  colOverlap_false_of_edgesP edges_t48 edges_t53 area_sign_t48 area_sign_t53 (by decide)
theorem par_48_53 : pairOK t48 t53 = true :=
  HatP0.par_48_53
theorem colf_48_75 : colOverlapTile t48 t75 = false :=
  colOverlap_false_of_edgesP edges_t48 edges_t75 area_sign_t48 area_sign_t75 (by decide)
theorem par_48_75 : pairOK t48 t75 = true :=
  HatP0.par_48_75
theorem colf_49_50 : colOverlapTile t49 t50 = false :=
  colOverlap_false_of_edgesP edges_t49 edges_t50 area_sign_t49 area_sign_t50 (by decide)
theorem par_49_50 : pairOK t49 t50 = true :=
  HatP0.par_49_50
theorem colf_49_51 : colOverlapTile t49 t51 = false :=
  colOverlap_false_of_edgesP edges_t49 edges_t51 area_sign_t49 area_sign_t51 (by decide)
theorem par_49_51 : pairOK t49 t51 = true :=
  HatP0.par_49_51
theorem colf_49_52 : colOverlapTile t49 t52 = false :=
  colOverlap_false_of_edgesP edges_t49 edges_t52 area_sign_t49 area_sign_t52 (by decide)
theorem par_49_52 : pairOK t49 t52 = true :=
  HatP0.par_49_52
theorem colf_49_53 : colOverlapTile t49 t53 = false :=
  colOverlap_false_of_edgesP edges_t49 edges_t53 area_sign_t49 area_sign_t53 (by decide)
theorem par_49_53 : pairOK t49 t53 = true :=
  HatP0.par_49_53
theorem colf_50_51 : colOverlapTile t50 t51 = false :=
  colOverlap_false_of_edgesP edges_t50 edges_t51 area_sign_t50 area_sign_t51 (by decide)
theorem par_50_51 : pairOK t50 t51 = true :=
  HatP0.par_50_51
theorem colf_50_52 : colOverlapTile t50 t52 = false :=
  colOverlap_false_of_edgesP edges_t50 edges_t52 area_sign_t50 area_sign_t52 (by decide)
theorem par_50_52 : pairOK t50 t52 = true :=
  HatP0.par_50_52
theorem colf_50_53 : colOverlapTile t50 t53 = false :=
  colOverlap_false_of_edgesP edges_t50 edges_t53 area_sign_t50 area_sign_t53 (by decide)
theorem par_50_53 : pairOK t50 t53 = true :=
  HatP0.par_50_53
theorem colf_51_52 : colOverlapTile t51 t52 = false :=
  colOverlap_false_of_edgesP edges_t51 edges_t52 area_sign_t51 area_sign_t52 (by decide)
theorem par_51_52 : pairOK t51 t52 = true :=
  HatP0.par_51_52
theorem colf_51_53 : colOverlapTile t51 t53 = false :=
  colOverlap_false_of_edgesP edges_t51 edges_t53 area_sign_t51 area_sign_t53 (by decide)
theorem par_51_53 : pairOK t51 t53 = true :=
  HatP0.par_51_53
theorem colf_51_54 : colOverlapTile t51 t54 = false :=
  colOverlap_false_of_edgesP edges_t51 edges_t54 area_sign_t51 area_sign_t54 (by decide)
theorem par_51_54 : pairOK t51 t54 = true :=
  HatP0.par_51_54
theorem colf_51_75 : colOverlapTile t51 t75 = false :=
  colOverlap_false_of_edgesP edges_t51 edges_t75 area_sign_t51 area_sign_t75 (by decide)
theorem par_51_75 : pairOK t51 t75 = true :=
  HatP0.par_51_75
theorem colf_52_53 : colOverlapTile t52 t53 = false :=
  colOverlap_false_of_edgesP edges_t52 edges_t53 area_sign_t52 area_sign_t53 (by decide)
theorem par_52_53 : pairOK t52 t53 = true :=
  HatP0.par_52_53
theorem colf_52_54 : colOverlapTile t52 t54 = false :=
  colOverlap_false_of_edgesP edges_t52 edges_t54 area_sign_t52 area_sign_t54 (by decide)
theorem par_52_54 : pairOK t52 t54 = true :=
  HatP0.par_52_54
theorem colf_52_55 : colOverlapTile t52 t55 = false :=
  colOverlap_false_of_edgesP edges_t52 edges_t55 area_sign_t52 area_sign_t55 (by decide)
theorem par_52_55 : pairOK t52 t55 = true :=
  HatP0.par_52_55
theorem colf_53_55 : colOverlapTile t53 t55 = false :=
  colOverlap_false_of_edgesP edges_t53 edges_t55 area_sign_t53 area_sign_t55 (by decide)
theorem par_53_55 : pairOK t53 t55 = true :=
  HatP0.par_53_55
theorem colf_53_75 : colOverlapTile t53 t75 = false :=
  colOverlap_false_of_edgesP edges_t53 edges_t75 area_sign_t53 area_sign_t75 (by decide)
theorem par_53_75 : pairOK t53 t75 = true :=
  HatP0.par_53_75
theorem colf_54_55 : colOverlapTile t54 t55 = false :=
  colOverlap_false_of_edgesP edges_t54 edges_t55 area_sign_t54 area_sign_t55 (by decide)
theorem par_54_55 : pairOK t54 t55 = true :=
  HatP0.par_54_55
theorem colf_54_58 : colOverlapTile t54 t58 = false :=
  colOverlap_false_of_edgesP edges_t54 edges_t58 area_sign_t54 area_sign_t58 (by decide)
theorem par_54_58 : pairOK t54 t58 = true :=
  HatP0.par_54_58
theorem colf_54_59 : colOverlapTile t54 t59 = false :=
  colOverlap_false_of_edgesP edges_t54 edges_t59 area_sign_t54 area_sign_t59 (by decide)
theorem par_54_59 : pairOK t54 t59 = true :=
  HatP0.par_54_59
theorem colf_54_75 : colOverlapTile t54 t75 = false :=
  colOverlap_false_of_edgesP edges_t54 edges_t75 area_sign_t54 area_sign_t75 (by decide)
theorem par_54_75 : pairOK t54 t75 = true :=
  HatP0.par_54_75
theorem colf_54_76 : colOverlapTile t54 t76 = false :=
  colOverlap_false_of_edgesP edges_t54 edges_t76 area_sign_t54 area_sign_t76 (by decide)
theorem par_54_76 : pairOK t54 t76 = true :=
  HatP0.par_54_76
theorem colf_55_57 : colOverlapTile t55 t57 = false :=
  colOverlap_false_of_edgesP edges_t55 edges_t57 area_sign_t55 area_sign_t57 (by decide)
theorem par_55_57 : pairOK t55 t57 = true :=
  pairOK_of_edgesP bbox_t55 bbox_t57 edges_t55 edges_t57 (by decide)
theorem colf_55_58 : colOverlapTile t55 t58 = false :=
  colOverlap_false_of_edgesP edges_t55 edges_t58 area_sign_t55 area_sign_t58 (by decide)
theorem par_55_58 : pairOK t55 t58 = true :=
  HatP0.par_55_58
theorem colf_55_59 : colOverlapTile t55 t59 = false :=
  colOverlap_false_of_edgesP edges_t55 edges_t59 area_sign_t55 area_sign_t59 (by decide)
theorem par_55_59 : pairOK t55 t59 = true :=
  HatP0.par_55_59
theorem colf_56_58 : colOverlapTile t56 t58 = false :=
  colOverlap_false_of_edgesP edges_t56 edges_t58 area_sign_t56 area_sign_t58 (by decide)
theorem par_56_58 : pairOK t56 t58 = true :=
  HatP0.par_56_58
theorem colf_56_59 : colOverlapTile t56 t59 = false :=
  colOverlap_false_of_edgesP edges_t56 edges_t59 area_sign_t56 area_sign_t59 (by decide)
theorem par_56_59 : pairOK t56 t59 = true :=
  HatP0.par_56_59
theorem colf_56_60 : colOverlapTile t56 t60 = false :=
  colOverlap_false_of_edgesP edges_t56 edges_t60 area_sign_t56 area_sign_t60 (by decide)
theorem par_56_60 : pairOK t56 t60 = true :=
  HatP0.par_56_60
theorem colf_56_61 : colOverlapTile t56 t61 = false :=
  colOverlap_false_of_edgesP edges_t56 edges_t61 area_sign_t56 area_sign_t61 (by decide)
theorem par_56_61 : pairOK t56 t61 = true :=
  HatP0.par_56_61
theorem colf_56_63 : colOverlapTile t56 t63 = false :=
  colOverlap_false_of_edgesP edges_t56 edges_t63 area_sign_t56 area_sign_t63 (by decide)
theorem par_56_63 : pairOK t56 t63 = true :=
  HatP0.par_56_63
theorem colf_57_59 : colOverlapTile t57 t59 = false :=
  colOverlap_false_of_edgesP edges_t57 edges_t59 area_sign_t57 area_sign_t59 (by decide)
theorem par_57_59 : pairOK t57 t59 = true :=
  pairOK_of_edgesP bbox_t57 bbox_t59 edges_t57 edges_t59 (by decide)
theorem colf_57_62 : colOverlapTile t57 t62 = false :=
  colOverlap_false_of_edgesP edges_t57 edges_t62 area_sign_t57 area_sign_t62 (by decide)
theorem par_57_62 : pairOK t57 t62 = true :=
  pairOK_of_edgesP bbox_t57 bbox_t62 edges_t57 edges_t62 (by decide)
theorem colf_57_65 : colOverlapTile t57 t65 = false :=
  colOverlap_false_of_edgesP edges_t57 edges_t65 area_sign_t57 area_sign_t65 (by decide)
theorem par_57_65 : pairOK t57 t65 = true :=
  pairOK_of_edgesP bbox_t57 bbox_t65 edges_t57 edges_t65 (by decide)
theorem colf_58_59 : colOverlapTile t58 t59 = false :=
  colOverlap_false_of_edgesP edges_t58 edges_t59 area_sign_t58 area_sign_t59 (by decide)
theorem par_58_59 : pairOK t58 t59 = true :=
  HatP0.par_58_59
theorem colf_58_61 : colOverlapTile t58 t61 = false :=
  colOverlap_false_of_edgesP edges_t58 edges_t61 area_sign_t58 area_sign_t61 (by decide)
theorem par_58_61 : pairOK t58 t61 = true :=
  HatP0.par_58_61
theorem colf_58_63 : colOverlapTile t58 t63 = false :=
  colOverlap_false_of_edgesP edges_t58 edges_t63 area_sign_t58 area_sign_t63 (by decide)
theorem par_58_63 : pairOK t58 t63 = true :=
  HatP0.par_58_63
theorem colf_58_76 : colOverlapTile t58 t76 = false :=
  colOverlap_false_of_edgesP edges_t58 edges_t76 area_sign_t58 area_sign_t76 (by decide)
theorem par_58_76 : pairOK t58 t76 = true :=
  HatP0.par_58_76
theorem colf_59_61 : colOverlapTile t59 t61 = false :=
  colOverlap_false_of_edgesP edges_t59 edges_t61 area_sign_t59 area_sign_t61 (by decide)
theorem par_59_61 : pairOK t59 t61 = true :=
  HatP0.par_59_61
theorem colf_59_62 : colOverlapTile t59 t62 = false :=
  colOverlap_false_of_edgesP edges_t59 edges_t62 area_sign_t59 area_sign_t62 (by decide)
theorem par_59_62 : pairOK t59 t62 = true :=
  HatP0.par_59_62
theorem colf_59_63 : colOverlapTile t59 t63 = false :=
  colOverlap_false_of_edgesP edges_t59 edges_t63 area_sign_t59 area_sign_t63 (by decide)
theorem par_59_63 : pairOK t59 t63 = true :=
  HatP0.par_59_63
theorem colf_60_61 : colOverlapTile t60 t61 = false :=
  colOverlap_false_of_edgesP edges_t60 edges_t61 area_sign_t60 area_sign_t61 (by decide)
theorem par_60_61 : pairOK t60 t61 = true :=
  HatP0.par_60_61
theorem colf_61_76 : colOverlapTile t61 t76 = false :=
  colOverlap_false_of_edgesP edges_t61 edges_t76 area_sign_t61 area_sign_t76 (by decide)
theorem par_61_76 : pairOK t61 t76 = true :=
  HatP0.par_61_76
theorem colf_62_63 : colOverlapTile t62 t63 = false :=
  colOverlap_false_of_edgesP edges_t62 edges_t63 area_sign_t62 area_sign_t63 (by decide)
theorem par_62_63 : pairOK t62 t63 = true :=
  HatP0.par_62_63
theorem colf_62_65 : colOverlapTile t62 t65 = false :=
  colOverlap_false_of_edgesP edges_t62 edges_t65 area_sign_t62 area_sign_t65 (by decide)
theorem par_62_65 : pairOK t62 t65 = true :=
  HatP0.par_62_65
theorem colf_62_66 : colOverlapTile t62 t66 = false :=
  colOverlap_false_of_edgesP edges_t62 edges_t66 area_sign_t62 area_sign_t66 (by decide)
theorem par_62_66 : pairOK t62 t66 = true :=
  HatP0.par_62_66
theorem colf_62_67 : colOverlapTile t62 t67 = false :=
  colOverlap_false_of_edgesP edges_t62 edges_t67 area_sign_t62 area_sign_t67 (by decide)
theorem par_62_67 : pairOK t62 t67 = true :=
  HatP0.par_62_67
theorem colf_63_65 : colOverlapTile t63 t65 = false :=
  colOverlap_false_of_edgesP edges_t63 edges_t65 area_sign_t63 area_sign_t65 (by decide)
theorem par_63_65 : pairOK t63 t65 = true :=
  HatP0.par_63_65
theorem colf_63_66 : colOverlapTile t63 t66 = false :=
  colOverlap_false_of_edgesP edges_t63 edges_t66 area_sign_t63 area_sign_t66 (by decide)
theorem par_63_66 : pairOK t63 t66 = true :=
  HatP0.par_63_66
theorem colf_64_66 : colOverlapTile t64 t66 = false :=
  colOverlap_false_of_edgesP edges_t64 edges_t66 area_sign_t64 area_sign_t66 (by decide)
theorem par_64_66 : pairOK t64 t66 = true :=
  HatP0.par_64_66
theorem colf_64_67 : colOverlapTile t64 t67 = false :=
  colOverlap_false_of_edgesP edges_t64 edges_t67 area_sign_t64 area_sign_t67 (by decide)
theorem par_64_67 : pairOK t64 t67 = true :=
  HatP0.par_64_67
theorem colf_64_68 : colOverlapTile t64 t68 = false :=
  colOverlap_false_of_edgesP edges_t64 edges_t68 area_sign_t64 area_sign_t68 (by decide)
theorem par_64_68 : pairOK t64 t68 = true :=
  HatP0.par_64_68
theorem colf_64_69 : colOverlapTile t64 t69 = false :=
  colOverlap_false_of_edgesP edges_t64 edges_t69 area_sign_t64 area_sign_t69 (by decide)
theorem par_64_69 : pairOK t64 t69 = true :=
  HatP0.par_64_69
theorem colf_64_71 : colOverlapTile t64 t71 = false :=
  colOverlap_false_of_edgesP edges_t64 edges_t71 area_sign_t64 area_sign_t71 (by decide)
theorem par_64_71 : pairOK t64 t71 = true :=
  HatP0.par_64_71
theorem colf_65_66 : colOverlapTile t65 t66 = false :=
  colOverlap_false_of_edgesP edges_t65 edges_t66 area_sign_t65 area_sign_t66 (by decide)
theorem par_65_66 : pairOK t65 t66 = true :=
  HatP0.par_65_66
theorem colf_65_67 : colOverlapTile t65 t67 = false :=
  colOverlap_false_of_edgesP edges_t65 edges_t67 area_sign_t65 area_sign_t67 (by decide)
theorem par_65_67 : pairOK t65 t67 = true :=
  HatP0.par_65_67
theorem colf_65_70 : colOverlapTile t65 t70 = false :=
  colOverlap_false_of_edgesP edges_t65 edges_t70 area_sign_t65 area_sign_t70 (by decide)
theorem par_65_70 : pairOK t65 t70 = true :=
  HatP0.par_65_70
theorem colf_65_71 : colOverlapTile t65 t71 = false :=
  colOverlap_false_of_edgesP edges_t65 edges_t71 area_sign_t65 area_sign_t71 (by decide)
theorem par_65_71 : pairOK t65 t71 = true :=
  HatP0.par_65_71
theorem colf_66_67 : colOverlapTile t66 t67 = false :=
  colOverlap_false_of_edgesP edges_t66 edges_t67 area_sign_t66 area_sign_t67 (by decide)
theorem par_66_67 : pairOK t66 t67 = true :=
  HatP0.par_66_67
theorem colf_66_68 : colOverlapTile t66 t68 = false :=
  colOverlap_false_of_edgesP edges_t66 edges_t68 area_sign_t66 area_sign_t68 (by decide)
theorem par_66_68 : pairOK t66 t68 = true :=
  HatP0.par_66_68
theorem colf_66_69 : colOverlapTile t66 t69 = false :=
  colOverlap_false_of_edgesP edges_t66 edges_t69 area_sign_t66 area_sign_t69 (by decide)
theorem par_66_69 : pairOK t66 t69 = true :=
  HatP0.par_66_69
theorem colf_67_68 : colOverlapTile t67 t68 = false :=
  colOverlap_false_of_edgesP edges_t67 edges_t68 area_sign_t67 area_sign_t68 (by decide)
theorem par_67_68 : pairOK t67 t68 = true :=
  HatP0.par_67_68
theorem colf_67_69 : colOverlapTile t67 t69 = false :=
  colOverlap_false_of_edgesP edges_t67 edges_t69 area_sign_t67 area_sign_t69 (by decide)
theorem par_67_69 : pairOK t67 t69 = true :=
  HatP0.par_67_69
theorem colf_67_70 : colOverlapTile t67 t70 = false :=
  colOverlap_false_of_edgesP edges_t67 edges_t70 area_sign_t67 area_sign_t70 (by decide)
theorem par_67_70 : pairOK t67 t70 = true :=
  HatP0.par_67_70
theorem colf_67_71 : colOverlapTile t67 t71 = false :=
  colOverlap_false_of_edgesP edges_t67 edges_t71 area_sign_t67 area_sign_t71 (by decide)
theorem par_67_71 : pairOK t67 t71 = true :=
  HatP0.par_67_71
theorem colf_68_69 : colOverlapTile t68 t69 = false :=
  colOverlap_false_of_edgesP edges_t68 edges_t69 area_sign_t68 area_sign_t69 (by decide)
theorem par_68_69 : pairOK t68 t69 = true :=
  HatP0.par_68_69
theorem colf_70_71 : colOverlapTile t70 t71 = false :=
  colOverlap_false_of_edgesP edges_t70 edges_t71 area_sign_t70 area_sign_t71 (by decide)
theorem par_70_71 : pairOK t70 t71 = true :=
  HatP0.par_70_71
theorem colf_72_73 : colOverlapTile t72 t73 = false :=
  colOverlap_false_of_edgesP edges_t72 edges_t73 area_sign_t72 area_sign_t73 (by decide)
theorem par_72_73 : pairOK t72 t73 = true :=
  HatP0.par_72_73
theorem colf_75_76 : colOverlapTile t75 t76 = false :=
  colOverlap_false_of_edgesP edges_t75 edges_t76 area_sign_t75 area_sign_t76 (by decide)
theorem par_75_76 : pairOK t75 t76 = true :=
  HatP0.par_75_76

-- las 5 852 parejas ordenadas (i < j)
theorem exacto_0_1 : pairOK_exacto t0 t1 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t1 (by decide)
theorem exacto_0_2 : pairOK_exacto t0 t2 = true :=
  pairOK_exacto_of_edgesP bbox_t0 bbox_t2 par_0_2 colf_0_2 (by decide)
theorem exacto_0_3 : pairOK_exacto t0 t3 = true :=
  pairOK_exacto_of_edgesP bbox_t0 bbox_t3 par_0_3 colf_0_3 (by decide)
theorem exacto_0_4 : pairOK_exacto t0 t4 = true :=
  pairOK_exacto_of_edgesP bbox_t0 bbox_t4 par_0_4 colf_0_4 (by decide)
theorem exacto_0_5 : pairOK_exacto t0 t5 = true :=
  pairOK_exacto_of_edgesP bbox_t0 bbox_t5 par_0_5 colf_0_5 (by decide)
theorem exacto_0_6 : pairOK_exacto t0 t6 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t6 (by decide)
theorem exacto_0_7 : pairOK_exacto t0 t7 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t7 (by decide)
theorem exacto_0_8 : pairOK_exacto t0 t8 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t8 (by decide)
theorem exacto_0_9 : pairOK_exacto t0 t9 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t9 (by decide)
theorem exacto_0_10 : pairOK_exacto t0 t10 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t10 (by decide)
theorem exacto_0_11 : pairOK_exacto t0 t11 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t11 (by decide)
theorem exacto_0_12 : pairOK_exacto t0 t12 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t12 (by decide)
theorem exacto_0_13 : pairOK_exacto t0 t13 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t13 (by decide)
theorem exacto_0_14 : pairOK_exacto t0 t14 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t14 (by decide)
theorem exacto_0_15 : pairOK_exacto t0 t15 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t15 (by decide)
theorem exacto_0_16 : pairOK_exacto t0 t16 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t16 (by decide)
theorem exacto_0_17 : pairOK_exacto t0 t17 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t17 (by decide)
theorem exacto_0_18 : pairOK_exacto t0 t18 = true :=
  pairOK_exacto_of_edgesP bbox_t0 bbox_t18 par_0_18 colf_0_18 (by decide)
theorem exacto_0_19 : pairOK_exacto t0 t19 = true :=
  pairOK_exacto_of_edgesP bbox_t0 bbox_t19 par_0_19 colf_0_19 (by decide)
theorem exacto_0_20 : pairOK_exacto t0 t20 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t20 (by decide)
theorem exacto_0_21 : pairOK_exacto t0 t21 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t21 (by decide)
theorem exacto_0_22 : pairOK_exacto t0 t22 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t22 (by decide)
theorem exacto_0_23 : pairOK_exacto t0 t23 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t23 (by decide)
theorem exacto_0_24 : pairOK_exacto t0 t24 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t24 (by decide)
theorem exacto_0_25 : pairOK_exacto t0 t25 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t25 (by decide)
theorem exacto_0_26 : pairOK_exacto t0 t26 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t26 (by decide)
theorem exacto_0_27 : pairOK_exacto t0 t27 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t27 (by decide)
theorem exacto_0_28 : pairOK_exacto t0 t28 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t28 (by decide)
theorem exacto_0_29 : pairOK_exacto t0 t29 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t29 (by decide)
theorem exacto_0_30 : pairOK_exacto t0 t30 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t30 (by decide)
theorem exacto_0_31 : pairOK_exacto t0 t31 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t31 (by decide)
theorem exacto_0_32 : pairOK_exacto t0 t32 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t32 (by decide)
theorem exacto_0_33 : pairOK_exacto t0 t33 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t33 (by decide)
theorem exacto_0_34 : pairOK_exacto t0 t34 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t34 (by decide)
theorem exacto_0_35 : pairOK_exacto t0 t35 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t35 (by decide)
theorem exacto_0_36 : pairOK_exacto t0 t36 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t36 (by decide)
theorem exacto_0_37 : pairOK_exacto t0 t37 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t37 (by decide)
theorem exacto_0_38 : pairOK_exacto t0 t38 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t38 (by decide)
theorem exacto_0_39 : pairOK_exacto t0 t39 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t39 (by decide)
theorem exacto_0_40 : pairOK_exacto t0 t40 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t40 (by decide)
theorem exacto_0_41 : pairOK_exacto t0 t41 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t41 (by decide)
theorem exacto_0_42 : pairOK_exacto t0 t42 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t42 (by decide)
theorem exacto_0_43 : pairOK_exacto t0 t43 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t43 (by decide)
theorem exacto_0_44 : pairOK_exacto t0 t44 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t44 (by decide)
theorem exacto_0_45 : pairOK_exacto t0 t45 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t45 (by decide)
theorem exacto_0_46 : pairOK_exacto t0 t46 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t46 (by decide)
theorem exacto_0_47 : pairOK_exacto t0 t47 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t47 (by decide)
theorem exacto_0_48 : pairOK_exacto t0 t48 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t48 (by decide)
theorem exacto_0_49 : pairOK_exacto t0 t49 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t49 (by decide)
theorem exacto_0_50 : pairOK_exacto t0 t50 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t50 (by decide)
theorem exacto_0_51 : pairOK_exacto t0 t51 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t51 (by decide)
theorem exacto_0_52 : pairOK_exacto t0 t52 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t52 (by decide)
theorem exacto_0_53 : pairOK_exacto t0 t53 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t53 (by decide)
theorem exacto_0_54 : pairOK_exacto t0 t54 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t54 (by decide)
theorem exacto_0_55 : pairOK_exacto t0 t55 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t55 (by decide)
theorem exacto_0_56 : pairOK_exacto t0 t56 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t56 (by decide)
theorem exacto_0_57 : pairOK_exacto t0 t57 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t57 (by decide)
theorem exacto_0_58 : pairOK_exacto t0 t58 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t58 (by decide)
theorem exacto_0_59 : pairOK_exacto t0 t59 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t59 (by decide)
theorem exacto_0_60 : pairOK_exacto t0 t60 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t60 (by decide)
theorem exacto_0_61 : pairOK_exacto t0 t61 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t61 (by decide)
theorem exacto_0_62 : pairOK_exacto t0 t62 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t62 (by decide)
theorem exacto_0_63 : pairOK_exacto t0 t63 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t63 (by decide)
theorem exacto_0_64 : pairOK_exacto t0 t64 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t64 (by decide)
theorem exacto_0_65 : pairOK_exacto t0 t65 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t65 (by decide)
theorem exacto_0_66 : pairOK_exacto t0 t66 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t66 (by decide)
theorem exacto_0_67 : pairOK_exacto t0 t67 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t67 (by decide)
theorem exacto_0_68 : pairOK_exacto t0 t68 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t68 (by decide)
theorem exacto_0_69 : pairOK_exacto t0 t69 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t69 (by decide)
theorem exacto_0_70 : pairOK_exacto t0 t70 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t70 (by decide)
theorem exacto_0_71 : pairOK_exacto t0 t71 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t71 (by decide)
theorem exacto_0_72 : pairOK_exacto t0 t72 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t72 (by decide)
theorem exacto_0_73 : pairOK_exacto t0 t73 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t73 (by decide)
theorem exacto_0_74 : pairOK_exacto t0 t74 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t74 (by decide)
theorem exacto_0_75 : pairOK_exacto t0 t75 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t75 (by decide)
theorem exacto_0_76 : pairOK_exacto t0 t76 = true :=
  pairOK_exacto_of_boxP bbox_t0 bbox_t76 (by decide)
theorem exacto_1_2 : pairOK_exacto t1 t2 = true :=
  pairOK_exacto_of_edgesP bbox_t1 bbox_t2 par_1_2 colf_1_2 (by decide)
theorem exacto_1_3 : pairOK_exacto t1 t3 = true :=
  pairOK_exacto_of_edgesP bbox_t1 bbox_t3 par_1_3 colf_1_3 (by decide)
theorem exacto_1_4 : pairOK_exacto t1 t4 = true :=
  pairOK_exacto_of_edgesP bbox_t1 bbox_t4 par_1_4 colf_1_4 (by decide)
theorem exacto_1_5 : pairOK_exacto t1 t5 = true :=
  pairOK_exacto_of_edgesP bbox_t1 bbox_t5 par_1_5 colf_1_5 (by decide)
theorem exacto_1_6 : pairOK_exacto t1 t6 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t6 (by decide)
theorem exacto_1_7 : pairOK_exacto t1 t7 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t7 (by decide)
theorem exacto_1_8 : pairOK_exacto t1 t8 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t8 (by decide)
theorem exacto_1_9 : pairOK_exacto t1 t9 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t9 (by decide)
theorem exacto_1_10 : pairOK_exacto t1 t10 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t10 (by decide)
theorem exacto_1_11 : pairOK_exacto t1 t11 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t11 (by decide)
theorem exacto_1_12 : pairOK_exacto t1 t12 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t12 (by decide)
theorem exacto_1_13 : pairOK_exacto t1 t13 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t13 (by decide)
theorem exacto_1_14 : pairOK_exacto t1 t14 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t14 (by decide)
theorem exacto_1_15 : pairOK_exacto t1 t15 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t15 (by decide)
theorem exacto_1_16 : pairOK_exacto t1 t16 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t16 (by decide)
theorem exacto_1_17 : pairOK_exacto t1 t17 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t17 (by decide)
theorem exacto_1_18 : pairOK_exacto t1 t18 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t18 (by decide)
theorem exacto_1_19 : pairOK_exacto t1 t19 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t19 (by decide)
theorem exacto_1_20 : pairOK_exacto t1 t20 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t20 (by decide)
theorem exacto_1_21 : pairOK_exacto t1 t21 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t21 (by decide)
theorem exacto_1_22 : pairOK_exacto t1 t22 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t22 (by decide)
theorem exacto_1_23 : pairOK_exacto t1 t23 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t23 (by decide)
theorem exacto_1_24 : pairOK_exacto t1 t24 = true :=
  pairOK_exacto_of_edgesP bbox_t1 bbox_t24 par_1_24 colf_1_24 (by decide)
theorem exacto_1_25 : pairOK_exacto t1 t25 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t25 (by decide)
theorem exacto_1_26 : pairOK_exacto t1 t26 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t26 (by decide)
theorem exacto_1_27 : pairOK_exacto t1 t27 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t27 (by decide)
theorem exacto_1_28 : pairOK_exacto t1 t28 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t28 (by decide)
theorem exacto_1_29 : pairOK_exacto t1 t29 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t29 (by decide)
theorem exacto_1_30 : pairOK_exacto t1 t30 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t30 (by decide)
theorem exacto_1_31 : pairOK_exacto t1 t31 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t31 (by decide)
theorem exacto_1_32 : pairOK_exacto t1 t32 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t32 (by decide)
theorem exacto_1_33 : pairOK_exacto t1 t33 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t33 (by decide)
theorem exacto_1_34 : pairOK_exacto t1 t34 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t34 (by decide)
theorem exacto_1_35 : pairOK_exacto t1 t35 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t35 (by decide)
theorem exacto_1_36 : pairOK_exacto t1 t36 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t36 (by decide)
theorem exacto_1_37 : pairOK_exacto t1 t37 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t37 (by decide)
theorem exacto_1_38 : pairOK_exacto t1 t38 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t38 (by decide)
theorem exacto_1_39 : pairOK_exacto t1 t39 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t39 (by decide)
theorem exacto_1_40 : pairOK_exacto t1 t40 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t40 (by decide)
theorem exacto_1_41 : pairOK_exacto t1 t41 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t41 (by decide)
theorem exacto_1_42 : pairOK_exacto t1 t42 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t42 (by decide)
theorem exacto_1_43 : pairOK_exacto t1 t43 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t43 (by decide)
theorem exacto_1_44 : pairOK_exacto t1 t44 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t44 (by decide)
theorem exacto_1_45 : pairOK_exacto t1 t45 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t45 (by decide)
theorem exacto_1_46 : pairOK_exacto t1 t46 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t46 (by decide)
theorem exacto_1_47 : pairOK_exacto t1 t47 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t47 (by decide)
theorem exacto_1_48 : pairOK_exacto t1 t48 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t48 (by decide)
theorem exacto_1_49 : pairOK_exacto t1 t49 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t49 (by decide)
theorem exacto_1_50 : pairOK_exacto t1 t50 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t50 (by decide)
theorem exacto_1_51 : pairOK_exacto t1 t51 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t51 (by decide)
theorem exacto_1_52 : pairOK_exacto t1 t52 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t52 (by decide)
theorem exacto_1_53 : pairOK_exacto t1 t53 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t53 (by decide)
theorem exacto_1_54 : pairOK_exacto t1 t54 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t54 (by decide)
theorem exacto_1_55 : pairOK_exacto t1 t55 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t55 (by decide)
theorem exacto_1_56 : pairOK_exacto t1 t56 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t56 (by decide)
theorem exacto_1_57 : pairOK_exacto t1 t57 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t57 (by decide)
theorem exacto_1_58 : pairOK_exacto t1 t58 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t58 (by decide)
theorem exacto_1_59 : pairOK_exacto t1 t59 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t59 (by decide)
theorem exacto_1_60 : pairOK_exacto t1 t60 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t60 (by decide)
theorem exacto_1_61 : pairOK_exacto t1 t61 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t61 (by decide)
theorem exacto_1_62 : pairOK_exacto t1 t62 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t62 (by decide)
theorem exacto_1_63 : pairOK_exacto t1 t63 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t63 (by decide)
theorem exacto_1_64 : pairOK_exacto t1 t64 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t64 (by decide)
theorem exacto_1_65 : pairOK_exacto t1 t65 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t65 (by decide)
theorem exacto_1_66 : pairOK_exacto t1 t66 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t66 (by decide)
theorem exacto_1_67 : pairOK_exacto t1 t67 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t67 (by decide)
theorem exacto_1_68 : pairOK_exacto t1 t68 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t68 (by decide)
theorem exacto_1_69 : pairOK_exacto t1 t69 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t69 (by decide)
theorem exacto_1_70 : pairOK_exacto t1 t70 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t70 (by decide)
theorem exacto_1_71 : pairOK_exacto t1 t71 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t71 (by decide)
theorem exacto_1_72 : pairOK_exacto t1 t72 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t72 (by decide)
theorem exacto_1_73 : pairOK_exacto t1 t73 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t73 (by decide)
theorem exacto_1_74 : pairOK_exacto t1 t74 = true :=
  pairOK_exacto_of_edgesP bbox_t1 bbox_t74 par_1_74 colf_1_74 (by decide)
theorem exacto_1_75 : pairOK_exacto t1 t75 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t75 (by decide)
theorem exacto_1_76 : pairOK_exacto t1 t76 = true :=
  pairOK_exacto_of_boxP bbox_t1 bbox_t76 (by decide)
theorem exacto_2_3 : pairOK_exacto t2 t3 = true :=
  pairOK_exacto_of_edgesP bbox_t2 bbox_t3 par_2_3 colf_2_3 (by decide)
theorem exacto_2_4 : pairOK_exacto t2 t4 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t4 (by decide)
theorem exacto_2_5 : pairOK_exacto t2 t5 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t5 (by decide)
theorem exacto_2_6 : pairOK_exacto t2 t6 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t6 (by decide)
theorem exacto_2_7 : pairOK_exacto t2 t7 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t7 (by decide)
theorem exacto_2_8 : pairOK_exacto t2 t8 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t8 (by decide)
theorem exacto_2_9 : pairOK_exacto t2 t9 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t9 (by decide)
theorem exacto_2_10 : pairOK_exacto t2 t10 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t10 (by decide)
theorem exacto_2_11 : pairOK_exacto t2 t11 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t11 (by decide)
theorem exacto_2_12 : pairOK_exacto t2 t12 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t12 (by decide)
theorem exacto_2_13 : pairOK_exacto t2 t13 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t13 (by decide)
theorem exacto_2_14 : pairOK_exacto t2 t14 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t14 (by decide)
theorem exacto_2_15 : pairOK_exacto t2 t15 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t15 (by decide)
theorem exacto_2_16 : pairOK_exacto t2 t16 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t16 (by decide)
theorem exacto_2_17 : pairOK_exacto t2 t17 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t17 (by decide)
theorem exacto_2_18 : pairOK_exacto t2 t18 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t18 (by decide)
theorem exacto_2_19 : pairOK_exacto t2 t19 = true :=
  pairOK_exacto_of_edgesP bbox_t2 bbox_t19 par_2_19 colf_2_19 (by decide)
theorem exacto_2_20 : pairOK_exacto t2 t20 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t20 (by decide)
theorem exacto_2_21 : pairOK_exacto t2 t21 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t21 (by decide)
theorem exacto_2_22 : pairOK_exacto t2 t22 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t22 (by decide)
theorem exacto_2_23 : pairOK_exacto t2 t23 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t23 (by decide)
theorem exacto_2_24 : pairOK_exacto t2 t24 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t24 (by decide)
theorem exacto_2_25 : pairOK_exacto t2 t25 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t25 (by decide)
theorem exacto_2_26 : pairOK_exacto t2 t26 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t26 (by decide)
theorem exacto_2_27 : pairOK_exacto t2 t27 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t27 (by decide)
theorem exacto_2_28 : pairOK_exacto t2 t28 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t28 (by decide)
theorem exacto_2_29 : pairOK_exacto t2 t29 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t29 (by decide)
theorem exacto_2_30 : pairOK_exacto t2 t30 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t30 (by decide)
theorem exacto_2_31 : pairOK_exacto t2 t31 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t31 (by decide)
theorem exacto_2_32 : pairOK_exacto t2 t32 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t32 (by decide)
theorem exacto_2_33 : pairOK_exacto t2 t33 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t33 (by decide)
theorem exacto_2_34 : pairOK_exacto t2 t34 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t34 (by decide)
theorem exacto_2_35 : pairOK_exacto t2 t35 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t35 (by decide)
theorem exacto_2_36 : pairOK_exacto t2 t36 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t36 (by decide)
theorem exacto_2_37 : pairOK_exacto t2 t37 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t37 (by decide)
theorem exacto_2_38 : pairOK_exacto t2 t38 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t38 (by decide)
theorem exacto_2_39 : pairOK_exacto t2 t39 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t39 (by decide)
theorem exacto_2_40 : pairOK_exacto t2 t40 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t40 (by decide)
theorem exacto_2_41 : pairOK_exacto t2 t41 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t41 (by decide)
theorem exacto_2_42 : pairOK_exacto t2 t42 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t42 (by decide)
theorem exacto_2_43 : pairOK_exacto t2 t43 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t43 (by decide)
theorem exacto_2_44 : pairOK_exacto t2 t44 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t44 (by decide)
theorem exacto_2_45 : pairOK_exacto t2 t45 = true :=
  pairOK_exacto_of_edgesP bbox_t2 bbox_t45 par_2_45 colf_2_45 (by decide)
theorem exacto_2_46 : pairOK_exacto t2 t46 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t46 (by decide)
theorem exacto_2_47 : pairOK_exacto t2 t47 = true :=
  pairOK_exacto_of_edgesP bbox_t2 bbox_t47 par_2_47 colf_2_47 (by decide)
theorem exacto_2_48 : pairOK_exacto t2 t48 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t48 (by decide)
theorem exacto_2_49 : pairOK_exacto t2 t49 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t49 (by decide)
theorem exacto_2_50 : pairOK_exacto t2 t50 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t50 (by decide)
theorem exacto_2_51 : pairOK_exacto t2 t51 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t51 (by decide)
theorem exacto_2_52 : pairOK_exacto t2 t52 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t52 (by decide)
theorem exacto_2_53 : pairOK_exacto t2 t53 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t53 (by decide)
theorem exacto_2_54 : pairOK_exacto t2 t54 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t54 (by decide)
theorem exacto_2_55 : pairOK_exacto t2 t55 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t55 (by decide)
theorem exacto_2_56 : pairOK_exacto t2 t56 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t56 (by decide)
theorem exacto_2_57 : pairOK_exacto t2 t57 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t57 (by decide)
theorem exacto_2_58 : pairOK_exacto t2 t58 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t58 (by decide)
theorem exacto_2_59 : pairOK_exacto t2 t59 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t59 (by decide)
theorem exacto_2_60 : pairOK_exacto t2 t60 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t60 (by decide)
theorem exacto_2_61 : pairOK_exacto t2 t61 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t61 (by decide)
theorem exacto_2_62 : pairOK_exacto t2 t62 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t62 (by decide)
theorem exacto_2_63 : pairOK_exacto t2 t63 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t63 (by decide)
theorem exacto_2_64 : pairOK_exacto t2 t64 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t64 (by decide)
theorem exacto_2_65 : pairOK_exacto t2 t65 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t65 (by decide)
theorem exacto_2_66 : pairOK_exacto t2 t66 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t66 (by decide)
theorem exacto_2_67 : pairOK_exacto t2 t67 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t67 (by decide)
theorem exacto_2_68 : pairOK_exacto t2 t68 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t68 (by decide)
theorem exacto_2_69 : pairOK_exacto t2 t69 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t69 (by decide)
theorem exacto_2_70 : pairOK_exacto t2 t70 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t70 (by decide)
theorem exacto_2_71 : pairOK_exacto t2 t71 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t71 (by decide)
theorem exacto_2_72 : pairOK_exacto t2 t72 = true :=
  pairOK_exacto_of_edgesP bbox_t2 bbox_t72 par_2_72 colf_2_72 (by decide)
theorem exacto_2_73 : pairOK_exacto t2 t73 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t73 (by decide)
theorem exacto_2_74 : pairOK_exacto t2 t74 = true :=
  pairOK_exacto_of_edgesP bbox_t2 bbox_t74 par_2_74 colf_2_74 (by decide)
theorem exacto_2_75 : pairOK_exacto t2 t75 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t75 (by decide)
theorem exacto_2_76 : pairOK_exacto t2 t76 = true :=
  pairOK_exacto_of_boxP bbox_t2 bbox_t76 (by decide)
theorem exacto_3_4 : pairOK_exacto t3 t4 = true :=
  pairOK_exacto_of_edgesP bbox_t3 bbox_t4 par_3_4 colf_3_4 (by decide)
theorem exacto_3_5 : pairOK_exacto t3 t5 = true :=
  pairOK_exacto_of_edgesP bbox_t3 bbox_t5 par_3_5 colf_3_5 (by decide)
theorem exacto_3_6 : pairOK_exacto t3 t6 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t6 (by decide)
theorem exacto_3_7 : pairOK_exacto t3 t7 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t7 (by decide)
theorem exacto_3_8 : pairOK_exacto t3 t8 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t8 (by decide)
theorem exacto_3_9 : pairOK_exacto t3 t9 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t9 (by decide)
theorem exacto_3_10 : pairOK_exacto t3 t10 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t10 (by decide)
theorem exacto_3_11 : pairOK_exacto t3 t11 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t11 (by decide)
theorem exacto_3_12 : pairOK_exacto t3 t12 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t12 (by decide)
theorem exacto_3_13 : pairOK_exacto t3 t13 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t13 (by decide)
theorem exacto_3_14 : pairOK_exacto t3 t14 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t14 (by decide)
theorem exacto_3_15 : pairOK_exacto t3 t15 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t15 (by decide)
theorem exacto_3_16 : pairOK_exacto t3 t16 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t16 (by decide)
theorem exacto_3_17 : pairOK_exacto t3 t17 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t17 (by decide)
theorem exacto_3_18 : pairOK_exacto t3 t18 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t18 (by decide)
theorem exacto_3_19 : pairOK_exacto t3 t19 = true :=
  pairOK_exacto_of_edgesP bbox_t3 bbox_t19 par_3_19 colf_3_19 (by decide)
theorem exacto_3_20 : pairOK_exacto t3 t20 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t20 (by decide)
theorem exacto_3_21 : pairOK_exacto t3 t21 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t21 (by decide)
theorem exacto_3_22 : pairOK_exacto t3 t22 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t22 (by decide)
theorem exacto_3_23 : pairOK_exacto t3 t23 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t23 (by decide)
theorem exacto_3_24 : pairOK_exacto t3 t24 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t24 (by decide)
theorem exacto_3_25 : pairOK_exacto t3 t25 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t25 (by decide)
theorem exacto_3_26 : pairOK_exacto t3 t26 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t26 (by decide)
theorem exacto_3_27 : pairOK_exacto t3 t27 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t27 (by decide)
theorem exacto_3_28 : pairOK_exacto t3 t28 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t28 (by decide)
theorem exacto_3_29 : pairOK_exacto t3 t29 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t29 (by decide)
theorem exacto_3_30 : pairOK_exacto t3 t30 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t30 (by decide)
theorem exacto_3_31 : pairOK_exacto t3 t31 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t31 (by decide)
theorem exacto_3_32 : pairOK_exacto t3 t32 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t32 (by decide)
theorem exacto_3_33 : pairOK_exacto t3 t33 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t33 (by decide)
theorem exacto_3_34 : pairOK_exacto t3 t34 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t34 (by decide)
theorem exacto_3_35 : pairOK_exacto t3 t35 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t35 (by decide)
theorem exacto_3_36 : pairOK_exacto t3 t36 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t36 (by decide)
theorem exacto_3_37 : pairOK_exacto t3 t37 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t37 (by decide)
theorem exacto_3_38 : pairOK_exacto t3 t38 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t38 (by decide)
theorem exacto_3_39 : pairOK_exacto t3 t39 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t39 (by decide)
theorem exacto_3_40 : pairOK_exacto t3 t40 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t40 (by decide)
theorem exacto_3_41 : pairOK_exacto t3 t41 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t41 (by decide)
theorem exacto_3_42 : pairOK_exacto t3 t42 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t42 (by decide)
theorem exacto_3_43 : pairOK_exacto t3 t43 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t43 (by decide)
theorem exacto_3_44 : pairOK_exacto t3 t44 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t44 (by decide)
theorem exacto_3_45 : pairOK_exacto t3 t45 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t45 (by decide)
theorem exacto_3_46 : pairOK_exacto t3 t46 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t46 (by decide)
theorem exacto_3_47 : pairOK_exacto t3 t47 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t47 (by decide)
theorem exacto_3_48 : pairOK_exacto t3 t48 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t48 (by decide)
theorem exacto_3_49 : pairOK_exacto t3 t49 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t49 (by decide)
theorem exacto_3_50 : pairOK_exacto t3 t50 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t50 (by decide)
theorem exacto_3_51 : pairOK_exacto t3 t51 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t51 (by decide)
theorem exacto_3_52 : pairOK_exacto t3 t52 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t52 (by decide)
theorem exacto_3_53 : pairOK_exacto t3 t53 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t53 (by decide)
theorem exacto_3_54 : pairOK_exacto t3 t54 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t54 (by decide)
theorem exacto_3_55 : pairOK_exacto t3 t55 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t55 (by decide)
theorem exacto_3_56 : pairOK_exacto t3 t56 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t56 (by decide)
theorem exacto_3_57 : pairOK_exacto t3 t57 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t57 (by decide)
theorem exacto_3_58 : pairOK_exacto t3 t58 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t58 (by decide)
theorem exacto_3_59 : pairOK_exacto t3 t59 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t59 (by decide)
theorem exacto_3_60 : pairOK_exacto t3 t60 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t60 (by decide)
theorem exacto_3_61 : pairOK_exacto t3 t61 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t61 (by decide)
theorem exacto_3_62 : pairOK_exacto t3 t62 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t62 (by decide)
theorem exacto_3_63 : pairOK_exacto t3 t63 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t63 (by decide)
theorem exacto_3_64 : pairOK_exacto t3 t64 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t64 (by decide)
theorem exacto_3_65 : pairOK_exacto t3 t65 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t65 (by decide)
theorem exacto_3_66 : pairOK_exacto t3 t66 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t66 (by decide)
theorem exacto_3_67 : pairOK_exacto t3 t67 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t67 (by decide)
theorem exacto_3_68 : pairOK_exacto t3 t68 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t68 (by decide)
theorem exacto_3_69 : pairOK_exacto t3 t69 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t69 (by decide)
theorem exacto_3_70 : pairOK_exacto t3 t70 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t70 (by decide)
theorem exacto_3_71 : pairOK_exacto t3 t71 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t71 (by decide)
theorem exacto_3_72 : pairOK_exacto t3 t72 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t72 (by decide)
theorem exacto_3_73 : pairOK_exacto t3 t73 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t73 (by decide)
theorem exacto_3_74 : pairOK_exacto t3 t74 = true :=
  pairOK_exacto_of_edgesP bbox_t3 bbox_t74 par_3_74 colf_3_74 (by decide)
theorem exacto_3_75 : pairOK_exacto t3 t75 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t75 (by decide)
theorem exacto_3_76 : pairOK_exacto t3 t76 = true :=
  pairOK_exacto_of_boxP bbox_t3 bbox_t76 (by decide)
theorem exacto_4_5 : pairOK_exacto t4 t5 = true :=
  pairOK_exacto_of_edgesP bbox_t4 bbox_t5 par_4_5 colf_4_5 (by decide)
theorem exacto_4_6 : pairOK_exacto t4 t6 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t6 (by decide)
theorem exacto_4_7 : pairOK_exacto t4 t7 = true :=
  pairOK_exacto_of_edgesP bbox_t4 bbox_t7 par_4_7 colf_4_7 (by decide)
theorem exacto_4_8 : pairOK_exacto t4 t8 = true :=
  pairOK_exacto_of_edgesP bbox_t4 bbox_t8 par_4_8 colf_4_8 (by decide)
theorem exacto_4_9 : pairOK_exacto t4 t9 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t9 (by decide)
theorem exacto_4_10 : pairOK_exacto t4 t10 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t10 (by decide)
theorem exacto_4_11 : pairOK_exacto t4 t11 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t11 (by decide)
theorem exacto_4_12 : pairOK_exacto t4 t12 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t12 (by decide)
theorem exacto_4_13 : pairOK_exacto t4 t13 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t13 (by decide)
theorem exacto_4_14 : pairOK_exacto t4 t14 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t14 (by decide)
theorem exacto_4_15 : pairOK_exacto t4 t15 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t15 (by decide)
theorem exacto_4_16 : pairOK_exacto t4 t16 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t16 (by decide)
theorem exacto_4_17 : pairOK_exacto t4 t17 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t17 (by decide)
theorem exacto_4_18 : pairOK_exacto t4 t18 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t18 (by decide)
theorem exacto_4_19 : pairOK_exacto t4 t19 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t19 (by decide)
theorem exacto_4_20 : pairOK_exacto t4 t20 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t20 (by decide)
theorem exacto_4_21 : pairOK_exacto t4 t21 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t21 (by decide)
theorem exacto_4_22 : pairOK_exacto t4 t22 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t22 (by decide)
theorem exacto_4_23 : pairOK_exacto t4 t23 = true :=
  pairOK_exacto_of_edgesP bbox_t4 bbox_t23 par_4_23 colf_4_23 (by decide)
theorem exacto_4_24 : pairOK_exacto t4 t24 = true :=
  pairOK_exacto_of_edgesP bbox_t4 bbox_t24 par_4_24 colf_4_24 (by decide)
theorem exacto_4_25 : pairOK_exacto t4 t25 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t25 (by decide)
theorem exacto_4_26 : pairOK_exacto t4 t26 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t26 (by decide)
theorem exacto_4_27 : pairOK_exacto t4 t27 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t27 (by decide)
theorem exacto_4_28 : pairOK_exacto t4 t28 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t28 (by decide)
theorem exacto_4_29 : pairOK_exacto t4 t29 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t29 (by decide)
theorem exacto_4_30 : pairOK_exacto t4 t30 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t30 (by decide)
theorem exacto_4_31 : pairOK_exacto t4 t31 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t31 (by decide)
theorem exacto_4_32 : pairOK_exacto t4 t32 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t32 (by decide)
theorem exacto_4_33 : pairOK_exacto t4 t33 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t33 (by decide)
theorem exacto_4_34 : pairOK_exacto t4 t34 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t34 (by decide)
theorem exacto_4_35 : pairOK_exacto t4 t35 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t35 (by decide)
theorem exacto_4_36 : pairOK_exacto t4 t36 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t36 (by decide)
theorem exacto_4_37 : pairOK_exacto t4 t37 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t37 (by decide)
theorem exacto_4_38 : pairOK_exacto t4 t38 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t38 (by decide)
theorem exacto_4_39 : pairOK_exacto t4 t39 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t39 (by decide)
theorem exacto_4_40 : pairOK_exacto t4 t40 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t40 (by decide)
theorem exacto_4_41 : pairOK_exacto t4 t41 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t41 (by decide)
theorem exacto_4_42 : pairOK_exacto t4 t42 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t42 (by decide)
theorem exacto_4_43 : pairOK_exacto t4 t43 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t43 (by decide)
theorem exacto_4_44 : pairOK_exacto t4 t44 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t44 (by decide)
theorem exacto_4_45 : pairOK_exacto t4 t45 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t45 (by decide)
theorem exacto_4_46 : pairOK_exacto t4 t46 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t46 (by decide)
theorem exacto_4_47 : pairOK_exacto t4 t47 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t47 (by decide)
theorem exacto_4_48 : pairOK_exacto t4 t48 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t48 (by decide)
theorem exacto_4_49 : pairOK_exacto t4 t49 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t49 (by decide)
theorem exacto_4_50 : pairOK_exacto t4 t50 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t50 (by decide)
theorem exacto_4_51 : pairOK_exacto t4 t51 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t51 (by decide)
theorem exacto_4_52 : pairOK_exacto t4 t52 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t52 (by decide)
theorem exacto_4_53 : pairOK_exacto t4 t53 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t53 (by decide)
theorem exacto_4_54 : pairOK_exacto t4 t54 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t54 (by decide)
theorem exacto_4_55 : pairOK_exacto t4 t55 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t55 (by decide)
theorem exacto_4_56 : pairOK_exacto t4 t56 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t56 (by decide)
theorem exacto_4_57 : pairOK_exacto t4 t57 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t57 (by decide)
theorem exacto_4_58 : pairOK_exacto t4 t58 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t58 (by decide)
theorem exacto_4_59 : pairOK_exacto t4 t59 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t59 (by decide)
theorem exacto_4_60 : pairOK_exacto t4 t60 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t60 (by decide)
theorem exacto_4_61 : pairOK_exacto t4 t61 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t61 (by decide)
theorem exacto_4_62 : pairOK_exacto t4 t62 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t62 (by decide)
theorem exacto_4_63 : pairOK_exacto t4 t63 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t63 (by decide)
theorem exacto_4_64 : pairOK_exacto t4 t64 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t64 (by decide)
theorem exacto_4_65 : pairOK_exacto t4 t65 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t65 (by decide)
theorem exacto_4_66 : pairOK_exacto t4 t66 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t66 (by decide)
theorem exacto_4_67 : pairOK_exacto t4 t67 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t67 (by decide)
theorem exacto_4_68 : pairOK_exacto t4 t68 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t68 (by decide)
theorem exacto_4_69 : pairOK_exacto t4 t69 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t69 (by decide)
theorem exacto_4_70 : pairOK_exacto t4 t70 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t70 (by decide)
theorem exacto_4_71 : pairOK_exacto t4 t71 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t71 (by decide)
theorem exacto_4_72 : pairOK_exacto t4 t72 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t72 (by decide)
theorem exacto_4_73 : pairOK_exacto t4 t73 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t73 (by decide)
theorem exacto_4_74 : pairOK_exacto t4 t74 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t74 (by decide)
theorem exacto_4_75 : pairOK_exacto t4 t75 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t75 (by decide)
theorem exacto_4_76 : pairOK_exacto t4 t76 = true :=
  pairOK_exacto_of_boxP bbox_t4 bbox_t76 (by decide)
theorem exacto_5_6 : pairOK_exacto t5 t6 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t6 (by decide)
theorem exacto_5_7 : pairOK_exacto t5 t7 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t7 (by decide)
theorem exacto_5_8 : pairOK_exacto t5 t8 = true :=
  pairOK_exacto_of_edgesP bbox_t5 bbox_t8 par_5_8 colf_5_8 (by decide)
theorem exacto_5_9 : pairOK_exacto t5 t9 = true :=
  pairOK_exacto_of_edgesP bbox_t5 bbox_t9 par_5_9 colf_5_9 (by decide)
theorem exacto_5_10 : pairOK_exacto t5 t10 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t10 (by decide)
theorem exacto_5_11 : pairOK_exacto t5 t11 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t11 (by decide)
theorem exacto_5_12 : pairOK_exacto t5 t12 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t12 (by decide)
theorem exacto_5_13 : pairOK_exacto t5 t13 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t13 (by decide)
theorem exacto_5_14 : pairOK_exacto t5 t14 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t14 (by decide)
theorem exacto_5_15 : pairOK_exacto t5 t15 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t15 (by decide)
theorem exacto_5_16 : pairOK_exacto t5 t16 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t16 (by decide)
theorem exacto_5_17 : pairOK_exacto t5 t17 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t17 (by decide)
theorem exacto_5_18 : pairOK_exacto t5 t18 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t18 (by decide)
theorem exacto_5_19 : pairOK_exacto t5 t19 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t19 (by decide)
theorem exacto_5_20 : pairOK_exacto t5 t20 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t20 (by decide)
theorem exacto_5_21 : pairOK_exacto t5 t21 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t21 (by decide)
theorem exacto_5_22 : pairOK_exacto t5 t22 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t22 (by decide)
theorem exacto_5_23 : pairOK_exacto t5 t23 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t23 (by decide)
theorem exacto_5_24 : pairOK_exacto t5 t24 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t24 (by decide)
theorem exacto_5_25 : pairOK_exacto t5 t25 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t25 (by decide)
theorem exacto_5_26 : pairOK_exacto t5 t26 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t26 (by decide)
theorem exacto_5_27 : pairOK_exacto t5 t27 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t27 (by decide)
theorem exacto_5_28 : pairOK_exacto t5 t28 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t28 (by decide)
theorem exacto_5_29 : pairOK_exacto t5 t29 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t29 (by decide)
theorem exacto_5_30 : pairOK_exacto t5 t30 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t30 (by decide)
theorem exacto_5_31 : pairOK_exacto t5 t31 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t31 (by decide)
theorem exacto_5_32 : pairOK_exacto t5 t32 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t32 (by decide)
theorem exacto_5_33 : pairOK_exacto t5 t33 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t33 (by decide)
theorem exacto_5_34 : pairOK_exacto t5 t34 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t34 (by decide)
theorem exacto_5_35 : pairOK_exacto t5 t35 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t35 (by decide)
theorem exacto_5_36 : pairOK_exacto t5 t36 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t36 (by decide)
theorem exacto_5_37 : pairOK_exacto t5 t37 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t37 (by decide)
theorem exacto_5_38 : pairOK_exacto t5 t38 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t38 (by decide)
theorem exacto_5_39 : pairOK_exacto t5 t39 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t39 (by decide)
theorem exacto_5_40 : pairOK_exacto t5 t40 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t40 (by decide)
theorem exacto_5_41 : pairOK_exacto t5 t41 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t41 (by decide)
theorem exacto_5_42 : pairOK_exacto t5 t42 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t42 (by decide)
theorem exacto_5_43 : pairOK_exacto t5 t43 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t43 (by decide)
theorem exacto_5_44 : pairOK_exacto t5 t44 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t44 (by decide)
theorem exacto_5_45 : pairOK_exacto t5 t45 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t45 (by decide)
theorem exacto_5_46 : pairOK_exacto t5 t46 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t46 (by decide)
theorem exacto_5_47 : pairOK_exacto t5 t47 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t47 (by decide)
theorem exacto_5_48 : pairOK_exacto t5 t48 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t48 (by decide)
theorem exacto_5_49 : pairOK_exacto t5 t49 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t49 (by decide)
theorem exacto_5_50 : pairOK_exacto t5 t50 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t50 (by decide)
theorem exacto_5_51 : pairOK_exacto t5 t51 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t51 (by decide)
theorem exacto_5_52 : pairOK_exacto t5 t52 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t52 (by decide)
theorem exacto_5_53 : pairOK_exacto t5 t53 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t53 (by decide)
theorem exacto_5_54 : pairOK_exacto t5 t54 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t54 (by decide)
theorem exacto_5_55 : pairOK_exacto t5 t55 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t55 (by decide)
theorem exacto_5_56 : pairOK_exacto t5 t56 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t56 (by decide)
theorem exacto_5_57 : pairOK_exacto t5 t57 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t57 (by decide)
theorem exacto_5_58 : pairOK_exacto t5 t58 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t58 (by decide)
theorem exacto_5_59 : pairOK_exacto t5 t59 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t59 (by decide)
theorem exacto_5_60 : pairOK_exacto t5 t60 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t60 (by decide)
theorem exacto_5_61 : pairOK_exacto t5 t61 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t61 (by decide)
theorem exacto_5_62 : pairOK_exacto t5 t62 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t62 (by decide)
theorem exacto_5_63 : pairOK_exacto t5 t63 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t63 (by decide)
theorem exacto_5_64 : pairOK_exacto t5 t64 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t64 (by decide)
theorem exacto_5_65 : pairOK_exacto t5 t65 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t65 (by decide)
theorem exacto_5_66 : pairOK_exacto t5 t66 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t66 (by decide)
theorem exacto_5_67 : pairOK_exacto t5 t67 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t67 (by decide)
theorem exacto_5_68 : pairOK_exacto t5 t68 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t68 (by decide)
theorem exacto_5_69 : pairOK_exacto t5 t69 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t69 (by decide)
theorem exacto_5_70 : pairOK_exacto t5 t70 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t70 (by decide)
theorem exacto_5_71 : pairOK_exacto t5 t71 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t71 (by decide)
theorem exacto_5_72 : pairOK_exacto t5 t72 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t72 (by decide)
theorem exacto_5_73 : pairOK_exacto t5 t73 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t73 (by decide)
theorem exacto_5_74 : pairOK_exacto t5 t74 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t74 (by decide)
theorem exacto_5_75 : pairOK_exacto t5 t75 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t75 (by decide)
theorem exacto_5_76 : pairOK_exacto t5 t76 = true :=
  pairOK_exacto_of_boxP bbox_t5 bbox_t76 (by decide)
theorem exacto_6_7 : pairOK_exacto t6 t7 = true :=
  pairOK_exacto_of_edgesP bbox_t6 bbox_t7 par_6_7 colf_6_7 (by decide)
theorem exacto_6_8 : pairOK_exacto t6 t8 = true :=
  pairOK_exacto_of_edgesP bbox_t6 bbox_t8 par_6_8 colf_6_8 (by decide)
theorem exacto_6_9 : pairOK_exacto t6 t9 = true :=
  pairOK_exacto_of_edgesP bbox_t6 bbox_t9 par_6_9 colf_6_9 (by decide)
theorem exacto_6_10 : pairOK_exacto t6 t10 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t10 (by decide)
theorem exacto_6_11 : pairOK_exacto t6 t11 = true :=
  pairOK_exacto_of_edgesP bbox_t6 bbox_t11 par_6_11 colf_6_11 (by decide)
theorem exacto_6_12 : pairOK_exacto t6 t12 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t12 (by decide)
theorem exacto_6_13 : pairOK_exacto t6 t13 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t13 (by decide)
theorem exacto_6_14 : pairOK_exacto t6 t14 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t14 (by decide)
theorem exacto_6_15 : pairOK_exacto t6 t15 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t15 (by decide)
theorem exacto_6_16 : pairOK_exacto t6 t16 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t16 (by decide)
theorem exacto_6_17 : pairOK_exacto t6 t17 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t17 (by decide)
theorem exacto_6_18 : pairOK_exacto t6 t18 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t18 (by decide)
theorem exacto_6_19 : pairOK_exacto t6 t19 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t19 (by decide)
theorem exacto_6_20 : pairOK_exacto t6 t20 = true :=
  pairOK_exacto_of_edgesP bbox_t6 bbox_t20 par_6_20 colf_6_20 (by decide)
theorem exacto_6_21 : pairOK_exacto t6 t21 = true :=
  pairOK_exacto_of_edgesP bbox_t6 bbox_t21 par_6_21 colf_6_21 (by decide)
theorem exacto_6_22 : pairOK_exacto t6 t22 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t22 (by decide)
theorem exacto_6_23 : pairOK_exacto t6 t23 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t23 (by decide)
theorem exacto_6_24 : pairOK_exacto t6 t24 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t24 (by decide)
theorem exacto_6_25 : pairOK_exacto t6 t25 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t25 (by decide)
theorem exacto_6_26 : pairOK_exacto t6 t26 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t26 (by decide)
theorem exacto_6_27 : pairOK_exacto t6 t27 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t27 (by decide)
theorem exacto_6_28 : pairOK_exacto t6 t28 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t28 (by decide)
theorem exacto_6_29 : pairOK_exacto t6 t29 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t29 (by decide)
theorem exacto_6_30 : pairOK_exacto t6 t30 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t30 (by decide)
theorem exacto_6_31 : pairOK_exacto t6 t31 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t31 (by decide)
theorem exacto_6_32 : pairOK_exacto t6 t32 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t32 (by decide)
theorem exacto_6_33 : pairOK_exacto t6 t33 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t33 (by decide)
theorem exacto_6_34 : pairOK_exacto t6 t34 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t34 (by decide)
theorem exacto_6_35 : pairOK_exacto t6 t35 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t35 (by decide)
theorem exacto_6_36 : pairOK_exacto t6 t36 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t36 (by decide)
theorem exacto_6_37 : pairOK_exacto t6 t37 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t37 (by decide)
theorem exacto_6_38 : pairOK_exacto t6 t38 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t38 (by decide)
theorem exacto_6_39 : pairOK_exacto t6 t39 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t39 (by decide)
theorem exacto_6_40 : pairOK_exacto t6 t40 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t40 (by decide)
theorem exacto_6_41 : pairOK_exacto t6 t41 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t41 (by decide)
theorem exacto_6_42 : pairOK_exacto t6 t42 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t42 (by decide)
theorem exacto_6_43 : pairOK_exacto t6 t43 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t43 (by decide)
theorem exacto_6_44 : pairOK_exacto t6 t44 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t44 (by decide)
theorem exacto_6_45 : pairOK_exacto t6 t45 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t45 (by decide)
theorem exacto_6_46 : pairOK_exacto t6 t46 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t46 (by decide)
theorem exacto_6_47 : pairOK_exacto t6 t47 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t47 (by decide)
theorem exacto_6_48 : pairOK_exacto t6 t48 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t48 (by decide)
theorem exacto_6_49 : pairOK_exacto t6 t49 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t49 (by decide)
theorem exacto_6_50 : pairOK_exacto t6 t50 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t50 (by decide)
theorem exacto_6_51 : pairOK_exacto t6 t51 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t51 (by decide)
theorem exacto_6_52 : pairOK_exacto t6 t52 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t52 (by decide)
theorem exacto_6_53 : pairOK_exacto t6 t53 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t53 (by decide)
theorem exacto_6_54 : pairOK_exacto t6 t54 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t54 (by decide)
theorem exacto_6_55 : pairOK_exacto t6 t55 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t55 (by decide)
theorem exacto_6_56 : pairOK_exacto t6 t56 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t56 (by decide)
theorem exacto_6_57 : pairOK_exacto t6 t57 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t57 (by decide)
theorem exacto_6_58 : pairOK_exacto t6 t58 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t58 (by decide)
theorem exacto_6_59 : pairOK_exacto t6 t59 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t59 (by decide)
theorem exacto_6_60 : pairOK_exacto t6 t60 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t60 (by decide)
theorem exacto_6_61 : pairOK_exacto t6 t61 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t61 (by decide)
theorem exacto_6_62 : pairOK_exacto t6 t62 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t62 (by decide)
theorem exacto_6_63 : pairOK_exacto t6 t63 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t63 (by decide)
theorem exacto_6_64 : pairOK_exacto t6 t64 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t64 (by decide)
theorem exacto_6_65 : pairOK_exacto t6 t65 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t65 (by decide)
theorem exacto_6_66 : pairOK_exacto t6 t66 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t66 (by decide)
theorem exacto_6_67 : pairOK_exacto t6 t67 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t67 (by decide)
theorem exacto_6_68 : pairOK_exacto t6 t68 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t68 (by decide)
theorem exacto_6_69 : pairOK_exacto t6 t69 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t69 (by decide)
theorem exacto_6_70 : pairOK_exacto t6 t70 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t70 (by decide)
theorem exacto_6_71 : pairOK_exacto t6 t71 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t71 (by decide)
theorem exacto_6_72 : pairOK_exacto t6 t72 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t72 (by decide)
theorem exacto_6_73 : pairOK_exacto t6 t73 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t73 (by decide)
theorem exacto_6_74 : pairOK_exacto t6 t74 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t74 (by decide)
theorem exacto_6_75 : pairOK_exacto t6 t75 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t75 (by decide)
theorem exacto_6_76 : pairOK_exacto t6 t76 = true :=
  pairOK_exacto_of_boxP bbox_t6 bbox_t76 (by decide)
theorem exacto_7_8 : pairOK_exacto t7 t8 = true :=
  pairOK_exacto_of_edgesP bbox_t7 bbox_t8 par_7_8 colf_7_8 (by decide)
theorem exacto_7_9 : pairOK_exacto t7 t9 = true :=
  pairOK_exacto_of_edgesP bbox_t7 bbox_t9 par_7_9 colf_7_9 (by decide)
theorem exacto_7_10 : pairOK_exacto t7 t10 = true :=
  pairOK_exacto_of_edgesP bbox_t7 bbox_t10 par_7_10 colf_7_10 (by decide)
theorem exacto_7_11 : pairOK_exacto t7 t11 = true :=
  pairOK_exacto_of_edgesP bbox_t7 bbox_t11 par_7_11 colf_7_11 (by decide)
theorem exacto_7_12 : pairOK_exacto t7 t12 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t12 (by decide)
theorem exacto_7_13 : pairOK_exacto t7 t13 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t13 (by decide)
theorem exacto_7_14 : pairOK_exacto t7 t14 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t14 (by decide)
theorem exacto_7_15 : pairOK_exacto t7 t15 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t15 (by decide)
theorem exacto_7_16 : pairOK_exacto t7 t16 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t16 (by decide)
theorem exacto_7_17 : pairOK_exacto t7 t17 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t17 (by decide)
theorem exacto_7_18 : pairOK_exacto t7 t18 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t18 (by decide)
theorem exacto_7_19 : pairOK_exacto t7 t19 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t19 (by decide)
theorem exacto_7_20 : pairOK_exacto t7 t20 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t20 (by decide)
theorem exacto_7_21 : pairOK_exacto t7 t21 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t21 (by decide)
theorem exacto_7_22 : pairOK_exacto t7 t22 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t22 (by decide)
theorem exacto_7_23 : pairOK_exacto t7 t23 = true :=
  pairOK_exacto_of_edgesP bbox_t7 bbox_t23 par_7_23 colf_7_23 (by decide)
theorem exacto_7_24 : pairOK_exacto t7 t24 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t24 (by decide)
theorem exacto_7_25 : pairOK_exacto t7 t25 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t25 (by decide)
theorem exacto_7_26 : pairOK_exacto t7 t26 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t26 (by decide)
theorem exacto_7_27 : pairOK_exacto t7 t27 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t27 (by decide)
theorem exacto_7_28 : pairOK_exacto t7 t28 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t28 (by decide)
theorem exacto_7_29 : pairOK_exacto t7 t29 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t29 (by decide)
theorem exacto_7_30 : pairOK_exacto t7 t30 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t30 (by decide)
theorem exacto_7_31 : pairOK_exacto t7 t31 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t31 (by decide)
theorem exacto_7_32 : pairOK_exacto t7 t32 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t32 (by decide)
theorem exacto_7_33 : pairOK_exacto t7 t33 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t33 (by decide)
theorem exacto_7_34 : pairOK_exacto t7 t34 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t34 (by decide)
theorem exacto_7_35 : pairOK_exacto t7 t35 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t35 (by decide)
theorem exacto_7_36 : pairOK_exacto t7 t36 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t36 (by decide)
theorem exacto_7_37 : pairOK_exacto t7 t37 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t37 (by decide)
theorem exacto_7_38 : pairOK_exacto t7 t38 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t38 (by decide)
theorem exacto_7_39 : pairOK_exacto t7 t39 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t39 (by decide)
theorem exacto_7_40 : pairOK_exacto t7 t40 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t40 (by decide)
theorem exacto_7_41 : pairOK_exacto t7 t41 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t41 (by decide)
theorem exacto_7_42 : pairOK_exacto t7 t42 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t42 (by decide)
theorem exacto_7_43 : pairOK_exacto t7 t43 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t43 (by decide)
theorem exacto_7_44 : pairOK_exacto t7 t44 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t44 (by decide)
theorem exacto_7_45 : pairOK_exacto t7 t45 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t45 (by decide)
theorem exacto_7_46 : pairOK_exacto t7 t46 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t46 (by decide)
theorem exacto_7_47 : pairOK_exacto t7 t47 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t47 (by decide)
theorem exacto_7_48 : pairOK_exacto t7 t48 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t48 (by decide)
theorem exacto_7_49 : pairOK_exacto t7 t49 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t49 (by decide)
theorem exacto_7_50 : pairOK_exacto t7 t50 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t50 (by decide)
theorem exacto_7_51 : pairOK_exacto t7 t51 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t51 (by decide)
theorem exacto_7_52 : pairOK_exacto t7 t52 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t52 (by decide)
theorem exacto_7_53 : pairOK_exacto t7 t53 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t53 (by decide)
theorem exacto_7_54 : pairOK_exacto t7 t54 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t54 (by decide)
theorem exacto_7_55 : pairOK_exacto t7 t55 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t55 (by decide)
theorem exacto_7_56 : pairOK_exacto t7 t56 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t56 (by decide)
theorem exacto_7_57 : pairOK_exacto t7 t57 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t57 (by decide)
theorem exacto_7_58 : pairOK_exacto t7 t58 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t58 (by decide)
theorem exacto_7_59 : pairOK_exacto t7 t59 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t59 (by decide)
theorem exacto_7_60 : pairOK_exacto t7 t60 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t60 (by decide)
theorem exacto_7_61 : pairOK_exacto t7 t61 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t61 (by decide)
theorem exacto_7_62 : pairOK_exacto t7 t62 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t62 (by decide)
theorem exacto_7_63 : pairOK_exacto t7 t63 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t63 (by decide)
theorem exacto_7_64 : pairOK_exacto t7 t64 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t64 (by decide)
theorem exacto_7_65 : pairOK_exacto t7 t65 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t65 (by decide)
theorem exacto_7_66 : pairOK_exacto t7 t66 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t66 (by decide)
theorem exacto_7_67 : pairOK_exacto t7 t67 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t67 (by decide)
theorem exacto_7_68 : pairOK_exacto t7 t68 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t68 (by decide)
theorem exacto_7_69 : pairOK_exacto t7 t69 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t69 (by decide)
theorem exacto_7_70 : pairOK_exacto t7 t70 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t70 (by decide)
theorem exacto_7_71 : pairOK_exacto t7 t71 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t71 (by decide)
theorem exacto_7_72 : pairOK_exacto t7 t72 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t72 (by decide)
theorem exacto_7_73 : pairOK_exacto t7 t73 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t73 (by decide)
theorem exacto_7_74 : pairOK_exacto t7 t74 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t74 (by decide)
theorem exacto_7_75 : pairOK_exacto t7 t75 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t75 (by decide)
theorem exacto_7_76 : pairOK_exacto t7 t76 = true :=
  pairOK_exacto_of_boxP bbox_t7 bbox_t76 (by decide)
theorem exacto_8_9 : pairOK_exacto t8 t9 = true :=
  pairOK_exacto_of_edgesP bbox_t8 bbox_t9 par_8_9 colf_8_9 (by decide)
theorem exacto_8_10 : pairOK_exacto t8 t10 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t10 (by decide)
theorem exacto_8_11 : pairOK_exacto t8 t11 = true :=
  pairOK_exacto_of_edgesP bbox_t8 bbox_t11 par_8_11 colf_8_11 (by decide)
theorem exacto_8_12 : pairOK_exacto t8 t12 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t12 (by decide)
theorem exacto_8_13 : pairOK_exacto t8 t13 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t13 (by decide)
theorem exacto_8_14 : pairOK_exacto t8 t14 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t14 (by decide)
theorem exacto_8_15 : pairOK_exacto t8 t15 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t15 (by decide)
theorem exacto_8_16 : pairOK_exacto t8 t16 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t16 (by decide)
theorem exacto_8_17 : pairOK_exacto t8 t17 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t17 (by decide)
theorem exacto_8_18 : pairOK_exacto t8 t18 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t18 (by decide)
theorem exacto_8_19 : pairOK_exacto t8 t19 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t19 (by decide)
theorem exacto_8_20 : pairOK_exacto t8 t20 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t20 (by decide)
theorem exacto_8_21 : pairOK_exacto t8 t21 = true :=
  pairOK_exacto_of_edgesP bbox_t8 bbox_t21 par_8_21 colf_8_21 (by decide)
theorem exacto_8_22 : pairOK_exacto t8 t22 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t22 (by decide)
theorem exacto_8_23 : pairOK_exacto t8 t23 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t23 (by decide)
theorem exacto_8_24 : pairOK_exacto t8 t24 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t24 (by decide)
theorem exacto_8_25 : pairOK_exacto t8 t25 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t25 (by decide)
theorem exacto_8_26 : pairOK_exacto t8 t26 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t26 (by decide)
theorem exacto_8_27 : pairOK_exacto t8 t27 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t27 (by decide)
theorem exacto_8_28 : pairOK_exacto t8 t28 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t28 (by decide)
theorem exacto_8_29 : pairOK_exacto t8 t29 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t29 (by decide)
theorem exacto_8_30 : pairOK_exacto t8 t30 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t30 (by decide)
theorem exacto_8_31 : pairOK_exacto t8 t31 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t31 (by decide)
theorem exacto_8_32 : pairOK_exacto t8 t32 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t32 (by decide)
theorem exacto_8_33 : pairOK_exacto t8 t33 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t33 (by decide)
theorem exacto_8_34 : pairOK_exacto t8 t34 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t34 (by decide)
theorem exacto_8_35 : pairOK_exacto t8 t35 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t35 (by decide)
theorem exacto_8_36 : pairOK_exacto t8 t36 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t36 (by decide)
theorem exacto_8_37 : pairOK_exacto t8 t37 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t37 (by decide)
theorem exacto_8_38 : pairOK_exacto t8 t38 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t38 (by decide)
theorem exacto_8_39 : pairOK_exacto t8 t39 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t39 (by decide)
theorem exacto_8_40 : pairOK_exacto t8 t40 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t40 (by decide)
theorem exacto_8_41 : pairOK_exacto t8 t41 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t41 (by decide)
theorem exacto_8_42 : pairOK_exacto t8 t42 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t42 (by decide)
theorem exacto_8_43 : pairOK_exacto t8 t43 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t43 (by decide)
theorem exacto_8_44 : pairOK_exacto t8 t44 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t44 (by decide)
theorem exacto_8_45 : pairOK_exacto t8 t45 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t45 (by decide)
theorem exacto_8_46 : pairOK_exacto t8 t46 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t46 (by decide)
theorem exacto_8_47 : pairOK_exacto t8 t47 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t47 (by decide)
theorem exacto_8_48 : pairOK_exacto t8 t48 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t48 (by decide)
theorem exacto_8_49 : pairOK_exacto t8 t49 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t49 (by decide)
theorem exacto_8_50 : pairOK_exacto t8 t50 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t50 (by decide)
theorem exacto_8_51 : pairOK_exacto t8 t51 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t51 (by decide)
theorem exacto_8_52 : pairOK_exacto t8 t52 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t52 (by decide)
theorem exacto_8_53 : pairOK_exacto t8 t53 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t53 (by decide)
theorem exacto_8_54 : pairOK_exacto t8 t54 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t54 (by decide)
theorem exacto_8_55 : pairOK_exacto t8 t55 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t55 (by decide)
theorem exacto_8_56 : pairOK_exacto t8 t56 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t56 (by decide)
theorem exacto_8_57 : pairOK_exacto t8 t57 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t57 (by decide)
theorem exacto_8_58 : pairOK_exacto t8 t58 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t58 (by decide)
theorem exacto_8_59 : pairOK_exacto t8 t59 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t59 (by decide)
theorem exacto_8_60 : pairOK_exacto t8 t60 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t60 (by decide)
theorem exacto_8_61 : pairOK_exacto t8 t61 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t61 (by decide)
theorem exacto_8_62 : pairOK_exacto t8 t62 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t62 (by decide)
theorem exacto_8_63 : pairOK_exacto t8 t63 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t63 (by decide)
theorem exacto_8_64 : pairOK_exacto t8 t64 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t64 (by decide)
theorem exacto_8_65 : pairOK_exacto t8 t65 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t65 (by decide)
theorem exacto_8_66 : pairOK_exacto t8 t66 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t66 (by decide)
theorem exacto_8_67 : pairOK_exacto t8 t67 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t67 (by decide)
theorem exacto_8_68 : pairOK_exacto t8 t68 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t68 (by decide)
theorem exacto_8_69 : pairOK_exacto t8 t69 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t69 (by decide)
theorem exacto_8_70 : pairOK_exacto t8 t70 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t70 (by decide)
theorem exacto_8_71 : pairOK_exacto t8 t71 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t71 (by decide)
theorem exacto_8_72 : pairOK_exacto t8 t72 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t72 (by decide)
theorem exacto_8_73 : pairOK_exacto t8 t73 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t73 (by decide)
theorem exacto_8_74 : pairOK_exacto t8 t74 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t74 (by decide)
theorem exacto_8_75 : pairOK_exacto t8 t75 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t75 (by decide)
theorem exacto_8_76 : pairOK_exacto t8 t76 = true :=
  pairOK_exacto_of_boxP bbox_t8 bbox_t76 (by decide)
theorem exacto_9_10 : pairOK_exacto t9 t10 = true :=
  pairOK_exacto_of_edgesP bbox_t9 bbox_t10 par_9_10 colf_9_10 (by decide)
theorem exacto_9_11 : pairOK_exacto t9 t11 = true :=
  pairOK_exacto_of_edgesP bbox_t9 bbox_t11 par_9_11 colf_9_11 (by decide)
theorem exacto_9_12 : pairOK_exacto t9 t12 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t12 (by decide)
theorem exacto_9_13 : pairOK_exacto t9 t13 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t13 (by decide)
theorem exacto_9_14 : pairOK_exacto t9 t14 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t14 (by decide)
theorem exacto_9_15 : pairOK_exacto t9 t15 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t15 (by decide)
theorem exacto_9_16 : pairOK_exacto t9 t16 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t16 (by decide)
theorem exacto_9_17 : pairOK_exacto t9 t17 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t17 (by decide)
theorem exacto_9_18 : pairOK_exacto t9 t18 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t18 (by decide)
theorem exacto_9_19 : pairOK_exacto t9 t19 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t19 (by decide)
theorem exacto_9_20 : pairOK_exacto t9 t20 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t20 (by decide)
theorem exacto_9_21 : pairOK_exacto t9 t21 = true :=
  pairOK_exacto_of_edgesP bbox_t9 bbox_t21 par_9_21 colf_9_21 (by decide)
theorem exacto_9_22 : pairOK_exacto t9 t22 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t22 (by decide)
theorem exacto_9_23 : pairOK_exacto t9 t23 = true :=
  pairOK_exacto_of_edgesP bbox_t9 bbox_t23 par_9_23 colf_9_23 (by decide)
theorem exacto_9_24 : pairOK_exacto t9 t24 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t24 (by decide)
theorem exacto_9_25 : pairOK_exacto t9 t25 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t25 (by decide)
theorem exacto_9_26 : pairOK_exacto t9 t26 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t26 (by decide)
theorem exacto_9_27 : pairOK_exacto t9 t27 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t27 (by decide)
theorem exacto_9_28 : pairOK_exacto t9 t28 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t28 (by decide)
theorem exacto_9_29 : pairOK_exacto t9 t29 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t29 (by decide)
theorem exacto_9_30 : pairOK_exacto t9 t30 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t30 (by decide)
theorem exacto_9_31 : pairOK_exacto t9 t31 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t31 (by decide)
theorem exacto_9_32 : pairOK_exacto t9 t32 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t32 (by decide)
theorem exacto_9_33 : pairOK_exacto t9 t33 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t33 (by decide)
theorem exacto_9_34 : pairOK_exacto t9 t34 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t34 (by decide)
theorem exacto_9_35 : pairOK_exacto t9 t35 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t35 (by decide)
theorem exacto_9_36 : pairOK_exacto t9 t36 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t36 (by decide)
theorem exacto_9_37 : pairOK_exacto t9 t37 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t37 (by decide)
theorem exacto_9_38 : pairOK_exacto t9 t38 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t38 (by decide)
theorem exacto_9_39 : pairOK_exacto t9 t39 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t39 (by decide)
theorem exacto_9_40 : pairOK_exacto t9 t40 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t40 (by decide)
theorem exacto_9_41 : pairOK_exacto t9 t41 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t41 (by decide)
theorem exacto_9_42 : pairOK_exacto t9 t42 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t42 (by decide)
theorem exacto_9_43 : pairOK_exacto t9 t43 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t43 (by decide)
theorem exacto_9_44 : pairOK_exacto t9 t44 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t44 (by decide)
theorem exacto_9_45 : pairOK_exacto t9 t45 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t45 (by decide)
theorem exacto_9_46 : pairOK_exacto t9 t46 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t46 (by decide)
theorem exacto_9_47 : pairOK_exacto t9 t47 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t47 (by decide)
theorem exacto_9_48 : pairOK_exacto t9 t48 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t48 (by decide)
theorem exacto_9_49 : pairOK_exacto t9 t49 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t49 (by decide)
theorem exacto_9_50 : pairOK_exacto t9 t50 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t50 (by decide)
theorem exacto_9_51 : pairOK_exacto t9 t51 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t51 (by decide)
theorem exacto_9_52 : pairOK_exacto t9 t52 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t52 (by decide)
theorem exacto_9_53 : pairOK_exacto t9 t53 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t53 (by decide)
theorem exacto_9_54 : pairOK_exacto t9 t54 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t54 (by decide)
theorem exacto_9_55 : pairOK_exacto t9 t55 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t55 (by decide)
theorem exacto_9_56 : pairOK_exacto t9 t56 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t56 (by decide)
theorem exacto_9_57 : pairOK_exacto t9 t57 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t57 (by decide)
theorem exacto_9_58 : pairOK_exacto t9 t58 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t58 (by decide)
theorem exacto_9_59 : pairOK_exacto t9 t59 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t59 (by decide)
theorem exacto_9_60 : pairOK_exacto t9 t60 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t60 (by decide)
theorem exacto_9_61 : pairOK_exacto t9 t61 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t61 (by decide)
theorem exacto_9_62 : pairOK_exacto t9 t62 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t62 (by decide)
theorem exacto_9_63 : pairOK_exacto t9 t63 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t63 (by decide)
theorem exacto_9_64 : pairOK_exacto t9 t64 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t64 (by decide)
theorem exacto_9_65 : pairOK_exacto t9 t65 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t65 (by decide)
theorem exacto_9_66 : pairOK_exacto t9 t66 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t66 (by decide)
theorem exacto_9_67 : pairOK_exacto t9 t67 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t67 (by decide)
theorem exacto_9_68 : pairOK_exacto t9 t68 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t68 (by decide)
theorem exacto_9_69 : pairOK_exacto t9 t69 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t69 (by decide)
theorem exacto_9_70 : pairOK_exacto t9 t70 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t70 (by decide)
theorem exacto_9_71 : pairOK_exacto t9 t71 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t71 (by decide)
theorem exacto_9_72 : pairOK_exacto t9 t72 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t72 (by decide)
theorem exacto_9_73 : pairOK_exacto t9 t73 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t73 (by decide)
theorem exacto_9_74 : pairOK_exacto t9 t74 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t74 (by decide)
theorem exacto_9_75 : pairOK_exacto t9 t75 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t75 (by decide)
theorem exacto_9_76 : pairOK_exacto t9 t76 = true :=
  pairOK_exacto_of_boxP bbox_t9 bbox_t76 (by decide)
theorem exacto_10_11 : pairOK_exacto t10 t11 = true :=
  pairOK_exacto_of_edgesP bbox_t10 bbox_t11 par_10_11 colf_10_11 (by decide)
theorem exacto_10_12 : pairOK_exacto t10 t12 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t12 (by decide)
theorem exacto_10_13 : pairOK_exacto t10 t13 = true :=
  pairOK_exacto_of_edgesP bbox_t10 bbox_t13 par_10_13 colf_10_13 (by decide)
theorem exacto_10_14 : pairOK_exacto t10 t14 = true :=
  pairOK_exacto_of_edgesP bbox_t10 bbox_t14 par_10_14 colf_10_14 (by decide)
theorem exacto_10_15 : pairOK_exacto t10 t15 = true :=
  pairOK_exacto_of_edgesP bbox_t10 bbox_t15 par_10_15 colf_10_15 (by decide)
theorem exacto_10_16 : pairOK_exacto t10 t16 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t16 (by decide)
theorem exacto_10_17 : pairOK_exacto t10 t17 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t17 (by decide)
theorem exacto_10_18 : pairOK_exacto t10 t18 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t18 (by decide)
theorem exacto_10_19 : pairOK_exacto t10 t19 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t19 (by decide)
theorem exacto_10_20 : pairOK_exacto t10 t20 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t20 (by decide)
theorem exacto_10_21 : pairOK_exacto t10 t21 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t21 (by decide)
theorem exacto_10_22 : pairOK_exacto t10 t22 = true :=
  pairOK_exacto_of_edgesP bbox_t10 bbox_t22 par_10_22 colf_10_22 (by decide)
theorem exacto_10_23 : pairOK_exacto t10 t23 = true :=
  pairOK_exacto_of_edgesP bbox_t10 bbox_t23 par_10_23 colf_10_23 (by decide)
theorem exacto_10_24 : pairOK_exacto t10 t24 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t24 (by decide)
theorem exacto_10_25 : pairOK_exacto t10 t25 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t25 (by decide)
theorem exacto_10_26 : pairOK_exacto t10 t26 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t26 (by decide)
theorem exacto_10_27 : pairOK_exacto t10 t27 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t27 (by decide)
theorem exacto_10_28 : pairOK_exacto t10 t28 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t28 (by decide)
theorem exacto_10_29 : pairOK_exacto t10 t29 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t29 (by decide)
theorem exacto_10_30 : pairOK_exacto t10 t30 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t30 (by decide)
theorem exacto_10_31 : pairOK_exacto t10 t31 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t31 (by decide)
theorem exacto_10_32 : pairOK_exacto t10 t32 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t32 (by decide)
theorem exacto_10_33 : pairOK_exacto t10 t33 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t33 (by decide)
theorem exacto_10_34 : pairOK_exacto t10 t34 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t34 (by decide)
theorem exacto_10_35 : pairOK_exacto t10 t35 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t35 (by decide)
theorem exacto_10_36 : pairOK_exacto t10 t36 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t36 (by decide)
theorem exacto_10_37 : pairOK_exacto t10 t37 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t37 (by decide)
theorem exacto_10_38 : pairOK_exacto t10 t38 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t38 (by decide)
theorem exacto_10_39 : pairOK_exacto t10 t39 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t39 (by decide)
theorem exacto_10_40 : pairOK_exacto t10 t40 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t40 (by decide)
theorem exacto_10_41 : pairOK_exacto t10 t41 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t41 (by decide)
theorem exacto_10_42 : pairOK_exacto t10 t42 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t42 (by decide)
theorem exacto_10_43 : pairOK_exacto t10 t43 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t43 (by decide)
theorem exacto_10_44 : pairOK_exacto t10 t44 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t44 (by decide)
theorem exacto_10_45 : pairOK_exacto t10 t45 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t45 (by decide)
theorem exacto_10_46 : pairOK_exacto t10 t46 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t46 (by decide)
theorem exacto_10_47 : pairOK_exacto t10 t47 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t47 (by decide)
theorem exacto_10_48 : pairOK_exacto t10 t48 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t48 (by decide)
theorem exacto_10_49 : pairOK_exacto t10 t49 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t49 (by decide)
theorem exacto_10_50 : pairOK_exacto t10 t50 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t50 (by decide)
theorem exacto_10_51 : pairOK_exacto t10 t51 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t51 (by decide)
theorem exacto_10_52 : pairOK_exacto t10 t52 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t52 (by decide)
theorem exacto_10_53 : pairOK_exacto t10 t53 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t53 (by decide)
theorem exacto_10_54 : pairOK_exacto t10 t54 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t54 (by decide)
theorem exacto_10_55 : pairOK_exacto t10 t55 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t55 (by decide)
theorem exacto_10_56 : pairOK_exacto t10 t56 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t56 (by decide)
theorem exacto_10_57 : pairOK_exacto t10 t57 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t57 (by decide)
theorem exacto_10_58 : pairOK_exacto t10 t58 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t58 (by decide)
theorem exacto_10_59 : pairOK_exacto t10 t59 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t59 (by decide)
theorem exacto_10_60 : pairOK_exacto t10 t60 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t60 (by decide)
theorem exacto_10_61 : pairOK_exacto t10 t61 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t61 (by decide)
theorem exacto_10_62 : pairOK_exacto t10 t62 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t62 (by decide)
theorem exacto_10_63 : pairOK_exacto t10 t63 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t63 (by decide)
theorem exacto_10_64 : pairOK_exacto t10 t64 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t64 (by decide)
theorem exacto_10_65 : pairOK_exacto t10 t65 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t65 (by decide)
theorem exacto_10_66 : pairOK_exacto t10 t66 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t66 (by decide)
theorem exacto_10_67 : pairOK_exacto t10 t67 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t67 (by decide)
theorem exacto_10_68 : pairOK_exacto t10 t68 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t68 (by decide)
theorem exacto_10_69 : pairOK_exacto t10 t69 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t69 (by decide)
theorem exacto_10_70 : pairOK_exacto t10 t70 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t70 (by decide)
theorem exacto_10_71 : pairOK_exacto t10 t71 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t71 (by decide)
theorem exacto_10_72 : pairOK_exacto t10 t72 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t72 (by decide)
theorem exacto_10_73 : pairOK_exacto t10 t73 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t73 (by decide)
theorem exacto_10_74 : pairOK_exacto t10 t74 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t74 (by decide)
theorem exacto_10_75 : pairOK_exacto t10 t75 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t75 (by decide)
theorem exacto_10_76 : pairOK_exacto t10 t76 = true :=
  pairOK_exacto_of_boxP bbox_t10 bbox_t76 (by decide)
theorem exacto_11_12 : pairOK_exacto t11 t12 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t12 (by decide)
theorem exacto_11_13 : pairOK_exacto t11 t13 = true :=
  pairOK_exacto_of_edgesP bbox_t11 bbox_t13 par_11_13 colf_11_13 (by decide)
theorem exacto_11_14 : pairOK_exacto t11 t14 = true :=
  pairOK_exacto_of_edgesP bbox_t11 bbox_t14 par_11_14 colf_11_14 (by decide)
theorem exacto_11_15 : pairOK_exacto t11 t15 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t15 (by decide)
theorem exacto_11_16 : pairOK_exacto t11 t16 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t16 (by decide)
theorem exacto_11_17 : pairOK_exacto t11 t17 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t17 (by decide)
theorem exacto_11_18 : pairOK_exacto t11 t18 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t18 (by decide)
theorem exacto_11_19 : pairOK_exacto t11 t19 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t19 (by decide)
theorem exacto_11_20 : pairOK_exacto t11 t20 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t20 (by decide)
theorem exacto_11_21 : pairOK_exacto t11 t21 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t21 (by decide)
theorem exacto_11_22 : pairOK_exacto t11 t22 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t22 (by decide)
theorem exacto_11_23 : pairOK_exacto t11 t23 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t23 (by decide)
theorem exacto_11_24 : pairOK_exacto t11 t24 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t24 (by decide)
theorem exacto_11_25 : pairOK_exacto t11 t25 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t25 (by decide)
theorem exacto_11_26 : pairOK_exacto t11 t26 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t26 (by decide)
theorem exacto_11_27 : pairOK_exacto t11 t27 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t27 (by decide)
theorem exacto_11_28 : pairOK_exacto t11 t28 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t28 (by decide)
theorem exacto_11_29 : pairOK_exacto t11 t29 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t29 (by decide)
theorem exacto_11_30 : pairOK_exacto t11 t30 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t30 (by decide)
theorem exacto_11_31 : pairOK_exacto t11 t31 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t31 (by decide)
theorem exacto_11_32 : pairOK_exacto t11 t32 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t32 (by decide)
theorem exacto_11_33 : pairOK_exacto t11 t33 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t33 (by decide)
theorem exacto_11_34 : pairOK_exacto t11 t34 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t34 (by decide)
theorem exacto_11_35 : pairOK_exacto t11 t35 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t35 (by decide)
theorem exacto_11_36 : pairOK_exacto t11 t36 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t36 (by decide)
theorem exacto_11_37 : pairOK_exacto t11 t37 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t37 (by decide)
theorem exacto_11_38 : pairOK_exacto t11 t38 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t38 (by decide)
theorem exacto_11_39 : pairOK_exacto t11 t39 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t39 (by decide)
theorem exacto_11_40 : pairOK_exacto t11 t40 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t40 (by decide)
theorem exacto_11_41 : pairOK_exacto t11 t41 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t41 (by decide)
theorem exacto_11_42 : pairOK_exacto t11 t42 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t42 (by decide)
theorem exacto_11_43 : pairOK_exacto t11 t43 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t43 (by decide)
theorem exacto_11_44 : pairOK_exacto t11 t44 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t44 (by decide)
theorem exacto_11_45 : pairOK_exacto t11 t45 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t45 (by decide)
theorem exacto_11_46 : pairOK_exacto t11 t46 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t46 (by decide)
theorem exacto_11_47 : pairOK_exacto t11 t47 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t47 (by decide)
theorem exacto_11_48 : pairOK_exacto t11 t48 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t48 (by decide)
theorem exacto_11_49 : pairOK_exacto t11 t49 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t49 (by decide)
theorem exacto_11_50 : pairOK_exacto t11 t50 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t50 (by decide)
theorem exacto_11_51 : pairOK_exacto t11 t51 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t51 (by decide)
theorem exacto_11_52 : pairOK_exacto t11 t52 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t52 (by decide)
theorem exacto_11_53 : pairOK_exacto t11 t53 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t53 (by decide)
theorem exacto_11_54 : pairOK_exacto t11 t54 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t54 (by decide)
theorem exacto_11_55 : pairOK_exacto t11 t55 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t55 (by decide)
theorem exacto_11_56 : pairOK_exacto t11 t56 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t56 (by decide)
theorem exacto_11_57 : pairOK_exacto t11 t57 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t57 (by decide)
theorem exacto_11_58 : pairOK_exacto t11 t58 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t58 (by decide)
theorem exacto_11_59 : pairOK_exacto t11 t59 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t59 (by decide)
theorem exacto_11_60 : pairOK_exacto t11 t60 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t60 (by decide)
theorem exacto_11_61 : pairOK_exacto t11 t61 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t61 (by decide)
theorem exacto_11_62 : pairOK_exacto t11 t62 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t62 (by decide)
theorem exacto_11_63 : pairOK_exacto t11 t63 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t63 (by decide)
theorem exacto_11_64 : pairOK_exacto t11 t64 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t64 (by decide)
theorem exacto_11_65 : pairOK_exacto t11 t65 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t65 (by decide)
theorem exacto_11_66 : pairOK_exacto t11 t66 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t66 (by decide)
theorem exacto_11_67 : pairOK_exacto t11 t67 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t67 (by decide)
theorem exacto_11_68 : pairOK_exacto t11 t68 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t68 (by decide)
theorem exacto_11_69 : pairOK_exacto t11 t69 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t69 (by decide)
theorem exacto_11_70 : pairOK_exacto t11 t70 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t70 (by decide)
theorem exacto_11_71 : pairOK_exacto t11 t71 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t71 (by decide)
theorem exacto_11_72 : pairOK_exacto t11 t72 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t72 (by decide)
theorem exacto_11_73 : pairOK_exacto t11 t73 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t73 (by decide)
theorem exacto_11_74 : pairOK_exacto t11 t74 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t74 (by decide)
theorem exacto_11_75 : pairOK_exacto t11 t75 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t75 (by decide)
theorem exacto_11_76 : pairOK_exacto t11 t76 = true :=
  pairOK_exacto_of_boxP bbox_t11 bbox_t76 (by decide)
theorem exacto_12_13 : pairOK_exacto t12 t13 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t13 (by decide)
theorem exacto_12_14 : pairOK_exacto t12 t14 = true :=
  pairOK_exacto_of_edgesP bbox_t12 bbox_t14 par_12_14 colf_12_14 (by decide)
theorem exacto_12_15 : pairOK_exacto t12 t15 = true :=
  pairOK_exacto_of_edgesP bbox_t12 bbox_t15 par_12_15 colf_12_15 (by decide)
theorem exacto_12_16 : pairOK_exacto t12 t16 = true :=
  pairOK_exacto_of_edgesP bbox_t12 bbox_t16 par_12_16 colf_12_16 (by decide)
theorem exacto_12_17 : pairOK_exacto t12 t17 = true :=
  pairOK_exacto_of_edgesP bbox_t12 bbox_t17 par_12_17 colf_12_17 (by decide)
theorem exacto_12_18 : pairOK_exacto t12 t18 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t18 (by decide)
theorem exacto_12_19 : pairOK_exacto t12 t19 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t19 (by decide)
theorem exacto_12_20 : pairOK_exacto t12 t20 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t20 (by decide)
theorem exacto_12_21 : pairOK_exacto t12 t21 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t21 (by decide)
theorem exacto_12_22 : pairOK_exacto t12 t22 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t22 (by decide)
theorem exacto_12_23 : pairOK_exacto t12 t23 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t23 (by decide)
theorem exacto_12_24 : pairOK_exacto t12 t24 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t24 (by decide)
theorem exacto_12_25 : pairOK_exacto t12 t25 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t25 (by decide)
theorem exacto_12_26 : pairOK_exacto t12 t26 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t26 (by decide)
theorem exacto_12_27 : pairOK_exacto t12 t27 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t27 (by decide)
theorem exacto_12_28 : pairOK_exacto t12 t28 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t28 (by decide)
theorem exacto_12_29 : pairOK_exacto t12 t29 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t29 (by decide)
theorem exacto_12_30 : pairOK_exacto t12 t30 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t30 (by decide)
theorem exacto_12_31 : pairOK_exacto t12 t31 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t31 (by decide)
theorem exacto_12_32 : pairOK_exacto t12 t32 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t32 (by decide)
theorem exacto_12_33 : pairOK_exacto t12 t33 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t33 (by decide)
theorem exacto_12_34 : pairOK_exacto t12 t34 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t34 (by decide)
theorem exacto_12_35 : pairOK_exacto t12 t35 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t35 (by decide)
theorem exacto_12_36 : pairOK_exacto t12 t36 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t36 (by decide)
theorem exacto_12_37 : pairOK_exacto t12 t37 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t37 (by decide)
theorem exacto_12_38 : pairOK_exacto t12 t38 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t38 (by decide)
theorem exacto_12_39 : pairOK_exacto t12 t39 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t39 (by decide)
theorem exacto_12_40 : pairOK_exacto t12 t40 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t40 (by decide)
theorem exacto_12_41 : pairOK_exacto t12 t41 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t41 (by decide)
theorem exacto_12_42 : pairOK_exacto t12 t42 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t42 (by decide)
theorem exacto_12_43 : pairOK_exacto t12 t43 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t43 (by decide)
theorem exacto_12_44 : pairOK_exacto t12 t44 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t44 (by decide)
theorem exacto_12_45 : pairOK_exacto t12 t45 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t45 (by decide)
theorem exacto_12_46 : pairOK_exacto t12 t46 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t46 (by decide)
theorem exacto_12_47 : pairOK_exacto t12 t47 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t47 (by decide)
theorem exacto_12_48 : pairOK_exacto t12 t48 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t48 (by decide)
theorem exacto_12_49 : pairOK_exacto t12 t49 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t49 (by decide)
theorem exacto_12_50 : pairOK_exacto t12 t50 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t50 (by decide)
theorem exacto_12_51 : pairOK_exacto t12 t51 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t51 (by decide)
theorem exacto_12_52 : pairOK_exacto t12 t52 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t52 (by decide)
theorem exacto_12_53 : pairOK_exacto t12 t53 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t53 (by decide)
theorem exacto_12_54 : pairOK_exacto t12 t54 = true :=
  pairOK_exacto_of_edgesP bbox_t12 bbox_t54 par_12_54 colf_12_54 (by decide)
theorem exacto_12_55 : pairOK_exacto t12 t55 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t55 (by decide)
theorem exacto_12_56 : pairOK_exacto t12 t56 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t56 (by decide)
theorem exacto_12_57 : pairOK_exacto t12 t57 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t57 (by decide)
theorem exacto_12_58 : pairOK_exacto t12 t58 = true :=
  pairOK_exacto_of_edgesP bbox_t12 bbox_t58 par_12_58 colf_12_58 (by decide)
theorem exacto_12_59 : pairOK_exacto t12 t59 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t59 (by decide)
theorem exacto_12_60 : pairOK_exacto t12 t60 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t60 (by decide)
theorem exacto_12_61 : pairOK_exacto t12 t61 = true :=
  pairOK_exacto_of_edgesP bbox_t12 bbox_t61 par_12_61 colf_12_61 (by decide)
theorem exacto_12_62 : pairOK_exacto t12 t62 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t62 (by decide)
theorem exacto_12_63 : pairOK_exacto t12 t63 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t63 (by decide)
theorem exacto_12_64 : pairOK_exacto t12 t64 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t64 (by decide)
theorem exacto_12_65 : pairOK_exacto t12 t65 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t65 (by decide)
theorem exacto_12_66 : pairOK_exacto t12 t66 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t66 (by decide)
theorem exacto_12_67 : pairOK_exacto t12 t67 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t67 (by decide)
theorem exacto_12_68 : pairOK_exacto t12 t68 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t68 (by decide)
theorem exacto_12_69 : pairOK_exacto t12 t69 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t69 (by decide)
theorem exacto_12_70 : pairOK_exacto t12 t70 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t70 (by decide)
theorem exacto_12_71 : pairOK_exacto t12 t71 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t71 (by decide)
theorem exacto_12_72 : pairOK_exacto t12 t72 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t72 (by decide)
theorem exacto_12_73 : pairOK_exacto t12 t73 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t73 (by decide)
theorem exacto_12_74 : pairOK_exacto t12 t74 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t74 (by decide)
theorem exacto_12_75 : pairOK_exacto t12 t75 = true :=
  pairOK_exacto_of_boxP bbox_t12 bbox_t75 (by decide)
theorem exacto_12_76 : pairOK_exacto t12 t76 = true :=
  pairOK_exacto_of_edgesP bbox_t12 bbox_t76 par_12_76 colf_12_76 (by decide)
theorem exacto_13_14 : pairOK_exacto t13 t14 = true :=
  pairOK_exacto_of_edgesP bbox_t13 bbox_t14 par_13_14 colf_13_14 (by decide)
theorem exacto_13_15 : pairOK_exacto t13 t15 = true :=
  pairOK_exacto_of_edgesP bbox_t13 bbox_t15 par_13_15 colf_13_15 (by decide)
theorem exacto_13_16 : pairOK_exacto t13 t16 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t16 (by decide)
theorem exacto_13_17 : pairOK_exacto t13 t17 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t17 (by decide)
theorem exacto_13_18 : pairOK_exacto t13 t18 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t18 (by decide)
theorem exacto_13_19 : pairOK_exacto t13 t19 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t19 (by decide)
theorem exacto_13_20 : pairOK_exacto t13 t20 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t20 (by decide)
theorem exacto_13_21 : pairOK_exacto t13 t21 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t21 (by decide)
theorem exacto_13_22 : pairOK_exacto t13 t22 = true :=
  pairOK_exacto_of_edgesP bbox_t13 bbox_t22 par_13_22 colf_13_22 (by decide)
theorem exacto_13_23 : pairOK_exacto t13 t23 = true :=
  pairOK_exacto_of_edgesP bbox_t13 bbox_t23 par_13_23 colf_13_23 (by decide)
theorem exacto_13_24 : pairOK_exacto t13 t24 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t24 (by decide)
theorem exacto_13_25 : pairOK_exacto t13 t25 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t25 (by decide)
theorem exacto_13_26 : pairOK_exacto t13 t26 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t26 (by decide)
theorem exacto_13_27 : pairOK_exacto t13 t27 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t27 (by decide)
theorem exacto_13_28 : pairOK_exacto t13 t28 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t28 (by decide)
theorem exacto_13_29 : pairOK_exacto t13 t29 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t29 (by decide)
theorem exacto_13_30 : pairOK_exacto t13 t30 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t30 (by decide)
theorem exacto_13_31 : pairOK_exacto t13 t31 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t31 (by decide)
theorem exacto_13_32 : pairOK_exacto t13 t32 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t32 (by decide)
theorem exacto_13_33 : pairOK_exacto t13 t33 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t33 (by decide)
theorem exacto_13_34 : pairOK_exacto t13 t34 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t34 (by decide)
theorem exacto_13_35 : pairOK_exacto t13 t35 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t35 (by decide)
theorem exacto_13_36 : pairOK_exacto t13 t36 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t36 (by decide)
theorem exacto_13_37 : pairOK_exacto t13 t37 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t37 (by decide)
theorem exacto_13_38 : pairOK_exacto t13 t38 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t38 (by decide)
theorem exacto_13_39 : pairOK_exacto t13 t39 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t39 (by decide)
theorem exacto_13_40 : pairOK_exacto t13 t40 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t40 (by decide)
theorem exacto_13_41 : pairOK_exacto t13 t41 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t41 (by decide)
theorem exacto_13_42 : pairOK_exacto t13 t42 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t42 (by decide)
theorem exacto_13_43 : pairOK_exacto t13 t43 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t43 (by decide)
theorem exacto_13_44 : pairOK_exacto t13 t44 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t44 (by decide)
theorem exacto_13_45 : pairOK_exacto t13 t45 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t45 (by decide)
theorem exacto_13_46 : pairOK_exacto t13 t46 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t46 (by decide)
theorem exacto_13_47 : pairOK_exacto t13 t47 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t47 (by decide)
theorem exacto_13_48 : pairOK_exacto t13 t48 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t48 (by decide)
theorem exacto_13_49 : pairOK_exacto t13 t49 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t49 (by decide)
theorem exacto_13_50 : pairOK_exacto t13 t50 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t50 (by decide)
theorem exacto_13_51 : pairOK_exacto t13 t51 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t51 (by decide)
theorem exacto_13_52 : pairOK_exacto t13 t52 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t52 (by decide)
theorem exacto_13_53 : pairOK_exacto t13 t53 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t53 (by decide)
theorem exacto_13_54 : pairOK_exacto t13 t54 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t54 (by decide)
theorem exacto_13_55 : pairOK_exacto t13 t55 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t55 (by decide)
theorem exacto_13_56 : pairOK_exacto t13 t56 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t56 (by decide)
theorem exacto_13_57 : pairOK_exacto t13 t57 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t57 (by decide)
theorem exacto_13_58 : pairOK_exacto t13 t58 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t58 (by decide)
theorem exacto_13_59 : pairOK_exacto t13 t59 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t59 (by decide)
theorem exacto_13_60 : pairOK_exacto t13 t60 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t60 (by decide)
theorem exacto_13_61 : pairOK_exacto t13 t61 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t61 (by decide)
theorem exacto_13_62 : pairOK_exacto t13 t62 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t62 (by decide)
theorem exacto_13_63 : pairOK_exacto t13 t63 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t63 (by decide)
theorem exacto_13_64 : pairOK_exacto t13 t64 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t64 (by decide)
theorem exacto_13_65 : pairOK_exacto t13 t65 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t65 (by decide)
theorem exacto_13_66 : pairOK_exacto t13 t66 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t66 (by decide)
theorem exacto_13_67 : pairOK_exacto t13 t67 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t67 (by decide)
theorem exacto_13_68 : pairOK_exacto t13 t68 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t68 (by decide)
theorem exacto_13_69 : pairOK_exacto t13 t69 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t69 (by decide)
theorem exacto_13_70 : pairOK_exacto t13 t70 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t70 (by decide)
theorem exacto_13_71 : pairOK_exacto t13 t71 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t71 (by decide)
theorem exacto_13_72 : pairOK_exacto t13 t72 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t72 (by decide)
theorem exacto_13_73 : pairOK_exacto t13 t73 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t73 (by decide)
theorem exacto_13_74 : pairOK_exacto t13 t74 = true :=
  pairOK_exacto_of_boxP bbox_t13 bbox_t74 (by decide)
theorem exacto_13_75 : pairOK_exacto t13 t75 = true :=
  pairOK_exacto_of_edgesP bbox_t13 bbox_t75 par_13_75 colf_13_75 (by decide)
theorem exacto_13_76 : pairOK_exacto t13 t76 = true :=
  pairOK_exacto_of_edgesP bbox_t13 bbox_t76 par_13_76 colf_13_76 (by decide)
theorem exacto_14_15 : pairOK_exacto t14 t15 = true :=
  pairOK_exacto_of_edgesP bbox_t14 bbox_t15 par_14_15 colf_14_15 (by decide)
theorem exacto_14_16 : pairOK_exacto t14 t16 = true :=
  pairOK_exacto_of_edgesP bbox_t14 bbox_t16 par_14_16 colf_14_16 (by decide)
theorem exacto_14_17 : pairOK_exacto t14 t17 = true :=
  pairOK_exacto_of_edgesP bbox_t14 bbox_t17 par_14_17 colf_14_17 (by decide)
theorem exacto_14_18 : pairOK_exacto t14 t18 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t18 (by decide)
theorem exacto_14_19 : pairOK_exacto t14 t19 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t19 (by decide)
theorem exacto_14_20 : pairOK_exacto t14 t20 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t20 (by decide)
theorem exacto_14_21 : pairOK_exacto t14 t21 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t21 (by decide)
theorem exacto_14_22 : pairOK_exacto t14 t22 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t22 (by decide)
theorem exacto_14_23 : pairOK_exacto t14 t23 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t23 (by decide)
theorem exacto_14_24 : pairOK_exacto t14 t24 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t24 (by decide)
theorem exacto_14_25 : pairOK_exacto t14 t25 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t25 (by decide)
theorem exacto_14_26 : pairOK_exacto t14 t26 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t26 (by decide)
theorem exacto_14_27 : pairOK_exacto t14 t27 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t27 (by decide)
theorem exacto_14_28 : pairOK_exacto t14 t28 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t28 (by decide)
theorem exacto_14_29 : pairOK_exacto t14 t29 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t29 (by decide)
theorem exacto_14_30 : pairOK_exacto t14 t30 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t30 (by decide)
theorem exacto_14_31 : pairOK_exacto t14 t31 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t31 (by decide)
theorem exacto_14_32 : pairOK_exacto t14 t32 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t32 (by decide)
theorem exacto_14_33 : pairOK_exacto t14 t33 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t33 (by decide)
theorem exacto_14_34 : pairOK_exacto t14 t34 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t34 (by decide)
theorem exacto_14_35 : pairOK_exacto t14 t35 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t35 (by decide)
theorem exacto_14_36 : pairOK_exacto t14 t36 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t36 (by decide)
theorem exacto_14_37 : pairOK_exacto t14 t37 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t37 (by decide)
theorem exacto_14_38 : pairOK_exacto t14 t38 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t38 (by decide)
theorem exacto_14_39 : pairOK_exacto t14 t39 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t39 (by decide)
theorem exacto_14_40 : pairOK_exacto t14 t40 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t40 (by decide)
theorem exacto_14_41 : pairOK_exacto t14 t41 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t41 (by decide)
theorem exacto_14_42 : pairOK_exacto t14 t42 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t42 (by decide)
theorem exacto_14_43 : pairOK_exacto t14 t43 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t43 (by decide)
theorem exacto_14_44 : pairOK_exacto t14 t44 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t44 (by decide)
theorem exacto_14_45 : pairOK_exacto t14 t45 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t45 (by decide)
theorem exacto_14_46 : pairOK_exacto t14 t46 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t46 (by decide)
theorem exacto_14_47 : pairOK_exacto t14 t47 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t47 (by decide)
theorem exacto_14_48 : pairOK_exacto t14 t48 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t48 (by decide)
theorem exacto_14_49 : pairOK_exacto t14 t49 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t49 (by decide)
theorem exacto_14_50 : pairOK_exacto t14 t50 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t50 (by decide)
theorem exacto_14_51 : pairOK_exacto t14 t51 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t51 (by decide)
theorem exacto_14_52 : pairOK_exacto t14 t52 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t52 (by decide)
theorem exacto_14_53 : pairOK_exacto t14 t53 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t53 (by decide)
theorem exacto_14_54 : pairOK_exacto t14 t54 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t54 (by decide)
theorem exacto_14_55 : pairOK_exacto t14 t55 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t55 (by decide)
theorem exacto_14_56 : pairOK_exacto t14 t56 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t56 (by decide)
theorem exacto_14_57 : pairOK_exacto t14 t57 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t57 (by decide)
theorem exacto_14_58 : pairOK_exacto t14 t58 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t58 (by decide)
theorem exacto_14_59 : pairOK_exacto t14 t59 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t59 (by decide)
theorem exacto_14_60 : pairOK_exacto t14 t60 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t60 (by decide)
theorem exacto_14_61 : pairOK_exacto t14 t61 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t61 (by decide)
theorem exacto_14_62 : pairOK_exacto t14 t62 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t62 (by decide)
theorem exacto_14_63 : pairOK_exacto t14 t63 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t63 (by decide)
theorem exacto_14_64 : pairOK_exacto t14 t64 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t64 (by decide)
theorem exacto_14_65 : pairOK_exacto t14 t65 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t65 (by decide)
theorem exacto_14_66 : pairOK_exacto t14 t66 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t66 (by decide)
theorem exacto_14_67 : pairOK_exacto t14 t67 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t67 (by decide)
theorem exacto_14_68 : pairOK_exacto t14 t68 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t68 (by decide)
theorem exacto_14_69 : pairOK_exacto t14 t69 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t69 (by decide)
theorem exacto_14_70 : pairOK_exacto t14 t70 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t70 (by decide)
theorem exacto_14_71 : pairOK_exacto t14 t71 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t71 (by decide)
theorem exacto_14_72 : pairOK_exacto t14 t72 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t72 (by decide)
theorem exacto_14_73 : pairOK_exacto t14 t73 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t73 (by decide)
theorem exacto_14_74 : pairOK_exacto t14 t74 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t74 (by decide)
theorem exacto_14_75 : pairOK_exacto t14 t75 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t75 (by decide)
theorem exacto_14_76 : pairOK_exacto t14 t76 = true :=
  pairOK_exacto_of_boxP bbox_t14 bbox_t76 (by decide)
theorem exacto_15_16 : pairOK_exacto t15 t16 = true :=
  pairOK_exacto_of_edgesP bbox_t15 bbox_t16 par_15_16 colf_15_16 (by decide)
theorem exacto_15_17 : pairOK_exacto t15 t17 = true :=
  pairOK_exacto_of_edgesP bbox_t15 bbox_t17 par_15_17 colf_15_17 (by decide)
theorem exacto_15_18 : pairOK_exacto t15 t18 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t18 (by decide)
theorem exacto_15_19 : pairOK_exacto t15 t19 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t19 (by decide)
theorem exacto_15_20 : pairOK_exacto t15 t20 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t20 (by decide)
theorem exacto_15_21 : pairOK_exacto t15 t21 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t21 (by decide)
theorem exacto_15_22 : pairOK_exacto t15 t22 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t22 (by decide)
theorem exacto_15_23 : pairOK_exacto t15 t23 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t23 (by decide)
theorem exacto_15_24 : pairOK_exacto t15 t24 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t24 (by decide)
theorem exacto_15_25 : pairOK_exacto t15 t25 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t25 (by decide)
theorem exacto_15_26 : pairOK_exacto t15 t26 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t26 (by decide)
theorem exacto_15_27 : pairOK_exacto t15 t27 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t27 (by decide)
theorem exacto_15_28 : pairOK_exacto t15 t28 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t28 (by decide)
theorem exacto_15_29 : pairOK_exacto t15 t29 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t29 (by decide)
theorem exacto_15_30 : pairOK_exacto t15 t30 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t30 (by decide)
theorem exacto_15_31 : pairOK_exacto t15 t31 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t31 (by decide)
theorem exacto_15_32 : pairOK_exacto t15 t32 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t32 (by decide)
theorem exacto_15_33 : pairOK_exacto t15 t33 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t33 (by decide)
theorem exacto_15_34 : pairOK_exacto t15 t34 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t34 (by decide)
theorem exacto_15_35 : pairOK_exacto t15 t35 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t35 (by decide)
theorem exacto_15_36 : pairOK_exacto t15 t36 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t36 (by decide)
theorem exacto_15_37 : pairOK_exacto t15 t37 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t37 (by decide)
theorem exacto_15_38 : pairOK_exacto t15 t38 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t38 (by decide)
theorem exacto_15_39 : pairOK_exacto t15 t39 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t39 (by decide)
theorem exacto_15_40 : pairOK_exacto t15 t40 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t40 (by decide)
theorem exacto_15_41 : pairOK_exacto t15 t41 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t41 (by decide)
theorem exacto_15_42 : pairOK_exacto t15 t42 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t42 (by decide)
theorem exacto_15_43 : pairOK_exacto t15 t43 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t43 (by decide)
theorem exacto_15_44 : pairOK_exacto t15 t44 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t44 (by decide)
theorem exacto_15_45 : pairOK_exacto t15 t45 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t45 (by decide)
theorem exacto_15_46 : pairOK_exacto t15 t46 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t46 (by decide)
theorem exacto_15_47 : pairOK_exacto t15 t47 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t47 (by decide)
theorem exacto_15_48 : pairOK_exacto t15 t48 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t48 (by decide)
theorem exacto_15_49 : pairOK_exacto t15 t49 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t49 (by decide)
theorem exacto_15_50 : pairOK_exacto t15 t50 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t50 (by decide)
theorem exacto_15_51 : pairOK_exacto t15 t51 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t51 (by decide)
theorem exacto_15_52 : pairOK_exacto t15 t52 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t52 (by decide)
theorem exacto_15_53 : pairOK_exacto t15 t53 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t53 (by decide)
theorem exacto_15_54 : pairOK_exacto t15 t54 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t54 (by decide)
theorem exacto_15_55 : pairOK_exacto t15 t55 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t55 (by decide)
theorem exacto_15_56 : pairOK_exacto t15 t56 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t56 (by decide)
theorem exacto_15_57 : pairOK_exacto t15 t57 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t57 (by decide)
theorem exacto_15_58 : pairOK_exacto t15 t58 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t58 (by decide)
theorem exacto_15_59 : pairOK_exacto t15 t59 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t59 (by decide)
theorem exacto_15_60 : pairOK_exacto t15 t60 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t60 (by decide)
theorem exacto_15_61 : pairOK_exacto t15 t61 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t61 (by decide)
theorem exacto_15_62 : pairOK_exacto t15 t62 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t62 (by decide)
theorem exacto_15_63 : pairOK_exacto t15 t63 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t63 (by decide)
theorem exacto_15_64 : pairOK_exacto t15 t64 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t64 (by decide)
theorem exacto_15_65 : pairOK_exacto t15 t65 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t65 (by decide)
theorem exacto_15_66 : pairOK_exacto t15 t66 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t66 (by decide)
theorem exacto_15_67 : pairOK_exacto t15 t67 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t67 (by decide)
theorem exacto_15_68 : pairOK_exacto t15 t68 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t68 (by decide)
theorem exacto_15_69 : pairOK_exacto t15 t69 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t69 (by decide)
theorem exacto_15_70 : pairOK_exacto t15 t70 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t70 (by decide)
theorem exacto_15_71 : pairOK_exacto t15 t71 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t71 (by decide)
theorem exacto_15_72 : pairOK_exacto t15 t72 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t72 (by decide)
theorem exacto_15_73 : pairOK_exacto t15 t73 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t73 (by decide)
theorem exacto_15_74 : pairOK_exacto t15 t74 = true :=
  pairOK_exacto_of_boxP bbox_t15 bbox_t74 (by decide)
theorem exacto_15_75 : pairOK_exacto t15 t75 = true :=
  pairOK_exacto_of_edgesP bbox_t15 bbox_t75 par_15_75 colf_15_75 (by decide)
theorem exacto_15_76 : pairOK_exacto t15 t76 = true :=
  pairOK_exacto_of_edgesP bbox_t15 bbox_t76 par_15_76 colf_15_76 (by decide)
theorem exacto_16_17 : pairOK_exacto t16 t17 = true :=
  pairOK_exacto_of_edgesP bbox_t16 bbox_t17 par_16_17 colf_16_17 (by decide)
theorem exacto_16_18 : pairOK_exacto t16 t18 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t18 (by decide)
theorem exacto_16_19 : pairOK_exacto t16 t19 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t19 (by decide)
theorem exacto_16_20 : pairOK_exacto t16 t20 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t20 (by decide)
theorem exacto_16_21 : pairOK_exacto t16 t21 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t21 (by decide)
theorem exacto_16_22 : pairOK_exacto t16 t22 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t22 (by decide)
theorem exacto_16_23 : pairOK_exacto t16 t23 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t23 (by decide)
theorem exacto_16_24 : pairOK_exacto t16 t24 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t24 (by decide)
theorem exacto_16_25 : pairOK_exacto t16 t25 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t25 (by decide)
theorem exacto_16_26 : pairOK_exacto t16 t26 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t26 (by decide)
theorem exacto_16_27 : pairOK_exacto t16 t27 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t27 (by decide)
theorem exacto_16_28 : pairOK_exacto t16 t28 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t28 (by decide)
theorem exacto_16_29 : pairOK_exacto t16 t29 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t29 (by decide)
theorem exacto_16_30 : pairOK_exacto t16 t30 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t30 (by decide)
theorem exacto_16_31 : pairOK_exacto t16 t31 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t31 (by decide)
theorem exacto_16_32 : pairOK_exacto t16 t32 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t32 (by decide)
theorem exacto_16_33 : pairOK_exacto t16 t33 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t33 (by decide)
theorem exacto_16_34 : pairOK_exacto t16 t34 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t34 (by decide)
theorem exacto_16_35 : pairOK_exacto t16 t35 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t35 (by decide)
theorem exacto_16_36 : pairOK_exacto t16 t36 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t36 (by decide)
theorem exacto_16_37 : pairOK_exacto t16 t37 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t37 (by decide)
theorem exacto_16_38 : pairOK_exacto t16 t38 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t38 (by decide)
theorem exacto_16_39 : pairOK_exacto t16 t39 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t39 (by decide)
theorem exacto_16_40 : pairOK_exacto t16 t40 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t40 (by decide)
theorem exacto_16_41 : pairOK_exacto t16 t41 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t41 (by decide)
theorem exacto_16_42 : pairOK_exacto t16 t42 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t42 (by decide)
theorem exacto_16_43 : pairOK_exacto t16 t43 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t43 (by decide)
theorem exacto_16_44 : pairOK_exacto t16 t44 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t44 (by decide)
theorem exacto_16_45 : pairOK_exacto t16 t45 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t45 (by decide)
theorem exacto_16_46 : pairOK_exacto t16 t46 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t46 (by decide)
theorem exacto_16_47 : pairOK_exacto t16 t47 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t47 (by decide)
theorem exacto_16_48 : pairOK_exacto t16 t48 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t48 (by decide)
theorem exacto_16_49 : pairOK_exacto t16 t49 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t49 (by decide)
theorem exacto_16_50 : pairOK_exacto t16 t50 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t50 (by decide)
theorem exacto_16_51 : pairOK_exacto t16 t51 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t51 (by decide)
theorem exacto_16_52 : pairOK_exacto t16 t52 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t52 (by decide)
theorem exacto_16_53 : pairOK_exacto t16 t53 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t53 (by decide)
theorem exacto_16_54 : pairOK_exacto t16 t54 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t54 (by decide)
theorem exacto_16_55 : pairOK_exacto t16 t55 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t55 (by decide)
theorem exacto_16_56 : pairOK_exacto t16 t56 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t56 (by decide)
theorem exacto_16_57 : pairOK_exacto t16 t57 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t57 (by decide)
theorem exacto_16_58 : pairOK_exacto t16 t58 = true :=
  pairOK_exacto_of_edgesP bbox_t16 bbox_t58 par_16_58 colf_16_58 (by decide)
theorem exacto_16_59 : pairOK_exacto t16 t59 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t59 (by decide)
theorem exacto_16_60 : pairOK_exacto t16 t60 = true :=
  pairOK_exacto_of_edgesP bbox_t16 bbox_t60 par_16_60 colf_16_60 (by decide)
theorem exacto_16_61 : pairOK_exacto t16 t61 = true :=
  pairOK_exacto_of_edgesP bbox_t16 bbox_t61 par_16_61 colf_16_61 (by decide)
theorem exacto_16_62 : pairOK_exacto t16 t62 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t62 (by decide)
theorem exacto_16_63 : pairOK_exacto t16 t63 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t63 (by decide)
theorem exacto_16_64 : pairOK_exacto t16 t64 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t64 (by decide)
theorem exacto_16_65 : pairOK_exacto t16 t65 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t65 (by decide)
theorem exacto_16_66 : pairOK_exacto t16 t66 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t66 (by decide)
theorem exacto_16_67 : pairOK_exacto t16 t67 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t67 (by decide)
theorem exacto_16_68 : pairOK_exacto t16 t68 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t68 (by decide)
theorem exacto_16_69 : pairOK_exacto t16 t69 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t69 (by decide)
theorem exacto_16_70 : pairOK_exacto t16 t70 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t70 (by decide)
theorem exacto_16_71 : pairOK_exacto t16 t71 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t71 (by decide)
theorem exacto_16_72 : pairOK_exacto t16 t72 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t72 (by decide)
theorem exacto_16_73 : pairOK_exacto t16 t73 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t73 (by decide)
theorem exacto_16_74 : pairOK_exacto t16 t74 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t74 (by decide)
theorem exacto_16_75 : pairOK_exacto t16 t75 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t75 (by decide)
theorem exacto_16_76 : pairOK_exacto t16 t76 = true :=
  pairOK_exacto_of_boxP bbox_t16 bbox_t76 (by decide)
theorem exacto_17_18 : pairOK_exacto t17 t18 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t18 (by decide)
theorem exacto_17_19 : pairOK_exacto t17 t19 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t19 (by decide)
theorem exacto_17_20 : pairOK_exacto t17 t20 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t20 (by decide)
theorem exacto_17_21 : pairOK_exacto t17 t21 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t21 (by decide)
theorem exacto_17_22 : pairOK_exacto t17 t22 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t22 (by decide)
theorem exacto_17_23 : pairOK_exacto t17 t23 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t23 (by decide)
theorem exacto_17_24 : pairOK_exacto t17 t24 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t24 (by decide)
theorem exacto_17_25 : pairOK_exacto t17 t25 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t25 (by decide)
theorem exacto_17_26 : pairOK_exacto t17 t26 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t26 (by decide)
theorem exacto_17_27 : pairOK_exacto t17 t27 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t27 (by decide)
theorem exacto_17_28 : pairOK_exacto t17 t28 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t28 (by decide)
theorem exacto_17_29 : pairOK_exacto t17 t29 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t29 (by decide)
theorem exacto_17_30 : pairOK_exacto t17 t30 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t30 (by decide)
theorem exacto_17_31 : pairOK_exacto t17 t31 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t31 (by decide)
theorem exacto_17_32 : pairOK_exacto t17 t32 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t32 (by decide)
theorem exacto_17_33 : pairOK_exacto t17 t33 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t33 (by decide)
theorem exacto_17_34 : pairOK_exacto t17 t34 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t34 (by decide)
theorem exacto_17_35 : pairOK_exacto t17 t35 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t35 (by decide)
theorem exacto_17_36 : pairOK_exacto t17 t36 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t36 (by decide)
theorem exacto_17_37 : pairOK_exacto t17 t37 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t37 (by decide)
theorem exacto_17_38 : pairOK_exacto t17 t38 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t38 (by decide)
theorem exacto_17_39 : pairOK_exacto t17 t39 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t39 (by decide)
theorem exacto_17_40 : pairOK_exacto t17 t40 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t40 (by decide)
theorem exacto_17_41 : pairOK_exacto t17 t41 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t41 (by decide)
theorem exacto_17_42 : pairOK_exacto t17 t42 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t42 (by decide)
theorem exacto_17_43 : pairOK_exacto t17 t43 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t43 (by decide)
theorem exacto_17_44 : pairOK_exacto t17 t44 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t44 (by decide)
theorem exacto_17_45 : pairOK_exacto t17 t45 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t45 (by decide)
theorem exacto_17_46 : pairOK_exacto t17 t46 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t46 (by decide)
theorem exacto_17_47 : pairOK_exacto t17 t47 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t47 (by decide)
theorem exacto_17_48 : pairOK_exacto t17 t48 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t48 (by decide)
theorem exacto_17_49 : pairOK_exacto t17 t49 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t49 (by decide)
theorem exacto_17_50 : pairOK_exacto t17 t50 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t50 (by decide)
theorem exacto_17_51 : pairOK_exacto t17 t51 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t51 (by decide)
theorem exacto_17_52 : pairOK_exacto t17 t52 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t52 (by decide)
theorem exacto_17_53 : pairOK_exacto t17 t53 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t53 (by decide)
theorem exacto_17_54 : pairOK_exacto t17 t54 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t54 (by decide)
theorem exacto_17_55 : pairOK_exacto t17 t55 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t55 (by decide)
theorem exacto_17_56 : pairOK_exacto t17 t56 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t56 (by decide)
theorem exacto_17_57 : pairOK_exacto t17 t57 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t57 (by decide)
theorem exacto_17_58 : pairOK_exacto t17 t58 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t58 (by decide)
theorem exacto_17_59 : pairOK_exacto t17 t59 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t59 (by decide)
theorem exacto_17_60 : pairOK_exacto t17 t60 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t60 (by decide)
theorem exacto_17_61 : pairOK_exacto t17 t61 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t61 (by decide)
theorem exacto_17_62 : pairOK_exacto t17 t62 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t62 (by decide)
theorem exacto_17_63 : pairOK_exacto t17 t63 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t63 (by decide)
theorem exacto_17_64 : pairOK_exacto t17 t64 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t64 (by decide)
theorem exacto_17_65 : pairOK_exacto t17 t65 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t65 (by decide)
theorem exacto_17_66 : pairOK_exacto t17 t66 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t66 (by decide)
theorem exacto_17_67 : pairOK_exacto t17 t67 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t67 (by decide)
theorem exacto_17_68 : pairOK_exacto t17 t68 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t68 (by decide)
theorem exacto_17_69 : pairOK_exacto t17 t69 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t69 (by decide)
theorem exacto_17_70 : pairOK_exacto t17 t70 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t70 (by decide)
theorem exacto_17_71 : pairOK_exacto t17 t71 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t71 (by decide)
theorem exacto_17_72 : pairOK_exacto t17 t72 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t72 (by decide)
theorem exacto_17_73 : pairOK_exacto t17 t73 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t73 (by decide)
theorem exacto_17_74 : pairOK_exacto t17 t74 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t74 (by decide)
theorem exacto_17_75 : pairOK_exacto t17 t75 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t75 (by decide)
theorem exacto_17_76 : pairOK_exacto t17 t76 = true :=
  pairOK_exacto_of_boxP bbox_t17 bbox_t76 (by decide)
theorem exacto_18_19 : pairOK_exacto t18 t19 = true :=
  pairOK_exacto_of_edgesP bbox_t18 bbox_t19 par_18_19 colf_18_19 (by decide)
theorem exacto_18_20 : pairOK_exacto t18 t20 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t20 (by decide)
theorem exacto_18_21 : pairOK_exacto t18 t21 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t21 (by decide)
theorem exacto_18_22 : pairOK_exacto t18 t22 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t22 (by decide)
theorem exacto_18_23 : pairOK_exacto t18 t23 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t23 (by decide)
theorem exacto_18_24 : pairOK_exacto t18 t24 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t24 (by decide)
theorem exacto_18_25 : pairOK_exacto t18 t25 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t25 (by decide)
theorem exacto_18_26 : pairOK_exacto t18 t26 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t26 (by decide)
theorem exacto_18_27 : pairOK_exacto t18 t27 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t27 (by decide)
theorem exacto_18_28 : pairOK_exacto t18 t28 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t28 (by decide)
theorem exacto_18_29 : pairOK_exacto t18 t29 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t29 (by decide)
theorem exacto_18_30 : pairOK_exacto t18 t30 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t30 (by decide)
theorem exacto_18_31 : pairOK_exacto t18 t31 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t31 (by decide)
theorem exacto_18_32 : pairOK_exacto t18 t32 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t32 (by decide)
theorem exacto_18_33 : pairOK_exacto t18 t33 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t33 (by decide)
theorem exacto_18_34 : pairOK_exacto t18 t34 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t34 (by decide)
theorem exacto_18_35 : pairOK_exacto t18 t35 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t35 (by decide)
theorem exacto_18_36 : pairOK_exacto t18 t36 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t36 (by decide)
theorem exacto_18_37 : pairOK_exacto t18 t37 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t37 (by decide)
theorem exacto_18_38 : pairOK_exacto t18 t38 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t38 (by decide)
theorem exacto_18_39 : pairOK_exacto t18 t39 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t39 (by decide)
theorem exacto_18_40 : pairOK_exacto t18 t40 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t40 (by decide)
theorem exacto_18_41 : pairOK_exacto t18 t41 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t41 (by decide)
theorem exacto_18_42 : pairOK_exacto t18 t42 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t42 (by decide)
theorem exacto_18_43 : pairOK_exacto t18 t43 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t43 (by decide)
theorem exacto_18_44 : pairOK_exacto t18 t44 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t44 (by decide)
theorem exacto_18_45 : pairOK_exacto t18 t45 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t45 (by decide)
theorem exacto_18_46 : pairOK_exacto t18 t46 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t46 (by decide)
theorem exacto_18_47 : pairOK_exacto t18 t47 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t47 (by decide)
theorem exacto_18_48 : pairOK_exacto t18 t48 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t48 (by decide)
theorem exacto_18_49 : pairOK_exacto t18 t49 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t49 (by decide)
theorem exacto_18_50 : pairOK_exacto t18 t50 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t50 (by decide)
theorem exacto_18_51 : pairOK_exacto t18 t51 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t51 (by decide)
theorem exacto_18_52 : pairOK_exacto t18 t52 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t52 (by decide)
theorem exacto_18_53 : pairOK_exacto t18 t53 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t53 (by decide)
theorem exacto_18_54 : pairOK_exacto t18 t54 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t54 (by decide)
theorem exacto_18_55 : pairOK_exacto t18 t55 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t55 (by decide)
theorem exacto_18_56 : pairOK_exacto t18 t56 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t56 (by decide)
theorem exacto_18_57 : pairOK_exacto t18 t57 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t57 (by decide)
theorem exacto_18_58 : pairOK_exacto t18 t58 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t58 (by decide)
theorem exacto_18_59 : pairOK_exacto t18 t59 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t59 (by decide)
theorem exacto_18_60 : pairOK_exacto t18 t60 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t60 (by decide)
theorem exacto_18_61 : pairOK_exacto t18 t61 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t61 (by decide)
theorem exacto_18_62 : pairOK_exacto t18 t62 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t62 (by decide)
theorem exacto_18_63 : pairOK_exacto t18 t63 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t63 (by decide)
theorem exacto_18_64 : pairOK_exacto t18 t64 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t64 (by decide)
theorem exacto_18_65 : pairOK_exacto t18 t65 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t65 (by decide)
theorem exacto_18_66 : pairOK_exacto t18 t66 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t66 (by decide)
theorem exacto_18_67 : pairOK_exacto t18 t67 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t67 (by decide)
theorem exacto_18_68 : pairOK_exacto t18 t68 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t68 (by decide)
theorem exacto_18_69 : pairOK_exacto t18 t69 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t69 (by decide)
theorem exacto_18_70 : pairOK_exacto t18 t70 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t70 (by decide)
theorem exacto_18_71 : pairOK_exacto t18 t71 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t71 (by decide)
theorem exacto_18_72 : pairOK_exacto t18 t72 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t72 (by decide)
theorem exacto_18_73 : pairOK_exacto t18 t73 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t73 (by decide)
theorem exacto_18_74 : pairOK_exacto t18 t74 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t74 (by decide)
theorem exacto_18_75 : pairOK_exacto t18 t75 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t75 (by decide)
theorem exacto_18_76 : pairOK_exacto t18 t76 = true :=
  pairOK_exacto_of_boxP bbox_t18 bbox_t76 (by decide)
theorem exacto_19_20 : pairOK_exacto t19 t20 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t20 (by decide)
theorem exacto_19_21 : pairOK_exacto t19 t21 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t21 (by decide)
theorem exacto_19_22 : pairOK_exacto t19 t22 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t22 (by decide)
theorem exacto_19_23 : pairOK_exacto t19 t23 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t23 (by decide)
theorem exacto_19_24 : pairOK_exacto t19 t24 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t24 (by decide)
theorem exacto_19_25 : pairOK_exacto t19 t25 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t25 (by decide)
theorem exacto_19_26 : pairOK_exacto t19 t26 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t26 (by decide)
theorem exacto_19_27 : pairOK_exacto t19 t27 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t27 (by decide)
theorem exacto_19_28 : pairOK_exacto t19 t28 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t28 (by decide)
theorem exacto_19_29 : pairOK_exacto t19 t29 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t29 (by decide)
theorem exacto_19_30 : pairOK_exacto t19 t30 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t30 (by decide)
theorem exacto_19_31 : pairOK_exacto t19 t31 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t31 (by decide)
theorem exacto_19_32 : pairOK_exacto t19 t32 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t32 (by decide)
theorem exacto_19_33 : pairOK_exacto t19 t33 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t33 (by decide)
theorem exacto_19_34 : pairOK_exacto t19 t34 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t34 (by decide)
theorem exacto_19_35 : pairOK_exacto t19 t35 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t35 (by decide)
theorem exacto_19_36 : pairOK_exacto t19 t36 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t36 (by decide)
theorem exacto_19_37 : pairOK_exacto t19 t37 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t37 (by decide)
theorem exacto_19_38 : pairOK_exacto t19 t38 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t38 (by decide)
theorem exacto_19_39 : pairOK_exacto t19 t39 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t39 (by decide)
theorem exacto_19_40 : pairOK_exacto t19 t40 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t40 (by decide)
theorem exacto_19_41 : pairOK_exacto t19 t41 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t41 (by decide)
theorem exacto_19_42 : pairOK_exacto t19 t42 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t42 (by decide)
theorem exacto_19_43 : pairOK_exacto t19 t43 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t43 (by decide)
theorem exacto_19_44 : pairOK_exacto t19 t44 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t44 (by decide)
theorem exacto_19_45 : pairOK_exacto t19 t45 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t45 (by decide)
theorem exacto_19_46 : pairOK_exacto t19 t46 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t46 (by decide)
theorem exacto_19_47 : pairOK_exacto t19 t47 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t47 (by decide)
theorem exacto_19_48 : pairOK_exacto t19 t48 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t48 (by decide)
theorem exacto_19_49 : pairOK_exacto t19 t49 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t49 (by decide)
theorem exacto_19_50 : pairOK_exacto t19 t50 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t50 (by decide)
theorem exacto_19_51 : pairOK_exacto t19 t51 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t51 (by decide)
theorem exacto_19_52 : pairOK_exacto t19 t52 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t52 (by decide)
theorem exacto_19_53 : pairOK_exacto t19 t53 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t53 (by decide)
theorem exacto_19_54 : pairOK_exacto t19 t54 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t54 (by decide)
theorem exacto_19_55 : pairOK_exacto t19 t55 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t55 (by decide)
theorem exacto_19_56 : pairOK_exacto t19 t56 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t56 (by decide)
theorem exacto_19_57 : pairOK_exacto t19 t57 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t57 (by decide)
theorem exacto_19_58 : pairOK_exacto t19 t58 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t58 (by decide)
theorem exacto_19_59 : pairOK_exacto t19 t59 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t59 (by decide)
theorem exacto_19_60 : pairOK_exacto t19 t60 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t60 (by decide)
theorem exacto_19_61 : pairOK_exacto t19 t61 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t61 (by decide)
theorem exacto_19_62 : pairOK_exacto t19 t62 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t62 (by decide)
theorem exacto_19_63 : pairOK_exacto t19 t63 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t63 (by decide)
theorem exacto_19_64 : pairOK_exacto t19 t64 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t64 (by decide)
theorem exacto_19_65 : pairOK_exacto t19 t65 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t65 (by decide)
theorem exacto_19_66 : pairOK_exacto t19 t66 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t66 (by decide)
theorem exacto_19_67 : pairOK_exacto t19 t67 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t67 (by decide)
theorem exacto_19_68 : pairOK_exacto t19 t68 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t68 (by decide)
theorem exacto_19_69 : pairOK_exacto t19 t69 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t69 (by decide)
theorem exacto_19_70 : pairOK_exacto t19 t70 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t70 (by decide)
theorem exacto_19_71 : pairOK_exacto t19 t71 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t71 (by decide)
theorem exacto_19_72 : pairOK_exacto t19 t72 = true :=
  pairOK_exacto_of_edgesP bbox_t19 bbox_t72 par_19_72 colf_19_72 (by decide)
theorem exacto_19_73 : pairOK_exacto t19 t73 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t73 (by decide)
theorem exacto_19_74 : pairOK_exacto t19 t74 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t74 (by decide)
theorem exacto_19_75 : pairOK_exacto t19 t75 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t75 (by decide)
theorem exacto_19_76 : pairOK_exacto t19 t76 = true :=
  pairOK_exacto_of_boxP bbox_t19 bbox_t76 (by decide)
theorem exacto_20_21 : pairOK_exacto t20 t21 = true :=
  pairOK_exacto_of_edgesP bbox_t20 bbox_t21 par_20_21 colf_20_21 (by decide)
theorem exacto_20_22 : pairOK_exacto t20 t22 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t22 (by decide)
theorem exacto_20_23 : pairOK_exacto t20 t23 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t23 (by decide)
theorem exacto_20_24 : pairOK_exacto t20 t24 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t24 (by decide)
theorem exacto_20_25 : pairOK_exacto t20 t25 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t25 (by decide)
theorem exacto_20_26 : pairOK_exacto t20 t26 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t26 (by decide)
theorem exacto_20_27 : pairOK_exacto t20 t27 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t27 (by decide)
theorem exacto_20_28 : pairOK_exacto t20 t28 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t28 (by decide)
theorem exacto_20_29 : pairOK_exacto t20 t29 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t29 (by decide)
theorem exacto_20_30 : pairOK_exacto t20 t30 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t30 (by decide)
theorem exacto_20_31 : pairOK_exacto t20 t31 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t31 (by decide)
theorem exacto_20_32 : pairOK_exacto t20 t32 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t32 (by decide)
theorem exacto_20_33 : pairOK_exacto t20 t33 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t33 (by decide)
theorem exacto_20_34 : pairOK_exacto t20 t34 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t34 (by decide)
theorem exacto_20_35 : pairOK_exacto t20 t35 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t35 (by decide)
theorem exacto_20_36 : pairOK_exacto t20 t36 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t36 (by decide)
theorem exacto_20_37 : pairOK_exacto t20 t37 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t37 (by decide)
theorem exacto_20_38 : pairOK_exacto t20 t38 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t38 (by decide)
theorem exacto_20_39 : pairOK_exacto t20 t39 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t39 (by decide)
theorem exacto_20_40 : pairOK_exacto t20 t40 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t40 (by decide)
theorem exacto_20_41 : pairOK_exacto t20 t41 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t41 (by decide)
theorem exacto_20_42 : pairOK_exacto t20 t42 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t42 (by decide)
theorem exacto_20_43 : pairOK_exacto t20 t43 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t43 (by decide)
theorem exacto_20_44 : pairOK_exacto t20 t44 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t44 (by decide)
theorem exacto_20_45 : pairOK_exacto t20 t45 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t45 (by decide)
theorem exacto_20_46 : pairOK_exacto t20 t46 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t46 (by decide)
theorem exacto_20_47 : pairOK_exacto t20 t47 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t47 (by decide)
theorem exacto_20_48 : pairOK_exacto t20 t48 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t48 (by decide)
theorem exacto_20_49 : pairOK_exacto t20 t49 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t49 (by decide)
theorem exacto_20_50 : pairOK_exacto t20 t50 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t50 (by decide)
theorem exacto_20_51 : pairOK_exacto t20 t51 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t51 (by decide)
theorem exacto_20_52 : pairOK_exacto t20 t52 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t52 (by decide)
theorem exacto_20_53 : pairOK_exacto t20 t53 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t53 (by decide)
theorem exacto_20_54 : pairOK_exacto t20 t54 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t54 (by decide)
theorem exacto_20_55 : pairOK_exacto t20 t55 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t55 (by decide)
theorem exacto_20_56 : pairOK_exacto t20 t56 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t56 (by decide)
theorem exacto_20_57 : pairOK_exacto t20 t57 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t57 (by decide)
theorem exacto_20_58 : pairOK_exacto t20 t58 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t58 (by decide)
theorem exacto_20_59 : pairOK_exacto t20 t59 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t59 (by decide)
theorem exacto_20_60 : pairOK_exacto t20 t60 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t60 (by decide)
theorem exacto_20_61 : pairOK_exacto t20 t61 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t61 (by decide)
theorem exacto_20_62 : pairOK_exacto t20 t62 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t62 (by decide)
theorem exacto_20_63 : pairOK_exacto t20 t63 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t63 (by decide)
theorem exacto_20_64 : pairOK_exacto t20 t64 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t64 (by decide)
theorem exacto_20_65 : pairOK_exacto t20 t65 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t65 (by decide)
theorem exacto_20_66 : pairOK_exacto t20 t66 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t66 (by decide)
theorem exacto_20_67 : pairOK_exacto t20 t67 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t67 (by decide)
theorem exacto_20_68 : pairOK_exacto t20 t68 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t68 (by decide)
theorem exacto_20_69 : pairOK_exacto t20 t69 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t69 (by decide)
theorem exacto_20_70 : pairOK_exacto t20 t70 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t70 (by decide)
theorem exacto_20_71 : pairOK_exacto t20 t71 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t71 (by decide)
theorem exacto_20_72 : pairOK_exacto t20 t72 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t72 (by decide)
theorem exacto_20_73 : pairOK_exacto t20 t73 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t73 (by decide)
theorem exacto_20_74 : pairOK_exacto t20 t74 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t74 (by decide)
theorem exacto_20_75 : pairOK_exacto t20 t75 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t75 (by decide)
theorem exacto_20_76 : pairOK_exacto t20 t76 = true :=
  pairOK_exacto_of_boxP bbox_t20 bbox_t76 (by decide)
theorem exacto_21_22 : pairOK_exacto t21 t22 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t22 (by decide)
theorem exacto_21_23 : pairOK_exacto t21 t23 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t23 (by decide)
theorem exacto_21_24 : pairOK_exacto t21 t24 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t24 (by decide)
theorem exacto_21_25 : pairOK_exacto t21 t25 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t25 (by decide)
theorem exacto_21_26 : pairOK_exacto t21 t26 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t26 (by decide)
theorem exacto_21_27 : pairOK_exacto t21 t27 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t27 (by decide)
theorem exacto_21_28 : pairOK_exacto t21 t28 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t28 (by decide)
theorem exacto_21_29 : pairOK_exacto t21 t29 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t29 (by decide)
theorem exacto_21_30 : pairOK_exacto t21 t30 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t30 (by decide)
theorem exacto_21_31 : pairOK_exacto t21 t31 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t31 (by decide)
theorem exacto_21_32 : pairOK_exacto t21 t32 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t32 (by decide)
theorem exacto_21_33 : pairOK_exacto t21 t33 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t33 (by decide)
theorem exacto_21_34 : pairOK_exacto t21 t34 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t34 (by decide)
theorem exacto_21_35 : pairOK_exacto t21 t35 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t35 (by decide)
theorem exacto_21_36 : pairOK_exacto t21 t36 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t36 (by decide)
theorem exacto_21_37 : pairOK_exacto t21 t37 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t37 (by decide)
theorem exacto_21_38 : pairOK_exacto t21 t38 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t38 (by decide)
theorem exacto_21_39 : pairOK_exacto t21 t39 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t39 (by decide)
theorem exacto_21_40 : pairOK_exacto t21 t40 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t40 (by decide)
theorem exacto_21_41 : pairOK_exacto t21 t41 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t41 (by decide)
theorem exacto_21_42 : pairOK_exacto t21 t42 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t42 (by decide)
theorem exacto_21_43 : pairOK_exacto t21 t43 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t43 (by decide)
theorem exacto_21_44 : pairOK_exacto t21 t44 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t44 (by decide)
theorem exacto_21_45 : pairOK_exacto t21 t45 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t45 (by decide)
theorem exacto_21_46 : pairOK_exacto t21 t46 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t46 (by decide)
theorem exacto_21_47 : pairOK_exacto t21 t47 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t47 (by decide)
theorem exacto_21_48 : pairOK_exacto t21 t48 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t48 (by decide)
theorem exacto_21_49 : pairOK_exacto t21 t49 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t49 (by decide)
theorem exacto_21_50 : pairOK_exacto t21 t50 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t50 (by decide)
theorem exacto_21_51 : pairOK_exacto t21 t51 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t51 (by decide)
theorem exacto_21_52 : pairOK_exacto t21 t52 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t52 (by decide)
theorem exacto_21_53 : pairOK_exacto t21 t53 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t53 (by decide)
theorem exacto_21_54 : pairOK_exacto t21 t54 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t54 (by decide)
theorem exacto_21_55 : pairOK_exacto t21 t55 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t55 (by decide)
theorem exacto_21_56 : pairOK_exacto t21 t56 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t56 (by decide)
theorem exacto_21_57 : pairOK_exacto t21 t57 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t57 (by decide)
theorem exacto_21_58 : pairOK_exacto t21 t58 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t58 (by decide)
theorem exacto_21_59 : pairOK_exacto t21 t59 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t59 (by decide)
theorem exacto_21_60 : pairOK_exacto t21 t60 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t60 (by decide)
theorem exacto_21_61 : pairOK_exacto t21 t61 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t61 (by decide)
theorem exacto_21_62 : pairOK_exacto t21 t62 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t62 (by decide)
theorem exacto_21_63 : pairOK_exacto t21 t63 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t63 (by decide)
theorem exacto_21_64 : pairOK_exacto t21 t64 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t64 (by decide)
theorem exacto_21_65 : pairOK_exacto t21 t65 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t65 (by decide)
theorem exacto_21_66 : pairOK_exacto t21 t66 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t66 (by decide)
theorem exacto_21_67 : pairOK_exacto t21 t67 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t67 (by decide)
theorem exacto_21_68 : pairOK_exacto t21 t68 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t68 (by decide)
theorem exacto_21_69 : pairOK_exacto t21 t69 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t69 (by decide)
theorem exacto_21_70 : pairOK_exacto t21 t70 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t70 (by decide)
theorem exacto_21_71 : pairOK_exacto t21 t71 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t71 (by decide)
theorem exacto_21_72 : pairOK_exacto t21 t72 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t72 (by decide)
theorem exacto_21_73 : pairOK_exacto t21 t73 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t73 (by decide)
theorem exacto_21_74 : pairOK_exacto t21 t74 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t74 (by decide)
theorem exacto_21_75 : pairOK_exacto t21 t75 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t75 (by decide)
theorem exacto_21_76 : pairOK_exacto t21 t76 = true :=
  pairOK_exacto_of_boxP bbox_t21 bbox_t76 (by decide)
theorem exacto_22_23 : pairOK_exacto t22 t23 = true :=
  pairOK_exacto_of_edgesP bbox_t22 bbox_t23 par_22_23 colf_22_23 (by decide)
theorem exacto_22_24 : pairOK_exacto t22 t24 = true :=
  pairOK_exacto_of_edgesP bbox_t22 bbox_t24 par_22_24 colf_22_24 (by decide)
theorem exacto_22_25 : pairOK_exacto t22 t25 = true :=
  pairOK_exacto_of_edgesP bbox_t22 bbox_t25 par_22_25 colf_22_25 (by decide)
theorem exacto_22_26 : pairOK_exacto t22 t26 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t26 (by decide)
theorem exacto_22_27 : pairOK_exacto t22 t27 = true :=
  pairOK_exacto_of_edgesP bbox_t22 bbox_t27 par_22_27 colf_22_27 (by decide)
theorem exacto_22_28 : pairOK_exacto t22 t28 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t28 (by decide)
theorem exacto_22_29 : pairOK_exacto t22 t29 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t29 (by decide)
theorem exacto_22_30 : pairOK_exacto t22 t30 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t30 (by decide)
theorem exacto_22_31 : pairOK_exacto t22 t31 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t31 (by decide)
theorem exacto_22_32 : pairOK_exacto t22 t32 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t32 (by decide)
theorem exacto_22_33 : pairOK_exacto t22 t33 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t33 (by decide)
theorem exacto_22_34 : pairOK_exacto t22 t34 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t34 (by decide)
theorem exacto_22_35 : pairOK_exacto t22 t35 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t35 (by decide)
theorem exacto_22_36 : pairOK_exacto t22 t36 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t36 (by decide)
theorem exacto_22_37 : pairOK_exacto t22 t37 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t37 (by decide)
theorem exacto_22_38 : pairOK_exacto t22 t38 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t38 (by decide)
theorem exacto_22_39 : pairOK_exacto t22 t39 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t39 (by decide)
theorem exacto_22_40 : pairOK_exacto t22 t40 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t40 (by decide)
theorem exacto_22_41 : pairOK_exacto t22 t41 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t41 (by decide)
theorem exacto_22_42 : pairOK_exacto t22 t42 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t42 (by decide)
theorem exacto_22_43 : pairOK_exacto t22 t43 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t43 (by decide)
theorem exacto_22_44 : pairOK_exacto t22 t44 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t44 (by decide)
theorem exacto_22_45 : pairOK_exacto t22 t45 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t45 (by decide)
theorem exacto_22_46 : pairOK_exacto t22 t46 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t46 (by decide)
theorem exacto_22_47 : pairOK_exacto t22 t47 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t47 (by decide)
theorem exacto_22_48 : pairOK_exacto t22 t48 = true :=
  pairOK_exacto_of_edgesP bbox_t22 bbox_t48 par_22_48 colf_22_48 (by decide)
theorem exacto_22_49 : pairOK_exacto t22 t49 = true :=
  pairOK_exacto_of_edgesP bbox_t22 bbox_t49 par_22_49 colf_22_49 (by decide)
theorem exacto_22_50 : pairOK_exacto t22 t50 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t50 (by decide)
theorem exacto_22_51 : pairOK_exacto t22 t51 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t51 (by decide)
theorem exacto_22_52 : pairOK_exacto t22 t52 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t52 (by decide)
theorem exacto_22_53 : pairOK_exacto t22 t53 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t53 (by decide)
theorem exacto_22_54 : pairOK_exacto t22 t54 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t54 (by decide)
theorem exacto_22_55 : pairOK_exacto t22 t55 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t55 (by decide)
theorem exacto_22_56 : pairOK_exacto t22 t56 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t56 (by decide)
theorem exacto_22_57 : pairOK_exacto t22 t57 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t57 (by decide)
theorem exacto_22_58 : pairOK_exacto t22 t58 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t58 (by decide)
theorem exacto_22_59 : pairOK_exacto t22 t59 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t59 (by decide)
theorem exacto_22_60 : pairOK_exacto t22 t60 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t60 (by decide)
theorem exacto_22_61 : pairOK_exacto t22 t61 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t61 (by decide)
theorem exacto_22_62 : pairOK_exacto t22 t62 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t62 (by decide)
theorem exacto_22_63 : pairOK_exacto t22 t63 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t63 (by decide)
theorem exacto_22_64 : pairOK_exacto t22 t64 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t64 (by decide)
theorem exacto_22_65 : pairOK_exacto t22 t65 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t65 (by decide)
theorem exacto_22_66 : pairOK_exacto t22 t66 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t66 (by decide)
theorem exacto_22_67 : pairOK_exacto t22 t67 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t67 (by decide)
theorem exacto_22_68 : pairOK_exacto t22 t68 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t68 (by decide)
theorem exacto_22_69 : pairOK_exacto t22 t69 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t69 (by decide)
theorem exacto_22_70 : pairOK_exacto t22 t70 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t70 (by decide)
theorem exacto_22_71 : pairOK_exacto t22 t71 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t71 (by decide)
theorem exacto_22_72 : pairOK_exacto t22 t72 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t72 (by decide)
theorem exacto_22_73 : pairOK_exacto t22 t73 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t73 (by decide)
theorem exacto_22_74 : pairOK_exacto t22 t74 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t74 (by decide)
theorem exacto_22_75 : pairOK_exacto t22 t75 = true :=
  pairOK_exacto_of_edgesP bbox_t22 bbox_t75 par_22_75 colf_22_75 (by decide)
theorem exacto_22_76 : pairOK_exacto t22 t76 = true :=
  pairOK_exacto_of_boxP bbox_t22 bbox_t76 (by decide)
theorem exacto_23_24 : pairOK_exacto t23 t24 = true :=
  pairOK_exacto_of_edgesP bbox_t23 bbox_t24 par_23_24 colf_23_24 (by decide)
theorem exacto_23_25 : pairOK_exacto t23 t25 = true :=
  pairOK_exacto_of_edgesP bbox_t23 bbox_t25 par_23_25 colf_23_25 (by decide)
theorem exacto_23_26 : pairOK_exacto t23 t26 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t26 (by decide)
theorem exacto_23_27 : pairOK_exacto t23 t27 = true :=
  pairOK_exacto_of_edgesP bbox_t23 bbox_t27 par_23_27 colf_23_27 (by decide)
theorem exacto_23_28 : pairOK_exacto t23 t28 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t28 (by decide)
theorem exacto_23_29 : pairOK_exacto t23 t29 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t29 (by decide)
theorem exacto_23_30 : pairOK_exacto t23 t30 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t30 (by decide)
theorem exacto_23_31 : pairOK_exacto t23 t31 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t31 (by decide)
theorem exacto_23_32 : pairOK_exacto t23 t32 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t32 (by decide)
theorem exacto_23_33 : pairOK_exacto t23 t33 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t33 (by decide)
theorem exacto_23_34 : pairOK_exacto t23 t34 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t34 (by decide)
theorem exacto_23_35 : pairOK_exacto t23 t35 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t35 (by decide)
theorem exacto_23_36 : pairOK_exacto t23 t36 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t36 (by decide)
theorem exacto_23_37 : pairOK_exacto t23 t37 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t37 (by decide)
theorem exacto_23_38 : pairOK_exacto t23 t38 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t38 (by decide)
theorem exacto_23_39 : pairOK_exacto t23 t39 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t39 (by decide)
theorem exacto_23_40 : pairOK_exacto t23 t40 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t40 (by decide)
theorem exacto_23_41 : pairOK_exacto t23 t41 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t41 (by decide)
theorem exacto_23_42 : pairOK_exacto t23 t42 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t42 (by decide)
theorem exacto_23_43 : pairOK_exacto t23 t43 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t43 (by decide)
theorem exacto_23_44 : pairOK_exacto t23 t44 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t44 (by decide)
theorem exacto_23_45 : pairOK_exacto t23 t45 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t45 (by decide)
theorem exacto_23_46 : pairOK_exacto t23 t46 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t46 (by decide)
theorem exacto_23_47 : pairOK_exacto t23 t47 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t47 (by decide)
theorem exacto_23_48 : pairOK_exacto t23 t48 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t48 (by decide)
theorem exacto_23_49 : pairOK_exacto t23 t49 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t49 (by decide)
theorem exacto_23_50 : pairOK_exacto t23 t50 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t50 (by decide)
theorem exacto_23_51 : pairOK_exacto t23 t51 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t51 (by decide)
theorem exacto_23_52 : pairOK_exacto t23 t52 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t52 (by decide)
theorem exacto_23_53 : pairOK_exacto t23 t53 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t53 (by decide)
theorem exacto_23_54 : pairOK_exacto t23 t54 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t54 (by decide)
theorem exacto_23_55 : pairOK_exacto t23 t55 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t55 (by decide)
theorem exacto_23_56 : pairOK_exacto t23 t56 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t56 (by decide)
theorem exacto_23_57 : pairOK_exacto t23 t57 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t57 (by decide)
theorem exacto_23_58 : pairOK_exacto t23 t58 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t58 (by decide)
theorem exacto_23_59 : pairOK_exacto t23 t59 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t59 (by decide)
theorem exacto_23_60 : pairOK_exacto t23 t60 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t60 (by decide)
theorem exacto_23_61 : pairOK_exacto t23 t61 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t61 (by decide)
theorem exacto_23_62 : pairOK_exacto t23 t62 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t62 (by decide)
theorem exacto_23_63 : pairOK_exacto t23 t63 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t63 (by decide)
theorem exacto_23_64 : pairOK_exacto t23 t64 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t64 (by decide)
theorem exacto_23_65 : pairOK_exacto t23 t65 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t65 (by decide)
theorem exacto_23_66 : pairOK_exacto t23 t66 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t66 (by decide)
theorem exacto_23_67 : pairOK_exacto t23 t67 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t67 (by decide)
theorem exacto_23_68 : pairOK_exacto t23 t68 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t68 (by decide)
theorem exacto_23_69 : pairOK_exacto t23 t69 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t69 (by decide)
theorem exacto_23_70 : pairOK_exacto t23 t70 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t70 (by decide)
theorem exacto_23_71 : pairOK_exacto t23 t71 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t71 (by decide)
theorem exacto_23_72 : pairOK_exacto t23 t72 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t72 (by decide)
theorem exacto_23_73 : pairOK_exacto t23 t73 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t73 (by decide)
theorem exacto_23_74 : pairOK_exacto t23 t74 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t74 (by decide)
theorem exacto_23_75 : pairOK_exacto t23 t75 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t75 (by decide)
theorem exacto_23_76 : pairOK_exacto t23 t76 = true :=
  pairOK_exacto_of_boxP bbox_t23 bbox_t76 (by decide)
theorem exacto_24_25 : pairOK_exacto t24 t25 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t25 (by decide)
theorem exacto_24_26 : pairOK_exacto t24 t26 = true :=
  pairOK_exacto_of_edgesP bbox_t24 bbox_t26 par_24_26 colf_24_26 (by decide)
theorem exacto_24_27 : pairOK_exacto t24 t27 = true :=
  pairOK_exacto_of_edgesP bbox_t24 bbox_t27 par_24_27 colf_24_27 (by decide)
theorem exacto_24_28 : pairOK_exacto t24 t28 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t28 (by decide)
theorem exacto_24_29 : pairOK_exacto t24 t29 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t29 (by decide)
theorem exacto_24_30 : pairOK_exacto t24 t30 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t30 (by decide)
theorem exacto_24_31 : pairOK_exacto t24 t31 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t31 (by decide)
theorem exacto_24_32 : pairOK_exacto t24 t32 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t32 (by decide)
theorem exacto_24_33 : pairOK_exacto t24 t33 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t33 (by decide)
theorem exacto_24_34 : pairOK_exacto t24 t34 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t34 (by decide)
theorem exacto_24_35 : pairOK_exacto t24 t35 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t35 (by decide)
theorem exacto_24_36 : pairOK_exacto t24 t36 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t36 (by decide)
theorem exacto_24_37 : pairOK_exacto t24 t37 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t37 (by decide)
theorem exacto_24_38 : pairOK_exacto t24 t38 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t38 (by decide)
theorem exacto_24_39 : pairOK_exacto t24 t39 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t39 (by decide)
theorem exacto_24_40 : pairOK_exacto t24 t40 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t40 (by decide)
theorem exacto_24_41 : pairOK_exacto t24 t41 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t41 (by decide)
theorem exacto_24_42 : pairOK_exacto t24 t42 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t42 (by decide)
theorem exacto_24_43 : pairOK_exacto t24 t43 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t43 (by decide)
theorem exacto_24_44 : pairOK_exacto t24 t44 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t44 (by decide)
theorem exacto_24_45 : pairOK_exacto t24 t45 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t45 (by decide)
theorem exacto_24_46 : pairOK_exacto t24 t46 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t46 (by decide)
theorem exacto_24_47 : pairOK_exacto t24 t47 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t47 (by decide)
theorem exacto_24_48 : pairOK_exacto t24 t48 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t48 (by decide)
theorem exacto_24_49 : pairOK_exacto t24 t49 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t49 (by decide)
theorem exacto_24_50 : pairOK_exacto t24 t50 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t50 (by decide)
theorem exacto_24_51 : pairOK_exacto t24 t51 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t51 (by decide)
theorem exacto_24_52 : pairOK_exacto t24 t52 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t52 (by decide)
theorem exacto_24_53 : pairOK_exacto t24 t53 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t53 (by decide)
theorem exacto_24_54 : pairOK_exacto t24 t54 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t54 (by decide)
theorem exacto_24_55 : pairOK_exacto t24 t55 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t55 (by decide)
theorem exacto_24_56 : pairOK_exacto t24 t56 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t56 (by decide)
theorem exacto_24_57 : pairOK_exacto t24 t57 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t57 (by decide)
theorem exacto_24_58 : pairOK_exacto t24 t58 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t58 (by decide)
theorem exacto_24_59 : pairOK_exacto t24 t59 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t59 (by decide)
theorem exacto_24_60 : pairOK_exacto t24 t60 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t60 (by decide)
theorem exacto_24_61 : pairOK_exacto t24 t61 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t61 (by decide)
theorem exacto_24_62 : pairOK_exacto t24 t62 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t62 (by decide)
theorem exacto_24_63 : pairOK_exacto t24 t63 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t63 (by decide)
theorem exacto_24_64 : pairOK_exacto t24 t64 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t64 (by decide)
theorem exacto_24_65 : pairOK_exacto t24 t65 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t65 (by decide)
theorem exacto_24_66 : pairOK_exacto t24 t66 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t66 (by decide)
theorem exacto_24_67 : pairOK_exacto t24 t67 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t67 (by decide)
theorem exacto_24_68 : pairOK_exacto t24 t68 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t68 (by decide)
theorem exacto_24_69 : pairOK_exacto t24 t69 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t69 (by decide)
theorem exacto_24_70 : pairOK_exacto t24 t70 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t70 (by decide)
theorem exacto_24_71 : pairOK_exacto t24 t71 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t71 (by decide)
theorem exacto_24_72 : pairOK_exacto t24 t72 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t72 (by decide)
theorem exacto_24_73 : pairOK_exacto t24 t73 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t73 (by decide)
theorem exacto_24_74 : pairOK_exacto t24 t74 = true :=
  pairOK_exacto_of_edgesP bbox_t24 bbox_t74 par_24_74 colf_24_74 (by decide)
theorem exacto_24_75 : pairOK_exacto t24 t75 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t75 (by decide)
theorem exacto_24_76 : pairOK_exacto t24 t76 = true :=
  pairOK_exacto_of_boxP bbox_t24 bbox_t76 (by decide)
theorem exacto_25_26 : pairOK_exacto t25 t26 = true :=
  pairOK_exacto_of_edgesP bbox_t25 bbox_t26 par_25_26 colf_25_26 (by decide)
theorem exacto_25_27 : pairOK_exacto t25 t27 = true :=
  pairOK_exacto_of_edgesP bbox_t25 bbox_t27 par_25_27 colf_25_27 (by decide)
theorem exacto_25_28 : pairOK_exacto t25 t28 = true :=
  pairOK_exacto_of_edgesP bbox_t25 bbox_t28 par_25_28 colf_25_28 (by decide)
theorem exacto_25_29 : pairOK_exacto t25 t29 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t29 (by decide)
theorem exacto_25_30 : pairOK_exacto t25 t30 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t30 (by decide)
theorem exacto_25_31 : pairOK_exacto t25 t31 = true :=
  pairOK_exacto_of_edgesP bbox_t25 bbox_t31 par_25_31 colf_25_31 (by decide)
theorem exacto_25_32 : pairOK_exacto t25 t32 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t32 (by decide)
theorem exacto_25_33 : pairOK_exacto t25 t33 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t33 (by decide)
theorem exacto_25_34 : pairOK_exacto t25 t34 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t34 (by decide)
theorem exacto_25_35 : pairOK_exacto t25 t35 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t35 (by decide)
theorem exacto_25_36 : pairOK_exacto t25 t36 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t36 (by decide)
theorem exacto_25_37 : pairOK_exacto t25 t37 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t37 (by decide)
theorem exacto_25_38 : pairOK_exacto t25 t38 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t38 (by decide)
theorem exacto_25_39 : pairOK_exacto t25 t39 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t39 (by decide)
theorem exacto_25_40 : pairOK_exacto t25 t40 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t40 (by decide)
theorem exacto_25_41 : pairOK_exacto t25 t41 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t41 (by decide)
theorem exacto_25_42 : pairOK_exacto t25 t42 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t42 (by decide)
theorem exacto_25_43 : pairOK_exacto t25 t43 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t43 (by decide)
theorem exacto_25_44 : pairOK_exacto t25 t44 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t44 (by decide)
theorem exacto_25_45 : pairOK_exacto t25 t45 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t45 (by decide)
theorem exacto_25_46 : pairOK_exacto t25 t46 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t46 (by decide)
theorem exacto_25_47 : pairOK_exacto t25 t47 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t47 (by decide)
theorem exacto_25_48 : pairOK_exacto t25 t48 = true :=
  pairOK_exacto_of_edgesP bbox_t25 bbox_t48 par_25_48 colf_25_48 (by decide)
theorem exacto_25_49 : pairOK_exacto t25 t49 = true :=
  pairOK_exacto_of_edgesP bbox_t25 bbox_t49 par_25_49 colf_25_49 (by decide)
theorem exacto_25_50 : pairOK_exacto t25 t50 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t50 (by decide)
theorem exacto_25_51 : pairOK_exacto t25 t51 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t51 (by decide)
theorem exacto_25_52 : pairOK_exacto t25 t52 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t52 (by decide)
theorem exacto_25_53 : pairOK_exacto t25 t53 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t53 (by decide)
theorem exacto_25_54 : pairOK_exacto t25 t54 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t54 (by decide)
theorem exacto_25_55 : pairOK_exacto t25 t55 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t55 (by decide)
theorem exacto_25_56 : pairOK_exacto t25 t56 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t56 (by decide)
theorem exacto_25_57 : pairOK_exacto t25 t57 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t57 (by decide)
theorem exacto_25_58 : pairOK_exacto t25 t58 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t58 (by decide)
theorem exacto_25_59 : pairOK_exacto t25 t59 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t59 (by decide)
theorem exacto_25_60 : pairOK_exacto t25 t60 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t60 (by decide)
theorem exacto_25_61 : pairOK_exacto t25 t61 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t61 (by decide)
theorem exacto_25_62 : pairOK_exacto t25 t62 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t62 (by decide)
theorem exacto_25_63 : pairOK_exacto t25 t63 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t63 (by decide)
theorem exacto_25_64 : pairOK_exacto t25 t64 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t64 (by decide)
theorem exacto_25_65 : pairOK_exacto t25 t65 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t65 (by decide)
theorem exacto_25_66 : pairOK_exacto t25 t66 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t66 (by decide)
theorem exacto_25_67 : pairOK_exacto t25 t67 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t67 (by decide)
theorem exacto_25_68 : pairOK_exacto t25 t68 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t68 (by decide)
theorem exacto_25_69 : pairOK_exacto t25 t69 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t69 (by decide)
theorem exacto_25_70 : pairOK_exacto t25 t70 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t70 (by decide)
theorem exacto_25_71 : pairOK_exacto t25 t71 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t71 (by decide)
theorem exacto_25_72 : pairOK_exacto t25 t72 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t72 (by decide)
theorem exacto_25_73 : pairOK_exacto t25 t73 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t73 (by decide)
theorem exacto_25_74 : pairOK_exacto t25 t74 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t74 (by decide)
theorem exacto_25_75 : pairOK_exacto t25 t75 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t75 (by decide)
theorem exacto_25_76 : pairOK_exacto t25 t76 = true :=
  pairOK_exacto_of_boxP bbox_t25 bbox_t76 (by decide)
theorem exacto_26_27 : pairOK_exacto t26 t27 = true :=
  pairOK_exacto_of_edgesP bbox_t26 bbox_t27 par_26_27 colf_26_27 (by decide)
theorem exacto_26_28 : pairOK_exacto t26 t28 = true :=
  pairOK_exacto_of_edgesP bbox_t26 bbox_t28 par_26_28 colf_26_28 (by decide)
theorem exacto_26_29 : pairOK_exacto t26 t29 = true :=
  pairOK_exacto_of_edgesP bbox_t26 bbox_t29 par_26_29 colf_26_29 (by decide)
theorem exacto_26_30 : pairOK_exacto t26 t30 = true :=
  pairOK_exacto_of_edgesP bbox_t26 bbox_t30 par_26_30 colf_26_30 (by decide)
theorem exacto_26_31 : pairOK_exacto t26 t31 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t31 (by decide)
theorem exacto_26_32 : pairOK_exacto t26 t32 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t32 (by decide)
theorem exacto_26_33 : pairOK_exacto t26 t33 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t33 (by decide)
theorem exacto_26_34 : pairOK_exacto t26 t34 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t34 (by decide)
theorem exacto_26_35 : pairOK_exacto t26 t35 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t35 (by decide)
theorem exacto_26_36 : pairOK_exacto t26 t36 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t36 (by decide)
theorem exacto_26_37 : pairOK_exacto t26 t37 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t37 (by decide)
theorem exacto_26_38 : pairOK_exacto t26 t38 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t38 (by decide)
theorem exacto_26_39 : pairOK_exacto t26 t39 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t39 (by decide)
theorem exacto_26_40 : pairOK_exacto t26 t40 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t40 (by decide)
theorem exacto_26_41 : pairOK_exacto t26 t41 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t41 (by decide)
theorem exacto_26_42 : pairOK_exacto t26 t42 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t42 (by decide)
theorem exacto_26_43 : pairOK_exacto t26 t43 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t43 (by decide)
theorem exacto_26_44 : pairOK_exacto t26 t44 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t44 (by decide)
theorem exacto_26_45 : pairOK_exacto t26 t45 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t45 (by decide)
theorem exacto_26_46 : pairOK_exacto t26 t46 = true :=
  pairOK_exacto_of_edgesP bbox_t26 bbox_t46 par_26_46 colf_26_46 (by decide)
theorem exacto_26_47 : pairOK_exacto t26 t47 = true :=
  pairOK_exacto_of_edgesP bbox_t26 bbox_t47 par_26_47 colf_26_47 (by decide)
theorem exacto_26_48 : pairOK_exacto t26 t48 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t48 (by decide)
theorem exacto_26_49 : pairOK_exacto t26 t49 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t49 (by decide)
theorem exacto_26_50 : pairOK_exacto t26 t50 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t50 (by decide)
theorem exacto_26_51 : pairOK_exacto t26 t51 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t51 (by decide)
theorem exacto_26_52 : pairOK_exacto t26 t52 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t52 (by decide)
theorem exacto_26_53 : pairOK_exacto t26 t53 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t53 (by decide)
theorem exacto_26_54 : pairOK_exacto t26 t54 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t54 (by decide)
theorem exacto_26_55 : pairOK_exacto t26 t55 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t55 (by decide)
theorem exacto_26_56 : pairOK_exacto t26 t56 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t56 (by decide)
theorem exacto_26_57 : pairOK_exacto t26 t57 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t57 (by decide)
theorem exacto_26_58 : pairOK_exacto t26 t58 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t58 (by decide)
theorem exacto_26_59 : pairOK_exacto t26 t59 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t59 (by decide)
theorem exacto_26_60 : pairOK_exacto t26 t60 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t60 (by decide)
theorem exacto_26_61 : pairOK_exacto t26 t61 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t61 (by decide)
theorem exacto_26_62 : pairOK_exacto t26 t62 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t62 (by decide)
theorem exacto_26_63 : pairOK_exacto t26 t63 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t63 (by decide)
theorem exacto_26_64 : pairOK_exacto t26 t64 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t64 (by decide)
theorem exacto_26_65 : pairOK_exacto t26 t65 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t65 (by decide)
theorem exacto_26_66 : pairOK_exacto t26 t66 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t66 (by decide)
theorem exacto_26_67 : pairOK_exacto t26 t67 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t67 (by decide)
theorem exacto_26_68 : pairOK_exacto t26 t68 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t68 (by decide)
theorem exacto_26_69 : pairOK_exacto t26 t69 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t69 (by decide)
theorem exacto_26_70 : pairOK_exacto t26 t70 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t70 (by decide)
theorem exacto_26_71 : pairOK_exacto t26 t71 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t71 (by decide)
theorem exacto_26_72 : pairOK_exacto t26 t72 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t72 (by decide)
theorem exacto_26_73 : pairOK_exacto t26 t73 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t73 (by decide)
theorem exacto_26_74 : pairOK_exacto t26 t74 = true :=
  pairOK_exacto_of_edgesP bbox_t26 bbox_t74 par_26_74 colf_26_74 (by decide)
theorem exacto_26_75 : pairOK_exacto t26 t75 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t75 (by decide)
theorem exacto_26_76 : pairOK_exacto t26 t76 = true :=
  pairOK_exacto_of_boxP bbox_t26 bbox_t76 (by decide)
theorem exacto_27_28 : pairOK_exacto t27 t28 = true :=
  pairOK_exacto_of_edgesP bbox_t27 bbox_t28 par_27_28 colf_27_28 (by decide)
theorem exacto_27_29 : pairOK_exacto t27 t29 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t29 (by decide)
theorem exacto_27_30 : pairOK_exacto t27 t30 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t30 (by decide)
theorem exacto_27_31 : pairOK_exacto t27 t31 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t31 (by decide)
theorem exacto_27_32 : pairOK_exacto t27 t32 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t32 (by decide)
theorem exacto_27_33 : pairOK_exacto t27 t33 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t33 (by decide)
theorem exacto_27_34 : pairOK_exacto t27 t34 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t34 (by decide)
theorem exacto_27_35 : pairOK_exacto t27 t35 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t35 (by decide)
theorem exacto_27_36 : pairOK_exacto t27 t36 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t36 (by decide)
theorem exacto_27_37 : pairOK_exacto t27 t37 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t37 (by decide)
theorem exacto_27_38 : pairOK_exacto t27 t38 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t38 (by decide)
theorem exacto_27_39 : pairOK_exacto t27 t39 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t39 (by decide)
theorem exacto_27_40 : pairOK_exacto t27 t40 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t40 (by decide)
theorem exacto_27_41 : pairOK_exacto t27 t41 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t41 (by decide)
theorem exacto_27_42 : pairOK_exacto t27 t42 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t42 (by decide)
theorem exacto_27_43 : pairOK_exacto t27 t43 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t43 (by decide)
theorem exacto_27_44 : pairOK_exacto t27 t44 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t44 (by decide)
theorem exacto_27_45 : pairOK_exacto t27 t45 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t45 (by decide)
theorem exacto_27_46 : pairOK_exacto t27 t46 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t46 (by decide)
theorem exacto_27_47 : pairOK_exacto t27 t47 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t47 (by decide)
theorem exacto_27_48 : pairOK_exacto t27 t48 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t48 (by decide)
theorem exacto_27_49 : pairOK_exacto t27 t49 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t49 (by decide)
theorem exacto_27_50 : pairOK_exacto t27 t50 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t50 (by decide)
theorem exacto_27_51 : pairOK_exacto t27 t51 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t51 (by decide)
theorem exacto_27_52 : pairOK_exacto t27 t52 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t52 (by decide)
theorem exacto_27_53 : pairOK_exacto t27 t53 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t53 (by decide)
theorem exacto_27_54 : pairOK_exacto t27 t54 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t54 (by decide)
theorem exacto_27_55 : pairOK_exacto t27 t55 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t55 (by decide)
theorem exacto_27_56 : pairOK_exacto t27 t56 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t56 (by decide)
theorem exacto_27_57 : pairOK_exacto t27 t57 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t57 (by decide)
theorem exacto_27_58 : pairOK_exacto t27 t58 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t58 (by decide)
theorem exacto_27_59 : pairOK_exacto t27 t59 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t59 (by decide)
theorem exacto_27_60 : pairOK_exacto t27 t60 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t60 (by decide)
theorem exacto_27_61 : pairOK_exacto t27 t61 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t61 (by decide)
theorem exacto_27_62 : pairOK_exacto t27 t62 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t62 (by decide)
theorem exacto_27_63 : pairOK_exacto t27 t63 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t63 (by decide)
theorem exacto_27_64 : pairOK_exacto t27 t64 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t64 (by decide)
theorem exacto_27_65 : pairOK_exacto t27 t65 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t65 (by decide)
theorem exacto_27_66 : pairOK_exacto t27 t66 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t66 (by decide)
theorem exacto_27_67 : pairOK_exacto t27 t67 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t67 (by decide)
theorem exacto_27_68 : pairOK_exacto t27 t68 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t68 (by decide)
theorem exacto_27_69 : pairOK_exacto t27 t69 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t69 (by decide)
theorem exacto_27_70 : pairOK_exacto t27 t70 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t70 (by decide)
theorem exacto_27_71 : pairOK_exacto t27 t71 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t71 (by decide)
theorem exacto_27_72 : pairOK_exacto t27 t72 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t72 (by decide)
theorem exacto_27_73 : pairOK_exacto t27 t73 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t73 (by decide)
theorem exacto_27_74 : pairOK_exacto t27 t74 = true :=
  pairOK_exacto_of_edgesP bbox_t27 bbox_t74 par_27_74 colf_27_74 (by decide)
theorem exacto_27_75 : pairOK_exacto t27 t75 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t75 (by decide)
theorem exacto_27_76 : pairOK_exacto t27 t76 = true :=
  pairOK_exacto_of_boxP bbox_t27 bbox_t76 (by decide)
theorem exacto_28_29 : pairOK_exacto t28 t29 = true :=
  pairOK_exacto_of_edgesP bbox_t28 bbox_t29 par_28_29 colf_28_29 (by decide)
theorem exacto_28_30 : pairOK_exacto t28 t30 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t30 (by decide)
theorem exacto_28_31 : pairOK_exacto t28 t31 = true :=
  pairOK_exacto_of_edgesP bbox_t28 bbox_t31 par_28_31 colf_28_31 (by decide)
theorem exacto_28_32 : pairOK_exacto t28 t32 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t32 (by decide)
theorem exacto_28_33 : pairOK_exacto t28 t33 = true :=
  pairOK_exacto_of_edgesP bbox_t28 bbox_t33 par_28_33 colf_28_33 (by decide)
theorem exacto_28_34 : pairOK_exacto t28 t34 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t34 (by decide)
theorem exacto_28_35 : pairOK_exacto t28 t35 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t35 (by decide)
theorem exacto_28_36 : pairOK_exacto t28 t36 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t36 (by decide)
theorem exacto_28_37 : pairOK_exacto t28 t37 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t37 (by decide)
theorem exacto_28_38 : pairOK_exacto t28 t38 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t38 (by decide)
theorem exacto_28_39 : pairOK_exacto t28 t39 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t39 (by decide)
theorem exacto_28_40 : pairOK_exacto t28 t40 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t40 (by decide)
theorem exacto_28_41 : pairOK_exacto t28 t41 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t41 (by decide)
theorem exacto_28_42 : pairOK_exacto t28 t42 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t42 (by decide)
theorem exacto_28_43 : pairOK_exacto t28 t43 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t43 (by decide)
theorem exacto_28_44 : pairOK_exacto t28 t44 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t44 (by decide)
theorem exacto_28_45 : pairOK_exacto t28 t45 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t45 (by decide)
theorem exacto_28_46 : pairOK_exacto t28 t46 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t46 (by decide)
theorem exacto_28_47 : pairOK_exacto t28 t47 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t47 (by decide)
theorem exacto_28_48 : pairOK_exacto t28 t48 = true :=
  pairOK_exacto_of_edgesP bbox_t28 bbox_t48 par_28_48 colf_28_48 (by decide)
theorem exacto_28_49 : pairOK_exacto t28 t49 = true :=
  pairOK_exacto_of_edgesP bbox_t28 bbox_t49 par_28_49 colf_28_49 (by decide)
theorem exacto_28_50 : pairOK_exacto t28 t50 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t50 (by decide)
theorem exacto_28_51 : pairOK_exacto t28 t51 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t51 (by decide)
theorem exacto_28_52 : pairOK_exacto t28 t52 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t52 (by decide)
theorem exacto_28_53 : pairOK_exacto t28 t53 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t53 (by decide)
theorem exacto_28_54 : pairOK_exacto t28 t54 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t54 (by decide)
theorem exacto_28_55 : pairOK_exacto t28 t55 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t55 (by decide)
theorem exacto_28_56 : pairOK_exacto t28 t56 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t56 (by decide)
theorem exacto_28_57 : pairOK_exacto t28 t57 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t57 (by decide)
theorem exacto_28_58 : pairOK_exacto t28 t58 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t58 (by decide)
theorem exacto_28_59 : pairOK_exacto t28 t59 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t59 (by decide)
theorem exacto_28_60 : pairOK_exacto t28 t60 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t60 (by decide)
theorem exacto_28_61 : pairOK_exacto t28 t61 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t61 (by decide)
theorem exacto_28_62 : pairOK_exacto t28 t62 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t62 (by decide)
theorem exacto_28_63 : pairOK_exacto t28 t63 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t63 (by decide)
theorem exacto_28_64 : pairOK_exacto t28 t64 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t64 (by decide)
theorem exacto_28_65 : pairOK_exacto t28 t65 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t65 (by decide)
theorem exacto_28_66 : pairOK_exacto t28 t66 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t66 (by decide)
theorem exacto_28_67 : pairOK_exacto t28 t67 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t67 (by decide)
theorem exacto_28_68 : pairOK_exacto t28 t68 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t68 (by decide)
theorem exacto_28_69 : pairOK_exacto t28 t69 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t69 (by decide)
theorem exacto_28_70 : pairOK_exacto t28 t70 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t70 (by decide)
theorem exacto_28_71 : pairOK_exacto t28 t71 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t71 (by decide)
theorem exacto_28_72 : pairOK_exacto t28 t72 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t72 (by decide)
theorem exacto_28_73 : pairOK_exacto t28 t73 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t73 (by decide)
theorem exacto_28_74 : pairOK_exacto t28 t74 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t74 (by decide)
theorem exacto_28_75 : pairOK_exacto t28 t75 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t75 (by decide)
theorem exacto_28_76 : pairOK_exacto t28 t76 = true :=
  pairOK_exacto_of_boxP bbox_t28 bbox_t76 (by decide)
theorem exacto_29_30 : pairOK_exacto t29 t30 = true :=
  pairOK_exacto_of_edgesP bbox_t29 bbox_t30 par_29_30 colf_29_30 (by decide)
theorem exacto_29_31 : pairOK_exacto t29 t31 = true :=
  pairOK_exacto_of_edgesP bbox_t29 bbox_t31 par_29_31 colf_29_31 (by decide)
theorem exacto_29_32 : pairOK_exacto t29 t32 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t32 (by decide)
theorem exacto_29_33 : pairOK_exacto t29 t33 = true :=
  pairOK_exacto_of_edgesP bbox_t29 bbox_t33 par_29_33 colf_29_33 (by decide)
theorem exacto_29_34 : pairOK_exacto t29 t34 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t34 (by decide)
theorem exacto_29_35 : pairOK_exacto t29 t35 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t35 (by decide)
theorem exacto_29_36 : pairOK_exacto t29 t36 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t36 (by decide)
theorem exacto_29_37 : pairOK_exacto t29 t37 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t37 (by decide)
theorem exacto_29_38 : pairOK_exacto t29 t38 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t38 (by decide)
theorem exacto_29_39 : pairOK_exacto t29 t39 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t39 (by decide)
theorem exacto_29_40 : pairOK_exacto t29 t40 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t40 (by decide)
theorem exacto_29_41 : pairOK_exacto t29 t41 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t41 (by decide)
theorem exacto_29_42 : pairOK_exacto t29 t42 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t42 (by decide)
theorem exacto_29_43 : pairOK_exacto t29 t43 = true :=
  pairOK_exacto_of_edgesP bbox_t29 bbox_t43 par_29_43 colf_29_43 (by decide)
theorem exacto_29_44 : pairOK_exacto t29 t44 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t44 (by decide)
theorem exacto_29_45 : pairOK_exacto t29 t45 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t45 (by decide)
theorem exacto_29_46 : pairOK_exacto t29 t46 = true :=
  pairOK_exacto_of_edgesP bbox_t29 bbox_t46 par_29_46 colf_29_46 (by decide)
theorem exacto_29_47 : pairOK_exacto t29 t47 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t47 (by decide)
theorem exacto_29_48 : pairOK_exacto t29 t48 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t48 (by decide)
theorem exacto_29_49 : pairOK_exacto t29 t49 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t49 (by decide)
theorem exacto_29_50 : pairOK_exacto t29 t50 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t50 (by decide)
theorem exacto_29_51 : pairOK_exacto t29 t51 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t51 (by decide)
theorem exacto_29_52 : pairOK_exacto t29 t52 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t52 (by decide)
theorem exacto_29_53 : pairOK_exacto t29 t53 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t53 (by decide)
theorem exacto_29_54 : pairOK_exacto t29 t54 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t54 (by decide)
theorem exacto_29_55 : pairOK_exacto t29 t55 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t55 (by decide)
theorem exacto_29_56 : pairOK_exacto t29 t56 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t56 (by decide)
theorem exacto_29_57 : pairOK_exacto t29 t57 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t57 (by decide)
theorem exacto_29_58 : pairOK_exacto t29 t58 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t58 (by decide)
theorem exacto_29_59 : pairOK_exacto t29 t59 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t59 (by decide)
theorem exacto_29_60 : pairOK_exacto t29 t60 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t60 (by decide)
theorem exacto_29_61 : pairOK_exacto t29 t61 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t61 (by decide)
theorem exacto_29_62 : pairOK_exacto t29 t62 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t62 (by decide)
theorem exacto_29_63 : pairOK_exacto t29 t63 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t63 (by decide)
theorem exacto_29_64 : pairOK_exacto t29 t64 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t64 (by decide)
theorem exacto_29_65 : pairOK_exacto t29 t65 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t65 (by decide)
theorem exacto_29_66 : pairOK_exacto t29 t66 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t66 (by decide)
theorem exacto_29_67 : pairOK_exacto t29 t67 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t67 (by decide)
theorem exacto_29_68 : pairOK_exacto t29 t68 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t68 (by decide)
theorem exacto_29_69 : pairOK_exacto t29 t69 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t69 (by decide)
theorem exacto_29_70 : pairOK_exacto t29 t70 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t70 (by decide)
theorem exacto_29_71 : pairOK_exacto t29 t71 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t71 (by decide)
theorem exacto_29_72 : pairOK_exacto t29 t72 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t72 (by decide)
theorem exacto_29_73 : pairOK_exacto t29 t73 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t73 (by decide)
theorem exacto_29_74 : pairOK_exacto t29 t74 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t74 (by decide)
theorem exacto_29_75 : pairOK_exacto t29 t75 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t75 (by decide)
theorem exacto_29_76 : pairOK_exacto t29 t76 = true :=
  pairOK_exacto_of_boxP bbox_t29 bbox_t76 (by decide)
theorem exacto_30_31 : pairOK_exacto t30 t31 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t31 (by decide)
theorem exacto_30_32 : pairOK_exacto t30 t32 = true :=
  pairOK_exacto_of_edgesP bbox_t30 bbox_t32 par_30_32 colf_30_32 (by decide)
theorem exacto_30_33 : pairOK_exacto t30 t33 = true :=
  pairOK_exacto_of_edgesP bbox_t30 bbox_t33 par_30_33 colf_30_33 (by decide)
theorem exacto_30_34 : pairOK_exacto t30 t34 = true :=
  pairOK_exacto_of_edgesP bbox_t30 bbox_t34 par_30_34 colf_30_34 (by decide)
theorem exacto_30_35 : pairOK_exacto t30 t35 = true :=
  pairOK_exacto_of_edgesP bbox_t30 bbox_t35 par_30_35 colf_30_35 (by decide)
theorem exacto_30_36 : pairOK_exacto t30 t36 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t36 (by decide)
theorem exacto_30_37 : pairOK_exacto t30 t37 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t37 (by decide)
theorem exacto_30_38 : pairOK_exacto t30 t38 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t38 (by decide)
theorem exacto_30_39 : pairOK_exacto t30 t39 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t39 (by decide)
theorem exacto_30_40 : pairOK_exacto t30 t40 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t40 (by decide)
theorem exacto_30_41 : pairOK_exacto t30 t41 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t41 (by decide)
theorem exacto_30_42 : pairOK_exacto t30 t42 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t42 (by decide)
theorem exacto_30_43 : pairOK_exacto t30 t43 = true :=
  pairOK_exacto_of_edgesP bbox_t30 bbox_t43 par_30_43 colf_30_43 (by decide)
theorem exacto_30_44 : pairOK_exacto t30 t44 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t44 (by decide)
theorem exacto_30_45 : pairOK_exacto t30 t45 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t45 (by decide)
theorem exacto_30_46 : pairOK_exacto t30 t46 = true :=
  pairOK_exacto_of_edgesP bbox_t30 bbox_t46 par_30_46 colf_30_46 (by decide)
theorem exacto_30_47 : pairOK_exacto t30 t47 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t47 (by decide)
theorem exacto_30_48 : pairOK_exacto t30 t48 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t48 (by decide)
theorem exacto_30_49 : pairOK_exacto t30 t49 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t49 (by decide)
theorem exacto_30_50 : pairOK_exacto t30 t50 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t50 (by decide)
theorem exacto_30_51 : pairOK_exacto t30 t51 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t51 (by decide)
theorem exacto_30_52 : pairOK_exacto t30 t52 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t52 (by decide)
theorem exacto_30_53 : pairOK_exacto t30 t53 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t53 (by decide)
theorem exacto_30_54 : pairOK_exacto t30 t54 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t54 (by decide)
theorem exacto_30_55 : pairOK_exacto t30 t55 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t55 (by decide)
theorem exacto_30_56 : pairOK_exacto t30 t56 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t56 (by decide)
theorem exacto_30_57 : pairOK_exacto t30 t57 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t57 (by decide)
theorem exacto_30_58 : pairOK_exacto t30 t58 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t58 (by decide)
theorem exacto_30_59 : pairOK_exacto t30 t59 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t59 (by decide)
theorem exacto_30_60 : pairOK_exacto t30 t60 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t60 (by decide)
theorem exacto_30_61 : pairOK_exacto t30 t61 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t61 (by decide)
theorem exacto_30_62 : pairOK_exacto t30 t62 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t62 (by decide)
theorem exacto_30_63 : pairOK_exacto t30 t63 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t63 (by decide)
theorem exacto_30_64 : pairOK_exacto t30 t64 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t64 (by decide)
theorem exacto_30_65 : pairOK_exacto t30 t65 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t65 (by decide)
theorem exacto_30_66 : pairOK_exacto t30 t66 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t66 (by decide)
theorem exacto_30_67 : pairOK_exacto t30 t67 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t67 (by decide)
theorem exacto_30_68 : pairOK_exacto t30 t68 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t68 (by decide)
theorem exacto_30_69 : pairOK_exacto t30 t69 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t69 (by decide)
theorem exacto_30_70 : pairOK_exacto t30 t70 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t70 (by decide)
theorem exacto_30_71 : pairOK_exacto t30 t71 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t71 (by decide)
theorem exacto_30_72 : pairOK_exacto t30 t72 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t72 (by decide)
theorem exacto_30_73 : pairOK_exacto t30 t73 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t73 (by decide)
theorem exacto_30_74 : pairOK_exacto t30 t74 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t74 (by decide)
theorem exacto_30_75 : pairOK_exacto t30 t75 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t75 (by decide)
theorem exacto_30_76 : pairOK_exacto t30 t76 = true :=
  pairOK_exacto_of_boxP bbox_t30 bbox_t76 (by decide)
theorem exacto_31_32 : pairOK_exacto t31 t32 = true :=
  pairOK_exacto_of_edgesP bbox_t31 bbox_t32 par_31_32 colf_31_32 (by decide)
theorem exacto_31_33 : pairOK_exacto t31 t33 = true :=
  pairOK_exacto_of_edgesP bbox_t31 bbox_t33 par_31_33 colf_31_33 (by decide)
theorem exacto_31_34 : pairOK_exacto t31 t34 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t34 (by decide)
theorem exacto_31_35 : pairOK_exacto t31 t35 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t35 (by decide)
theorem exacto_31_36 : pairOK_exacto t31 t36 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t36 (by decide)
theorem exacto_31_37 : pairOK_exacto t31 t37 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t37 (by decide)
theorem exacto_31_38 : pairOK_exacto t31 t38 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t38 (by decide)
theorem exacto_31_39 : pairOK_exacto t31 t39 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t39 (by decide)
theorem exacto_31_40 : pairOK_exacto t31 t40 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t40 (by decide)
theorem exacto_31_41 : pairOK_exacto t31 t41 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t41 (by decide)
theorem exacto_31_42 : pairOK_exacto t31 t42 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t42 (by decide)
theorem exacto_31_43 : pairOK_exacto t31 t43 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t43 (by decide)
theorem exacto_31_44 : pairOK_exacto t31 t44 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t44 (by decide)
theorem exacto_31_45 : pairOK_exacto t31 t45 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t45 (by decide)
theorem exacto_31_46 : pairOK_exacto t31 t46 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t46 (by decide)
theorem exacto_31_47 : pairOK_exacto t31 t47 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t47 (by decide)
theorem exacto_31_48 : pairOK_exacto t31 t48 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t48 (by decide)
theorem exacto_31_49 : pairOK_exacto t31 t49 = true :=
  pairOK_exacto_of_edgesP bbox_t31 bbox_t49 par_31_49 colf_31_49 (by decide)
theorem exacto_31_50 : pairOK_exacto t31 t50 = true :=
  pairOK_exacto_of_edgesP bbox_t31 bbox_t50 par_31_50 colf_31_50 (by decide)
theorem exacto_31_51 : pairOK_exacto t31 t51 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t51 (by decide)
theorem exacto_31_52 : pairOK_exacto t31 t52 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t52 (by decide)
theorem exacto_31_53 : pairOK_exacto t31 t53 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t53 (by decide)
theorem exacto_31_54 : pairOK_exacto t31 t54 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t54 (by decide)
theorem exacto_31_55 : pairOK_exacto t31 t55 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t55 (by decide)
theorem exacto_31_56 : pairOK_exacto t31 t56 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t56 (by decide)
theorem exacto_31_57 : pairOK_exacto t31 t57 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t57 (by decide)
theorem exacto_31_58 : pairOK_exacto t31 t58 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t58 (by decide)
theorem exacto_31_59 : pairOK_exacto t31 t59 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t59 (by decide)
theorem exacto_31_60 : pairOK_exacto t31 t60 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t60 (by decide)
theorem exacto_31_61 : pairOK_exacto t31 t61 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t61 (by decide)
theorem exacto_31_62 : pairOK_exacto t31 t62 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t62 (by decide)
theorem exacto_31_63 : pairOK_exacto t31 t63 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t63 (by decide)
theorem exacto_31_64 : pairOK_exacto t31 t64 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t64 (by decide)
theorem exacto_31_65 : pairOK_exacto t31 t65 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t65 (by decide)
theorem exacto_31_66 : pairOK_exacto t31 t66 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t66 (by decide)
theorem exacto_31_67 : pairOK_exacto t31 t67 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t67 (by decide)
theorem exacto_31_68 : pairOK_exacto t31 t68 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t68 (by decide)
theorem exacto_31_69 : pairOK_exacto t31 t69 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t69 (by decide)
theorem exacto_31_70 : pairOK_exacto t31 t70 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t70 (by decide)
theorem exacto_31_71 : pairOK_exacto t31 t71 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t71 (by decide)
theorem exacto_31_72 : pairOK_exacto t31 t72 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t72 (by decide)
theorem exacto_31_73 : pairOK_exacto t31 t73 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t73 (by decide)
theorem exacto_31_74 : pairOK_exacto t31 t74 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t74 (by decide)
theorem exacto_31_75 : pairOK_exacto t31 t75 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t75 (by decide)
theorem exacto_31_76 : pairOK_exacto t31 t76 = true :=
  pairOK_exacto_of_boxP bbox_t31 bbox_t76 (by decide)
theorem exacto_32_33 : pairOK_exacto t32 t33 = true :=
  pairOK_exacto_of_edgesP bbox_t32 bbox_t33 par_32_33 colf_32_33 (by decide)
theorem exacto_32_34 : pairOK_exacto t32 t34 = true :=
  pairOK_exacto_of_edgesP bbox_t32 bbox_t34 par_32_34 colf_32_34 (by decide)
theorem exacto_32_35 : pairOK_exacto t32 t35 = true :=
  pairOK_exacto_of_edgesP bbox_t32 bbox_t35 par_32_35 colf_32_35 (by decide)
theorem exacto_32_36 : pairOK_exacto t32 t36 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t36 (by decide)
theorem exacto_32_37 : pairOK_exacto t32 t37 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t37 (by decide)
theorem exacto_32_38 : pairOK_exacto t32 t38 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t38 (by decide)
theorem exacto_32_39 : pairOK_exacto t32 t39 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t39 (by decide)
theorem exacto_32_40 : pairOK_exacto t32 t40 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t40 (by decide)
theorem exacto_32_41 : pairOK_exacto t32 t41 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t41 (by decide)
theorem exacto_32_42 : pairOK_exacto t32 t42 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t42 (by decide)
theorem exacto_32_43 : pairOK_exacto t32 t43 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t43 (by decide)
theorem exacto_32_44 : pairOK_exacto t32 t44 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t44 (by decide)
theorem exacto_32_45 : pairOK_exacto t32 t45 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t45 (by decide)
theorem exacto_32_46 : pairOK_exacto t32 t46 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t46 (by decide)
theorem exacto_32_47 : pairOK_exacto t32 t47 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t47 (by decide)
theorem exacto_32_48 : pairOK_exacto t32 t48 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t48 (by decide)
theorem exacto_32_49 : pairOK_exacto t32 t49 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t49 (by decide)
theorem exacto_32_50 : pairOK_exacto t32 t50 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t50 (by decide)
theorem exacto_32_51 : pairOK_exacto t32 t51 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t51 (by decide)
theorem exacto_32_52 : pairOK_exacto t32 t52 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t52 (by decide)
theorem exacto_32_53 : pairOK_exacto t32 t53 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t53 (by decide)
theorem exacto_32_54 : pairOK_exacto t32 t54 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t54 (by decide)
theorem exacto_32_55 : pairOK_exacto t32 t55 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t55 (by decide)
theorem exacto_32_56 : pairOK_exacto t32 t56 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t56 (by decide)
theorem exacto_32_57 : pairOK_exacto t32 t57 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t57 (by decide)
theorem exacto_32_58 : pairOK_exacto t32 t58 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t58 (by decide)
theorem exacto_32_59 : pairOK_exacto t32 t59 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t59 (by decide)
theorem exacto_32_60 : pairOK_exacto t32 t60 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t60 (by decide)
theorem exacto_32_61 : pairOK_exacto t32 t61 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t61 (by decide)
theorem exacto_32_62 : pairOK_exacto t32 t62 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t62 (by decide)
theorem exacto_32_63 : pairOK_exacto t32 t63 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t63 (by decide)
theorem exacto_32_64 : pairOK_exacto t32 t64 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t64 (by decide)
theorem exacto_32_65 : pairOK_exacto t32 t65 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t65 (by decide)
theorem exacto_32_66 : pairOK_exacto t32 t66 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t66 (by decide)
theorem exacto_32_67 : pairOK_exacto t32 t67 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t67 (by decide)
theorem exacto_32_68 : pairOK_exacto t32 t68 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t68 (by decide)
theorem exacto_32_69 : pairOK_exacto t32 t69 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t69 (by decide)
theorem exacto_32_70 : pairOK_exacto t32 t70 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t70 (by decide)
theorem exacto_32_71 : pairOK_exacto t32 t71 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t71 (by decide)
theorem exacto_32_72 : pairOK_exacto t32 t72 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t72 (by decide)
theorem exacto_32_73 : pairOK_exacto t32 t73 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t73 (by decide)
theorem exacto_32_74 : pairOK_exacto t32 t74 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t74 (by decide)
theorem exacto_32_75 : pairOK_exacto t32 t75 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t75 (by decide)
theorem exacto_32_76 : pairOK_exacto t32 t76 = true :=
  pairOK_exacto_of_boxP bbox_t32 bbox_t76 (by decide)
theorem exacto_33_34 : pairOK_exacto t33 t34 = true :=
  pairOK_exacto_of_edgesP bbox_t33 bbox_t34 par_33_34 colf_33_34 (by decide)
theorem exacto_33_35 : pairOK_exacto t33 t35 = true :=
  pairOK_exacto_of_edgesP bbox_t33 bbox_t35 par_33_35 colf_33_35 (by decide)
theorem exacto_33_36 : pairOK_exacto t33 t36 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t36 (by decide)
theorem exacto_33_37 : pairOK_exacto t33 t37 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t37 (by decide)
theorem exacto_33_38 : pairOK_exacto t33 t38 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t38 (by decide)
theorem exacto_33_39 : pairOK_exacto t33 t39 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t39 (by decide)
theorem exacto_33_40 : pairOK_exacto t33 t40 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t40 (by decide)
theorem exacto_33_41 : pairOK_exacto t33 t41 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t41 (by decide)
theorem exacto_33_42 : pairOK_exacto t33 t42 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t42 (by decide)
theorem exacto_33_43 : pairOK_exacto t33 t43 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t43 (by decide)
theorem exacto_33_44 : pairOK_exacto t33 t44 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t44 (by decide)
theorem exacto_33_45 : pairOK_exacto t33 t45 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t45 (by decide)
theorem exacto_33_46 : pairOK_exacto t33 t46 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t46 (by decide)
theorem exacto_33_47 : pairOK_exacto t33 t47 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t47 (by decide)
theorem exacto_33_48 : pairOK_exacto t33 t48 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t48 (by decide)
theorem exacto_33_49 : pairOK_exacto t33 t49 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t49 (by decide)
theorem exacto_33_50 : pairOK_exacto t33 t50 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t50 (by decide)
theorem exacto_33_51 : pairOK_exacto t33 t51 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t51 (by decide)
theorem exacto_33_52 : pairOK_exacto t33 t52 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t52 (by decide)
theorem exacto_33_53 : pairOK_exacto t33 t53 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t53 (by decide)
theorem exacto_33_54 : pairOK_exacto t33 t54 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t54 (by decide)
theorem exacto_33_55 : pairOK_exacto t33 t55 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t55 (by decide)
theorem exacto_33_56 : pairOK_exacto t33 t56 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t56 (by decide)
theorem exacto_33_57 : pairOK_exacto t33 t57 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t57 (by decide)
theorem exacto_33_58 : pairOK_exacto t33 t58 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t58 (by decide)
theorem exacto_33_59 : pairOK_exacto t33 t59 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t59 (by decide)
theorem exacto_33_60 : pairOK_exacto t33 t60 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t60 (by decide)
theorem exacto_33_61 : pairOK_exacto t33 t61 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t61 (by decide)
theorem exacto_33_62 : pairOK_exacto t33 t62 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t62 (by decide)
theorem exacto_33_63 : pairOK_exacto t33 t63 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t63 (by decide)
theorem exacto_33_64 : pairOK_exacto t33 t64 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t64 (by decide)
theorem exacto_33_65 : pairOK_exacto t33 t65 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t65 (by decide)
theorem exacto_33_66 : pairOK_exacto t33 t66 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t66 (by decide)
theorem exacto_33_67 : pairOK_exacto t33 t67 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t67 (by decide)
theorem exacto_33_68 : pairOK_exacto t33 t68 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t68 (by decide)
theorem exacto_33_69 : pairOK_exacto t33 t69 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t69 (by decide)
theorem exacto_33_70 : pairOK_exacto t33 t70 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t70 (by decide)
theorem exacto_33_71 : pairOK_exacto t33 t71 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t71 (by decide)
theorem exacto_33_72 : pairOK_exacto t33 t72 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t72 (by decide)
theorem exacto_33_73 : pairOK_exacto t33 t73 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t73 (by decide)
theorem exacto_33_74 : pairOK_exacto t33 t74 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t74 (by decide)
theorem exacto_33_75 : pairOK_exacto t33 t75 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t75 (by decide)
theorem exacto_33_76 : pairOK_exacto t33 t76 = true :=
  pairOK_exacto_of_boxP bbox_t33 bbox_t76 (by decide)
theorem exacto_34_35 : pairOK_exacto t34 t35 = true :=
  pairOK_exacto_of_edgesP bbox_t34 bbox_t35 par_34_35 colf_34_35 (by decide)
theorem exacto_34_36 : pairOK_exacto t34 t36 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t36 (by decide)
theorem exacto_34_37 : pairOK_exacto t34 t37 = true :=
  pairOK_exacto_of_edgesP bbox_t34 bbox_t37 par_34_37 colf_34_37 (by decide)
theorem exacto_34_38 : pairOK_exacto t34 t38 = true :=
  pairOK_exacto_of_edgesP bbox_t34 bbox_t38 par_34_38 colf_34_38 (by decide)
theorem exacto_34_39 : pairOK_exacto t34 t39 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t39 (by decide)
theorem exacto_34_40 : pairOK_exacto t34 t40 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t40 (by decide)
theorem exacto_34_41 : pairOK_exacto t34 t41 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t41 (by decide)
theorem exacto_34_42 : pairOK_exacto t34 t42 = true :=
  pairOK_exacto_of_edgesP bbox_t34 bbox_t42 par_34_42 colf_34_42 (by decide)
theorem exacto_34_43 : pairOK_exacto t34 t43 = true :=
  pairOK_exacto_of_edgesP bbox_t34 bbox_t43 par_34_43 colf_34_43 (by decide)
theorem exacto_34_44 : pairOK_exacto t34 t44 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t44 (by decide)
theorem exacto_34_45 : pairOK_exacto t34 t45 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t45 (by decide)
theorem exacto_34_46 : pairOK_exacto t34 t46 = true :=
  pairOK_exacto_of_edgesP bbox_t34 bbox_t46 par_34_46 colf_34_46 (by decide)
theorem exacto_34_47 : pairOK_exacto t34 t47 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t47 (by decide)
theorem exacto_34_48 : pairOK_exacto t34 t48 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t48 (by decide)
theorem exacto_34_49 : pairOK_exacto t34 t49 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t49 (by decide)
theorem exacto_34_50 : pairOK_exacto t34 t50 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t50 (by decide)
theorem exacto_34_51 : pairOK_exacto t34 t51 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t51 (by decide)
theorem exacto_34_52 : pairOK_exacto t34 t52 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t52 (by decide)
theorem exacto_34_53 : pairOK_exacto t34 t53 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t53 (by decide)
theorem exacto_34_54 : pairOK_exacto t34 t54 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t54 (by decide)
theorem exacto_34_55 : pairOK_exacto t34 t55 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t55 (by decide)
theorem exacto_34_56 : pairOK_exacto t34 t56 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t56 (by decide)
theorem exacto_34_57 : pairOK_exacto t34 t57 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t57 (by decide)
theorem exacto_34_58 : pairOK_exacto t34 t58 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t58 (by decide)
theorem exacto_34_59 : pairOK_exacto t34 t59 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t59 (by decide)
theorem exacto_34_60 : pairOK_exacto t34 t60 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t60 (by decide)
theorem exacto_34_61 : pairOK_exacto t34 t61 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t61 (by decide)
theorem exacto_34_62 : pairOK_exacto t34 t62 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t62 (by decide)
theorem exacto_34_63 : pairOK_exacto t34 t63 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t63 (by decide)
theorem exacto_34_64 : pairOK_exacto t34 t64 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t64 (by decide)
theorem exacto_34_65 : pairOK_exacto t34 t65 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t65 (by decide)
theorem exacto_34_66 : pairOK_exacto t34 t66 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t66 (by decide)
theorem exacto_34_67 : pairOK_exacto t34 t67 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t67 (by decide)
theorem exacto_34_68 : pairOK_exacto t34 t68 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t68 (by decide)
theorem exacto_34_69 : pairOK_exacto t34 t69 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t69 (by decide)
theorem exacto_34_70 : pairOK_exacto t34 t70 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t70 (by decide)
theorem exacto_34_71 : pairOK_exacto t34 t71 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t71 (by decide)
theorem exacto_34_72 : pairOK_exacto t34 t72 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t72 (by decide)
theorem exacto_34_73 : pairOK_exacto t34 t73 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t73 (by decide)
theorem exacto_34_74 : pairOK_exacto t34 t74 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t74 (by decide)
theorem exacto_34_75 : pairOK_exacto t34 t75 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t75 (by decide)
theorem exacto_34_76 : pairOK_exacto t34 t76 = true :=
  pairOK_exacto_of_boxP bbox_t34 bbox_t76 (by decide)
theorem exacto_35_36 : pairOK_exacto t35 t36 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t36 (by decide)
theorem exacto_35_37 : pairOK_exacto t35 t37 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t37 (by decide)
theorem exacto_35_38 : pairOK_exacto t35 t38 = true :=
  pairOK_exacto_of_edgesP bbox_t35 bbox_t38 par_35_38 colf_35_38 (by decide)
theorem exacto_35_39 : pairOK_exacto t35 t39 = true :=
  pairOK_exacto_of_edgesP bbox_t35 bbox_t39 par_35_39 colf_35_39 (by decide)
theorem exacto_35_40 : pairOK_exacto t35 t40 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t40 (by decide)
theorem exacto_35_41 : pairOK_exacto t35 t41 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t41 (by decide)
theorem exacto_35_42 : pairOK_exacto t35 t42 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t42 (by decide)
theorem exacto_35_43 : pairOK_exacto t35 t43 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t43 (by decide)
theorem exacto_35_44 : pairOK_exacto t35 t44 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t44 (by decide)
theorem exacto_35_45 : pairOK_exacto t35 t45 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t45 (by decide)
theorem exacto_35_46 : pairOK_exacto t35 t46 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t46 (by decide)
theorem exacto_35_47 : pairOK_exacto t35 t47 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t47 (by decide)
theorem exacto_35_48 : pairOK_exacto t35 t48 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t48 (by decide)
theorem exacto_35_49 : pairOK_exacto t35 t49 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t49 (by decide)
theorem exacto_35_50 : pairOK_exacto t35 t50 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t50 (by decide)
theorem exacto_35_51 : pairOK_exacto t35 t51 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t51 (by decide)
theorem exacto_35_52 : pairOK_exacto t35 t52 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t52 (by decide)
theorem exacto_35_53 : pairOK_exacto t35 t53 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t53 (by decide)
theorem exacto_35_54 : pairOK_exacto t35 t54 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t54 (by decide)
theorem exacto_35_55 : pairOK_exacto t35 t55 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t55 (by decide)
theorem exacto_35_56 : pairOK_exacto t35 t56 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t56 (by decide)
theorem exacto_35_57 : pairOK_exacto t35 t57 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t57 (by decide)
theorem exacto_35_58 : pairOK_exacto t35 t58 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t58 (by decide)
theorem exacto_35_59 : pairOK_exacto t35 t59 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t59 (by decide)
theorem exacto_35_60 : pairOK_exacto t35 t60 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t60 (by decide)
theorem exacto_35_61 : pairOK_exacto t35 t61 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t61 (by decide)
theorem exacto_35_62 : pairOK_exacto t35 t62 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t62 (by decide)
theorem exacto_35_63 : pairOK_exacto t35 t63 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t63 (by decide)
theorem exacto_35_64 : pairOK_exacto t35 t64 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t64 (by decide)
theorem exacto_35_65 : pairOK_exacto t35 t65 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t65 (by decide)
theorem exacto_35_66 : pairOK_exacto t35 t66 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t66 (by decide)
theorem exacto_35_67 : pairOK_exacto t35 t67 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t67 (by decide)
theorem exacto_35_68 : pairOK_exacto t35 t68 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t68 (by decide)
theorem exacto_35_69 : pairOK_exacto t35 t69 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t69 (by decide)
theorem exacto_35_70 : pairOK_exacto t35 t70 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t70 (by decide)
theorem exacto_35_71 : pairOK_exacto t35 t71 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t71 (by decide)
theorem exacto_35_72 : pairOK_exacto t35 t72 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t72 (by decide)
theorem exacto_35_73 : pairOK_exacto t35 t73 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t73 (by decide)
theorem exacto_35_74 : pairOK_exacto t35 t74 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t74 (by decide)
theorem exacto_35_75 : pairOK_exacto t35 t75 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t75 (by decide)
theorem exacto_35_76 : pairOK_exacto t35 t76 = true :=
  pairOK_exacto_of_boxP bbox_t35 bbox_t76 (by decide)
theorem exacto_36_37 : pairOK_exacto t36 t37 = true :=
  pairOK_exacto_of_edgesP bbox_t36 bbox_t37 par_36_37 colf_36_37 (by decide)
theorem exacto_36_38 : pairOK_exacto t36 t38 = true :=
  pairOK_exacto_of_edgesP bbox_t36 bbox_t38 par_36_38 colf_36_38 (by decide)
theorem exacto_36_39 : pairOK_exacto t36 t39 = true :=
  pairOK_exacto_of_edgesP bbox_t36 bbox_t39 par_36_39 colf_36_39 (by decide)
theorem exacto_36_40 : pairOK_exacto t36 t40 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t40 (by decide)
theorem exacto_36_41 : pairOK_exacto t36 t41 = true :=
  pairOK_exacto_of_edgesP bbox_t36 bbox_t41 par_36_41 colf_36_41 (by decide)
theorem exacto_36_42 : pairOK_exacto t36 t42 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t42 (by decide)
theorem exacto_36_43 : pairOK_exacto t36 t43 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t43 (by decide)
theorem exacto_36_44 : pairOK_exacto t36 t44 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t44 (by decide)
theorem exacto_36_45 : pairOK_exacto t36 t45 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t45 (by decide)
theorem exacto_36_46 : pairOK_exacto t36 t46 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t46 (by decide)
theorem exacto_36_47 : pairOK_exacto t36 t47 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t47 (by decide)
theorem exacto_36_48 : pairOK_exacto t36 t48 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t48 (by decide)
theorem exacto_36_49 : pairOK_exacto t36 t49 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t49 (by decide)
theorem exacto_36_50 : pairOK_exacto t36 t50 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t50 (by decide)
theorem exacto_36_51 : pairOK_exacto t36 t51 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t51 (by decide)
theorem exacto_36_52 : pairOK_exacto t36 t52 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t52 (by decide)
theorem exacto_36_53 : pairOK_exacto t36 t53 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t53 (by decide)
theorem exacto_36_54 : pairOK_exacto t36 t54 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t54 (by decide)
theorem exacto_36_55 : pairOK_exacto t36 t55 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t55 (by decide)
theorem exacto_36_56 : pairOK_exacto t36 t56 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t56 (by decide)
theorem exacto_36_57 : pairOK_exacto t36 t57 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t57 (by decide)
theorem exacto_36_58 : pairOK_exacto t36 t58 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t58 (by decide)
theorem exacto_36_59 : pairOK_exacto t36 t59 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t59 (by decide)
theorem exacto_36_60 : pairOK_exacto t36 t60 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t60 (by decide)
theorem exacto_36_61 : pairOK_exacto t36 t61 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t61 (by decide)
theorem exacto_36_62 : pairOK_exacto t36 t62 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t62 (by decide)
theorem exacto_36_63 : pairOK_exacto t36 t63 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t63 (by decide)
theorem exacto_36_64 : pairOK_exacto t36 t64 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t64 (by decide)
theorem exacto_36_65 : pairOK_exacto t36 t65 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t65 (by decide)
theorem exacto_36_66 : pairOK_exacto t36 t66 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t66 (by decide)
theorem exacto_36_67 : pairOK_exacto t36 t67 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t67 (by decide)
theorem exacto_36_68 : pairOK_exacto t36 t68 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t68 (by decide)
theorem exacto_36_69 : pairOK_exacto t36 t69 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t69 (by decide)
theorem exacto_36_70 : pairOK_exacto t36 t70 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t70 (by decide)
theorem exacto_36_71 : pairOK_exacto t36 t71 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t71 (by decide)
theorem exacto_36_72 : pairOK_exacto t36 t72 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t72 (by decide)
theorem exacto_36_73 : pairOK_exacto t36 t73 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t73 (by decide)
theorem exacto_36_74 : pairOK_exacto t36 t74 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t74 (by decide)
theorem exacto_36_75 : pairOK_exacto t36 t75 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t75 (by decide)
theorem exacto_36_76 : pairOK_exacto t36 t76 = true :=
  pairOK_exacto_of_boxP bbox_t36 bbox_t76 (by decide)
theorem exacto_37_38 : pairOK_exacto t37 t38 = true :=
  pairOK_exacto_of_edgesP bbox_t37 bbox_t38 par_37_38 colf_37_38 (by decide)
theorem exacto_37_39 : pairOK_exacto t37 t39 = true :=
  pairOK_exacto_of_edgesP bbox_t37 bbox_t39 par_37_39 colf_37_39 (by decide)
theorem exacto_37_40 : pairOK_exacto t37 t40 = true :=
  pairOK_exacto_of_edgesP bbox_t37 bbox_t40 par_37_40 colf_37_40 (by decide)
theorem exacto_37_41 : pairOK_exacto t37 t41 = true :=
  pairOK_exacto_of_edgesP bbox_t37 bbox_t41 par_37_41 colf_37_41 (by decide)
theorem exacto_37_42 : pairOK_exacto t37 t42 = true :=
  pairOK_exacto_of_edgesP bbox_t37 bbox_t42 par_37_42 colf_37_42 (by decide)
theorem exacto_37_43 : pairOK_exacto t37 t43 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t43 (by decide)
theorem exacto_37_44 : pairOK_exacto t37 t44 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t44 (by decide)
theorem exacto_37_45 : pairOK_exacto t37 t45 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t45 (by decide)
theorem exacto_37_46 : pairOK_exacto t37 t46 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t46 (by decide)
theorem exacto_37_47 : pairOK_exacto t37 t47 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t47 (by decide)
theorem exacto_37_48 : pairOK_exacto t37 t48 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t48 (by decide)
theorem exacto_37_49 : pairOK_exacto t37 t49 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t49 (by decide)
theorem exacto_37_50 : pairOK_exacto t37 t50 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t50 (by decide)
theorem exacto_37_51 : pairOK_exacto t37 t51 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t51 (by decide)
theorem exacto_37_52 : pairOK_exacto t37 t52 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t52 (by decide)
theorem exacto_37_53 : pairOK_exacto t37 t53 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t53 (by decide)
theorem exacto_37_54 : pairOK_exacto t37 t54 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t54 (by decide)
theorem exacto_37_55 : pairOK_exacto t37 t55 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t55 (by decide)
theorem exacto_37_56 : pairOK_exacto t37 t56 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t56 (by decide)
theorem exacto_37_57 : pairOK_exacto t37 t57 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t57 (by decide)
theorem exacto_37_58 : pairOK_exacto t37 t58 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t58 (by decide)
theorem exacto_37_59 : pairOK_exacto t37 t59 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t59 (by decide)
theorem exacto_37_60 : pairOK_exacto t37 t60 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t60 (by decide)
theorem exacto_37_61 : pairOK_exacto t37 t61 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t61 (by decide)
theorem exacto_37_62 : pairOK_exacto t37 t62 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t62 (by decide)
theorem exacto_37_63 : pairOK_exacto t37 t63 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t63 (by decide)
theorem exacto_37_64 : pairOK_exacto t37 t64 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t64 (by decide)
theorem exacto_37_65 : pairOK_exacto t37 t65 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t65 (by decide)
theorem exacto_37_66 : pairOK_exacto t37 t66 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t66 (by decide)
theorem exacto_37_67 : pairOK_exacto t37 t67 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t67 (by decide)
theorem exacto_37_68 : pairOK_exacto t37 t68 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t68 (by decide)
theorem exacto_37_69 : pairOK_exacto t37 t69 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t69 (by decide)
theorem exacto_37_70 : pairOK_exacto t37 t70 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t70 (by decide)
theorem exacto_37_71 : pairOK_exacto t37 t71 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t71 (by decide)
theorem exacto_37_72 : pairOK_exacto t37 t72 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t72 (by decide)
theorem exacto_37_73 : pairOK_exacto t37 t73 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t73 (by decide)
theorem exacto_37_74 : pairOK_exacto t37 t74 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t74 (by decide)
theorem exacto_37_75 : pairOK_exacto t37 t75 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t75 (by decide)
theorem exacto_37_76 : pairOK_exacto t37 t76 = true :=
  pairOK_exacto_of_boxP bbox_t37 bbox_t76 (by decide)
theorem exacto_38_39 : pairOK_exacto t38 t39 = true :=
  pairOK_exacto_of_edgesP bbox_t38 bbox_t39 par_38_39 colf_38_39 (by decide)
theorem exacto_38_40 : pairOK_exacto t38 t40 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t40 (by decide)
theorem exacto_38_41 : pairOK_exacto t38 t41 = true :=
  pairOK_exacto_of_edgesP bbox_t38 bbox_t41 par_38_41 colf_38_41 (by decide)
theorem exacto_38_42 : pairOK_exacto t38 t42 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t42 (by decide)
theorem exacto_38_43 : pairOK_exacto t38 t43 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t43 (by decide)
theorem exacto_38_44 : pairOK_exacto t38 t44 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t44 (by decide)
theorem exacto_38_45 : pairOK_exacto t38 t45 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t45 (by decide)
theorem exacto_38_46 : pairOK_exacto t38 t46 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t46 (by decide)
theorem exacto_38_47 : pairOK_exacto t38 t47 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t47 (by decide)
theorem exacto_38_48 : pairOK_exacto t38 t48 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t48 (by decide)
theorem exacto_38_49 : pairOK_exacto t38 t49 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t49 (by decide)
theorem exacto_38_50 : pairOK_exacto t38 t50 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t50 (by decide)
theorem exacto_38_51 : pairOK_exacto t38 t51 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t51 (by decide)
theorem exacto_38_52 : pairOK_exacto t38 t52 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t52 (by decide)
theorem exacto_38_53 : pairOK_exacto t38 t53 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t53 (by decide)
theorem exacto_38_54 : pairOK_exacto t38 t54 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t54 (by decide)
theorem exacto_38_55 : pairOK_exacto t38 t55 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t55 (by decide)
theorem exacto_38_56 : pairOK_exacto t38 t56 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t56 (by decide)
theorem exacto_38_57 : pairOK_exacto t38 t57 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t57 (by decide)
theorem exacto_38_58 : pairOK_exacto t38 t58 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t58 (by decide)
theorem exacto_38_59 : pairOK_exacto t38 t59 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t59 (by decide)
theorem exacto_38_60 : pairOK_exacto t38 t60 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t60 (by decide)
theorem exacto_38_61 : pairOK_exacto t38 t61 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t61 (by decide)
theorem exacto_38_62 : pairOK_exacto t38 t62 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t62 (by decide)
theorem exacto_38_63 : pairOK_exacto t38 t63 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t63 (by decide)
theorem exacto_38_64 : pairOK_exacto t38 t64 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t64 (by decide)
theorem exacto_38_65 : pairOK_exacto t38 t65 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t65 (by decide)
theorem exacto_38_66 : pairOK_exacto t38 t66 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t66 (by decide)
theorem exacto_38_67 : pairOK_exacto t38 t67 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t67 (by decide)
theorem exacto_38_68 : pairOK_exacto t38 t68 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t68 (by decide)
theorem exacto_38_69 : pairOK_exacto t38 t69 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t69 (by decide)
theorem exacto_38_70 : pairOK_exacto t38 t70 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t70 (by decide)
theorem exacto_38_71 : pairOK_exacto t38 t71 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t71 (by decide)
theorem exacto_38_72 : pairOK_exacto t38 t72 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t72 (by decide)
theorem exacto_38_73 : pairOK_exacto t38 t73 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t73 (by decide)
theorem exacto_38_74 : pairOK_exacto t38 t74 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t74 (by decide)
theorem exacto_38_75 : pairOK_exacto t38 t75 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t75 (by decide)
theorem exacto_38_76 : pairOK_exacto t38 t76 = true :=
  pairOK_exacto_of_boxP bbox_t38 bbox_t76 (by decide)
theorem exacto_39_40 : pairOK_exacto t39 t40 = true :=
  pairOK_exacto_of_edgesP bbox_t39 bbox_t40 par_39_40 colf_39_40 (by decide)
theorem exacto_39_41 : pairOK_exacto t39 t41 = true :=
  pairOK_exacto_of_edgesP bbox_t39 bbox_t41 par_39_41 colf_39_41 (by decide)
theorem exacto_39_42 : pairOK_exacto t39 t42 = true :=
  pairOK_exacto_of_edgesP bbox_t39 bbox_t42 par_39_42 colf_39_42 (by decide)
theorem exacto_39_43 : pairOK_exacto t39 t43 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t43 (by decide)
theorem exacto_39_44 : pairOK_exacto t39 t44 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t44 (by decide)
theorem exacto_39_45 : pairOK_exacto t39 t45 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t45 (by decide)
theorem exacto_39_46 : pairOK_exacto t39 t46 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t46 (by decide)
theorem exacto_39_47 : pairOK_exacto t39 t47 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t47 (by decide)
theorem exacto_39_48 : pairOK_exacto t39 t48 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t48 (by decide)
theorem exacto_39_49 : pairOK_exacto t39 t49 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t49 (by decide)
theorem exacto_39_50 : pairOK_exacto t39 t50 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t50 (by decide)
theorem exacto_39_51 : pairOK_exacto t39 t51 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t51 (by decide)
theorem exacto_39_52 : pairOK_exacto t39 t52 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t52 (by decide)
theorem exacto_39_53 : pairOK_exacto t39 t53 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t53 (by decide)
theorem exacto_39_54 : pairOK_exacto t39 t54 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t54 (by decide)
theorem exacto_39_55 : pairOK_exacto t39 t55 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t55 (by decide)
theorem exacto_39_56 : pairOK_exacto t39 t56 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t56 (by decide)
theorem exacto_39_57 : pairOK_exacto t39 t57 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t57 (by decide)
theorem exacto_39_58 : pairOK_exacto t39 t58 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t58 (by decide)
theorem exacto_39_59 : pairOK_exacto t39 t59 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t59 (by decide)
theorem exacto_39_60 : pairOK_exacto t39 t60 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t60 (by decide)
theorem exacto_39_61 : pairOK_exacto t39 t61 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t61 (by decide)
theorem exacto_39_62 : pairOK_exacto t39 t62 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t62 (by decide)
theorem exacto_39_63 : pairOK_exacto t39 t63 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t63 (by decide)
theorem exacto_39_64 : pairOK_exacto t39 t64 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t64 (by decide)
theorem exacto_39_65 : pairOK_exacto t39 t65 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t65 (by decide)
theorem exacto_39_66 : pairOK_exacto t39 t66 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t66 (by decide)
theorem exacto_39_67 : pairOK_exacto t39 t67 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t67 (by decide)
theorem exacto_39_68 : pairOK_exacto t39 t68 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t68 (by decide)
theorem exacto_39_69 : pairOK_exacto t39 t69 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t69 (by decide)
theorem exacto_39_70 : pairOK_exacto t39 t70 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t70 (by decide)
theorem exacto_39_71 : pairOK_exacto t39 t71 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t71 (by decide)
theorem exacto_39_72 : pairOK_exacto t39 t72 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t72 (by decide)
theorem exacto_39_73 : pairOK_exacto t39 t73 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t73 (by decide)
theorem exacto_39_74 : pairOK_exacto t39 t74 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t74 (by decide)
theorem exacto_39_75 : pairOK_exacto t39 t75 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t75 (by decide)
theorem exacto_39_76 : pairOK_exacto t39 t76 = true :=
  pairOK_exacto_of_boxP bbox_t39 bbox_t76 (by decide)
theorem exacto_40_41 : pairOK_exacto t40 t41 = true :=
  pairOK_exacto_of_edgesP bbox_t40 bbox_t41 par_40_41 colf_40_41 (by decide)
theorem exacto_40_42 : pairOK_exacto t40 t42 = true :=
  pairOK_exacto_of_edgesP bbox_t40 bbox_t42 par_40_42 colf_40_42 (by decide)
theorem exacto_40_43 : pairOK_exacto t40 t43 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t43 (by decide)
theorem exacto_40_44 : pairOK_exacto t40 t44 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t44 (by decide)
theorem exacto_40_45 : pairOK_exacto t40 t45 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t45 (by decide)
theorem exacto_40_46 : pairOK_exacto t40 t46 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t46 (by decide)
theorem exacto_40_47 : pairOK_exacto t40 t47 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t47 (by decide)
theorem exacto_40_48 : pairOK_exacto t40 t48 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t48 (by decide)
theorem exacto_40_49 : pairOK_exacto t40 t49 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t49 (by decide)
theorem exacto_40_50 : pairOK_exacto t40 t50 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t50 (by decide)
theorem exacto_40_51 : pairOK_exacto t40 t51 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t51 (by decide)
theorem exacto_40_52 : pairOK_exacto t40 t52 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t52 (by decide)
theorem exacto_40_53 : pairOK_exacto t40 t53 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t53 (by decide)
theorem exacto_40_54 : pairOK_exacto t40 t54 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t54 (by decide)
theorem exacto_40_55 : pairOK_exacto t40 t55 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t55 (by decide)
theorem exacto_40_56 : pairOK_exacto t40 t56 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t56 (by decide)
theorem exacto_40_57 : pairOK_exacto t40 t57 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t57 (by decide)
theorem exacto_40_58 : pairOK_exacto t40 t58 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t58 (by decide)
theorem exacto_40_59 : pairOK_exacto t40 t59 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t59 (by decide)
theorem exacto_40_60 : pairOK_exacto t40 t60 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t60 (by decide)
theorem exacto_40_61 : pairOK_exacto t40 t61 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t61 (by decide)
theorem exacto_40_62 : pairOK_exacto t40 t62 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t62 (by decide)
theorem exacto_40_63 : pairOK_exacto t40 t63 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t63 (by decide)
theorem exacto_40_64 : pairOK_exacto t40 t64 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t64 (by decide)
theorem exacto_40_65 : pairOK_exacto t40 t65 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t65 (by decide)
theorem exacto_40_66 : pairOK_exacto t40 t66 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t66 (by decide)
theorem exacto_40_67 : pairOK_exacto t40 t67 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t67 (by decide)
theorem exacto_40_68 : pairOK_exacto t40 t68 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t68 (by decide)
theorem exacto_40_69 : pairOK_exacto t40 t69 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t69 (by decide)
theorem exacto_40_70 : pairOK_exacto t40 t70 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t70 (by decide)
theorem exacto_40_71 : pairOK_exacto t40 t71 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t71 (by decide)
theorem exacto_40_72 : pairOK_exacto t40 t72 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t72 (by decide)
theorem exacto_40_73 : pairOK_exacto t40 t73 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t73 (by decide)
theorem exacto_40_74 : pairOK_exacto t40 t74 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t74 (by decide)
theorem exacto_40_75 : pairOK_exacto t40 t75 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t75 (by decide)
theorem exacto_40_76 : pairOK_exacto t40 t76 = true :=
  pairOK_exacto_of_boxP bbox_t40 bbox_t76 (by decide)
theorem exacto_41_42 : pairOK_exacto t41 t42 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t42 (by decide)
theorem exacto_41_43 : pairOK_exacto t41 t43 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t43 (by decide)
theorem exacto_41_44 : pairOK_exacto t41 t44 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t44 (by decide)
theorem exacto_41_45 : pairOK_exacto t41 t45 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t45 (by decide)
theorem exacto_41_46 : pairOK_exacto t41 t46 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t46 (by decide)
theorem exacto_41_47 : pairOK_exacto t41 t47 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t47 (by decide)
theorem exacto_41_48 : pairOK_exacto t41 t48 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t48 (by decide)
theorem exacto_41_49 : pairOK_exacto t41 t49 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t49 (by decide)
theorem exacto_41_50 : pairOK_exacto t41 t50 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t50 (by decide)
theorem exacto_41_51 : pairOK_exacto t41 t51 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t51 (by decide)
theorem exacto_41_52 : pairOK_exacto t41 t52 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t52 (by decide)
theorem exacto_41_53 : pairOK_exacto t41 t53 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t53 (by decide)
theorem exacto_41_54 : pairOK_exacto t41 t54 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t54 (by decide)
theorem exacto_41_55 : pairOK_exacto t41 t55 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t55 (by decide)
theorem exacto_41_56 : pairOK_exacto t41 t56 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t56 (by decide)
theorem exacto_41_57 : pairOK_exacto t41 t57 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t57 (by decide)
theorem exacto_41_58 : pairOK_exacto t41 t58 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t58 (by decide)
theorem exacto_41_59 : pairOK_exacto t41 t59 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t59 (by decide)
theorem exacto_41_60 : pairOK_exacto t41 t60 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t60 (by decide)
theorem exacto_41_61 : pairOK_exacto t41 t61 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t61 (by decide)
theorem exacto_41_62 : pairOK_exacto t41 t62 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t62 (by decide)
theorem exacto_41_63 : pairOK_exacto t41 t63 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t63 (by decide)
theorem exacto_41_64 : pairOK_exacto t41 t64 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t64 (by decide)
theorem exacto_41_65 : pairOK_exacto t41 t65 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t65 (by decide)
theorem exacto_41_66 : pairOK_exacto t41 t66 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t66 (by decide)
theorem exacto_41_67 : pairOK_exacto t41 t67 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t67 (by decide)
theorem exacto_41_68 : pairOK_exacto t41 t68 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t68 (by decide)
theorem exacto_41_69 : pairOK_exacto t41 t69 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t69 (by decide)
theorem exacto_41_70 : pairOK_exacto t41 t70 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t70 (by decide)
theorem exacto_41_71 : pairOK_exacto t41 t71 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t71 (by decide)
theorem exacto_41_72 : pairOK_exacto t41 t72 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t72 (by decide)
theorem exacto_41_73 : pairOK_exacto t41 t73 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t73 (by decide)
theorem exacto_41_74 : pairOK_exacto t41 t74 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t74 (by decide)
theorem exacto_41_75 : pairOK_exacto t41 t75 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t75 (by decide)
theorem exacto_41_76 : pairOK_exacto t41 t76 = true :=
  pairOK_exacto_of_boxP bbox_t41 bbox_t76 (by decide)
theorem exacto_42_43 : pairOK_exacto t42 t43 = true :=
  pairOK_exacto_of_edgesP bbox_t42 bbox_t43 par_42_43 colf_42_43 (by decide)
theorem exacto_42_44 : pairOK_exacto t42 t44 = true :=
  pairOK_exacto_of_edgesP bbox_t42 bbox_t44 par_42_44 colf_42_44 (by decide)
theorem exacto_42_45 : pairOK_exacto t42 t45 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t45 (by decide)
theorem exacto_42_46 : pairOK_exacto t42 t46 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t46 (by decide)
theorem exacto_42_47 : pairOK_exacto t42 t47 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t47 (by decide)
theorem exacto_42_48 : pairOK_exacto t42 t48 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t48 (by decide)
theorem exacto_42_49 : pairOK_exacto t42 t49 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t49 (by decide)
theorem exacto_42_50 : pairOK_exacto t42 t50 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t50 (by decide)
theorem exacto_42_51 : pairOK_exacto t42 t51 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t51 (by decide)
theorem exacto_42_52 : pairOK_exacto t42 t52 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t52 (by decide)
theorem exacto_42_53 : pairOK_exacto t42 t53 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t53 (by decide)
theorem exacto_42_54 : pairOK_exacto t42 t54 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t54 (by decide)
theorem exacto_42_55 : pairOK_exacto t42 t55 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t55 (by decide)
theorem exacto_42_56 : pairOK_exacto t42 t56 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t56 (by decide)
theorem exacto_42_57 : pairOK_exacto t42 t57 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t57 (by decide)
theorem exacto_42_58 : pairOK_exacto t42 t58 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t58 (by decide)
theorem exacto_42_59 : pairOK_exacto t42 t59 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t59 (by decide)
theorem exacto_42_60 : pairOK_exacto t42 t60 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t60 (by decide)
theorem exacto_42_61 : pairOK_exacto t42 t61 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t61 (by decide)
theorem exacto_42_62 : pairOK_exacto t42 t62 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t62 (by decide)
theorem exacto_42_63 : pairOK_exacto t42 t63 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t63 (by decide)
theorem exacto_42_64 : pairOK_exacto t42 t64 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t64 (by decide)
theorem exacto_42_65 : pairOK_exacto t42 t65 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t65 (by decide)
theorem exacto_42_66 : pairOK_exacto t42 t66 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t66 (by decide)
theorem exacto_42_67 : pairOK_exacto t42 t67 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t67 (by decide)
theorem exacto_42_68 : pairOK_exacto t42 t68 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t68 (by decide)
theorem exacto_42_69 : pairOK_exacto t42 t69 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t69 (by decide)
theorem exacto_42_70 : pairOK_exacto t42 t70 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t70 (by decide)
theorem exacto_42_71 : pairOK_exacto t42 t71 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t71 (by decide)
theorem exacto_42_72 : pairOK_exacto t42 t72 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t72 (by decide)
theorem exacto_42_73 : pairOK_exacto t42 t73 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t73 (by decide)
theorem exacto_42_74 : pairOK_exacto t42 t74 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t74 (by decide)
theorem exacto_42_75 : pairOK_exacto t42 t75 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t75 (by decide)
theorem exacto_42_76 : pairOK_exacto t42 t76 = true :=
  pairOK_exacto_of_boxP bbox_t42 bbox_t76 (by decide)
theorem exacto_43_44 : pairOK_exacto t43 t44 = true :=
  pairOK_exacto_of_edgesP bbox_t43 bbox_t44 par_43_44 colf_43_44 (by decide)
theorem exacto_43_45 : pairOK_exacto t43 t45 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t45 (by decide)
theorem exacto_43_46 : pairOK_exacto t43 t46 = true :=
  pairOK_exacto_of_edgesP bbox_t43 bbox_t46 par_43_46 colf_43_46 (by decide)
theorem exacto_43_47 : pairOK_exacto t43 t47 = true :=
  pairOK_exacto_of_edgesP bbox_t43 bbox_t47 par_43_47 colf_43_47 (by decide)
theorem exacto_43_48 : pairOK_exacto t43 t48 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t48 (by decide)
theorem exacto_43_49 : pairOK_exacto t43 t49 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t49 (by decide)
theorem exacto_43_50 : pairOK_exacto t43 t50 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t50 (by decide)
theorem exacto_43_51 : pairOK_exacto t43 t51 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t51 (by decide)
theorem exacto_43_52 : pairOK_exacto t43 t52 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t52 (by decide)
theorem exacto_43_53 : pairOK_exacto t43 t53 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t53 (by decide)
theorem exacto_43_54 : pairOK_exacto t43 t54 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t54 (by decide)
theorem exacto_43_55 : pairOK_exacto t43 t55 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t55 (by decide)
theorem exacto_43_56 : pairOK_exacto t43 t56 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t56 (by decide)
theorem exacto_43_57 : pairOK_exacto t43 t57 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t57 (by decide)
theorem exacto_43_58 : pairOK_exacto t43 t58 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t58 (by decide)
theorem exacto_43_59 : pairOK_exacto t43 t59 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t59 (by decide)
theorem exacto_43_60 : pairOK_exacto t43 t60 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t60 (by decide)
theorem exacto_43_61 : pairOK_exacto t43 t61 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t61 (by decide)
theorem exacto_43_62 : pairOK_exacto t43 t62 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t62 (by decide)
theorem exacto_43_63 : pairOK_exacto t43 t63 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t63 (by decide)
theorem exacto_43_64 : pairOK_exacto t43 t64 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t64 (by decide)
theorem exacto_43_65 : pairOK_exacto t43 t65 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t65 (by decide)
theorem exacto_43_66 : pairOK_exacto t43 t66 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t66 (by decide)
theorem exacto_43_67 : pairOK_exacto t43 t67 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t67 (by decide)
theorem exacto_43_68 : pairOK_exacto t43 t68 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t68 (by decide)
theorem exacto_43_69 : pairOK_exacto t43 t69 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t69 (by decide)
theorem exacto_43_70 : pairOK_exacto t43 t70 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t70 (by decide)
theorem exacto_43_71 : pairOK_exacto t43 t71 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t71 (by decide)
theorem exacto_43_72 : pairOK_exacto t43 t72 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t72 (by decide)
theorem exacto_43_73 : pairOK_exacto t43 t73 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t73 (by decide)
theorem exacto_43_74 : pairOK_exacto t43 t74 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t74 (by decide)
theorem exacto_43_75 : pairOK_exacto t43 t75 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t75 (by decide)
theorem exacto_43_76 : pairOK_exacto t43 t76 = true :=
  pairOK_exacto_of_boxP bbox_t43 bbox_t76 (by decide)
theorem exacto_44_45 : pairOK_exacto t44 t45 = true :=
  pairOK_exacto_of_edgesP bbox_t44 bbox_t45 par_44_45 colf_44_45 (by decide)
theorem exacto_44_46 : pairOK_exacto t44 t46 = true :=
  pairOK_exacto_of_edgesP bbox_t44 bbox_t46 par_44_46 colf_44_46 (by decide)
theorem exacto_44_47 : pairOK_exacto t44 t47 = true :=
  pairOK_exacto_of_edgesP bbox_t44 bbox_t47 par_44_47 colf_44_47 (by decide)
theorem exacto_44_48 : pairOK_exacto t44 t48 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t48 (by decide)
theorem exacto_44_49 : pairOK_exacto t44 t49 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t49 (by decide)
theorem exacto_44_50 : pairOK_exacto t44 t50 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t50 (by decide)
theorem exacto_44_51 : pairOK_exacto t44 t51 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t51 (by decide)
theorem exacto_44_52 : pairOK_exacto t44 t52 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t52 (by decide)
theorem exacto_44_53 : pairOK_exacto t44 t53 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t53 (by decide)
theorem exacto_44_54 : pairOK_exacto t44 t54 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t54 (by decide)
theorem exacto_44_55 : pairOK_exacto t44 t55 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t55 (by decide)
theorem exacto_44_56 : pairOK_exacto t44 t56 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t56 (by decide)
theorem exacto_44_57 : pairOK_exacto t44 t57 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t57 (by decide)
theorem exacto_44_58 : pairOK_exacto t44 t58 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t58 (by decide)
theorem exacto_44_59 : pairOK_exacto t44 t59 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t59 (by decide)
theorem exacto_44_60 : pairOK_exacto t44 t60 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t60 (by decide)
theorem exacto_44_61 : pairOK_exacto t44 t61 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t61 (by decide)
theorem exacto_44_62 : pairOK_exacto t44 t62 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t62 (by decide)
theorem exacto_44_63 : pairOK_exacto t44 t63 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t63 (by decide)
theorem exacto_44_64 : pairOK_exacto t44 t64 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t64 (by decide)
theorem exacto_44_65 : pairOK_exacto t44 t65 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t65 (by decide)
theorem exacto_44_66 : pairOK_exacto t44 t66 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t66 (by decide)
theorem exacto_44_67 : pairOK_exacto t44 t67 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t67 (by decide)
theorem exacto_44_68 : pairOK_exacto t44 t68 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t68 (by decide)
theorem exacto_44_69 : pairOK_exacto t44 t69 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t69 (by decide)
theorem exacto_44_70 : pairOK_exacto t44 t70 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t70 (by decide)
theorem exacto_44_71 : pairOK_exacto t44 t71 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t71 (by decide)
theorem exacto_44_72 : pairOK_exacto t44 t72 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t72 (by decide)
theorem exacto_44_73 : pairOK_exacto t44 t73 = true :=
  pairOK_exacto_of_edgesP bbox_t44 bbox_t73 par_44_73 colf_44_73 (by decide)
theorem exacto_44_74 : pairOK_exacto t44 t74 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t74 (by decide)
theorem exacto_44_75 : pairOK_exacto t44 t75 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t75 (by decide)
theorem exacto_44_76 : pairOK_exacto t44 t76 = true :=
  pairOK_exacto_of_boxP bbox_t44 bbox_t76 (by decide)
theorem exacto_45_46 : pairOK_exacto t45 t46 = true :=
  pairOK_exacto_of_edgesP bbox_t45 bbox_t46 par_45_46 colf_45_46 (by decide)
theorem exacto_45_47 : pairOK_exacto t45 t47 = true :=
  pairOK_exacto_of_edgesP bbox_t45 bbox_t47 par_45_47 colf_45_47 (by decide)
theorem exacto_45_48 : pairOK_exacto t45 t48 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t48 (by decide)
theorem exacto_45_49 : pairOK_exacto t45 t49 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t49 (by decide)
theorem exacto_45_50 : pairOK_exacto t45 t50 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t50 (by decide)
theorem exacto_45_51 : pairOK_exacto t45 t51 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t51 (by decide)
theorem exacto_45_52 : pairOK_exacto t45 t52 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t52 (by decide)
theorem exacto_45_53 : pairOK_exacto t45 t53 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t53 (by decide)
theorem exacto_45_54 : pairOK_exacto t45 t54 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t54 (by decide)
theorem exacto_45_55 : pairOK_exacto t45 t55 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t55 (by decide)
theorem exacto_45_56 : pairOK_exacto t45 t56 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t56 (by decide)
theorem exacto_45_57 : pairOK_exacto t45 t57 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t57 (by decide)
theorem exacto_45_58 : pairOK_exacto t45 t58 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t58 (by decide)
theorem exacto_45_59 : pairOK_exacto t45 t59 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t59 (by decide)
theorem exacto_45_60 : pairOK_exacto t45 t60 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t60 (by decide)
theorem exacto_45_61 : pairOK_exacto t45 t61 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t61 (by decide)
theorem exacto_45_62 : pairOK_exacto t45 t62 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t62 (by decide)
theorem exacto_45_63 : pairOK_exacto t45 t63 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t63 (by decide)
theorem exacto_45_64 : pairOK_exacto t45 t64 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t64 (by decide)
theorem exacto_45_65 : pairOK_exacto t45 t65 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t65 (by decide)
theorem exacto_45_66 : pairOK_exacto t45 t66 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t66 (by decide)
theorem exacto_45_67 : pairOK_exacto t45 t67 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t67 (by decide)
theorem exacto_45_68 : pairOK_exacto t45 t68 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t68 (by decide)
theorem exacto_45_69 : pairOK_exacto t45 t69 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t69 (by decide)
theorem exacto_45_70 : pairOK_exacto t45 t70 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t70 (by decide)
theorem exacto_45_71 : pairOK_exacto t45 t71 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t71 (by decide)
theorem exacto_45_72 : pairOK_exacto t45 t72 = true :=
  pairOK_exacto_of_edgesP bbox_t45 bbox_t72 par_45_72 colf_45_72 (by decide)
theorem exacto_45_73 : pairOK_exacto t45 t73 = true :=
  pairOK_exacto_of_edgesP bbox_t45 bbox_t73 par_45_73 colf_45_73 (by decide)
theorem exacto_45_74 : pairOK_exacto t45 t74 = true :=
  pairOK_exacto_of_edgesP bbox_t45 bbox_t74 par_45_74 colf_45_74 (by decide)
theorem exacto_45_75 : pairOK_exacto t45 t75 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t75 (by decide)
theorem exacto_45_76 : pairOK_exacto t45 t76 = true :=
  pairOK_exacto_of_boxP bbox_t45 bbox_t76 (by decide)
theorem exacto_46_47 : pairOK_exacto t46 t47 = true :=
  pairOK_exacto_of_edgesP bbox_t46 bbox_t47 par_46_47 colf_46_47 (by decide)
theorem exacto_46_48 : pairOK_exacto t46 t48 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t48 (by decide)
theorem exacto_46_49 : pairOK_exacto t46 t49 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t49 (by decide)
theorem exacto_46_50 : pairOK_exacto t46 t50 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t50 (by decide)
theorem exacto_46_51 : pairOK_exacto t46 t51 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t51 (by decide)
theorem exacto_46_52 : pairOK_exacto t46 t52 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t52 (by decide)
theorem exacto_46_53 : pairOK_exacto t46 t53 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t53 (by decide)
theorem exacto_46_54 : pairOK_exacto t46 t54 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t54 (by decide)
theorem exacto_46_55 : pairOK_exacto t46 t55 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t55 (by decide)
theorem exacto_46_56 : pairOK_exacto t46 t56 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t56 (by decide)
theorem exacto_46_57 : pairOK_exacto t46 t57 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t57 (by decide)
theorem exacto_46_58 : pairOK_exacto t46 t58 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t58 (by decide)
theorem exacto_46_59 : pairOK_exacto t46 t59 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t59 (by decide)
theorem exacto_46_60 : pairOK_exacto t46 t60 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t60 (by decide)
theorem exacto_46_61 : pairOK_exacto t46 t61 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t61 (by decide)
theorem exacto_46_62 : pairOK_exacto t46 t62 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t62 (by decide)
theorem exacto_46_63 : pairOK_exacto t46 t63 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t63 (by decide)
theorem exacto_46_64 : pairOK_exacto t46 t64 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t64 (by decide)
theorem exacto_46_65 : pairOK_exacto t46 t65 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t65 (by decide)
theorem exacto_46_66 : pairOK_exacto t46 t66 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t66 (by decide)
theorem exacto_46_67 : pairOK_exacto t46 t67 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t67 (by decide)
theorem exacto_46_68 : pairOK_exacto t46 t68 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t68 (by decide)
theorem exacto_46_69 : pairOK_exacto t46 t69 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t69 (by decide)
theorem exacto_46_70 : pairOK_exacto t46 t70 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t70 (by decide)
theorem exacto_46_71 : pairOK_exacto t46 t71 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t71 (by decide)
theorem exacto_46_72 : pairOK_exacto t46 t72 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t72 (by decide)
theorem exacto_46_73 : pairOK_exacto t46 t73 = true :=
  pairOK_exacto_of_edgesP bbox_t46 bbox_t73 par_46_73 colf_46_73 (by decide)
theorem exacto_46_74 : pairOK_exacto t46 t74 = true :=
  pairOK_exacto_of_edgesP bbox_t46 bbox_t74 par_46_74 colf_46_74 (by decide)
theorem exacto_46_75 : pairOK_exacto t46 t75 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t75 (by decide)
theorem exacto_46_76 : pairOK_exacto t46 t76 = true :=
  pairOK_exacto_of_boxP bbox_t46 bbox_t76 (by decide)
theorem exacto_47_48 : pairOK_exacto t47 t48 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t48 (by decide)
theorem exacto_47_49 : pairOK_exacto t47 t49 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t49 (by decide)
theorem exacto_47_50 : pairOK_exacto t47 t50 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t50 (by decide)
theorem exacto_47_51 : pairOK_exacto t47 t51 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t51 (by decide)
theorem exacto_47_52 : pairOK_exacto t47 t52 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t52 (by decide)
theorem exacto_47_53 : pairOK_exacto t47 t53 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t53 (by decide)
theorem exacto_47_54 : pairOK_exacto t47 t54 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t54 (by decide)
theorem exacto_47_55 : pairOK_exacto t47 t55 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t55 (by decide)
theorem exacto_47_56 : pairOK_exacto t47 t56 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t56 (by decide)
theorem exacto_47_57 : pairOK_exacto t47 t57 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t57 (by decide)
theorem exacto_47_58 : pairOK_exacto t47 t58 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t58 (by decide)
theorem exacto_47_59 : pairOK_exacto t47 t59 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t59 (by decide)
theorem exacto_47_60 : pairOK_exacto t47 t60 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t60 (by decide)
theorem exacto_47_61 : pairOK_exacto t47 t61 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t61 (by decide)
theorem exacto_47_62 : pairOK_exacto t47 t62 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t62 (by decide)
theorem exacto_47_63 : pairOK_exacto t47 t63 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t63 (by decide)
theorem exacto_47_64 : pairOK_exacto t47 t64 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t64 (by decide)
theorem exacto_47_65 : pairOK_exacto t47 t65 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t65 (by decide)
theorem exacto_47_66 : pairOK_exacto t47 t66 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t66 (by decide)
theorem exacto_47_67 : pairOK_exacto t47 t67 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t67 (by decide)
theorem exacto_47_68 : pairOK_exacto t47 t68 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t68 (by decide)
theorem exacto_47_69 : pairOK_exacto t47 t69 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t69 (by decide)
theorem exacto_47_70 : pairOK_exacto t47 t70 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t70 (by decide)
theorem exacto_47_71 : pairOK_exacto t47 t71 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t71 (by decide)
theorem exacto_47_72 : pairOK_exacto t47 t72 = true :=
  pairOK_exacto_of_edgesP bbox_t47 bbox_t72 par_47_72 colf_47_72 (by decide)
theorem exacto_47_73 : pairOK_exacto t47 t73 = true :=
  pairOK_exacto_of_edgesP bbox_t47 bbox_t73 par_47_73 colf_47_73 (by decide)
theorem exacto_47_74 : pairOK_exacto t47 t74 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t74 (by decide)
theorem exacto_47_75 : pairOK_exacto t47 t75 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t75 (by decide)
theorem exacto_47_76 : pairOK_exacto t47 t76 = true :=
  pairOK_exacto_of_boxP bbox_t47 bbox_t76 (by decide)
theorem exacto_48_49 : pairOK_exacto t48 t49 = true :=
  pairOK_exacto_of_edgesP bbox_t48 bbox_t49 par_48_49 colf_48_49 (by decide)
theorem exacto_48_50 : pairOK_exacto t48 t50 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t50 (by decide)
theorem exacto_48_51 : pairOK_exacto t48 t51 = true :=
  pairOK_exacto_of_edgesP bbox_t48 bbox_t51 par_48_51 colf_48_51 (by decide)
theorem exacto_48_52 : pairOK_exacto t48 t52 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t52 (by decide)
theorem exacto_48_53 : pairOK_exacto t48 t53 = true :=
  pairOK_exacto_of_edgesP bbox_t48 bbox_t53 par_48_53 colf_48_53 (by decide)
theorem exacto_48_54 : pairOK_exacto t48 t54 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t54 (by decide)
theorem exacto_48_55 : pairOK_exacto t48 t55 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t55 (by decide)
theorem exacto_48_56 : pairOK_exacto t48 t56 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t56 (by decide)
theorem exacto_48_57 : pairOK_exacto t48 t57 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t57 (by decide)
theorem exacto_48_58 : pairOK_exacto t48 t58 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t58 (by decide)
theorem exacto_48_59 : pairOK_exacto t48 t59 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t59 (by decide)
theorem exacto_48_60 : pairOK_exacto t48 t60 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t60 (by decide)
theorem exacto_48_61 : pairOK_exacto t48 t61 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t61 (by decide)
theorem exacto_48_62 : pairOK_exacto t48 t62 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t62 (by decide)
theorem exacto_48_63 : pairOK_exacto t48 t63 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t63 (by decide)
theorem exacto_48_64 : pairOK_exacto t48 t64 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t64 (by decide)
theorem exacto_48_65 : pairOK_exacto t48 t65 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t65 (by decide)
theorem exacto_48_66 : pairOK_exacto t48 t66 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t66 (by decide)
theorem exacto_48_67 : pairOK_exacto t48 t67 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t67 (by decide)
theorem exacto_48_68 : pairOK_exacto t48 t68 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t68 (by decide)
theorem exacto_48_69 : pairOK_exacto t48 t69 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t69 (by decide)
theorem exacto_48_70 : pairOK_exacto t48 t70 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t70 (by decide)
theorem exacto_48_71 : pairOK_exacto t48 t71 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t71 (by decide)
theorem exacto_48_72 : pairOK_exacto t48 t72 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t72 (by decide)
theorem exacto_48_73 : pairOK_exacto t48 t73 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t73 (by decide)
theorem exacto_48_74 : pairOK_exacto t48 t74 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t74 (by decide)
theorem exacto_48_75 : pairOK_exacto t48 t75 = true :=
  pairOK_exacto_of_edgesP bbox_t48 bbox_t75 par_48_75 colf_48_75 (by decide)
theorem exacto_48_76 : pairOK_exacto t48 t76 = true :=
  pairOK_exacto_of_boxP bbox_t48 bbox_t76 (by decide)
theorem exacto_49_50 : pairOK_exacto t49 t50 = true :=
  pairOK_exacto_of_edgesP bbox_t49 bbox_t50 par_49_50 colf_49_50 (by decide)
theorem exacto_49_51 : pairOK_exacto t49 t51 = true :=
  pairOK_exacto_of_edgesP bbox_t49 bbox_t51 par_49_51 colf_49_51 (by decide)
theorem exacto_49_52 : pairOK_exacto t49 t52 = true :=
  pairOK_exacto_of_edgesP bbox_t49 bbox_t52 par_49_52 colf_49_52 (by decide)
theorem exacto_49_53 : pairOK_exacto t49 t53 = true :=
  pairOK_exacto_of_edgesP bbox_t49 bbox_t53 par_49_53 colf_49_53 (by decide)
theorem exacto_49_54 : pairOK_exacto t49 t54 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t54 (by decide)
theorem exacto_49_55 : pairOK_exacto t49 t55 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t55 (by decide)
theorem exacto_49_56 : pairOK_exacto t49 t56 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t56 (by decide)
theorem exacto_49_57 : pairOK_exacto t49 t57 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t57 (by decide)
theorem exacto_49_58 : pairOK_exacto t49 t58 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t58 (by decide)
theorem exacto_49_59 : pairOK_exacto t49 t59 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t59 (by decide)
theorem exacto_49_60 : pairOK_exacto t49 t60 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t60 (by decide)
theorem exacto_49_61 : pairOK_exacto t49 t61 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t61 (by decide)
theorem exacto_49_62 : pairOK_exacto t49 t62 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t62 (by decide)
theorem exacto_49_63 : pairOK_exacto t49 t63 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t63 (by decide)
theorem exacto_49_64 : pairOK_exacto t49 t64 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t64 (by decide)
theorem exacto_49_65 : pairOK_exacto t49 t65 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t65 (by decide)
theorem exacto_49_66 : pairOK_exacto t49 t66 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t66 (by decide)
theorem exacto_49_67 : pairOK_exacto t49 t67 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t67 (by decide)
theorem exacto_49_68 : pairOK_exacto t49 t68 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t68 (by decide)
theorem exacto_49_69 : pairOK_exacto t49 t69 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t69 (by decide)
theorem exacto_49_70 : pairOK_exacto t49 t70 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t70 (by decide)
theorem exacto_49_71 : pairOK_exacto t49 t71 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t71 (by decide)
theorem exacto_49_72 : pairOK_exacto t49 t72 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t72 (by decide)
theorem exacto_49_73 : pairOK_exacto t49 t73 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t73 (by decide)
theorem exacto_49_74 : pairOK_exacto t49 t74 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t74 (by decide)
theorem exacto_49_75 : pairOK_exacto t49 t75 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t75 (by decide)
theorem exacto_49_76 : pairOK_exacto t49 t76 = true :=
  pairOK_exacto_of_boxP bbox_t49 bbox_t76 (by decide)
theorem exacto_50_51 : pairOK_exacto t50 t51 = true :=
  pairOK_exacto_of_edgesP bbox_t50 bbox_t51 par_50_51 colf_50_51 (by decide)
theorem exacto_50_52 : pairOK_exacto t50 t52 = true :=
  pairOK_exacto_of_edgesP bbox_t50 bbox_t52 par_50_52 colf_50_52 (by decide)
theorem exacto_50_53 : pairOK_exacto t50 t53 = true :=
  pairOK_exacto_of_edgesP bbox_t50 bbox_t53 par_50_53 colf_50_53 (by decide)
theorem exacto_50_54 : pairOK_exacto t50 t54 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t54 (by decide)
theorem exacto_50_55 : pairOK_exacto t50 t55 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t55 (by decide)
theorem exacto_50_56 : pairOK_exacto t50 t56 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t56 (by decide)
theorem exacto_50_57 : pairOK_exacto t50 t57 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t57 (by decide)
theorem exacto_50_58 : pairOK_exacto t50 t58 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t58 (by decide)
theorem exacto_50_59 : pairOK_exacto t50 t59 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t59 (by decide)
theorem exacto_50_60 : pairOK_exacto t50 t60 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t60 (by decide)
theorem exacto_50_61 : pairOK_exacto t50 t61 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t61 (by decide)
theorem exacto_50_62 : pairOK_exacto t50 t62 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t62 (by decide)
theorem exacto_50_63 : pairOK_exacto t50 t63 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t63 (by decide)
theorem exacto_50_64 : pairOK_exacto t50 t64 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t64 (by decide)
theorem exacto_50_65 : pairOK_exacto t50 t65 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t65 (by decide)
theorem exacto_50_66 : pairOK_exacto t50 t66 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t66 (by decide)
theorem exacto_50_67 : pairOK_exacto t50 t67 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t67 (by decide)
theorem exacto_50_68 : pairOK_exacto t50 t68 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t68 (by decide)
theorem exacto_50_69 : pairOK_exacto t50 t69 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t69 (by decide)
theorem exacto_50_70 : pairOK_exacto t50 t70 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t70 (by decide)
theorem exacto_50_71 : pairOK_exacto t50 t71 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t71 (by decide)
theorem exacto_50_72 : pairOK_exacto t50 t72 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t72 (by decide)
theorem exacto_50_73 : pairOK_exacto t50 t73 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t73 (by decide)
theorem exacto_50_74 : pairOK_exacto t50 t74 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t74 (by decide)
theorem exacto_50_75 : pairOK_exacto t50 t75 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t75 (by decide)
theorem exacto_50_76 : pairOK_exacto t50 t76 = true :=
  pairOK_exacto_of_boxP bbox_t50 bbox_t76 (by decide)
theorem exacto_51_52 : pairOK_exacto t51 t52 = true :=
  pairOK_exacto_of_edgesP bbox_t51 bbox_t52 par_51_52 colf_51_52 (by decide)
theorem exacto_51_53 : pairOK_exacto t51 t53 = true :=
  pairOK_exacto_of_edgesP bbox_t51 bbox_t53 par_51_53 colf_51_53 (by decide)
theorem exacto_51_54 : pairOK_exacto t51 t54 = true :=
  pairOK_exacto_of_edgesP bbox_t51 bbox_t54 par_51_54 colf_51_54 (by decide)
theorem exacto_51_55 : pairOK_exacto t51 t55 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t55 (by decide)
theorem exacto_51_56 : pairOK_exacto t51 t56 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t56 (by decide)
theorem exacto_51_57 : pairOK_exacto t51 t57 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t57 (by decide)
theorem exacto_51_58 : pairOK_exacto t51 t58 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t58 (by decide)
theorem exacto_51_59 : pairOK_exacto t51 t59 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t59 (by decide)
theorem exacto_51_60 : pairOK_exacto t51 t60 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t60 (by decide)
theorem exacto_51_61 : pairOK_exacto t51 t61 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t61 (by decide)
theorem exacto_51_62 : pairOK_exacto t51 t62 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t62 (by decide)
theorem exacto_51_63 : pairOK_exacto t51 t63 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t63 (by decide)
theorem exacto_51_64 : pairOK_exacto t51 t64 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t64 (by decide)
theorem exacto_51_65 : pairOK_exacto t51 t65 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t65 (by decide)
theorem exacto_51_66 : pairOK_exacto t51 t66 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t66 (by decide)
theorem exacto_51_67 : pairOK_exacto t51 t67 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t67 (by decide)
theorem exacto_51_68 : pairOK_exacto t51 t68 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t68 (by decide)
theorem exacto_51_69 : pairOK_exacto t51 t69 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t69 (by decide)
theorem exacto_51_70 : pairOK_exacto t51 t70 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t70 (by decide)
theorem exacto_51_71 : pairOK_exacto t51 t71 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t71 (by decide)
theorem exacto_51_72 : pairOK_exacto t51 t72 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t72 (by decide)
theorem exacto_51_73 : pairOK_exacto t51 t73 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t73 (by decide)
theorem exacto_51_74 : pairOK_exacto t51 t74 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t74 (by decide)
theorem exacto_51_75 : pairOK_exacto t51 t75 = true :=
  pairOK_exacto_of_edgesP bbox_t51 bbox_t75 par_51_75 colf_51_75 (by decide)
theorem exacto_51_76 : pairOK_exacto t51 t76 = true :=
  pairOK_exacto_of_boxP bbox_t51 bbox_t76 (by decide)
theorem exacto_52_53 : pairOK_exacto t52 t53 = true :=
  pairOK_exacto_of_edgesP bbox_t52 bbox_t53 par_52_53 colf_52_53 (by decide)
theorem exacto_52_54 : pairOK_exacto t52 t54 = true :=
  pairOK_exacto_of_edgesP bbox_t52 bbox_t54 par_52_54 colf_52_54 (by decide)
theorem exacto_52_55 : pairOK_exacto t52 t55 = true :=
  pairOK_exacto_of_edgesP bbox_t52 bbox_t55 par_52_55 colf_52_55 (by decide)
theorem exacto_52_56 : pairOK_exacto t52 t56 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t56 (by decide)
theorem exacto_52_57 : pairOK_exacto t52 t57 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t57 (by decide)
theorem exacto_52_58 : pairOK_exacto t52 t58 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t58 (by decide)
theorem exacto_52_59 : pairOK_exacto t52 t59 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t59 (by decide)
theorem exacto_52_60 : pairOK_exacto t52 t60 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t60 (by decide)
theorem exacto_52_61 : pairOK_exacto t52 t61 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t61 (by decide)
theorem exacto_52_62 : pairOK_exacto t52 t62 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t62 (by decide)
theorem exacto_52_63 : pairOK_exacto t52 t63 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t63 (by decide)
theorem exacto_52_64 : pairOK_exacto t52 t64 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t64 (by decide)
theorem exacto_52_65 : pairOK_exacto t52 t65 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t65 (by decide)
theorem exacto_52_66 : pairOK_exacto t52 t66 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t66 (by decide)
theorem exacto_52_67 : pairOK_exacto t52 t67 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t67 (by decide)
theorem exacto_52_68 : pairOK_exacto t52 t68 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t68 (by decide)
theorem exacto_52_69 : pairOK_exacto t52 t69 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t69 (by decide)
theorem exacto_52_70 : pairOK_exacto t52 t70 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t70 (by decide)
theorem exacto_52_71 : pairOK_exacto t52 t71 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t71 (by decide)
theorem exacto_52_72 : pairOK_exacto t52 t72 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t72 (by decide)
theorem exacto_52_73 : pairOK_exacto t52 t73 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t73 (by decide)
theorem exacto_52_74 : pairOK_exacto t52 t74 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t74 (by decide)
theorem exacto_52_75 : pairOK_exacto t52 t75 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t75 (by decide)
theorem exacto_52_76 : pairOK_exacto t52 t76 = true :=
  pairOK_exacto_of_boxP bbox_t52 bbox_t76 (by decide)
theorem exacto_53_54 : pairOK_exacto t53 t54 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t54 (by decide)
theorem exacto_53_55 : pairOK_exacto t53 t55 = true :=
  pairOK_exacto_of_edgesP bbox_t53 bbox_t55 par_53_55 colf_53_55 (by decide)
theorem exacto_53_56 : pairOK_exacto t53 t56 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t56 (by decide)
theorem exacto_53_57 : pairOK_exacto t53 t57 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t57 (by decide)
theorem exacto_53_58 : pairOK_exacto t53 t58 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t58 (by decide)
theorem exacto_53_59 : pairOK_exacto t53 t59 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t59 (by decide)
theorem exacto_53_60 : pairOK_exacto t53 t60 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t60 (by decide)
theorem exacto_53_61 : pairOK_exacto t53 t61 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t61 (by decide)
theorem exacto_53_62 : pairOK_exacto t53 t62 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t62 (by decide)
theorem exacto_53_63 : pairOK_exacto t53 t63 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t63 (by decide)
theorem exacto_53_64 : pairOK_exacto t53 t64 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t64 (by decide)
theorem exacto_53_65 : pairOK_exacto t53 t65 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t65 (by decide)
theorem exacto_53_66 : pairOK_exacto t53 t66 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t66 (by decide)
theorem exacto_53_67 : pairOK_exacto t53 t67 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t67 (by decide)
theorem exacto_53_68 : pairOK_exacto t53 t68 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t68 (by decide)
theorem exacto_53_69 : pairOK_exacto t53 t69 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t69 (by decide)
theorem exacto_53_70 : pairOK_exacto t53 t70 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t70 (by decide)
theorem exacto_53_71 : pairOK_exacto t53 t71 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t71 (by decide)
theorem exacto_53_72 : pairOK_exacto t53 t72 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t72 (by decide)
theorem exacto_53_73 : pairOK_exacto t53 t73 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t73 (by decide)
theorem exacto_53_74 : pairOK_exacto t53 t74 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t74 (by decide)
theorem exacto_53_75 : pairOK_exacto t53 t75 = true :=
  pairOK_exacto_of_edgesP bbox_t53 bbox_t75 par_53_75 colf_53_75 (by decide)
theorem exacto_53_76 : pairOK_exacto t53 t76 = true :=
  pairOK_exacto_of_boxP bbox_t53 bbox_t76 (by decide)
theorem exacto_54_55 : pairOK_exacto t54 t55 = true :=
  pairOK_exacto_of_edgesP bbox_t54 bbox_t55 par_54_55 colf_54_55 (by decide)
theorem exacto_54_56 : pairOK_exacto t54 t56 = true :=
  pairOK_exacto_of_boxP bbox_t54 bbox_t56 (by decide)
theorem exacto_54_57 : pairOK_exacto t54 t57 = true :=
  pairOK_exacto_of_boxP bbox_t54 bbox_t57 (by decide)
theorem exacto_54_58 : pairOK_exacto t54 t58 = true :=
  pairOK_exacto_of_edgesP bbox_t54 bbox_t58 par_54_58 colf_54_58 (by decide)
theorem exacto_54_59 : pairOK_exacto t54 t59 = true :=
  pairOK_exacto_of_edgesP bbox_t54 bbox_t59 par_54_59 colf_54_59 (by decide)
theorem exacto_54_60 : pairOK_exacto t54 t60 = true :=
  pairOK_exacto_of_boxP bbox_t54 bbox_t60 (by decide)
theorem exacto_54_61 : pairOK_exacto t54 t61 = true :=
  pairOK_exacto_of_boxP bbox_t54 bbox_t61 (by decide)
theorem exacto_54_62 : pairOK_exacto t54 t62 = true :=
  pairOK_exacto_of_boxP bbox_t54 bbox_t62 (by decide)
theorem exacto_54_63 : pairOK_exacto t54 t63 = true :=
  pairOK_exacto_of_boxP bbox_t54 bbox_t63 (by decide)
theorem exacto_54_64 : pairOK_exacto t54 t64 = true :=
  pairOK_exacto_of_boxP bbox_t54 bbox_t64 (by decide)
theorem exacto_54_65 : pairOK_exacto t54 t65 = true :=
  pairOK_exacto_of_boxP bbox_t54 bbox_t65 (by decide)
theorem exacto_54_66 : pairOK_exacto t54 t66 = true :=
  pairOK_exacto_of_boxP bbox_t54 bbox_t66 (by decide)
theorem exacto_54_67 : pairOK_exacto t54 t67 = true :=
  pairOK_exacto_of_boxP bbox_t54 bbox_t67 (by decide)
theorem exacto_54_68 : pairOK_exacto t54 t68 = true :=
  pairOK_exacto_of_boxP bbox_t54 bbox_t68 (by decide)
theorem exacto_54_69 : pairOK_exacto t54 t69 = true :=
  pairOK_exacto_of_boxP bbox_t54 bbox_t69 (by decide)
theorem exacto_54_70 : pairOK_exacto t54 t70 = true :=
  pairOK_exacto_of_boxP bbox_t54 bbox_t70 (by decide)
theorem exacto_54_71 : pairOK_exacto t54 t71 = true :=
  pairOK_exacto_of_boxP bbox_t54 bbox_t71 (by decide)
theorem exacto_54_72 : pairOK_exacto t54 t72 = true :=
  pairOK_exacto_of_boxP bbox_t54 bbox_t72 (by decide)
theorem exacto_54_73 : pairOK_exacto t54 t73 = true :=
  pairOK_exacto_of_boxP bbox_t54 bbox_t73 (by decide)
theorem exacto_54_74 : pairOK_exacto t54 t74 = true :=
  pairOK_exacto_of_boxP bbox_t54 bbox_t74 (by decide)
theorem exacto_54_75 : pairOK_exacto t54 t75 = true :=
  pairOK_exacto_of_edgesP bbox_t54 bbox_t75 par_54_75 colf_54_75 (by decide)
theorem exacto_54_76 : pairOK_exacto t54 t76 = true :=
  pairOK_exacto_of_edgesP bbox_t54 bbox_t76 par_54_76 colf_54_76 (by decide)
theorem exacto_55_56 : pairOK_exacto t55 t56 = true :=
  pairOK_exacto_of_boxP bbox_t55 bbox_t56 (by decide)
theorem exacto_55_57 : pairOK_exacto t55 t57 = true :=
  pairOK_exacto_of_edgesP bbox_t55 bbox_t57 par_55_57 colf_55_57 (by decide)
theorem exacto_55_58 : pairOK_exacto t55 t58 = true :=
  pairOK_exacto_of_edgesP bbox_t55 bbox_t58 par_55_58 colf_55_58 (by decide)
theorem exacto_55_59 : pairOK_exacto t55 t59 = true :=
  pairOK_exacto_of_edgesP bbox_t55 bbox_t59 par_55_59 colf_55_59 (by decide)
theorem exacto_55_60 : pairOK_exacto t55 t60 = true :=
  pairOK_exacto_of_boxP bbox_t55 bbox_t60 (by decide)
theorem exacto_55_61 : pairOK_exacto t55 t61 = true :=
  pairOK_exacto_of_boxP bbox_t55 bbox_t61 (by decide)
theorem exacto_55_62 : pairOK_exacto t55 t62 = true :=
  pairOK_exacto_of_boxP bbox_t55 bbox_t62 (by decide)
theorem exacto_55_63 : pairOK_exacto t55 t63 = true :=
  pairOK_exacto_of_boxP bbox_t55 bbox_t63 (by decide)
theorem exacto_55_64 : pairOK_exacto t55 t64 = true :=
  pairOK_exacto_of_boxP bbox_t55 bbox_t64 (by decide)
theorem exacto_55_65 : pairOK_exacto t55 t65 = true :=
  pairOK_exacto_of_boxP bbox_t55 bbox_t65 (by decide)
theorem exacto_55_66 : pairOK_exacto t55 t66 = true :=
  pairOK_exacto_of_boxP bbox_t55 bbox_t66 (by decide)
theorem exacto_55_67 : pairOK_exacto t55 t67 = true :=
  pairOK_exacto_of_boxP bbox_t55 bbox_t67 (by decide)
theorem exacto_55_68 : pairOK_exacto t55 t68 = true :=
  pairOK_exacto_of_boxP bbox_t55 bbox_t68 (by decide)
theorem exacto_55_69 : pairOK_exacto t55 t69 = true :=
  pairOK_exacto_of_boxP bbox_t55 bbox_t69 (by decide)
theorem exacto_55_70 : pairOK_exacto t55 t70 = true :=
  pairOK_exacto_of_boxP bbox_t55 bbox_t70 (by decide)
theorem exacto_55_71 : pairOK_exacto t55 t71 = true :=
  pairOK_exacto_of_boxP bbox_t55 bbox_t71 (by decide)
theorem exacto_55_72 : pairOK_exacto t55 t72 = true :=
  pairOK_exacto_of_boxP bbox_t55 bbox_t72 (by decide)
theorem exacto_55_73 : pairOK_exacto t55 t73 = true :=
  pairOK_exacto_of_boxP bbox_t55 bbox_t73 (by decide)
theorem exacto_55_74 : pairOK_exacto t55 t74 = true :=
  pairOK_exacto_of_boxP bbox_t55 bbox_t74 (by decide)
theorem exacto_55_75 : pairOK_exacto t55 t75 = true :=
  pairOK_exacto_of_boxP bbox_t55 bbox_t75 (by decide)
theorem exacto_55_76 : pairOK_exacto t55 t76 = true :=
  pairOK_exacto_of_boxP bbox_t55 bbox_t76 (by decide)
theorem exacto_56_57 : pairOK_exacto t56 t57 = true :=
  pairOK_exacto_of_boxP bbox_t56 bbox_t57 (by decide)
theorem exacto_56_58 : pairOK_exacto t56 t58 = true :=
  pairOK_exacto_of_edgesP bbox_t56 bbox_t58 par_56_58 colf_56_58 (by decide)
theorem exacto_56_59 : pairOK_exacto t56 t59 = true :=
  pairOK_exacto_of_edgesP bbox_t56 bbox_t59 par_56_59 colf_56_59 (by decide)
theorem exacto_56_60 : pairOK_exacto t56 t60 = true :=
  pairOK_exacto_of_edgesP bbox_t56 bbox_t60 par_56_60 colf_56_60 (by decide)
theorem exacto_56_61 : pairOK_exacto t56 t61 = true :=
  pairOK_exacto_of_edgesP bbox_t56 bbox_t61 par_56_61 colf_56_61 (by decide)
theorem exacto_56_62 : pairOK_exacto t56 t62 = true :=
  pairOK_exacto_of_boxP bbox_t56 bbox_t62 (by decide)
theorem exacto_56_63 : pairOK_exacto t56 t63 = true :=
  pairOK_exacto_of_edgesP bbox_t56 bbox_t63 par_56_63 colf_56_63 (by decide)
theorem exacto_56_64 : pairOK_exacto t56 t64 = true :=
  pairOK_exacto_of_boxP bbox_t56 bbox_t64 (by decide)
theorem exacto_56_65 : pairOK_exacto t56 t65 = true :=
  pairOK_exacto_of_boxP bbox_t56 bbox_t65 (by decide)
theorem exacto_56_66 : pairOK_exacto t56 t66 = true :=
  pairOK_exacto_of_boxP bbox_t56 bbox_t66 (by decide)
theorem exacto_56_67 : pairOK_exacto t56 t67 = true :=
  pairOK_exacto_of_boxP bbox_t56 bbox_t67 (by decide)
theorem exacto_56_68 : pairOK_exacto t56 t68 = true :=
  pairOK_exacto_of_boxP bbox_t56 bbox_t68 (by decide)
theorem exacto_56_69 : pairOK_exacto t56 t69 = true :=
  pairOK_exacto_of_boxP bbox_t56 bbox_t69 (by decide)
theorem exacto_56_70 : pairOK_exacto t56 t70 = true :=
  pairOK_exacto_of_boxP bbox_t56 bbox_t70 (by decide)
theorem exacto_56_71 : pairOK_exacto t56 t71 = true :=
  pairOK_exacto_of_boxP bbox_t56 bbox_t71 (by decide)
theorem exacto_56_72 : pairOK_exacto t56 t72 = true :=
  pairOK_exacto_of_boxP bbox_t56 bbox_t72 (by decide)
theorem exacto_56_73 : pairOK_exacto t56 t73 = true :=
  pairOK_exacto_of_boxP bbox_t56 bbox_t73 (by decide)
theorem exacto_56_74 : pairOK_exacto t56 t74 = true :=
  pairOK_exacto_of_boxP bbox_t56 bbox_t74 (by decide)
theorem exacto_56_75 : pairOK_exacto t56 t75 = true :=
  pairOK_exacto_of_boxP bbox_t56 bbox_t75 (by decide)
theorem exacto_56_76 : pairOK_exacto t56 t76 = true :=
  pairOK_exacto_of_boxP bbox_t56 bbox_t76 (by decide)
theorem exacto_57_58 : pairOK_exacto t57 t58 = true :=
  pairOK_exacto_of_boxP bbox_t57 bbox_t58 (by decide)
theorem exacto_57_59 : pairOK_exacto t57 t59 = true :=
  pairOK_exacto_of_edgesP bbox_t57 bbox_t59 par_57_59 colf_57_59 (by decide)
theorem exacto_57_60 : pairOK_exacto t57 t60 = true :=
  pairOK_exacto_of_boxP bbox_t57 bbox_t60 (by decide)
theorem exacto_57_61 : pairOK_exacto t57 t61 = true :=
  pairOK_exacto_of_boxP bbox_t57 bbox_t61 (by decide)
theorem exacto_57_62 : pairOK_exacto t57 t62 = true :=
  pairOK_exacto_of_edgesP bbox_t57 bbox_t62 par_57_62 colf_57_62 (by decide)
theorem exacto_57_63 : pairOK_exacto t57 t63 = true :=
  pairOK_exacto_of_boxP bbox_t57 bbox_t63 (by decide)
theorem exacto_57_64 : pairOK_exacto t57 t64 = true :=
  pairOK_exacto_of_boxP bbox_t57 bbox_t64 (by decide)
theorem exacto_57_65 : pairOK_exacto t57 t65 = true :=
  pairOK_exacto_of_edgesP bbox_t57 bbox_t65 par_57_65 colf_57_65 (by decide)
theorem exacto_57_66 : pairOK_exacto t57 t66 = true :=
  pairOK_exacto_of_boxP bbox_t57 bbox_t66 (by decide)
theorem exacto_57_67 : pairOK_exacto t57 t67 = true :=
  pairOK_exacto_of_boxP bbox_t57 bbox_t67 (by decide)
theorem exacto_57_68 : pairOK_exacto t57 t68 = true :=
  pairOK_exacto_of_boxP bbox_t57 bbox_t68 (by decide)
theorem exacto_57_69 : pairOK_exacto t57 t69 = true :=
  pairOK_exacto_of_boxP bbox_t57 bbox_t69 (by decide)
theorem exacto_57_70 : pairOK_exacto t57 t70 = true :=
  pairOK_exacto_of_boxP bbox_t57 bbox_t70 (by decide)
theorem exacto_57_71 : pairOK_exacto t57 t71 = true :=
  pairOK_exacto_of_boxP bbox_t57 bbox_t71 (by decide)
theorem exacto_57_72 : pairOK_exacto t57 t72 = true :=
  pairOK_exacto_of_boxP bbox_t57 bbox_t72 (by decide)
theorem exacto_57_73 : pairOK_exacto t57 t73 = true :=
  pairOK_exacto_of_boxP bbox_t57 bbox_t73 (by decide)
theorem exacto_57_74 : pairOK_exacto t57 t74 = true :=
  pairOK_exacto_of_boxP bbox_t57 bbox_t74 (by decide)
theorem exacto_57_75 : pairOK_exacto t57 t75 = true :=
  pairOK_exacto_of_boxP bbox_t57 bbox_t75 (by decide)
theorem exacto_57_76 : pairOK_exacto t57 t76 = true :=
  pairOK_exacto_of_boxP bbox_t57 bbox_t76 (by decide)
theorem exacto_58_59 : pairOK_exacto t58 t59 = true :=
  pairOK_exacto_of_edgesP bbox_t58 bbox_t59 par_58_59 colf_58_59 (by decide)
theorem exacto_58_60 : pairOK_exacto t58 t60 = true :=
  pairOK_exacto_of_boxP bbox_t58 bbox_t60 (by decide)
theorem exacto_58_61 : pairOK_exacto t58 t61 = true :=
  pairOK_exacto_of_edgesP bbox_t58 bbox_t61 par_58_61 colf_58_61 (by decide)
theorem exacto_58_62 : pairOK_exacto t58 t62 = true :=
  pairOK_exacto_of_boxP bbox_t58 bbox_t62 (by decide)
theorem exacto_58_63 : pairOK_exacto t58 t63 = true :=
  pairOK_exacto_of_edgesP bbox_t58 bbox_t63 par_58_63 colf_58_63 (by decide)
theorem exacto_58_64 : pairOK_exacto t58 t64 = true :=
  pairOK_exacto_of_boxP bbox_t58 bbox_t64 (by decide)
theorem exacto_58_65 : pairOK_exacto t58 t65 = true :=
  pairOK_exacto_of_boxP bbox_t58 bbox_t65 (by decide)
theorem exacto_58_66 : pairOK_exacto t58 t66 = true :=
  pairOK_exacto_of_boxP bbox_t58 bbox_t66 (by decide)
theorem exacto_58_67 : pairOK_exacto t58 t67 = true :=
  pairOK_exacto_of_boxP bbox_t58 bbox_t67 (by decide)
theorem exacto_58_68 : pairOK_exacto t58 t68 = true :=
  pairOK_exacto_of_boxP bbox_t58 bbox_t68 (by decide)
theorem exacto_58_69 : pairOK_exacto t58 t69 = true :=
  pairOK_exacto_of_boxP bbox_t58 bbox_t69 (by decide)
theorem exacto_58_70 : pairOK_exacto t58 t70 = true :=
  pairOK_exacto_of_boxP bbox_t58 bbox_t70 (by decide)
theorem exacto_58_71 : pairOK_exacto t58 t71 = true :=
  pairOK_exacto_of_boxP bbox_t58 bbox_t71 (by decide)
theorem exacto_58_72 : pairOK_exacto t58 t72 = true :=
  pairOK_exacto_of_boxP bbox_t58 bbox_t72 (by decide)
theorem exacto_58_73 : pairOK_exacto t58 t73 = true :=
  pairOK_exacto_of_boxP bbox_t58 bbox_t73 (by decide)
theorem exacto_58_74 : pairOK_exacto t58 t74 = true :=
  pairOK_exacto_of_boxP bbox_t58 bbox_t74 (by decide)
theorem exacto_58_75 : pairOK_exacto t58 t75 = true :=
  pairOK_exacto_of_boxP bbox_t58 bbox_t75 (by decide)
theorem exacto_58_76 : pairOK_exacto t58 t76 = true :=
  pairOK_exacto_of_edgesP bbox_t58 bbox_t76 par_58_76 colf_58_76 (by decide)
theorem exacto_59_60 : pairOK_exacto t59 t60 = true :=
  pairOK_exacto_of_boxP bbox_t59 bbox_t60 (by decide)
theorem exacto_59_61 : pairOK_exacto t59 t61 = true :=
  pairOK_exacto_of_edgesP bbox_t59 bbox_t61 par_59_61 colf_59_61 (by decide)
theorem exacto_59_62 : pairOK_exacto t59 t62 = true :=
  pairOK_exacto_of_edgesP bbox_t59 bbox_t62 par_59_62 colf_59_62 (by decide)
theorem exacto_59_63 : pairOK_exacto t59 t63 = true :=
  pairOK_exacto_of_edgesP bbox_t59 bbox_t63 par_59_63 colf_59_63 (by decide)
theorem exacto_59_64 : pairOK_exacto t59 t64 = true :=
  pairOK_exacto_of_boxP bbox_t59 bbox_t64 (by decide)
theorem exacto_59_65 : pairOK_exacto t59 t65 = true :=
  pairOK_exacto_of_boxP bbox_t59 bbox_t65 (by decide)
theorem exacto_59_66 : pairOK_exacto t59 t66 = true :=
  pairOK_exacto_of_boxP bbox_t59 bbox_t66 (by decide)
theorem exacto_59_67 : pairOK_exacto t59 t67 = true :=
  pairOK_exacto_of_boxP bbox_t59 bbox_t67 (by decide)
theorem exacto_59_68 : pairOK_exacto t59 t68 = true :=
  pairOK_exacto_of_boxP bbox_t59 bbox_t68 (by decide)
theorem exacto_59_69 : pairOK_exacto t59 t69 = true :=
  pairOK_exacto_of_boxP bbox_t59 bbox_t69 (by decide)
theorem exacto_59_70 : pairOK_exacto t59 t70 = true :=
  pairOK_exacto_of_boxP bbox_t59 bbox_t70 (by decide)
theorem exacto_59_71 : pairOK_exacto t59 t71 = true :=
  pairOK_exacto_of_boxP bbox_t59 bbox_t71 (by decide)
theorem exacto_59_72 : pairOK_exacto t59 t72 = true :=
  pairOK_exacto_of_boxP bbox_t59 bbox_t72 (by decide)
theorem exacto_59_73 : pairOK_exacto t59 t73 = true :=
  pairOK_exacto_of_boxP bbox_t59 bbox_t73 (by decide)
theorem exacto_59_74 : pairOK_exacto t59 t74 = true :=
  pairOK_exacto_of_boxP bbox_t59 bbox_t74 (by decide)
theorem exacto_59_75 : pairOK_exacto t59 t75 = true :=
  pairOK_exacto_of_boxP bbox_t59 bbox_t75 (by decide)
theorem exacto_59_76 : pairOK_exacto t59 t76 = true :=
  pairOK_exacto_of_boxP bbox_t59 bbox_t76 (by decide)
theorem exacto_60_61 : pairOK_exacto t60 t61 = true :=
  pairOK_exacto_of_edgesP bbox_t60 bbox_t61 par_60_61 colf_60_61 (by decide)
theorem exacto_60_62 : pairOK_exacto t60 t62 = true :=
  pairOK_exacto_of_boxP bbox_t60 bbox_t62 (by decide)
theorem exacto_60_63 : pairOK_exacto t60 t63 = true :=
  pairOK_exacto_of_boxP bbox_t60 bbox_t63 (by decide)
theorem exacto_60_64 : pairOK_exacto t60 t64 = true :=
  pairOK_exacto_of_boxP bbox_t60 bbox_t64 (by decide)
theorem exacto_60_65 : pairOK_exacto t60 t65 = true :=
  pairOK_exacto_of_boxP bbox_t60 bbox_t65 (by decide)
theorem exacto_60_66 : pairOK_exacto t60 t66 = true :=
  pairOK_exacto_of_boxP bbox_t60 bbox_t66 (by decide)
theorem exacto_60_67 : pairOK_exacto t60 t67 = true :=
  pairOK_exacto_of_boxP bbox_t60 bbox_t67 (by decide)
theorem exacto_60_68 : pairOK_exacto t60 t68 = true :=
  pairOK_exacto_of_boxP bbox_t60 bbox_t68 (by decide)
theorem exacto_60_69 : pairOK_exacto t60 t69 = true :=
  pairOK_exacto_of_boxP bbox_t60 bbox_t69 (by decide)
theorem exacto_60_70 : pairOK_exacto t60 t70 = true :=
  pairOK_exacto_of_boxP bbox_t60 bbox_t70 (by decide)
theorem exacto_60_71 : pairOK_exacto t60 t71 = true :=
  pairOK_exacto_of_boxP bbox_t60 bbox_t71 (by decide)
theorem exacto_60_72 : pairOK_exacto t60 t72 = true :=
  pairOK_exacto_of_boxP bbox_t60 bbox_t72 (by decide)
theorem exacto_60_73 : pairOK_exacto t60 t73 = true :=
  pairOK_exacto_of_boxP bbox_t60 bbox_t73 (by decide)
theorem exacto_60_74 : pairOK_exacto t60 t74 = true :=
  pairOK_exacto_of_boxP bbox_t60 bbox_t74 (by decide)
theorem exacto_60_75 : pairOK_exacto t60 t75 = true :=
  pairOK_exacto_of_boxP bbox_t60 bbox_t75 (by decide)
theorem exacto_60_76 : pairOK_exacto t60 t76 = true :=
  pairOK_exacto_of_boxP bbox_t60 bbox_t76 (by decide)
theorem exacto_61_62 : pairOK_exacto t61 t62 = true :=
  pairOK_exacto_of_boxP bbox_t61 bbox_t62 (by decide)
theorem exacto_61_63 : pairOK_exacto t61 t63 = true :=
  pairOK_exacto_of_boxP bbox_t61 bbox_t63 (by decide)
theorem exacto_61_64 : pairOK_exacto t61 t64 = true :=
  pairOK_exacto_of_boxP bbox_t61 bbox_t64 (by decide)
theorem exacto_61_65 : pairOK_exacto t61 t65 = true :=
  pairOK_exacto_of_boxP bbox_t61 bbox_t65 (by decide)
theorem exacto_61_66 : pairOK_exacto t61 t66 = true :=
  pairOK_exacto_of_boxP bbox_t61 bbox_t66 (by decide)
theorem exacto_61_67 : pairOK_exacto t61 t67 = true :=
  pairOK_exacto_of_boxP bbox_t61 bbox_t67 (by decide)
theorem exacto_61_68 : pairOK_exacto t61 t68 = true :=
  pairOK_exacto_of_boxP bbox_t61 bbox_t68 (by decide)
theorem exacto_61_69 : pairOK_exacto t61 t69 = true :=
  pairOK_exacto_of_boxP bbox_t61 bbox_t69 (by decide)
theorem exacto_61_70 : pairOK_exacto t61 t70 = true :=
  pairOK_exacto_of_boxP bbox_t61 bbox_t70 (by decide)
theorem exacto_61_71 : pairOK_exacto t61 t71 = true :=
  pairOK_exacto_of_boxP bbox_t61 bbox_t71 (by decide)
theorem exacto_61_72 : pairOK_exacto t61 t72 = true :=
  pairOK_exacto_of_boxP bbox_t61 bbox_t72 (by decide)
theorem exacto_61_73 : pairOK_exacto t61 t73 = true :=
  pairOK_exacto_of_boxP bbox_t61 bbox_t73 (by decide)
theorem exacto_61_74 : pairOK_exacto t61 t74 = true :=
  pairOK_exacto_of_boxP bbox_t61 bbox_t74 (by decide)
theorem exacto_61_75 : pairOK_exacto t61 t75 = true :=
  pairOK_exacto_of_boxP bbox_t61 bbox_t75 (by decide)
theorem exacto_61_76 : pairOK_exacto t61 t76 = true :=
  pairOK_exacto_of_edgesP bbox_t61 bbox_t76 par_61_76 colf_61_76 (by decide)
theorem exacto_62_63 : pairOK_exacto t62 t63 = true :=
  pairOK_exacto_of_edgesP bbox_t62 bbox_t63 par_62_63 colf_62_63 (by decide)
theorem exacto_62_64 : pairOK_exacto t62 t64 = true :=
  pairOK_exacto_of_boxP bbox_t62 bbox_t64 (by decide)
theorem exacto_62_65 : pairOK_exacto t62 t65 = true :=
  pairOK_exacto_of_edgesP bbox_t62 bbox_t65 par_62_65 colf_62_65 (by decide)
theorem exacto_62_66 : pairOK_exacto t62 t66 = true :=
  pairOK_exacto_of_edgesP bbox_t62 bbox_t66 par_62_66 colf_62_66 (by decide)
theorem exacto_62_67 : pairOK_exacto t62 t67 = true :=
  pairOK_exacto_of_edgesP bbox_t62 bbox_t67 par_62_67 colf_62_67 (by decide)
theorem exacto_62_68 : pairOK_exacto t62 t68 = true :=
  pairOK_exacto_of_boxP bbox_t62 bbox_t68 (by decide)
theorem exacto_62_69 : pairOK_exacto t62 t69 = true :=
  pairOK_exacto_of_boxP bbox_t62 bbox_t69 (by decide)
theorem exacto_62_70 : pairOK_exacto t62 t70 = true :=
  pairOK_exacto_of_boxP bbox_t62 bbox_t70 (by decide)
theorem exacto_62_71 : pairOK_exacto t62 t71 = true :=
  pairOK_exacto_of_boxP bbox_t62 bbox_t71 (by decide)
theorem exacto_62_72 : pairOK_exacto t62 t72 = true :=
  pairOK_exacto_of_boxP bbox_t62 bbox_t72 (by decide)
theorem exacto_62_73 : pairOK_exacto t62 t73 = true :=
  pairOK_exacto_of_boxP bbox_t62 bbox_t73 (by decide)
theorem exacto_62_74 : pairOK_exacto t62 t74 = true :=
  pairOK_exacto_of_boxP bbox_t62 bbox_t74 (by decide)
theorem exacto_62_75 : pairOK_exacto t62 t75 = true :=
  pairOK_exacto_of_boxP bbox_t62 bbox_t75 (by decide)
theorem exacto_62_76 : pairOK_exacto t62 t76 = true :=
  pairOK_exacto_of_boxP bbox_t62 bbox_t76 (by decide)
theorem exacto_63_64 : pairOK_exacto t63 t64 = true :=
  pairOK_exacto_of_boxP bbox_t63 bbox_t64 (by decide)
theorem exacto_63_65 : pairOK_exacto t63 t65 = true :=
  pairOK_exacto_of_edgesP bbox_t63 bbox_t65 par_63_65 colf_63_65 (by decide)
theorem exacto_63_66 : pairOK_exacto t63 t66 = true :=
  pairOK_exacto_of_edgesP bbox_t63 bbox_t66 par_63_66 colf_63_66 (by decide)
theorem exacto_63_67 : pairOK_exacto t63 t67 = true :=
  pairOK_exacto_of_boxP bbox_t63 bbox_t67 (by decide)
theorem exacto_63_68 : pairOK_exacto t63 t68 = true :=
  pairOK_exacto_of_boxP bbox_t63 bbox_t68 (by decide)
theorem exacto_63_69 : pairOK_exacto t63 t69 = true :=
  pairOK_exacto_of_boxP bbox_t63 bbox_t69 (by decide)
theorem exacto_63_70 : pairOK_exacto t63 t70 = true :=
  pairOK_exacto_of_boxP bbox_t63 bbox_t70 (by decide)
theorem exacto_63_71 : pairOK_exacto t63 t71 = true :=
  pairOK_exacto_of_boxP bbox_t63 bbox_t71 (by decide)
theorem exacto_63_72 : pairOK_exacto t63 t72 = true :=
  pairOK_exacto_of_boxP bbox_t63 bbox_t72 (by decide)
theorem exacto_63_73 : pairOK_exacto t63 t73 = true :=
  pairOK_exacto_of_boxP bbox_t63 bbox_t73 (by decide)
theorem exacto_63_74 : pairOK_exacto t63 t74 = true :=
  pairOK_exacto_of_boxP bbox_t63 bbox_t74 (by decide)
theorem exacto_63_75 : pairOK_exacto t63 t75 = true :=
  pairOK_exacto_of_boxP bbox_t63 bbox_t75 (by decide)
theorem exacto_63_76 : pairOK_exacto t63 t76 = true :=
  pairOK_exacto_of_boxP bbox_t63 bbox_t76 (by decide)
theorem exacto_64_65 : pairOK_exacto t64 t65 = true :=
  pairOK_exacto_of_boxP bbox_t64 bbox_t65 (by decide)
theorem exacto_64_66 : pairOK_exacto t64 t66 = true :=
  pairOK_exacto_of_edgesP bbox_t64 bbox_t66 par_64_66 colf_64_66 (by decide)
theorem exacto_64_67 : pairOK_exacto t64 t67 = true :=
  pairOK_exacto_of_edgesP bbox_t64 bbox_t67 par_64_67 colf_64_67 (by decide)
theorem exacto_64_68 : pairOK_exacto t64 t68 = true :=
  pairOK_exacto_of_edgesP bbox_t64 bbox_t68 par_64_68 colf_64_68 (by decide)
theorem exacto_64_69 : pairOK_exacto t64 t69 = true :=
  pairOK_exacto_of_edgesP bbox_t64 bbox_t69 par_64_69 colf_64_69 (by decide)
theorem exacto_64_70 : pairOK_exacto t64 t70 = true :=
  pairOK_exacto_of_boxP bbox_t64 bbox_t70 (by decide)
theorem exacto_64_71 : pairOK_exacto t64 t71 = true :=
  pairOK_exacto_of_edgesP bbox_t64 bbox_t71 par_64_71 colf_64_71 (by decide)
theorem exacto_64_72 : pairOK_exacto t64 t72 = true :=
  pairOK_exacto_of_boxP bbox_t64 bbox_t72 (by decide)
theorem exacto_64_73 : pairOK_exacto t64 t73 = true :=
  pairOK_exacto_of_boxP bbox_t64 bbox_t73 (by decide)
theorem exacto_64_74 : pairOK_exacto t64 t74 = true :=
  pairOK_exacto_of_boxP bbox_t64 bbox_t74 (by decide)
theorem exacto_64_75 : pairOK_exacto t64 t75 = true :=
  pairOK_exacto_of_boxP bbox_t64 bbox_t75 (by decide)
theorem exacto_64_76 : pairOK_exacto t64 t76 = true :=
  pairOK_exacto_of_boxP bbox_t64 bbox_t76 (by decide)
theorem exacto_65_66 : pairOK_exacto t65 t66 = true :=
  pairOK_exacto_of_edgesP bbox_t65 bbox_t66 par_65_66 colf_65_66 (by decide)
theorem exacto_65_67 : pairOK_exacto t65 t67 = true :=
  pairOK_exacto_of_edgesP bbox_t65 bbox_t67 par_65_67 colf_65_67 (by decide)
theorem exacto_65_68 : pairOK_exacto t65 t68 = true :=
  pairOK_exacto_of_boxP bbox_t65 bbox_t68 (by decide)
theorem exacto_65_69 : pairOK_exacto t65 t69 = true :=
  pairOK_exacto_of_boxP bbox_t65 bbox_t69 (by decide)
theorem exacto_65_70 : pairOK_exacto t65 t70 = true :=
  pairOK_exacto_of_edgesP bbox_t65 bbox_t70 par_65_70 colf_65_70 (by decide)
theorem exacto_65_71 : pairOK_exacto t65 t71 = true :=
  pairOK_exacto_of_edgesP bbox_t65 bbox_t71 par_65_71 colf_65_71 (by decide)
theorem exacto_65_72 : pairOK_exacto t65 t72 = true :=
  pairOK_exacto_of_boxP bbox_t65 bbox_t72 (by decide)
theorem exacto_65_73 : pairOK_exacto t65 t73 = true :=
  pairOK_exacto_of_boxP bbox_t65 bbox_t73 (by decide)
theorem exacto_65_74 : pairOK_exacto t65 t74 = true :=
  pairOK_exacto_of_boxP bbox_t65 bbox_t74 (by decide)
theorem exacto_65_75 : pairOK_exacto t65 t75 = true :=
  pairOK_exacto_of_boxP bbox_t65 bbox_t75 (by decide)
theorem exacto_65_76 : pairOK_exacto t65 t76 = true :=
  pairOK_exacto_of_boxP bbox_t65 bbox_t76 (by decide)
theorem exacto_66_67 : pairOK_exacto t66 t67 = true :=
  pairOK_exacto_of_edgesP bbox_t66 bbox_t67 par_66_67 colf_66_67 (by decide)
theorem exacto_66_68 : pairOK_exacto t66 t68 = true :=
  pairOK_exacto_of_edgesP bbox_t66 bbox_t68 par_66_68 colf_66_68 (by decide)
theorem exacto_66_69 : pairOK_exacto t66 t69 = true :=
  pairOK_exacto_of_edgesP bbox_t66 bbox_t69 par_66_69 colf_66_69 (by decide)
theorem exacto_66_70 : pairOK_exacto t66 t70 = true :=
  pairOK_exacto_of_boxP bbox_t66 bbox_t70 (by decide)
theorem exacto_66_71 : pairOK_exacto t66 t71 = true :=
  pairOK_exacto_of_boxP bbox_t66 bbox_t71 (by decide)
theorem exacto_66_72 : pairOK_exacto t66 t72 = true :=
  pairOK_exacto_of_boxP bbox_t66 bbox_t72 (by decide)
theorem exacto_66_73 : pairOK_exacto t66 t73 = true :=
  pairOK_exacto_of_boxP bbox_t66 bbox_t73 (by decide)
theorem exacto_66_74 : pairOK_exacto t66 t74 = true :=
  pairOK_exacto_of_boxP bbox_t66 bbox_t74 (by decide)
theorem exacto_66_75 : pairOK_exacto t66 t75 = true :=
  pairOK_exacto_of_boxP bbox_t66 bbox_t75 (by decide)
theorem exacto_66_76 : pairOK_exacto t66 t76 = true :=
  pairOK_exacto_of_boxP bbox_t66 bbox_t76 (by decide)
theorem exacto_67_68 : pairOK_exacto t67 t68 = true :=
  pairOK_exacto_of_edgesP bbox_t67 bbox_t68 par_67_68 colf_67_68 (by decide)
theorem exacto_67_69 : pairOK_exacto t67 t69 = true :=
  pairOK_exacto_of_edgesP bbox_t67 bbox_t69 par_67_69 colf_67_69 (by decide)
theorem exacto_67_70 : pairOK_exacto t67 t70 = true :=
  pairOK_exacto_of_edgesP bbox_t67 bbox_t70 par_67_70 colf_67_70 (by decide)
theorem exacto_67_71 : pairOK_exacto t67 t71 = true :=
  pairOK_exacto_of_edgesP bbox_t67 bbox_t71 par_67_71 colf_67_71 (by decide)
theorem exacto_67_72 : pairOK_exacto t67 t72 = true :=
  pairOK_exacto_of_boxP bbox_t67 bbox_t72 (by decide)
theorem exacto_67_73 : pairOK_exacto t67 t73 = true :=
  pairOK_exacto_of_boxP bbox_t67 bbox_t73 (by decide)
theorem exacto_67_74 : pairOK_exacto t67 t74 = true :=
  pairOK_exacto_of_boxP bbox_t67 bbox_t74 (by decide)
theorem exacto_67_75 : pairOK_exacto t67 t75 = true :=
  pairOK_exacto_of_boxP bbox_t67 bbox_t75 (by decide)
theorem exacto_67_76 : pairOK_exacto t67 t76 = true :=
  pairOK_exacto_of_boxP bbox_t67 bbox_t76 (by decide)
theorem exacto_68_69 : pairOK_exacto t68 t69 = true :=
  pairOK_exacto_of_edgesP bbox_t68 bbox_t69 par_68_69 colf_68_69 (by decide)
theorem exacto_68_70 : pairOK_exacto t68 t70 = true :=
  pairOK_exacto_of_boxP bbox_t68 bbox_t70 (by decide)
theorem exacto_68_71 : pairOK_exacto t68 t71 = true :=
  pairOK_exacto_of_boxP bbox_t68 bbox_t71 (by decide)
theorem exacto_68_72 : pairOK_exacto t68 t72 = true :=
  pairOK_exacto_of_boxP bbox_t68 bbox_t72 (by decide)
theorem exacto_68_73 : pairOK_exacto t68 t73 = true :=
  pairOK_exacto_of_boxP bbox_t68 bbox_t73 (by decide)
theorem exacto_68_74 : pairOK_exacto t68 t74 = true :=
  pairOK_exacto_of_boxP bbox_t68 bbox_t74 (by decide)
theorem exacto_68_75 : pairOK_exacto t68 t75 = true :=
  pairOK_exacto_of_boxP bbox_t68 bbox_t75 (by decide)
theorem exacto_68_76 : pairOK_exacto t68 t76 = true :=
  pairOK_exacto_of_boxP bbox_t68 bbox_t76 (by decide)
theorem exacto_69_70 : pairOK_exacto t69 t70 = true :=
  pairOK_exacto_of_boxP bbox_t69 bbox_t70 (by decide)
theorem exacto_69_71 : pairOK_exacto t69 t71 = true :=
  pairOK_exacto_of_boxP bbox_t69 bbox_t71 (by decide)
theorem exacto_69_72 : pairOK_exacto t69 t72 = true :=
  pairOK_exacto_of_boxP bbox_t69 bbox_t72 (by decide)
theorem exacto_69_73 : pairOK_exacto t69 t73 = true :=
  pairOK_exacto_of_boxP bbox_t69 bbox_t73 (by decide)
theorem exacto_69_74 : pairOK_exacto t69 t74 = true :=
  pairOK_exacto_of_boxP bbox_t69 bbox_t74 (by decide)
theorem exacto_69_75 : pairOK_exacto t69 t75 = true :=
  pairOK_exacto_of_boxP bbox_t69 bbox_t75 (by decide)
theorem exacto_69_76 : pairOK_exacto t69 t76 = true :=
  pairOK_exacto_of_boxP bbox_t69 bbox_t76 (by decide)
theorem exacto_70_71 : pairOK_exacto t70 t71 = true :=
  pairOK_exacto_of_edgesP bbox_t70 bbox_t71 par_70_71 colf_70_71 (by decide)
theorem exacto_70_72 : pairOK_exacto t70 t72 = true :=
  pairOK_exacto_of_boxP bbox_t70 bbox_t72 (by decide)
theorem exacto_70_73 : pairOK_exacto t70 t73 = true :=
  pairOK_exacto_of_boxP bbox_t70 bbox_t73 (by decide)
theorem exacto_70_74 : pairOK_exacto t70 t74 = true :=
  pairOK_exacto_of_boxP bbox_t70 bbox_t74 (by decide)
theorem exacto_70_75 : pairOK_exacto t70 t75 = true :=
  pairOK_exacto_of_boxP bbox_t70 bbox_t75 (by decide)
theorem exacto_70_76 : pairOK_exacto t70 t76 = true :=
  pairOK_exacto_of_boxP bbox_t70 bbox_t76 (by decide)
theorem exacto_71_72 : pairOK_exacto t71 t72 = true :=
  pairOK_exacto_of_boxP bbox_t71 bbox_t72 (by decide)
theorem exacto_71_73 : pairOK_exacto t71 t73 = true :=
  pairOK_exacto_of_boxP bbox_t71 bbox_t73 (by decide)
theorem exacto_71_74 : pairOK_exacto t71 t74 = true :=
  pairOK_exacto_of_boxP bbox_t71 bbox_t74 (by decide)
theorem exacto_71_75 : pairOK_exacto t71 t75 = true :=
  pairOK_exacto_of_boxP bbox_t71 bbox_t75 (by decide)
theorem exacto_71_76 : pairOK_exacto t71 t76 = true :=
  pairOK_exacto_of_boxP bbox_t71 bbox_t76 (by decide)
theorem exacto_72_73 : pairOK_exacto t72 t73 = true :=
  pairOK_exacto_of_edgesP bbox_t72 bbox_t73 par_72_73 colf_72_73 (by decide)
theorem exacto_72_74 : pairOK_exacto t72 t74 = true :=
  pairOK_exacto_of_boxP bbox_t72 bbox_t74 (by decide)
theorem exacto_72_75 : pairOK_exacto t72 t75 = true :=
  pairOK_exacto_of_boxP bbox_t72 bbox_t75 (by decide)
theorem exacto_72_76 : pairOK_exacto t72 t76 = true :=
  pairOK_exacto_of_boxP bbox_t72 bbox_t76 (by decide)
theorem exacto_73_74 : pairOK_exacto t73 t74 = true :=
  pairOK_exacto_of_boxP bbox_t73 bbox_t74 (by decide)
theorem exacto_73_75 : pairOK_exacto t73 t75 = true :=
  pairOK_exacto_of_boxP bbox_t73 bbox_t75 (by decide)
theorem exacto_73_76 : pairOK_exacto t73 t76 = true :=
  pairOK_exacto_of_boxP bbox_t73 bbox_t76 (by decide)
theorem exacto_74_75 : pairOK_exacto t74 t75 = true :=
  pairOK_exacto_of_boxP bbox_t74 bbox_t75 (by decide)
theorem exacto_74_76 : pairOK_exacto t74 t76 = true :=
  pairOK_exacto_of_boxP bbox_t74 bbox_t76 (by decide)
theorem exacto_75_76 : pairOK_exacto t75 t76 = true :=
  pairOK_exacto_of_edgesP bbox_t75 bbox_t76 par_75_76 colf_75_76 (by decide)

-- sufijos: cada ficha contra todas las siguientes
theorem allExacto_76 : allExacto [t76] = true := by
  rw [allExacto_cons]
  simp [allExacto]
theorem allExacto_75 : allExacto [t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_75_76, allExacto_76]
theorem allExacto_74 : allExacto [t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_74_75, exacto_74_76, allExacto_75]
theorem allExacto_73 : allExacto [t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_73_74, exacto_73_75, exacto_73_76, allExacto_74]
theorem allExacto_72 : allExacto [t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_72_73, exacto_72_74, exacto_72_75, exacto_72_76, allExacto_73]
theorem allExacto_71 : allExacto [t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_71_72, exacto_71_73, exacto_71_74, exacto_71_75, exacto_71_76, allExacto_72]
theorem allExacto_70 : allExacto [t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_70_71, exacto_70_72, exacto_70_73, exacto_70_74, exacto_70_75, exacto_70_76, allExacto_71]
theorem allExacto_69 : allExacto [t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_69_70, exacto_69_71, exacto_69_72, exacto_69_73, exacto_69_74, exacto_69_75, exacto_69_76, allExacto_70]
theorem allExacto_68 : allExacto [t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_68_69, exacto_68_70, exacto_68_71, exacto_68_72, exacto_68_73, exacto_68_74, exacto_68_75, exacto_68_76, allExacto_69]
theorem allExacto_67 : allExacto [t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_67_68, exacto_67_69, exacto_67_70, exacto_67_71, exacto_67_72, exacto_67_73, exacto_67_74, exacto_67_75, exacto_67_76, allExacto_68]
theorem allExacto_66 : allExacto [t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_66_67, exacto_66_68, exacto_66_69, exacto_66_70, exacto_66_71, exacto_66_72, exacto_66_73, exacto_66_74, exacto_66_75, exacto_66_76, allExacto_67]
theorem allExacto_65 : allExacto [t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_65_66, exacto_65_67, exacto_65_68, exacto_65_69, exacto_65_70, exacto_65_71, exacto_65_72, exacto_65_73, exacto_65_74, exacto_65_75, exacto_65_76, allExacto_66]
theorem allExacto_64 : allExacto [t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_64_65, exacto_64_66, exacto_64_67, exacto_64_68, exacto_64_69, exacto_64_70, exacto_64_71, exacto_64_72, exacto_64_73, exacto_64_74, exacto_64_75, exacto_64_76, allExacto_65]
theorem allExacto_63 : allExacto [t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_63_64, exacto_63_65, exacto_63_66, exacto_63_67, exacto_63_68, exacto_63_69, exacto_63_70, exacto_63_71, exacto_63_72, exacto_63_73, exacto_63_74, exacto_63_75, exacto_63_76, allExacto_64]
theorem allExacto_62 : allExacto [t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_62_63, exacto_62_64, exacto_62_65, exacto_62_66, exacto_62_67, exacto_62_68, exacto_62_69, exacto_62_70, exacto_62_71, exacto_62_72, exacto_62_73, exacto_62_74, exacto_62_75, exacto_62_76, allExacto_63]
theorem allExacto_61 : allExacto [t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_61_62, exacto_61_63, exacto_61_64, exacto_61_65, exacto_61_66, exacto_61_67, exacto_61_68, exacto_61_69, exacto_61_70, exacto_61_71, exacto_61_72, exacto_61_73, exacto_61_74, exacto_61_75, exacto_61_76, allExacto_62]
theorem allExacto_60 : allExacto [t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_60_61, exacto_60_62, exacto_60_63, exacto_60_64, exacto_60_65, exacto_60_66, exacto_60_67, exacto_60_68, exacto_60_69, exacto_60_70, exacto_60_71, exacto_60_72, exacto_60_73, exacto_60_74, exacto_60_75, exacto_60_76, allExacto_61]
theorem allExacto_59 : allExacto [t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_59_60, exacto_59_61, exacto_59_62, exacto_59_63, exacto_59_64, exacto_59_65, exacto_59_66, exacto_59_67, exacto_59_68, exacto_59_69, exacto_59_70, exacto_59_71, exacto_59_72, exacto_59_73, exacto_59_74, exacto_59_75, exacto_59_76, allExacto_60]
theorem allExacto_58 : allExacto [t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_58_59, exacto_58_60, exacto_58_61, exacto_58_62, exacto_58_63, exacto_58_64, exacto_58_65, exacto_58_66, exacto_58_67, exacto_58_68, exacto_58_69, exacto_58_70, exacto_58_71, exacto_58_72, exacto_58_73, exacto_58_74, exacto_58_75, exacto_58_76, allExacto_59]
theorem allExacto_57 : allExacto [t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_57_58, exacto_57_59, exacto_57_60, exacto_57_61, exacto_57_62, exacto_57_63, exacto_57_64, exacto_57_65, exacto_57_66, exacto_57_67, exacto_57_68, exacto_57_69, exacto_57_70, exacto_57_71, exacto_57_72, exacto_57_73, exacto_57_74, exacto_57_75, exacto_57_76, allExacto_58]
theorem allExacto_56 : allExacto [t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_56_57, exacto_56_58, exacto_56_59, exacto_56_60, exacto_56_61, exacto_56_62, exacto_56_63, exacto_56_64, exacto_56_65, exacto_56_66, exacto_56_67, exacto_56_68, exacto_56_69, exacto_56_70, exacto_56_71, exacto_56_72, exacto_56_73, exacto_56_74, exacto_56_75, exacto_56_76, allExacto_57]
theorem allExacto_55 : allExacto [t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_55_56, exacto_55_57, exacto_55_58, exacto_55_59, exacto_55_60, exacto_55_61, exacto_55_62, exacto_55_63, exacto_55_64, exacto_55_65, exacto_55_66, exacto_55_67, exacto_55_68, exacto_55_69, exacto_55_70, exacto_55_71, exacto_55_72, exacto_55_73, exacto_55_74, exacto_55_75, exacto_55_76, allExacto_56]
theorem allExacto_54 : allExacto [t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_54_55, exacto_54_56, exacto_54_57, exacto_54_58, exacto_54_59, exacto_54_60, exacto_54_61, exacto_54_62, exacto_54_63, exacto_54_64, exacto_54_65, exacto_54_66, exacto_54_67, exacto_54_68, exacto_54_69, exacto_54_70, exacto_54_71, exacto_54_72, exacto_54_73, exacto_54_74, exacto_54_75, exacto_54_76, allExacto_55]
theorem allExacto_53 : allExacto [t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_53_54, exacto_53_55, exacto_53_56, exacto_53_57, exacto_53_58, exacto_53_59, exacto_53_60, exacto_53_61, exacto_53_62, exacto_53_63, exacto_53_64, exacto_53_65, exacto_53_66, exacto_53_67, exacto_53_68, exacto_53_69, exacto_53_70, exacto_53_71, exacto_53_72, exacto_53_73, exacto_53_74, exacto_53_75, exacto_53_76, allExacto_54]
theorem allExacto_52 : allExacto [t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_52_53, exacto_52_54, exacto_52_55, exacto_52_56, exacto_52_57, exacto_52_58, exacto_52_59, exacto_52_60, exacto_52_61, exacto_52_62, exacto_52_63, exacto_52_64, exacto_52_65, exacto_52_66, exacto_52_67, exacto_52_68, exacto_52_69, exacto_52_70, exacto_52_71, exacto_52_72, exacto_52_73, exacto_52_74, exacto_52_75, exacto_52_76, allExacto_53]
theorem allExacto_51 : allExacto [t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_51_52, exacto_51_53, exacto_51_54, exacto_51_55, exacto_51_56, exacto_51_57, exacto_51_58, exacto_51_59, exacto_51_60, exacto_51_61, exacto_51_62, exacto_51_63, exacto_51_64, exacto_51_65, exacto_51_66, exacto_51_67, exacto_51_68, exacto_51_69, exacto_51_70, exacto_51_71, exacto_51_72, exacto_51_73, exacto_51_74, exacto_51_75, exacto_51_76, allExacto_52]
theorem allExacto_50 : allExacto [t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_50_51, exacto_50_52, exacto_50_53, exacto_50_54, exacto_50_55, exacto_50_56, exacto_50_57, exacto_50_58, exacto_50_59, exacto_50_60, exacto_50_61, exacto_50_62, exacto_50_63, exacto_50_64, exacto_50_65, exacto_50_66, exacto_50_67, exacto_50_68, exacto_50_69, exacto_50_70, exacto_50_71, exacto_50_72, exacto_50_73, exacto_50_74, exacto_50_75, exacto_50_76, allExacto_51]
theorem allExacto_49 : allExacto [t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_49_50, exacto_49_51, exacto_49_52, exacto_49_53, exacto_49_54, exacto_49_55, exacto_49_56, exacto_49_57, exacto_49_58, exacto_49_59, exacto_49_60, exacto_49_61, exacto_49_62, exacto_49_63, exacto_49_64, exacto_49_65, exacto_49_66, exacto_49_67, exacto_49_68, exacto_49_69, exacto_49_70, exacto_49_71, exacto_49_72, exacto_49_73, exacto_49_74, exacto_49_75, exacto_49_76, allExacto_50]
theorem allExacto_48 : allExacto [t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_48_49, exacto_48_50, exacto_48_51, exacto_48_52, exacto_48_53, exacto_48_54, exacto_48_55, exacto_48_56, exacto_48_57, exacto_48_58, exacto_48_59, exacto_48_60, exacto_48_61, exacto_48_62, exacto_48_63, exacto_48_64, exacto_48_65, exacto_48_66, exacto_48_67, exacto_48_68, exacto_48_69, exacto_48_70, exacto_48_71, exacto_48_72, exacto_48_73, exacto_48_74, exacto_48_75, exacto_48_76, allExacto_49]
theorem allExacto_47 : allExacto [t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_47_48, exacto_47_49, exacto_47_50, exacto_47_51, exacto_47_52, exacto_47_53, exacto_47_54, exacto_47_55, exacto_47_56, exacto_47_57, exacto_47_58, exacto_47_59, exacto_47_60, exacto_47_61, exacto_47_62, exacto_47_63, exacto_47_64, exacto_47_65, exacto_47_66, exacto_47_67, exacto_47_68, exacto_47_69, exacto_47_70, exacto_47_71, exacto_47_72, exacto_47_73, exacto_47_74, exacto_47_75, exacto_47_76, allExacto_48]
theorem allExacto_46 : allExacto [t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_46_47, exacto_46_48, exacto_46_49, exacto_46_50, exacto_46_51, exacto_46_52, exacto_46_53, exacto_46_54, exacto_46_55, exacto_46_56, exacto_46_57, exacto_46_58, exacto_46_59, exacto_46_60, exacto_46_61, exacto_46_62, exacto_46_63, exacto_46_64, exacto_46_65, exacto_46_66, exacto_46_67, exacto_46_68, exacto_46_69, exacto_46_70, exacto_46_71, exacto_46_72, exacto_46_73, exacto_46_74, exacto_46_75, exacto_46_76, allExacto_47]
theorem allExacto_45 : allExacto [t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_45_46, exacto_45_47, exacto_45_48, exacto_45_49, exacto_45_50, exacto_45_51, exacto_45_52, exacto_45_53, exacto_45_54, exacto_45_55, exacto_45_56, exacto_45_57, exacto_45_58, exacto_45_59, exacto_45_60, exacto_45_61, exacto_45_62, exacto_45_63, exacto_45_64, exacto_45_65, exacto_45_66, exacto_45_67, exacto_45_68, exacto_45_69, exacto_45_70, exacto_45_71, exacto_45_72, exacto_45_73, exacto_45_74, exacto_45_75, exacto_45_76, allExacto_46]
theorem allExacto_44 : allExacto [t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_44_45, exacto_44_46, exacto_44_47, exacto_44_48, exacto_44_49, exacto_44_50, exacto_44_51, exacto_44_52, exacto_44_53, exacto_44_54, exacto_44_55, exacto_44_56, exacto_44_57, exacto_44_58, exacto_44_59, exacto_44_60, exacto_44_61, exacto_44_62, exacto_44_63, exacto_44_64, exacto_44_65, exacto_44_66, exacto_44_67, exacto_44_68, exacto_44_69, exacto_44_70, exacto_44_71, exacto_44_72, exacto_44_73, exacto_44_74, exacto_44_75, exacto_44_76, allExacto_45]
theorem allExacto_43 : allExacto [t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_43_44, exacto_43_45, exacto_43_46, exacto_43_47, exacto_43_48, exacto_43_49, exacto_43_50, exacto_43_51, exacto_43_52, exacto_43_53, exacto_43_54, exacto_43_55, exacto_43_56, exacto_43_57, exacto_43_58, exacto_43_59, exacto_43_60, exacto_43_61, exacto_43_62, exacto_43_63, exacto_43_64, exacto_43_65, exacto_43_66, exacto_43_67, exacto_43_68, exacto_43_69, exacto_43_70, exacto_43_71, exacto_43_72, exacto_43_73, exacto_43_74, exacto_43_75, exacto_43_76, allExacto_44]
theorem allExacto_42 : allExacto [t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_42_43, exacto_42_44, exacto_42_45, exacto_42_46, exacto_42_47, exacto_42_48, exacto_42_49, exacto_42_50, exacto_42_51, exacto_42_52, exacto_42_53, exacto_42_54, exacto_42_55, exacto_42_56, exacto_42_57, exacto_42_58, exacto_42_59, exacto_42_60, exacto_42_61, exacto_42_62, exacto_42_63, exacto_42_64, exacto_42_65, exacto_42_66, exacto_42_67, exacto_42_68, exacto_42_69, exacto_42_70, exacto_42_71, exacto_42_72, exacto_42_73, exacto_42_74, exacto_42_75, exacto_42_76, allExacto_43]
theorem allExacto_41 : allExacto [t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_41_42, exacto_41_43, exacto_41_44, exacto_41_45, exacto_41_46, exacto_41_47, exacto_41_48, exacto_41_49, exacto_41_50, exacto_41_51, exacto_41_52, exacto_41_53, exacto_41_54, exacto_41_55, exacto_41_56, exacto_41_57, exacto_41_58, exacto_41_59, exacto_41_60, exacto_41_61, exacto_41_62, exacto_41_63, exacto_41_64, exacto_41_65, exacto_41_66, exacto_41_67, exacto_41_68, exacto_41_69, exacto_41_70, exacto_41_71, exacto_41_72, exacto_41_73, exacto_41_74, exacto_41_75, exacto_41_76, allExacto_42]
theorem allExacto_40 : allExacto [t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_40_41, exacto_40_42, exacto_40_43, exacto_40_44, exacto_40_45, exacto_40_46, exacto_40_47, exacto_40_48, exacto_40_49, exacto_40_50, exacto_40_51, exacto_40_52, exacto_40_53, exacto_40_54, exacto_40_55, exacto_40_56, exacto_40_57, exacto_40_58, exacto_40_59, exacto_40_60, exacto_40_61, exacto_40_62, exacto_40_63, exacto_40_64, exacto_40_65, exacto_40_66, exacto_40_67, exacto_40_68, exacto_40_69, exacto_40_70, exacto_40_71, exacto_40_72, exacto_40_73, exacto_40_74, exacto_40_75, exacto_40_76, allExacto_41]
theorem allExacto_39 : allExacto [t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_39_40, exacto_39_41, exacto_39_42, exacto_39_43, exacto_39_44, exacto_39_45, exacto_39_46, exacto_39_47, exacto_39_48, exacto_39_49, exacto_39_50, exacto_39_51, exacto_39_52, exacto_39_53, exacto_39_54, exacto_39_55, exacto_39_56, exacto_39_57, exacto_39_58, exacto_39_59, exacto_39_60, exacto_39_61, exacto_39_62, exacto_39_63, exacto_39_64, exacto_39_65, exacto_39_66, exacto_39_67, exacto_39_68, exacto_39_69, exacto_39_70, exacto_39_71, exacto_39_72, exacto_39_73, exacto_39_74, exacto_39_75, exacto_39_76, allExacto_40]
theorem allExacto_38 : allExacto [t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_38_39, exacto_38_40, exacto_38_41, exacto_38_42, exacto_38_43, exacto_38_44, exacto_38_45, exacto_38_46, exacto_38_47, exacto_38_48, exacto_38_49, exacto_38_50, exacto_38_51, exacto_38_52, exacto_38_53, exacto_38_54, exacto_38_55, exacto_38_56, exacto_38_57, exacto_38_58, exacto_38_59, exacto_38_60, exacto_38_61, exacto_38_62, exacto_38_63, exacto_38_64, exacto_38_65, exacto_38_66, exacto_38_67, exacto_38_68, exacto_38_69, exacto_38_70, exacto_38_71, exacto_38_72, exacto_38_73, exacto_38_74, exacto_38_75, exacto_38_76, allExacto_39]
theorem allExacto_37 : allExacto [t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_37_38, exacto_37_39, exacto_37_40, exacto_37_41, exacto_37_42, exacto_37_43, exacto_37_44, exacto_37_45, exacto_37_46, exacto_37_47, exacto_37_48, exacto_37_49, exacto_37_50, exacto_37_51, exacto_37_52, exacto_37_53, exacto_37_54, exacto_37_55, exacto_37_56, exacto_37_57, exacto_37_58, exacto_37_59, exacto_37_60, exacto_37_61, exacto_37_62, exacto_37_63, exacto_37_64, exacto_37_65, exacto_37_66, exacto_37_67, exacto_37_68, exacto_37_69, exacto_37_70, exacto_37_71, exacto_37_72, exacto_37_73, exacto_37_74, exacto_37_75, exacto_37_76, allExacto_38]
theorem allExacto_36 : allExacto [t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_36_37, exacto_36_38, exacto_36_39, exacto_36_40, exacto_36_41, exacto_36_42, exacto_36_43, exacto_36_44, exacto_36_45, exacto_36_46, exacto_36_47, exacto_36_48, exacto_36_49, exacto_36_50, exacto_36_51, exacto_36_52, exacto_36_53, exacto_36_54, exacto_36_55, exacto_36_56, exacto_36_57, exacto_36_58, exacto_36_59, exacto_36_60, exacto_36_61, exacto_36_62, exacto_36_63, exacto_36_64, exacto_36_65, exacto_36_66, exacto_36_67, exacto_36_68, exacto_36_69, exacto_36_70, exacto_36_71, exacto_36_72, exacto_36_73, exacto_36_74, exacto_36_75, exacto_36_76, allExacto_37]
theorem allExacto_35 : allExacto [t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_35_36, exacto_35_37, exacto_35_38, exacto_35_39, exacto_35_40, exacto_35_41, exacto_35_42, exacto_35_43, exacto_35_44, exacto_35_45, exacto_35_46, exacto_35_47, exacto_35_48, exacto_35_49, exacto_35_50, exacto_35_51, exacto_35_52, exacto_35_53, exacto_35_54, exacto_35_55, exacto_35_56, exacto_35_57, exacto_35_58, exacto_35_59, exacto_35_60, exacto_35_61, exacto_35_62, exacto_35_63, exacto_35_64, exacto_35_65, exacto_35_66, exacto_35_67, exacto_35_68, exacto_35_69, exacto_35_70, exacto_35_71, exacto_35_72, exacto_35_73, exacto_35_74, exacto_35_75, exacto_35_76, allExacto_36]
theorem allExacto_34 : allExacto [t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_34_35, exacto_34_36, exacto_34_37, exacto_34_38, exacto_34_39, exacto_34_40, exacto_34_41, exacto_34_42, exacto_34_43, exacto_34_44, exacto_34_45, exacto_34_46, exacto_34_47, exacto_34_48, exacto_34_49, exacto_34_50, exacto_34_51, exacto_34_52, exacto_34_53, exacto_34_54, exacto_34_55, exacto_34_56, exacto_34_57, exacto_34_58, exacto_34_59, exacto_34_60, exacto_34_61, exacto_34_62, exacto_34_63, exacto_34_64, exacto_34_65, exacto_34_66, exacto_34_67, exacto_34_68, exacto_34_69, exacto_34_70, exacto_34_71, exacto_34_72, exacto_34_73, exacto_34_74, exacto_34_75, exacto_34_76, allExacto_35]
theorem allExacto_33 : allExacto [t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_33_34, exacto_33_35, exacto_33_36, exacto_33_37, exacto_33_38, exacto_33_39, exacto_33_40, exacto_33_41, exacto_33_42, exacto_33_43, exacto_33_44, exacto_33_45, exacto_33_46, exacto_33_47, exacto_33_48, exacto_33_49, exacto_33_50, exacto_33_51, exacto_33_52, exacto_33_53, exacto_33_54, exacto_33_55, exacto_33_56, exacto_33_57, exacto_33_58, exacto_33_59, exacto_33_60, exacto_33_61, exacto_33_62, exacto_33_63, exacto_33_64, exacto_33_65, exacto_33_66, exacto_33_67, exacto_33_68, exacto_33_69, exacto_33_70, exacto_33_71, exacto_33_72, exacto_33_73, exacto_33_74, exacto_33_75, exacto_33_76, allExacto_34]
theorem allExacto_32 : allExacto [t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_32_33, exacto_32_34, exacto_32_35, exacto_32_36, exacto_32_37, exacto_32_38, exacto_32_39, exacto_32_40, exacto_32_41, exacto_32_42, exacto_32_43, exacto_32_44, exacto_32_45, exacto_32_46, exacto_32_47, exacto_32_48, exacto_32_49, exacto_32_50, exacto_32_51, exacto_32_52, exacto_32_53, exacto_32_54, exacto_32_55, exacto_32_56, exacto_32_57, exacto_32_58, exacto_32_59, exacto_32_60, exacto_32_61, exacto_32_62, exacto_32_63, exacto_32_64, exacto_32_65, exacto_32_66, exacto_32_67, exacto_32_68, exacto_32_69, exacto_32_70, exacto_32_71, exacto_32_72, exacto_32_73, exacto_32_74, exacto_32_75, exacto_32_76, allExacto_33]
theorem allExacto_31 : allExacto [t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_31_32, exacto_31_33, exacto_31_34, exacto_31_35, exacto_31_36, exacto_31_37, exacto_31_38, exacto_31_39, exacto_31_40, exacto_31_41, exacto_31_42, exacto_31_43, exacto_31_44, exacto_31_45, exacto_31_46, exacto_31_47, exacto_31_48, exacto_31_49, exacto_31_50, exacto_31_51, exacto_31_52, exacto_31_53, exacto_31_54, exacto_31_55, exacto_31_56, exacto_31_57, exacto_31_58, exacto_31_59, exacto_31_60, exacto_31_61, exacto_31_62, exacto_31_63, exacto_31_64, exacto_31_65, exacto_31_66, exacto_31_67, exacto_31_68, exacto_31_69, exacto_31_70, exacto_31_71, exacto_31_72, exacto_31_73, exacto_31_74, exacto_31_75, exacto_31_76, allExacto_32]
theorem allExacto_30 : allExacto [t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_30_31, exacto_30_32, exacto_30_33, exacto_30_34, exacto_30_35, exacto_30_36, exacto_30_37, exacto_30_38, exacto_30_39, exacto_30_40, exacto_30_41, exacto_30_42, exacto_30_43, exacto_30_44, exacto_30_45, exacto_30_46, exacto_30_47, exacto_30_48, exacto_30_49, exacto_30_50, exacto_30_51, exacto_30_52, exacto_30_53, exacto_30_54, exacto_30_55, exacto_30_56, exacto_30_57, exacto_30_58, exacto_30_59, exacto_30_60, exacto_30_61, exacto_30_62, exacto_30_63, exacto_30_64, exacto_30_65, exacto_30_66, exacto_30_67, exacto_30_68, exacto_30_69, exacto_30_70, exacto_30_71, exacto_30_72, exacto_30_73, exacto_30_74, exacto_30_75, exacto_30_76, allExacto_31]
theorem allExacto_29 : allExacto [t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_29_30, exacto_29_31, exacto_29_32, exacto_29_33, exacto_29_34, exacto_29_35, exacto_29_36, exacto_29_37, exacto_29_38, exacto_29_39, exacto_29_40, exacto_29_41, exacto_29_42, exacto_29_43, exacto_29_44, exacto_29_45, exacto_29_46, exacto_29_47, exacto_29_48, exacto_29_49, exacto_29_50, exacto_29_51, exacto_29_52, exacto_29_53, exacto_29_54, exacto_29_55, exacto_29_56, exacto_29_57, exacto_29_58, exacto_29_59, exacto_29_60, exacto_29_61, exacto_29_62, exacto_29_63, exacto_29_64, exacto_29_65, exacto_29_66, exacto_29_67, exacto_29_68, exacto_29_69, exacto_29_70, exacto_29_71, exacto_29_72, exacto_29_73, exacto_29_74, exacto_29_75, exacto_29_76, allExacto_30]
theorem allExacto_28 : allExacto [t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_28_29, exacto_28_30, exacto_28_31, exacto_28_32, exacto_28_33, exacto_28_34, exacto_28_35, exacto_28_36, exacto_28_37, exacto_28_38, exacto_28_39, exacto_28_40, exacto_28_41, exacto_28_42, exacto_28_43, exacto_28_44, exacto_28_45, exacto_28_46, exacto_28_47, exacto_28_48, exacto_28_49, exacto_28_50, exacto_28_51, exacto_28_52, exacto_28_53, exacto_28_54, exacto_28_55, exacto_28_56, exacto_28_57, exacto_28_58, exacto_28_59, exacto_28_60, exacto_28_61, exacto_28_62, exacto_28_63, exacto_28_64, exacto_28_65, exacto_28_66, exacto_28_67, exacto_28_68, exacto_28_69, exacto_28_70, exacto_28_71, exacto_28_72, exacto_28_73, exacto_28_74, exacto_28_75, exacto_28_76, allExacto_29]
theorem allExacto_27 : allExacto [t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_27_28, exacto_27_29, exacto_27_30, exacto_27_31, exacto_27_32, exacto_27_33, exacto_27_34, exacto_27_35, exacto_27_36, exacto_27_37, exacto_27_38, exacto_27_39, exacto_27_40, exacto_27_41, exacto_27_42, exacto_27_43, exacto_27_44, exacto_27_45, exacto_27_46, exacto_27_47, exacto_27_48, exacto_27_49, exacto_27_50, exacto_27_51, exacto_27_52, exacto_27_53, exacto_27_54, exacto_27_55, exacto_27_56, exacto_27_57, exacto_27_58, exacto_27_59, exacto_27_60, exacto_27_61, exacto_27_62, exacto_27_63, exacto_27_64, exacto_27_65, exacto_27_66, exacto_27_67, exacto_27_68, exacto_27_69, exacto_27_70, exacto_27_71, exacto_27_72, exacto_27_73, exacto_27_74, exacto_27_75, exacto_27_76, allExacto_28]
theorem allExacto_26 : allExacto [t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_26_27, exacto_26_28, exacto_26_29, exacto_26_30, exacto_26_31, exacto_26_32, exacto_26_33, exacto_26_34, exacto_26_35, exacto_26_36, exacto_26_37, exacto_26_38, exacto_26_39, exacto_26_40, exacto_26_41, exacto_26_42, exacto_26_43, exacto_26_44, exacto_26_45, exacto_26_46, exacto_26_47, exacto_26_48, exacto_26_49, exacto_26_50, exacto_26_51, exacto_26_52, exacto_26_53, exacto_26_54, exacto_26_55, exacto_26_56, exacto_26_57, exacto_26_58, exacto_26_59, exacto_26_60, exacto_26_61, exacto_26_62, exacto_26_63, exacto_26_64, exacto_26_65, exacto_26_66, exacto_26_67, exacto_26_68, exacto_26_69, exacto_26_70, exacto_26_71, exacto_26_72, exacto_26_73, exacto_26_74, exacto_26_75, exacto_26_76, allExacto_27]
theorem allExacto_25 : allExacto [t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_25_26, exacto_25_27, exacto_25_28, exacto_25_29, exacto_25_30, exacto_25_31, exacto_25_32, exacto_25_33, exacto_25_34, exacto_25_35, exacto_25_36, exacto_25_37, exacto_25_38, exacto_25_39, exacto_25_40, exacto_25_41, exacto_25_42, exacto_25_43, exacto_25_44, exacto_25_45, exacto_25_46, exacto_25_47, exacto_25_48, exacto_25_49, exacto_25_50, exacto_25_51, exacto_25_52, exacto_25_53, exacto_25_54, exacto_25_55, exacto_25_56, exacto_25_57, exacto_25_58, exacto_25_59, exacto_25_60, exacto_25_61, exacto_25_62, exacto_25_63, exacto_25_64, exacto_25_65, exacto_25_66, exacto_25_67, exacto_25_68, exacto_25_69, exacto_25_70, exacto_25_71, exacto_25_72, exacto_25_73, exacto_25_74, exacto_25_75, exacto_25_76, allExacto_26]
theorem allExacto_24 : allExacto [t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_24_25, exacto_24_26, exacto_24_27, exacto_24_28, exacto_24_29, exacto_24_30, exacto_24_31, exacto_24_32, exacto_24_33, exacto_24_34, exacto_24_35, exacto_24_36, exacto_24_37, exacto_24_38, exacto_24_39, exacto_24_40, exacto_24_41, exacto_24_42, exacto_24_43, exacto_24_44, exacto_24_45, exacto_24_46, exacto_24_47, exacto_24_48, exacto_24_49, exacto_24_50, exacto_24_51, exacto_24_52, exacto_24_53, exacto_24_54, exacto_24_55, exacto_24_56, exacto_24_57, exacto_24_58, exacto_24_59, exacto_24_60, exacto_24_61, exacto_24_62, exacto_24_63, exacto_24_64, exacto_24_65, exacto_24_66, exacto_24_67, exacto_24_68, exacto_24_69, exacto_24_70, exacto_24_71, exacto_24_72, exacto_24_73, exacto_24_74, exacto_24_75, exacto_24_76, allExacto_25]
theorem allExacto_23 : allExacto [t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_23_24, exacto_23_25, exacto_23_26, exacto_23_27, exacto_23_28, exacto_23_29, exacto_23_30, exacto_23_31, exacto_23_32, exacto_23_33, exacto_23_34, exacto_23_35, exacto_23_36, exacto_23_37, exacto_23_38, exacto_23_39, exacto_23_40, exacto_23_41, exacto_23_42, exacto_23_43, exacto_23_44, exacto_23_45, exacto_23_46, exacto_23_47, exacto_23_48, exacto_23_49, exacto_23_50, exacto_23_51, exacto_23_52, exacto_23_53, exacto_23_54, exacto_23_55, exacto_23_56, exacto_23_57, exacto_23_58, exacto_23_59, exacto_23_60, exacto_23_61, exacto_23_62, exacto_23_63, exacto_23_64, exacto_23_65, exacto_23_66, exacto_23_67, exacto_23_68, exacto_23_69, exacto_23_70, exacto_23_71, exacto_23_72, exacto_23_73, exacto_23_74, exacto_23_75, exacto_23_76, allExacto_24]
theorem allExacto_22 : allExacto [t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_22_23, exacto_22_24, exacto_22_25, exacto_22_26, exacto_22_27, exacto_22_28, exacto_22_29, exacto_22_30, exacto_22_31, exacto_22_32, exacto_22_33, exacto_22_34, exacto_22_35, exacto_22_36, exacto_22_37, exacto_22_38, exacto_22_39, exacto_22_40, exacto_22_41, exacto_22_42, exacto_22_43, exacto_22_44, exacto_22_45, exacto_22_46, exacto_22_47, exacto_22_48, exacto_22_49, exacto_22_50, exacto_22_51, exacto_22_52, exacto_22_53, exacto_22_54, exacto_22_55, exacto_22_56, exacto_22_57, exacto_22_58, exacto_22_59, exacto_22_60, exacto_22_61, exacto_22_62, exacto_22_63, exacto_22_64, exacto_22_65, exacto_22_66, exacto_22_67, exacto_22_68, exacto_22_69, exacto_22_70, exacto_22_71, exacto_22_72, exacto_22_73, exacto_22_74, exacto_22_75, exacto_22_76, allExacto_23]
theorem allExacto_21 : allExacto [t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_21_22, exacto_21_23, exacto_21_24, exacto_21_25, exacto_21_26, exacto_21_27, exacto_21_28, exacto_21_29, exacto_21_30, exacto_21_31, exacto_21_32, exacto_21_33, exacto_21_34, exacto_21_35, exacto_21_36, exacto_21_37, exacto_21_38, exacto_21_39, exacto_21_40, exacto_21_41, exacto_21_42, exacto_21_43, exacto_21_44, exacto_21_45, exacto_21_46, exacto_21_47, exacto_21_48, exacto_21_49, exacto_21_50, exacto_21_51, exacto_21_52, exacto_21_53, exacto_21_54, exacto_21_55, exacto_21_56, exacto_21_57, exacto_21_58, exacto_21_59, exacto_21_60, exacto_21_61, exacto_21_62, exacto_21_63, exacto_21_64, exacto_21_65, exacto_21_66, exacto_21_67, exacto_21_68, exacto_21_69, exacto_21_70, exacto_21_71, exacto_21_72, exacto_21_73, exacto_21_74, exacto_21_75, exacto_21_76, allExacto_22]
theorem allExacto_20 : allExacto [t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_20_21, exacto_20_22, exacto_20_23, exacto_20_24, exacto_20_25, exacto_20_26, exacto_20_27, exacto_20_28, exacto_20_29, exacto_20_30, exacto_20_31, exacto_20_32, exacto_20_33, exacto_20_34, exacto_20_35, exacto_20_36, exacto_20_37, exacto_20_38, exacto_20_39, exacto_20_40, exacto_20_41, exacto_20_42, exacto_20_43, exacto_20_44, exacto_20_45, exacto_20_46, exacto_20_47, exacto_20_48, exacto_20_49, exacto_20_50, exacto_20_51, exacto_20_52, exacto_20_53, exacto_20_54, exacto_20_55, exacto_20_56, exacto_20_57, exacto_20_58, exacto_20_59, exacto_20_60, exacto_20_61, exacto_20_62, exacto_20_63, exacto_20_64, exacto_20_65, exacto_20_66, exacto_20_67, exacto_20_68, exacto_20_69, exacto_20_70, exacto_20_71, exacto_20_72, exacto_20_73, exacto_20_74, exacto_20_75, exacto_20_76, allExacto_21]
theorem allExacto_19 : allExacto [t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_19_20, exacto_19_21, exacto_19_22, exacto_19_23, exacto_19_24, exacto_19_25, exacto_19_26, exacto_19_27, exacto_19_28, exacto_19_29, exacto_19_30, exacto_19_31, exacto_19_32, exacto_19_33, exacto_19_34, exacto_19_35, exacto_19_36, exacto_19_37, exacto_19_38, exacto_19_39, exacto_19_40, exacto_19_41, exacto_19_42, exacto_19_43, exacto_19_44, exacto_19_45, exacto_19_46, exacto_19_47, exacto_19_48, exacto_19_49, exacto_19_50, exacto_19_51, exacto_19_52, exacto_19_53, exacto_19_54, exacto_19_55, exacto_19_56, exacto_19_57, exacto_19_58, exacto_19_59, exacto_19_60, exacto_19_61, exacto_19_62, exacto_19_63, exacto_19_64, exacto_19_65, exacto_19_66, exacto_19_67, exacto_19_68, exacto_19_69, exacto_19_70, exacto_19_71, exacto_19_72, exacto_19_73, exacto_19_74, exacto_19_75, exacto_19_76, allExacto_20]
theorem allExacto_18 : allExacto [t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_18_19, exacto_18_20, exacto_18_21, exacto_18_22, exacto_18_23, exacto_18_24, exacto_18_25, exacto_18_26, exacto_18_27, exacto_18_28, exacto_18_29, exacto_18_30, exacto_18_31, exacto_18_32, exacto_18_33, exacto_18_34, exacto_18_35, exacto_18_36, exacto_18_37, exacto_18_38, exacto_18_39, exacto_18_40, exacto_18_41, exacto_18_42, exacto_18_43, exacto_18_44, exacto_18_45, exacto_18_46, exacto_18_47, exacto_18_48, exacto_18_49, exacto_18_50, exacto_18_51, exacto_18_52, exacto_18_53, exacto_18_54, exacto_18_55, exacto_18_56, exacto_18_57, exacto_18_58, exacto_18_59, exacto_18_60, exacto_18_61, exacto_18_62, exacto_18_63, exacto_18_64, exacto_18_65, exacto_18_66, exacto_18_67, exacto_18_68, exacto_18_69, exacto_18_70, exacto_18_71, exacto_18_72, exacto_18_73, exacto_18_74, exacto_18_75, exacto_18_76, allExacto_19]
theorem allExacto_17 : allExacto [t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_17_18, exacto_17_19, exacto_17_20, exacto_17_21, exacto_17_22, exacto_17_23, exacto_17_24, exacto_17_25, exacto_17_26, exacto_17_27, exacto_17_28, exacto_17_29, exacto_17_30, exacto_17_31, exacto_17_32, exacto_17_33, exacto_17_34, exacto_17_35, exacto_17_36, exacto_17_37, exacto_17_38, exacto_17_39, exacto_17_40, exacto_17_41, exacto_17_42, exacto_17_43, exacto_17_44, exacto_17_45, exacto_17_46, exacto_17_47, exacto_17_48, exacto_17_49, exacto_17_50, exacto_17_51, exacto_17_52, exacto_17_53, exacto_17_54, exacto_17_55, exacto_17_56, exacto_17_57, exacto_17_58, exacto_17_59, exacto_17_60, exacto_17_61, exacto_17_62, exacto_17_63, exacto_17_64, exacto_17_65, exacto_17_66, exacto_17_67, exacto_17_68, exacto_17_69, exacto_17_70, exacto_17_71, exacto_17_72, exacto_17_73, exacto_17_74, exacto_17_75, exacto_17_76, allExacto_18]
theorem allExacto_16 : allExacto [t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_16_17, exacto_16_18, exacto_16_19, exacto_16_20, exacto_16_21, exacto_16_22, exacto_16_23, exacto_16_24, exacto_16_25, exacto_16_26, exacto_16_27, exacto_16_28, exacto_16_29, exacto_16_30, exacto_16_31, exacto_16_32, exacto_16_33, exacto_16_34, exacto_16_35, exacto_16_36, exacto_16_37, exacto_16_38, exacto_16_39, exacto_16_40, exacto_16_41, exacto_16_42, exacto_16_43, exacto_16_44, exacto_16_45, exacto_16_46, exacto_16_47, exacto_16_48, exacto_16_49, exacto_16_50, exacto_16_51, exacto_16_52, exacto_16_53, exacto_16_54, exacto_16_55, exacto_16_56, exacto_16_57, exacto_16_58, exacto_16_59, exacto_16_60, exacto_16_61, exacto_16_62, exacto_16_63, exacto_16_64, exacto_16_65, exacto_16_66, exacto_16_67, exacto_16_68, exacto_16_69, exacto_16_70, exacto_16_71, exacto_16_72, exacto_16_73, exacto_16_74, exacto_16_75, exacto_16_76, allExacto_17]
theorem allExacto_15 : allExacto [t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_15_16, exacto_15_17, exacto_15_18, exacto_15_19, exacto_15_20, exacto_15_21, exacto_15_22, exacto_15_23, exacto_15_24, exacto_15_25, exacto_15_26, exacto_15_27, exacto_15_28, exacto_15_29, exacto_15_30, exacto_15_31, exacto_15_32, exacto_15_33, exacto_15_34, exacto_15_35, exacto_15_36, exacto_15_37, exacto_15_38, exacto_15_39, exacto_15_40, exacto_15_41, exacto_15_42, exacto_15_43, exacto_15_44, exacto_15_45, exacto_15_46, exacto_15_47, exacto_15_48, exacto_15_49, exacto_15_50, exacto_15_51, exacto_15_52, exacto_15_53, exacto_15_54, exacto_15_55, exacto_15_56, exacto_15_57, exacto_15_58, exacto_15_59, exacto_15_60, exacto_15_61, exacto_15_62, exacto_15_63, exacto_15_64, exacto_15_65, exacto_15_66, exacto_15_67, exacto_15_68, exacto_15_69, exacto_15_70, exacto_15_71, exacto_15_72, exacto_15_73, exacto_15_74, exacto_15_75, exacto_15_76, allExacto_16]
theorem allExacto_14 : allExacto [t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_14_15, exacto_14_16, exacto_14_17, exacto_14_18, exacto_14_19, exacto_14_20, exacto_14_21, exacto_14_22, exacto_14_23, exacto_14_24, exacto_14_25, exacto_14_26, exacto_14_27, exacto_14_28, exacto_14_29, exacto_14_30, exacto_14_31, exacto_14_32, exacto_14_33, exacto_14_34, exacto_14_35, exacto_14_36, exacto_14_37, exacto_14_38, exacto_14_39, exacto_14_40, exacto_14_41, exacto_14_42, exacto_14_43, exacto_14_44, exacto_14_45, exacto_14_46, exacto_14_47, exacto_14_48, exacto_14_49, exacto_14_50, exacto_14_51, exacto_14_52, exacto_14_53, exacto_14_54, exacto_14_55, exacto_14_56, exacto_14_57, exacto_14_58, exacto_14_59, exacto_14_60, exacto_14_61, exacto_14_62, exacto_14_63, exacto_14_64, exacto_14_65, exacto_14_66, exacto_14_67, exacto_14_68, exacto_14_69, exacto_14_70, exacto_14_71, exacto_14_72, exacto_14_73, exacto_14_74, exacto_14_75, exacto_14_76, allExacto_15]
theorem allExacto_13 : allExacto [t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_13_14, exacto_13_15, exacto_13_16, exacto_13_17, exacto_13_18, exacto_13_19, exacto_13_20, exacto_13_21, exacto_13_22, exacto_13_23, exacto_13_24, exacto_13_25, exacto_13_26, exacto_13_27, exacto_13_28, exacto_13_29, exacto_13_30, exacto_13_31, exacto_13_32, exacto_13_33, exacto_13_34, exacto_13_35, exacto_13_36, exacto_13_37, exacto_13_38, exacto_13_39, exacto_13_40, exacto_13_41, exacto_13_42, exacto_13_43, exacto_13_44, exacto_13_45, exacto_13_46, exacto_13_47, exacto_13_48, exacto_13_49, exacto_13_50, exacto_13_51, exacto_13_52, exacto_13_53, exacto_13_54, exacto_13_55, exacto_13_56, exacto_13_57, exacto_13_58, exacto_13_59, exacto_13_60, exacto_13_61, exacto_13_62, exacto_13_63, exacto_13_64, exacto_13_65, exacto_13_66, exacto_13_67, exacto_13_68, exacto_13_69, exacto_13_70, exacto_13_71, exacto_13_72, exacto_13_73, exacto_13_74, exacto_13_75, exacto_13_76, allExacto_14]
theorem allExacto_12 : allExacto [t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_12_13, exacto_12_14, exacto_12_15, exacto_12_16, exacto_12_17, exacto_12_18, exacto_12_19, exacto_12_20, exacto_12_21, exacto_12_22, exacto_12_23, exacto_12_24, exacto_12_25, exacto_12_26, exacto_12_27, exacto_12_28, exacto_12_29, exacto_12_30, exacto_12_31, exacto_12_32, exacto_12_33, exacto_12_34, exacto_12_35, exacto_12_36, exacto_12_37, exacto_12_38, exacto_12_39, exacto_12_40, exacto_12_41, exacto_12_42, exacto_12_43, exacto_12_44, exacto_12_45, exacto_12_46, exacto_12_47, exacto_12_48, exacto_12_49, exacto_12_50, exacto_12_51, exacto_12_52, exacto_12_53, exacto_12_54, exacto_12_55, exacto_12_56, exacto_12_57, exacto_12_58, exacto_12_59, exacto_12_60, exacto_12_61, exacto_12_62, exacto_12_63, exacto_12_64, exacto_12_65, exacto_12_66, exacto_12_67, exacto_12_68, exacto_12_69, exacto_12_70, exacto_12_71, exacto_12_72, exacto_12_73, exacto_12_74, exacto_12_75, exacto_12_76, allExacto_13]
theorem allExacto_11 : allExacto [t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_11_12, exacto_11_13, exacto_11_14, exacto_11_15, exacto_11_16, exacto_11_17, exacto_11_18, exacto_11_19, exacto_11_20, exacto_11_21, exacto_11_22, exacto_11_23, exacto_11_24, exacto_11_25, exacto_11_26, exacto_11_27, exacto_11_28, exacto_11_29, exacto_11_30, exacto_11_31, exacto_11_32, exacto_11_33, exacto_11_34, exacto_11_35, exacto_11_36, exacto_11_37, exacto_11_38, exacto_11_39, exacto_11_40, exacto_11_41, exacto_11_42, exacto_11_43, exacto_11_44, exacto_11_45, exacto_11_46, exacto_11_47, exacto_11_48, exacto_11_49, exacto_11_50, exacto_11_51, exacto_11_52, exacto_11_53, exacto_11_54, exacto_11_55, exacto_11_56, exacto_11_57, exacto_11_58, exacto_11_59, exacto_11_60, exacto_11_61, exacto_11_62, exacto_11_63, exacto_11_64, exacto_11_65, exacto_11_66, exacto_11_67, exacto_11_68, exacto_11_69, exacto_11_70, exacto_11_71, exacto_11_72, exacto_11_73, exacto_11_74, exacto_11_75, exacto_11_76, allExacto_12]
theorem allExacto_10 : allExacto [t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_10_11, exacto_10_12, exacto_10_13, exacto_10_14, exacto_10_15, exacto_10_16, exacto_10_17, exacto_10_18, exacto_10_19, exacto_10_20, exacto_10_21, exacto_10_22, exacto_10_23, exacto_10_24, exacto_10_25, exacto_10_26, exacto_10_27, exacto_10_28, exacto_10_29, exacto_10_30, exacto_10_31, exacto_10_32, exacto_10_33, exacto_10_34, exacto_10_35, exacto_10_36, exacto_10_37, exacto_10_38, exacto_10_39, exacto_10_40, exacto_10_41, exacto_10_42, exacto_10_43, exacto_10_44, exacto_10_45, exacto_10_46, exacto_10_47, exacto_10_48, exacto_10_49, exacto_10_50, exacto_10_51, exacto_10_52, exacto_10_53, exacto_10_54, exacto_10_55, exacto_10_56, exacto_10_57, exacto_10_58, exacto_10_59, exacto_10_60, exacto_10_61, exacto_10_62, exacto_10_63, exacto_10_64, exacto_10_65, exacto_10_66, exacto_10_67, exacto_10_68, exacto_10_69, exacto_10_70, exacto_10_71, exacto_10_72, exacto_10_73, exacto_10_74, exacto_10_75, exacto_10_76, allExacto_11]
theorem allExacto_9 : allExacto [t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_9_10, exacto_9_11, exacto_9_12, exacto_9_13, exacto_9_14, exacto_9_15, exacto_9_16, exacto_9_17, exacto_9_18, exacto_9_19, exacto_9_20, exacto_9_21, exacto_9_22, exacto_9_23, exacto_9_24, exacto_9_25, exacto_9_26, exacto_9_27, exacto_9_28, exacto_9_29, exacto_9_30, exacto_9_31, exacto_9_32, exacto_9_33, exacto_9_34, exacto_9_35, exacto_9_36, exacto_9_37, exacto_9_38, exacto_9_39, exacto_9_40, exacto_9_41, exacto_9_42, exacto_9_43, exacto_9_44, exacto_9_45, exacto_9_46, exacto_9_47, exacto_9_48, exacto_9_49, exacto_9_50, exacto_9_51, exacto_9_52, exacto_9_53, exacto_9_54, exacto_9_55, exacto_9_56, exacto_9_57, exacto_9_58, exacto_9_59, exacto_9_60, exacto_9_61, exacto_9_62, exacto_9_63, exacto_9_64, exacto_9_65, exacto_9_66, exacto_9_67, exacto_9_68, exacto_9_69, exacto_9_70, exacto_9_71, exacto_9_72, exacto_9_73, exacto_9_74, exacto_9_75, exacto_9_76, allExacto_10]
theorem allExacto_8 : allExacto [t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_8_9, exacto_8_10, exacto_8_11, exacto_8_12, exacto_8_13, exacto_8_14, exacto_8_15, exacto_8_16, exacto_8_17, exacto_8_18, exacto_8_19, exacto_8_20, exacto_8_21, exacto_8_22, exacto_8_23, exacto_8_24, exacto_8_25, exacto_8_26, exacto_8_27, exacto_8_28, exacto_8_29, exacto_8_30, exacto_8_31, exacto_8_32, exacto_8_33, exacto_8_34, exacto_8_35, exacto_8_36, exacto_8_37, exacto_8_38, exacto_8_39, exacto_8_40, exacto_8_41, exacto_8_42, exacto_8_43, exacto_8_44, exacto_8_45, exacto_8_46, exacto_8_47, exacto_8_48, exacto_8_49, exacto_8_50, exacto_8_51, exacto_8_52, exacto_8_53, exacto_8_54, exacto_8_55, exacto_8_56, exacto_8_57, exacto_8_58, exacto_8_59, exacto_8_60, exacto_8_61, exacto_8_62, exacto_8_63, exacto_8_64, exacto_8_65, exacto_8_66, exacto_8_67, exacto_8_68, exacto_8_69, exacto_8_70, exacto_8_71, exacto_8_72, exacto_8_73, exacto_8_74, exacto_8_75, exacto_8_76, allExacto_9]
theorem allExacto_7 : allExacto [t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_7_8, exacto_7_9, exacto_7_10, exacto_7_11, exacto_7_12, exacto_7_13, exacto_7_14, exacto_7_15, exacto_7_16, exacto_7_17, exacto_7_18, exacto_7_19, exacto_7_20, exacto_7_21, exacto_7_22, exacto_7_23, exacto_7_24, exacto_7_25, exacto_7_26, exacto_7_27, exacto_7_28, exacto_7_29, exacto_7_30, exacto_7_31, exacto_7_32, exacto_7_33, exacto_7_34, exacto_7_35, exacto_7_36, exacto_7_37, exacto_7_38, exacto_7_39, exacto_7_40, exacto_7_41, exacto_7_42, exacto_7_43, exacto_7_44, exacto_7_45, exacto_7_46, exacto_7_47, exacto_7_48, exacto_7_49, exacto_7_50, exacto_7_51, exacto_7_52, exacto_7_53, exacto_7_54, exacto_7_55, exacto_7_56, exacto_7_57, exacto_7_58, exacto_7_59, exacto_7_60, exacto_7_61, exacto_7_62, exacto_7_63, exacto_7_64, exacto_7_65, exacto_7_66, exacto_7_67, exacto_7_68, exacto_7_69, exacto_7_70, exacto_7_71, exacto_7_72, exacto_7_73, exacto_7_74, exacto_7_75, exacto_7_76, allExacto_8]
theorem allExacto_6 : allExacto [t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_6_7, exacto_6_8, exacto_6_9, exacto_6_10, exacto_6_11, exacto_6_12, exacto_6_13, exacto_6_14, exacto_6_15, exacto_6_16, exacto_6_17, exacto_6_18, exacto_6_19, exacto_6_20, exacto_6_21, exacto_6_22, exacto_6_23, exacto_6_24, exacto_6_25, exacto_6_26, exacto_6_27, exacto_6_28, exacto_6_29, exacto_6_30, exacto_6_31, exacto_6_32, exacto_6_33, exacto_6_34, exacto_6_35, exacto_6_36, exacto_6_37, exacto_6_38, exacto_6_39, exacto_6_40, exacto_6_41, exacto_6_42, exacto_6_43, exacto_6_44, exacto_6_45, exacto_6_46, exacto_6_47, exacto_6_48, exacto_6_49, exacto_6_50, exacto_6_51, exacto_6_52, exacto_6_53, exacto_6_54, exacto_6_55, exacto_6_56, exacto_6_57, exacto_6_58, exacto_6_59, exacto_6_60, exacto_6_61, exacto_6_62, exacto_6_63, exacto_6_64, exacto_6_65, exacto_6_66, exacto_6_67, exacto_6_68, exacto_6_69, exacto_6_70, exacto_6_71, exacto_6_72, exacto_6_73, exacto_6_74, exacto_6_75, exacto_6_76, allExacto_7]
theorem allExacto_5 : allExacto [t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_5_6, exacto_5_7, exacto_5_8, exacto_5_9, exacto_5_10, exacto_5_11, exacto_5_12, exacto_5_13, exacto_5_14, exacto_5_15, exacto_5_16, exacto_5_17, exacto_5_18, exacto_5_19, exacto_5_20, exacto_5_21, exacto_5_22, exacto_5_23, exacto_5_24, exacto_5_25, exacto_5_26, exacto_5_27, exacto_5_28, exacto_5_29, exacto_5_30, exacto_5_31, exacto_5_32, exacto_5_33, exacto_5_34, exacto_5_35, exacto_5_36, exacto_5_37, exacto_5_38, exacto_5_39, exacto_5_40, exacto_5_41, exacto_5_42, exacto_5_43, exacto_5_44, exacto_5_45, exacto_5_46, exacto_5_47, exacto_5_48, exacto_5_49, exacto_5_50, exacto_5_51, exacto_5_52, exacto_5_53, exacto_5_54, exacto_5_55, exacto_5_56, exacto_5_57, exacto_5_58, exacto_5_59, exacto_5_60, exacto_5_61, exacto_5_62, exacto_5_63, exacto_5_64, exacto_5_65, exacto_5_66, exacto_5_67, exacto_5_68, exacto_5_69, exacto_5_70, exacto_5_71, exacto_5_72, exacto_5_73, exacto_5_74, exacto_5_75, exacto_5_76, allExacto_6]
theorem allExacto_4 : allExacto [t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_4_5, exacto_4_6, exacto_4_7, exacto_4_8, exacto_4_9, exacto_4_10, exacto_4_11, exacto_4_12, exacto_4_13, exacto_4_14, exacto_4_15, exacto_4_16, exacto_4_17, exacto_4_18, exacto_4_19, exacto_4_20, exacto_4_21, exacto_4_22, exacto_4_23, exacto_4_24, exacto_4_25, exacto_4_26, exacto_4_27, exacto_4_28, exacto_4_29, exacto_4_30, exacto_4_31, exacto_4_32, exacto_4_33, exacto_4_34, exacto_4_35, exacto_4_36, exacto_4_37, exacto_4_38, exacto_4_39, exacto_4_40, exacto_4_41, exacto_4_42, exacto_4_43, exacto_4_44, exacto_4_45, exacto_4_46, exacto_4_47, exacto_4_48, exacto_4_49, exacto_4_50, exacto_4_51, exacto_4_52, exacto_4_53, exacto_4_54, exacto_4_55, exacto_4_56, exacto_4_57, exacto_4_58, exacto_4_59, exacto_4_60, exacto_4_61, exacto_4_62, exacto_4_63, exacto_4_64, exacto_4_65, exacto_4_66, exacto_4_67, exacto_4_68, exacto_4_69, exacto_4_70, exacto_4_71, exacto_4_72, exacto_4_73, exacto_4_74, exacto_4_75, exacto_4_76, allExacto_5]
theorem allExacto_3 : allExacto [t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_3_4, exacto_3_5, exacto_3_6, exacto_3_7, exacto_3_8, exacto_3_9, exacto_3_10, exacto_3_11, exacto_3_12, exacto_3_13, exacto_3_14, exacto_3_15, exacto_3_16, exacto_3_17, exacto_3_18, exacto_3_19, exacto_3_20, exacto_3_21, exacto_3_22, exacto_3_23, exacto_3_24, exacto_3_25, exacto_3_26, exacto_3_27, exacto_3_28, exacto_3_29, exacto_3_30, exacto_3_31, exacto_3_32, exacto_3_33, exacto_3_34, exacto_3_35, exacto_3_36, exacto_3_37, exacto_3_38, exacto_3_39, exacto_3_40, exacto_3_41, exacto_3_42, exacto_3_43, exacto_3_44, exacto_3_45, exacto_3_46, exacto_3_47, exacto_3_48, exacto_3_49, exacto_3_50, exacto_3_51, exacto_3_52, exacto_3_53, exacto_3_54, exacto_3_55, exacto_3_56, exacto_3_57, exacto_3_58, exacto_3_59, exacto_3_60, exacto_3_61, exacto_3_62, exacto_3_63, exacto_3_64, exacto_3_65, exacto_3_66, exacto_3_67, exacto_3_68, exacto_3_69, exacto_3_70, exacto_3_71, exacto_3_72, exacto_3_73, exacto_3_74, exacto_3_75, exacto_3_76, allExacto_4]
theorem allExacto_2 : allExacto [t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_2_3, exacto_2_4, exacto_2_5, exacto_2_6, exacto_2_7, exacto_2_8, exacto_2_9, exacto_2_10, exacto_2_11, exacto_2_12, exacto_2_13, exacto_2_14, exacto_2_15, exacto_2_16, exacto_2_17, exacto_2_18, exacto_2_19, exacto_2_20, exacto_2_21, exacto_2_22, exacto_2_23, exacto_2_24, exacto_2_25, exacto_2_26, exacto_2_27, exacto_2_28, exacto_2_29, exacto_2_30, exacto_2_31, exacto_2_32, exacto_2_33, exacto_2_34, exacto_2_35, exacto_2_36, exacto_2_37, exacto_2_38, exacto_2_39, exacto_2_40, exacto_2_41, exacto_2_42, exacto_2_43, exacto_2_44, exacto_2_45, exacto_2_46, exacto_2_47, exacto_2_48, exacto_2_49, exacto_2_50, exacto_2_51, exacto_2_52, exacto_2_53, exacto_2_54, exacto_2_55, exacto_2_56, exacto_2_57, exacto_2_58, exacto_2_59, exacto_2_60, exacto_2_61, exacto_2_62, exacto_2_63, exacto_2_64, exacto_2_65, exacto_2_66, exacto_2_67, exacto_2_68, exacto_2_69, exacto_2_70, exacto_2_71, exacto_2_72, exacto_2_73, exacto_2_74, exacto_2_75, exacto_2_76, allExacto_3]
theorem allExacto_1 : allExacto [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_1_2, exacto_1_3, exacto_1_4, exacto_1_5, exacto_1_6, exacto_1_7, exacto_1_8, exacto_1_9, exacto_1_10, exacto_1_11, exacto_1_12, exacto_1_13, exacto_1_14, exacto_1_15, exacto_1_16, exacto_1_17, exacto_1_18, exacto_1_19, exacto_1_20, exacto_1_21, exacto_1_22, exacto_1_23, exacto_1_24, exacto_1_25, exacto_1_26, exacto_1_27, exacto_1_28, exacto_1_29, exacto_1_30, exacto_1_31, exacto_1_32, exacto_1_33, exacto_1_34, exacto_1_35, exacto_1_36, exacto_1_37, exacto_1_38, exacto_1_39, exacto_1_40, exacto_1_41, exacto_1_42, exacto_1_43, exacto_1_44, exacto_1_45, exacto_1_46, exacto_1_47, exacto_1_48, exacto_1_49, exacto_1_50, exacto_1_51, exacto_1_52, exacto_1_53, exacto_1_54, exacto_1_55, exacto_1_56, exacto_1_57, exacto_1_58, exacto_1_59, exacto_1_60, exacto_1_61, exacto_1_62, exacto_1_63, exacto_1_64, exacto_1_65, exacto_1_66, exacto_1_67, exacto_1_68, exacto_1_69, exacto_1_70, exacto_1_71, exacto_1_72, exacto_1_73, exacto_1_74, exacto_1_75, exacto_1_76, allExacto_2]
theorem allExacto_0 : allExacto [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true := by
  rw [allExacto_cons]
  simp [exacto_0_1, exacto_0_2, exacto_0_3, exacto_0_4, exacto_0_5, exacto_0_6, exacto_0_7, exacto_0_8, exacto_0_9, exacto_0_10, exacto_0_11, exacto_0_12, exacto_0_13, exacto_0_14, exacto_0_15, exacto_0_16, exacto_0_17, exacto_0_18, exacto_0_19, exacto_0_20, exacto_0_21, exacto_0_22, exacto_0_23, exacto_0_24, exacto_0_25, exacto_0_26, exacto_0_27, exacto_0_28, exacto_0_29, exacto_0_30, exacto_0_31, exacto_0_32, exacto_0_33, exacto_0_34, exacto_0_35, exacto_0_36, exacto_0_37, exacto_0_38, exacto_0_39, exacto_0_40, exacto_0_41, exacto_0_42, exacto_0_43, exacto_0_44, exacto_0_45, exacto_0_46, exacto_0_47, exacto_0_48, exacto_0_49, exacto_0_50, exacto_0_51, exacto_0_52, exacto_0_53, exacto_0_54, exacto_0_55, exacto_0_56, exacto_0_57, exacto_0_58, exacto_0_59, exacto_0_60, exacto_0_61, exacto_0_62, exacto_0_63, exacto_0_64, exacto_0_65, exacto_0_66, exacto_0_67, exacto_0_68, exacto_0_69, exacto_0_70, exacto_0_71, exacto_0_72, exacto_0_73, exacto_0_74, exacto_0_75, exacto_0_76, allExacto_1]

/-- El parche reparado: las 77 fichas, sin colision exacta. -/
theorem parche_reparado : allExacto tiles = true := by
  show allExacto [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76] = true
  rw [allExacto_cons]
  simp [exacto_0_1, exacto_0_2, exacto_0_3, exacto_0_4, exacto_0_5, exacto_0_6, exacto_0_7, exacto_0_8, exacto_0_9, exacto_0_10, exacto_0_11, exacto_0_12, exacto_0_13, exacto_0_14, exacto_0_15, exacto_0_16, exacto_0_17, exacto_0_18, exacto_0_19, exacto_0_20, exacto_0_21, exacto_0_22, exacto_0_23, exacto_0_24, exacto_0_25, exacto_0_26, exacto_0_27, exacto_0_28, exacto_0_29, exacto_0_30, exacto_0_31, exacto_0_32, exacto_0_33, exacto_0_34, exacto_0_35, exacto_0_36, exacto_0_37, exacto_0_38, exacto_0_39, exacto_0_40, exacto_0_41, exacto_0_42, exacto_0_43, exacto_0_44, exacto_0_45, exacto_0_46, exacto_0_47, exacto_0_48, exacto_0_49, exacto_0_50, exacto_0_51, exacto_0_52, exacto_0_53, exacto_0_54, exacto_0_55, exacto_0_56, exacto_0_57, exacto_0_58, exacto_0_59, exacto_0_60, exacto_0_61, exacto_0_62, exacto_0_63, exacto_0_64, exacto_0_65, exacto_0_66, exacto_0_67, exacto_0_68, exacto_0_69, exacto_0_70, exacto_0_71, exacto_0_72, exacto_0_73, exacto_0_74, exacto_0_75, exacto_0_76, allExacto_1]

/-- Las 77 fichas tienen el mismo |area doblada|. -/
theorem parche_area : tiles.all areaOK = true := by
  show [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76].all areaOK = true
  simp [area_ok_t0, area_ok_t1, area_ok_t2, area_ok_t3, area_ok_t4, area_ok_t5, area_ok_t6, area_ok_t7, area_ok_t8, area_ok_t9, area_ok_t10, area_ok_t11, area_ok_t12, area_ok_t13, area_ok_t14, area_ok_t15, area_ok_t16, area_ok_t17, area_ok_t18, area_ok_t19, area_ok_t20, area_ok_t21, area_ok_t22, area_ok_t23, area_ok_t24, area_ok_t25, area_ok_t26, area_ok_t27, area_ok_t28, area_ok_t29, area_ok_t30, area_ok_t31, area_ok_t32, area_ok_t33, area_ok_t34, area_ok_t35, area_ok_t36, area_ok_t37, area_ok_t38, area_ok_t39, area_ok_t40, area_ok_t41, area_ok_t42, area_ok_t43, area_ok_t44, area_ok_t45, area_ok_t46, area_ok_t47, area_ok_t48, area_ok_t49, area_ok_t50, area_ok_t51, area_ok_t52, area_ok_t53, area_ok_t54, area_ok_t55, area_ok_t56, area_ok_t57, area_ok_t58, area_ok_t59, area_ok_t60, area_ok_t61, area_ok_t62, area_ok_t63, area_ok_t64, area_ok_t65, area_ok_t66, area_ok_t67, area_ok_t68, area_ok_t69, area_ok_t70, area_ok_t71, area_ok_t72, area_ok_t73, area_ok_t74, area_ok_t75, area_ok_t76]

/-- Las 77 fichas son poligonos no degenerados con testigo dentro. -/
theorem parche_selfs : tiles.all selfOK = true := by
  show [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76].all selfOK = true
  simp [self_t0, self_t1, self_t2, self_t3, self_t4, self_t5, self_t6, self_t7, self_t8, self_t9, self_t10, self_t11, self_t12, self_t13, self_t14, self_t15, self_t16, self_t17, self_t18, self_t19, self_t20, self_t21, self_t22, self_t23, self_t24, self_t25, self_t26, self_t27, self_t28, self_t29, self_t30, self_t31, self_t32, self_t33, self_t34, self_t35, self_t36, self_t37, self_t38, self_t39, self_t40, self_t41, self_t42, self_t43, self_t44, self_t45, self_t46, self_t47, self_t48, self_t49, self_t50, self_t51, self_t52, self_t53, self_t54, self_t55, self_t56, self_t57, self_t58, self_t59, self_t60, self_t61, self_t62, self_t63, self_t64, self_t65, self_t66, self_t67, self_t68, self_t69, self_t70, self_t71, self_t72, self_t73, self_t74, self_t75, self_t76]

#print axioms HatP1R.parche_reparado
#print axioms HatP1R.parche_area
#print axioms HatP1R.parche_selfs

end HatP1R
