import FormalizacionMonotile.Hat.P1_Exacto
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

`sha256` de `P1_Kernel.lean`: `dea3ce596ebe130735ee5fe80021745cfefd46ed33a3cb4272c40b83ecd29a58`.
`sha256` de `LAYOUT_H14_77_Z12.json`: `58c3accd55dc94f6ccd74662cef89b97d5710d2617cb232115bd82c9fdd6ed4d`.

Axiomas esperados: `[propext, Classical.choice, Quot.sound]`.
-/

namespace HatP1H14

open HatP1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- Vertices de la ficha 57 del layout H14 (escala 26). -/
def vertsU57 : List Pt := 
    [P (1664) (-312),
     P (1586) (-338),
     P (1560) (-312),
     P (1612) (-260),
     P (1664) (-260),
     P (1664) (-208),
     P (1742) (-182),
     P (1768) (-208),
     P (1742) (-234),
     P (1820) (-260),
     P (1820) (-312),
     P (1768) (-312),
     P (1742) (-338)]

/-- La ficha 57 del layout H14. -/
def u57 : Tile := { verts := vertsU57, wit := P (1704) (-272) }

/-- Las 77 fichas del layout H14 como `Tile`. -/
def tilesH14 : List Tile := [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, u57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76]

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

-- 77 valores propios: 76 citados de P1_Interiores, 1 nuevo

theorem winding_t0 : winding2Z12 t0.wit t0.verts = 1 := HatP1I.winding_t0
theorem winding_t1 : winding2Z12 t1.wit t1.verts = 1 := HatP1I.winding_t1
theorem winding_t2 : winding2Z12 t2.wit t2.verts = 1 := HatP1I.winding_t2
theorem winding_t3 : winding2Z12 t3.wit t3.verts = -1 := HatP1I.winding_t3
theorem winding_t4 : winding2Z12 t4.wit t4.verts = 1 := HatP1I.winding_t4
theorem winding_t5 : winding2Z12 t5.wit t5.verts = 1 := HatP1I.winding_t5
theorem winding_t6 : winding2Z12 t6.wit t6.verts = 1 := HatP1I.winding_t6
theorem winding_t7 : winding2Z12 t7.wit t7.verts = 1 := HatP1I.winding_t7
theorem winding_t8 : winding2Z12 t8.wit t8.verts = 1 := HatP1I.winding_t8
theorem winding_t9 : winding2Z12 t9.wit t9.verts = -1 := HatP1I.winding_t9
theorem winding_t10 : winding2Z12 t10.wit t10.verts = 1 := HatP1I.winding_t10
theorem winding_t11 : winding2Z12 t11.wit t11.verts = 1 := HatP1I.winding_t11
theorem winding_t12 : winding2Z12 t12.wit t12.verts = 1 := HatP1I.winding_t12
theorem winding_t13 : winding2Z12 t13.wit t13.verts = 1 := HatP1I.winding_t13
theorem winding_t14 : winding2Z12 t14.wit t14.verts = 1 := HatP1I.winding_t14
theorem winding_t15 : winding2Z12 t15.wit t15.verts = -1 := HatP1I.winding_t15
theorem winding_t16 : winding2Z12 t16.wit t16.verts = 1 := HatP1I.winding_t16
theorem winding_t17 : winding2Z12 t17.wit t17.verts = 1 := HatP1I.winding_t17
theorem winding_t18 : winding2Z12 t18.wit t18.verts = 1 := HatP1I.winding_t18
theorem winding_t19 : winding2Z12 t19.wit t19.verts = 1 := HatP1I.winding_t19
theorem winding_t20 : winding2Z12 t20.wit t20.verts = 1 := HatP1I.winding_t20
theorem winding_t21 : winding2Z12 t21.wit t21.verts = 1 := HatP1I.winding_t21
theorem winding_t22 : winding2Z12 t22.wit t22.verts = 1 := HatP1I.winding_t22
theorem winding_t23 : winding2Z12 t23.wit t23.verts = 1 := HatP1I.winding_t23
theorem winding_t24 : winding2Z12 t24.wit t24.verts = 1 := HatP1I.winding_t24
theorem winding_t25 : winding2Z12 t25.wit t25.verts = 1 := HatP1I.winding_t25
theorem winding_t26 : winding2Z12 t26.wit t26.verts = 1 := HatP1I.winding_t26
theorem winding_t27 : winding2Z12 t27.wit t27.verts = -1 := HatP1I.winding_t27
theorem winding_t28 : winding2Z12 t28.wit t28.verts = 1 := HatP1I.winding_t28
theorem winding_t29 : winding2Z12 t29.wit t29.verts = 1 := HatP1I.winding_t29
theorem winding_t30 : winding2Z12 t30.wit t30.verts = 1 := HatP1I.winding_t30
theorem winding_t31 : winding2Z12 t31.wit t31.verts = 1 := HatP1I.winding_t31
theorem winding_t32 : winding2Z12 t32.wit t32.verts = 1 := HatP1I.winding_t32
theorem winding_t33 : winding2Z12 t33.wit t33.verts = -1 := HatP1I.winding_t33
theorem winding_t34 : winding2Z12 t34.wit t34.verts = 1 := HatP1I.winding_t34
theorem winding_t35 : winding2Z12 t35.wit t35.verts = 1 := HatP1I.winding_t35
theorem winding_t36 : winding2Z12 t36.wit t36.verts = 1 := HatP1I.winding_t36
theorem winding_t37 : winding2Z12 t37.wit t37.verts = 1 := HatP1I.winding_t37
theorem winding_t38 : winding2Z12 t38.wit t38.verts = 1 := HatP1I.winding_t38
theorem winding_t39 : winding2Z12 t39.wit t39.verts = -1 := HatP1I.winding_t39
theorem winding_t40 : winding2Z12 t40.wit t40.verts = 1 := HatP1I.winding_t40
theorem winding_t41 : winding2Z12 t41.wit t41.verts = 1 := HatP1I.winding_t41
theorem winding_t42 : winding2Z12 t42.wit t42.verts = 1 := HatP1I.winding_t42
theorem winding_t43 : winding2Z12 t43.wit t43.verts = 1 := HatP1I.winding_t43
theorem winding_t44 : winding2Z12 t44.wit t44.verts = 1 := HatP1I.winding_t44
theorem winding_t45 : winding2Z12 t45.wit t45.verts = 1 := HatP1I.winding_t45
theorem winding_t46 : winding2Z12 t46.wit t46.verts = 1 := HatP1I.winding_t46
theorem winding_t47 : winding2Z12 t47.wit t47.verts = -1 := HatP1I.winding_t47
theorem winding_t48 : winding2Z12 t48.wit t48.verts = 1 := HatP1I.winding_t48
theorem winding_t49 : winding2Z12 t49.wit t49.verts = 1 := HatP1I.winding_t49
theorem winding_t50 : winding2Z12 t50.wit t50.verts = 1 := HatP1I.winding_t50
theorem winding_t51 : winding2Z12 t51.wit t51.verts = 1 := HatP1I.winding_t51
theorem winding_t52 : winding2Z12 t52.wit t52.verts = 1 := HatP1I.winding_t52
theorem winding_t53 : winding2Z12 t53.wit t53.verts = -1 := HatP1I.winding_t53
theorem winding_t54 : winding2Z12 t54.wit t54.verts = 1 := HatP1I.winding_t54
theorem winding_t55 : winding2Z12 t55.wit t55.verts = 1 := HatP1I.winding_t55
theorem winding_t56 : winding2Z12 t56.wit t56.verts = 1 := HatP1I.winding_t56
theorem winding_u57 : winding2Z12 u57.wit u57.verts = -1 := by decide
theorem winding_t58 : winding2Z12 t58.wit t58.verts = 1 := HatP1I.winding_t58
theorem winding_t59 : winding2Z12 t59.wit t59.verts = -1 := HatP1I.winding_t59
theorem winding_t60 : winding2Z12 t60.wit t60.verts = 1 := HatP1I.winding_t60
theorem winding_t61 : winding2Z12 t61.wit t61.verts = 1 := HatP1I.winding_t61
theorem winding_t62 : winding2Z12 t62.wit t62.verts = 1 := HatP1I.winding_t62
theorem winding_t63 : winding2Z12 t63.wit t63.verts = 1 := HatP1I.winding_t63
theorem winding_t64 : winding2Z12 t64.wit t64.verts = 1 := HatP1I.winding_t64
theorem winding_t65 : winding2Z12 t65.wit t65.verts = 1 := HatP1I.winding_t65
theorem winding_t66 : winding2Z12 t66.wit t66.verts = 1 := HatP1I.winding_t66
theorem winding_t67 : winding2Z12 t67.wit t67.verts = -1 := HatP1I.winding_t67
theorem winding_t68 : winding2Z12 t68.wit t68.verts = 1 := HatP1I.winding_t68
theorem winding_t69 : winding2Z12 t69.wit t69.verts = 1 := HatP1I.winding_t69
theorem winding_t70 : winding2Z12 t70.wit t70.verts = 1 := HatP1I.winding_t70
theorem winding_t71 : winding2Z12 t71.wit t71.verts = 1 := HatP1I.winding_t71
theorem winding_t72 : winding2Z12 t72.wit t72.verts = 1 := HatP1I.winding_t72
theorem winding_t73 : winding2Z12 t73.wit t73.verts = 1 := HatP1I.winding_t73
theorem winding_t74 : winding2Z12 t74.wit t74.verts = 1 := HatP1I.winding_t74
theorem winding_t75 : winding2Z12 t75.wit t75.verts = 1 := HatP1I.winding_t75
theorem winding_t76 : winding2Z12 t76.wit t76.verts = 1 := HatP1I.winding_t76

/-- Las 77 filas propias. -/
theorem selfRow_all : tilesH14.all selfRow = true := by
  simp [tilesH14, selfRow, winding_t0, winding_t1, winding_t2, winding_t3, winding_t4, winding_t5, winding_t6, winding_t7, winding_t8, winding_t9, winding_t10, winding_t11, winding_t12, winding_t13, winding_t14, winding_t15, winding_t16, winding_t17, winding_t18, winding_t19, winding_t20, winding_t21, winding_t22, winding_t23, winding_t24, winding_t25, winding_t26, winding_t27, winding_t28, winding_t29, winding_t30, winding_t31, winding_t32, winding_t33, winding_t34, winding_t35, winding_t36, winding_t37, winding_t38, winding_t39, winding_t40, winding_t41, winding_t42, winding_t43, winding_t44, winding_t45, winding_t46, winding_t47, winding_t48, winding_t49, winding_t50, winding_t51, winding_t52, winding_t53, winding_t54, winding_t55, winding_t56, winding_u57, winding_t58, winding_t59, winding_t60, winding_t61, winding_t62, winding_t63, winding_t64, winding_t65, winding_t66, winding_t67, winding_t68, winding_t69, winding_t70, winding_t71, winding_t72, winding_t73, winding_t74, winding_t75, winding_t76]

/-- **Enrollamiento propio**: `+1` o `-1` para cada ficha. -/
theorem winding_self_H14 :
    ∀ t ∈ tilesH14, winding2Z12 t.wit t.verts = 1 ∨ winding2Z12 t.wit t.verts = -1 := by
  intro t ht
  have h : selfRow t = true := (List.all_eq_true.mp selfRow_all) t ht
  simpa [selfRow, Bool.or_eq_true, beq_iff_eq] using h

-- 77 filas ajenas: el testigo de cada ficha no enrolle a las otras 76

theorem disjRow_t0 : disjRow t0 = true := by decide
theorem disjRow_t1 : disjRow t1 = true := by decide
theorem disjRow_t2 : disjRow t2 = true := by decide
theorem disjRow_t3 : disjRow t3 = true := by decide
theorem disjRow_t4 : disjRow t4 = true := by decide
theorem disjRow_t5 : disjRow t5 = true := by decide
theorem disjRow_t6 : disjRow t6 = true := by decide
theorem disjRow_t7 : disjRow t7 = true := by decide
theorem disjRow_t8 : disjRow t8 = true := by decide
theorem disjRow_t9 : disjRow t9 = true := by decide
theorem disjRow_t10 : disjRow t10 = true := by decide
theorem disjRow_t11 : disjRow t11 = true := by decide
theorem disjRow_t12 : disjRow t12 = true := by decide
theorem disjRow_t13 : disjRow t13 = true := by decide
theorem disjRow_t14 : disjRow t14 = true := by decide
theorem disjRow_t15 : disjRow t15 = true := by decide
theorem disjRow_t16 : disjRow t16 = true := by decide
theorem disjRow_t17 : disjRow t17 = true := by decide
theorem disjRow_t18 : disjRow t18 = true := by decide
theorem disjRow_t19 : disjRow t19 = true := by decide
theorem disjRow_t20 : disjRow t20 = true := by decide
theorem disjRow_t21 : disjRow t21 = true := by decide
theorem disjRow_t22 : disjRow t22 = true := by decide
theorem disjRow_t23 : disjRow t23 = true := by decide
theorem disjRow_t24 : disjRow t24 = true := by decide
theorem disjRow_t25 : disjRow t25 = true := by decide
theorem disjRow_t26 : disjRow t26 = true := by decide
theorem disjRow_t27 : disjRow t27 = true := by decide
theorem disjRow_t28 : disjRow t28 = true := by decide
theorem disjRow_t29 : disjRow t29 = true := by decide
theorem disjRow_t30 : disjRow t30 = true := by decide
theorem disjRow_t31 : disjRow t31 = true := by decide
theorem disjRow_t32 : disjRow t32 = true := by decide
theorem disjRow_t33 : disjRow t33 = true := by decide
theorem disjRow_t34 : disjRow t34 = true := by decide
theorem disjRow_t35 : disjRow t35 = true := by decide
theorem disjRow_t36 : disjRow t36 = true := by decide
theorem disjRow_t37 : disjRow t37 = true := by decide
theorem disjRow_t38 : disjRow t38 = true := by decide
theorem disjRow_t39 : disjRow t39 = true := by decide
theorem disjRow_t40 : disjRow t40 = true := by decide
theorem disjRow_t41 : disjRow t41 = true := by decide
theorem disjRow_t42 : disjRow t42 = true := by decide
theorem disjRow_t43 : disjRow t43 = true := by decide
theorem disjRow_t44 : disjRow t44 = true := by decide
theorem disjRow_t45 : disjRow t45 = true := by decide
theorem disjRow_t46 : disjRow t46 = true := by decide
theorem disjRow_t47 : disjRow t47 = true := by decide
theorem disjRow_t48 : disjRow t48 = true := by decide
theorem disjRow_t49 : disjRow t49 = true := by decide
theorem disjRow_t50 : disjRow t50 = true := by decide
theorem disjRow_t51 : disjRow t51 = true := by decide
theorem disjRow_t52 : disjRow t52 = true := by decide
theorem disjRow_t53 : disjRow t53 = true := by decide
theorem disjRow_t54 : disjRow t54 = true := by decide
theorem disjRow_t55 : disjRow t55 = true := by decide
theorem disjRow_t56 : disjRow t56 = true := by decide
theorem disjRow_u57 : disjRow u57 = true := by decide
theorem disjRow_t58 : disjRow t58 = true := by decide
theorem disjRow_t59 : disjRow t59 = true := by decide
theorem disjRow_t60 : disjRow t60 = true := by decide
theorem disjRow_t61 : disjRow t61 = true := by decide
theorem disjRow_t62 : disjRow t62 = true := by decide
theorem disjRow_t63 : disjRow t63 = true := by decide
theorem disjRow_t64 : disjRow t64 = true := by decide
theorem disjRow_t65 : disjRow t65 = true := by decide
theorem disjRow_t66 : disjRow t66 = true := by decide
theorem disjRow_t67 : disjRow t67 = true := by decide
theorem disjRow_t68 : disjRow t68 = true := by decide
theorem disjRow_t69 : disjRow t69 = true := by decide
theorem disjRow_t70 : disjRow t70 = true := by decide
theorem disjRow_t71 : disjRow t71 = true := by decide
theorem disjRow_t72 : disjRow t72 = true := by decide
theorem disjRow_t73 : disjRow t73 = true := by decide
theorem disjRow_t74 : disjRow t74 = true := by decide
theorem disjRow_t75 : disjRow t75 = true := by decide
theorem disjRow_t76 : disjRow t76 = true := by decide

theorem disjRow_all : tilesH14.all disjRow = true := by
  simp [tilesH14, disjRow_t0, disjRow_t1, disjRow_t2, disjRow_t3, disjRow_t4, disjRow_t5, disjRow_t6, disjRow_t7, disjRow_t8, disjRow_t9, disjRow_t10, disjRow_t11, disjRow_t12, disjRow_t13, disjRow_t14, disjRow_t15, disjRow_t16, disjRow_t17, disjRow_t18, disjRow_t19, disjRow_t20, disjRow_t21, disjRow_t22, disjRow_t23, disjRow_t24, disjRow_t25, disjRow_t26, disjRow_t27, disjRow_t28, disjRow_t29, disjRow_t30, disjRow_t31, disjRow_t32, disjRow_t33, disjRow_t34, disjRow_t35, disjRow_t36, disjRow_t37, disjRow_t38, disjRow_t39, disjRow_t40, disjRow_t41, disjRow_t42, disjRow_t43, disjRow_t44, disjRow_t45, disjRow_t46, disjRow_t47, disjRow_t48, disjRow_t49, disjRow_t50, disjRow_t51, disjRow_t52, disjRow_t53, disjRow_t54, disjRow_t55, disjRow_t56, disjRow_u57, disjRow_t58, disjRow_t59, disjRow_t60, disjRow_t61, disjRow_t62, disjRow_t63, disjRow_t64, disjRow_t65, disjRow_t66, disjRow_t67, disjRow_t68, disjRow_t69, disjRow_t70, disjRow_t71, disjRow_t72, disjRow_t73, disjRow_t74, disjRow_t75, disjRow_t76]

/-- **Enrollamiento ajeno nulo**: las 5 852 parejas ordenadas. -/
theorem winding_disjoint_H14 :
    ∀ t ∈ tilesH14, ∀ s ∈ tilesH14, t ≠ s → winding2Z12 t.wit s.verts = 0 := by
  intro t ht s hs hne
  have h1 : disjRow t = true := (List.all_eq_true.mp disjRow_all) t ht
  have h2 : ((s == t) || (winding2Z12 t.wit s.verts == 0)) = true :=
    (List.all_eq_true.mp h1) s hs
  rcases (Bool.or_eq_true _ _).mp h2 with hst | h0
  · exact absurd (beq_iff_eq.mp hst).symm hne
  · exact beq_iff_eq.mp h0

theorem paresOrdenados_eq : paresOrdenados = 5852 := by decide

-- 5 700 parejas sin la ficha 57: alias de P1_Exacto

theorem exacto_0_1 : pairOK_exacto t0 t1 = true :=
  HatP1.exacto_0_1
theorem exacto_0_2 : pairOK_exacto t0 t2 = true :=
  HatP1.exacto_0_2
theorem exacto_0_3 : pairOK_exacto t0 t3 = true :=
  HatP1.exacto_0_3
theorem exacto_0_4 : pairOK_exacto t0 t4 = true :=
  HatP1.exacto_0_4
theorem exacto_0_5 : pairOK_exacto t0 t5 = true :=
  HatP1.exacto_0_5
theorem exacto_0_6 : pairOK_exacto t0 t6 = true :=
  HatP1.exacto_0_6
theorem exacto_0_7 : pairOK_exacto t0 t7 = true :=
  HatP1.exacto_0_7
theorem exacto_0_8 : pairOK_exacto t0 t8 = true :=
  HatP1.exacto_0_8
theorem exacto_0_9 : pairOK_exacto t0 t9 = true :=
  HatP1.exacto_0_9
theorem exacto_0_10 : pairOK_exacto t0 t10 = true :=
  HatP1.exacto_0_10
theorem exacto_0_11 : pairOK_exacto t0 t11 = true :=
  HatP1.exacto_0_11
theorem exacto_0_12 : pairOK_exacto t0 t12 = true :=
  HatP1.exacto_0_12
theorem exacto_0_13 : pairOK_exacto t0 t13 = true :=
  HatP1.exacto_0_13
theorem exacto_0_14 : pairOK_exacto t0 t14 = true :=
  HatP1.exacto_0_14
theorem exacto_0_15 : pairOK_exacto t0 t15 = true :=
  HatP1.exacto_0_15
theorem exacto_0_16 : pairOK_exacto t0 t16 = true :=
  HatP1.exacto_0_16
theorem exacto_0_17 : pairOK_exacto t0 t17 = true :=
  HatP1.exacto_0_17
theorem exacto_0_18 : pairOK_exacto t0 t18 = true :=
  HatP1.exacto_0_18
theorem exacto_0_19 : pairOK_exacto t0 t19 = true :=
  HatP1.exacto_0_19
theorem exacto_0_20 : pairOK_exacto t0 t20 = true :=
  HatP1.exacto_0_20
theorem exacto_0_21 : pairOK_exacto t0 t21 = true :=
  HatP1.exacto_0_21
theorem exacto_0_22 : pairOK_exacto t0 t22 = true :=
  HatP1.exacto_0_22
theorem exacto_0_23 : pairOK_exacto t0 t23 = true :=
  HatP1.exacto_0_23
theorem exacto_0_24 : pairOK_exacto t0 t24 = true :=
  HatP1.exacto_0_24
theorem exacto_0_25 : pairOK_exacto t0 t25 = true :=
  HatP1.exacto_0_25
theorem exacto_0_26 : pairOK_exacto t0 t26 = true :=
  HatP1.exacto_0_26
theorem exacto_0_27 : pairOK_exacto t0 t27 = true :=
  HatP1.exacto_0_27
theorem exacto_0_28 : pairOK_exacto t0 t28 = true :=
  HatP1.exacto_0_28
theorem exacto_0_29 : pairOK_exacto t0 t29 = true :=
  HatP1.exacto_0_29
theorem exacto_0_30 : pairOK_exacto t0 t30 = true :=
  HatP1.exacto_0_30
theorem exacto_0_31 : pairOK_exacto t0 t31 = true :=
  HatP1.exacto_0_31
theorem exacto_0_32 : pairOK_exacto t0 t32 = true :=
  HatP1.exacto_0_32
theorem exacto_0_33 : pairOK_exacto t0 t33 = true :=
  HatP1.exacto_0_33
theorem exacto_0_34 : pairOK_exacto t0 t34 = true :=
  HatP1.exacto_0_34
theorem exacto_0_35 : pairOK_exacto t0 t35 = true :=
  HatP1.exacto_0_35
theorem exacto_0_36 : pairOK_exacto t0 t36 = true :=
  HatP1.exacto_0_36
theorem exacto_0_37 : pairOK_exacto t0 t37 = true :=
  HatP1.exacto_0_37
theorem exacto_0_38 : pairOK_exacto t0 t38 = true :=
  HatP1.exacto_0_38
theorem exacto_0_39 : pairOK_exacto t0 t39 = true :=
  HatP1.exacto_0_39
theorem exacto_0_40 : pairOK_exacto t0 t40 = true :=
  HatP1.exacto_0_40
theorem exacto_0_41 : pairOK_exacto t0 t41 = true :=
  HatP1.exacto_0_41
theorem exacto_0_42 : pairOK_exacto t0 t42 = true :=
  HatP1.exacto_0_42
theorem exacto_0_43 : pairOK_exacto t0 t43 = true :=
  HatP1.exacto_0_43
theorem exacto_0_44 : pairOK_exacto t0 t44 = true :=
  HatP1.exacto_0_44
theorem exacto_0_45 : pairOK_exacto t0 t45 = true :=
  HatP1.exacto_0_45
theorem exacto_0_46 : pairOK_exacto t0 t46 = true :=
  HatP1.exacto_0_46
theorem exacto_0_47 : pairOK_exacto t0 t47 = true :=
  HatP1.exacto_0_47
theorem exacto_0_48 : pairOK_exacto t0 t48 = true :=
  HatP1.exacto_0_48
theorem exacto_0_49 : pairOK_exacto t0 t49 = true :=
  HatP1.exacto_0_49
theorem exacto_0_50 : pairOK_exacto t0 t50 = true :=
  HatP1.exacto_0_50
theorem exacto_0_51 : pairOK_exacto t0 t51 = true :=
  HatP1.exacto_0_51
theorem exacto_0_52 : pairOK_exacto t0 t52 = true :=
  HatP1.exacto_0_52
theorem exacto_0_53 : pairOK_exacto t0 t53 = true :=
  HatP1.exacto_0_53
theorem exacto_0_54 : pairOK_exacto t0 t54 = true :=
  HatP1.exacto_0_54
theorem exacto_0_55 : pairOK_exacto t0 t55 = true :=
  HatP1.exacto_0_55
theorem exacto_0_56 : pairOK_exacto t0 t56 = true :=
  HatP1.exacto_0_56
theorem exacto_0_58 : pairOK_exacto t0 t58 = true :=
  HatP1.exacto_0_58
theorem exacto_0_59 : pairOK_exacto t0 t59 = true :=
  HatP1.exacto_0_59
theorem exacto_0_60 : pairOK_exacto t0 t60 = true :=
  HatP1.exacto_0_60
theorem exacto_0_61 : pairOK_exacto t0 t61 = true :=
  HatP1.exacto_0_61
theorem exacto_0_62 : pairOK_exacto t0 t62 = true :=
  HatP1.exacto_0_62
theorem exacto_0_63 : pairOK_exacto t0 t63 = true :=
  HatP1.exacto_0_63
theorem exacto_0_64 : pairOK_exacto t0 t64 = true :=
  HatP1.exacto_0_64
theorem exacto_0_65 : pairOK_exacto t0 t65 = true :=
  HatP1.exacto_0_65
theorem exacto_0_66 : pairOK_exacto t0 t66 = true :=
  HatP1.exacto_0_66
theorem exacto_0_67 : pairOK_exacto t0 t67 = true :=
  HatP1.exacto_0_67
theorem exacto_0_68 : pairOK_exacto t0 t68 = true :=
  HatP1.exacto_0_68
theorem exacto_0_69 : pairOK_exacto t0 t69 = true :=
  HatP1.exacto_0_69
theorem exacto_0_70 : pairOK_exacto t0 t70 = true :=
  HatP1.exacto_0_70
theorem exacto_0_71 : pairOK_exacto t0 t71 = true :=
  HatP1.exacto_0_71
theorem exacto_0_72 : pairOK_exacto t0 t72 = true :=
  HatP1.exacto_0_72
theorem exacto_0_73 : pairOK_exacto t0 t73 = true :=
  HatP1.exacto_0_73
theorem exacto_0_74 : pairOK_exacto t0 t74 = true :=
  HatP1.exacto_0_74
theorem exacto_0_75 : pairOK_exacto t0 t75 = true :=
  HatP1.exacto_0_75
theorem exacto_0_76 : pairOK_exacto t0 t76 = true :=
  HatP1.exacto_0_76
theorem exacto_1_0 : pairOK_exacto t1 t0 = true :=
  HatP1.exacto_1_0
theorem exacto_1_2 : pairOK_exacto t1 t2 = true :=
  HatP1.exacto_1_2
theorem exacto_1_3 : pairOK_exacto t1 t3 = true :=
  HatP1.exacto_1_3
theorem exacto_1_4 : pairOK_exacto t1 t4 = true :=
  HatP1.exacto_1_4
theorem exacto_1_5 : pairOK_exacto t1 t5 = true :=
  HatP1.exacto_1_5
theorem exacto_1_6 : pairOK_exacto t1 t6 = true :=
  HatP1.exacto_1_6
theorem exacto_1_7 : pairOK_exacto t1 t7 = true :=
  HatP1.exacto_1_7
theorem exacto_1_8 : pairOK_exacto t1 t8 = true :=
  HatP1.exacto_1_8
theorem exacto_1_9 : pairOK_exacto t1 t9 = true :=
  HatP1.exacto_1_9
theorem exacto_1_10 : pairOK_exacto t1 t10 = true :=
  HatP1.exacto_1_10
theorem exacto_1_11 : pairOK_exacto t1 t11 = true :=
  HatP1.exacto_1_11
theorem exacto_1_12 : pairOK_exacto t1 t12 = true :=
  HatP1.exacto_1_12
theorem exacto_1_13 : pairOK_exacto t1 t13 = true :=
  HatP1.exacto_1_13
theorem exacto_1_14 : pairOK_exacto t1 t14 = true :=
  HatP1.exacto_1_14
theorem exacto_1_15 : pairOK_exacto t1 t15 = true :=
  HatP1.exacto_1_15
theorem exacto_1_16 : pairOK_exacto t1 t16 = true :=
  HatP1.exacto_1_16
theorem exacto_1_17 : pairOK_exacto t1 t17 = true :=
  HatP1.exacto_1_17
theorem exacto_1_18 : pairOK_exacto t1 t18 = true :=
  HatP1.exacto_1_18
theorem exacto_1_19 : pairOK_exacto t1 t19 = true :=
  HatP1.exacto_1_19
theorem exacto_1_20 : pairOK_exacto t1 t20 = true :=
  HatP1.exacto_1_20
theorem exacto_1_21 : pairOK_exacto t1 t21 = true :=
  HatP1.exacto_1_21
theorem exacto_1_22 : pairOK_exacto t1 t22 = true :=
  HatP1.exacto_1_22
theorem exacto_1_23 : pairOK_exacto t1 t23 = true :=
  HatP1.exacto_1_23
theorem exacto_1_24 : pairOK_exacto t1 t24 = true :=
  HatP1.exacto_1_24
theorem exacto_1_25 : pairOK_exacto t1 t25 = true :=
  HatP1.exacto_1_25
theorem exacto_1_26 : pairOK_exacto t1 t26 = true :=
  HatP1.exacto_1_26
theorem exacto_1_27 : pairOK_exacto t1 t27 = true :=
  HatP1.exacto_1_27
theorem exacto_1_28 : pairOK_exacto t1 t28 = true :=
  HatP1.exacto_1_28
theorem exacto_1_29 : pairOK_exacto t1 t29 = true :=
  HatP1.exacto_1_29
theorem exacto_1_30 : pairOK_exacto t1 t30 = true :=
  HatP1.exacto_1_30
theorem exacto_1_31 : pairOK_exacto t1 t31 = true :=
  HatP1.exacto_1_31
theorem exacto_1_32 : pairOK_exacto t1 t32 = true :=
  HatP1.exacto_1_32
theorem exacto_1_33 : pairOK_exacto t1 t33 = true :=
  HatP1.exacto_1_33
theorem exacto_1_34 : pairOK_exacto t1 t34 = true :=
  HatP1.exacto_1_34
theorem exacto_1_35 : pairOK_exacto t1 t35 = true :=
  HatP1.exacto_1_35
theorem exacto_1_36 : pairOK_exacto t1 t36 = true :=
  HatP1.exacto_1_36
theorem exacto_1_37 : pairOK_exacto t1 t37 = true :=
  HatP1.exacto_1_37
theorem exacto_1_38 : pairOK_exacto t1 t38 = true :=
  HatP1.exacto_1_38
theorem exacto_1_39 : pairOK_exacto t1 t39 = true :=
  HatP1.exacto_1_39
theorem exacto_1_40 : pairOK_exacto t1 t40 = true :=
  HatP1.exacto_1_40
theorem exacto_1_41 : pairOK_exacto t1 t41 = true :=
  HatP1.exacto_1_41
theorem exacto_1_42 : pairOK_exacto t1 t42 = true :=
  HatP1.exacto_1_42
theorem exacto_1_43 : pairOK_exacto t1 t43 = true :=
  HatP1.exacto_1_43
theorem exacto_1_44 : pairOK_exacto t1 t44 = true :=
  HatP1.exacto_1_44
theorem exacto_1_45 : pairOK_exacto t1 t45 = true :=
  HatP1.exacto_1_45
theorem exacto_1_46 : pairOK_exacto t1 t46 = true :=
  HatP1.exacto_1_46
theorem exacto_1_47 : pairOK_exacto t1 t47 = true :=
  HatP1.exacto_1_47
theorem exacto_1_48 : pairOK_exacto t1 t48 = true :=
  HatP1.exacto_1_48
theorem exacto_1_49 : pairOK_exacto t1 t49 = true :=
  HatP1.exacto_1_49
theorem exacto_1_50 : pairOK_exacto t1 t50 = true :=
  HatP1.exacto_1_50
theorem exacto_1_51 : pairOK_exacto t1 t51 = true :=
  HatP1.exacto_1_51
theorem exacto_1_52 : pairOK_exacto t1 t52 = true :=
  HatP1.exacto_1_52
theorem exacto_1_53 : pairOK_exacto t1 t53 = true :=
  HatP1.exacto_1_53
theorem exacto_1_54 : pairOK_exacto t1 t54 = true :=
  HatP1.exacto_1_54
theorem exacto_1_55 : pairOK_exacto t1 t55 = true :=
  HatP1.exacto_1_55
theorem exacto_1_56 : pairOK_exacto t1 t56 = true :=
  HatP1.exacto_1_56
theorem exacto_1_58 : pairOK_exacto t1 t58 = true :=
  HatP1.exacto_1_58
theorem exacto_1_59 : pairOK_exacto t1 t59 = true :=
  HatP1.exacto_1_59
theorem exacto_1_60 : pairOK_exacto t1 t60 = true :=
  HatP1.exacto_1_60
theorem exacto_1_61 : pairOK_exacto t1 t61 = true :=
  HatP1.exacto_1_61
theorem exacto_1_62 : pairOK_exacto t1 t62 = true :=
  HatP1.exacto_1_62
theorem exacto_1_63 : pairOK_exacto t1 t63 = true :=
  HatP1.exacto_1_63
theorem exacto_1_64 : pairOK_exacto t1 t64 = true :=
  HatP1.exacto_1_64
theorem exacto_1_65 : pairOK_exacto t1 t65 = true :=
  HatP1.exacto_1_65
theorem exacto_1_66 : pairOK_exacto t1 t66 = true :=
  HatP1.exacto_1_66
theorem exacto_1_67 : pairOK_exacto t1 t67 = true :=
  HatP1.exacto_1_67
theorem exacto_1_68 : pairOK_exacto t1 t68 = true :=
  HatP1.exacto_1_68
theorem exacto_1_69 : pairOK_exacto t1 t69 = true :=
  HatP1.exacto_1_69
theorem exacto_1_70 : pairOK_exacto t1 t70 = true :=
  HatP1.exacto_1_70
theorem exacto_1_71 : pairOK_exacto t1 t71 = true :=
  HatP1.exacto_1_71
theorem exacto_1_72 : pairOK_exacto t1 t72 = true :=
  HatP1.exacto_1_72
theorem exacto_1_73 : pairOK_exacto t1 t73 = true :=
  HatP1.exacto_1_73
theorem exacto_1_74 : pairOK_exacto t1 t74 = true :=
  HatP1.exacto_1_74
theorem exacto_1_75 : pairOK_exacto t1 t75 = true :=
  HatP1.exacto_1_75
theorem exacto_1_76 : pairOK_exacto t1 t76 = true :=
  HatP1.exacto_1_76
theorem exacto_2_0 : pairOK_exacto t2 t0 = true :=
  HatP1.exacto_2_0
theorem exacto_2_1 : pairOK_exacto t2 t1 = true :=
  HatP1.exacto_2_1
theorem exacto_2_3 : pairOK_exacto t2 t3 = true :=
  HatP1.exacto_2_3
theorem exacto_2_4 : pairOK_exacto t2 t4 = true :=
  HatP1.exacto_2_4
theorem exacto_2_5 : pairOK_exacto t2 t5 = true :=
  HatP1.exacto_2_5
theorem exacto_2_6 : pairOK_exacto t2 t6 = true :=
  HatP1.exacto_2_6
theorem exacto_2_7 : pairOK_exacto t2 t7 = true :=
  HatP1.exacto_2_7
theorem exacto_2_8 : pairOK_exacto t2 t8 = true :=
  HatP1.exacto_2_8
theorem exacto_2_9 : pairOK_exacto t2 t9 = true :=
  HatP1.exacto_2_9
theorem exacto_2_10 : pairOK_exacto t2 t10 = true :=
  HatP1.exacto_2_10
theorem exacto_2_11 : pairOK_exacto t2 t11 = true :=
  HatP1.exacto_2_11
theorem exacto_2_12 : pairOK_exacto t2 t12 = true :=
  HatP1.exacto_2_12
theorem exacto_2_13 : pairOK_exacto t2 t13 = true :=
  HatP1.exacto_2_13
theorem exacto_2_14 : pairOK_exacto t2 t14 = true :=
  HatP1.exacto_2_14
theorem exacto_2_15 : pairOK_exacto t2 t15 = true :=
  HatP1.exacto_2_15
theorem exacto_2_16 : pairOK_exacto t2 t16 = true :=
  HatP1.exacto_2_16
theorem exacto_2_17 : pairOK_exacto t2 t17 = true :=
  HatP1.exacto_2_17
theorem exacto_2_18 : pairOK_exacto t2 t18 = true :=
  HatP1.exacto_2_18
theorem exacto_2_19 : pairOK_exacto t2 t19 = true :=
  HatP1.exacto_2_19
theorem exacto_2_20 : pairOK_exacto t2 t20 = true :=
  HatP1.exacto_2_20
theorem exacto_2_21 : pairOK_exacto t2 t21 = true :=
  HatP1.exacto_2_21
theorem exacto_2_22 : pairOK_exacto t2 t22 = true :=
  HatP1.exacto_2_22
theorem exacto_2_23 : pairOK_exacto t2 t23 = true :=
  HatP1.exacto_2_23
theorem exacto_2_24 : pairOK_exacto t2 t24 = true :=
  HatP1.exacto_2_24
theorem exacto_2_25 : pairOK_exacto t2 t25 = true :=
  HatP1.exacto_2_25
theorem exacto_2_26 : pairOK_exacto t2 t26 = true :=
  HatP1.exacto_2_26
theorem exacto_2_27 : pairOK_exacto t2 t27 = true :=
  HatP1.exacto_2_27
theorem exacto_2_28 : pairOK_exacto t2 t28 = true :=
  HatP1.exacto_2_28
theorem exacto_2_29 : pairOK_exacto t2 t29 = true :=
  HatP1.exacto_2_29
theorem exacto_2_30 : pairOK_exacto t2 t30 = true :=
  HatP1.exacto_2_30
theorem exacto_2_31 : pairOK_exacto t2 t31 = true :=
  HatP1.exacto_2_31
theorem exacto_2_32 : pairOK_exacto t2 t32 = true :=
  HatP1.exacto_2_32
theorem exacto_2_33 : pairOK_exacto t2 t33 = true :=
  HatP1.exacto_2_33
theorem exacto_2_34 : pairOK_exacto t2 t34 = true :=
  HatP1.exacto_2_34
theorem exacto_2_35 : pairOK_exacto t2 t35 = true :=
  HatP1.exacto_2_35
theorem exacto_2_36 : pairOK_exacto t2 t36 = true :=
  HatP1.exacto_2_36
theorem exacto_2_37 : pairOK_exacto t2 t37 = true :=
  HatP1.exacto_2_37
theorem exacto_2_38 : pairOK_exacto t2 t38 = true :=
  HatP1.exacto_2_38
theorem exacto_2_39 : pairOK_exacto t2 t39 = true :=
  HatP1.exacto_2_39
theorem exacto_2_40 : pairOK_exacto t2 t40 = true :=
  HatP1.exacto_2_40
theorem exacto_2_41 : pairOK_exacto t2 t41 = true :=
  HatP1.exacto_2_41
theorem exacto_2_42 : pairOK_exacto t2 t42 = true :=
  HatP1.exacto_2_42
theorem exacto_2_43 : pairOK_exacto t2 t43 = true :=
  HatP1.exacto_2_43
theorem exacto_2_44 : pairOK_exacto t2 t44 = true :=
  HatP1.exacto_2_44
theorem exacto_2_45 : pairOK_exacto t2 t45 = true :=
  HatP1.exacto_2_45
theorem exacto_2_46 : pairOK_exacto t2 t46 = true :=
  HatP1.exacto_2_46
theorem exacto_2_47 : pairOK_exacto t2 t47 = true :=
  HatP1.exacto_2_47
theorem exacto_2_48 : pairOK_exacto t2 t48 = true :=
  HatP1.exacto_2_48
theorem exacto_2_49 : pairOK_exacto t2 t49 = true :=
  HatP1.exacto_2_49
theorem exacto_2_50 : pairOK_exacto t2 t50 = true :=
  HatP1.exacto_2_50
theorem exacto_2_51 : pairOK_exacto t2 t51 = true :=
  HatP1.exacto_2_51
theorem exacto_2_52 : pairOK_exacto t2 t52 = true :=
  HatP1.exacto_2_52
theorem exacto_2_53 : pairOK_exacto t2 t53 = true :=
  HatP1.exacto_2_53
theorem exacto_2_54 : pairOK_exacto t2 t54 = true :=
  HatP1.exacto_2_54
theorem exacto_2_55 : pairOK_exacto t2 t55 = true :=
  HatP1.exacto_2_55
theorem exacto_2_56 : pairOK_exacto t2 t56 = true :=
  HatP1.exacto_2_56
theorem exacto_2_58 : pairOK_exacto t2 t58 = true :=
  HatP1.exacto_2_58
theorem exacto_2_59 : pairOK_exacto t2 t59 = true :=
  HatP1.exacto_2_59
theorem exacto_2_60 : pairOK_exacto t2 t60 = true :=
  HatP1.exacto_2_60
theorem exacto_2_61 : pairOK_exacto t2 t61 = true :=
  HatP1.exacto_2_61
theorem exacto_2_62 : pairOK_exacto t2 t62 = true :=
  HatP1.exacto_2_62
theorem exacto_2_63 : pairOK_exacto t2 t63 = true :=
  HatP1.exacto_2_63
theorem exacto_2_64 : pairOK_exacto t2 t64 = true :=
  HatP1.exacto_2_64
theorem exacto_2_65 : pairOK_exacto t2 t65 = true :=
  HatP1.exacto_2_65
theorem exacto_2_66 : pairOK_exacto t2 t66 = true :=
  HatP1.exacto_2_66
theorem exacto_2_67 : pairOK_exacto t2 t67 = true :=
  HatP1.exacto_2_67
theorem exacto_2_68 : pairOK_exacto t2 t68 = true :=
  HatP1.exacto_2_68
theorem exacto_2_69 : pairOK_exacto t2 t69 = true :=
  HatP1.exacto_2_69
theorem exacto_2_70 : pairOK_exacto t2 t70 = true :=
  HatP1.exacto_2_70
theorem exacto_2_71 : pairOK_exacto t2 t71 = true :=
  HatP1.exacto_2_71
theorem exacto_2_72 : pairOK_exacto t2 t72 = true :=
  HatP1.exacto_2_72
theorem exacto_2_73 : pairOK_exacto t2 t73 = true :=
  HatP1.exacto_2_73
theorem exacto_2_74 : pairOK_exacto t2 t74 = true :=
  HatP1.exacto_2_74
theorem exacto_2_75 : pairOK_exacto t2 t75 = true :=
  HatP1.exacto_2_75
theorem exacto_2_76 : pairOK_exacto t2 t76 = true :=
  HatP1.exacto_2_76
theorem exacto_3_0 : pairOK_exacto t3 t0 = true :=
  HatP1.exacto_3_0
theorem exacto_3_1 : pairOK_exacto t3 t1 = true :=
  HatP1.exacto_3_1
theorem exacto_3_2 : pairOK_exacto t3 t2 = true :=
  HatP1.exacto_3_2
theorem exacto_3_4 : pairOK_exacto t3 t4 = true :=
  HatP1.exacto_3_4
theorem exacto_3_5 : pairOK_exacto t3 t5 = true :=
  HatP1.exacto_3_5
theorem exacto_3_6 : pairOK_exacto t3 t6 = true :=
  HatP1.exacto_3_6
theorem exacto_3_7 : pairOK_exacto t3 t7 = true :=
  HatP1.exacto_3_7
theorem exacto_3_8 : pairOK_exacto t3 t8 = true :=
  HatP1.exacto_3_8
theorem exacto_3_9 : pairOK_exacto t3 t9 = true :=
  HatP1.exacto_3_9
theorem exacto_3_10 : pairOK_exacto t3 t10 = true :=
  HatP1.exacto_3_10
theorem exacto_3_11 : pairOK_exacto t3 t11 = true :=
  HatP1.exacto_3_11
theorem exacto_3_12 : pairOK_exacto t3 t12 = true :=
  HatP1.exacto_3_12
theorem exacto_3_13 : pairOK_exacto t3 t13 = true :=
  HatP1.exacto_3_13
theorem exacto_3_14 : pairOK_exacto t3 t14 = true :=
  HatP1.exacto_3_14
theorem exacto_3_15 : pairOK_exacto t3 t15 = true :=
  HatP1.exacto_3_15
theorem exacto_3_16 : pairOK_exacto t3 t16 = true :=
  HatP1.exacto_3_16
theorem exacto_3_17 : pairOK_exacto t3 t17 = true :=
  HatP1.exacto_3_17
theorem exacto_3_18 : pairOK_exacto t3 t18 = true :=
  HatP1.exacto_3_18
theorem exacto_3_19 : pairOK_exacto t3 t19 = true :=
  HatP1.exacto_3_19
theorem exacto_3_20 : pairOK_exacto t3 t20 = true :=
  HatP1.exacto_3_20
theorem exacto_3_21 : pairOK_exacto t3 t21 = true :=
  HatP1.exacto_3_21
theorem exacto_3_22 : pairOK_exacto t3 t22 = true :=
  HatP1.exacto_3_22
theorem exacto_3_23 : pairOK_exacto t3 t23 = true :=
  HatP1.exacto_3_23
theorem exacto_3_24 : pairOK_exacto t3 t24 = true :=
  HatP1.exacto_3_24
theorem exacto_3_25 : pairOK_exacto t3 t25 = true :=
  HatP1.exacto_3_25
theorem exacto_3_26 : pairOK_exacto t3 t26 = true :=
  HatP1.exacto_3_26
theorem exacto_3_27 : pairOK_exacto t3 t27 = true :=
  HatP1.exacto_3_27
theorem exacto_3_28 : pairOK_exacto t3 t28 = true :=
  HatP1.exacto_3_28
theorem exacto_3_29 : pairOK_exacto t3 t29 = true :=
  HatP1.exacto_3_29
theorem exacto_3_30 : pairOK_exacto t3 t30 = true :=
  HatP1.exacto_3_30
theorem exacto_3_31 : pairOK_exacto t3 t31 = true :=
  HatP1.exacto_3_31
theorem exacto_3_32 : pairOK_exacto t3 t32 = true :=
  HatP1.exacto_3_32
theorem exacto_3_33 : pairOK_exacto t3 t33 = true :=
  HatP1.exacto_3_33
theorem exacto_3_34 : pairOK_exacto t3 t34 = true :=
  HatP1.exacto_3_34
theorem exacto_3_35 : pairOK_exacto t3 t35 = true :=
  HatP1.exacto_3_35
theorem exacto_3_36 : pairOK_exacto t3 t36 = true :=
  HatP1.exacto_3_36
theorem exacto_3_37 : pairOK_exacto t3 t37 = true :=
  HatP1.exacto_3_37
theorem exacto_3_38 : pairOK_exacto t3 t38 = true :=
  HatP1.exacto_3_38
theorem exacto_3_39 : pairOK_exacto t3 t39 = true :=
  HatP1.exacto_3_39
theorem exacto_3_40 : pairOK_exacto t3 t40 = true :=
  HatP1.exacto_3_40
theorem exacto_3_41 : pairOK_exacto t3 t41 = true :=
  HatP1.exacto_3_41
theorem exacto_3_42 : pairOK_exacto t3 t42 = true :=
  HatP1.exacto_3_42
theorem exacto_3_43 : pairOK_exacto t3 t43 = true :=
  HatP1.exacto_3_43
theorem exacto_3_44 : pairOK_exacto t3 t44 = true :=
  HatP1.exacto_3_44
theorem exacto_3_45 : pairOK_exacto t3 t45 = true :=
  HatP1.exacto_3_45
theorem exacto_3_46 : pairOK_exacto t3 t46 = true :=
  HatP1.exacto_3_46
theorem exacto_3_47 : pairOK_exacto t3 t47 = true :=
  HatP1.exacto_3_47
theorem exacto_3_48 : pairOK_exacto t3 t48 = true :=
  HatP1.exacto_3_48
theorem exacto_3_49 : pairOK_exacto t3 t49 = true :=
  HatP1.exacto_3_49
theorem exacto_3_50 : pairOK_exacto t3 t50 = true :=
  HatP1.exacto_3_50
theorem exacto_3_51 : pairOK_exacto t3 t51 = true :=
  HatP1.exacto_3_51
theorem exacto_3_52 : pairOK_exacto t3 t52 = true :=
  HatP1.exacto_3_52
theorem exacto_3_53 : pairOK_exacto t3 t53 = true :=
  HatP1.exacto_3_53
theorem exacto_3_54 : pairOK_exacto t3 t54 = true :=
  HatP1.exacto_3_54
theorem exacto_3_55 : pairOK_exacto t3 t55 = true :=
  HatP1.exacto_3_55
theorem exacto_3_56 : pairOK_exacto t3 t56 = true :=
  HatP1.exacto_3_56
theorem exacto_3_58 : pairOK_exacto t3 t58 = true :=
  HatP1.exacto_3_58
theorem exacto_3_59 : pairOK_exacto t3 t59 = true :=
  HatP1.exacto_3_59
theorem exacto_3_60 : pairOK_exacto t3 t60 = true :=
  HatP1.exacto_3_60
theorem exacto_3_61 : pairOK_exacto t3 t61 = true :=
  HatP1.exacto_3_61
theorem exacto_3_62 : pairOK_exacto t3 t62 = true :=
  HatP1.exacto_3_62
theorem exacto_3_63 : pairOK_exacto t3 t63 = true :=
  HatP1.exacto_3_63
theorem exacto_3_64 : pairOK_exacto t3 t64 = true :=
  HatP1.exacto_3_64
theorem exacto_3_65 : pairOK_exacto t3 t65 = true :=
  HatP1.exacto_3_65
theorem exacto_3_66 : pairOK_exacto t3 t66 = true :=
  HatP1.exacto_3_66
theorem exacto_3_67 : pairOK_exacto t3 t67 = true :=
  HatP1.exacto_3_67
theorem exacto_3_68 : pairOK_exacto t3 t68 = true :=
  HatP1.exacto_3_68
theorem exacto_3_69 : pairOK_exacto t3 t69 = true :=
  HatP1.exacto_3_69
theorem exacto_3_70 : pairOK_exacto t3 t70 = true :=
  HatP1.exacto_3_70
theorem exacto_3_71 : pairOK_exacto t3 t71 = true :=
  HatP1.exacto_3_71
theorem exacto_3_72 : pairOK_exacto t3 t72 = true :=
  HatP1.exacto_3_72
theorem exacto_3_73 : pairOK_exacto t3 t73 = true :=
  HatP1.exacto_3_73
theorem exacto_3_74 : pairOK_exacto t3 t74 = true :=
  HatP1.exacto_3_74
theorem exacto_3_75 : pairOK_exacto t3 t75 = true :=
  HatP1.exacto_3_75
theorem exacto_3_76 : pairOK_exacto t3 t76 = true :=
  HatP1.exacto_3_76
theorem exacto_4_0 : pairOK_exacto t4 t0 = true :=
  HatP1.exacto_4_0
theorem exacto_4_1 : pairOK_exacto t4 t1 = true :=
  HatP1.exacto_4_1
theorem exacto_4_2 : pairOK_exacto t4 t2 = true :=
  HatP1.exacto_4_2
theorem exacto_4_3 : pairOK_exacto t4 t3 = true :=
  HatP1.exacto_4_3
theorem exacto_4_5 : pairOK_exacto t4 t5 = true :=
  HatP1.exacto_4_5
theorem exacto_4_6 : pairOK_exacto t4 t6 = true :=
  HatP1.exacto_4_6
theorem exacto_4_7 : pairOK_exacto t4 t7 = true :=
  HatP1.exacto_4_7
theorem exacto_4_8 : pairOK_exacto t4 t8 = true :=
  HatP1.exacto_4_8
theorem exacto_4_9 : pairOK_exacto t4 t9 = true :=
  HatP1.exacto_4_9
theorem exacto_4_10 : pairOK_exacto t4 t10 = true :=
  HatP1.exacto_4_10
theorem exacto_4_11 : pairOK_exacto t4 t11 = true :=
  HatP1.exacto_4_11
theorem exacto_4_12 : pairOK_exacto t4 t12 = true :=
  HatP1.exacto_4_12
theorem exacto_4_13 : pairOK_exacto t4 t13 = true :=
  HatP1.exacto_4_13
theorem exacto_4_14 : pairOK_exacto t4 t14 = true :=
  HatP1.exacto_4_14
theorem exacto_4_15 : pairOK_exacto t4 t15 = true :=
  HatP1.exacto_4_15
theorem exacto_4_16 : pairOK_exacto t4 t16 = true :=
  HatP1.exacto_4_16
theorem exacto_4_17 : pairOK_exacto t4 t17 = true :=
  HatP1.exacto_4_17
theorem exacto_4_18 : pairOK_exacto t4 t18 = true :=
  HatP1.exacto_4_18
theorem exacto_4_19 : pairOK_exacto t4 t19 = true :=
  HatP1.exacto_4_19
theorem exacto_4_20 : pairOK_exacto t4 t20 = true :=
  HatP1.exacto_4_20
theorem exacto_4_21 : pairOK_exacto t4 t21 = true :=
  HatP1.exacto_4_21
theorem exacto_4_22 : pairOK_exacto t4 t22 = true :=
  HatP1.exacto_4_22
theorem exacto_4_23 : pairOK_exacto t4 t23 = true :=
  HatP1.exacto_4_23
theorem exacto_4_24 : pairOK_exacto t4 t24 = true :=
  HatP1.exacto_4_24
theorem exacto_4_25 : pairOK_exacto t4 t25 = true :=
  HatP1.exacto_4_25
theorem exacto_4_26 : pairOK_exacto t4 t26 = true :=
  HatP1.exacto_4_26
theorem exacto_4_27 : pairOK_exacto t4 t27 = true :=
  HatP1.exacto_4_27
theorem exacto_4_28 : pairOK_exacto t4 t28 = true :=
  HatP1.exacto_4_28
theorem exacto_4_29 : pairOK_exacto t4 t29 = true :=
  HatP1.exacto_4_29
theorem exacto_4_30 : pairOK_exacto t4 t30 = true :=
  HatP1.exacto_4_30
theorem exacto_4_31 : pairOK_exacto t4 t31 = true :=
  HatP1.exacto_4_31
theorem exacto_4_32 : pairOK_exacto t4 t32 = true :=
  HatP1.exacto_4_32
theorem exacto_4_33 : pairOK_exacto t4 t33 = true :=
  HatP1.exacto_4_33
theorem exacto_4_34 : pairOK_exacto t4 t34 = true :=
  HatP1.exacto_4_34
theorem exacto_4_35 : pairOK_exacto t4 t35 = true :=
  HatP1.exacto_4_35
theorem exacto_4_36 : pairOK_exacto t4 t36 = true :=
  HatP1.exacto_4_36
theorem exacto_4_37 : pairOK_exacto t4 t37 = true :=
  HatP1.exacto_4_37
theorem exacto_4_38 : pairOK_exacto t4 t38 = true :=
  HatP1.exacto_4_38
theorem exacto_4_39 : pairOK_exacto t4 t39 = true :=
  HatP1.exacto_4_39
theorem exacto_4_40 : pairOK_exacto t4 t40 = true :=
  HatP1.exacto_4_40
theorem exacto_4_41 : pairOK_exacto t4 t41 = true :=
  HatP1.exacto_4_41
theorem exacto_4_42 : pairOK_exacto t4 t42 = true :=
  HatP1.exacto_4_42
theorem exacto_4_43 : pairOK_exacto t4 t43 = true :=
  HatP1.exacto_4_43
theorem exacto_4_44 : pairOK_exacto t4 t44 = true :=
  HatP1.exacto_4_44
theorem exacto_4_45 : pairOK_exacto t4 t45 = true :=
  HatP1.exacto_4_45
theorem exacto_4_46 : pairOK_exacto t4 t46 = true :=
  HatP1.exacto_4_46
theorem exacto_4_47 : pairOK_exacto t4 t47 = true :=
  HatP1.exacto_4_47
theorem exacto_4_48 : pairOK_exacto t4 t48 = true :=
  HatP1.exacto_4_48
theorem exacto_4_49 : pairOK_exacto t4 t49 = true :=
  HatP1.exacto_4_49
theorem exacto_4_50 : pairOK_exacto t4 t50 = true :=
  HatP1.exacto_4_50
theorem exacto_4_51 : pairOK_exacto t4 t51 = true :=
  HatP1.exacto_4_51
theorem exacto_4_52 : pairOK_exacto t4 t52 = true :=
  HatP1.exacto_4_52
theorem exacto_4_53 : pairOK_exacto t4 t53 = true :=
  HatP1.exacto_4_53
theorem exacto_4_54 : pairOK_exacto t4 t54 = true :=
  HatP1.exacto_4_54
theorem exacto_4_55 : pairOK_exacto t4 t55 = true :=
  HatP1.exacto_4_55
theorem exacto_4_56 : pairOK_exacto t4 t56 = true :=
  HatP1.exacto_4_56
theorem exacto_4_58 : pairOK_exacto t4 t58 = true :=
  HatP1.exacto_4_58
theorem exacto_4_59 : pairOK_exacto t4 t59 = true :=
  HatP1.exacto_4_59
theorem exacto_4_60 : pairOK_exacto t4 t60 = true :=
  HatP1.exacto_4_60
theorem exacto_4_61 : pairOK_exacto t4 t61 = true :=
  HatP1.exacto_4_61
theorem exacto_4_62 : pairOK_exacto t4 t62 = true :=
  HatP1.exacto_4_62
theorem exacto_4_63 : pairOK_exacto t4 t63 = true :=
  HatP1.exacto_4_63
theorem exacto_4_64 : pairOK_exacto t4 t64 = true :=
  HatP1.exacto_4_64
theorem exacto_4_65 : pairOK_exacto t4 t65 = true :=
  HatP1.exacto_4_65
theorem exacto_4_66 : pairOK_exacto t4 t66 = true :=
  HatP1.exacto_4_66
theorem exacto_4_67 : pairOK_exacto t4 t67 = true :=
  HatP1.exacto_4_67
theorem exacto_4_68 : pairOK_exacto t4 t68 = true :=
  HatP1.exacto_4_68
theorem exacto_4_69 : pairOK_exacto t4 t69 = true :=
  HatP1.exacto_4_69
theorem exacto_4_70 : pairOK_exacto t4 t70 = true :=
  HatP1.exacto_4_70
theorem exacto_4_71 : pairOK_exacto t4 t71 = true :=
  HatP1.exacto_4_71
theorem exacto_4_72 : pairOK_exacto t4 t72 = true :=
  HatP1.exacto_4_72
theorem exacto_4_73 : pairOK_exacto t4 t73 = true :=
  HatP1.exacto_4_73
theorem exacto_4_74 : pairOK_exacto t4 t74 = true :=
  HatP1.exacto_4_74
theorem exacto_4_75 : pairOK_exacto t4 t75 = true :=
  HatP1.exacto_4_75
theorem exacto_4_76 : pairOK_exacto t4 t76 = true :=
  HatP1.exacto_4_76
theorem exacto_5_0 : pairOK_exacto t5 t0 = true :=
  HatP1.exacto_5_0
theorem exacto_5_1 : pairOK_exacto t5 t1 = true :=
  HatP1.exacto_5_1
theorem exacto_5_2 : pairOK_exacto t5 t2 = true :=
  HatP1.exacto_5_2
theorem exacto_5_3 : pairOK_exacto t5 t3 = true :=
  HatP1.exacto_5_3
theorem exacto_5_4 : pairOK_exacto t5 t4 = true :=
  HatP1.exacto_5_4
theorem exacto_5_6 : pairOK_exacto t5 t6 = true :=
  HatP1.exacto_5_6
theorem exacto_5_7 : pairOK_exacto t5 t7 = true :=
  HatP1.exacto_5_7
theorem exacto_5_8 : pairOK_exacto t5 t8 = true :=
  HatP1.exacto_5_8
theorem exacto_5_9 : pairOK_exacto t5 t9 = true :=
  HatP1.exacto_5_9
theorem exacto_5_10 : pairOK_exacto t5 t10 = true :=
  HatP1.exacto_5_10
theorem exacto_5_11 : pairOK_exacto t5 t11 = true :=
  HatP1.exacto_5_11
theorem exacto_5_12 : pairOK_exacto t5 t12 = true :=
  HatP1.exacto_5_12
theorem exacto_5_13 : pairOK_exacto t5 t13 = true :=
  HatP1.exacto_5_13
theorem exacto_5_14 : pairOK_exacto t5 t14 = true :=
  HatP1.exacto_5_14
theorem exacto_5_15 : pairOK_exacto t5 t15 = true :=
  HatP1.exacto_5_15
theorem exacto_5_16 : pairOK_exacto t5 t16 = true :=
  HatP1.exacto_5_16
theorem exacto_5_17 : pairOK_exacto t5 t17 = true :=
  HatP1.exacto_5_17
theorem exacto_5_18 : pairOK_exacto t5 t18 = true :=
  HatP1.exacto_5_18
theorem exacto_5_19 : pairOK_exacto t5 t19 = true :=
  HatP1.exacto_5_19
theorem exacto_5_20 : pairOK_exacto t5 t20 = true :=
  HatP1.exacto_5_20
theorem exacto_5_21 : pairOK_exacto t5 t21 = true :=
  HatP1.exacto_5_21
theorem exacto_5_22 : pairOK_exacto t5 t22 = true :=
  HatP1.exacto_5_22
theorem exacto_5_23 : pairOK_exacto t5 t23 = true :=
  HatP1.exacto_5_23
theorem exacto_5_24 : pairOK_exacto t5 t24 = true :=
  HatP1.exacto_5_24
theorem exacto_5_25 : pairOK_exacto t5 t25 = true :=
  HatP1.exacto_5_25
theorem exacto_5_26 : pairOK_exacto t5 t26 = true :=
  HatP1.exacto_5_26
theorem exacto_5_27 : pairOK_exacto t5 t27 = true :=
  HatP1.exacto_5_27
theorem exacto_5_28 : pairOK_exacto t5 t28 = true :=
  HatP1.exacto_5_28
theorem exacto_5_29 : pairOK_exacto t5 t29 = true :=
  HatP1.exacto_5_29
theorem exacto_5_30 : pairOK_exacto t5 t30 = true :=
  HatP1.exacto_5_30
theorem exacto_5_31 : pairOK_exacto t5 t31 = true :=
  HatP1.exacto_5_31
theorem exacto_5_32 : pairOK_exacto t5 t32 = true :=
  HatP1.exacto_5_32
theorem exacto_5_33 : pairOK_exacto t5 t33 = true :=
  HatP1.exacto_5_33
theorem exacto_5_34 : pairOK_exacto t5 t34 = true :=
  HatP1.exacto_5_34
theorem exacto_5_35 : pairOK_exacto t5 t35 = true :=
  HatP1.exacto_5_35
theorem exacto_5_36 : pairOK_exacto t5 t36 = true :=
  HatP1.exacto_5_36
theorem exacto_5_37 : pairOK_exacto t5 t37 = true :=
  HatP1.exacto_5_37
theorem exacto_5_38 : pairOK_exacto t5 t38 = true :=
  HatP1.exacto_5_38
theorem exacto_5_39 : pairOK_exacto t5 t39 = true :=
  HatP1.exacto_5_39
theorem exacto_5_40 : pairOK_exacto t5 t40 = true :=
  HatP1.exacto_5_40
theorem exacto_5_41 : pairOK_exacto t5 t41 = true :=
  HatP1.exacto_5_41
theorem exacto_5_42 : pairOK_exacto t5 t42 = true :=
  HatP1.exacto_5_42
theorem exacto_5_43 : pairOK_exacto t5 t43 = true :=
  HatP1.exacto_5_43
theorem exacto_5_44 : pairOK_exacto t5 t44 = true :=
  HatP1.exacto_5_44
theorem exacto_5_45 : pairOK_exacto t5 t45 = true :=
  HatP1.exacto_5_45
theorem exacto_5_46 : pairOK_exacto t5 t46 = true :=
  HatP1.exacto_5_46
theorem exacto_5_47 : pairOK_exacto t5 t47 = true :=
  HatP1.exacto_5_47
theorem exacto_5_48 : pairOK_exacto t5 t48 = true :=
  HatP1.exacto_5_48
theorem exacto_5_49 : pairOK_exacto t5 t49 = true :=
  HatP1.exacto_5_49
theorem exacto_5_50 : pairOK_exacto t5 t50 = true :=
  HatP1.exacto_5_50
theorem exacto_5_51 : pairOK_exacto t5 t51 = true :=
  HatP1.exacto_5_51
theorem exacto_5_52 : pairOK_exacto t5 t52 = true :=
  HatP1.exacto_5_52
theorem exacto_5_53 : pairOK_exacto t5 t53 = true :=
  HatP1.exacto_5_53
theorem exacto_5_54 : pairOK_exacto t5 t54 = true :=
  HatP1.exacto_5_54
theorem exacto_5_55 : pairOK_exacto t5 t55 = true :=
  HatP1.exacto_5_55
theorem exacto_5_56 : pairOK_exacto t5 t56 = true :=
  HatP1.exacto_5_56
theorem exacto_5_58 : pairOK_exacto t5 t58 = true :=
  HatP1.exacto_5_58
theorem exacto_5_59 : pairOK_exacto t5 t59 = true :=
  HatP1.exacto_5_59
theorem exacto_5_60 : pairOK_exacto t5 t60 = true :=
  HatP1.exacto_5_60
theorem exacto_5_61 : pairOK_exacto t5 t61 = true :=
  HatP1.exacto_5_61
theorem exacto_5_62 : pairOK_exacto t5 t62 = true :=
  HatP1.exacto_5_62
theorem exacto_5_63 : pairOK_exacto t5 t63 = true :=
  HatP1.exacto_5_63
theorem exacto_5_64 : pairOK_exacto t5 t64 = true :=
  HatP1.exacto_5_64
theorem exacto_5_65 : pairOK_exacto t5 t65 = true :=
  HatP1.exacto_5_65
theorem exacto_5_66 : pairOK_exacto t5 t66 = true :=
  HatP1.exacto_5_66
theorem exacto_5_67 : pairOK_exacto t5 t67 = true :=
  HatP1.exacto_5_67
theorem exacto_5_68 : pairOK_exacto t5 t68 = true :=
  HatP1.exacto_5_68
theorem exacto_5_69 : pairOK_exacto t5 t69 = true :=
  HatP1.exacto_5_69
theorem exacto_5_70 : pairOK_exacto t5 t70 = true :=
  HatP1.exacto_5_70
theorem exacto_5_71 : pairOK_exacto t5 t71 = true :=
  HatP1.exacto_5_71
theorem exacto_5_72 : pairOK_exacto t5 t72 = true :=
  HatP1.exacto_5_72
theorem exacto_5_73 : pairOK_exacto t5 t73 = true :=
  HatP1.exacto_5_73
theorem exacto_5_74 : pairOK_exacto t5 t74 = true :=
  HatP1.exacto_5_74
theorem exacto_5_75 : pairOK_exacto t5 t75 = true :=
  HatP1.exacto_5_75
theorem exacto_5_76 : pairOK_exacto t5 t76 = true :=
  HatP1.exacto_5_76
theorem exacto_6_0 : pairOK_exacto t6 t0 = true :=
  HatP1.exacto_6_0
theorem exacto_6_1 : pairOK_exacto t6 t1 = true :=
  HatP1.exacto_6_1
theorem exacto_6_2 : pairOK_exacto t6 t2 = true :=
  HatP1.exacto_6_2
theorem exacto_6_3 : pairOK_exacto t6 t3 = true :=
  HatP1.exacto_6_3
theorem exacto_6_4 : pairOK_exacto t6 t4 = true :=
  HatP1.exacto_6_4
theorem exacto_6_5 : pairOK_exacto t6 t5 = true :=
  HatP1.exacto_6_5
theorem exacto_6_7 : pairOK_exacto t6 t7 = true :=
  HatP1.exacto_6_7
theorem exacto_6_8 : pairOK_exacto t6 t8 = true :=
  HatP1.exacto_6_8
theorem exacto_6_9 : pairOK_exacto t6 t9 = true :=
  HatP1.exacto_6_9
theorem exacto_6_10 : pairOK_exacto t6 t10 = true :=
  HatP1.exacto_6_10
theorem exacto_6_11 : pairOK_exacto t6 t11 = true :=
  HatP1.exacto_6_11
theorem exacto_6_12 : pairOK_exacto t6 t12 = true :=
  HatP1.exacto_6_12
theorem exacto_6_13 : pairOK_exacto t6 t13 = true :=
  HatP1.exacto_6_13
theorem exacto_6_14 : pairOK_exacto t6 t14 = true :=
  HatP1.exacto_6_14
theorem exacto_6_15 : pairOK_exacto t6 t15 = true :=
  HatP1.exacto_6_15
theorem exacto_6_16 : pairOK_exacto t6 t16 = true :=
  HatP1.exacto_6_16
theorem exacto_6_17 : pairOK_exacto t6 t17 = true :=
  HatP1.exacto_6_17
theorem exacto_6_18 : pairOK_exacto t6 t18 = true :=
  HatP1.exacto_6_18
theorem exacto_6_19 : pairOK_exacto t6 t19 = true :=
  HatP1.exacto_6_19
theorem exacto_6_20 : pairOK_exacto t6 t20 = true :=
  HatP1.exacto_6_20
theorem exacto_6_21 : pairOK_exacto t6 t21 = true :=
  HatP1.exacto_6_21
theorem exacto_6_22 : pairOK_exacto t6 t22 = true :=
  HatP1.exacto_6_22
theorem exacto_6_23 : pairOK_exacto t6 t23 = true :=
  HatP1.exacto_6_23
theorem exacto_6_24 : pairOK_exacto t6 t24 = true :=
  HatP1.exacto_6_24
theorem exacto_6_25 : pairOK_exacto t6 t25 = true :=
  HatP1.exacto_6_25
theorem exacto_6_26 : pairOK_exacto t6 t26 = true :=
  HatP1.exacto_6_26
theorem exacto_6_27 : pairOK_exacto t6 t27 = true :=
  HatP1.exacto_6_27
theorem exacto_6_28 : pairOK_exacto t6 t28 = true :=
  HatP1.exacto_6_28
theorem exacto_6_29 : pairOK_exacto t6 t29 = true :=
  HatP1.exacto_6_29
theorem exacto_6_30 : pairOK_exacto t6 t30 = true :=
  HatP1.exacto_6_30
theorem exacto_6_31 : pairOK_exacto t6 t31 = true :=
  HatP1.exacto_6_31
theorem exacto_6_32 : pairOK_exacto t6 t32 = true :=
  HatP1.exacto_6_32
theorem exacto_6_33 : pairOK_exacto t6 t33 = true :=
  HatP1.exacto_6_33
theorem exacto_6_34 : pairOK_exacto t6 t34 = true :=
  HatP1.exacto_6_34
theorem exacto_6_35 : pairOK_exacto t6 t35 = true :=
  HatP1.exacto_6_35
theorem exacto_6_36 : pairOK_exacto t6 t36 = true :=
  HatP1.exacto_6_36
theorem exacto_6_37 : pairOK_exacto t6 t37 = true :=
  HatP1.exacto_6_37
theorem exacto_6_38 : pairOK_exacto t6 t38 = true :=
  HatP1.exacto_6_38
theorem exacto_6_39 : pairOK_exacto t6 t39 = true :=
  HatP1.exacto_6_39
theorem exacto_6_40 : pairOK_exacto t6 t40 = true :=
  HatP1.exacto_6_40
theorem exacto_6_41 : pairOK_exacto t6 t41 = true :=
  HatP1.exacto_6_41
theorem exacto_6_42 : pairOK_exacto t6 t42 = true :=
  HatP1.exacto_6_42
theorem exacto_6_43 : pairOK_exacto t6 t43 = true :=
  HatP1.exacto_6_43
theorem exacto_6_44 : pairOK_exacto t6 t44 = true :=
  HatP1.exacto_6_44
theorem exacto_6_45 : pairOK_exacto t6 t45 = true :=
  HatP1.exacto_6_45
theorem exacto_6_46 : pairOK_exacto t6 t46 = true :=
  HatP1.exacto_6_46
theorem exacto_6_47 : pairOK_exacto t6 t47 = true :=
  HatP1.exacto_6_47
theorem exacto_6_48 : pairOK_exacto t6 t48 = true :=
  HatP1.exacto_6_48
theorem exacto_6_49 : pairOK_exacto t6 t49 = true :=
  HatP1.exacto_6_49
theorem exacto_6_50 : pairOK_exacto t6 t50 = true :=
  HatP1.exacto_6_50
theorem exacto_6_51 : pairOK_exacto t6 t51 = true :=
  HatP1.exacto_6_51
theorem exacto_6_52 : pairOK_exacto t6 t52 = true :=
  HatP1.exacto_6_52
theorem exacto_6_53 : pairOK_exacto t6 t53 = true :=
  HatP1.exacto_6_53
theorem exacto_6_54 : pairOK_exacto t6 t54 = true :=
  HatP1.exacto_6_54
theorem exacto_6_55 : pairOK_exacto t6 t55 = true :=
  HatP1.exacto_6_55
theorem exacto_6_56 : pairOK_exacto t6 t56 = true :=
  HatP1.exacto_6_56
theorem exacto_6_58 : pairOK_exacto t6 t58 = true :=
  HatP1.exacto_6_58
theorem exacto_6_59 : pairOK_exacto t6 t59 = true :=
  HatP1.exacto_6_59
theorem exacto_6_60 : pairOK_exacto t6 t60 = true :=
  HatP1.exacto_6_60
theorem exacto_6_61 : pairOK_exacto t6 t61 = true :=
  HatP1.exacto_6_61
theorem exacto_6_62 : pairOK_exacto t6 t62 = true :=
  HatP1.exacto_6_62
theorem exacto_6_63 : pairOK_exacto t6 t63 = true :=
  HatP1.exacto_6_63
theorem exacto_6_64 : pairOK_exacto t6 t64 = true :=
  HatP1.exacto_6_64
theorem exacto_6_65 : pairOK_exacto t6 t65 = true :=
  HatP1.exacto_6_65
theorem exacto_6_66 : pairOK_exacto t6 t66 = true :=
  HatP1.exacto_6_66
theorem exacto_6_67 : pairOK_exacto t6 t67 = true :=
  HatP1.exacto_6_67
theorem exacto_6_68 : pairOK_exacto t6 t68 = true :=
  HatP1.exacto_6_68
theorem exacto_6_69 : pairOK_exacto t6 t69 = true :=
  HatP1.exacto_6_69
theorem exacto_6_70 : pairOK_exacto t6 t70 = true :=
  HatP1.exacto_6_70
theorem exacto_6_71 : pairOK_exacto t6 t71 = true :=
  HatP1.exacto_6_71
theorem exacto_6_72 : pairOK_exacto t6 t72 = true :=
  HatP1.exacto_6_72
theorem exacto_6_73 : pairOK_exacto t6 t73 = true :=
  HatP1.exacto_6_73
theorem exacto_6_74 : pairOK_exacto t6 t74 = true :=
  HatP1.exacto_6_74
theorem exacto_6_75 : pairOK_exacto t6 t75 = true :=
  HatP1.exacto_6_75
theorem exacto_6_76 : pairOK_exacto t6 t76 = true :=
  HatP1.exacto_6_76
theorem exacto_7_0 : pairOK_exacto t7 t0 = true :=
  HatP1.exacto_7_0
theorem exacto_7_1 : pairOK_exacto t7 t1 = true :=
  HatP1.exacto_7_1
theorem exacto_7_2 : pairOK_exacto t7 t2 = true :=
  HatP1.exacto_7_2
theorem exacto_7_3 : pairOK_exacto t7 t3 = true :=
  HatP1.exacto_7_3
theorem exacto_7_4 : pairOK_exacto t7 t4 = true :=
  HatP1.exacto_7_4
theorem exacto_7_5 : pairOK_exacto t7 t5 = true :=
  HatP1.exacto_7_5
theorem exacto_7_6 : pairOK_exacto t7 t6 = true :=
  HatP1.exacto_7_6
theorem exacto_7_8 : pairOK_exacto t7 t8 = true :=
  HatP1.exacto_7_8
theorem exacto_7_9 : pairOK_exacto t7 t9 = true :=
  HatP1.exacto_7_9
theorem exacto_7_10 : pairOK_exacto t7 t10 = true :=
  HatP1.exacto_7_10
theorem exacto_7_11 : pairOK_exacto t7 t11 = true :=
  HatP1.exacto_7_11
theorem exacto_7_12 : pairOK_exacto t7 t12 = true :=
  HatP1.exacto_7_12
theorem exacto_7_13 : pairOK_exacto t7 t13 = true :=
  HatP1.exacto_7_13
theorem exacto_7_14 : pairOK_exacto t7 t14 = true :=
  HatP1.exacto_7_14
theorem exacto_7_15 : pairOK_exacto t7 t15 = true :=
  HatP1.exacto_7_15
theorem exacto_7_16 : pairOK_exacto t7 t16 = true :=
  HatP1.exacto_7_16
theorem exacto_7_17 : pairOK_exacto t7 t17 = true :=
  HatP1.exacto_7_17
theorem exacto_7_18 : pairOK_exacto t7 t18 = true :=
  HatP1.exacto_7_18
theorem exacto_7_19 : pairOK_exacto t7 t19 = true :=
  HatP1.exacto_7_19
theorem exacto_7_20 : pairOK_exacto t7 t20 = true :=
  HatP1.exacto_7_20
theorem exacto_7_21 : pairOK_exacto t7 t21 = true :=
  HatP1.exacto_7_21
theorem exacto_7_22 : pairOK_exacto t7 t22 = true :=
  HatP1.exacto_7_22
theorem exacto_7_23 : pairOK_exacto t7 t23 = true :=
  HatP1.exacto_7_23
theorem exacto_7_24 : pairOK_exacto t7 t24 = true :=
  HatP1.exacto_7_24
theorem exacto_7_25 : pairOK_exacto t7 t25 = true :=
  HatP1.exacto_7_25
theorem exacto_7_26 : pairOK_exacto t7 t26 = true :=
  HatP1.exacto_7_26
theorem exacto_7_27 : pairOK_exacto t7 t27 = true :=
  HatP1.exacto_7_27
theorem exacto_7_28 : pairOK_exacto t7 t28 = true :=
  HatP1.exacto_7_28
theorem exacto_7_29 : pairOK_exacto t7 t29 = true :=
  HatP1.exacto_7_29
theorem exacto_7_30 : pairOK_exacto t7 t30 = true :=
  HatP1.exacto_7_30
theorem exacto_7_31 : pairOK_exacto t7 t31 = true :=
  HatP1.exacto_7_31
theorem exacto_7_32 : pairOK_exacto t7 t32 = true :=
  HatP1.exacto_7_32
theorem exacto_7_33 : pairOK_exacto t7 t33 = true :=
  HatP1.exacto_7_33
theorem exacto_7_34 : pairOK_exacto t7 t34 = true :=
  HatP1.exacto_7_34
theorem exacto_7_35 : pairOK_exacto t7 t35 = true :=
  HatP1.exacto_7_35
theorem exacto_7_36 : pairOK_exacto t7 t36 = true :=
  HatP1.exacto_7_36
theorem exacto_7_37 : pairOK_exacto t7 t37 = true :=
  HatP1.exacto_7_37
theorem exacto_7_38 : pairOK_exacto t7 t38 = true :=
  HatP1.exacto_7_38
theorem exacto_7_39 : pairOK_exacto t7 t39 = true :=
  HatP1.exacto_7_39
theorem exacto_7_40 : pairOK_exacto t7 t40 = true :=
  HatP1.exacto_7_40
theorem exacto_7_41 : pairOK_exacto t7 t41 = true :=
  HatP1.exacto_7_41
theorem exacto_7_42 : pairOK_exacto t7 t42 = true :=
  HatP1.exacto_7_42
theorem exacto_7_43 : pairOK_exacto t7 t43 = true :=
  HatP1.exacto_7_43
theorem exacto_7_44 : pairOK_exacto t7 t44 = true :=
  HatP1.exacto_7_44
theorem exacto_7_45 : pairOK_exacto t7 t45 = true :=
  HatP1.exacto_7_45
theorem exacto_7_46 : pairOK_exacto t7 t46 = true :=
  HatP1.exacto_7_46
theorem exacto_7_47 : pairOK_exacto t7 t47 = true :=
  HatP1.exacto_7_47
theorem exacto_7_48 : pairOK_exacto t7 t48 = true :=
  HatP1.exacto_7_48
theorem exacto_7_49 : pairOK_exacto t7 t49 = true :=
  HatP1.exacto_7_49
theorem exacto_7_50 : pairOK_exacto t7 t50 = true :=
  HatP1.exacto_7_50
theorem exacto_7_51 : pairOK_exacto t7 t51 = true :=
  HatP1.exacto_7_51
theorem exacto_7_52 : pairOK_exacto t7 t52 = true :=
  HatP1.exacto_7_52
theorem exacto_7_53 : pairOK_exacto t7 t53 = true :=
  HatP1.exacto_7_53
theorem exacto_7_54 : pairOK_exacto t7 t54 = true :=
  HatP1.exacto_7_54
theorem exacto_7_55 : pairOK_exacto t7 t55 = true :=
  HatP1.exacto_7_55
theorem exacto_7_56 : pairOK_exacto t7 t56 = true :=
  HatP1.exacto_7_56
theorem exacto_7_58 : pairOK_exacto t7 t58 = true :=
  HatP1.exacto_7_58
theorem exacto_7_59 : pairOK_exacto t7 t59 = true :=
  HatP1.exacto_7_59
theorem exacto_7_60 : pairOK_exacto t7 t60 = true :=
  HatP1.exacto_7_60
theorem exacto_7_61 : pairOK_exacto t7 t61 = true :=
  HatP1.exacto_7_61
theorem exacto_7_62 : pairOK_exacto t7 t62 = true :=
  HatP1.exacto_7_62
theorem exacto_7_63 : pairOK_exacto t7 t63 = true :=
  HatP1.exacto_7_63
theorem exacto_7_64 : pairOK_exacto t7 t64 = true :=
  HatP1.exacto_7_64
theorem exacto_7_65 : pairOK_exacto t7 t65 = true :=
  HatP1.exacto_7_65
theorem exacto_7_66 : pairOK_exacto t7 t66 = true :=
  HatP1.exacto_7_66
theorem exacto_7_67 : pairOK_exacto t7 t67 = true :=
  HatP1.exacto_7_67
theorem exacto_7_68 : pairOK_exacto t7 t68 = true :=
  HatP1.exacto_7_68
theorem exacto_7_69 : pairOK_exacto t7 t69 = true :=
  HatP1.exacto_7_69
theorem exacto_7_70 : pairOK_exacto t7 t70 = true :=
  HatP1.exacto_7_70
theorem exacto_7_71 : pairOK_exacto t7 t71 = true :=
  HatP1.exacto_7_71
theorem exacto_7_72 : pairOK_exacto t7 t72 = true :=
  HatP1.exacto_7_72
theorem exacto_7_73 : pairOK_exacto t7 t73 = true :=
  HatP1.exacto_7_73
theorem exacto_7_74 : pairOK_exacto t7 t74 = true :=
  HatP1.exacto_7_74
theorem exacto_7_75 : pairOK_exacto t7 t75 = true :=
  HatP1.exacto_7_75
theorem exacto_7_76 : pairOK_exacto t7 t76 = true :=
  HatP1.exacto_7_76
theorem exacto_8_0 : pairOK_exacto t8 t0 = true :=
  HatP1.exacto_8_0
theorem exacto_8_1 : pairOK_exacto t8 t1 = true :=
  HatP1.exacto_8_1
theorem exacto_8_2 : pairOK_exacto t8 t2 = true :=
  HatP1.exacto_8_2
theorem exacto_8_3 : pairOK_exacto t8 t3 = true :=
  HatP1.exacto_8_3
theorem exacto_8_4 : pairOK_exacto t8 t4 = true :=
  HatP1.exacto_8_4
theorem exacto_8_5 : pairOK_exacto t8 t5 = true :=
  HatP1.exacto_8_5
theorem exacto_8_6 : pairOK_exacto t8 t6 = true :=
  HatP1.exacto_8_6
theorem exacto_8_7 : pairOK_exacto t8 t7 = true :=
  HatP1.exacto_8_7
theorem exacto_8_9 : pairOK_exacto t8 t9 = true :=
  HatP1.exacto_8_9
theorem exacto_8_10 : pairOK_exacto t8 t10 = true :=
  HatP1.exacto_8_10
theorem exacto_8_11 : pairOK_exacto t8 t11 = true :=
  HatP1.exacto_8_11
theorem exacto_8_12 : pairOK_exacto t8 t12 = true :=
  HatP1.exacto_8_12
theorem exacto_8_13 : pairOK_exacto t8 t13 = true :=
  HatP1.exacto_8_13
theorem exacto_8_14 : pairOK_exacto t8 t14 = true :=
  HatP1.exacto_8_14
theorem exacto_8_15 : pairOK_exacto t8 t15 = true :=
  HatP1.exacto_8_15
theorem exacto_8_16 : pairOK_exacto t8 t16 = true :=
  HatP1.exacto_8_16
theorem exacto_8_17 : pairOK_exacto t8 t17 = true :=
  HatP1.exacto_8_17
theorem exacto_8_18 : pairOK_exacto t8 t18 = true :=
  HatP1.exacto_8_18
theorem exacto_8_19 : pairOK_exacto t8 t19 = true :=
  HatP1.exacto_8_19
theorem exacto_8_20 : pairOK_exacto t8 t20 = true :=
  HatP1.exacto_8_20
theorem exacto_8_21 : pairOK_exacto t8 t21 = true :=
  HatP1.exacto_8_21
theorem exacto_8_22 : pairOK_exacto t8 t22 = true :=
  HatP1.exacto_8_22
theorem exacto_8_23 : pairOK_exacto t8 t23 = true :=
  HatP1.exacto_8_23
theorem exacto_8_24 : pairOK_exacto t8 t24 = true :=
  HatP1.exacto_8_24
theorem exacto_8_25 : pairOK_exacto t8 t25 = true :=
  HatP1.exacto_8_25
theorem exacto_8_26 : pairOK_exacto t8 t26 = true :=
  HatP1.exacto_8_26
theorem exacto_8_27 : pairOK_exacto t8 t27 = true :=
  HatP1.exacto_8_27
theorem exacto_8_28 : pairOK_exacto t8 t28 = true :=
  HatP1.exacto_8_28
theorem exacto_8_29 : pairOK_exacto t8 t29 = true :=
  HatP1.exacto_8_29
theorem exacto_8_30 : pairOK_exacto t8 t30 = true :=
  HatP1.exacto_8_30
theorem exacto_8_31 : pairOK_exacto t8 t31 = true :=
  HatP1.exacto_8_31
theorem exacto_8_32 : pairOK_exacto t8 t32 = true :=
  HatP1.exacto_8_32
theorem exacto_8_33 : pairOK_exacto t8 t33 = true :=
  HatP1.exacto_8_33
theorem exacto_8_34 : pairOK_exacto t8 t34 = true :=
  HatP1.exacto_8_34
theorem exacto_8_35 : pairOK_exacto t8 t35 = true :=
  HatP1.exacto_8_35
theorem exacto_8_36 : pairOK_exacto t8 t36 = true :=
  HatP1.exacto_8_36
theorem exacto_8_37 : pairOK_exacto t8 t37 = true :=
  HatP1.exacto_8_37
theorem exacto_8_38 : pairOK_exacto t8 t38 = true :=
  HatP1.exacto_8_38
theorem exacto_8_39 : pairOK_exacto t8 t39 = true :=
  HatP1.exacto_8_39
theorem exacto_8_40 : pairOK_exacto t8 t40 = true :=
  HatP1.exacto_8_40
theorem exacto_8_41 : pairOK_exacto t8 t41 = true :=
  HatP1.exacto_8_41
theorem exacto_8_42 : pairOK_exacto t8 t42 = true :=
  HatP1.exacto_8_42
theorem exacto_8_43 : pairOK_exacto t8 t43 = true :=
  HatP1.exacto_8_43
theorem exacto_8_44 : pairOK_exacto t8 t44 = true :=
  HatP1.exacto_8_44
theorem exacto_8_45 : pairOK_exacto t8 t45 = true :=
  HatP1.exacto_8_45
theorem exacto_8_46 : pairOK_exacto t8 t46 = true :=
  HatP1.exacto_8_46
theorem exacto_8_47 : pairOK_exacto t8 t47 = true :=
  HatP1.exacto_8_47
theorem exacto_8_48 : pairOK_exacto t8 t48 = true :=
  HatP1.exacto_8_48
theorem exacto_8_49 : pairOK_exacto t8 t49 = true :=
  HatP1.exacto_8_49
theorem exacto_8_50 : pairOK_exacto t8 t50 = true :=
  HatP1.exacto_8_50
theorem exacto_8_51 : pairOK_exacto t8 t51 = true :=
  HatP1.exacto_8_51
theorem exacto_8_52 : pairOK_exacto t8 t52 = true :=
  HatP1.exacto_8_52
theorem exacto_8_53 : pairOK_exacto t8 t53 = true :=
  HatP1.exacto_8_53
theorem exacto_8_54 : pairOK_exacto t8 t54 = true :=
  HatP1.exacto_8_54
theorem exacto_8_55 : pairOK_exacto t8 t55 = true :=
  HatP1.exacto_8_55
theorem exacto_8_56 : pairOK_exacto t8 t56 = true :=
  HatP1.exacto_8_56
theorem exacto_8_58 : pairOK_exacto t8 t58 = true :=
  HatP1.exacto_8_58
theorem exacto_8_59 : pairOK_exacto t8 t59 = true :=
  HatP1.exacto_8_59
theorem exacto_8_60 : pairOK_exacto t8 t60 = true :=
  HatP1.exacto_8_60
theorem exacto_8_61 : pairOK_exacto t8 t61 = true :=
  HatP1.exacto_8_61
theorem exacto_8_62 : pairOK_exacto t8 t62 = true :=
  HatP1.exacto_8_62
theorem exacto_8_63 : pairOK_exacto t8 t63 = true :=
  HatP1.exacto_8_63
theorem exacto_8_64 : pairOK_exacto t8 t64 = true :=
  HatP1.exacto_8_64
theorem exacto_8_65 : pairOK_exacto t8 t65 = true :=
  HatP1.exacto_8_65
theorem exacto_8_66 : pairOK_exacto t8 t66 = true :=
  HatP1.exacto_8_66
theorem exacto_8_67 : pairOK_exacto t8 t67 = true :=
  HatP1.exacto_8_67
theorem exacto_8_68 : pairOK_exacto t8 t68 = true :=
  HatP1.exacto_8_68
theorem exacto_8_69 : pairOK_exacto t8 t69 = true :=
  HatP1.exacto_8_69
theorem exacto_8_70 : pairOK_exacto t8 t70 = true :=
  HatP1.exacto_8_70
theorem exacto_8_71 : pairOK_exacto t8 t71 = true :=
  HatP1.exacto_8_71
theorem exacto_8_72 : pairOK_exacto t8 t72 = true :=
  HatP1.exacto_8_72
theorem exacto_8_73 : pairOK_exacto t8 t73 = true :=
  HatP1.exacto_8_73
theorem exacto_8_74 : pairOK_exacto t8 t74 = true :=
  HatP1.exacto_8_74
theorem exacto_8_75 : pairOK_exacto t8 t75 = true :=
  HatP1.exacto_8_75
theorem exacto_8_76 : pairOK_exacto t8 t76 = true :=
  HatP1.exacto_8_76
theorem exacto_9_0 : pairOK_exacto t9 t0 = true :=
  HatP1.exacto_9_0
theorem exacto_9_1 : pairOK_exacto t9 t1 = true :=
  HatP1.exacto_9_1
theorem exacto_9_2 : pairOK_exacto t9 t2 = true :=
  HatP1.exacto_9_2
theorem exacto_9_3 : pairOK_exacto t9 t3 = true :=
  HatP1.exacto_9_3
theorem exacto_9_4 : pairOK_exacto t9 t4 = true :=
  HatP1.exacto_9_4
theorem exacto_9_5 : pairOK_exacto t9 t5 = true :=
  HatP1.exacto_9_5
theorem exacto_9_6 : pairOK_exacto t9 t6 = true :=
  HatP1.exacto_9_6
theorem exacto_9_7 : pairOK_exacto t9 t7 = true :=
  HatP1.exacto_9_7
theorem exacto_9_8 : pairOK_exacto t9 t8 = true :=
  HatP1.exacto_9_8
theorem exacto_9_10 : pairOK_exacto t9 t10 = true :=
  HatP1.exacto_9_10
theorem exacto_9_11 : pairOK_exacto t9 t11 = true :=
  HatP1.exacto_9_11
theorem exacto_9_12 : pairOK_exacto t9 t12 = true :=
  HatP1.exacto_9_12
theorem exacto_9_13 : pairOK_exacto t9 t13 = true :=
  HatP1.exacto_9_13
theorem exacto_9_14 : pairOK_exacto t9 t14 = true :=
  HatP1.exacto_9_14
theorem exacto_9_15 : pairOK_exacto t9 t15 = true :=
  HatP1.exacto_9_15
theorem exacto_9_16 : pairOK_exacto t9 t16 = true :=
  HatP1.exacto_9_16
theorem exacto_9_17 : pairOK_exacto t9 t17 = true :=
  HatP1.exacto_9_17
theorem exacto_9_18 : pairOK_exacto t9 t18 = true :=
  HatP1.exacto_9_18
theorem exacto_9_19 : pairOK_exacto t9 t19 = true :=
  HatP1.exacto_9_19
theorem exacto_9_20 : pairOK_exacto t9 t20 = true :=
  HatP1.exacto_9_20
theorem exacto_9_21 : pairOK_exacto t9 t21 = true :=
  HatP1.exacto_9_21
theorem exacto_9_22 : pairOK_exacto t9 t22 = true :=
  HatP1.exacto_9_22
theorem exacto_9_23 : pairOK_exacto t9 t23 = true :=
  HatP1.exacto_9_23
theorem exacto_9_24 : pairOK_exacto t9 t24 = true :=
  HatP1.exacto_9_24
theorem exacto_9_25 : pairOK_exacto t9 t25 = true :=
  HatP1.exacto_9_25
theorem exacto_9_26 : pairOK_exacto t9 t26 = true :=
  HatP1.exacto_9_26
theorem exacto_9_27 : pairOK_exacto t9 t27 = true :=
  HatP1.exacto_9_27
theorem exacto_9_28 : pairOK_exacto t9 t28 = true :=
  HatP1.exacto_9_28
theorem exacto_9_29 : pairOK_exacto t9 t29 = true :=
  HatP1.exacto_9_29
theorem exacto_9_30 : pairOK_exacto t9 t30 = true :=
  HatP1.exacto_9_30
theorem exacto_9_31 : pairOK_exacto t9 t31 = true :=
  HatP1.exacto_9_31
theorem exacto_9_32 : pairOK_exacto t9 t32 = true :=
  HatP1.exacto_9_32
theorem exacto_9_33 : pairOK_exacto t9 t33 = true :=
  HatP1.exacto_9_33
theorem exacto_9_34 : pairOK_exacto t9 t34 = true :=
  HatP1.exacto_9_34
theorem exacto_9_35 : pairOK_exacto t9 t35 = true :=
  HatP1.exacto_9_35
theorem exacto_9_36 : pairOK_exacto t9 t36 = true :=
  HatP1.exacto_9_36
theorem exacto_9_37 : pairOK_exacto t9 t37 = true :=
  HatP1.exacto_9_37
theorem exacto_9_38 : pairOK_exacto t9 t38 = true :=
  HatP1.exacto_9_38
theorem exacto_9_39 : pairOK_exacto t9 t39 = true :=
  HatP1.exacto_9_39
theorem exacto_9_40 : pairOK_exacto t9 t40 = true :=
  HatP1.exacto_9_40
theorem exacto_9_41 : pairOK_exacto t9 t41 = true :=
  HatP1.exacto_9_41
theorem exacto_9_42 : pairOK_exacto t9 t42 = true :=
  HatP1.exacto_9_42
theorem exacto_9_43 : pairOK_exacto t9 t43 = true :=
  HatP1.exacto_9_43
theorem exacto_9_44 : pairOK_exacto t9 t44 = true :=
  HatP1.exacto_9_44
theorem exacto_9_45 : pairOK_exacto t9 t45 = true :=
  HatP1.exacto_9_45
theorem exacto_9_46 : pairOK_exacto t9 t46 = true :=
  HatP1.exacto_9_46
theorem exacto_9_47 : pairOK_exacto t9 t47 = true :=
  HatP1.exacto_9_47
theorem exacto_9_48 : pairOK_exacto t9 t48 = true :=
  HatP1.exacto_9_48
theorem exacto_9_49 : pairOK_exacto t9 t49 = true :=
  HatP1.exacto_9_49
theorem exacto_9_50 : pairOK_exacto t9 t50 = true :=
  HatP1.exacto_9_50
theorem exacto_9_51 : pairOK_exacto t9 t51 = true :=
  HatP1.exacto_9_51
theorem exacto_9_52 : pairOK_exacto t9 t52 = true :=
  HatP1.exacto_9_52
theorem exacto_9_53 : pairOK_exacto t9 t53 = true :=
  HatP1.exacto_9_53
theorem exacto_9_54 : pairOK_exacto t9 t54 = true :=
  HatP1.exacto_9_54
theorem exacto_9_55 : pairOK_exacto t9 t55 = true :=
  HatP1.exacto_9_55
theorem exacto_9_56 : pairOK_exacto t9 t56 = true :=
  HatP1.exacto_9_56
theorem exacto_9_58 : pairOK_exacto t9 t58 = true :=
  HatP1.exacto_9_58
theorem exacto_9_59 : pairOK_exacto t9 t59 = true :=
  HatP1.exacto_9_59
theorem exacto_9_60 : pairOK_exacto t9 t60 = true :=
  HatP1.exacto_9_60
theorem exacto_9_61 : pairOK_exacto t9 t61 = true :=
  HatP1.exacto_9_61
theorem exacto_9_62 : pairOK_exacto t9 t62 = true :=
  HatP1.exacto_9_62
theorem exacto_9_63 : pairOK_exacto t9 t63 = true :=
  HatP1.exacto_9_63
theorem exacto_9_64 : pairOK_exacto t9 t64 = true :=
  HatP1.exacto_9_64
theorem exacto_9_65 : pairOK_exacto t9 t65 = true :=
  HatP1.exacto_9_65
theorem exacto_9_66 : pairOK_exacto t9 t66 = true :=
  HatP1.exacto_9_66
theorem exacto_9_67 : pairOK_exacto t9 t67 = true :=
  HatP1.exacto_9_67
theorem exacto_9_68 : pairOK_exacto t9 t68 = true :=
  HatP1.exacto_9_68
theorem exacto_9_69 : pairOK_exacto t9 t69 = true :=
  HatP1.exacto_9_69
theorem exacto_9_70 : pairOK_exacto t9 t70 = true :=
  HatP1.exacto_9_70
theorem exacto_9_71 : pairOK_exacto t9 t71 = true :=
  HatP1.exacto_9_71
theorem exacto_9_72 : pairOK_exacto t9 t72 = true :=
  HatP1.exacto_9_72
theorem exacto_9_73 : pairOK_exacto t9 t73 = true :=
  HatP1.exacto_9_73
theorem exacto_9_74 : pairOK_exacto t9 t74 = true :=
  HatP1.exacto_9_74
theorem exacto_9_75 : pairOK_exacto t9 t75 = true :=
  HatP1.exacto_9_75
theorem exacto_9_76 : pairOK_exacto t9 t76 = true :=
  HatP1.exacto_9_76
theorem exacto_10_0 : pairOK_exacto t10 t0 = true :=
  HatP1.exacto_10_0
theorem exacto_10_1 : pairOK_exacto t10 t1 = true :=
  HatP1.exacto_10_1
theorem exacto_10_2 : pairOK_exacto t10 t2 = true :=
  HatP1.exacto_10_2
theorem exacto_10_3 : pairOK_exacto t10 t3 = true :=
  HatP1.exacto_10_3
theorem exacto_10_4 : pairOK_exacto t10 t4 = true :=
  HatP1.exacto_10_4
theorem exacto_10_5 : pairOK_exacto t10 t5 = true :=
  HatP1.exacto_10_5
theorem exacto_10_6 : pairOK_exacto t10 t6 = true :=
  HatP1.exacto_10_6
theorem exacto_10_7 : pairOK_exacto t10 t7 = true :=
  HatP1.exacto_10_7
theorem exacto_10_8 : pairOK_exacto t10 t8 = true :=
  HatP1.exacto_10_8
theorem exacto_10_9 : pairOK_exacto t10 t9 = true :=
  HatP1.exacto_10_9
theorem exacto_10_11 : pairOK_exacto t10 t11 = true :=
  HatP1.exacto_10_11
theorem exacto_10_12 : pairOK_exacto t10 t12 = true :=
  HatP1.exacto_10_12
theorem exacto_10_13 : pairOK_exacto t10 t13 = true :=
  HatP1.exacto_10_13
theorem exacto_10_14 : pairOK_exacto t10 t14 = true :=
  HatP1.exacto_10_14
theorem exacto_10_15 : pairOK_exacto t10 t15 = true :=
  HatP1.exacto_10_15
theorem exacto_10_16 : pairOK_exacto t10 t16 = true :=
  HatP1.exacto_10_16
theorem exacto_10_17 : pairOK_exacto t10 t17 = true :=
  HatP1.exacto_10_17
theorem exacto_10_18 : pairOK_exacto t10 t18 = true :=
  HatP1.exacto_10_18
theorem exacto_10_19 : pairOK_exacto t10 t19 = true :=
  HatP1.exacto_10_19
theorem exacto_10_20 : pairOK_exacto t10 t20 = true :=
  HatP1.exacto_10_20
theorem exacto_10_21 : pairOK_exacto t10 t21 = true :=
  HatP1.exacto_10_21
theorem exacto_10_22 : pairOK_exacto t10 t22 = true :=
  HatP1.exacto_10_22
theorem exacto_10_23 : pairOK_exacto t10 t23 = true :=
  HatP1.exacto_10_23
theorem exacto_10_24 : pairOK_exacto t10 t24 = true :=
  HatP1.exacto_10_24
theorem exacto_10_25 : pairOK_exacto t10 t25 = true :=
  HatP1.exacto_10_25
theorem exacto_10_26 : pairOK_exacto t10 t26 = true :=
  HatP1.exacto_10_26
theorem exacto_10_27 : pairOK_exacto t10 t27 = true :=
  HatP1.exacto_10_27
theorem exacto_10_28 : pairOK_exacto t10 t28 = true :=
  HatP1.exacto_10_28
theorem exacto_10_29 : pairOK_exacto t10 t29 = true :=
  HatP1.exacto_10_29
theorem exacto_10_30 : pairOK_exacto t10 t30 = true :=
  HatP1.exacto_10_30
theorem exacto_10_31 : pairOK_exacto t10 t31 = true :=
  HatP1.exacto_10_31
theorem exacto_10_32 : pairOK_exacto t10 t32 = true :=
  HatP1.exacto_10_32
theorem exacto_10_33 : pairOK_exacto t10 t33 = true :=
  HatP1.exacto_10_33
theorem exacto_10_34 : pairOK_exacto t10 t34 = true :=
  HatP1.exacto_10_34
theorem exacto_10_35 : pairOK_exacto t10 t35 = true :=
  HatP1.exacto_10_35
theorem exacto_10_36 : pairOK_exacto t10 t36 = true :=
  HatP1.exacto_10_36
theorem exacto_10_37 : pairOK_exacto t10 t37 = true :=
  HatP1.exacto_10_37
theorem exacto_10_38 : pairOK_exacto t10 t38 = true :=
  HatP1.exacto_10_38
theorem exacto_10_39 : pairOK_exacto t10 t39 = true :=
  HatP1.exacto_10_39
theorem exacto_10_40 : pairOK_exacto t10 t40 = true :=
  HatP1.exacto_10_40
theorem exacto_10_41 : pairOK_exacto t10 t41 = true :=
  HatP1.exacto_10_41
theorem exacto_10_42 : pairOK_exacto t10 t42 = true :=
  HatP1.exacto_10_42
theorem exacto_10_43 : pairOK_exacto t10 t43 = true :=
  HatP1.exacto_10_43
theorem exacto_10_44 : pairOK_exacto t10 t44 = true :=
  HatP1.exacto_10_44
theorem exacto_10_45 : pairOK_exacto t10 t45 = true :=
  HatP1.exacto_10_45
theorem exacto_10_46 : pairOK_exacto t10 t46 = true :=
  HatP1.exacto_10_46
theorem exacto_10_47 : pairOK_exacto t10 t47 = true :=
  HatP1.exacto_10_47
theorem exacto_10_48 : pairOK_exacto t10 t48 = true :=
  HatP1.exacto_10_48
theorem exacto_10_49 : pairOK_exacto t10 t49 = true :=
  HatP1.exacto_10_49
theorem exacto_10_50 : pairOK_exacto t10 t50 = true :=
  HatP1.exacto_10_50
theorem exacto_10_51 : pairOK_exacto t10 t51 = true :=
  HatP1.exacto_10_51
theorem exacto_10_52 : pairOK_exacto t10 t52 = true :=
  HatP1.exacto_10_52
theorem exacto_10_53 : pairOK_exacto t10 t53 = true :=
  HatP1.exacto_10_53
theorem exacto_10_54 : pairOK_exacto t10 t54 = true :=
  HatP1.exacto_10_54
theorem exacto_10_55 : pairOK_exacto t10 t55 = true :=
  HatP1.exacto_10_55
theorem exacto_10_56 : pairOK_exacto t10 t56 = true :=
  HatP1.exacto_10_56
theorem exacto_10_58 : pairOK_exacto t10 t58 = true :=
  HatP1.exacto_10_58
theorem exacto_10_59 : pairOK_exacto t10 t59 = true :=
  HatP1.exacto_10_59
theorem exacto_10_60 : pairOK_exacto t10 t60 = true :=
  HatP1.exacto_10_60
theorem exacto_10_61 : pairOK_exacto t10 t61 = true :=
  HatP1.exacto_10_61
theorem exacto_10_62 : pairOK_exacto t10 t62 = true :=
  HatP1.exacto_10_62
theorem exacto_10_63 : pairOK_exacto t10 t63 = true :=
  HatP1.exacto_10_63
theorem exacto_10_64 : pairOK_exacto t10 t64 = true :=
  HatP1.exacto_10_64
theorem exacto_10_65 : pairOK_exacto t10 t65 = true :=
  HatP1.exacto_10_65
theorem exacto_10_66 : pairOK_exacto t10 t66 = true :=
  HatP1.exacto_10_66
theorem exacto_10_67 : pairOK_exacto t10 t67 = true :=
  HatP1.exacto_10_67
theorem exacto_10_68 : pairOK_exacto t10 t68 = true :=
  HatP1.exacto_10_68
theorem exacto_10_69 : pairOK_exacto t10 t69 = true :=
  HatP1.exacto_10_69
theorem exacto_10_70 : pairOK_exacto t10 t70 = true :=
  HatP1.exacto_10_70
theorem exacto_10_71 : pairOK_exacto t10 t71 = true :=
  HatP1.exacto_10_71
theorem exacto_10_72 : pairOK_exacto t10 t72 = true :=
  HatP1.exacto_10_72
theorem exacto_10_73 : pairOK_exacto t10 t73 = true :=
  HatP1.exacto_10_73
theorem exacto_10_74 : pairOK_exacto t10 t74 = true :=
  HatP1.exacto_10_74
theorem exacto_10_75 : pairOK_exacto t10 t75 = true :=
  HatP1.exacto_10_75
theorem exacto_10_76 : pairOK_exacto t10 t76 = true :=
  HatP1.exacto_10_76
theorem exacto_11_0 : pairOK_exacto t11 t0 = true :=
  HatP1.exacto_11_0
theorem exacto_11_1 : pairOK_exacto t11 t1 = true :=
  HatP1.exacto_11_1
theorem exacto_11_2 : pairOK_exacto t11 t2 = true :=
  HatP1.exacto_11_2
theorem exacto_11_3 : pairOK_exacto t11 t3 = true :=
  HatP1.exacto_11_3
theorem exacto_11_4 : pairOK_exacto t11 t4 = true :=
  HatP1.exacto_11_4
theorem exacto_11_5 : pairOK_exacto t11 t5 = true :=
  HatP1.exacto_11_5
theorem exacto_11_6 : pairOK_exacto t11 t6 = true :=
  HatP1.exacto_11_6
theorem exacto_11_7 : pairOK_exacto t11 t7 = true :=
  HatP1.exacto_11_7
theorem exacto_11_8 : pairOK_exacto t11 t8 = true :=
  HatP1.exacto_11_8
theorem exacto_11_9 : pairOK_exacto t11 t9 = true :=
  HatP1.exacto_11_9
theorem exacto_11_10 : pairOK_exacto t11 t10 = true :=
  HatP1.exacto_11_10
theorem exacto_11_12 : pairOK_exacto t11 t12 = true :=
  HatP1.exacto_11_12
theorem exacto_11_13 : pairOK_exacto t11 t13 = true :=
  HatP1.exacto_11_13
theorem exacto_11_14 : pairOK_exacto t11 t14 = true :=
  HatP1.exacto_11_14
theorem exacto_11_15 : pairOK_exacto t11 t15 = true :=
  HatP1.exacto_11_15
theorem exacto_11_16 : pairOK_exacto t11 t16 = true :=
  HatP1.exacto_11_16
theorem exacto_11_17 : pairOK_exacto t11 t17 = true :=
  HatP1.exacto_11_17
theorem exacto_11_18 : pairOK_exacto t11 t18 = true :=
  HatP1.exacto_11_18
theorem exacto_11_19 : pairOK_exacto t11 t19 = true :=
  HatP1.exacto_11_19
theorem exacto_11_20 : pairOK_exacto t11 t20 = true :=
  HatP1.exacto_11_20
theorem exacto_11_21 : pairOK_exacto t11 t21 = true :=
  HatP1.exacto_11_21
theorem exacto_11_22 : pairOK_exacto t11 t22 = true :=
  HatP1.exacto_11_22
theorem exacto_11_23 : pairOK_exacto t11 t23 = true :=
  HatP1.exacto_11_23
theorem exacto_11_24 : pairOK_exacto t11 t24 = true :=
  HatP1.exacto_11_24
theorem exacto_11_25 : pairOK_exacto t11 t25 = true :=
  HatP1.exacto_11_25
theorem exacto_11_26 : pairOK_exacto t11 t26 = true :=
  HatP1.exacto_11_26
theorem exacto_11_27 : pairOK_exacto t11 t27 = true :=
  HatP1.exacto_11_27
theorem exacto_11_28 : pairOK_exacto t11 t28 = true :=
  HatP1.exacto_11_28
theorem exacto_11_29 : pairOK_exacto t11 t29 = true :=
  HatP1.exacto_11_29
theorem exacto_11_30 : pairOK_exacto t11 t30 = true :=
  HatP1.exacto_11_30
theorem exacto_11_31 : pairOK_exacto t11 t31 = true :=
  HatP1.exacto_11_31
theorem exacto_11_32 : pairOK_exacto t11 t32 = true :=
  HatP1.exacto_11_32
theorem exacto_11_33 : pairOK_exacto t11 t33 = true :=
  HatP1.exacto_11_33
theorem exacto_11_34 : pairOK_exacto t11 t34 = true :=
  HatP1.exacto_11_34
theorem exacto_11_35 : pairOK_exacto t11 t35 = true :=
  HatP1.exacto_11_35
theorem exacto_11_36 : pairOK_exacto t11 t36 = true :=
  HatP1.exacto_11_36
theorem exacto_11_37 : pairOK_exacto t11 t37 = true :=
  HatP1.exacto_11_37
theorem exacto_11_38 : pairOK_exacto t11 t38 = true :=
  HatP1.exacto_11_38
theorem exacto_11_39 : pairOK_exacto t11 t39 = true :=
  HatP1.exacto_11_39
theorem exacto_11_40 : pairOK_exacto t11 t40 = true :=
  HatP1.exacto_11_40
theorem exacto_11_41 : pairOK_exacto t11 t41 = true :=
  HatP1.exacto_11_41
theorem exacto_11_42 : pairOK_exacto t11 t42 = true :=
  HatP1.exacto_11_42
theorem exacto_11_43 : pairOK_exacto t11 t43 = true :=
  HatP1.exacto_11_43
theorem exacto_11_44 : pairOK_exacto t11 t44 = true :=
  HatP1.exacto_11_44
theorem exacto_11_45 : pairOK_exacto t11 t45 = true :=
  HatP1.exacto_11_45
theorem exacto_11_46 : pairOK_exacto t11 t46 = true :=
  HatP1.exacto_11_46
theorem exacto_11_47 : pairOK_exacto t11 t47 = true :=
  HatP1.exacto_11_47
theorem exacto_11_48 : pairOK_exacto t11 t48 = true :=
  HatP1.exacto_11_48
theorem exacto_11_49 : pairOK_exacto t11 t49 = true :=
  HatP1.exacto_11_49
theorem exacto_11_50 : pairOK_exacto t11 t50 = true :=
  HatP1.exacto_11_50
theorem exacto_11_51 : pairOK_exacto t11 t51 = true :=
  HatP1.exacto_11_51
theorem exacto_11_52 : pairOK_exacto t11 t52 = true :=
  HatP1.exacto_11_52
theorem exacto_11_53 : pairOK_exacto t11 t53 = true :=
  HatP1.exacto_11_53
theorem exacto_11_54 : pairOK_exacto t11 t54 = true :=
  HatP1.exacto_11_54
theorem exacto_11_55 : pairOK_exacto t11 t55 = true :=
  HatP1.exacto_11_55
theorem exacto_11_56 : pairOK_exacto t11 t56 = true :=
  HatP1.exacto_11_56
theorem exacto_11_58 : pairOK_exacto t11 t58 = true :=
  HatP1.exacto_11_58
theorem exacto_11_59 : pairOK_exacto t11 t59 = true :=
  HatP1.exacto_11_59
theorem exacto_11_60 : pairOK_exacto t11 t60 = true :=
  HatP1.exacto_11_60
theorem exacto_11_61 : pairOK_exacto t11 t61 = true :=
  HatP1.exacto_11_61
theorem exacto_11_62 : pairOK_exacto t11 t62 = true :=
  HatP1.exacto_11_62
theorem exacto_11_63 : pairOK_exacto t11 t63 = true :=
  HatP1.exacto_11_63
theorem exacto_11_64 : pairOK_exacto t11 t64 = true :=
  HatP1.exacto_11_64
theorem exacto_11_65 : pairOK_exacto t11 t65 = true :=
  HatP1.exacto_11_65
theorem exacto_11_66 : pairOK_exacto t11 t66 = true :=
  HatP1.exacto_11_66
theorem exacto_11_67 : pairOK_exacto t11 t67 = true :=
  HatP1.exacto_11_67
theorem exacto_11_68 : pairOK_exacto t11 t68 = true :=
  HatP1.exacto_11_68
theorem exacto_11_69 : pairOK_exacto t11 t69 = true :=
  HatP1.exacto_11_69
theorem exacto_11_70 : pairOK_exacto t11 t70 = true :=
  HatP1.exacto_11_70
theorem exacto_11_71 : pairOK_exacto t11 t71 = true :=
  HatP1.exacto_11_71
theorem exacto_11_72 : pairOK_exacto t11 t72 = true :=
  HatP1.exacto_11_72
theorem exacto_11_73 : pairOK_exacto t11 t73 = true :=
  HatP1.exacto_11_73
theorem exacto_11_74 : pairOK_exacto t11 t74 = true :=
  HatP1.exacto_11_74
theorem exacto_11_75 : pairOK_exacto t11 t75 = true :=
  HatP1.exacto_11_75
theorem exacto_11_76 : pairOK_exacto t11 t76 = true :=
  HatP1.exacto_11_76
theorem exacto_12_0 : pairOK_exacto t12 t0 = true :=
  HatP1.exacto_12_0
theorem exacto_12_1 : pairOK_exacto t12 t1 = true :=
  HatP1.exacto_12_1
theorem exacto_12_2 : pairOK_exacto t12 t2 = true :=
  HatP1.exacto_12_2
theorem exacto_12_3 : pairOK_exacto t12 t3 = true :=
  HatP1.exacto_12_3
theorem exacto_12_4 : pairOK_exacto t12 t4 = true :=
  HatP1.exacto_12_4
theorem exacto_12_5 : pairOK_exacto t12 t5 = true :=
  HatP1.exacto_12_5
theorem exacto_12_6 : pairOK_exacto t12 t6 = true :=
  HatP1.exacto_12_6
theorem exacto_12_7 : pairOK_exacto t12 t7 = true :=
  HatP1.exacto_12_7
theorem exacto_12_8 : pairOK_exacto t12 t8 = true :=
  HatP1.exacto_12_8
theorem exacto_12_9 : pairOK_exacto t12 t9 = true :=
  HatP1.exacto_12_9
theorem exacto_12_10 : pairOK_exacto t12 t10 = true :=
  HatP1.exacto_12_10
theorem exacto_12_11 : pairOK_exacto t12 t11 = true :=
  HatP1.exacto_12_11
theorem exacto_12_13 : pairOK_exacto t12 t13 = true :=
  HatP1.exacto_12_13
theorem exacto_12_14 : pairOK_exacto t12 t14 = true :=
  HatP1.exacto_12_14
theorem exacto_12_15 : pairOK_exacto t12 t15 = true :=
  HatP1.exacto_12_15
theorem exacto_12_16 : pairOK_exacto t12 t16 = true :=
  HatP1.exacto_12_16
theorem exacto_12_17 : pairOK_exacto t12 t17 = true :=
  HatP1.exacto_12_17
theorem exacto_12_18 : pairOK_exacto t12 t18 = true :=
  HatP1.exacto_12_18
theorem exacto_12_19 : pairOK_exacto t12 t19 = true :=
  HatP1.exacto_12_19
theorem exacto_12_20 : pairOK_exacto t12 t20 = true :=
  HatP1.exacto_12_20
theorem exacto_12_21 : pairOK_exacto t12 t21 = true :=
  HatP1.exacto_12_21
theorem exacto_12_22 : pairOK_exacto t12 t22 = true :=
  HatP1.exacto_12_22
theorem exacto_12_23 : pairOK_exacto t12 t23 = true :=
  HatP1.exacto_12_23
theorem exacto_12_24 : pairOK_exacto t12 t24 = true :=
  HatP1.exacto_12_24
theorem exacto_12_25 : pairOK_exacto t12 t25 = true :=
  HatP1.exacto_12_25
theorem exacto_12_26 : pairOK_exacto t12 t26 = true :=
  HatP1.exacto_12_26
theorem exacto_12_27 : pairOK_exacto t12 t27 = true :=
  HatP1.exacto_12_27
theorem exacto_12_28 : pairOK_exacto t12 t28 = true :=
  HatP1.exacto_12_28
theorem exacto_12_29 : pairOK_exacto t12 t29 = true :=
  HatP1.exacto_12_29
theorem exacto_12_30 : pairOK_exacto t12 t30 = true :=
  HatP1.exacto_12_30
theorem exacto_12_31 : pairOK_exacto t12 t31 = true :=
  HatP1.exacto_12_31
theorem exacto_12_32 : pairOK_exacto t12 t32 = true :=
  HatP1.exacto_12_32
theorem exacto_12_33 : pairOK_exacto t12 t33 = true :=
  HatP1.exacto_12_33
theorem exacto_12_34 : pairOK_exacto t12 t34 = true :=
  HatP1.exacto_12_34
theorem exacto_12_35 : pairOK_exacto t12 t35 = true :=
  HatP1.exacto_12_35
theorem exacto_12_36 : pairOK_exacto t12 t36 = true :=
  HatP1.exacto_12_36
theorem exacto_12_37 : pairOK_exacto t12 t37 = true :=
  HatP1.exacto_12_37
theorem exacto_12_38 : pairOK_exacto t12 t38 = true :=
  HatP1.exacto_12_38
theorem exacto_12_39 : pairOK_exacto t12 t39 = true :=
  HatP1.exacto_12_39
theorem exacto_12_40 : pairOK_exacto t12 t40 = true :=
  HatP1.exacto_12_40
theorem exacto_12_41 : pairOK_exacto t12 t41 = true :=
  HatP1.exacto_12_41
theorem exacto_12_42 : pairOK_exacto t12 t42 = true :=
  HatP1.exacto_12_42
theorem exacto_12_43 : pairOK_exacto t12 t43 = true :=
  HatP1.exacto_12_43
theorem exacto_12_44 : pairOK_exacto t12 t44 = true :=
  HatP1.exacto_12_44
theorem exacto_12_45 : pairOK_exacto t12 t45 = true :=
  HatP1.exacto_12_45
theorem exacto_12_46 : pairOK_exacto t12 t46 = true :=
  HatP1.exacto_12_46
theorem exacto_12_47 : pairOK_exacto t12 t47 = true :=
  HatP1.exacto_12_47
theorem exacto_12_48 : pairOK_exacto t12 t48 = true :=
  HatP1.exacto_12_48
theorem exacto_12_49 : pairOK_exacto t12 t49 = true :=
  HatP1.exacto_12_49
theorem exacto_12_50 : pairOK_exacto t12 t50 = true :=
  HatP1.exacto_12_50
theorem exacto_12_51 : pairOK_exacto t12 t51 = true :=
  HatP1.exacto_12_51
theorem exacto_12_52 : pairOK_exacto t12 t52 = true :=
  HatP1.exacto_12_52
theorem exacto_12_53 : pairOK_exacto t12 t53 = true :=
  HatP1.exacto_12_53
theorem exacto_12_54 : pairOK_exacto t12 t54 = true :=
  HatP1.exacto_12_54
theorem exacto_12_55 : pairOK_exacto t12 t55 = true :=
  HatP1.exacto_12_55
theorem exacto_12_56 : pairOK_exacto t12 t56 = true :=
  HatP1.exacto_12_56
theorem exacto_12_58 : pairOK_exacto t12 t58 = true :=
  HatP1.exacto_12_58
theorem exacto_12_59 : pairOK_exacto t12 t59 = true :=
  HatP1.exacto_12_59
theorem exacto_12_60 : pairOK_exacto t12 t60 = true :=
  HatP1.exacto_12_60
theorem exacto_12_61 : pairOK_exacto t12 t61 = true :=
  HatP1.exacto_12_61
theorem exacto_12_62 : pairOK_exacto t12 t62 = true :=
  HatP1.exacto_12_62
theorem exacto_12_63 : pairOK_exacto t12 t63 = true :=
  HatP1.exacto_12_63
theorem exacto_12_64 : pairOK_exacto t12 t64 = true :=
  HatP1.exacto_12_64
theorem exacto_12_65 : pairOK_exacto t12 t65 = true :=
  HatP1.exacto_12_65
theorem exacto_12_66 : pairOK_exacto t12 t66 = true :=
  HatP1.exacto_12_66
theorem exacto_12_67 : pairOK_exacto t12 t67 = true :=
  HatP1.exacto_12_67
theorem exacto_12_68 : pairOK_exacto t12 t68 = true :=
  HatP1.exacto_12_68
theorem exacto_12_69 : pairOK_exacto t12 t69 = true :=
  HatP1.exacto_12_69
theorem exacto_12_70 : pairOK_exacto t12 t70 = true :=
  HatP1.exacto_12_70
theorem exacto_12_71 : pairOK_exacto t12 t71 = true :=
  HatP1.exacto_12_71
theorem exacto_12_72 : pairOK_exacto t12 t72 = true :=
  HatP1.exacto_12_72
theorem exacto_12_73 : pairOK_exacto t12 t73 = true :=
  HatP1.exacto_12_73
theorem exacto_12_74 : pairOK_exacto t12 t74 = true :=
  HatP1.exacto_12_74
theorem exacto_12_75 : pairOK_exacto t12 t75 = true :=
  HatP1.exacto_12_75
theorem exacto_12_76 : pairOK_exacto t12 t76 = true :=
  HatP1.exacto_12_76
theorem exacto_13_0 : pairOK_exacto t13 t0 = true :=
  HatP1.exacto_13_0
theorem exacto_13_1 : pairOK_exacto t13 t1 = true :=
  HatP1.exacto_13_1
theorem exacto_13_2 : pairOK_exacto t13 t2 = true :=
  HatP1.exacto_13_2
theorem exacto_13_3 : pairOK_exacto t13 t3 = true :=
  HatP1.exacto_13_3
theorem exacto_13_4 : pairOK_exacto t13 t4 = true :=
  HatP1.exacto_13_4
theorem exacto_13_5 : pairOK_exacto t13 t5 = true :=
  HatP1.exacto_13_5
theorem exacto_13_6 : pairOK_exacto t13 t6 = true :=
  HatP1.exacto_13_6
theorem exacto_13_7 : pairOK_exacto t13 t7 = true :=
  HatP1.exacto_13_7
theorem exacto_13_8 : pairOK_exacto t13 t8 = true :=
  HatP1.exacto_13_8
theorem exacto_13_9 : pairOK_exacto t13 t9 = true :=
  HatP1.exacto_13_9
theorem exacto_13_10 : pairOK_exacto t13 t10 = true :=
  HatP1.exacto_13_10
theorem exacto_13_11 : pairOK_exacto t13 t11 = true :=
  HatP1.exacto_13_11
theorem exacto_13_12 : pairOK_exacto t13 t12 = true :=
  HatP1.exacto_13_12
theorem exacto_13_14 : pairOK_exacto t13 t14 = true :=
  HatP1.exacto_13_14
theorem exacto_13_15 : pairOK_exacto t13 t15 = true :=
  HatP1.exacto_13_15
theorem exacto_13_16 : pairOK_exacto t13 t16 = true :=
  HatP1.exacto_13_16
theorem exacto_13_17 : pairOK_exacto t13 t17 = true :=
  HatP1.exacto_13_17
theorem exacto_13_18 : pairOK_exacto t13 t18 = true :=
  HatP1.exacto_13_18
theorem exacto_13_19 : pairOK_exacto t13 t19 = true :=
  HatP1.exacto_13_19
theorem exacto_13_20 : pairOK_exacto t13 t20 = true :=
  HatP1.exacto_13_20
theorem exacto_13_21 : pairOK_exacto t13 t21 = true :=
  HatP1.exacto_13_21
theorem exacto_13_22 : pairOK_exacto t13 t22 = true :=
  HatP1.exacto_13_22
theorem exacto_13_23 : pairOK_exacto t13 t23 = true :=
  HatP1.exacto_13_23
theorem exacto_13_24 : pairOK_exacto t13 t24 = true :=
  HatP1.exacto_13_24
theorem exacto_13_25 : pairOK_exacto t13 t25 = true :=
  HatP1.exacto_13_25
theorem exacto_13_26 : pairOK_exacto t13 t26 = true :=
  HatP1.exacto_13_26
theorem exacto_13_27 : pairOK_exacto t13 t27 = true :=
  HatP1.exacto_13_27
theorem exacto_13_28 : pairOK_exacto t13 t28 = true :=
  HatP1.exacto_13_28
theorem exacto_13_29 : pairOK_exacto t13 t29 = true :=
  HatP1.exacto_13_29
theorem exacto_13_30 : pairOK_exacto t13 t30 = true :=
  HatP1.exacto_13_30
theorem exacto_13_31 : pairOK_exacto t13 t31 = true :=
  HatP1.exacto_13_31
theorem exacto_13_32 : pairOK_exacto t13 t32 = true :=
  HatP1.exacto_13_32
theorem exacto_13_33 : pairOK_exacto t13 t33 = true :=
  HatP1.exacto_13_33
theorem exacto_13_34 : pairOK_exacto t13 t34 = true :=
  HatP1.exacto_13_34
theorem exacto_13_35 : pairOK_exacto t13 t35 = true :=
  HatP1.exacto_13_35
theorem exacto_13_36 : pairOK_exacto t13 t36 = true :=
  HatP1.exacto_13_36
theorem exacto_13_37 : pairOK_exacto t13 t37 = true :=
  HatP1.exacto_13_37
theorem exacto_13_38 : pairOK_exacto t13 t38 = true :=
  HatP1.exacto_13_38
theorem exacto_13_39 : pairOK_exacto t13 t39 = true :=
  HatP1.exacto_13_39
theorem exacto_13_40 : pairOK_exacto t13 t40 = true :=
  HatP1.exacto_13_40
theorem exacto_13_41 : pairOK_exacto t13 t41 = true :=
  HatP1.exacto_13_41
theorem exacto_13_42 : pairOK_exacto t13 t42 = true :=
  HatP1.exacto_13_42
theorem exacto_13_43 : pairOK_exacto t13 t43 = true :=
  HatP1.exacto_13_43
theorem exacto_13_44 : pairOK_exacto t13 t44 = true :=
  HatP1.exacto_13_44
theorem exacto_13_45 : pairOK_exacto t13 t45 = true :=
  HatP1.exacto_13_45
theorem exacto_13_46 : pairOK_exacto t13 t46 = true :=
  HatP1.exacto_13_46
theorem exacto_13_47 : pairOK_exacto t13 t47 = true :=
  HatP1.exacto_13_47
theorem exacto_13_48 : pairOK_exacto t13 t48 = true :=
  HatP1.exacto_13_48
theorem exacto_13_49 : pairOK_exacto t13 t49 = true :=
  HatP1.exacto_13_49
theorem exacto_13_50 : pairOK_exacto t13 t50 = true :=
  HatP1.exacto_13_50
theorem exacto_13_51 : pairOK_exacto t13 t51 = true :=
  HatP1.exacto_13_51
theorem exacto_13_52 : pairOK_exacto t13 t52 = true :=
  HatP1.exacto_13_52
theorem exacto_13_53 : pairOK_exacto t13 t53 = true :=
  HatP1.exacto_13_53
theorem exacto_13_54 : pairOK_exacto t13 t54 = true :=
  HatP1.exacto_13_54
theorem exacto_13_55 : pairOK_exacto t13 t55 = true :=
  HatP1.exacto_13_55
theorem exacto_13_56 : pairOK_exacto t13 t56 = true :=
  HatP1.exacto_13_56
theorem exacto_13_58 : pairOK_exacto t13 t58 = true :=
  HatP1.exacto_13_58
theorem exacto_13_59 : pairOK_exacto t13 t59 = true :=
  HatP1.exacto_13_59
theorem exacto_13_60 : pairOK_exacto t13 t60 = true :=
  HatP1.exacto_13_60
theorem exacto_13_61 : pairOK_exacto t13 t61 = true :=
  HatP1.exacto_13_61
theorem exacto_13_62 : pairOK_exacto t13 t62 = true :=
  HatP1.exacto_13_62
theorem exacto_13_63 : pairOK_exacto t13 t63 = true :=
  HatP1.exacto_13_63
theorem exacto_13_64 : pairOK_exacto t13 t64 = true :=
  HatP1.exacto_13_64
theorem exacto_13_65 : pairOK_exacto t13 t65 = true :=
  HatP1.exacto_13_65
theorem exacto_13_66 : pairOK_exacto t13 t66 = true :=
  HatP1.exacto_13_66
theorem exacto_13_67 : pairOK_exacto t13 t67 = true :=
  HatP1.exacto_13_67
theorem exacto_13_68 : pairOK_exacto t13 t68 = true :=
  HatP1.exacto_13_68
theorem exacto_13_69 : pairOK_exacto t13 t69 = true :=
  HatP1.exacto_13_69
theorem exacto_13_70 : pairOK_exacto t13 t70 = true :=
  HatP1.exacto_13_70
theorem exacto_13_71 : pairOK_exacto t13 t71 = true :=
  HatP1.exacto_13_71
theorem exacto_13_72 : pairOK_exacto t13 t72 = true :=
  HatP1.exacto_13_72
theorem exacto_13_73 : pairOK_exacto t13 t73 = true :=
  HatP1.exacto_13_73
theorem exacto_13_74 : pairOK_exacto t13 t74 = true :=
  HatP1.exacto_13_74
theorem exacto_13_75 : pairOK_exacto t13 t75 = true :=
  HatP1.exacto_13_75
theorem exacto_13_76 : pairOK_exacto t13 t76 = true :=
  HatP1.exacto_13_76
theorem exacto_14_0 : pairOK_exacto t14 t0 = true :=
  HatP1.exacto_14_0
theorem exacto_14_1 : pairOK_exacto t14 t1 = true :=
  HatP1.exacto_14_1
theorem exacto_14_2 : pairOK_exacto t14 t2 = true :=
  HatP1.exacto_14_2
theorem exacto_14_3 : pairOK_exacto t14 t3 = true :=
  HatP1.exacto_14_3
theorem exacto_14_4 : pairOK_exacto t14 t4 = true :=
  HatP1.exacto_14_4
theorem exacto_14_5 : pairOK_exacto t14 t5 = true :=
  HatP1.exacto_14_5
theorem exacto_14_6 : pairOK_exacto t14 t6 = true :=
  HatP1.exacto_14_6
theorem exacto_14_7 : pairOK_exacto t14 t7 = true :=
  HatP1.exacto_14_7
theorem exacto_14_8 : pairOK_exacto t14 t8 = true :=
  HatP1.exacto_14_8
theorem exacto_14_9 : pairOK_exacto t14 t9 = true :=
  HatP1.exacto_14_9
theorem exacto_14_10 : pairOK_exacto t14 t10 = true :=
  HatP1.exacto_14_10
theorem exacto_14_11 : pairOK_exacto t14 t11 = true :=
  HatP1.exacto_14_11
theorem exacto_14_12 : pairOK_exacto t14 t12 = true :=
  HatP1.exacto_14_12
theorem exacto_14_13 : pairOK_exacto t14 t13 = true :=
  HatP1.exacto_14_13
theorem exacto_14_15 : pairOK_exacto t14 t15 = true :=
  HatP1.exacto_14_15
theorem exacto_14_16 : pairOK_exacto t14 t16 = true :=
  HatP1.exacto_14_16
theorem exacto_14_17 : pairOK_exacto t14 t17 = true :=
  HatP1.exacto_14_17
theorem exacto_14_18 : pairOK_exacto t14 t18 = true :=
  HatP1.exacto_14_18
theorem exacto_14_19 : pairOK_exacto t14 t19 = true :=
  HatP1.exacto_14_19
theorem exacto_14_20 : pairOK_exacto t14 t20 = true :=
  HatP1.exacto_14_20
theorem exacto_14_21 : pairOK_exacto t14 t21 = true :=
  HatP1.exacto_14_21
theorem exacto_14_22 : pairOK_exacto t14 t22 = true :=
  HatP1.exacto_14_22
theorem exacto_14_23 : pairOK_exacto t14 t23 = true :=
  HatP1.exacto_14_23
theorem exacto_14_24 : pairOK_exacto t14 t24 = true :=
  HatP1.exacto_14_24
theorem exacto_14_25 : pairOK_exacto t14 t25 = true :=
  HatP1.exacto_14_25
theorem exacto_14_26 : pairOK_exacto t14 t26 = true :=
  HatP1.exacto_14_26
theorem exacto_14_27 : pairOK_exacto t14 t27 = true :=
  HatP1.exacto_14_27
theorem exacto_14_28 : pairOK_exacto t14 t28 = true :=
  HatP1.exacto_14_28
theorem exacto_14_29 : pairOK_exacto t14 t29 = true :=
  HatP1.exacto_14_29
theorem exacto_14_30 : pairOK_exacto t14 t30 = true :=
  HatP1.exacto_14_30
theorem exacto_14_31 : pairOK_exacto t14 t31 = true :=
  HatP1.exacto_14_31
theorem exacto_14_32 : pairOK_exacto t14 t32 = true :=
  HatP1.exacto_14_32
theorem exacto_14_33 : pairOK_exacto t14 t33 = true :=
  HatP1.exacto_14_33
theorem exacto_14_34 : pairOK_exacto t14 t34 = true :=
  HatP1.exacto_14_34
theorem exacto_14_35 : pairOK_exacto t14 t35 = true :=
  HatP1.exacto_14_35
theorem exacto_14_36 : pairOK_exacto t14 t36 = true :=
  HatP1.exacto_14_36
theorem exacto_14_37 : pairOK_exacto t14 t37 = true :=
  HatP1.exacto_14_37
theorem exacto_14_38 : pairOK_exacto t14 t38 = true :=
  HatP1.exacto_14_38
theorem exacto_14_39 : pairOK_exacto t14 t39 = true :=
  HatP1.exacto_14_39
theorem exacto_14_40 : pairOK_exacto t14 t40 = true :=
  HatP1.exacto_14_40
theorem exacto_14_41 : pairOK_exacto t14 t41 = true :=
  HatP1.exacto_14_41
theorem exacto_14_42 : pairOK_exacto t14 t42 = true :=
  HatP1.exacto_14_42
theorem exacto_14_43 : pairOK_exacto t14 t43 = true :=
  HatP1.exacto_14_43
theorem exacto_14_44 : pairOK_exacto t14 t44 = true :=
  HatP1.exacto_14_44
theorem exacto_14_45 : pairOK_exacto t14 t45 = true :=
  HatP1.exacto_14_45
theorem exacto_14_46 : pairOK_exacto t14 t46 = true :=
  HatP1.exacto_14_46
theorem exacto_14_47 : pairOK_exacto t14 t47 = true :=
  HatP1.exacto_14_47
theorem exacto_14_48 : pairOK_exacto t14 t48 = true :=
  HatP1.exacto_14_48
theorem exacto_14_49 : pairOK_exacto t14 t49 = true :=
  HatP1.exacto_14_49
theorem exacto_14_50 : pairOK_exacto t14 t50 = true :=
  HatP1.exacto_14_50
theorem exacto_14_51 : pairOK_exacto t14 t51 = true :=
  HatP1.exacto_14_51
theorem exacto_14_52 : pairOK_exacto t14 t52 = true :=
  HatP1.exacto_14_52
theorem exacto_14_53 : pairOK_exacto t14 t53 = true :=
  HatP1.exacto_14_53
theorem exacto_14_54 : pairOK_exacto t14 t54 = true :=
  HatP1.exacto_14_54
theorem exacto_14_55 : pairOK_exacto t14 t55 = true :=
  HatP1.exacto_14_55
theorem exacto_14_56 : pairOK_exacto t14 t56 = true :=
  HatP1.exacto_14_56
theorem exacto_14_58 : pairOK_exacto t14 t58 = true :=
  HatP1.exacto_14_58
theorem exacto_14_59 : pairOK_exacto t14 t59 = true :=
  HatP1.exacto_14_59
theorem exacto_14_60 : pairOK_exacto t14 t60 = true :=
  HatP1.exacto_14_60
theorem exacto_14_61 : pairOK_exacto t14 t61 = true :=
  HatP1.exacto_14_61
theorem exacto_14_62 : pairOK_exacto t14 t62 = true :=
  HatP1.exacto_14_62
theorem exacto_14_63 : pairOK_exacto t14 t63 = true :=
  HatP1.exacto_14_63
theorem exacto_14_64 : pairOK_exacto t14 t64 = true :=
  HatP1.exacto_14_64
theorem exacto_14_65 : pairOK_exacto t14 t65 = true :=
  HatP1.exacto_14_65
theorem exacto_14_66 : pairOK_exacto t14 t66 = true :=
  HatP1.exacto_14_66
theorem exacto_14_67 : pairOK_exacto t14 t67 = true :=
  HatP1.exacto_14_67
theorem exacto_14_68 : pairOK_exacto t14 t68 = true :=
  HatP1.exacto_14_68
theorem exacto_14_69 : pairOK_exacto t14 t69 = true :=
  HatP1.exacto_14_69
theorem exacto_14_70 : pairOK_exacto t14 t70 = true :=
  HatP1.exacto_14_70
theorem exacto_14_71 : pairOK_exacto t14 t71 = true :=
  HatP1.exacto_14_71
theorem exacto_14_72 : pairOK_exacto t14 t72 = true :=
  HatP1.exacto_14_72
theorem exacto_14_73 : pairOK_exacto t14 t73 = true :=
  HatP1.exacto_14_73
theorem exacto_14_74 : pairOK_exacto t14 t74 = true :=
  HatP1.exacto_14_74
theorem exacto_14_75 : pairOK_exacto t14 t75 = true :=
  HatP1.exacto_14_75
theorem exacto_14_76 : pairOK_exacto t14 t76 = true :=
  HatP1.exacto_14_76
theorem exacto_15_0 : pairOK_exacto t15 t0 = true :=
  HatP1.exacto_15_0
theorem exacto_15_1 : pairOK_exacto t15 t1 = true :=
  HatP1.exacto_15_1
theorem exacto_15_2 : pairOK_exacto t15 t2 = true :=
  HatP1.exacto_15_2
theorem exacto_15_3 : pairOK_exacto t15 t3 = true :=
  HatP1.exacto_15_3
theorem exacto_15_4 : pairOK_exacto t15 t4 = true :=
  HatP1.exacto_15_4
theorem exacto_15_5 : pairOK_exacto t15 t5 = true :=
  HatP1.exacto_15_5
theorem exacto_15_6 : pairOK_exacto t15 t6 = true :=
  HatP1.exacto_15_6
theorem exacto_15_7 : pairOK_exacto t15 t7 = true :=
  HatP1.exacto_15_7
theorem exacto_15_8 : pairOK_exacto t15 t8 = true :=
  HatP1.exacto_15_8
theorem exacto_15_9 : pairOK_exacto t15 t9 = true :=
  HatP1.exacto_15_9
theorem exacto_15_10 : pairOK_exacto t15 t10 = true :=
  HatP1.exacto_15_10
theorem exacto_15_11 : pairOK_exacto t15 t11 = true :=
  HatP1.exacto_15_11
theorem exacto_15_12 : pairOK_exacto t15 t12 = true :=
  HatP1.exacto_15_12
theorem exacto_15_13 : pairOK_exacto t15 t13 = true :=
  HatP1.exacto_15_13
theorem exacto_15_14 : pairOK_exacto t15 t14 = true :=
  HatP1.exacto_15_14
theorem exacto_15_16 : pairOK_exacto t15 t16 = true :=
  HatP1.exacto_15_16
theorem exacto_15_17 : pairOK_exacto t15 t17 = true :=
  HatP1.exacto_15_17
theorem exacto_15_18 : pairOK_exacto t15 t18 = true :=
  HatP1.exacto_15_18
theorem exacto_15_19 : pairOK_exacto t15 t19 = true :=
  HatP1.exacto_15_19
theorem exacto_15_20 : pairOK_exacto t15 t20 = true :=
  HatP1.exacto_15_20
theorem exacto_15_21 : pairOK_exacto t15 t21 = true :=
  HatP1.exacto_15_21
theorem exacto_15_22 : pairOK_exacto t15 t22 = true :=
  HatP1.exacto_15_22
theorem exacto_15_23 : pairOK_exacto t15 t23 = true :=
  HatP1.exacto_15_23
theorem exacto_15_24 : pairOK_exacto t15 t24 = true :=
  HatP1.exacto_15_24
theorem exacto_15_25 : pairOK_exacto t15 t25 = true :=
  HatP1.exacto_15_25
theorem exacto_15_26 : pairOK_exacto t15 t26 = true :=
  HatP1.exacto_15_26
theorem exacto_15_27 : pairOK_exacto t15 t27 = true :=
  HatP1.exacto_15_27
theorem exacto_15_28 : pairOK_exacto t15 t28 = true :=
  HatP1.exacto_15_28
theorem exacto_15_29 : pairOK_exacto t15 t29 = true :=
  HatP1.exacto_15_29
theorem exacto_15_30 : pairOK_exacto t15 t30 = true :=
  HatP1.exacto_15_30
theorem exacto_15_31 : pairOK_exacto t15 t31 = true :=
  HatP1.exacto_15_31
theorem exacto_15_32 : pairOK_exacto t15 t32 = true :=
  HatP1.exacto_15_32
theorem exacto_15_33 : pairOK_exacto t15 t33 = true :=
  HatP1.exacto_15_33
theorem exacto_15_34 : pairOK_exacto t15 t34 = true :=
  HatP1.exacto_15_34
theorem exacto_15_35 : pairOK_exacto t15 t35 = true :=
  HatP1.exacto_15_35
theorem exacto_15_36 : pairOK_exacto t15 t36 = true :=
  HatP1.exacto_15_36
theorem exacto_15_37 : pairOK_exacto t15 t37 = true :=
  HatP1.exacto_15_37
theorem exacto_15_38 : pairOK_exacto t15 t38 = true :=
  HatP1.exacto_15_38
theorem exacto_15_39 : pairOK_exacto t15 t39 = true :=
  HatP1.exacto_15_39
theorem exacto_15_40 : pairOK_exacto t15 t40 = true :=
  HatP1.exacto_15_40
theorem exacto_15_41 : pairOK_exacto t15 t41 = true :=
  HatP1.exacto_15_41
theorem exacto_15_42 : pairOK_exacto t15 t42 = true :=
  HatP1.exacto_15_42
theorem exacto_15_43 : pairOK_exacto t15 t43 = true :=
  HatP1.exacto_15_43
theorem exacto_15_44 : pairOK_exacto t15 t44 = true :=
  HatP1.exacto_15_44
theorem exacto_15_45 : pairOK_exacto t15 t45 = true :=
  HatP1.exacto_15_45
theorem exacto_15_46 : pairOK_exacto t15 t46 = true :=
  HatP1.exacto_15_46
theorem exacto_15_47 : pairOK_exacto t15 t47 = true :=
  HatP1.exacto_15_47
theorem exacto_15_48 : pairOK_exacto t15 t48 = true :=
  HatP1.exacto_15_48
theorem exacto_15_49 : pairOK_exacto t15 t49 = true :=
  HatP1.exacto_15_49
theorem exacto_15_50 : pairOK_exacto t15 t50 = true :=
  HatP1.exacto_15_50
theorem exacto_15_51 : pairOK_exacto t15 t51 = true :=
  HatP1.exacto_15_51
theorem exacto_15_52 : pairOK_exacto t15 t52 = true :=
  HatP1.exacto_15_52
theorem exacto_15_53 : pairOK_exacto t15 t53 = true :=
  HatP1.exacto_15_53
theorem exacto_15_54 : pairOK_exacto t15 t54 = true :=
  HatP1.exacto_15_54
theorem exacto_15_55 : pairOK_exacto t15 t55 = true :=
  HatP1.exacto_15_55
theorem exacto_15_56 : pairOK_exacto t15 t56 = true :=
  HatP1.exacto_15_56
theorem exacto_15_58 : pairOK_exacto t15 t58 = true :=
  HatP1.exacto_15_58
theorem exacto_15_59 : pairOK_exacto t15 t59 = true :=
  HatP1.exacto_15_59
theorem exacto_15_60 : pairOK_exacto t15 t60 = true :=
  HatP1.exacto_15_60
theorem exacto_15_61 : pairOK_exacto t15 t61 = true :=
  HatP1.exacto_15_61
theorem exacto_15_62 : pairOK_exacto t15 t62 = true :=
  HatP1.exacto_15_62
theorem exacto_15_63 : pairOK_exacto t15 t63 = true :=
  HatP1.exacto_15_63
theorem exacto_15_64 : pairOK_exacto t15 t64 = true :=
  HatP1.exacto_15_64
theorem exacto_15_65 : pairOK_exacto t15 t65 = true :=
  HatP1.exacto_15_65
theorem exacto_15_66 : pairOK_exacto t15 t66 = true :=
  HatP1.exacto_15_66
theorem exacto_15_67 : pairOK_exacto t15 t67 = true :=
  HatP1.exacto_15_67
theorem exacto_15_68 : pairOK_exacto t15 t68 = true :=
  HatP1.exacto_15_68
theorem exacto_15_69 : pairOK_exacto t15 t69 = true :=
  HatP1.exacto_15_69
theorem exacto_15_70 : pairOK_exacto t15 t70 = true :=
  HatP1.exacto_15_70
theorem exacto_15_71 : pairOK_exacto t15 t71 = true :=
  HatP1.exacto_15_71
theorem exacto_15_72 : pairOK_exacto t15 t72 = true :=
  HatP1.exacto_15_72
theorem exacto_15_73 : pairOK_exacto t15 t73 = true :=
  HatP1.exacto_15_73
theorem exacto_15_74 : pairOK_exacto t15 t74 = true :=
  HatP1.exacto_15_74
theorem exacto_15_75 : pairOK_exacto t15 t75 = true :=
  HatP1.exacto_15_75
theorem exacto_15_76 : pairOK_exacto t15 t76 = true :=
  HatP1.exacto_15_76
theorem exacto_16_0 : pairOK_exacto t16 t0 = true :=
  HatP1.exacto_16_0
theorem exacto_16_1 : pairOK_exacto t16 t1 = true :=
  HatP1.exacto_16_1
theorem exacto_16_2 : pairOK_exacto t16 t2 = true :=
  HatP1.exacto_16_2
theorem exacto_16_3 : pairOK_exacto t16 t3 = true :=
  HatP1.exacto_16_3
theorem exacto_16_4 : pairOK_exacto t16 t4 = true :=
  HatP1.exacto_16_4
theorem exacto_16_5 : pairOK_exacto t16 t5 = true :=
  HatP1.exacto_16_5
theorem exacto_16_6 : pairOK_exacto t16 t6 = true :=
  HatP1.exacto_16_6
theorem exacto_16_7 : pairOK_exacto t16 t7 = true :=
  HatP1.exacto_16_7
theorem exacto_16_8 : pairOK_exacto t16 t8 = true :=
  HatP1.exacto_16_8
theorem exacto_16_9 : pairOK_exacto t16 t9 = true :=
  HatP1.exacto_16_9
theorem exacto_16_10 : pairOK_exacto t16 t10 = true :=
  HatP1.exacto_16_10
theorem exacto_16_11 : pairOK_exacto t16 t11 = true :=
  HatP1.exacto_16_11
theorem exacto_16_12 : pairOK_exacto t16 t12 = true :=
  HatP1.exacto_16_12
theorem exacto_16_13 : pairOK_exacto t16 t13 = true :=
  HatP1.exacto_16_13
theorem exacto_16_14 : pairOK_exacto t16 t14 = true :=
  HatP1.exacto_16_14
theorem exacto_16_15 : pairOK_exacto t16 t15 = true :=
  HatP1.exacto_16_15
theorem exacto_16_17 : pairOK_exacto t16 t17 = true :=
  HatP1.exacto_16_17
theorem exacto_16_18 : pairOK_exacto t16 t18 = true :=
  HatP1.exacto_16_18
theorem exacto_16_19 : pairOK_exacto t16 t19 = true :=
  HatP1.exacto_16_19
theorem exacto_16_20 : pairOK_exacto t16 t20 = true :=
  HatP1.exacto_16_20
theorem exacto_16_21 : pairOK_exacto t16 t21 = true :=
  HatP1.exacto_16_21
theorem exacto_16_22 : pairOK_exacto t16 t22 = true :=
  HatP1.exacto_16_22
theorem exacto_16_23 : pairOK_exacto t16 t23 = true :=
  HatP1.exacto_16_23
theorem exacto_16_24 : pairOK_exacto t16 t24 = true :=
  HatP1.exacto_16_24
theorem exacto_16_25 : pairOK_exacto t16 t25 = true :=
  HatP1.exacto_16_25
theorem exacto_16_26 : pairOK_exacto t16 t26 = true :=
  HatP1.exacto_16_26
theorem exacto_16_27 : pairOK_exacto t16 t27 = true :=
  HatP1.exacto_16_27
theorem exacto_16_28 : pairOK_exacto t16 t28 = true :=
  HatP1.exacto_16_28
theorem exacto_16_29 : pairOK_exacto t16 t29 = true :=
  HatP1.exacto_16_29
theorem exacto_16_30 : pairOK_exacto t16 t30 = true :=
  HatP1.exacto_16_30
theorem exacto_16_31 : pairOK_exacto t16 t31 = true :=
  HatP1.exacto_16_31
theorem exacto_16_32 : pairOK_exacto t16 t32 = true :=
  HatP1.exacto_16_32
theorem exacto_16_33 : pairOK_exacto t16 t33 = true :=
  HatP1.exacto_16_33
theorem exacto_16_34 : pairOK_exacto t16 t34 = true :=
  HatP1.exacto_16_34
theorem exacto_16_35 : pairOK_exacto t16 t35 = true :=
  HatP1.exacto_16_35
theorem exacto_16_36 : pairOK_exacto t16 t36 = true :=
  HatP1.exacto_16_36
theorem exacto_16_37 : pairOK_exacto t16 t37 = true :=
  HatP1.exacto_16_37
theorem exacto_16_38 : pairOK_exacto t16 t38 = true :=
  HatP1.exacto_16_38
theorem exacto_16_39 : pairOK_exacto t16 t39 = true :=
  HatP1.exacto_16_39
theorem exacto_16_40 : pairOK_exacto t16 t40 = true :=
  HatP1.exacto_16_40
theorem exacto_16_41 : pairOK_exacto t16 t41 = true :=
  HatP1.exacto_16_41
theorem exacto_16_42 : pairOK_exacto t16 t42 = true :=
  HatP1.exacto_16_42
theorem exacto_16_43 : pairOK_exacto t16 t43 = true :=
  HatP1.exacto_16_43
theorem exacto_16_44 : pairOK_exacto t16 t44 = true :=
  HatP1.exacto_16_44
theorem exacto_16_45 : pairOK_exacto t16 t45 = true :=
  HatP1.exacto_16_45
theorem exacto_16_46 : pairOK_exacto t16 t46 = true :=
  HatP1.exacto_16_46
theorem exacto_16_47 : pairOK_exacto t16 t47 = true :=
  HatP1.exacto_16_47
theorem exacto_16_48 : pairOK_exacto t16 t48 = true :=
  HatP1.exacto_16_48
theorem exacto_16_49 : pairOK_exacto t16 t49 = true :=
  HatP1.exacto_16_49
theorem exacto_16_50 : pairOK_exacto t16 t50 = true :=
  HatP1.exacto_16_50
theorem exacto_16_51 : pairOK_exacto t16 t51 = true :=
  HatP1.exacto_16_51
theorem exacto_16_52 : pairOK_exacto t16 t52 = true :=
  HatP1.exacto_16_52
theorem exacto_16_53 : pairOK_exacto t16 t53 = true :=
  HatP1.exacto_16_53
theorem exacto_16_54 : pairOK_exacto t16 t54 = true :=
  HatP1.exacto_16_54
theorem exacto_16_55 : pairOK_exacto t16 t55 = true :=
  HatP1.exacto_16_55
theorem exacto_16_56 : pairOK_exacto t16 t56 = true :=
  HatP1.exacto_16_56
theorem exacto_16_58 : pairOK_exacto t16 t58 = true :=
  HatP1.exacto_16_58
theorem exacto_16_59 : pairOK_exacto t16 t59 = true :=
  HatP1.exacto_16_59
theorem exacto_16_60 : pairOK_exacto t16 t60 = true :=
  HatP1.exacto_16_60
theorem exacto_16_61 : pairOK_exacto t16 t61 = true :=
  HatP1.exacto_16_61
theorem exacto_16_62 : pairOK_exacto t16 t62 = true :=
  HatP1.exacto_16_62
theorem exacto_16_63 : pairOK_exacto t16 t63 = true :=
  HatP1.exacto_16_63
theorem exacto_16_64 : pairOK_exacto t16 t64 = true :=
  HatP1.exacto_16_64
theorem exacto_16_65 : pairOK_exacto t16 t65 = true :=
  HatP1.exacto_16_65
theorem exacto_16_66 : pairOK_exacto t16 t66 = true :=
  HatP1.exacto_16_66
theorem exacto_16_67 : pairOK_exacto t16 t67 = true :=
  HatP1.exacto_16_67
theorem exacto_16_68 : pairOK_exacto t16 t68 = true :=
  HatP1.exacto_16_68
theorem exacto_16_69 : pairOK_exacto t16 t69 = true :=
  HatP1.exacto_16_69
theorem exacto_16_70 : pairOK_exacto t16 t70 = true :=
  HatP1.exacto_16_70
theorem exacto_16_71 : pairOK_exacto t16 t71 = true :=
  HatP1.exacto_16_71
theorem exacto_16_72 : pairOK_exacto t16 t72 = true :=
  HatP1.exacto_16_72
theorem exacto_16_73 : pairOK_exacto t16 t73 = true :=
  HatP1.exacto_16_73
theorem exacto_16_74 : pairOK_exacto t16 t74 = true :=
  HatP1.exacto_16_74
theorem exacto_16_75 : pairOK_exacto t16 t75 = true :=
  HatP1.exacto_16_75
theorem exacto_16_76 : pairOK_exacto t16 t76 = true :=
  HatP1.exacto_16_76
theorem exacto_17_0 : pairOK_exacto t17 t0 = true :=
  HatP1.exacto_17_0
theorem exacto_17_1 : pairOK_exacto t17 t1 = true :=
  HatP1.exacto_17_1
theorem exacto_17_2 : pairOK_exacto t17 t2 = true :=
  HatP1.exacto_17_2
theorem exacto_17_3 : pairOK_exacto t17 t3 = true :=
  HatP1.exacto_17_3
theorem exacto_17_4 : pairOK_exacto t17 t4 = true :=
  HatP1.exacto_17_4
theorem exacto_17_5 : pairOK_exacto t17 t5 = true :=
  HatP1.exacto_17_5
theorem exacto_17_6 : pairOK_exacto t17 t6 = true :=
  HatP1.exacto_17_6
theorem exacto_17_7 : pairOK_exacto t17 t7 = true :=
  HatP1.exacto_17_7
theorem exacto_17_8 : pairOK_exacto t17 t8 = true :=
  HatP1.exacto_17_8
theorem exacto_17_9 : pairOK_exacto t17 t9 = true :=
  HatP1.exacto_17_9
theorem exacto_17_10 : pairOK_exacto t17 t10 = true :=
  HatP1.exacto_17_10
theorem exacto_17_11 : pairOK_exacto t17 t11 = true :=
  HatP1.exacto_17_11
theorem exacto_17_12 : pairOK_exacto t17 t12 = true :=
  HatP1.exacto_17_12
theorem exacto_17_13 : pairOK_exacto t17 t13 = true :=
  HatP1.exacto_17_13
theorem exacto_17_14 : pairOK_exacto t17 t14 = true :=
  HatP1.exacto_17_14
theorem exacto_17_15 : pairOK_exacto t17 t15 = true :=
  HatP1.exacto_17_15
theorem exacto_17_16 : pairOK_exacto t17 t16 = true :=
  HatP1.exacto_17_16
theorem exacto_17_18 : pairOK_exacto t17 t18 = true :=
  HatP1.exacto_17_18
theorem exacto_17_19 : pairOK_exacto t17 t19 = true :=
  HatP1.exacto_17_19
theorem exacto_17_20 : pairOK_exacto t17 t20 = true :=
  HatP1.exacto_17_20
theorem exacto_17_21 : pairOK_exacto t17 t21 = true :=
  HatP1.exacto_17_21
theorem exacto_17_22 : pairOK_exacto t17 t22 = true :=
  HatP1.exacto_17_22
theorem exacto_17_23 : pairOK_exacto t17 t23 = true :=
  HatP1.exacto_17_23
theorem exacto_17_24 : pairOK_exacto t17 t24 = true :=
  HatP1.exacto_17_24
theorem exacto_17_25 : pairOK_exacto t17 t25 = true :=
  HatP1.exacto_17_25
theorem exacto_17_26 : pairOK_exacto t17 t26 = true :=
  HatP1.exacto_17_26
theorem exacto_17_27 : pairOK_exacto t17 t27 = true :=
  HatP1.exacto_17_27
theorem exacto_17_28 : pairOK_exacto t17 t28 = true :=
  HatP1.exacto_17_28
theorem exacto_17_29 : pairOK_exacto t17 t29 = true :=
  HatP1.exacto_17_29
theorem exacto_17_30 : pairOK_exacto t17 t30 = true :=
  HatP1.exacto_17_30
theorem exacto_17_31 : pairOK_exacto t17 t31 = true :=
  HatP1.exacto_17_31
theorem exacto_17_32 : pairOK_exacto t17 t32 = true :=
  HatP1.exacto_17_32
theorem exacto_17_33 : pairOK_exacto t17 t33 = true :=
  HatP1.exacto_17_33
theorem exacto_17_34 : pairOK_exacto t17 t34 = true :=
  HatP1.exacto_17_34
theorem exacto_17_35 : pairOK_exacto t17 t35 = true :=
  HatP1.exacto_17_35
theorem exacto_17_36 : pairOK_exacto t17 t36 = true :=
  HatP1.exacto_17_36
theorem exacto_17_37 : pairOK_exacto t17 t37 = true :=
  HatP1.exacto_17_37
theorem exacto_17_38 : pairOK_exacto t17 t38 = true :=
  HatP1.exacto_17_38
theorem exacto_17_39 : pairOK_exacto t17 t39 = true :=
  HatP1.exacto_17_39
theorem exacto_17_40 : pairOK_exacto t17 t40 = true :=
  HatP1.exacto_17_40
theorem exacto_17_41 : pairOK_exacto t17 t41 = true :=
  HatP1.exacto_17_41
theorem exacto_17_42 : pairOK_exacto t17 t42 = true :=
  HatP1.exacto_17_42
theorem exacto_17_43 : pairOK_exacto t17 t43 = true :=
  HatP1.exacto_17_43
theorem exacto_17_44 : pairOK_exacto t17 t44 = true :=
  HatP1.exacto_17_44
theorem exacto_17_45 : pairOK_exacto t17 t45 = true :=
  HatP1.exacto_17_45
theorem exacto_17_46 : pairOK_exacto t17 t46 = true :=
  HatP1.exacto_17_46
theorem exacto_17_47 : pairOK_exacto t17 t47 = true :=
  HatP1.exacto_17_47
theorem exacto_17_48 : pairOK_exacto t17 t48 = true :=
  HatP1.exacto_17_48
theorem exacto_17_49 : pairOK_exacto t17 t49 = true :=
  HatP1.exacto_17_49
theorem exacto_17_50 : pairOK_exacto t17 t50 = true :=
  HatP1.exacto_17_50
theorem exacto_17_51 : pairOK_exacto t17 t51 = true :=
  HatP1.exacto_17_51
theorem exacto_17_52 : pairOK_exacto t17 t52 = true :=
  HatP1.exacto_17_52
theorem exacto_17_53 : pairOK_exacto t17 t53 = true :=
  HatP1.exacto_17_53
theorem exacto_17_54 : pairOK_exacto t17 t54 = true :=
  HatP1.exacto_17_54
theorem exacto_17_55 : pairOK_exacto t17 t55 = true :=
  HatP1.exacto_17_55
theorem exacto_17_56 : pairOK_exacto t17 t56 = true :=
  HatP1.exacto_17_56
theorem exacto_17_58 : pairOK_exacto t17 t58 = true :=
  HatP1.exacto_17_58
theorem exacto_17_59 : pairOK_exacto t17 t59 = true :=
  HatP1.exacto_17_59
theorem exacto_17_60 : pairOK_exacto t17 t60 = true :=
  HatP1.exacto_17_60
theorem exacto_17_61 : pairOK_exacto t17 t61 = true :=
  HatP1.exacto_17_61
theorem exacto_17_62 : pairOK_exacto t17 t62 = true :=
  HatP1.exacto_17_62
theorem exacto_17_63 : pairOK_exacto t17 t63 = true :=
  HatP1.exacto_17_63
theorem exacto_17_64 : pairOK_exacto t17 t64 = true :=
  HatP1.exacto_17_64
theorem exacto_17_65 : pairOK_exacto t17 t65 = true :=
  HatP1.exacto_17_65
theorem exacto_17_66 : pairOK_exacto t17 t66 = true :=
  HatP1.exacto_17_66
theorem exacto_17_67 : pairOK_exacto t17 t67 = true :=
  HatP1.exacto_17_67
theorem exacto_17_68 : pairOK_exacto t17 t68 = true :=
  HatP1.exacto_17_68
theorem exacto_17_69 : pairOK_exacto t17 t69 = true :=
  HatP1.exacto_17_69
theorem exacto_17_70 : pairOK_exacto t17 t70 = true :=
  HatP1.exacto_17_70
theorem exacto_17_71 : pairOK_exacto t17 t71 = true :=
  HatP1.exacto_17_71
theorem exacto_17_72 : pairOK_exacto t17 t72 = true :=
  HatP1.exacto_17_72
theorem exacto_17_73 : pairOK_exacto t17 t73 = true :=
  HatP1.exacto_17_73
theorem exacto_17_74 : pairOK_exacto t17 t74 = true :=
  HatP1.exacto_17_74
theorem exacto_17_75 : pairOK_exacto t17 t75 = true :=
  HatP1.exacto_17_75
theorem exacto_17_76 : pairOK_exacto t17 t76 = true :=
  HatP1.exacto_17_76
theorem exacto_18_0 : pairOK_exacto t18 t0 = true :=
  HatP1.exacto_18_0
theorem exacto_18_1 : pairOK_exacto t18 t1 = true :=
  HatP1.exacto_18_1
theorem exacto_18_2 : pairOK_exacto t18 t2 = true :=
  HatP1.exacto_18_2
theorem exacto_18_3 : pairOK_exacto t18 t3 = true :=
  HatP1.exacto_18_3
theorem exacto_18_4 : pairOK_exacto t18 t4 = true :=
  HatP1.exacto_18_4
theorem exacto_18_5 : pairOK_exacto t18 t5 = true :=
  HatP1.exacto_18_5
theorem exacto_18_6 : pairOK_exacto t18 t6 = true :=
  HatP1.exacto_18_6
theorem exacto_18_7 : pairOK_exacto t18 t7 = true :=
  HatP1.exacto_18_7
theorem exacto_18_8 : pairOK_exacto t18 t8 = true :=
  HatP1.exacto_18_8
theorem exacto_18_9 : pairOK_exacto t18 t9 = true :=
  HatP1.exacto_18_9
theorem exacto_18_10 : pairOK_exacto t18 t10 = true :=
  HatP1.exacto_18_10
theorem exacto_18_11 : pairOK_exacto t18 t11 = true :=
  HatP1.exacto_18_11
theorem exacto_18_12 : pairOK_exacto t18 t12 = true :=
  HatP1.exacto_18_12
theorem exacto_18_13 : pairOK_exacto t18 t13 = true :=
  HatP1.exacto_18_13
theorem exacto_18_14 : pairOK_exacto t18 t14 = true :=
  HatP1.exacto_18_14
theorem exacto_18_15 : pairOK_exacto t18 t15 = true :=
  HatP1.exacto_18_15
theorem exacto_18_16 : pairOK_exacto t18 t16 = true :=
  HatP1.exacto_18_16
theorem exacto_18_17 : pairOK_exacto t18 t17 = true :=
  HatP1.exacto_18_17
theorem exacto_18_19 : pairOK_exacto t18 t19 = true :=
  HatP1.exacto_18_19
theorem exacto_18_20 : pairOK_exacto t18 t20 = true :=
  HatP1.exacto_18_20
theorem exacto_18_21 : pairOK_exacto t18 t21 = true :=
  HatP1.exacto_18_21
theorem exacto_18_22 : pairOK_exacto t18 t22 = true :=
  HatP1.exacto_18_22
theorem exacto_18_23 : pairOK_exacto t18 t23 = true :=
  HatP1.exacto_18_23
theorem exacto_18_24 : pairOK_exacto t18 t24 = true :=
  HatP1.exacto_18_24
theorem exacto_18_25 : pairOK_exacto t18 t25 = true :=
  HatP1.exacto_18_25
theorem exacto_18_26 : pairOK_exacto t18 t26 = true :=
  HatP1.exacto_18_26
theorem exacto_18_27 : pairOK_exacto t18 t27 = true :=
  HatP1.exacto_18_27
theorem exacto_18_28 : pairOK_exacto t18 t28 = true :=
  HatP1.exacto_18_28
theorem exacto_18_29 : pairOK_exacto t18 t29 = true :=
  HatP1.exacto_18_29
theorem exacto_18_30 : pairOK_exacto t18 t30 = true :=
  HatP1.exacto_18_30
theorem exacto_18_31 : pairOK_exacto t18 t31 = true :=
  HatP1.exacto_18_31
theorem exacto_18_32 : pairOK_exacto t18 t32 = true :=
  HatP1.exacto_18_32
theorem exacto_18_33 : pairOK_exacto t18 t33 = true :=
  HatP1.exacto_18_33
theorem exacto_18_34 : pairOK_exacto t18 t34 = true :=
  HatP1.exacto_18_34
theorem exacto_18_35 : pairOK_exacto t18 t35 = true :=
  HatP1.exacto_18_35
theorem exacto_18_36 : pairOK_exacto t18 t36 = true :=
  HatP1.exacto_18_36
theorem exacto_18_37 : pairOK_exacto t18 t37 = true :=
  HatP1.exacto_18_37
theorem exacto_18_38 : pairOK_exacto t18 t38 = true :=
  HatP1.exacto_18_38
theorem exacto_18_39 : pairOK_exacto t18 t39 = true :=
  HatP1.exacto_18_39
theorem exacto_18_40 : pairOK_exacto t18 t40 = true :=
  HatP1.exacto_18_40
theorem exacto_18_41 : pairOK_exacto t18 t41 = true :=
  HatP1.exacto_18_41
theorem exacto_18_42 : pairOK_exacto t18 t42 = true :=
  HatP1.exacto_18_42
theorem exacto_18_43 : pairOK_exacto t18 t43 = true :=
  HatP1.exacto_18_43
theorem exacto_18_44 : pairOK_exacto t18 t44 = true :=
  HatP1.exacto_18_44
theorem exacto_18_45 : pairOK_exacto t18 t45 = true :=
  HatP1.exacto_18_45
theorem exacto_18_46 : pairOK_exacto t18 t46 = true :=
  HatP1.exacto_18_46
theorem exacto_18_47 : pairOK_exacto t18 t47 = true :=
  HatP1.exacto_18_47
theorem exacto_18_48 : pairOK_exacto t18 t48 = true :=
  HatP1.exacto_18_48
theorem exacto_18_49 : pairOK_exacto t18 t49 = true :=
  HatP1.exacto_18_49
theorem exacto_18_50 : pairOK_exacto t18 t50 = true :=
  HatP1.exacto_18_50
theorem exacto_18_51 : pairOK_exacto t18 t51 = true :=
  HatP1.exacto_18_51
theorem exacto_18_52 : pairOK_exacto t18 t52 = true :=
  HatP1.exacto_18_52
theorem exacto_18_53 : pairOK_exacto t18 t53 = true :=
  HatP1.exacto_18_53
theorem exacto_18_54 : pairOK_exacto t18 t54 = true :=
  HatP1.exacto_18_54
theorem exacto_18_55 : pairOK_exacto t18 t55 = true :=
  HatP1.exacto_18_55
theorem exacto_18_56 : pairOK_exacto t18 t56 = true :=
  HatP1.exacto_18_56
theorem exacto_18_58 : pairOK_exacto t18 t58 = true :=
  HatP1.exacto_18_58
theorem exacto_18_59 : pairOK_exacto t18 t59 = true :=
  HatP1.exacto_18_59
theorem exacto_18_60 : pairOK_exacto t18 t60 = true :=
  HatP1.exacto_18_60
theorem exacto_18_61 : pairOK_exacto t18 t61 = true :=
  HatP1.exacto_18_61
theorem exacto_18_62 : pairOK_exacto t18 t62 = true :=
  HatP1.exacto_18_62
theorem exacto_18_63 : pairOK_exacto t18 t63 = true :=
  HatP1.exacto_18_63
theorem exacto_18_64 : pairOK_exacto t18 t64 = true :=
  HatP1.exacto_18_64
theorem exacto_18_65 : pairOK_exacto t18 t65 = true :=
  HatP1.exacto_18_65
theorem exacto_18_66 : pairOK_exacto t18 t66 = true :=
  HatP1.exacto_18_66
theorem exacto_18_67 : pairOK_exacto t18 t67 = true :=
  HatP1.exacto_18_67
theorem exacto_18_68 : pairOK_exacto t18 t68 = true :=
  HatP1.exacto_18_68
theorem exacto_18_69 : pairOK_exacto t18 t69 = true :=
  HatP1.exacto_18_69
theorem exacto_18_70 : pairOK_exacto t18 t70 = true :=
  HatP1.exacto_18_70
theorem exacto_18_71 : pairOK_exacto t18 t71 = true :=
  HatP1.exacto_18_71
theorem exacto_18_72 : pairOK_exacto t18 t72 = true :=
  HatP1.exacto_18_72
theorem exacto_18_73 : pairOK_exacto t18 t73 = true :=
  HatP1.exacto_18_73
theorem exacto_18_74 : pairOK_exacto t18 t74 = true :=
  HatP1.exacto_18_74
theorem exacto_18_75 : pairOK_exacto t18 t75 = true :=
  HatP1.exacto_18_75
theorem exacto_18_76 : pairOK_exacto t18 t76 = true :=
  HatP1.exacto_18_76
theorem exacto_19_0 : pairOK_exacto t19 t0 = true :=
  HatP1.exacto_19_0
theorem exacto_19_1 : pairOK_exacto t19 t1 = true :=
  HatP1.exacto_19_1
theorem exacto_19_2 : pairOK_exacto t19 t2 = true :=
  HatP1.exacto_19_2
theorem exacto_19_3 : pairOK_exacto t19 t3 = true :=
  HatP1.exacto_19_3
theorem exacto_19_4 : pairOK_exacto t19 t4 = true :=
  HatP1.exacto_19_4
theorem exacto_19_5 : pairOK_exacto t19 t5 = true :=
  HatP1.exacto_19_5
theorem exacto_19_6 : pairOK_exacto t19 t6 = true :=
  HatP1.exacto_19_6
theorem exacto_19_7 : pairOK_exacto t19 t7 = true :=
  HatP1.exacto_19_7
theorem exacto_19_8 : pairOK_exacto t19 t8 = true :=
  HatP1.exacto_19_8
theorem exacto_19_9 : pairOK_exacto t19 t9 = true :=
  HatP1.exacto_19_9
theorem exacto_19_10 : pairOK_exacto t19 t10 = true :=
  HatP1.exacto_19_10
theorem exacto_19_11 : pairOK_exacto t19 t11 = true :=
  HatP1.exacto_19_11
theorem exacto_19_12 : pairOK_exacto t19 t12 = true :=
  HatP1.exacto_19_12
theorem exacto_19_13 : pairOK_exacto t19 t13 = true :=
  HatP1.exacto_19_13
theorem exacto_19_14 : pairOK_exacto t19 t14 = true :=
  HatP1.exacto_19_14
theorem exacto_19_15 : pairOK_exacto t19 t15 = true :=
  HatP1.exacto_19_15
theorem exacto_19_16 : pairOK_exacto t19 t16 = true :=
  HatP1.exacto_19_16
theorem exacto_19_17 : pairOK_exacto t19 t17 = true :=
  HatP1.exacto_19_17
theorem exacto_19_18 : pairOK_exacto t19 t18 = true :=
  HatP1.exacto_19_18
theorem exacto_19_20 : pairOK_exacto t19 t20 = true :=
  HatP1.exacto_19_20
theorem exacto_19_21 : pairOK_exacto t19 t21 = true :=
  HatP1.exacto_19_21
theorem exacto_19_22 : pairOK_exacto t19 t22 = true :=
  HatP1.exacto_19_22
theorem exacto_19_23 : pairOK_exacto t19 t23 = true :=
  HatP1.exacto_19_23
theorem exacto_19_24 : pairOK_exacto t19 t24 = true :=
  HatP1.exacto_19_24
theorem exacto_19_25 : pairOK_exacto t19 t25 = true :=
  HatP1.exacto_19_25
theorem exacto_19_26 : pairOK_exacto t19 t26 = true :=
  HatP1.exacto_19_26
theorem exacto_19_27 : pairOK_exacto t19 t27 = true :=
  HatP1.exacto_19_27
theorem exacto_19_28 : pairOK_exacto t19 t28 = true :=
  HatP1.exacto_19_28
theorem exacto_19_29 : pairOK_exacto t19 t29 = true :=
  HatP1.exacto_19_29
theorem exacto_19_30 : pairOK_exacto t19 t30 = true :=
  HatP1.exacto_19_30
theorem exacto_19_31 : pairOK_exacto t19 t31 = true :=
  HatP1.exacto_19_31
theorem exacto_19_32 : pairOK_exacto t19 t32 = true :=
  HatP1.exacto_19_32
theorem exacto_19_33 : pairOK_exacto t19 t33 = true :=
  HatP1.exacto_19_33
theorem exacto_19_34 : pairOK_exacto t19 t34 = true :=
  HatP1.exacto_19_34
theorem exacto_19_35 : pairOK_exacto t19 t35 = true :=
  HatP1.exacto_19_35
theorem exacto_19_36 : pairOK_exacto t19 t36 = true :=
  HatP1.exacto_19_36
theorem exacto_19_37 : pairOK_exacto t19 t37 = true :=
  HatP1.exacto_19_37
theorem exacto_19_38 : pairOK_exacto t19 t38 = true :=
  HatP1.exacto_19_38
theorem exacto_19_39 : pairOK_exacto t19 t39 = true :=
  HatP1.exacto_19_39
theorem exacto_19_40 : pairOK_exacto t19 t40 = true :=
  HatP1.exacto_19_40
theorem exacto_19_41 : pairOK_exacto t19 t41 = true :=
  HatP1.exacto_19_41
theorem exacto_19_42 : pairOK_exacto t19 t42 = true :=
  HatP1.exacto_19_42
theorem exacto_19_43 : pairOK_exacto t19 t43 = true :=
  HatP1.exacto_19_43
theorem exacto_19_44 : pairOK_exacto t19 t44 = true :=
  HatP1.exacto_19_44
theorem exacto_19_45 : pairOK_exacto t19 t45 = true :=
  HatP1.exacto_19_45
theorem exacto_19_46 : pairOK_exacto t19 t46 = true :=
  HatP1.exacto_19_46
theorem exacto_19_47 : pairOK_exacto t19 t47 = true :=
  HatP1.exacto_19_47
theorem exacto_19_48 : pairOK_exacto t19 t48 = true :=
  HatP1.exacto_19_48
theorem exacto_19_49 : pairOK_exacto t19 t49 = true :=
  HatP1.exacto_19_49
theorem exacto_19_50 : pairOK_exacto t19 t50 = true :=
  HatP1.exacto_19_50
theorem exacto_19_51 : pairOK_exacto t19 t51 = true :=
  HatP1.exacto_19_51
theorem exacto_19_52 : pairOK_exacto t19 t52 = true :=
  HatP1.exacto_19_52
theorem exacto_19_53 : pairOK_exacto t19 t53 = true :=
  HatP1.exacto_19_53
theorem exacto_19_54 : pairOK_exacto t19 t54 = true :=
  HatP1.exacto_19_54
theorem exacto_19_55 : pairOK_exacto t19 t55 = true :=
  HatP1.exacto_19_55
theorem exacto_19_56 : pairOK_exacto t19 t56 = true :=
  HatP1.exacto_19_56
theorem exacto_19_58 : pairOK_exacto t19 t58 = true :=
  HatP1.exacto_19_58
theorem exacto_19_59 : pairOK_exacto t19 t59 = true :=
  HatP1.exacto_19_59
theorem exacto_19_60 : pairOK_exacto t19 t60 = true :=
  HatP1.exacto_19_60
theorem exacto_19_61 : pairOK_exacto t19 t61 = true :=
  HatP1.exacto_19_61
theorem exacto_19_62 : pairOK_exacto t19 t62 = true :=
  HatP1.exacto_19_62
theorem exacto_19_63 : pairOK_exacto t19 t63 = true :=
  HatP1.exacto_19_63
theorem exacto_19_64 : pairOK_exacto t19 t64 = true :=
  HatP1.exacto_19_64
theorem exacto_19_65 : pairOK_exacto t19 t65 = true :=
  HatP1.exacto_19_65
theorem exacto_19_66 : pairOK_exacto t19 t66 = true :=
  HatP1.exacto_19_66
theorem exacto_19_67 : pairOK_exacto t19 t67 = true :=
  HatP1.exacto_19_67
theorem exacto_19_68 : pairOK_exacto t19 t68 = true :=
  HatP1.exacto_19_68
theorem exacto_19_69 : pairOK_exacto t19 t69 = true :=
  HatP1.exacto_19_69
theorem exacto_19_70 : pairOK_exacto t19 t70 = true :=
  HatP1.exacto_19_70
theorem exacto_19_71 : pairOK_exacto t19 t71 = true :=
  HatP1.exacto_19_71
theorem exacto_19_72 : pairOK_exacto t19 t72 = true :=
  HatP1.exacto_19_72
theorem exacto_19_73 : pairOK_exacto t19 t73 = true :=
  HatP1.exacto_19_73
theorem exacto_19_74 : pairOK_exacto t19 t74 = true :=
  HatP1.exacto_19_74
theorem exacto_19_75 : pairOK_exacto t19 t75 = true :=
  HatP1.exacto_19_75
theorem exacto_19_76 : pairOK_exacto t19 t76 = true :=
  HatP1.exacto_19_76
theorem exacto_20_0 : pairOK_exacto t20 t0 = true :=
  HatP1.exacto_20_0
theorem exacto_20_1 : pairOK_exacto t20 t1 = true :=
  HatP1.exacto_20_1
theorem exacto_20_2 : pairOK_exacto t20 t2 = true :=
  HatP1.exacto_20_2
theorem exacto_20_3 : pairOK_exacto t20 t3 = true :=
  HatP1.exacto_20_3
theorem exacto_20_4 : pairOK_exacto t20 t4 = true :=
  HatP1.exacto_20_4
theorem exacto_20_5 : pairOK_exacto t20 t5 = true :=
  HatP1.exacto_20_5
theorem exacto_20_6 : pairOK_exacto t20 t6 = true :=
  HatP1.exacto_20_6
theorem exacto_20_7 : pairOK_exacto t20 t7 = true :=
  HatP1.exacto_20_7
theorem exacto_20_8 : pairOK_exacto t20 t8 = true :=
  HatP1.exacto_20_8
theorem exacto_20_9 : pairOK_exacto t20 t9 = true :=
  HatP1.exacto_20_9
theorem exacto_20_10 : pairOK_exacto t20 t10 = true :=
  HatP1.exacto_20_10
theorem exacto_20_11 : pairOK_exacto t20 t11 = true :=
  HatP1.exacto_20_11
theorem exacto_20_12 : pairOK_exacto t20 t12 = true :=
  HatP1.exacto_20_12
theorem exacto_20_13 : pairOK_exacto t20 t13 = true :=
  HatP1.exacto_20_13
theorem exacto_20_14 : pairOK_exacto t20 t14 = true :=
  HatP1.exacto_20_14
theorem exacto_20_15 : pairOK_exacto t20 t15 = true :=
  HatP1.exacto_20_15
theorem exacto_20_16 : pairOK_exacto t20 t16 = true :=
  HatP1.exacto_20_16
theorem exacto_20_17 : pairOK_exacto t20 t17 = true :=
  HatP1.exacto_20_17
theorem exacto_20_18 : pairOK_exacto t20 t18 = true :=
  HatP1.exacto_20_18
theorem exacto_20_19 : pairOK_exacto t20 t19 = true :=
  HatP1.exacto_20_19
theorem exacto_20_21 : pairOK_exacto t20 t21 = true :=
  HatP1.exacto_20_21
theorem exacto_20_22 : pairOK_exacto t20 t22 = true :=
  HatP1.exacto_20_22
theorem exacto_20_23 : pairOK_exacto t20 t23 = true :=
  HatP1.exacto_20_23
theorem exacto_20_24 : pairOK_exacto t20 t24 = true :=
  HatP1.exacto_20_24
theorem exacto_20_25 : pairOK_exacto t20 t25 = true :=
  HatP1.exacto_20_25
theorem exacto_20_26 : pairOK_exacto t20 t26 = true :=
  HatP1.exacto_20_26
theorem exacto_20_27 : pairOK_exacto t20 t27 = true :=
  HatP1.exacto_20_27
theorem exacto_20_28 : pairOK_exacto t20 t28 = true :=
  HatP1.exacto_20_28
theorem exacto_20_29 : pairOK_exacto t20 t29 = true :=
  HatP1.exacto_20_29
theorem exacto_20_30 : pairOK_exacto t20 t30 = true :=
  HatP1.exacto_20_30
theorem exacto_20_31 : pairOK_exacto t20 t31 = true :=
  HatP1.exacto_20_31
theorem exacto_20_32 : pairOK_exacto t20 t32 = true :=
  HatP1.exacto_20_32
theorem exacto_20_33 : pairOK_exacto t20 t33 = true :=
  HatP1.exacto_20_33
theorem exacto_20_34 : pairOK_exacto t20 t34 = true :=
  HatP1.exacto_20_34
theorem exacto_20_35 : pairOK_exacto t20 t35 = true :=
  HatP1.exacto_20_35
theorem exacto_20_36 : pairOK_exacto t20 t36 = true :=
  HatP1.exacto_20_36
theorem exacto_20_37 : pairOK_exacto t20 t37 = true :=
  HatP1.exacto_20_37
theorem exacto_20_38 : pairOK_exacto t20 t38 = true :=
  HatP1.exacto_20_38
theorem exacto_20_39 : pairOK_exacto t20 t39 = true :=
  HatP1.exacto_20_39
theorem exacto_20_40 : pairOK_exacto t20 t40 = true :=
  HatP1.exacto_20_40
theorem exacto_20_41 : pairOK_exacto t20 t41 = true :=
  HatP1.exacto_20_41
theorem exacto_20_42 : pairOK_exacto t20 t42 = true :=
  HatP1.exacto_20_42
theorem exacto_20_43 : pairOK_exacto t20 t43 = true :=
  HatP1.exacto_20_43
theorem exacto_20_44 : pairOK_exacto t20 t44 = true :=
  HatP1.exacto_20_44
theorem exacto_20_45 : pairOK_exacto t20 t45 = true :=
  HatP1.exacto_20_45
theorem exacto_20_46 : pairOK_exacto t20 t46 = true :=
  HatP1.exacto_20_46
theorem exacto_20_47 : pairOK_exacto t20 t47 = true :=
  HatP1.exacto_20_47
theorem exacto_20_48 : pairOK_exacto t20 t48 = true :=
  HatP1.exacto_20_48
theorem exacto_20_49 : pairOK_exacto t20 t49 = true :=
  HatP1.exacto_20_49
theorem exacto_20_50 : pairOK_exacto t20 t50 = true :=
  HatP1.exacto_20_50
theorem exacto_20_51 : pairOK_exacto t20 t51 = true :=
  HatP1.exacto_20_51
theorem exacto_20_52 : pairOK_exacto t20 t52 = true :=
  HatP1.exacto_20_52
theorem exacto_20_53 : pairOK_exacto t20 t53 = true :=
  HatP1.exacto_20_53
theorem exacto_20_54 : pairOK_exacto t20 t54 = true :=
  HatP1.exacto_20_54
theorem exacto_20_55 : pairOK_exacto t20 t55 = true :=
  HatP1.exacto_20_55
theorem exacto_20_56 : pairOK_exacto t20 t56 = true :=
  HatP1.exacto_20_56
theorem exacto_20_58 : pairOK_exacto t20 t58 = true :=
  HatP1.exacto_20_58
theorem exacto_20_59 : pairOK_exacto t20 t59 = true :=
  HatP1.exacto_20_59
theorem exacto_20_60 : pairOK_exacto t20 t60 = true :=
  HatP1.exacto_20_60
theorem exacto_20_61 : pairOK_exacto t20 t61 = true :=
  HatP1.exacto_20_61
theorem exacto_20_62 : pairOK_exacto t20 t62 = true :=
  HatP1.exacto_20_62
theorem exacto_20_63 : pairOK_exacto t20 t63 = true :=
  HatP1.exacto_20_63
theorem exacto_20_64 : pairOK_exacto t20 t64 = true :=
  HatP1.exacto_20_64
theorem exacto_20_65 : pairOK_exacto t20 t65 = true :=
  HatP1.exacto_20_65
theorem exacto_20_66 : pairOK_exacto t20 t66 = true :=
  HatP1.exacto_20_66
theorem exacto_20_67 : pairOK_exacto t20 t67 = true :=
  HatP1.exacto_20_67
theorem exacto_20_68 : pairOK_exacto t20 t68 = true :=
  HatP1.exacto_20_68
theorem exacto_20_69 : pairOK_exacto t20 t69 = true :=
  HatP1.exacto_20_69
theorem exacto_20_70 : pairOK_exacto t20 t70 = true :=
  HatP1.exacto_20_70
theorem exacto_20_71 : pairOK_exacto t20 t71 = true :=
  HatP1.exacto_20_71
theorem exacto_20_72 : pairOK_exacto t20 t72 = true :=
  HatP1.exacto_20_72
theorem exacto_20_73 : pairOK_exacto t20 t73 = true :=
  HatP1.exacto_20_73
theorem exacto_20_74 : pairOK_exacto t20 t74 = true :=
  HatP1.exacto_20_74
theorem exacto_20_75 : pairOK_exacto t20 t75 = true :=
  HatP1.exacto_20_75
theorem exacto_20_76 : pairOK_exacto t20 t76 = true :=
  HatP1.exacto_20_76
theorem exacto_21_0 : pairOK_exacto t21 t0 = true :=
  HatP1.exacto_21_0
theorem exacto_21_1 : pairOK_exacto t21 t1 = true :=
  HatP1.exacto_21_1
theorem exacto_21_2 : pairOK_exacto t21 t2 = true :=
  HatP1.exacto_21_2
theorem exacto_21_3 : pairOK_exacto t21 t3 = true :=
  HatP1.exacto_21_3
theorem exacto_21_4 : pairOK_exacto t21 t4 = true :=
  HatP1.exacto_21_4
theorem exacto_21_5 : pairOK_exacto t21 t5 = true :=
  HatP1.exacto_21_5
theorem exacto_21_6 : pairOK_exacto t21 t6 = true :=
  HatP1.exacto_21_6
theorem exacto_21_7 : pairOK_exacto t21 t7 = true :=
  HatP1.exacto_21_7
theorem exacto_21_8 : pairOK_exacto t21 t8 = true :=
  HatP1.exacto_21_8
theorem exacto_21_9 : pairOK_exacto t21 t9 = true :=
  HatP1.exacto_21_9
theorem exacto_21_10 : pairOK_exacto t21 t10 = true :=
  HatP1.exacto_21_10
theorem exacto_21_11 : pairOK_exacto t21 t11 = true :=
  HatP1.exacto_21_11
theorem exacto_21_12 : pairOK_exacto t21 t12 = true :=
  HatP1.exacto_21_12
theorem exacto_21_13 : pairOK_exacto t21 t13 = true :=
  HatP1.exacto_21_13
theorem exacto_21_14 : pairOK_exacto t21 t14 = true :=
  HatP1.exacto_21_14
theorem exacto_21_15 : pairOK_exacto t21 t15 = true :=
  HatP1.exacto_21_15
theorem exacto_21_16 : pairOK_exacto t21 t16 = true :=
  HatP1.exacto_21_16
theorem exacto_21_17 : pairOK_exacto t21 t17 = true :=
  HatP1.exacto_21_17
theorem exacto_21_18 : pairOK_exacto t21 t18 = true :=
  HatP1.exacto_21_18
theorem exacto_21_19 : pairOK_exacto t21 t19 = true :=
  HatP1.exacto_21_19
theorem exacto_21_20 : pairOK_exacto t21 t20 = true :=
  HatP1.exacto_21_20
theorem exacto_21_22 : pairOK_exacto t21 t22 = true :=
  HatP1.exacto_21_22
theorem exacto_21_23 : pairOK_exacto t21 t23 = true :=
  HatP1.exacto_21_23
theorem exacto_21_24 : pairOK_exacto t21 t24 = true :=
  HatP1.exacto_21_24
theorem exacto_21_25 : pairOK_exacto t21 t25 = true :=
  HatP1.exacto_21_25
theorem exacto_21_26 : pairOK_exacto t21 t26 = true :=
  HatP1.exacto_21_26
theorem exacto_21_27 : pairOK_exacto t21 t27 = true :=
  HatP1.exacto_21_27
theorem exacto_21_28 : pairOK_exacto t21 t28 = true :=
  HatP1.exacto_21_28
theorem exacto_21_29 : pairOK_exacto t21 t29 = true :=
  HatP1.exacto_21_29
theorem exacto_21_30 : pairOK_exacto t21 t30 = true :=
  HatP1.exacto_21_30
theorem exacto_21_31 : pairOK_exacto t21 t31 = true :=
  HatP1.exacto_21_31
theorem exacto_21_32 : pairOK_exacto t21 t32 = true :=
  HatP1.exacto_21_32
theorem exacto_21_33 : pairOK_exacto t21 t33 = true :=
  HatP1.exacto_21_33
theorem exacto_21_34 : pairOK_exacto t21 t34 = true :=
  HatP1.exacto_21_34
theorem exacto_21_35 : pairOK_exacto t21 t35 = true :=
  HatP1.exacto_21_35
theorem exacto_21_36 : pairOK_exacto t21 t36 = true :=
  HatP1.exacto_21_36
theorem exacto_21_37 : pairOK_exacto t21 t37 = true :=
  HatP1.exacto_21_37
theorem exacto_21_38 : pairOK_exacto t21 t38 = true :=
  HatP1.exacto_21_38
theorem exacto_21_39 : pairOK_exacto t21 t39 = true :=
  HatP1.exacto_21_39
theorem exacto_21_40 : pairOK_exacto t21 t40 = true :=
  HatP1.exacto_21_40
theorem exacto_21_41 : pairOK_exacto t21 t41 = true :=
  HatP1.exacto_21_41
theorem exacto_21_42 : pairOK_exacto t21 t42 = true :=
  HatP1.exacto_21_42
theorem exacto_21_43 : pairOK_exacto t21 t43 = true :=
  HatP1.exacto_21_43
theorem exacto_21_44 : pairOK_exacto t21 t44 = true :=
  HatP1.exacto_21_44
theorem exacto_21_45 : pairOK_exacto t21 t45 = true :=
  HatP1.exacto_21_45
theorem exacto_21_46 : pairOK_exacto t21 t46 = true :=
  HatP1.exacto_21_46
theorem exacto_21_47 : pairOK_exacto t21 t47 = true :=
  HatP1.exacto_21_47
theorem exacto_21_48 : pairOK_exacto t21 t48 = true :=
  HatP1.exacto_21_48
theorem exacto_21_49 : pairOK_exacto t21 t49 = true :=
  HatP1.exacto_21_49
theorem exacto_21_50 : pairOK_exacto t21 t50 = true :=
  HatP1.exacto_21_50
theorem exacto_21_51 : pairOK_exacto t21 t51 = true :=
  HatP1.exacto_21_51
theorem exacto_21_52 : pairOK_exacto t21 t52 = true :=
  HatP1.exacto_21_52
theorem exacto_21_53 : pairOK_exacto t21 t53 = true :=
  HatP1.exacto_21_53
theorem exacto_21_54 : pairOK_exacto t21 t54 = true :=
  HatP1.exacto_21_54
theorem exacto_21_55 : pairOK_exacto t21 t55 = true :=
  HatP1.exacto_21_55
theorem exacto_21_56 : pairOK_exacto t21 t56 = true :=
  HatP1.exacto_21_56
theorem exacto_21_58 : pairOK_exacto t21 t58 = true :=
  HatP1.exacto_21_58
theorem exacto_21_59 : pairOK_exacto t21 t59 = true :=
  HatP1.exacto_21_59
theorem exacto_21_60 : pairOK_exacto t21 t60 = true :=
  HatP1.exacto_21_60
theorem exacto_21_61 : pairOK_exacto t21 t61 = true :=
  HatP1.exacto_21_61
theorem exacto_21_62 : pairOK_exacto t21 t62 = true :=
  HatP1.exacto_21_62
theorem exacto_21_63 : pairOK_exacto t21 t63 = true :=
  HatP1.exacto_21_63
theorem exacto_21_64 : pairOK_exacto t21 t64 = true :=
  HatP1.exacto_21_64
theorem exacto_21_65 : pairOK_exacto t21 t65 = true :=
  HatP1.exacto_21_65
theorem exacto_21_66 : pairOK_exacto t21 t66 = true :=
  HatP1.exacto_21_66
theorem exacto_21_67 : pairOK_exacto t21 t67 = true :=
  HatP1.exacto_21_67
theorem exacto_21_68 : pairOK_exacto t21 t68 = true :=
  HatP1.exacto_21_68
theorem exacto_21_69 : pairOK_exacto t21 t69 = true :=
  HatP1.exacto_21_69
theorem exacto_21_70 : pairOK_exacto t21 t70 = true :=
  HatP1.exacto_21_70
theorem exacto_21_71 : pairOK_exacto t21 t71 = true :=
  HatP1.exacto_21_71
theorem exacto_21_72 : pairOK_exacto t21 t72 = true :=
  HatP1.exacto_21_72
theorem exacto_21_73 : pairOK_exacto t21 t73 = true :=
  HatP1.exacto_21_73
theorem exacto_21_74 : pairOK_exacto t21 t74 = true :=
  HatP1.exacto_21_74
theorem exacto_21_75 : pairOK_exacto t21 t75 = true :=
  HatP1.exacto_21_75
theorem exacto_21_76 : pairOK_exacto t21 t76 = true :=
  HatP1.exacto_21_76
theorem exacto_22_0 : pairOK_exacto t22 t0 = true :=
  HatP1.exacto_22_0
theorem exacto_22_1 : pairOK_exacto t22 t1 = true :=
  HatP1.exacto_22_1
theorem exacto_22_2 : pairOK_exacto t22 t2 = true :=
  HatP1.exacto_22_2
theorem exacto_22_3 : pairOK_exacto t22 t3 = true :=
  HatP1.exacto_22_3
theorem exacto_22_4 : pairOK_exacto t22 t4 = true :=
  HatP1.exacto_22_4
theorem exacto_22_5 : pairOK_exacto t22 t5 = true :=
  HatP1.exacto_22_5
theorem exacto_22_6 : pairOK_exacto t22 t6 = true :=
  HatP1.exacto_22_6
theorem exacto_22_7 : pairOK_exacto t22 t7 = true :=
  HatP1.exacto_22_7
theorem exacto_22_8 : pairOK_exacto t22 t8 = true :=
  HatP1.exacto_22_8
theorem exacto_22_9 : pairOK_exacto t22 t9 = true :=
  HatP1.exacto_22_9
theorem exacto_22_10 : pairOK_exacto t22 t10 = true :=
  HatP1.exacto_22_10
theorem exacto_22_11 : pairOK_exacto t22 t11 = true :=
  HatP1.exacto_22_11
theorem exacto_22_12 : pairOK_exacto t22 t12 = true :=
  HatP1.exacto_22_12
theorem exacto_22_13 : pairOK_exacto t22 t13 = true :=
  HatP1.exacto_22_13
theorem exacto_22_14 : pairOK_exacto t22 t14 = true :=
  HatP1.exacto_22_14
theorem exacto_22_15 : pairOK_exacto t22 t15 = true :=
  HatP1.exacto_22_15
theorem exacto_22_16 : pairOK_exacto t22 t16 = true :=
  HatP1.exacto_22_16
theorem exacto_22_17 : pairOK_exacto t22 t17 = true :=
  HatP1.exacto_22_17
theorem exacto_22_18 : pairOK_exacto t22 t18 = true :=
  HatP1.exacto_22_18
theorem exacto_22_19 : pairOK_exacto t22 t19 = true :=
  HatP1.exacto_22_19
theorem exacto_22_20 : pairOK_exacto t22 t20 = true :=
  HatP1.exacto_22_20
theorem exacto_22_21 : pairOK_exacto t22 t21 = true :=
  HatP1.exacto_22_21
theorem exacto_22_23 : pairOK_exacto t22 t23 = true :=
  HatP1.exacto_22_23
theorem exacto_22_24 : pairOK_exacto t22 t24 = true :=
  HatP1.exacto_22_24
theorem exacto_22_25 : pairOK_exacto t22 t25 = true :=
  HatP1.exacto_22_25
theorem exacto_22_26 : pairOK_exacto t22 t26 = true :=
  HatP1.exacto_22_26
theorem exacto_22_27 : pairOK_exacto t22 t27 = true :=
  HatP1.exacto_22_27
theorem exacto_22_28 : pairOK_exacto t22 t28 = true :=
  HatP1.exacto_22_28
theorem exacto_22_29 : pairOK_exacto t22 t29 = true :=
  HatP1.exacto_22_29
theorem exacto_22_30 : pairOK_exacto t22 t30 = true :=
  HatP1.exacto_22_30
theorem exacto_22_31 : pairOK_exacto t22 t31 = true :=
  HatP1.exacto_22_31
theorem exacto_22_32 : pairOK_exacto t22 t32 = true :=
  HatP1.exacto_22_32
theorem exacto_22_33 : pairOK_exacto t22 t33 = true :=
  HatP1.exacto_22_33
theorem exacto_22_34 : pairOK_exacto t22 t34 = true :=
  HatP1.exacto_22_34
theorem exacto_22_35 : pairOK_exacto t22 t35 = true :=
  HatP1.exacto_22_35
theorem exacto_22_36 : pairOK_exacto t22 t36 = true :=
  HatP1.exacto_22_36
theorem exacto_22_37 : pairOK_exacto t22 t37 = true :=
  HatP1.exacto_22_37
theorem exacto_22_38 : pairOK_exacto t22 t38 = true :=
  HatP1.exacto_22_38
theorem exacto_22_39 : pairOK_exacto t22 t39 = true :=
  HatP1.exacto_22_39
theorem exacto_22_40 : pairOK_exacto t22 t40 = true :=
  HatP1.exacto_22_40
theorem exacto_22_41 : pairOK_exacto t22 t41 = true :=
  HatP1.exacto_22_41
theorem exacto_22_42 : pairOK_exacto t22 t42 = true :=
  HatP1.exacto_22_42
theorem exacto_22_43 : pairOK_exacto t22 t43 = true :=
  HatP1.exacto_22_43
theorem exacto_22_44 : pairOK_exacto t22 t44 = true :=
  HatP1.exacto_22_44
theorem exacto_22_45 : pairOK_exacto t22 t45 = true :=
  HatP1.exacto_22_45
theorem exacto_22_46 : pairOK_exacto t22 t46 = true :=
  HatP1.exacto_22_46
theorem exacto_22_47 : pairOK_exacto t22 t47 = true :=
  HatP1.exacto_22_47
theorem exacto_22_48 : pairOK_exacto t22 t48 = true :=
  HatP1.exacto_22_48
theorem exacto_22_49 : pairOK_exacto t22 t49 = true :=
  HatP1.exacto_22_49
theorem exacto_22_50 : pairOK_exacto t22 t50 = true :=
  HatP1.exacto_22_50
theorem exacto_22_51 : pairOK_exacto t22 t51 = true :=
  HatP1.exacto_22_51
theorem exacto_22_52 : pairOK_exacto t22 t52 = true :=
  HatP1.exacto_22_52
theorem exacto_22_53 : pairOK_exacto t22 t53 = true :=
  HatP1.exacto_22_53
theorem exacto_22_54 : pairOK_exacto t22 t54 = true :=
  HatP1.exacto_22_54
theorem exacto_22_55 : pairOK_exacto t22 t55 = true :=
  HatP1.exacto_22_55
theorem exacto_22_56 : pairOK_exacto t22 t56 = true :=
  HatP1.exacto_22_56
theorem exacto_22_58 : pairOK_exacto t22 t58 = true :=
  HatP1.exacto_22_58
theorem exacto_22_59 : pairOK_exacto t22 t59 = true :=
  HatP1.exacto_22_59
theorem exacto_22_60 : pairOK_exacto t22 t60 = true :=
  HatP1.exacto_22_60
theorem exacto_22_61 : pairOK_exacto t22 t61 = true :=
  HatP1.exacto_22_61
theorem exacto_22_62 : pairOK_exacto t22 t62 = true :=
  HatP1.exacto_22_62
theorem exacto_22_63 : pairOK_exacto t22 t63 = true :=
  HatP1.exacto_22_63
theorem exacto_22_64 : pairOK_exacto t22 t64 = true :=
  HatP1.exacto_22_64
theorem exacto_22_65 : pairOK_exacto t22 t65 = true :=
  HatP1.exacto_22_65
theorem exacto_22_66 : pairOK_exacto t22 t66 = true :=
  HatP1.exacto_22_66
theorem exacto_22_67 : pairOK_exacto t22 t67 = true :=
  HatP1.exacto_22_67
theorem exacto_22_68 : pairOK_exacto t22 t68 = true :=
  HatP1.exacto_22_68
theorem exacto_22_69 : pairOK_exacto t22 t69 = true :=
  HatP1.exacto_22_69
theorem exacto_22_70 : pairOK_exacto t22 t70 = true :=
  HatP1.exacto_22_70
theorem exacto_22_71 : pairOK_exacto t22 t71 = true :=
  HatP1.exacto_22_71
theorem exacto_22_72 : pairOK_exacto t22 t72 = true :=
  HatP1.exacto_22_72
theorem exacto_22_73 : pairOK_exacto t22 t73 = true :=
  HatP1.exacto_22_73
theorem exacto_22_74 : pairOK_exacto t22 t74 = true :=
  HatP1.exacto_22_74
theorem exacto_22_75 : pairOK_exacto t22 t75 = true :=
  HatP1.exacto_22_75
theorem exacto_22_76 : pairOK_exacto t22 t76 = true :=
  HatP1.exacto_22_76
theorem exacto_23_0 : pairOK_exacto t23 t0 = true :=
  HatP1.exacto_23_0
theorem exacto_23_1 : pairOK_exacto t23 t1 = true :=
  HatP1.exacto_23_1
theorem exacto_23_2 : pairOK_exacto t23 t2 = true :=
  HatP1.exacto_23_2
theorem exacto_23_3 : pairOK_exacto t23 t3 = true :=
  HatP1.exacto_23_3
theorem exacto_23_4 : pairOK_exacto t23 t4 = true :=
  HatP1.exacto_23_4
theorem exacto_23_5 : pairOK_exacto t23 t5 = true :=
  HatP1.exacto_23_5
theorem exacto_23_6 : pairOK_exacto t23 t6 = true :=
  HatP1.exacto_23_6
theorem exacto_23_7 : pairOK_exacto t23 t7 = true :=
  HatP1.exacto_23_7
theorem exacto_23_8 : pairOK_exacto t23 t8 = true :=
  HatP1.exacto_23_8
theorem exacto_23_9 : pairOK_exacto t23 t9 = true :=
  HatP1.exacto_23_9
theorem exacto_23_10 : pairOK_exacto t23 t10 = true :=
  HatP1.exacto_23_10
theorem exacto_23_11 : pairOK_exacto t23 t11 = true :=
  HatP1.exacto_23_11
theorem exacto_23_12 : pairOK_exacto t23 t12 = true :=
  HatP1.exacto_23_12
theorem exacto_23_13 : pairOK_exacto t23 t13 = true :=
  HatP1.exacto_23_13
theorem exacto_23_14 : pairOK_exacto t23 t14 = true :=
  HatP1.exacto_23_14
theorem exacto_23_15 : pairOK_exacto t23 t15 = true :=
  HatP1.exacto_23_15
theorem exacto_23_16 : pairOK_exacto t23 t16 = true :=
  HatP1.exacto_23_16
theorem exacto_23_17 : pairOK_exacto t23 t17 = true :=
  HatP1.exacto_23_17
theorem exacto_23_18 : pairOK_exacto t23 t18 = true :=
  HatP1.exacto_23_18
theorem exacto_23_19 : pairOK_exacto t23 t19 = true :=
  HatP1.exacto_23_19
theorem exacto_23_20 : pairOK_exacto t23 t20 = true :=
  HatP1.exacto_23_20
theorem exacto_23_21 : pairOK_exacto t23 t21 = true :=
  HatP1.exacto_23_21
theorem exacto_23_22 : pairOK_exacto t23 t22 = true :=
  HatP1.exacto_23_22
theorem exacto_23_24 : pairOK_exacto t23 t24 = true :=
  HatP1.exacto_23_24
theorem exacto_23_25 : pairOK_exacto t23 t25 = true :=
  HatP1.exacto_23_25
theorem exacto_23_26 : pairOK_exacto t23 t26 = true :=
  HatP1.exacto_23_26
theorem exacto_23_27 : pairOK_exacto t23 t27 = true :=
  HatP1.exacto_23_27
theorem exacto_23_28 : pairOK_exacto t23 t28 = true :=
  HatP1.exacto_23_28
theorem exacto_23_29 : pairOK_exacto t23 t29 = true :=
  HatP1.exacto_23_29
theorem exacto_23_30 : pairOK_exacto t23 t30 = true :=
  HatP1.exacto_23_30
theorem exacto_23_31 : pairOK_exacto t23 t31 = true :=
  HatP1.exacto_23_31
theorem exacto_23_32 : pairOK_exacto t23 t32 = true :=
  HatP1.exacto_23_32
theorem exacto_23_33 : pairOK_exacto t23 t33 = true :=
  HatP1.exacto_23_33
theorem exacto_23_34 : pairOK_exacto t23 t34 = true :=
  HatP1.exacto_23_34
theorem exacto_23_35 : pairOK_exacto t23 t35 = true :=
  HatP1.exacto_23_35
theorem exacto_23_36 : pairOK_exacto t23 t36 = true :=
  HatP1.exacto_23_36
theorem exacto_23_37 : pairOK_exacto t23 t37 = true :=
  HatP1.exacto_23_37
theorem exacto_23_38 : pairOK_exacto t23 t38 = true :=
  HatP1.exacto_23_38
theorem exacto_23_39 : pairOK_exacto t23 t39 = true :=
  HatP1.exacto_23_39
theorem exacto_23_40 : pairOK_exacto t23 t40 = true :=
  HatP1.exacto_23_40
theorem exacto_23_41 : pairOK_exacto t23 t41 = true :=
  HatP1.exacto_23_41
theorem exacto_23_42 : pairOK_exacto t23 t42 = true :=
  HatP1.exacto_23_42
theorem exacto_23_43 : pairOK_exacto t23 t43 = true :=
  HatP1.exacto_23_43
theorem exacto_23_44 : pairOK_exacto t23 t44 = true :=
  HatP1.exacto_23_44
theorem exacto_23_45 : pairOK_exacto t23 t45 = true :=
  HatP1.exacto_23_45
theorem exacto_23_46 : pairOK_exacto t23 t46 = true :=
  HatP1.exacto_23_46
theorem exacto_23_47 : pairOK_exacto t23 t47 = true :=
  HatP1.exacto_23_47
theorem exacto_23_48 : pairOK_exacto t23 t48 = true :=
  HatP1.exacto_23_48
theorem exacto_23_49 : pairOK_exacto t23 t49 = true :=
  HatP1.exacto_23_49
theorem exacto_23_50 : pairOK_exacto t23 t50 = true :=
  HatP1.exacto_23_50
theorem exacto_23_51 : pairOK_exacto t23 t51 = true :=
  HatP1.exacto_23_51
theorem exacto_23_52 : pairOK_exacto t23 t52 = true :=
  HatP1.exacto_23_52
theorem exacto_23_53 : pairOK_exacto t23 t53 = true :=
  HatP1.exacto_23_53
theorem exacto_23_54 : pairOK_exacto t23 t54 = true :=
  HatP1.exacto_23_54
theorem exacto_23_55 : pairOK_exacto t23 t55 = true :=
  HatP1.exacto_23_55
theorem exacto_23_56 : pairOK_exacto t23 t56 = true :=
  HatP1.exacto_23_56
theorem exacto_23_58 : pairOK_exacto t23 t58 = true :=
  HatP1.exacto_23_58
theorem exacto_23_59 : pairOK_exacto t23 t59 = true :=
  HatP1.exacto_23_59
theorem exacto_23_60 : pairOK_exacto t23 t60 = true :=
  HatP1.exacto_23_60
theorem exacto_23_61 : pairOK_exacto t23 t61 = true :=
  HatP1.exacto_23_61
theorem exacto_23_62 : pairOK_exacto t23 t62 = true :=
  HatP1.exacto_23_62
theorem exacto_23_63 : pairOK_exacto t23 t63 = true :=
  HatP1.exacto_23_63
theorem exacto_23_64 : pairOK_exacto t23 t64 = true :=
  HatP1.exacto_23_64
theorem exacto_23_65 : pairOK_exacto t23 t65 = true :=
  HatP1.exacto_23_65
theorem exacto_23_66 : pairOK_exacto t23 t66 = true :=
  HatP1.exacto_23_66
theorem exacto_23_67 : pairOK_exacto t23 t67 = true :=
  HatP1.exacto_23_67
theorem exacto_23_68 : pairOK_exacto t23 t68 = true :=
  HatP1.exacto_23_68
theorem exacto_23_69 : pairOK_exacto t23 t69 = true :=
  HatP1.exacto_23_69
theorem exacto_23_70 : pairOK_exacto t23 t70 = true :=
  HatP1.exacto_23_70
theorem exacto_23_71 : pairOK_exacto t23 t71 = true :=
  HatP1.exacto_23_71
theorem exacto_23_72 : pairOK_exacto t23 t72 = true :=
  HatP1.exacto_23_72
theorem exacto_23_73 : pairOK_exacto t23 t73 = true :=
  HatP1.exacto_23_73
theorem exacto_23_74 : pairOK_exacto t23 t74 = true :=
  HatP1.exacto_23_74
theorem exacto_23_75 : pairOK_exacto t23 t75 = true :=
  HatP1.exacto_23_75
theorem exacto_23_76 : pairOK_exacto t23 t76 = true :=
  HatP1.exacto_23_76
theorem exacto_24_0 : pairOK_exacto t24 t0 = true :=
  HatP1.exacto_24_0
theorem exacto_24_1 : pairOK_exacto t24 t1 = true :=
  HatP1.exacto_24_1
theorem exacto_24_2 : pairOK_exacto t24 t2 = true :=
  HatP1.exacto_24_2
theorem exacto_24_3 : pairOK_exacto t24 t3 = true :=
  HatP1.exacto_24_3
theorem exacto_24_4 : pairOK_exacto t24 t4 = true :=
  HatP1.exacto_24_4
theorem exacto_24_5 : pairOK_exacto t24 t5 = true :=
  HatP1.exacto_24_5
theorem exacto_24_6 : pairOK_exacto t24 t6 = true :=
  HatP1.exacto_24_6
theorem exacto_24_7 : pairOK_exacto t24 t7 = true :=
  HatP1.exacto_24_7
theorem exacto_24_8 : pairOK_exacto t24 t8 = true :=
  HatP1.exacto_24_8
theorem exacto_24_9 : pairOK_exacto t24 t9 = true :=
  HatP1.exacto_24_9
theorem exacto_24_10 : pairOK_exacto t24 t10 = true :=
  HatP1.exacto_24_10
theorem exacto_24_11 : pairOK_exacto t24 t11 = true :=
  HatP1.exacto_24_11
theorem exacto_24_12 : pairOK_exacto t24 t12 = true :=
  HatP1.exacto_24_12
theorem exacto_24_13 : pairOK_exacto t24 t13 = true :=
  HatP1.exacto_24_13
theorem exacto_24_14 : pairOK_exacto t24 t14 = true :=
  HatP1.exacto_24_14
theorem exacto_24_15 : pairOK_exacto t24 t15 = true :=
  HatP1.exacto_24_15
theorem exacto_24_16 : pairOK_exacto t24 t16 = true :=
  HatP1.exacto_24_16
theorem exacto_24_17 : pairOK_exacto t24 t17 = true :=
  HatP1.exacto_24_17
theorem exacto_24_18 : pairOK_exacto t24 t18 = true :=
  HatP1.exacto_24_18
theorem exacto_24_19 : pairOK_exacto t24 t19 = true :=
  HatP1.exacto_24_19
theorem exacto_24_20 : pairOK_exacto t24 t20 = true :=
  HatP1.exacto_24_20
theorem exacto_24_21 : pairOK_exacto t24 t21 = true :=
  HatP1.exacto_24_21
theorem exacto_24_22 : pairOK_exacto t24 t22 = true :=
  HatP1.exacto_24_22
theorem exacto_24_23 : pairOK_exacto t24 t23 = true :=
  HatP1.exacto_24_23
theorem exacto_24_25 : pairOK_exacto t24 t25 = true :=
  HatP1.exacto_24_25
theorem exacto_24_26 : pairOK_exacto t24 t26 = true :=
  HatP1.exacto_24_26
theorem exacto_24_27 : pairOK_exacto t24 t27 = true :=
  HatP1.exacto_24_27
theorem exacto_24_28 : pairOK_exacto t24 t28 = true :=
  HatP1.exacto_24_28
theorem exacto_24_29 : pairOK_exacto t24 t29 = true :=
  HatP1.exacto_24_29
theorem exacto_24_30 : pairOK_exacto t24 t30 = true :=
  HatP1.exacto_24_30
theorem exacto_24_31 : pairOK_exacto t24 t31 = true :=
  HatP1.exacto_24_31
theorem exacto_24_32 : pairOK_exacto t24 t32 = true :=
  HatP1.exacto_24_32
theorem exacto_24_33 : pairOK_exacto t24 t33 = true :=
  HatP1.exacto_24_33
theorem exacto_24_34 : pairOK_exacto t24 t34 = true :=
  HatP1.exacto_24_34
theorem exacto_24_35 : pairOK_exacto t24 t35 = true :=
  HatP1.exacto_24_35
theorem exacto_24_36 : pairOK_exacto t24 t36 = true :=
  HatP1.exacto_24_36
theorem exacto_24_37 : pairOK_exacto t24 t37 = true :=
  HatP1.exacto_24_37
theorem exacto_24_38 : pairOK_exacto t24 t38 = true :=
  HatP1.exacto_24_38
theorem exacto_24_39 : pairOK_exacto t24 t39 = true :=
  HatP1.exacto_24_39
theorem exacto_24_40 : pairOK_exacto t24 t40 = true :=
  HatP1.exacto_24_40
theorem exacto_24_41 : pairOK_exacto t24 t41 = true :=
  HatP1.exacto_24_41
theorem exacto_24_42 : pairOK_exacto t24 t42 = true :=
  HatP1.exacto_24_42
theorem exacto_24_43 : pairOK_exacto t24 t43 = true :=
  HatP1.exacto_24_43
theorem exacto_24_44 : pairOK_exacto t24 t44 = true :=
  HatP1.exacto_24_44
theorem exacto_24_45 : pairOK_exacto t24 t45 = true :=
  HatP1.exacto_24_45
theorem exacto_24_46 : pairOK_exacto t24 t46 = true :=
  HatP1.exacto_24_46
theorem exacto_24_47 : pairOK_exacto t24 t47 = true :=
  HatP1.exacto_24_47
theorem exacto_24_48 : pairOK_exacto t24 t48 = true :=
  HatP1.exacto_24_48
theorem exacto_24_49 : pairOK_exacto t24 t49 = true :=
  HatP1.exacto_24_49
theorem exacto_24_50 : pairOK_exacto t24 t50 = true :=
  HatP1.exacto_24_50
theorem exacto_24_51 : pairOK_exacto t24 t51 = true :=
  HatP1.exacto_24_51
theorem exacto_24_52 : pairOK_exacto t24 t52 = true :=
  HatP1.exacto_24_52
theorem exacto_24_53 : pairOK_exacto t24 t53 = true :=
  HatP1.exacto_24_53
theorem exacto_24_54 : pairOK_exacto t24 t54 = true :=
  HatP1.exacto_24_54
theorem exacto_24_55 : pairOK_exacto t24 t55 = true :=
  HatP1.exacto_24_55
theorem exacto_24_56 : pairOK_exacto t24 t56 = true :=
  HatP1.exacto_24_56
theorem exacto_24_58 : pairOK_exacto t24 t58 = true :=
  HatP1.exacto_24_58
theorem exacto_24_59 : pairOK_exacto t24 t59 = true :=
  HatP1.exacto_24_59
theorem exacto_24_60 : pairOK_exacto t24 t60 = true :=
  HatP1.exacto_24_60
theorem exacto_24_61 : pairOK_exacto t24 t61 = true :=
  HatP1.exacto_24_61
theorem exacto_24_62 : pairOK_exacto t24 t62 = true :=
  HatP1.exacto_24_62
theorem exacto_24_63 : pairOK_exacto t24 t63 = true :=
  HatP1.exacto_24_63
theorem exacto_24_64 : pairOK_exacto t24 t64 = true :=
  HatP1.exacto_24_64
theorem exacto_24_65 : pairOK_exacto t24 t65 = true :=
  HatP1.exacto_24_65
theorem exacto_24_66 : pairOK_exacto t24 t66 = true :=
  HatP1.exacto_24_66
theorem exacto_24_67 : pairOK_exacto t24 t67 = true :=
  HatP1.exacto_24_67
theorem exacto_24_68 : pairOK_exacto t24 t68 = true :=
  HatP1.exacto_24_68
theorem exacto_24_69 : pairOK_exacto t24 t69 = true :=
  HatP1.exacto_24_69
theorem exacto_24_70 : pairOK_exacto t24 t70 = true :=
  HatP1.exacto_24_70
theorem exacto_24_71 : pairOK_exacto t24 t71 = true :=
  HatP1.exacto_24_71
theorem exacto_24_72 : pairOK_exacto t24 t72 = true :=
  HatP1.exacto_24_72
theorem exacto_24_73 : pairOK_exacto t24 t73 = true :=
  HatP1.exacto_24_73
theorem exacto_24_74 : pairOK_exacto t24 t74 = true :=
  HatP1.exacto_24_74
theorem exacto_24_75 : pairOK_exacto t24 t75 = true :=
  HatP1.exacto_24_75
theorem exacto_24_76 : pairOK_exacto t24 t76 = true :=
  HatP1.exacto_24_76
theorem exacto_25_0 : pairOK_exacto t25 t0 = true :=
  HatP1.exacto_25_0
theorem exacto_25_1 : pairOK_exacto t25 t1 = true :=
  HatP1.exacto_25_1
theorem exacto_25_2 : pairOK_exacto t25 t2 = true :=
  HatP1.exacto_25_2
theorem exacto_25_3 : pairOK_exacto t25 t3 = true :=
  HatP1.exacto_25_3
theorem exacto_25_4 : pairOK_exacto t25 t4 = true :=
  HatP1.exacto_25_4
theorem exacto_25_5 : pairOK_exacto t25 t5 = true :=
  HatP1.exacto_25_5
theorem exacto_25_6 : pairOK_exacto t25 t6 = true :=
  HatP1.exacto_25_6
theorem exacto_25_7 : pairOK_exacto t25 t7 = true :=
  HatP1.exacto_25_7
theorem exacto_25_8 : pairOK_exacto t25 t8 = true :=
  HatP1.exacto_25_8
theorem exacto_25_9 : pairOK_exacto t25 t9 = true :=
  HatP1.exacto_25_9
theorem exacto_25_10 : pairOK_exacto t25 t10 = true :=
  HatP1.exacto_25_10
theorem exacto_25_11 : pairOK_exacto t25 t11 = true :=
  HatP1.exacto_25_11
theorem exacto_25_12 : pairOK_exacto t25 t12 = true :=
  HatP1.exacto_25_12
theorem exacto_25_13 : pairOK_exacto t25 t13 = true :=
  HatP1.exacto_25_13
theorem exacto_25_14 : pairOK_exacto t25 t14 = true :=
  HatP1.exacto_25_14
theorem exacto_25_15 : pairOK_exacto t25 t15 = true :=
  HatP1.exacto_25_15
theorem exacto_25_16 : pairOK_exacto t25 t16 = true :=
  HatP1.exacto_25_16
theorem exacto_25_17 : pairOK_exacto t25 t17 = true :=
  HatP1.exacto_25_17
theorem exacto_25_18 : pairOK_exacto t25 t18 = true :=
  HatP1.exacto_25_18
theorem exacto_25_19 : pairOK_exacto t25 t19 = true :=
  HatP1.exacto_25_19
theorem exacto_25_20 : pairOK_exacto t25 t20 = true :=
  HatP1.exacto_25_20
theorem exacto_25_21 : pairOK_exacto t25 t21 = true :=
  HatP1.exacto_25_21
theorem exacto_25_22 : pairOK_exacto t25 t22 = true :=
  HatP1.exacto_25_22
theorem exacto_25_23 : pairOK_exacto t25 t23 = true :=
  HatP1.exacto_25_23
theorem exacto_25_24 : pairOK_exacto t25 t24 = true :=
  HatP1.exacto_25_24
theorem exacto_25_26 : pairOK_exacto t25 t26 = true :=
  HatP1.exacto_25_26
theorem exacto_25_27 : pairOK_exacto t25 t27 = true :=
  HatP1.exacto_25_27
theorem exacto_25_28 : pairOK_exacto t25 t28 = true :=
  HatP1.exacto_25_28
theorem exacto_25_29 : pairOK_exacto t25 t29 = true :=
  HatP1.exacto_25_29
theorem exacto_25_30 : pairOK_exacto t25 t30 = true :=
  HatP1.exacto_25_30
theorem exacto_25_31 : pairOK_exacto t25 t31 = true :=
  HatP1.exacto_25_31
theorem exacto_25_32 : pairOK_exacto t25 t32 = true :=
  HatP1.exacto_25_32
theorem exacto_25_33 : pairOK_exacto t25 t33 = true :=
  HatP1.exacto_25_33
theorem exacto_25_34 : pairOK_exacto t25 t34 = true :=
  HatP1.exacto_25_34
theorem exacto_25_35 : pairOK_exacto t25 t35 = true :=
  HatP1.exacto_25_35
theorem exacto_25_36 : pairOK_exacto t25 t36 = true :=
  HatP1.exacto_25_36
theorem exacto_25_37 : pairOK_exacto t25 t37 = true :=
  HatP1.exacto_25_37
theorem exacto_25_38 : pairOK_exacto t25 t38 = true :=
  HatP1.exacto_25_38
theorem exacto_25_39 : pairOK_exacto t25 t39 = true :=
  HatP1.exacto_25_39
theorem exacto_25_40 : pairOK_exacto t25 t40 = true :=
  HatP1.exacto_25_40
theorem exacto_25_41 : pairOK_exacto t25 t41 = true :=
  HatP1.exacto_25_41
theorem exacto_25_42 : pairOK_exacto t25 t42 = true :=
  HatP1.exacto_25_42
theorem exacto_25_43 : pairOK_exacto t25 t43 = true :=
  HatP1.exacto_25_43
theorem exacto_25_44 : pairOK_exacto t25 t44 = true :=
  HatP1.exacto_25_44
theorem exacto_25_45 : pairOK_exacto t25 t45 = true :=
  HatP1.exacto_25_45
theorem exacto_25_46 : pairOK_exacto t25 t46 = true :=
  HatP1.exacto_25_46
theorem exacto_25_47 : pairOK_exacto t25 t47 = true :=
  HatP1.exacto_25_47
theorem exacto_25_48 : pairOK_exacto t25 t48 = true :=
  HatP1.exacto_25_48
theorem exacto_25_49 : pairOK_exacto t25 t49 = true :=
  HatP1.exacto_25_49
theorem exacto_25_50 : pairOK_exacto t25 t50 = true :=
  HatP1.exacto_25_50
theorem exacto_25_51 : pairOK_exacto t25 t51 = true :=
  HatP1.exacto_25_51
theorem exacto_25_52 : pairOK_exacto t25 t52 = true :=
  HatP1.exacto_25_52
theorem exacto_25_53 : pairOK_exacto t25 t53 = true :=
  HatP1.exacto_25_53
theorem exacto_25_54 : pairOK_exacto t25 t54 = true :=
  HatP1.exacto_25_54
theorem exacto_25_55 : pairOK_exacto t25 t55 = true :=
  HatP1.exacto_25_55
theorem exacto_25_56 : pairOK_exacto t25 t56 = true :=
  HatP1.exacto_25_56
theorem exacto_25_58 : pairOK_exacto t25 t58 = true :=
  HatP1.exacto_25_58
theorem exacto_25_59 : pairOK_exacto t25 t59 = true :=
  HatP1.exacto_25_59
theorem exacto_25_60 : pairOK_exacto t25 t60 = true :=
  HatP1.exacto_25_60
theorem exacto_25_61 : pairOK_exacto t25 t61 = true :=
  HatP1.exacto_25_61
theorem exacto_25_62 : pairOK_exacto t25 t62 = true :=
  HatP1.exacto_25_62
theorem exacto_25_63 : pairOK_exacto t25 t63 = true :=
  HatP1.exacto_25_63
theorem exacto_25_64 : pairOK_exacto t25 t64 = true :=
  HatP1.exacto_25_64
theorem exacto_25_65 : pairOK_exacto t25 t65 = true :=
  HatP1.exacto_25_65
theorem exacto_25_66 : pairOK_exacto t25 t66 = true :=
  HatP1.exacto_25_66
theorem exacto_25_67 : pairOK_exacto t25 t67 = true :=
  HatP1.exacto_25_67
theorem exacto_25_68 : pairOK_exacto t25 t68 = true :=
  HatP1.exacto_25_68
theorem exacto_25_69 : pairOK_exacto t25 t69 = true :=
  HatP1.exacto_25_69
theorem exacto_25_70 : pairOK_exacto t25 t70 = true :=
  HatP1.exacto_25_70
theorem exacto_25_71 : pairOK_exacto t25 t71 = true :=
  HatP1.exacto_25_71
theorem exacto_25_72 : pairOK_exacto t25 t72 = true :=
  HatP1.exacto_25_72
theorem exacto_25_73 : pairOK_exacto t25 t73 = true :=
  HatP1.exacto_25_73
theorem exacto_25_74 : pairOK_exacto t25 t74 = true :=
  HatP1.exacto_25_74
theorem exacto_25_75 : pairOK_exacto t25 t75 = true :=
  HatP1.exacto_25_75
theorem exacto_25_76 : pairOK_exacto t25 t76 = true :=
  HatP1.exacto_25_76
theorem exacto_26_0 : pairOK_exacto t26 t0 = true :=
  HatP1.exacto_26_0
theorem exacto_26_1 : pairOK_exacto t26 t1 = true :=
  HatP1.exacto_26_1
theorem exacto_26_2 : pairOK_exacto t26 t2 = true :=
  HatP1.exacto_26_2
theorem exacto_26_3 : pairOK_exacto t26 t3 = true :=
  HatP1.exacto_26_3
theorem exacto_26_4 : pairOK_exacto t26 t4 = true :=
  HatP1.exacto_26_4
theorem exacto_26_5 : pairOK_exacto t26 t5 = true :=
  HatP1.exacto_26_5
theorem exacto_26_6 : pairOK_exacto t26 t6 = true :=
  HatP1.exacto_26_6
theorem exacto_26_7 : pairOK_exacto t26 t7 = true :=
  HatP1.exacto_26_7
theorem exacto_26_8 : pairOK_exacto t26 t8 = true :=
  HatP1.exacto_26_8
theorem exacto_26_9 : pairOK_exacto t26 t9 = true :=
  HatP1.exacto_26_9
theorem exacto_26_10 : pairOK_exacto t26 t10 = true :=
  HatP1.exacto_26_10
theorem exacto_26_11 : pairOK_exacto t26 t11 = true :=
  HatP1.exacto_26_11
theorem exacto_26_12 : pairOK_exacto t26 t12 = true :=
  HatP1.exacto_26_12
theorem exacto_26_13 : pairOK_exacto t26 t13 = true :=
  HatP1.exacto_26_13
theorem exacto_26_14 : pairOK_exacto t26 t14 = true :=
  HatP1.exacto_26_14
theorem exacto_26_15 : pairOK_exacto t26 t15 = true :=
  HatP1.exacto_26_15
theorem exacto_26_16 : pairOK_exacto t26 t16 = true :=
  HatP1.exacto_26_16
theorem exacto_26_17 : pairOK_exacto t26 t17 = true :=
  HatP1.exacto_26_17
theorem exacto_26_18 : pairOK_exacto t26 t18 = true :=
  HatP1.exacto_26_18
theorem exacto_26_19 : pairOK_exacto t26 t19 = true :=
  HatP1.exacto_26_19
theorem exacto_26_20 : pairOK_exacto t26 t20 = true :=
  HatP1.exacto_26_20
theorem exacto_26_21 : pairOK_exacto t26 t21 = true :=
  HatP1.exacto_26_21
theorem exacto_26_22 : pairOK_exacto t26 t22 = true :=
  HatP1.exacto_26_22
theorem exacto_26_23 : pairOK_exacto t26 t23 = true :=
  HatP1.exacto_26_23
theorem exacto_26_24 : pairOK_exacto t26 t24 = true :=
  HatP1.exacto_26_24
theorem exacto_26_25 : pairOK_exacto t26 t25 = true :=
  HatP1.exacto_26_25
theorem exacto_26_27 : pairOK_exacto t26 t27 = true :=
  HatP1.exacto_26_27
theorem exacto_26_28 : pairOK_exacto t26 t28 = true :=
  HatP1.exacto_26_28
theorem exacto_26_29 : pairOK_exacto t26 t29 = true :=
  HatP1.exacto_26_29
theorem exacto_26_30 : pairOK_exacto t26 t30 = true :=
  HatP1.exacto_26_30
theorem exacto_26_31 : pairOK_exacto t26 t31 = true :=
  HatP1.exacto_26_31
theorem exacto_26_32 : pairOK_exacto t26 t32 = true :=
  HatP1.exacto_26_32
theorem exacto_26_33 : pairOK_exacto t26 t33 = true :=
  HatP1.exacto_26_33
theorem exacto_26_34 : pairOK_exacto t26 t34 = true :=
  HatP1.exacto_26_34
theorem exacto_26_35 : pairOK_exacto t26 t35 = true :=
  HatP1.exacto_26_35
theorem exacto_26_36 : pairOK_exacto t26 t36 = true :=
  HatP1.exacto_26_36
theorem exacto_26_37 : pairOK_exacto t26 t37 = true :=
  HatP1.exacto_26_37
theorem exacto_26_38 : pairOK_exacto t26 t38 = true :=
  HatP1.exacto_26_38
theorem exacto_26_39 : pairOK_exacto t26 t39 = true :=
  HatP1.exacto_26_39
theorem exacto_26_40 : pairOK_exacto t26 t40 = true :=
  HatP1.exacto_26_40
theorem exacto_26_41 : pairOK_exacto t26 t41 = true :=
  HatP1.exacto_26_41
theorem exacto_26_42 : pairOK_exacto t26 t42 = true :=
  HatP1.exacto_26_42
theorem exacto_26_43 : pairOK_exacto t26 t43 = true :=
  HatP1.exacto_26_43
theorem exacto_26_44 : pairOK_exacto t26 t44 = true :=
  HatP1.exacto_26_44
theorem exacto_26_45 : pairOK_exacto t26 t45 = true :=
  HatP1.exacto_26_45
theorem exacto_26_46 : pairOK_exacto t26 t46 = true :=
  HatP1.exacto_26_46
theorem exacto_26_47 : pairOK_exacto t26 t47 = true :=
  HatP1.exacto_26_47
theorem exacto_26_48 : pairOK_exacto t26 t48 = true :=
  HatP1.exacto_26_48
theorem exacto_26_49 : pairOK_exacto t26 t49 = true :=
  HatP1.exacto_26_49
theorem exacto_26_50 : pairOK_exacto t26 t50 = true :=
  HatP1.exacto_26_50
theorem exacto_26_51 : pairOK_exacto t26 t51 = true :=
  HatP1.exacto_26_51
theorem exacto_26_52 : pairOK_exacto t26 t52 = true :=
  HatP1.exacto_26_52
theorem exacto_26_53 : pairOK_exacto t26 t53 = true :=
  HatP1.exacto_26_53
theorem exacto_26_54 : pairOK_exacto t26 t54 = true :=
  HatP1.exacto_26_54
theorem exacto_26_55 : pairOK_exacto t26 t55 = true :=
  HatP1.exacto_26_55
theorem exacto_26_56 : pairOK_exacto t26 t56 = true :=
  HatP1.exacto_26_56
theorem exacto_26_58 : pairOK_exacto t26 t58 = true :=
  HatP1.exacto_26_58
theorem exacto_26_59 : pairOK_exacto t26 t59 = true :=
  HatP1.exacto_26_59
theorem exacto_26_60 : pairOK_exacto t26 t60 = true :=
  HatP1.exacto_26_60
theorem exacto_26_61 : pairOK_exacto t26 t61 = true :=
  HatP1.exacto_26_61
theorem exacto_26_62 : pairOK_exacto t26 t62 = true :=
  HatP1.exacto_26_62
theorem exacto_26_63 : pairOK_exacto t26 t63 = true :=
  HatP1.exacto_26_63
theorem exacto_26_64 : pairOK_exacto t26 t64 = true :=
  HatP1.exacto_26_64
theorem exacto_26_65 : pairOK_exacto t26 t65 = true :=
  HatP1.exacto_26_65
theorem exacto_26_66 : pairOK_exacto t26 t66 = true :=
  HatP1.exacto_26_66
theorem exacto_26_67 : pairOK_exacto t26 t67 = true :=
  HatP1.exacto_26_67
theorem exacto_26_68 : pairOK_exacto t26 t68 = true :=
  HatP1.exacto_26_68
theorem exacto_26_69 : pairOK_exacto t26 t69 = true :=
  HatP1.exacto_26_69
theorem exacto_26_70 : pairOK_exacto t26 t70 = true :=
  HatP1.exacto_26_70
theorem exacto_26_71 : pairOK_exacto t26 t71 = true :=
  HatP1.exacto_26_71
theorem exacto_26_72 : pairOK_exacto t26 t72 = true :=
  HatP1.exacto_26_72
theorem exacto_26_73 : pairOK_exacto t26 t73 = true :=
  HatP1.exacto_26_73
theorem exacto_26_74 : pairOK_exacto t26 t74 = true :=
  HatP1.exacto_26_74
theorem exacto_26_75 : pairOK_exacto t26 t75 = true :=
  HatP1.exacto_26_75
theorem exacto_26_76 : pairOK_exacto t26 t76 = true :=
  HatP1.exacto_26_76
theorem exacto_27_0 : pairOK_exacto t27 t0 = true :=
  HatP1.exacto_27_0
theorem exacto_27_1 : pairOK_exacto t27 t1 = true :=
  HatP1.exacto_27_1
theorem exacto_27_2 : pairOK_exacto t27 t2 = true :=
  HatP1.exacto_27_2
theorem exacto_27_3 : pairOK_exacto t27 t3 = true :=
  HatP1.exacto_27_3
theorem exacto_27_4 : pairOK_exacto t27 t4 = true :=
  HatP1.exacto_27_4
theorem exacto_27_5 : pairOK_exacto t27 t5 = true :=
  HatP1.exacto_27_5
theorem exacto_27_6 : pairOK_exacto t27 t6 = true :=
  HatP1.exacto_27_6
theorem exacto_27_7 : pairOK_exacto t27 t7 = true :=
  HatP1.exacto_27_7
theorem exacto_27_8 : pairOK_exacto t27 t8 = true :=
  HatP1.exacto_27_8
theorem exacto_27_9 : pairOK_exacto t27 t9 = true :=
  HatP1.exacto_27_9
theorem exacto_27_10 : pairOK_exacto t27 t10 = true :=
  HatP1.exacto_27_10
theorem exacto_27_11 : pairOK_exacto t27 t11 = true :=
  HatP1.exacto_27_11
theorem exacto_27_12 : pairOK_exacto t27 t12 = true :=
  HatP1.exacto_27_12
theorem exacto_27_13 : pairOK_exacto t27 t13 = true :=
  HatP1.exacto_27_13
theorem exacto_27_14 : pairOK_exacto t27 t14 = true :=
  HatP1.exacto_27_14
theorem exacto_27_15 : pairOK_exacto t27 t15 = true :=
  HatP1.exacto_27_15
theorem exacto_27_16 : pairOK_exacto t27 t16 = true :=
  HatP1.exacto_27_16
theorem exacto_27_17 : pairOK_exacto t27 t17 = true :=
  HatP1.exacto_27_17
theorem exacto_27_18 : pairOK_exacto t27 t18 = true :=
  HatP1.exacto_27_18
theorem exacto_27_19 : pairOK_exacto t27 t19 = true :=
  HatP1.exacto_27_19
theorem exacto_27_20 : pairOK_exacto t27 t20 = true :=
  HatP1.exacto_27_20
theorem exacto_27_21 : pairOK_exacto t27 t21 = true :=
  HatP1.exacto_27_21
theorem exacto_27_22 : pairOK_exacto t27 t22 = true :=
  HatP1.exacto_27_22
theorem exacto_27_23 : pairOK_exacto t27 t23 = true :=
  HatP1.exacto_27_23
theorem exacto_27_24 : pairOK_exacto t27 t24 = true :=
  HatP1.exacto_27_24
theorem exacto_27_25 : pairOK_exacto t27 t25 = true :=
  HatP1.exacto_27_25
theorem exacto_27_26 : pairOK_exacto t27 t26 = true :=
  HatP1.exacto_27_26
theorem exacto_27_28 : pairOK_exacto t27 t28 = true :=
  HatP1.exacto_27_28
theorem exacto_27_29 : pairOK_exacto t27 t29 = true :=
  HatP1.exacto_27_29
theorem exacto_27_30 : pairOK_exacto t27 t30 = true :=
  HatP1.exacto_27_30
theorem exacto_27_31 : pairOK_exacto t27 t31 = true :=
  HatP1.exacto_27_31
theorem exacto_27_32 : pairOK_exacto t27 t32 = true :=
  HatP1.exacto_27_32
theorem exacto_27_33 : pairOK_exacto t27 t33 = true :=
  HatP1.exacto_27_33
theorem exacto_27_34 : pairOK_exacto t27 t34 = true :=
  HatP1.exacto_27_34
theorem exacto_27_35 : pairOK_exacto t27 t35 = true :=
  HatP1.exacto_27_35
theorem exacto_27_36 : pairOK_exacto t27 t36 = true :=
  HatP1.exacto_27_36
theorem exacto_27_37 : pairOK_exacto t27 t37 = true :=
  HatP1.exacto_27_37
theorem exacto_27_38 : pairOK_exacto t27 t38 = true :=
  HatP1.exacto_27_38
theorem exacto_27_39 : pairOK_exacto t27 t39 = true :=
  HatP1.exacto_27_39
theorem exacto_27_40 : pairOK_exacto t27 t40 = true :=
  HatP1.exacto_27_40
theorem exacto_27_41 : pairOK_exacto t27 t41 = true :=
  HatP1.exacto_27_41
theorem exacto_27_42 : pairOK_exacto t27 t42 = true :=
  HatP1.exacto_27_42
theorem exacto_27_43 : pairOK_exacto t27 t43 = true :=
  HatP1.exacto_27_43
theorem exacto_27_44 : pairOK_exacto t27 t44 = true :=
  HatP1.exacto_27_44
theorem exacto_27_45 : pairOK_exacto t27 t45 = true :=
  HatP1.exacto_27_45
theorem exacto_27_46 : pairOK_exacto t27 t46 = true :=
  HatP1.exacto_27_46
theorem exacto_27_47 : pairOK_exacto t27 t47 = true :=
  HatP1.exacto_27_47
theorem exacto_27_48 : pairOK_exacto t27 t48 = true :=
  HatP1.exacto_27_48
theorem exacto_27_49 : pairOK_exacto t27 t49 = true :=
  HatP1.exacto_27_49
theorem exacto_27_50 : pairOK_exacto t27 t50 = true :=
  HatP1.exacto_27_50
theorem exacto_27_51 : pairOK_exacto t27 t51 = true :=
  HatP1.exacto_27_51
theorem exacto_27_52 : pairOK_exacto t27 t52 = true :=
  HatP1.exacto_27_52
theorem exacto_27_53 : pairOK_exacto t27 t53 = true :=
  HatP1.exacto_27_53
theorem exacto_27_54 : pairOK_exacto t27 t54 = true :=
  HatP1.exacto_27_54
theorem exacto_27_55 : pairOK_exacto t27 t55 = true :=
  HatP1.exacto_27_55
theorem exacto_27_56 : pairOK_exacto t27 t56 = true :=
  HatP1.exacto_27_56
theorem exacto_27_58 : pairOK_exacto t27 t58 = true :=
  HatP1.exacto_27_58
theorem exacto_27_59 : pairOK_exacto t27 t59 = true :=
  HatP1.exacto_27_59
theorem exacto_27_60 : pairOK_exacto t27 t60 = true :=
  HatP1.exacto_27_60
theorem exacto_27_61 : pairOK_exacto t27 t61 = true :=
  HatP1.exacto_27_61
theorem exacto_27_62 : pairOK_exacto t27 t62 = true :=
  HatP1.exacto_27_62
theorem exacto_27_63 : pairOK_exacto t27 t63 = true :=
  HatP1.exacto_27_63
theorem exacto_27_64 : pairOK_exacto t27 t64 = true :=
  HatP1.exacto_27_64
theorem exacto_27_65 : pairOK_exacto t27 t65 = true :=
  HatP1.exacto_27_65
theorem exacto_27_66 : pairOK_exacto t27 t66 = true :=
  HatP1.exacto_27_66
theorem exacto_27_67 : pairOK_exacto t27 t67 = true :=
  HatP1.exacto_27_67
theorem exacto_27_68 : pairOK_exacto t27 t68 = true :=
  HatP1.exacto_27_68
theorem exacto_27_69 : pairOK_exacto t27 t69 = true :=
  HatP1.exacto_27_69
theorem exacto_27_70 : pairOK_exacto t27 t70 = true :=
  HatP1.exacto_27_70
theorem exacto_27_71 : pairOK_exacto t27 t71 = true :=
  HatP1.exacto_27_71
theorem exacto_27_72 : pairOK_exacto t27 t72 = true :=
  HatP1.exacto_27_72
theorem exacto_27_73 : pairOK_exacto t27 t73 = true :=
  HatP1.exacto_27_73
theorem exacto_27_74 : pairOK_exacto t27 t74 = true :=
  HatP1.exacto_27_74
theorem exacto_27_75 : pairOK_exacto t27 t75 = true :=
  HatP1.exacto_27_75
theorem exacto_27_76 : pairOK_exacto t27 t76 = true :=
  HatP1.exacto_27_76
theorem exacto_28_0 : pairOK_exacto t28 t0 = true :=
  HatP1.exacto_28_0
theorem exacto_28_1 : pairOK_exacto t28 t1 = true :=
  HatP1.exacto_28_1
theorem exacto_28_2 : pairOK_exacto t28 t2 = true :=
  HatP1.exacto_28_2
theorem exacto_28_3 : pairOK_exacto t28 t3 = true :=
  HatP1.exacto_28_3
theorem exacto_28_4 : pairOK_exacto t28 t4 = true :=
  HatP1.exacto_28_4
theorem exacto_28_5 : pairOK_exacto t28 t5 = true :=
  HatP1.exacto_28_5
theorem exacto_28_6 : pairOK_exacto t28 t6 = true :=
  HatP1.exacto_28_6
theorem exacto_28_7 : pairOK_exacto t28 t7 = true :=
  HatP1.exacto_28_7
theorem exacto_28_8 : pairOK_exacto t28 t8 = true :=
  HatP1.exacto_28_8
theorem exacto_28_9 : pairOK_exacto t28 t9 = true :=
  HatP1.exacto_28_9
theorem exacto_28_10 : pairOK_exacto t28 t10 = true :=
  HatP1.exacto_28_10
theorem exacto_28_11 : pairOK_exacto t28 t11 = true :=
  HatP1.exacto_28_11
theorem exacto_28_12 : pairOK_exacto t28 t12 = true :=
  HatP1.exacto_28_12
theorem exacto_28_13 : pairOK_exacto t28 t13 = true :=
  HatP1.exacto_28_13
theorem exacto_28_14 : pairOK_exacto t28 t14 = true :=
  HatP1.exacto_28_14
theorem exacto_28_15 : pairOK_exacto t28 t15 = true :=
  HatP1.exacto_28_15
theorem exacto_28_16 : pairOK_exacto t28 t16 = true :=
  HatP1.exacto_28_16
theorem exacto_28_17 : pairOK_exacto t28 t17 = true :=
  HatP1.exacto_28_17
theorem exacto_28_18 : pairOK_exacto t28 t18 = true :=
  HatP1.exacto_28_18
theorem exacto_28_19 : pairOK_exacto t28 t19 = true :=
  HatP1.exacto_28_19
theorem exacto_28_20 : pairOK_exacto t28 t20 = true :=
  HatP1.exacto_28_20
theorem exacto_28_21 : pairOK_exacto t28 t21 = true :=
  HatP1.exacto_28_21
theorem exacto_28_22 : pairOK_exacto t28 t22 = true :=
  HatP1.exacto_28_22
theorem exacto_28_23 : pairOK_exacto t28 t23 = true :=
  HatP1.exacto_28_23
theorem exacto_28_24 : pairOK_exacto t28 t24 = true :=
  HatP1.exacto_28_24
theorem exacto_28_25 : pairOK_exacto t28 t25 = true :=
  HatP1.exacto_28_25
theorem exacto_28_26 : pairOK_exacto t28 t26 = true :=
  HatP1.exacto_28_26
theorem exacto_28_27 : pairOK_exacto t28 t27 = true :=
  HatP1.exacto_28_27
theorem exacto_28_29 : pairOK_exacto t28 t29 = true :=
  HatP1.exacto_28_29
theorem exacto_28_30 : pairOK_exacto t28 t30 = true :=
  HatP1.exacto_28_30
theorem exacto_28_31 : pairOK_exacto t28 t31 = true :=
  HatP1.exacto_28_31
theorem exacto_28_32 : pairOK_exacto t28 t32 = true :=
  HatP1.exacto_28_32
theorem exacto_28_33 : pairOK_exacto t28 t33 = true :=
  HatP1.exacto_28_33
theorem exacto_28_34 : pairOK_exacto t28 t34 = true :=
  HatP1.exacto_28_34
theorem exacto_28_35 : pairOK_exacto t28 t35 = true :=
  HatP1.exacto_28_35
theorem exacto_28_36 : pairOK_exacto t28 t36 = true :=
  HatP1.exacto_28_36
theorem exacto_28_37 : pairOK_exacto t28 t37 = true :=
  HatP1.exacto_28_37
theorem exacto_28_38 : pairOK_exacto t28 t38 = true :=
  HatP1.exacto_28_38
theorem exacto_28_39 : pairOK_exacto t28 t39 = true :=
  HatP1.exacto_28_39
theorem exacto_28_40 : pairOK_exacto t28 t40 = true :=
  HatP1.exacto_28_40
theorem exacto_28_41 : pairOK_exacto t28 t41 = true :=
  HatP1.exacto_28_41
theorem exacto_28_42 : pairOK_exacto t28 t42 = true :=
  HatP1.exacto_28_42
theorem exacto_28_43 : pairOK_exacto t28 t43 = true :=
  HatP1.exacto_28_43
theorem exacto_28_44 : pairOK_exacto t28 t44 = true :=
  HatP1.exacto_28_44
theorem exacto_28_45 : pairOK_exacto t28 t45 = true :=
  HatP1.exacto_28_45
theorem exacto_28_46 : pairOK_exacto t28 t46 = true :=
  HatP1.exacto_28_46
theorem exacto_28_47 : pairOK_exacto t28 t47 = true :=
  HatP1.exacto_28_47
theorem exacto_28_48 : pairOK_exacto t28 t48 = true :=
  HatP1.exacto_28_48
theorem exacto_28_49 : pairOK_exacto t28 t49 = true :=
  HatP1.exacto_28_49
theorem exacto_28_50 : pairOK_exacto t28 t50 = true :=
  HatP1.exacto_28_50
theorem exacto_28_51 : pairOK_exacto t28 t51 = true :=
  HatP1.exacto_28_51
theorem exacto_28_52 : pairOK_exacto t28 t52 = true :=
  HatP1.exacto_28_52
theorem exacto_28_53 : pairOK_exacto t28 t53 = true :=
  HatP1.exacto_28_53
theorem exacto_28_54 : pairOK_exacto t28 t54 = true :=
  HatP1.exacto_28_54
theorem exacto_28_55 : pairOK_exacto t28 t55 = true :=
  HatP1.exacto_28_55
theorem exacto_28_56 : pairOK_exacto t28 t56 = true :=
  HatP1.exacto_28_56
theorem exacto_28_58 : pairOK_exacto t28 t58 = true :=
  HatP1.exacto_28_58
theorem exacto_28_59 : pairOK_exacto t28 t59 = true :=
  HatP1.exacto_28_59
theorem exacto_28_60 : pairOK_exacto t28 t60 = true :=
  HatP1.exacto_28_60
theorem exacto_28_61 : pairOK_exacto t28 t61 = true :=
  HatP1.exacto_28_61
theorem exacto_28_62 : pairOK_exacto t28 t62 = true :=
  HatP1.exacto_28_62
theorem exacto_28_63 : pairOK_exacto t28 t63 = true :=
  HatP1.exacto_28_63
theorem exacto_28_64 : pairOK_exacto t28 t64 = true :=
  HatP1.exacto_28_64
theorem exacto_28_65 : pairOK_exacto t28 t65 = true :=
  HatP1.exacto_28_65
theorem exacto_28_66 : pairOK_exacto t28 t66 = true :=
  HatP1.exacto_28_66
theorem exacto_28_67 : pairOK_exacto t28 t67 = true :=
  HatP1.exacto_28_67
theorem exacto_28_68 : pairOK_exacto t28 t68 = true :=
  HatP1.exacto_28_68
theorem exacto_28_69 : pairOK_exacto t28 t69 = true :=
  HatP1.exacto_28_69
theorem exacto_28_70 : pairOK_exacto t28 t70 = true :=
  HatP1.exacto_28_70
theorem exacto_28_71 : pairOK_exacto t28 t71 = true :=
  HatP1.exacto_28_71
theorem exacto_28_72 : pairOK_exacto t28 t72 = true :=
  HatP1.exacto_28_72
theorem exacto_28_73 : pairOK_exacto t28 t73 = true :=
  HatP1.exacto_28_73
theorem exacto_28_74 : pairOK_exacto t28 t74 = true :=
  HatP1.exacto_28_74
theorem exacto_28_75 : pairOK_exacto t28 t75 = true :=
  HatP1.exacto_28_75
theorem exacto_28_76 : pairOK_exacto t28 t76 = true :=
  HatP1.exacto_28_76
theorem exacto_29_0 : pairOK_exacto t29 t0 = true :=
  HatP1.exacto_29_0
theorem exacto_29_1 : pairOK_exacto t29 t1 = true :=
  HatP1.exacto_29_1
theorem exacto_29_2 : pairOK_exacto t29 t2 = true :=
  HatP1.exacto_29_2
theorem exacto_29_3 : pairOK_exacto t29 t3 = true :=
  HatP1.exacto_29_3
theorem exacto_29_4 : pairOK_exacto t29 t4 = true :=
  HatP1.exacto_29_4
theorem exacto_29_5 : pairOK_exacto t29 t5 = true :=
  HatP1.exacto_29_5
theorem exacto_29_6 : pairOK_exacto t29 t6 = true :=
  HatP1.exacto_29_6
theorem exacto_29_7 : pairOK_exacto t29 t7 = true :=
  HatP1.exacto_29_7
theorem exacto_29_8 : pairOK_exacto t29 t8 = true :=
  HatP1.exacto_29_8
theorem exacto_29_9 : pairOK_exacto t29 t9 = true :=
  HatP1.exacto_29_9
theorem exacto_29_10 : pairOK_exacto t29 t10 = true :=
  HatP1.exacto_29_10
theorem exacto_29_11 : pairOK_exacto t29 t11 = true :=
  HatP1.exacto_29_11
theorem exacto_29_12 : pairOK_exacto t29 t12 = true :=
  HatP1.exacto_29_12
theorem exacto_29_13 : pairOK_exacto t29 t13 = true :=
  HatP1.exacto_29_13
theorem exacto_29_14 : pairOK_exacto t29 t14 = true :=
  HatP1.exacto_29_14
theorem exacto_29_15 : pairOK_exacto t29 t15 = true :=
  HatP1.exacto_29_15
theorem exacto_29_16 : pairOK_exacto t29 t16 = true :=
  HatP1.exacto_29_16
theorem exacto_29_17 : pairOK_exacto t29 t17 = true :=
  HatP1.exacto_29_17
theorem exacto_29_18 : pairOK_exacto t29 t18 = true :=
  HatP1.exacto_29_18
theorem exacto_29_19 : pairOK_exacto t29 t19 = true :=
  HatP1.exacto_29_19
theorem exacto_29_20 : pairOK_exacto t29 t20 = true :=
  HatP1.exacto_29_20
theorem exacto_29_21 : pairOK_exacto t29 t21 = true :=
  HatP1.exacto_29_21
theorem exacto_29_22 : pairOK_exacto t29 t22 = true :=
  HatP1.exacto_29_22
theorem exacto_29_23 : pairOK_exacto t29 t23 = true :=
  HatP1.exacto_29_23
theorem exacto_29_24 : pairOK_exacto t29 t24 = true :=
  HatP1.exacto_29_24
theorem exacto_29_25 : pairOK_exacto t29 t25 = true :=
  HatP1.exacto_29_25
theorem exacto_29_26 : pairOK_exacto t29 t26 = true :=
  HatP1.exacto_29_26
theorem exacto_29_27 : pairOK_exacto t29 t27 = true :=
  HatP1.exacto_29_27
theorem exacto_29_28 : pairOK_exacto t29 t28 = true :=
  HatP1.exacto_29_28
theorem exacto_29_30 : pairOK_exacto t29 t30 = true :=
  HatP1.exacto_29_30
theorem exacto_29_31 : pairOK_exacto t29 t31 = true :=
  HatP1.exacto_29_31
theorem exacto_29_32 : pairOK_exacto t29 t32 = true :=
  HatP1.exacto_29_32
theorem exacto_29_33 : pairOK_exacto t29 t33 = true :=
  HatP1.exacto_29_33
theorem exacto_29_34 : pairOK_exacto t29 t34 = true :=
  HatP1.exacto_29_34
theorem exacto_29_35 : pairOK_exacto t29 t35 = true :=
  HatP1.exacto_29_35
theorem exacto_29_36 : pairOK_exacto t29 t36 = true :=
  HatP1.exacto_29_36
theorem exacto_29_37 : pairOK_exacto t29 t37 = true :=
  HatP1.exacto_29_37
theorem exacto_29_38 : pairOK_exacto t29 t38 = true :=
  HatP1.exacto_29_38
theorem exacto_29_39 : pairOK_exacto t29 t39 = true :=
  HatP1.exacto_29_39
theorem exacto_29_40 : pairOK_exacto t29 t40 = true :=
  HatP1.exacto_29_40
theorem exacto_29_41 : pairOK_exacto t29 t41 = true :=
  HatP1.exacto_29_41
theorem exacto_29_42 : pairOK_exacto t29 t42 = true :=
  HatP1.exacto_29_42
theorem exacto_29_43 : pairOK_exacto t29 t43 = true :=
  HatP1.exacto_29_43
theorem exacto_29_44 : pairOK_exacto t29 t44 = true :=
  HatP1.exacto_29_44
theorem exacto_29_45 : pairOK_exacto t29 t45 = true :=
  HatP1.exacto_29_45
theorem exacto_29_46 : pairOK_exacto t29 t46 = true :=
  HatP1.exacto_29_46
theorem exacto_29_47 : pairOK_exacto t29 t47 = true :=
  HatP1.exacto_29_47
theorem exacto_29_48 : pairOK_exacto t29 t48 = true :=
  HatP1.exacto_29_48
theorem exacto_29_49 : pairOK_exacto t29 t49 = true :=
  HatP1.exacto_29_49
theorem exacto_29_50 : pairOK_exacto t29 t50 = true :=
  HatP1.exacto_29_50
theorem exacto_29_51 : pairOK_exacto t29 t51 = true :=
  HatP1.exacto_29_51
theorem exacto_29_52 : pairOK_exacto t29 t52 = true :=
  HatP1.exacto_29_52
theorem exacto_29_53 : pairOK_exacto t29 t53 = true :=
  HatP1.exacto_29_53
theorem exacto_29_54 : pairOK_exacto t29 t54 = true :=
  HatP1.exacto_29_54
theorem exacto_29_55 : pairOK_exacto t29 t55 = true :=
  HatP1.exacto_29_55
theorem exacto_29_56 : pairOK_exacto t29 t56 = true :=
  HatP1.exacto_29_56
theorem exacto_29_58 : pairOK_exacto t29 t58 = true :=
  HatP1.exacto_29_58
theorem exacto_29_59 : pairOK_exacto t29 t59 = true :=
  HatP1.exacto_29_59
theorem exacto_29_60 : pairOK_exacto t29 t60 = true :=
  HatP1.exacto_29_60
theorem exacto_29_61 : pairOK_exacto t29 t61 = true :=
  HatP1.exacto_29_61
theorem exacto_29_62 : pairOK_exacto t29 t62 = true :=
  HatP1.exacto_29_62
theorem exacto_29_63 : pairOK_exacto t29 t63 = true :=
  HatP1.exacto_29_63
theorem exacto_29_64 : pairOK_exacto t29 t64 = true :=
  HatP1.exacto_29_64
theorem exacto_29_65 : pairOK_exacto t29 t65 = true :=
  HatP1.exacto_29_65
theorem exacto_29_66 : pairOK_exacto t29 t66 = true :=
  HatP1.exacto_29_66
theorem exacto_29_67 : pairOK_exacto t29 t67 = true :=
  HatP1.exacto_29_67
theorem exacto_29_68 : pairOK_exacto t29 t68 = true :=
  HatP1.exacto_29_68
theorem exacto_29_69 : pairOK_exacto t29 t69 = true :=
  HatP1.exacto_29_69
theorem exacto_29_70 : pairOK_exacto t29 t70 = true :=
  HatP1.exacto_29_70
theorem exacto_29_71 : pairOK_exacto t29 t71 = true :=
  HatP1.exacto_29_71
theorem exacto_29_72 : pairOK_exacto t29 t72 = true :=
  HatP1.exacto_29_72
theorem exacto_29_73 : pairOK_exacto t29 t73 = true :=
  HatP1.exacto_29_73
theorem exacto_29_74 : pairOK_exacto t29 t74 = true :=
  HatP1.exacto_29_74
theorem exacto_29_75 : pairOK_exacto t29 t75 = true :=
  HatP1.exacto_29_75
theorem exacto_29_76 : pairOK_exacto t29 t76 = true :=
  HatP1.exacto_29_76
theorem exacto_30_0 : pairOK_exacto t30 t0 = true :=
  HatP1.exacto_30_0
theorem exacto_30_1 : pairOK_exacto t30 t1 = true :=
  HatP1.exacto_30_1
theorem exacto_30_2 : pairOK_exacto t30 t2 = true :=
  HatP1.exacto_30_2
theorem exacto_30_3 : pairOK_exacto t30 t3 = true :=
  HatP1.exacto_30_3
theorem exacto_30_4 : pairOK_exacto t30 t4 = true :=
  HatP1.exacto_30_4
theorem exacto_30_5 : pairOK_exacto t30 t5 = true :=
  HatP1.exacto_30_5
theorem exacto_30_6 : pairOK_exacto t30 t6 = true :=
  HatP1.exacto_30_6
theorem exacto_30_7 : pairOK_exacto t30 t7 = true :=
  HatP1.exacto_30_7
theorem exacto_30_8 : pairOK_exacto t30 t8 = true :=
  HatP1.exacto_30_8
theorem exacto_30_9 : pairOK_exacto t30 t9 = true :=
  HatP1.exacto_30_9
theorem exacto_30_10 : pairOK_exacto t30 t10 = true :=
  HatP1.exacto_30_10
theorem exacto_30_11 : pairOK_exacto t30 t11 = true :=
  HatP1.exacto_30_11
theorem exacto_30_12 : pairOK_exacto t30 t12 = true :=
  HatP1.exacto_30_12
theorem exacto_30_13 : pairOK_exacto t30 t13 = true :=
  HatP1.exacto_30_13
theorem exacto_30_14 : pairOK_exacto t30 t14 = true :=
  HatP1.exacto_30_14
theorem exacto_30_15 : pairOK_exacto t30 t15 = true :=
  HatP1.exacto_30_15
theorem exacto_30_16 : pairOK_exacto t30 t16 = true :=
  HatP1.exacto_30_16
theorem exacto_30_17 : pairOK_exacto t30 t17 = true :=
  HatP1.exacto_30_17
theorem exacto_30_18 : pairOK_exacto t30 t18 = true :=
  HatP1.exacto_30_18
theorem exacto_30_19 : pairOK_exacto t30 t19 = true :=
  HatP1.exacto_30_19
theorem exacto_30_20 : pairOK_exacto t30 t20 = true :=
  HatP1.exacto_30_20
theorem exacto_30_21 : pairOK_exacto t30 t21 = true :=
  HatP1.exacto_30_21
theorem exacto_30_22 : pairOK_exacto t30 t22 = true :=
  HatP1.exacto_30_22
theorem exacto_30_23 : pairOK_exacto t30 t23 = true :=
  HatP1.exacto_30_23
theorem exacto_30_24 : pairOK_exacto t30 t24 = true :=
  HatP1.exacto_30_24
theorem exacto_30_25 : pairOK_exacto t30 t25 = true :=
  HatP1.exacto_30_25
theorem exacto_30_26 : pairOK_exacto t30 t26 = true :=
  HatP1.exacto_30_26
theorem exacto_30_27 : pairOK_exacto t30 t27 = true :=
  HatP1.exacto_30_27
theorem exacto_30_28 : pairOK_exacto t30 t28 = true :=
  HatP1.exacto_30_28
theorem exacto_30_29 : pairOK_exacto t30 t29 = true :=
  HatP1.exacto_30_29
theorem exacto_30_31 : pairOK_exacto t30 t31 = true :=
  HatP1.exacto_30_31
theorem exacto_30_32 : pairOK_exacto t30 t32 = true :=
  HatP1.exacto_30_32
theorem exacto_30_33 : pairOK_exacto t30 t33 = true :=
  HatP1.exacto_30_33
theorem exacto_30_34 : pairOK_exacto t30 t34 = true :=
  HatP1.exacto_30_34
theorem exacto_30_35 : pairOK_exacto t30 t35 = true :=
  HatP1.exacto_30_35
theorem exacto_30_36 : pairOK_exacto t30 t36 = true :=
  HatP1.exacto_30_36
theorem exacto_30_37 : pairOK_exacto t30 t37 = true :=
  HatP1.exacto_30_37
theorem exacto_30_38 : pairOK_exacto t30 t38 = true :=
  HatP1.exacto_30_38
theorem exacto_30_39 : pairOK_exacto t30 t39 = true :=
  HatP1.exacto_30_39
theorem exacto_30_40 : pairOK_exacto t30 t40 = true :=
  HatP1.exacto_30_40
theorem exacto_30_41 : pairOK_exacto t30 t41 = true :=
  HatP1.exacto_30_41
theorem exacto_30_42 : pairOK_exacto t30 t42 = true :=
  HatP1.exacto_30_42
theorem exacto_30_43 : pairOK_exacto t30 t43 = true :=
  HatP1.exacto_30_43
theorem exacto_30_44 : pairOK_exacto t30 t44 = true :=
  HatP1.exacto_30_44
theorem exacto_30_45 : pairOK_exacto t30 t45 = true :=
  HatP1.exacto_30_45
theorem exacto_30_46 : pairOK_exacto t30 t46 = true :=
  HatP1.exacto_30_46
theorem exacto_30_47 : pairOK_exacto t30 t47 = true :=
  HatP1.exacto_30_47
theorem exacto_30_48 : pairOK_exacto t30 t48 = true :=
  HatP1.exacto_30_48
theorem exacto_30_49 : pairOK_exacto t30 t49 = true :=
  HatP1.exacto_30_49
theorem exacto_30_50 : pairOK_exacto t30 t50 = true :=
  HatP1.exacto_30_50
theorem exacto_30_51 : pairOK_exacto t30 t51 = true :=
  HatP1.exacto_30_51
theorem exacto_30_52 : pairOK_exacto t30 t52 = true :=
  HatP1.exacto_30_52
theorem exacto_30_53 : pairOK_exacto t30 t53 = true :=
  HatP1.exacto_30_53
theorem exacto_30_54 : pairOK_exacto t30 t54 = true :=
  HatP1.exacto_30_54
theorem exacto_30_55 : pairOK_exacto t30 t55 = true :=
  HatP1.exacto_30_55
theorem exacto_30_56 : pairOK_exacto t30 t56 = true :=
  HatP1.exacto_30_56
theorem exacto_30_58 : pairOK_exacto t30 t58 = true :=
  HatP1.exacto_30_58
theorem exacto_30_59 : pairOK_exacto t30 t59 = true :=
  HatP1.exacto_30_59
theorem exacto_30_60 : pairOK_exacto t30 t60 = true :=
  HatP1.exacto_30_60
theorem exacto_30_61 : pairOK_exacto t30 t61 = true :=
  HatP1.exacto_30_61
theorem exacto_30_62 : pairOK_exacto t30 t62 = true :=
  HatP1.exacto_30_62
theorem exacto_30_63 : pairOK_exacto t30 t63 = true :=
  HatP1.exacto_30_63
theorem exacto_30_64 : pairOK_exacto t30 t64 = true :=
  HatP1.exacto_30_64
theorem exacto_30_65 : pairOK_exacto t30 t65 = true :=
  HatP1.exacto_30_65
theorem exacto_30_66 : pairOK_exacto t30 t66 = true :=
  HatP1.exacto_30_66
theorem exacto_30_67 : pairOK_exacto t30 t67 = true :=
  HatP1.exacto_30_67
theorem exacto_30_68 : pairOK_exacto t30 t68 = true :=
  HatP1.exacto_30_68
theorem exacto_30_69 : pairOK_exacto t30 t69 = true :=
  HatP1.exacto_30_69
theorem exacto_30_70 : pairOK_exacto t30 t70 = true :=
  HatP1.exacto_30_70
theorem exacto_30_71 : pairOK_exacto t30 t71 = true :=
  HatP1.exacto_30_71
theorem exacto_30_72 : pairOK_exacto t30 t72 = true :=
  HatP1.exacto_30_72
theorem exacto_30_73 : pairOK_exacto t30 t73 = true :=
  HatP1.exacto_30_73
theorem exacto_30_74 : pairOK_exacto t30 t74 = true :=
  HatP1.exacto_30_74
theorem exacto_30_75 : pairOK_exacto t30 t75 = true :=
  HatP1.exacto_30_75
theorem exacto_30_76 : pairOK_exacto t30 t76 = true :=
  HatP1.exacto_30_76
theorem exacto_31_0 : pairOK_exacto t31 t0 = true :=
  HatP1.exacto_31_0
theorem exacto_31_1 : pairOK_exacto t31 t1 = true :=
  HatP1.exacto_31_1
theorem exacto_31_2 : pairOK_exacto t31 t2 = true :=
  HatP1.exacto_31_2
theorem exacto_31_3 : pairOK_exacto t31 t3 = true :=
  HatP1.exacto_31_3
theorem exacto_31_4 : pairOK_exacto t31 t4 = true :=
  HatP1.exacto_31_4
theorem exacto_31_5 : pairOK_exacto t31 t5 = true :=
  HatP1.exacto_31_5
theorem exacto_31_6 : pairOK_exacto t31 t6 = true :=
  HatP1.exacto_31_6
theorem exacto_31_7 : pairOK_exacto t31 t7 = true :=
  HatP1.exacto_31_7
theorem exacto_31_8 : pairOK_exacto t31 t8 = true :=
  HatP1.exacto_31_8
theorem exacto_31_9 : pairOK_exacto t31 t9 = true :=
  HatP1.exacto_31_9
theorem exacto_31_10 : pairOK_exacto t31 t10 = true :=
  HatP1.exacto_31_10
theorem exacto_31_11 : pairOK_exacto t31 t11 = true :=
  HatP1.exacto_31_11
theorem exacto_31_12 : pairOK_exacto t31 t12 = true :=
  HatP1.exacto_31_12
theorem exacto_31_13 : pairOK_exacto t31 t13 = true :=
  HatP1.exacto_31_13
theorem exacto_31_14 : pairOK_exacto t31 t14 = true :=
  HatP1.exacto_31_14
theorem exacto_31_15 : pairOK_exacto t31 t15 = true :=
  HatP1.exacto_31_15
theorem exacto_31_16 : pairOK_exacto t31 t16 = true :=
  HatP1.exacto_31_16
theorem exacto_31_17 : pairOK_exacto t31 t17 = true :=
  HatP1.exacto_31_17
theorem exacto_31_18 : pairOK_exacto t31 t18 = true :=
  HatP1.exacto_31_18
theorem exacto_31_19 : pairOK_exacto t31 t19 = true :=
  HatP1.exacto_31_19
theorem exacto_31_20 : pairOK_exacto t31 t20 = true :=
  HatP1.exacto_31_20
theorem exacto_31_21 : pairOK_exacto t31 t21 = true :=
  HatP1.exacto_31_21
theorem exacto_31_22 : pairOK_exacto t31 t22 = true :=
  HatP1.exacto_31_22
theorem exacto_31_23 : pairOK_exacto t31 t23 = true :=
  HatP1.exacto_31_23
theorem exacto_31_24 : pairOK_exacto t31 t24 = true :=
  HatP1.exacto_31_24
theorem exacto_31_25 : pairOK_exacto t31 t25 = true :=
  HatP1.exacto_31_25
theorem exacto_31_26 : pairOK_exacto t31 t26 = true :=
  HatP1.exacto_31_26
theorem exacto_31_27 : pairOK_exacto t31 t27 = true :=
  HatP1.exacto_31_27
theorem exacto_31_28 : pairOK_exacto t31 t28 = true :=
  HatP1.exacto_31_28
theorem exacto_31_29 : pairOK_exacto t31 t29 = true :=
  HatP1.exacto_31_29
theorem exacto_31_30 : pairOK_exacto t31 t30 = true :=
  HatP1.exacto_31_30
theorem exacto_31_32 : pairOK_exacto t31 t32 = true :=
  HatP1.exacto_31_32
theorem exacto_31_33 : pairOK_exacto t31 t33 = true :=
  HatP1.exacto_31_33
theorem exacto_31_34 : pairOK_exacto t31 t34 = true :=
  HatP1.exacto_31_34
theorem exacto_31_35 : pairOK_exacto t31 t35 = true :=
  HatP1.exacto_31_35
theorem exacto_31_36 : pairOK_exacto t31 t36 = true :=
  HatP1.exacto_31_36
theorem exacto_31_37 : pairOK_exacto t31 t37 = true :=
  HatP1.exacto_31_37
theorem exacto_31_38 : pairOK_exacto t31 t38 = true :=
  HatP1.exacto_31_38
theorem exacto_31_39 : pairOK_exacto t31 t39 = true :=
  HatP1.exacto_31_39
theorem exacto_31_40 : pairOK_exacto t31 t40 = true :=
  HatP1.exacto_31_40
theorem exacto_31_41 : pairOK_exacto t31 t41 = true :=
  HatP1.exacto_31_41
theorem exacto_31_42 : pairOK_exacto t31 t42 = true :=
  HatP1.exacto_31_42
theorem exacto_31_43 : pairOK_exacto t31 t43 = true :=
  HatP1.exacto_31_43
theorem exacto_31_44 : pairOK_exacto t31 t44 = true :=
  HatP1.exacto_31_44
theorem exacto_31_45 : pairOK_exacto t31 t45 = true :=
  HatP1.exacto_31_45
theorem exacto_31_46 : pairOK_exacto t31 t46 = true :=
  HatP1.exacto_31_46
theorem exacto_31_47 : pairOK_exacto t31 t47 = true :=
  HatP1.exacto_31_47
theorem exacto_31_48 : pairOK_exacto t31 t48 = true :=
  HatP1.exacto_31_48
theorem exacto_31_49 : pairOK_exacto t31 t49 = true :=
  HatP1.exacto_31_49
theorem exacto_31_50 : pairOK_exacto t31 t50 = true :=
  HatP1.exacto_31_50
theorem exacto_31_51 : pairOK_exacto t31 t51 = true :=
  HatP1.exacto_31_51
theorem exacto_31_52 : pairOK_exacto t31 t52 = true :=
  HatP1.exacto_31_52
theorem exacto_31_53 : pairOK_exacto t31 t53 = true :=
  HatP1.exacto_31_53
theorem exacto_31_54 : pairOK_exacto t31 t54 = true :=
  HatP1.exacto_31_54
theorem exacto_31_55 : pairOK_exacto t31 t55 = true :=
  HatP1.exacto_31_55
theorem exacto_31_56 : pairOK_exacto t31 t56 = true :=
  HatP1.exacto_31_56
theorem exacto_31_58 : pairOK_exacto t31 t58 = true :=
  HatP1.exacto_31_58
theorem exacto_31_59 : pairOK_exacto t31 t59 = true :=
  HatP1.exacto_31_59
theorem exacto_31_60 : pairOK_exacto t31 t60 = true :=
  HatP1.exacto_31_60
theorem exacto_31_61 : pairOK_exacto t31 t61 = true :=
  HatP1.exacto_31_61
theorem exacto_31_62 : pairOK_exacto t31 t62 = true :=
  HatP1.exacto_31_62
theorem exacto_31_63 : pairOK_exacto t31 t63 = true :=
  HatP1.exacto_31_63
theorem exacto_31_64 : pairOK_exacto t31 t64 = true :=
  HatP1.exacto_31_64
theorem exacto_31_65 : pairOK_exacto t31 t65 = true :=
  HatP1.exacto_31_65
theorem exacto_31_66 : pairOK_exacto t31 t66 = true :=
  HatP1.exacto_31_66
theorem exacto_31_67 : pairOK_exacto t31 t67 = true :=
  HatP1.exacto_31_67
theorem exacto_31_68 : pairOK_exacto t31 t68 = true :=
  HatP1.exacto_31_68
theorem exacto_31_69 : pairOK_exacto t31 t69 = true :=
  HatP1.exacto_31_69
theorem exacto_31_70 : pairOK_exacto t31 t70 = true :=
  HatP1.exacto_31_70
theorem exacto_31_71 : pairOK_exacto t31 t71 = true :=
  HatP1.exacto_31_71
theorem exacto_31_72 : pairOK_exacto t31 t72 = true :=
  HatP1.exacto_31_72
theorem exacto_31_73 : pairOK_exacto t31 t73 = true :=
  HatP1.exacto_31_73
theorem exacto_31_74 : pairOK_exacto t31 t74 = true :=
  HatP1.exacto_31_74
theorem exacto_31_75 : pairOK_exacto t31 t75 = true :=
  HatP1.exacto_31_75
theorem exacto_31_76 : pairOK_exacto t31 t76 = true :=
  HatP1.exacto_31_76
theorem exacto_32_0 : pairOK_exacto t32 t0 = true :=
  HatP1.exacto_32_0
theorem exacto_32_1 : pairOK_exacto t32 t1 = true :=
  HatP1.exacto_32_1
theorem exacto_32_2 : pairOK_exacto t32 t2 = true :=
  HatP1.exacto_32_2
theorem exacto_32_3 : pairOK_exacto t32 t3 = true :=
  HatP1.exacto_32_3
theorem exacto_32_4 : pairOK_exacto t32 t4 = true :=
  HatP1.exacto_32_4
theorem exacto_32_5 : pairOK_exacto t32 t5 = true :=
  HatP1.exacto_32_5
theorem exacto_32_6 : pairOK_exacto t32 t6 = true :=
  HatP1.exacto_32_6
theorem exacto_32_7 : pairOK_exacto t32 t7 = true :=
  HatP1.exacto_32_7
theorem exacto_32_8 : pairOK_exacto t32 t8 = true :=
  HatP1.exacto_32_8
theorem exacto_32_9 : pairOK_exacto t32 t9 = true :=
  HatP1.exacto_32_9
theorem exacto_32_10 : pairOK_exacto t32 t10 = true :=
  HatP1.exacto_32_10
theorem exacto_32_11 : pairOK_exacto t32 t11 = true :=
  HatP1.exacto_32_11
theorem exacto_32_12 : pairOK_exacto t32 t12 = true :=
  HatP1.exacto_32_12
theorem exacto_32_13 : pairOK_exacto t32 t13 = true :=
  HatP1.exacto_32_13
theorem exacto_32_14 : pairOK_exacto t32 t14 = true :=
  HatP1.exacto_32_14
theorem exacto_32_15 : pairOK_exacto t32 t15 = true :=
  HatP1.exacto_32_15
theorem exacto_32_16 : pairOK_exacto t32 t16 = true :=
  HatP1.exacto_32_16
theorem exacto_32_17 : pairOK_exacto t32 t17 = true :=
  HatP1.exacto_32_17
theorem exacto_32_18 : pairOK_exacto t32 t18 = true :=
  HatP1.exacto_32_18
theorem exacto_32_19 : pairOK_exacto t32 t19 = true :=
  HatP1.exacto_32_19
theorem exacto_32_20 : pairOK_exacto t32 t20 = true :=
  HatP1.exacto_32_20
theorem exacto_32_21 : pairOK_exacto t32 t21 = true :=
  HatP1.exacto_32_21
theorem exacto_32_22 : pairOK_exacto t32 t22 = true :=
  HatP1.exacto_32_22
theorem exacto_32_23 : pairOK_exacto t32 t23 = true :=
  HatP1.exacto_32_23
theorem exacto_32_24 : pairOK_exacto t32 t24 = true :=
  HatP1.exacto_32_24
theorem exacto_32_25 : pairOK_exacto t32 t25 = true :=
  HatP1.exacto_32_25
theorem exacto_32_26 : pairOK_exacto t32 t26 = true :=
  HatP1.exacto_32_26
theorem exacto_32_27 : pairOK_exacto t32 t27 = true :=
  HatP1.exacto_32_27
theorem exacto_32_28 : pairOK_exacto t32 t28 = true :=
  HatP1.exacto_32_28
theorem exacto_32_29 : pairOK_exacto t32 t29 = true :=
  HatP1.exacto_32_29
theorem exacto_32_30 : pairOK_exacto t32 t30 = true :=
  HatP1.exacto_32_30
theorem exacto_32_31 : pairOK_exacto t32 t31 = true :=
  HatP1.exacto_32_31
theorem exacto_32_33 : pairOK_exacto t32 t33 = true :=
  HatP1.exacto_32_33
theorem exacto_32_34 : pairOK_exacto t32 t34 = true :=
  HatP1.exacto_32_34
theorem exacto_32_35 : pairOK_exacto t32 t35 = true :=
  HatP1.exacto_32_35
theorem exacto_32_36 : pairOK_exacto t32 t36 = true :=
  HatP1.exacto_32_36
theorem exacto_32_37 : pairOK_exacto t32 t37 = true :=
  HatP1.exacto_32_37
theorem exacto_32_38 : pairOK_exacto t32 t38 = true :=
  HatP1.exacto_32_38
theorem exacto_32_39 : pairOK_exacto t32 t39 = true :=
  HatP1.exacto_32_39
theorem exacto_32_40 : pairOK_exacto t32 t40 = true :=
  HatP1.exacto_32_40
theorem exacto_32_41 : pairOK_exacto t32 t41 = true :=
  HatP1.exacto_32_41
theorem exacto_32_42 : pairOK_exacto t32 t42 = true :=
  HatP1.exacto_32_42
theorem exacto_32_43 : pairOK_exacto t32 t43 = true :=
  HatP1.exacto_32_43
theorem exacto_32_44 : pairOK_exacto t32 t44 = true :=
  HatP1.exacto_32_44
theorem exacto_32_45 : pairOK_exacto t32 t45 = true :=
  HatP1.exacto_32_45
theorem exacto_32_46 : pairOK_exacto t32 t46 = true :=
  HatP1.exacto_32_46
theorem exacto_32_47 : pairOK_exacto t32 t47 = true :=
  HatP1.exacto_32_47
theorem exacto_32_48 : pairOK_exacto t32 t48 = true :=
  HatP1.exacto_32_48
theorem exacto_32_49 : pairOK_exacto t32 t49 = true :=
  HatP1.exacto_32_49
theorem exacto_32_50 : pairOK_exacto t32 t50 = true :=
  HatP1.exacto_32_50
theorem exacto_32_51 : pairOK_exacto t32 t51 = true :=
  HatP1.exacto_32_51
theorem exacto_32_52 : pairOK_exacto t32 t52 = true :=
  HatP1.exacto_32_52
theorem exacto_32_53 : pairOK_exacto t32 t53 = true :=
  HatP1.exacto_32_53
theorem exacto_32_54 : pairOK_exacto t32 t54 = true :=
  HatP1.exacto_32_54
theorem exacto_32_55 : pairOK_exacto t32 t55 = true :=
  HatP1.exacto_32_55
theorem exacto_32_56 : pairOK_exacto t32 t56 = true :=
  HatP1.exacto_32_56
theorem exacto_32_58 : pairOK_exacto t32 t58 = true :=
  HatP1.exacto_32_58
theorem exacto_32_59 : pairOK_exacto t32 t59 = true :=
  HatP1.exacto_32_59
theorem exacto_32_60 : pairOK_exacto t32 t60 = true :=
  HatP1.exacto_32_60
theorem exacto_32_61 : pairOK_exacto t32 t61 = true :=
  HatP1.exacto_32_61
theorem exacto_32_62 : pairOK_exacto t32 t62 = true :=
  HatP1.exacto_32_62
theorem exacto_32_63 : pairOK_exacto t32 t63 = true :=
  HatP1.exacto_32_63
theorem exacto_32_64 : pairOK_exacto t32 t64 = true :=
  HatP1.exacto_32_64
theorem exacto_32_65 : pairOK_exacto t32 t65 = true :=
  HatP1.exacto_32_65
theorem exacto_32_66 : pairOK_exacto t32 t66 = true :=
  HatP1.exacto_32_66
theorem exacto_32_67 : pairOK_exacto t32 t67 = true :=
  HatP1.exacto_32_67
theorem exacto_32_68 : pairOK_exacto t32 t68 = true :=
  HatP1.exacto_32_68
theorem exacto_32_69 : pairOK_exacto t32 t69 = true :=
  HatP1.exacto_32_69
theorem exacto_32_70 : pairOK_exacto t32 t70 = true :=
  HatP1.exacto_32_70
theorem exacto_32_71 : pairOK_exacto t32 t71 = true :=
  HatP1.exacto_32_71
theorem exacto_32_72 : pairOK_exacto t32 t72 = true :=
  HatP1.exacto_32_72
theorem exacto_32_73 : pairOK_exacto t32 t73 = true :=
  HatP1.exacto_32_73
theorem exacto_32_74 : pairOK_exacto t32 t74 = true :=
  HatP1.exacto_32_74
theorem exacto_32_75 : pairOK_exacto t32 t75 = true :=
  HatP1.exacto_32_75
theorem exacto_32_76 : pairOK_exacto t32 t76 = true :=
  HatP1.exacto_32_76
theorem exacto_33_0 : pairOK_exacto t33 t0 = true :=
  HatP1.exacto_33_0
theorem exacto_33_1 : pairOK_exacto t33 t1 = true :=
  HatP1.exacto_33_1
theorem exacto_33_2 : pairOK_exacto t33 t2 = true :=
  HatP1.exacto_33_2
theorem exacto_33_3 : pairOK_exacto t33 t3 = true :=
  HatP1.exacto_33_3
theorem exacto_33_4 : pairOK_exacto t33 t4 = true :=
  HatP1.exacto_33_4
theorem exacto_33_5 : pairOK_exacto t33 t5 = true :=
  HatP1.exacto_33_5
theorem exacto_33_6 : pairOK_exacto t33 t6 = true :=
  HatP1.exacto_33_6
theorem exacto_33_7 : pairOK_exacto t33 t7 = true :=
  HatP1.exacto_33_7
theorem exacto_33_8 : pairOK_exacto t33 t8 = true :=
  HatP1.exacto_33_8
theorem exacto_33_9 : pairOK_exacto t33 t9 = true :=
  HatP1.exacto_33_9
theorem exacto_33_10 : pairOK_exacto t33 t10 = true :=
  HatP1.exacto_33_10
theorem exacto_33_11 : pairOK_exacto t33 t11 = true :=
  HatP1.exacto_33_11
theorem exacto_33_12 : pairOK_exacto t33 t12 = true :=
  HatP1.exacto_33_12
theorem exacto_33_13 : pairOK_exacto t33 t13 = true :=
  HatP1.exacto_33_13
theorem exacto_33_14 : pairOK_exacto t33 t14 = true :=
  HatP1.exacto_33_14
theorem exacto_33_15 : pairOK_exacto t33 t15 = true :=
  HatP1.exacto_33_15
theorem exacto_33_16 : pairOK_exacto t33 t16 = true :=
  HatP1.exacto_33_16
theorem exacto_33_17 : pairOK_exacto t33 t17 = true :=
  HatP1.exacto_33_17
theorem exacto_33_18 : pairOK_exacto t33 t18 = true :=
  HatP1.exacto_33_18
theorem exacto_33_19 : pairOK_exacto t33 t19 = true :=
  HatP1.exacto_33_19
theorem exacto_33_20 : pairOK_exacto t33 t20 = true :=
  HatP1.exacto_33_20
theorem exacto_33_21 : pairOK_exacto t33 t21 = true :=
  HatP1.exacto_33_21
theorem exacto_33_22 : pairOK_exacto t33 t22 = true :=
  HatP1.exacto_33_22
theorem exacto_33_23 : pairOK_exacto t33 t23 = true :=
  HatP1.exacto_33_23
theorem exacto_33_24 : pairOK_exacto t33 t24 = true :=
  HatP1.exacto_33_24
theorem exacto_33_25 : pairOK_exacto t33 t25 = true :=
  HatP1.exacto_33_25
theorem exacto_33_26 : pairOK_exacto t33 t26 = true :=
  HatP1.exacto_33_26
theorem exacto_33_27 : pairOK_exacto t33 t27 = true :=
  HatP1.exacto_33_27
theorem exacto_33_28 : pairOK_exacto t33 t28 = true :=
  HatP1.exacto_33_28
theorem exacto_33_29 : pairOK_exacto t33 t29 = true :=
  HatP1.exacto_33_29
theorem exacto_33_30 : pairOK_exacto t33 t30 = true :=
  HatP1.exacto_33_30
theorem exacto_33_31 : pairOK_exacto t33 t31 = true :=
  HatP1.exacto_33_31
theorem exacto_33_32 : pairOK_exacto t33 t32 = true :=
  HatP1.exacto_33_32
theorem exacto_33_34 : pairOK_exacto t33 t34 = true :=
  HatP1.exacto_33_34
theorem exacto_33_35 : pairOK_exacto t33 t35 = true :=
  HatP1.exacto_33_35
theorem exacto_33_36 : pairOK_exacto t33 t36 = true :=
  HatP1.exacto_33_36
theorem exacto_33_37 : pairOK_exacto t33 t37 = true :=
  HatP1.exacto_33_37
theorem exacto_33_38 : pairOK_exacto t33 t38 = true :=
  HatP1.exacto_33_38
theorem exacto_33_39 : pairOK_exacto t33 t39 = true :=
  HatP1.exacto_33_39
theorem exacto_33_40 : pairOK_exacto t33 t40 = true :=
  HatP1.exacto_33_40
theorem exacto_33_41 : pairOK_exacto t33 t41 = true :=
  HatP1.exacto_33_41
theorem exacto_33_42 : pairOK_exacto t33 t42 = true :=
  HatP1.exacto_33_42
theorem exacto_33_43 : pairOK_exacto t33 t43 = true :=
  HatP1.exacto_33_43
theorem exacto_33_44 : pairOK_exacto t33 t44 = true :=
  HatP1.exacto_33_44
theorem exacto_33_45 : pairOK_exacto t33 t45 = true :=
  HatP1.exacto_33_45
theorem exacto_33_46 : pairOK_exacto t33 t46 = true :=
  HatP1.exacto_33_46
theorem exacto_33_47 : pairOK_exacto t33 t47 = true :=
  HatP1.exacto_33_47
theorem exacto_33_48 : pairOK_exacto t33 t48 = true :=
  HatP1.exacto_33_48
theorem exacto_33_49 : pairOK_exacto t33 t49 = true :=
  HatP1.exacto_33_49
theorem exacto_33_50 : pairOK_exacto t33 t50 = true :=
  HatP1.exacto_33_50
theorem exacto_33_51 : pairOK_exacto t33 t51 = true :=
  HatP1.exacto_33_51
theorem exacto_33_52 : pairOK_exacto t33 t52 = true :=
  HatP1.exacto_33_52
theorem exacto_33_53 : pairOK_exacto t33 t53 = true :=
  HatP1.exacto_33_53
theorem exacto_33_54 : pairOK_exacto t33 t54 = true :=
  HatP1.exacto_33_54
theorem exacto_33_55 : pairOK_exacto t33 t55 = true :=
  HatP1.exacto_33_55
theorem exacto_33_56 : pairOK_exacto t33 t56 = true :=
  HatP1.exacto_33_56
theorem exacto_33_58 : pairOK_exacto t33 t58 = true :=
  HatP1.exacto_33_58
theorem exacto_33_59 : pairOK_exacto t33 t59 = true :=
  HatP1.exacto_33_59
theorem exacto_33_60 : pairOK_exacto t33 t60 = true :=
  HatP1.exacto_33_60
theorem exacto_33_61 : pairOK_exacto t33 t61 = true :=
  HatP1.exacto_33_61
theorem exacto_33_62 : pairOK_exacto t33 t62 = true :=
  HatP1.exacto_33_62
theorem exacto_33_63 : pairOK_exacto t33 t63 = true :=
  HatP1.exacto_33_63
theorem exacto_33_64 : pairOK_exacto t33 t64 = true :=
  HatP1.exacto_33_64
theorem exacto_33_65 : pairOK_exacto t33 t65 = true :=
  HatP1.exacto_33_65
theorem exacto_33_66 : pairOK_exacto t33 t66 = true :=
  HatP1.exacto_33_66
theorem exacto_33_67 : pairOK_exacto t33 t67 = true :=
  HatP1.exacto_33_67
theorem exacto_33_68 : pairOK_exacto t33 t68 = true :=
  HatP1.exacto_33_68
theorem exacto_33_69 : pairOK_exacto t33 t69 = true :=
  HatP1.exacto_33_69
theorem exacto_33_70 : pairOK_exacto t33 t70 = true :=
  HatP1.exacto_33_70
theorem exacto_33_71 : pairOK_exacto t33 t71 = true :=
  HatP1.exacto_33_71
theorem exacto_33_72 : pairOK_exacto t33 t72 = true :=
  HatP1.exacto_33_72
theorem exacto_33_73 : pairOK_exacto t33 t73 = true :=
  HatP1.exacto_33_73
theorem exacto_33_74 : pairOK_exacto t33 t74 = true :=
  HatP1.exacto_33_74
theorem exacto_33_75 : pairOK_exacto t33 t75 = true :=
  HatP1.exacto_33_75
theorem exacto_33_76 : pairOK_exacto t33 t76 = true :=
  HatP1.exacto_33_76
theorem exacto_34_0 : pairOK_exacto t34 t0 = true :=
  HatP1.exacto_34_0
theorem exacto_34_1 : pairOK_exacto t34 t1 = true :=
  HatP1.exacto_34_1
theorem exacto_34_2 : pairOK_exacto t34 t2 = true :=
  HatP1.exacto_34_2
theorem exacto_34_3 : pairOK_exacto t34 t3 = true :=
  HatP1.exacto_34_3
theorem exacto_34_4 : pairOK_exacto t34 t4 = true :=
  HatP1.exacto_34_4
theorem exacto_34_5 : pairOK_exacto t34 t5 = true :=
  HatP1.exacto_34_5
theorem exacto_34_6 : pairOK_exacto t34 t6 = true :=
  HatP1.exacto_34_6
theorem exacto_34_7 : pairOK_exacto t34 t7 = true :=
  HatP1.exacto_34_7
theorem exacto_34_8 : pairOK_exacto t34 t8 = true :=
  HatP1.exacto_34_8
theorem exacto_34_9 : pairOK_exacto t34 t9 = true :=
  HatP1.exacto_34_9
theorem exacto_34_10 : pairOK_exacto t34 t10 = true :=
  HatP1.exacto_34_10
theorem exacto_34_11 : pairOK_exacto t34 t11 = true :=
  HatP1.exacto_34_11
theorem exacto_34_12 : pairOK_exacto t34 t12 = true :=
  HatP1.exacto_34_12
theorem exacto_34_13 : pairOK_exacto t34 t13 = true :=
  HatP1.exacto_34_13
theorem exacto_34_14 : pairOK_exacto t34 t14 = true :=
  HatP1.exacto_34_14
theorem exacto_34_15 : pairOK_exacto t34 t15 = true :=
  HatP1.exacto_34_15
theorem exacto_34_16 : pairOK_exacto t34 t16 = true :=
  HatP1.exacto_34_16
theorem exacto_34_17 : pairOK_exacto t34 t17 = true :=
  HatP1.exacto_34_17
theorem exacto_34_18 : pairOK_exacto t34 t18 = true :=
  HatP1.exacto_34_18
theorem exacto_34_19 : pairOK_exacto t34 t19 = true :=
  HatP1.exacto_34_19
theorem exacto_34_20 : pairOK_exacto t34 t20 = true :=
  HatP1.exacto_34_20
theorem exacto_34_21 : pairOK_exacto t34 t21 = true :=
  HatP1.exacto_34_21
theorem exacto_34_22 : pairOK_exacto t34 t22 = true :=
  HatP1.exacto_34_22
theorem exacto_34_23 : pairOK_exacto t34 t23 = true :=
  HatP1.exacto_34_23
theorem exacto_34_24 : pairOK_exacto t34 t24 = true :=
  HatP1.exacto_34_24
theorem exacto_34_25 : pairOK_exacto t34 t25 = true :=
  HatP1.exacto_34_25
theorem exacto_34_26 : pairOK_exacto t34 t26 = true :=
  HatP1.exacto_34_26
theorem exacto_34_27 : pairOK_exacto t34 t27 = true :=
  HatP1.exacto_34_27
theorem exacto_34_28 : pairOK_exacto t34 t28 = true :=
  HatP1.exacto_34_28
theorem exacto_34_29 : pairOK_exacto t34 t29 = true :=
  HatP1.exacto_34_29
theorem exacto_34_30 : pairOK_exacto t34 t30 = true :=
  HatP1.exacto_34_30
theorem exacto_34_31 : pairOK_exacto t34 t31 = true :=
  HatP1.exacto_34_31
theorem exacto_34_32 : pairOK_exacto t34 t32 = true :=
  HatP1.exacto_34_32
theorem exacto_34_33 : pairOK_exacto t34 t33 = true :=
  HatP1.exacto_34_33
theorem exacto_34_35 : pairOK_exacto t34 t35 = true :=
  HatP1.exacto_34_35
theorem exacto_34_36 : pairOK_exacto t34 t36 = true :=
  HatP1.exacto_34_36
theorem exacto_34_37 : pairOK_exacto t34 t37 = true :=
  HatP1.exacto_34_37
theorem exacto_34_38 : pairOK_exacto t34 t38 = true :=
  HatP1.exacto_34_38
theorem exacto_34_39 : pairOK_exacto t34 t39 = true :=
  HatP1.exacto_34_39
theorem exacto_34_40 : pairOK_exacto t34 t40 = true :=
  HatP1.exacto_34_40
theorem exacto_34_41 : pairOK_exacto t34 t41 = true :=
  HatP1.exacto_34_41
theorem exacto_34_42 : pairOK_exacto t34 t42 = true :=
  HatP1.exacto_34_42
theorem exacto_34_43 : pairOK_exacto t34 t43 = true :=
  HatP1.exacto_34_43
theorem exacto_34_44 : pairOK_exacto t34 t44 = true :=
  HatP1.exacto_34_44
theorem exacto_34_45 : pairOK_exacto t34 t45 = true :=
  HatP1.exacto_34_45
theorem exacto_34_46 : pairOK_exacto t34 t46 = true :=
  HatP1.exacto_34_46
theorem exacto_34_47 : pairOK_exacto t34 t47 = true :=
  HatP1.exacto_34_47
theorem exacto_34_48 : pairOK_exacto t34 t48 = true :=
  HatP1.exacto_34_48
theorem exacto_34_49 : pairOK_exacto t34 t49 = true :=
  HatP1.exacto_34_49
theorem exacto_34_50 : pairOK_exacto t34 t50 = true :=
  HatP1.exacto_34_50
theorem exacto_34_51 : pairOK_exacto t34 t51 = true :=
  HatP1.exacto_34_51
theorem exacto_34_52 : pairOK_exacto t34 t52 = true :=
  HatP1.exacto_34_52
theorem exacto_34_53 : pairOK_exacto t34 t53 = true :=
  HatP1.exacto_34_53
theorem exacto_34_54 : pairOK_exacto t34 t54 = true :=
  HatP1.exacto_34_54
theorem exacto_34_55 : pairOK_exacto t34 t55 = true :=
  HatP1.exacto_34_55
theorem exacto_34_56 : pairOK_exacto t34 t56 = true :=
  HatP1.exacto_34_56
theorem exacto_34_58 : pairOK_exacto t34 t58 = true :=
  HatP1.exacto_34_58
theorem exacto_34_59 : pairOK_exacto t34 t59 = true :=
  HatP1.exacto_34_59
theorem exacto_34_60 : pairOK_exacto t34 t60 = true :=
  HatP1.exacto_34_60
theorem exacto_34_61 : pairOK_exacto t34 t61 = true :=
  HatP1.exacto_34_61
theorem exacto_34_62 : pairOK_exacto t34 t62 = true :=
  HatP1.exacto_34_62
theorem exacto_34_63 : pairOK_exacto t34 t63 = true :=
  HatP1.exacto_34_63
theorem exacto_34_64 : pairOK_exacto t34 t64 = true :=
  HatP1.exacto_34_64
theorem exacto_34_65 : pairOK_exacto t34 t65 = true :=
  HatP1.exacto_34_65
theorem exacto_34_66 : pairOK_exacto t34 t66 = true :=
  HatP1.exacto_34_66
theorem exacto_34_67 : pairOK_exacto t34 t67 = true :=
  HatP1.exacto_34_67
theorem exacto_34_68 : pairOK_exacto t34 t68 = true :=
  HatP1.exacto_34_68
theorem exacto_34_69 : pairOK_exacto t34 t69 = true :=
  HatP1.exacto_34_69
theorem exacto_34_70 : pairOK_exacto t34 t70 = true :=
  HatP1.exacto_34_70
theorem exacto_34_71 : pairOK_exacto t34 t71 = true :=
  HatP1.exacto_34_71
theorem exacto_34_72 : pairOK_exacto t34 t72 = true :=
  HatP1.exacto_34_72
theorem exacto_34_73 : pairOK_exacto t34 t73 = true :=
  HatP1.exacto_34_73
theorem exacto_34_74 : pairOK_exacto t34 t74 = true :=
  HatP1.exacto_34_74
theorem exacto_34_75 : pairOK_exacto t34 t75 = true :=
  HatP1.exacto_34_75
theorem exacto_34_76 : pairOK_exacto t34 t76 = true :=
  HatP1.exacto_34_76
theorem exacto_35_0 : pairOK_exacto t35 t0 = true :=
  HatP1.exacto_35_0
theorem exacto_35_1 : pairOK_exacto t35 t1 = true :=
  HatP1.exacto_35_1
theorem exacto_35_2 : pairOK_exacto t35 t2 = true :=
  HatP1.exacto_35_2
theorem exacto_35_3 : pairOK_exacto t35 t3 = true :=
  HatP1.exacto_35_3
theorem exacto_35_4 : pairOK_exacto t35 t4 = true :=
  HatP1.exacto_35_4
theorem exacto_35_5 : pairOK_exacto t35 t5 = true :=
  HatP1.exacto_35_5
theorem exacto_35_6 : pairOK_exacto t35 t6 = true :=
  HatP1.exacto_35_6
theorem exacto_35_7 : pairOK_exacto t35 t7 = true :=
  HatP1.exacto_35_7
theorem exacto_35_8 : pairOK_exacto t35 t8 = true :=
  HatP1.exacto_35_8
theorem exacto_35_9 : pairOK_exacto t35 t9 = true :=
  HatP1.exacto_35_9
theorem exacto_35_10 : pairOK_exacto t35 t10 = true :=
  HatP1.exacto_35_10
theorem exacto_35_11 : pairOK_exacto t35 t11 = true :=
  HatP1.exacto_35_11
theorem exacto_35_12 : pairOK_exacto t35 t12 = true :=
  HatP1.exacto_35_12
theorem exacto_35_13 : pairOK_exacto t35 t13 = true :=
  HatP1.exacto_35_13
theorem exacto_35_14 : pairOK_exacto t35 t14 = true :=
  HatP1.exacto_35_14
theorem exacto_35_15 : pairOK_exacto t35 t15 = true :=
  HatP1.exacto_35_15
theorem exacto_35_16 : pairOK_exacto t35 t16 = true :=
  HatP1.exacto_35_16
theorem exacto_35_17 : pairOK_exacto t35 t17 = true :=
  HatP1.exacto_35_17
theorem exacto_35_18 : pairOK_exacto t35 t18 = true :=
  HatP1.exacto_35_18
theorem exacto_35_19 : pairOK_exacto t35 t19 = true :=
  HatP1.exacto_35_19
theorem exacto_35_20 : pairOK_exacto t35 t20 = true :=
  HatP1.exacto_35_20
theorem exacto_35_21 : pairOK_exacto t35 t21 = true :=
  HatP1.exacto_35_21
theorem exacto_35_22 : pairOK_exacto t35 t22 = true :=
  HatP1.exacto_35_22
theorem exacto_35_23 : pairOK_exacto t35 t23 = true :=
  HatP1.exacto_35_23
theorem exacto_35_24 : pairOK_exacto t35 t24 = true :=
  HatP1.exacto_35_24
theorem exacto_35_25 : pairOK_exacto t35 t25 = true :=
  HatP1.exacto_35_25
theorem exacto_35_26 : pairOK_exacto t35 t26 = true :=
  HatP1.exacto_35_26
theorem exacto_35_27 : pairOK_exacto t35 t27 = true :=
  HatP1.exacto_35_27
theorem exacto_35_28 : pairOK_exacto t35 t28 = true :=
  HatP1.exacto_35_28
theorem exacto_35_29 : pairOK_exacto t35 t29 = true :=
  HatP1.exacto_35_29
theorem exacto_35_30 : pairOK_exacto t35 t30 = true :=
  HatP1.exacto_35_30
theorem exacto_35_31 : pairOK_exacto t35 t31 = true :=
  HatP1.exacto_35_31
theorem exacto_35_32 : pairOK_exacto t35 t32 = true :=
  HatP1.exacto_35_32
theorem exacto_35_33 : pairOK_exacto t35 t33 = true :=
  HatP1.exacto_35_33
theorem exacto_35_34 : pairOK_exacto t35 t34 = true :=
  HatP1.exacto_35_34
theorem exacto_35_36 : pairOK_exacto t35 t36 = true :=
  HatP1.exacto_35_36
theorem exacto_35_37 : pairOK_exacto t35 t37 = true :=
  HatP1.exacto_35_37
theorem exacto_35_38 : pairOK_exacto t35 t38 = true :=
  HatP1.exacto_35_38
theorem exacto_35_39 : pairOK_exacto t35 t39 = true :=
  HatP1.exacto_35_39
theorem exacto_35_40 : pairOK_exacto t35 t40 = true :=
  HatP1.exacto_35_40
theorem exacto_35_41 : pairOK_exacto t35 t41 = true :=
  HatP1.exacto_35_41
theorem exacto_35_42 : pairOK_exacto t35 t42 = true :=
  HatP1.exacto_35_42
theorem exacto_35_43 : pairOK_exacto t35 t43 = true :=
  HatP1.exacto_35_43
theorem exacto_35_44 : pairOK_exacto t35 t44 = true :=
  HatP1.exacto_35_44
theorem exacto_35_45 : pairOK_exacto t35 t45 = true :=
  HatP1.exacto_35_45
theorem exacto_35_46 : pairOK_exacto t35 t46 = true :=
  HatP1.exacto_35_46
theorem exacto_35_47 : pairOK_exacto t35 t47 = true :=
  HatP1.exacto_35_47
theorem exacto_35_48 : pairOK_exacto t35 t48 = true :=
  HatP1.exacto_35_48
theorem exacto_35_49 : pairOK_exacto t35 t49 = true :=
  HatP1.exacto_35_49
theorem exacto_35_50 : pairOK_exacto t35 t50 = true :=
  HatP1.exacto_35_50
theorem exacto_35_51 : pairOK_exacto t35 t51 = true :=
  HatP1.exacto_35_51
theorem exacto_35_52 : pairOK_exacto t35 t52 = true :=
  HatP1.exacto_35_52
theorem exacto_35_53 : pairOK_exacto t35 t53 = true :=
  HatP1.exacto_35_53
theorem exacto_35_54 : pairOK_exacto t35 t54 = true :=
  HatP1.exacto_35_54
theorem exacto_35_55 : pairOK_exacto t35 t55 = true :=
  HatP1.exacto_35_55
theorem exacto_35_56 : pairOK_exacto t35 t56 = true :=
  HatP1.exacto_35_56
theorem exacto_35_58 : pairOK_exacto t35 t58 = true :=
  HatP1.exacto_35_58
theorem exacto_35_59 : pairOK_exacto t35 t59 = true :=
  HatP1.exacto_35_59
theorem exacto_35_60 : pairOK_exacto t35 t60 = true :=
  HatP1.exacto_35_60
theorem exacto_35_61 : pairOK_exacto t35 t61 = true :=
  HatP1.exacto_35_61
theorem exacto_35_62 : pairOK_exacto t35 t62 = true :=
  HatP1.exacto_35_62
theorem exacto_35_63 : pairOK_exacto t35 t63 = true :=
  HatP1.exacto_35_63
theorem exacto_35_64 : pairOK_exacto t35 t64 = true :=
  HatP1.exacto_35_64
theorem exacto_35_65 : pairOK_exacto t35 t65 = true :=
  HatP1.exacto_35_65
theorem exacto_35_66 : pairOK_exacto t35 t66 = true :=
  HatP1.exacto_35_66
theorem exacto_35_67 : pairOK_exacto t35 t67 = true :=
  HatP1.exacto_35_67
theorem exacto_35_68 : pairOK_exacto t35 t68 = true :=
  HatP1.exacto_35_68
theorem exacto_35_69 : pairOK_exacto t35 t69 = true :=
  HatP1.exacto_35_69
theorem exacto_35_70 : pairOK_exacto t35 t70 = true :=
  HatP1.exacto_35_70
theorem exacto_35_71 : pairOK_exacto t35 t71 = true :=
  HatP1.exacto_35_71
theorem exacto_35_72 : pairOK_exacto t35 t72 = true :=
  HatP1.exacto_35_72
theorem exacto_35_73 : pairOK_exacto t35 t73 = true :=
  HatP1.exacto_35_73
theorem exacto_35_74 : pairOK_exacto t35 t74 = true :=
  HatP1.exacto_35_74
theorem exacto_35_75 : pairOK_exacto t35 t75 = true :=
  HatP1.exacto_35_75
theorem exacto_35_76 : pairOK_exacto t35 t76 = true :=
  HatP1.exacto_35_76
theorem exacto_36_0 : pairOK_exacto t36 t0 = true :=
  HatP1.exacto_36_0
theorem exacto_36_1 : pairOK_exacto t36 t1 = true :=
  HatP1.exacto_36_1
theorem exacto_36_2 : pairOK_exacto t36 t2 = true :=
  HatP1.exacto_36_2
theorem exacto_36_3 : pairOK_exacto t36 t3 = true :=
  HatP1.exacto_36_3
theorem exacto_36_4 : pairOK_exacto t36 t4 = true :=
  HatP1.exacto_36_4
theorem exacto_36_5 : pairOK_exacto t36 t5 = true :=
  HatP1.exacto_36_5
theorem exacto_36_6 : pairOK_exacto t36 t6 = true :=
  HatP1.exacto_36_6
theorem exacto_36_7 : pairOK_exacto t36 t7 = true :=
  HatP1.exacto_36_7
theorem exacto_36_8 : pairOK_exacto t36 t8 = true :=
  HatP1.exacto_36_8
theorem exacto_36_9 : pairOK_exacto t36 t9 = true :=
  HatP1.exacto_36_9
theorem exacto_36_10 : pairOK_exacto t36 t10 = true :=
  HatP1.exacto_36_10
theorem exacto_36_11 : pairOK_exacto t36 t11 = true :=
  HatP1.exacto_36_11
theorem exacto_36_12 : pairOK_exacto t36 t12 = true :=
  HatP1.exacto_36_12
theorem exacto_36_13 : pairOK_exacto t36 t13 = true :=
  HatP1.exacto_36_13
theorem exacto_36_14 : pairOK_exacto t36 t14 = true :=
  HatP1.exacto_36_14
theorem exacto_36_15 : pairOK_exacto t36 t15 = true :=
  HatP1.exacto_36_15
theorem exacto_36_16 : pairOK_exacto t36 t16 = true :=
  HatP1.exacto_36_16
theorem exacto_36_17 : pairOK_exacto t36 t17 = true :=
  HatP1.exacto_36_17
theorem exacto_36_18 : pairOK_exacto t36 t18 = true :=
  HatP1.exacto_36_18
theorem exacto_36_19 : pairOK_exacto t36 t19 = true :=
  HatP1.exacto_36_19
theorem exacto_36_20 : pairOK_exacto t36 t20 = true :=
  HatP1.exacto_36_20
theorem exacto_36_21 : pairOK_exacto t36 t21 = true :=
  HatP1.exacto_36_21
theorem exacto_36_22 : pairOK_exacto t36 t22 = true :=
  HatP1.exacto_36_22
theorem exacto_36_23 : pairOK_exacto t36 t23 = true :=
  HatP1.exacto_36_23
theorem exacto_36_24 : pairOK_exacto t36 t24 = true :=
  HatP1.exacto_36_24
theorem exacto_36_25 : pairOK_exacto t36 t25 = true :=
  HatP1.exacto_36_25
theorem exacto_36_26 : pairOK_exacto t36 t26 = true :=
  HatP1.exacto_36_26
theorem exacto_36_27 : pairOK_exacto t36 t27 = true :=
  HatP1.exacto_36_27
theorem exacto_36_28 : pairOK_exacto t36 t28 = true :=
  HatP1.exacto_36_28
theorem exacto_36_29 : pairOK_exacto t36 t29 = true :=
  HatP1.exacto_36_29
theorem exacto_36_30 : pairOK_exacto t36 t30 = true :=
  HatP1.exacto_36_30
theorem exacto_36_31 : pairOK_exacto t36 t31 = true :=
  HatP1.exacto_36_31
theorem exacto_36_32 : pairOK_exacto t36 t32 = true :=
  HatP1.exacto_36_32
theorem exacto_36_33 : pairOK_exacto t36 t33 = true :=
  HatP1.exacto_36_33
theorem exacto_36_34 : pairOK_exacto t36 t34 = true :=
  HatP1.exacto_36_34
theorem exacto_36_35 : pairOK_exacto t36 t35 = true :=
  HatP1.exacto_36_35
theorem exacto_36_37 : pairOK_exacto t36 t37 = true :=
  HatP1.exacto_36_37
theorem exacto_36_38 : pairOK_exacto t36 t38 = true :=
  HatP1.exacto_36_38
theorem exacto_36_39 : pairOK_exacto t36 t39 = true :=
  HatP1.exacto_36_39
theorem exacto_36_40 : pairOK_exacto t36 t40 = true :=
  HatP1.exacto_36_40
theorem exacto_36_41 : pairOK_exacto t36 t41 = true :=
  HatP1.exacto_36_41
theorem exacto_36_42 : pairOK_exacto t36 t42 = true :=
  HatP1.exacto_36_42
theorem exacto_36_43 : pairOK_exacto t36 t43 = true :=
  HatP1.exacto_36_43
theorem exacto_36_44 : pairOK_exacto t36 t44 = true :=
  HatP1.exacto_36_44
theorem exacto_36_45 : pairOK_exacto t36 t45 = true :=
  HatP1.exacto_36_45
theorem exacto_36_46 : pairOK_exacto t36 t46 = true :=
  HatP1.exacto_36_46
theorem exacto_36_47 : pairOK_exacto t36 t47 = true :=
  HatP1.exacto_36_47
theorem exacto_36_48 : pairOK_exacto t36 t48 = true :=
  HatP1.exacto_36_48
theorem exacto_36_49 : pairOK_exacto t36 t49 = true :=
  HatP1.exacto_36_49
theorem exacto_36_50 : pairOK_exacto t36 t50 = true :=
  HatP1.exacto_36_50
theorem exacto_36_51 : pairOK_exacto t36 t51 = true :=
  HatP1.exacto_36_51
theorem exacto_36_52 : pairOK_exacto t36 t52 = true :=
  HatP1.exacto_36_52
theorem exacto_36_53 : pairOK_exacto t36 t53 = true :=
  HatP1.exacto_36_53
theorem exacto_36_54 : pairOK_exacto t36 t54 = true :=
  HatP1.exacto_36_54
theorem exacto_36_55 : pairOK_exacto t36 t55 = true :=
  HatP1.exacto_36_55
theorem exacto_36_56 : pairOK_exacto t36 t56 = true :=
  HatP1.exacto_36_56
theorem exacto_36_58 : pairOK_exacto t36 t58 = true :=
  HatP1.exacto_36_58
theorem exacto_36_59 : pairOK_exacto t36 t59 = true :=
  HatP1.exacto_36_59
theorem exacto_36_60 : pairOK_exacto t36 t60 = true :=
  HatP1.exacto_36_60
theorem exacto_36_61 : pairOK_exacto t36 t61 = true :=
  HatP1.exacto_36_61
theorem exacto_36_62 : pairOK_exacto t36 t62 = true :=
  HatP1.exacto_36_62
theorem exacto_36_63 : pairOK_exacto t36 t63 = true :=
  HatP1.exacto_36_63
theorem exacto_36_64 : pairOK_exacto t36 t64 = true :=
  HatP1.exacto_36_64
theorem exacto_36_65 : pairOK_exacto t36 t65 = true :=
  HatP1.exacto_36_65
theorem exacto_36_66 : pairOK_exacto t36 t66 = true :=
  HatP1.exacto_36_66
theorem exacto_36_67 : pairOK_exacto t36 t67 = true :=
  HatP1.exacto_36_67
theorem exacto_36_68 : pairOK_exacto t36 t68 = true :=
  HatP1.exacto_36_68
theorem exacto_36_69 : pairOK_exacto t36 t69 = true :=
  HatP1.exacto_36_69
theorem exacto_36_70 : pairOK_exacto t36 t70 = true :=
  HatP1.exacto_36_70
theorem exacto_36_71 : pairOK_exacto t36 t71 = true :=
  HatP1.exacto_36_71
theorem exacto_36_72 : pairOK_exacto t36 t72 = true :=
  HatP1.exacto_36_72
theorem exacto_36_73 : pairOK_exacto t36 t73 = true :=
  HatP1.exacto_36_73
theorem exacto_36_74 : pairOK_exacto t36 t74 = true :=
  HatP1.exacto_36_74
theorem exacto_36_75 : pairOK_exacto t36 t75 = true :=
  HatP1.exacto_36_75
theorem exacto_36_76 : pairOK_exacto t36 t76 = true :=
  HatP1.exacto_36_76
theorem exacto_37_0 : pairOK_exacto t37 t0 = true :=
  HatP1.exacto_37_0
theorem exacto_37_1 : pairOK_exacto t37 t1 = true :=
  HatP1.exacto_37_1
theorem exacto_37_2 : pairOK_exacto t37 t2 = true :=
  HatP1.exacto_37_2
theorem exacto_37_3 : pairOK_exacto t37 t3 = true :=
  HatP1.exacto_37_3
theorem exacto_37_4 : pairOK_exacto t37 t4 = true :=
  HatP1.exacto_37_4
theorem exacto_37_5 : pairOK_exacto t37 t5 = true :=
  HatP1.exacto_37_5
theorem exacto_37_6 : pairOK_exacto t37 t6 = true :=
  HatP1.exacto_37_6
theorem exacto_37_7 : pairOK_exacto t37 t7 = true :=
  HatP1.exacto_37_7
theorem exacto_37_8 : pairOK_exacto t37 t8 = true :=
  HatP1.exacto_37_8
theorem exacto_37_9 : pairOK_exacto t37 t9 = true :=
  HatP1.exacto_37_9
theorem exacto_37_10 : pairOK_exacto t37 t10 = true :=
  HatP1.exacto_37_10
theorem exacto_37_11 : pairOK_exacto t37 t11 = true :=
  HatP1.exacto_37_11
theorem exacto_37_12 : pairOK_exacto t37 t12 = true :=
  HatP1.exacto_37_12
theorem exacto_37_13 : pairOK_exacto t37 t13 = true :=
  HatP1.exacto_37_13
theorem exacto_37_14 : pairOK_exacto t37 t14 = true :=
  HatP1.exacto_37_14
theorem exacto_37_15 : pairOK_exacto t37 t15 = true :=
  HatP1.exacto_37_15
theorem exacto_37_16 : pairOK_exacto t37 t16 = true :=
  HatP1.exacto_37_16
theorem exacto_37_17 : pairOK_exacto t37 t17 = true :=
  HatP1.exacto_37_17
theorem exacto_37_18 : pairOK_exacto t37 t18 = true :=
  HatP1.exacto_37_18
theorem exacto_37_19 : pairOK_exacto t37 t19 = true :=
  HatP1.exacto_37_19
theorem exacto_37_20 : pairOK_exacto t37 t20 = true :=
  HatP1.exacto_37_20
theorem exacto_37_21 : pairOK_exacto t37 t21 = true :=
  HatP1.exacto_37_21
theorem exacto_37_22 : pairOK_exacto t37 t22 = true :=
  HatP1.exacto_37_22
theorem exacto_37_23 : pairOK_exacto t37 t23 = true :=
  HatP1.exacto_37_23
theorem exacto_37_24 : pairOK_exacto t37 t24 = true :=
  HatP1.exacto_37_24
theorem exacto_37_25 : pairOK_exacto t37 t25 = true :=
  HatP1.exacto_37_25
theorem exacto_37_26 : pairOK_exacto t37 t26 = true :=
  HatP1.exacto_37_26
theorem exacto_37_27 : pairOK_exacto t37 t27 = true :=
  HatP1.exacto_37_27
theorem exacto_37_28 : pairOK_exacto t37 t28 = true :=
  HatP1.exacto_37_28
theorem exacto_37_29 : pairOK_exacto t37 t29 = true :=
  HatP1.exacto_37_29
theorem exacto_37_30 : pairOK_exacto t37 t30 = true :=
  HatP1.exacto_37_30
theorem exacto_37_31 : pairOK_exacto t37 t31 = true :=
  HatP1.exacto_37_31
theorem exacto_37_32 : pairOK_exacto t37 t32 = true :=
  HatP1.exacto_37_32
theorem exacto_37_33 : pairOK_exacto t37 t33 = true :=
  HatP1.exacto_37_33
theorem exacto_37_34 : pairOK_exacto t37 t34 = true :=
  HatP1.exacto_37_34
theorem exacto_37_35 : pairOK_exacto t37 t35 = true :=
  HatP1.exacto_37_35
theorem exacto_37_36 : pairOK_exacto t37 t36 = true :=
  HatP1.exacto_37_36
theorem exacto_37_38 : pairOK_exacto t37 t38 = true :=
  HatP1.exacto_37_38
theorem exacto_37_39 : pairOK_exacto t37 t39 = true :=
  HatP1.exacto_37_39
theorem exacto_37_40 : pairOK_exacto t37 t40 = true :=
  HatP1.exacto_37_40
theorem exacto_37_41 : pairOK_exacto t37 t41 = true :=
  HatP1.exacto_37_41
theorem exacto_37_42 : pairOK_exacto t37 t42 = true :=
  HatP1.exacto_37_42
theorem exacto_37_43 : pairOK_exacto t37 t43 = true :=
  HatP1.exacto_37_43
theorem exacto_37_44 : pairOK_exacto t37 t44 = true :=
  HatP1.exacto_37_44
theorem exacto_37_45 : pairOK_exacto t37 t45 = true :=
  HatP1.exacto_37_45
theorem exacto_37_46 : pairOK_exacto t37 t46 = true :=
  HatP1.exacto_37_46
theorem exacto_37_47 : pairOK_exacto t37 t47 = true :=
  HatP1.exacto_37_47
theorem exacto_37_48 : pairOK_exacto t37 t48 = true :=
  HatP1.exacto_37_48
theorem exacto_37_49 : pairOK_exacto t37 t49 = true :=
  HatP1.exacto_37_49
theorem exacto_37_50 : pairOK_exacto t37 t50 = true :=
  HatP1.exacto_37_50
theorem exacto_37_51 : pairOK_exacto t37 t51 = true :=
  HatP1.exacto_37_51
theorem exacto_37_52 : pairOK_exacto t37 t52 = true :=
  HatP1.exacto_37_52
theorem exacto_37_53 : pairOK_exacto t37 t53 = true :=
  HatP1.exacto_37_53
theorem exacto_37_54 : pairOK_exacto t37 t54 = true :=
  HatP1.exacto_37_54
theorem exacto_37_55 : pairOK_exacto t37 t55 = true :=
  HatP1.exacto_37_55
theorem exacto_37_56 : pairOK_exacto t37 t56 = true :=
  HatP1.exacto_37_56
theorem exacto_37_58 : pairOK_exacto t37 t58 = true :=
  HatP1.exacto_37_58
theorem exacto_37_59 : pairOK_exacto t37 t59 = true :=
  HatP1.exacto_37_59
theorem exacto_37_60 : pairOK_exacto t37 t60 = true :=
  HatP1.exacto_37_60
theorem exacto_37_61 : pairOK_exacto t37 t61 = true :=
  HatP1.exacto_37_61
theorem exacto_37_62 : pairOK_exacto t37 t62 = true :=
  HatP1.exacto_37_62
theorem exacto_37_63 : pairOK_exacto t37 t63 = true :=
  HatP1.exacto_37_63
theorem exacto_37_64 : pairOK_exacto t37 t64 = true :=
  HatP1.exacto_37_64
theorem exacto_37_65 : pairOK_exacto t37 t65 = true :=
  HatP1.exacto_37_65
theorem exacto_37_66 : pairOK_exacto t37 t66 = true :=
  HatP1.exacto_37_66
theorem exacto_37_67 : pairOK_exacto t37 t67 = true :=
  HatP1.exacto_37_67
theorem exacto_37_68 : pairOK_exacto t37 t68 = true :=
  HatP1.exacto_37_68
theorem exacto_37_69 : pairOK_exacto t37 t69 = true :=
  HatP1.exacto_37_69
theorem exacto_37_70 : pairOK_exacto t37 t70 = true :=
  HatP1.exacto_37_70
theorem exacto_37_71 : pairOK_exacto t37 t71 = true :=
  HatP1.exacto_37_71
theorem exacto_37_72 : pairOK_exacto t37 t72 = true :=
  HatP1.exacto_37_72
theorem exacto_37_73 : pairOK_exacto t37 t73 = true :=
  HatP1.exacto_37_73
theorem exacto_37_74 : pairOK_exacto t37 t74 = true :=
  HatP1.exacto_37_74
theorem exacto_37_75 : pairOK_exacto t37 t75 = true :=
  HatP1.exacto_37_75
theorem exacto_37_76 : pairOK_exacto t37 t76 = true :=
  HatP1.exacto_37_76
theorem exacto_38_0 : pairOK_exacto t38 t0 = true :=
  HatP1.exacto_38_0
theorem exacto_38_1 : pairOK_exacto t38 t1 = true :=
  HatP1.exacto_38_1
theorem exacto_38_2 : pairOK_exacto t38 t2 = true :=
  HatP1.exacto_38_2
theorem exacto_38_3 : pairOK_exacto t38 t3 = true :=
  HatP1.exacto_38_3
theorem exacto_38_4 : pairOK_exacto t38 t4 = true :=
  HatP1.exacto_38_4
theorem exacto_38_5 : pairOK_exacto t38 t5 = true :=
  HatP1.exacto_38_5
theorem exacto_38_6 : pairOK_exacto t38 t6 = true :=
  HatP1.exacto_38_6
theorem exacto_38_7 : pairOK_exacto t38 t7 = true :=
  HatP1.exacto_38_7
theorem exacto_38_8 : pairOK_exacto t38 t8 = true :=
  HatP1.exacto_38_8
theorem exacto_38_9 : pairOK_exacto t38 t9 = true :=
  HatP1.exacto_38_9
theorem exacto_38_10 : pairOK_exacto t38 t10 = true :=
  HatP1.exacto_38_10
theorem exacto_38_11 : pairOK_exacto t38 t11 = true :=
  HatP1.exacto_38_11
theorem exacto_38_12 : pairOK_exacto t38 t12 = true :=
  HatP1.exacto_38_12
theorem exacto_38_13 : pairOK_exacto t38 t13 = true :=
  HatP1.exacto_38_13
theorem exacto_38_14 : pairOK_exacto t38 t14 = true :=
  HatP1.exacto_38_14
theorem exacto_38_15 : pairOK_exacto t38 t15 = true :=
  HatP1.exacto_38_15
theorem exacto_38_16 : pairOK_exacto t38 t16 = true :=
  HatP1.exacto_38_16
theorem exacto_38_17 : pairOK_exacto t38 t17 = true :=
  HatP1.exacto_38_17
theorem exacto_38_18 : pairOK_exacto t38 t18 = true :=
  HatP1.exacto_38_18
theorem exacto_38_19 : pairOK_exacto t38 t19 = true :=
  HatP1.exacto_38_19
theorem exacto_38_20 : pairOK_exacto t38 t20 = true :=
  HatP1.exacto_38_20
theorem exacto_38_21 : pairOK_exacto t38 t21 = true :=
  HatP1.exacto_38_21
theorem exacto_38_22 : pairOK_exacto t38 t22 = true :=
  HatP1.exacto_38_22
theorem exacto_38_23 : pairOK_exacto t38 t23 = true :=
  HatP1.exacto_38_23
theorem exacto_38_24 : pairOK_exacto t38 t24 = true :=
  HatP1.exacto_38_24
theorem exacto_38_25 : pairOK_exacto t38 t25 = true :=
  HatP1.exacto_38_25
theorem exacto_38_26 : pairOK_exacto t38 t26 = true :=
  HatP1.exacto_38_26
theorem exacto_38_27 : pairOK_exacto t38 t27 = true :=
  HatP1.exacto_38_27
theorem exacto_38_28 : pairOK_exacto t38 t28 = true :=
  HatP1.exacto_38_28
theorem exacto_38_29 : pairOK_exacto t38 t29 = true :=
  HatP1.exacto_38_29
theorem exacto_38_30 : pairOK_exacto t38 t30 = true :=
  HatP1.exacto_38_30
theorem exacto_38_31 : pairOK_exacto t38 t31 = true :=
  HatP1.exacto_38_31
theorem exacto_38_32 : pairOK_exacto t38 t32 = true :=
  HatP1.exacto_38_32
theorem exacto_38_33 : pairOK_exacto t38 t33 = true :=
  HatP1.exacto_38_33
theorem exacto_38_34 : pairOK_exacto t38 t34 = true :=
  HatP1.exacto_38_34
theorem exacto_38_35 : pairOK_exacto t38 t35 = true :=
  HatP1.exacto_38_35
theorem exacto_38_36 : pairOK_exacto t38 t36 = true :=
  HatP1.exacto_38_36
theorem exacto_38_37 : pairOK_exacto t38 t37 = true :=
  HatP1.exacto_38_37
theorem exacto_38_39 : pairOK_exacto t38 t39 = true :=
  HatP1.exacto_38_39
theorem exacto_38_40 : pairOK_exacto t38 t40 = true :=
  HatP1.exacto_38_40
theorem exacto_38_41 : pairOK_exacto t38 t41 = true :=
  HatP1.exacto_38_41
theorem exacto_38_42 : pairOK_exacto t38 t42 = true :=
  HatP1.exacto_38_42
theorem exacto_38_43 : pairOK_exacto t38 t43 = true :=
  HatP1.exacto_38_43
theorem exacto_38_44 : pairOK_exacto t38 t44 = true :=
  HatP1.exacto_38_44
theorem exacto_38_45 : pairOK_exacto t38 t45 = true :=
  HatP1.exacto_38_45
theorem exacto_38_46 : pairOK_exacto t38 t46 = true :=
  HatP1.exacto_38_46
theorem exacto_38_47 : pairOK_exacto t38 t47 = true :=
  HatP1.exacto_38_47
theorem exacto_38_48 : pairOK_exacto t38 t48 = true :=
  HatP1.exacto_38_48
theorem exacto_38_49 : pairOK_exacto t38 t49 = true :=
  HatP1.exacto_38_49
theorem exacto_38_50 : pairOK_exacto t38 t50 = true :=
  HatP1.exacto_38_50
theorem exacto_38_51 : pairOK_exacto t38 t51 = true :=
  HatP1.exacto_38_51
theorem exacto_38_52 : pairOK_exacto t38 t52 = true :=
  HatP1.exacto_38_52
theorem exacto_38_53 : pairOK_exacto t38 t53 = true :=
  HatP1.exacto_38_53
theorem exacto_38_54 : pairOK_exacto t38 t54 = true :=
  HatP1.exacto_38_54
theorem exacto_38_55 : pairOK_exacto t38 t55 = true :=
  HatP1.exacto_38_55
theorem exacto_38_56 : pairOK_exacto t38 t56 = true :=
  HatP1.exacto_38_56
theorem exacto_38_58 : pairOK_exacto t38 t58 = true :=
  HatP1.exacto_38_58
theorem exacto_38_59 : pairOK_exacto t38 t59 = true :=
  HatP1.exacto_38_59
theorem exacto_38_60 : pairOK_exacto t38 t60 = true :=
  HatP1.exacto_38_60
theorem exacto_38_61 : pairOK_exacto t38 t61 = true :=
  HatP1.exacto_38_61
theorem exacto_38_62 : pairOK_exacto t38 t62 = true :=
  HatP1.exacto_38_62
theorem exacto_38_63 : pairOK_exacto t38 t63 = true :=
  HatP1.exacto_38_63
theorem exacto_38_64 : pairOK_exacto t38 t64 = true :=
  HatP1.exacto_38_64
theorem exacto_38_65 : pairOK_exacto t38 t65 = true :=
  HatP1.exacto_38_65
theorem exacto_38_66 : pairOK_exacto t38 t66 = true :=
  HatP1.exacto_38_66
theorem exacto_38_67 : pairOK_exacto t38 t67 = true :=
  HatP1.exacto_38_67
theorem exacto_38_68 : pairOK_exacto t38 t68 = true :=
  HatP1.exacto_38_68
theorem exacto_38_69 : pairOK_exacto t38 t69 = true :=
  HatP1.exacto_38_69
theorem exacto_38_70 : pairOK_exacto t38 t70 = true :=
  HatP1.exacto_38_70
theorem exacto_38_71 : pairOK_exacto t38 t71 = true :=
  HatP1.exacto_38_71
theorem exacto_38_72 : pairOK_exacto t38 t72 = true :=
  HatP1.exacto_38_72
theorem exacto_38_73 : pairOK_exacto t38 t73 = true :=
  HatP1.exacto_38_73
theorem exacto_38_74 : pairOK_exacto t38 t74 = true :=
  HatP1.exacto_38_74
theorem exacto_38_75 : pairOK_exacto t38 t75 = true :=
  HatP1.exacto_38_75
theorem exacto_38_76 : pairOK_exacto t38 t76 = true :=
  HatP1.exacto_38_76
theorem exacto_39_0 : pairOK_exacto t39 t0 = true :=
  HatP1.exacto_39_0
theorem exacto_39_1 : pairOK_exacto t39 t1 = true :=
  HatP1.exacto_39_1
theorem exacto_39_2 : pairOK_exacto t39 t2 = true :=
  HatP1.exacto_39_2
theorem exacto_39_3 : pairOK_exacto t39 t3 = true :=
  HatP1.exacto_39_3
theorem exacto_39_4 : pairOK_exacto t39 t4 = true :=
  HatP1.exacto_39_4
theorem exacto_39_5 : pairOK_exacto t39 t5 = true :=
  HatP1.exacto_39_5
theorem exacto_39_6 : pairOK_exacto t39 t6 = true :=
  HatP1.exacto_39_6
theorem exacto_39_7 : pairOK_exacto t39 t7 = true :=
  HatP1.exacto_39_7
theorem exacto_39_8 : pairOK_exacto t39 t8 = true :=
  HatP1.exacto_39_8
theorem exacto_39_9 : pairOK_exacto t39 t9 = true :=
  HatP1.exacto_39_9
theorem exacto_39_10 : pairOK_exacto t39 t10 = true :=
  HatP1.exacto_39_10
theorem exacto_39_11 : pairOK_exacto t39 t11 = true :=
  HatP1.exacto_39_11
theorem exacto_39_12 : pairOK_exacto t39 t12 = true :=
  HatP1.exacto_39_12
theorem exacto_39_13 : pairOK_exacto t39 t13 = true :=
  HatP1.exacto_39_13
theorem exacto_39_14 : pairOK_exacto t39 t14 = true :=
  HatP1.exacto_39_14
theorem exacto_39_15 : pairOK_exacto t39 t15 = true :=
  HatP1.exacto_39_15
theorem exacto_39_16 : pairOK_exacto t39 t16 = true :=
  HatP1.exacto_39_16
theorem exacto_39_17 : pairOK_exacto t39 t17 = true :=
  HatP1.exacto_39_17
theorem exacto_39_18 : pairOK_exacto t39 t18 = true :=
  HatP1.exacto_39_18
theorem exacto_39_19 : pairOK_exacto t39 t19 = true :=
  HatP1.exacto_39_19
theorem exacto_39_20 : pairOK_exacto t39 t20 = true :=
  HatP1.exacto_39_20
theorem exacto_39_21 : pairOK_exacto t39 t21 = true :=
  HatP1.exacto_39_21
theorem exacto_39_22 : pairOK_exacto t39 t22 = true :=
  HatP1.exacto_39_22
theorem exacto_39_23 : pairOK_exacto t39 t23 = true :=
  HatP1.exacto_39_23
theorem exacto_39_24 : pairOK_exacto t39 t24 = true :=
  HatP1.exacto_39_24
theorem exacto_39_25 : pairOK_exacto t39 t25 = true :=
  HatP1.exacto_39_25
theorem exacto_39_26 : pairOK_exacto t39 t26 = true :=
  HatP1.exacto_39_26
theorem exacto_39_27 : pairOK_exacto t39 t27 = true :=
  HatP1.exacto_39_27
theorem exacto_39_28 : pairOK_exacto t39 t28 = true :=
  HatP1.exacto_39_28
theorem exacto_39_29 : pairOK_exacto t39 t29 = true :=
  HatP1.exacto_39_29
theorem exacto_39_30 : pairOK_exacto t39 t30 = true :=
  HatP1.exacto_39_30
theorem exacto_39_31 : pairOK_exacto t39 t31 = true :=
  HatP1.exacto_39_31
theorem exacto_39_32 : pairOK_exacto t39 t32 = true :=
  HatP1.exacto_39_32
theorem exacto_39_33 : pairOK_exacto t39 t33 = true :=
  HatP1.exacto_39_33
theorem exacto_39_34 : pairOK_exacto t39 t34 = true :=
  HatP1.exacto_39_34
theorem exacto_39_35 : pairOK_exacto t39 t35 = true :=
  HatP1.exacto_39_35
theorem exacto_39_36 : pairOK_exacto t39 t36 = true :=
  HatP1.exacto_39_36
theorem exacto_39_37 : pairOK_exacto t39 t37 = true :=
  HatP1.exacto_39_37
theorem exacto_39_38 : pairOK_exacto t39 t38 = true :=
  HatP1.exacto_39_38
theorem exacto_39_40 : pairOK_exacto t39 t40 = true :=
  HatP1.exacto_39_40
theorem exacto_39_41 : pairOK_exacto t39 t41 = true :=
  HatP1.exacto_39_41
theorem exacto_39_42 : pairOK_exacto t39 t42 = true :=
  HatP1.exacto_39_42
theorem exacto_39_43 : pairOK_exacto t39 t43 = true :=
  HatP1.exacto_39_43
theorem exacto_39_44 : pairOK_exacto t39 t44 = true :=
  HatP1.exacto_39_44
theorem exacto_39_45 : pairOK_exacto t39 t45 = true :=
  HatP1.exacto_39_45
theorem exacto_39_46 : pairOK_exacto t39 t46 = true :=
  HatP1.exacto_39_46
theorem exacto_39_47 : pairOK_exacto t39 t47 = true :=
  HatP1.exacto_39_47
theorem exacto_39_48 : pairOK_exacto t39 t48 = true :=
  HatP1.exacto_39_48
theorem exacto_39_49 : pairOK_exacto t39 t49 = true :=
  HatP1.exacto_39_49
theorem exacto_39_50 : pairOK_exacto t39 t50 = true :=
  HatP1.exacto_39_50
theorem exacto_39_51 : pairOK_exacto t39 t51 = true :=
  HatP1.exacto_39_51
theorem exacto_39_52 : pairOK_exacto t39 t52 = true :=
  HatP1.exacto_39_52
theorem exacto_39_53 : pairOK_exacto t39 t53 = true :=
  HatP1.exacto_39_53
theorem exacto_39_54 : pairOK_exacto t39 t54 = true :=
  HatP1.exacto_39_54
theorem exacto_39_55 : pairOK_exacto t39 t55 = true :=
  HatP1.exacto_39_55
theorem exacto_39_56 : pairOK_exacto t39 t56 = true :=
  HatP1.exacto_39_56
theorem exacto_39_58 : pairOK_exacto t39 t58 = true :=
  HatP1.exacto_39_58
theorem exacto_39_59 : pairOK_exacto t39 t59 = true :=
  HatP1.exacto_39_59
theorem exacto_39_60 : pairOK_exacto t39 t60 = true :=
  HatP1.exacto_39_60
theorem exacto_39_61 : pairOK_exacto t39 t61 = true :=
  HatP1.exacto_39_61
theorem exacto_39_62 : pairOK_exacto t39 t62 = true :=
  HatP1.exacto_39_62
theorem exacto_39_63 : pairOK_exacto t39 t63 = true :=
  HatP1.exacto_39_63
theorem exacto_39_64 : pairOK_exacto t39 t64 = true :=
  HatP1.exacto_39_64
theorem exacto_39_65 : pairOK_exacto t39 t65 = true :=
  HatP1.exacto_39_65
theorem exacto_39_66 : pairOK_exacto t39 t66 = true :=
  HatP1.exacto_39_66
theorem exacto_39_67 : pairOK_exacto t39 t67 = true :=
  HatP1.exacto_39_67
theorem exacto_39_68 : pairOK_exacto t39 t68 = true :=
  HatP1.exacto_39_68
theorem exacto_39_69 : pairOK_exacto t39 t69 = true :=
  HatP1.exacto_39_69
theorem exacto_39_70 : pairOK_exacto t39 t70 = true :=
  HatP1.exacto_39_70
theorem exacto_39_71 : pairOK_exacto t39 t71 = true :=
  HatP1.exacto_39_71
theorem exacto_39_72 : pairOK_exacto t39 t72 = true :=
  HatP1.exacto_39_72
theorem exacto_39_73 : pairOK_exacto t39 t73 = true :=
  HatP1.exacto_39_73
theorem exacto_39_74 : pairOK_exacto t39 t74 = true :=
  HatP1.exacto_39_74
theorem exacto_39_75 : pairOK_exacto t39 t75 = true :=
  HatP1.exacto_39_75
theorem exacto_39_76 : pairOK_exacto t39 t76 = true :=
  HatP1.exacto_39_76
theorem exacto_40_0 : pairOK_exacto t40 t0 = true :=
  HatP1.exacto_40_0
theorem exacto_40_1 : pairOK_exacto t40 t1 = true :=
  HatP1.exacto_40_1
theorem exacto_40_2 : pairOK_exacto t40 t2 = true :=
  HatP1.exacto_40_2
theorem exacto_40_3 : pairOK_exacto t40 t3 = true :=
  HatP1.exacto_40_3
theorem exacto_40_4 : pairOK_exacto t40 t4 = true :=
  HatP1.exacto_40_4
theorem exacto_40_5 : pairOK_exacto t40 t5 = true :=
  HatP1.exacto_40_5
theorem exacto_40_6 : pairOK_exacto t40 t6 = true :=
  HatP1.exacto_40_6
theorem exacto_40_7 : pairOK_exacto t40 t7 = true :=
  HatP1.exacto_40_7
theorem exacto_40_8 : pairOK_exacto t40 t8 = true :=
  HatP1.exacto_40_8
theorem exacto_40_9 : pairOK_exacto t40 t9 = true :=
  HatP1.exacto_40_9
theorem exacto_40_10 : pairOK_exacto t40 t10 = true :=
  HatP1.exacto_40_10
theorem exacto_40_11 : pairOK_exacto t40 t11 = true :=
  HatP1.exacto_40_11
theorem exacto_40_12 : pairOK_exacto t40 t12 = true :=
  HatP1.exacto_40_12
theorem exacto_40_13 : pairOK_exacto t40 t13 = true :=
  HatP1.exacto_40_13
theorem exacto_40_14 : pairOK_exacto t40 t14 = true :=
  HatP1.exacto_40_14
theorem exacto_40_15 : pairOK_exacto t40 t15 = true :=
  HatP1.exacto_40_15
theorem exacto_40_16 : pairOK_exacto t40 t16 = true :=
  HatP1.exacto_40_16
theorem exacto_40_17 : pairOK_exacto t40 t17 = true :=
  HatP1.exacto_40_17
theorem exacto_40_18 : pairOK_exacto t40 t18 = true :=
  HatP1.exacto_40_18
theorem exacto_40_19 : pairOK_exacto t40 t19 = true :=
  HatP1.exacto_40_19
theorem exacto_40_20 : pairOK_exacto t40 t20 = true :=
  HatP1.exacto_40_20
theorem exacto_40_21 : pairOK_exacto t40 t21 = true :=
  HatP1.exacto_40_21
theorem exacto_40_22 : pairOK_exacto t40 t22 = true :=
  HatP1.exacto_40_22
theorem exacto_40_23 : pairOK_exacto t40 t23 = true :=
  HatP1.exacto_40_23
theorem exacto_40_24 : pairOK_exacto t40 t24 = true :=
  HatP1.exacto_40_24
theorem exacto_40_25 : pairOK_exacto t40 t25 = true :=
  HatP1.exacto_40_25
theorem exacto_40_26 : pairOK_exacto t40 t26 = true :=
  HatP1.exacto_40_26
theorem exacto_40_27 : pairOK_exacto t40 t27 = true :=
  HatP1.exacto_40_27
theorem exacto_40_28 : pairOK_exacto t40 t28 = true :=
  HatP1.exacto_40_28
theorem exacto_40_29 : pairOK_exacto t40 t29 = true :=
  HatP1.exacto_40_29
theorem exacto_40_30 : pairOK_exacto t40 t30 = true :=
  HatP1.exacto_40_30
theorem exacto_40_31 : pairOK_exacto t40 t31 = true :=
  HatP1.exacto_40_31
theorem exacto_40_32 : pairOK_exacto t40 t32 = true :=
  HatP1.exacto_40_32
theorem exacto_40_33 : pairOK_exacto t40 t33 = true :=
  HatP1.exacto_40_33
theorem exacto_40_34 : pairOK_exacto t40 t34 = true :=
  HatP1.exacto_40_34
theorem exacto_40_35 : pairOK_exacto t40 t35 = true :=
  HatP1.exacto_40_35
theorem exacto_40_36 : pairOK_exacto t40 t36 = true :=
  HatP1.exacto_40_36
theorem exacto_40_37 : pairOK_exacto t40 t37 = true :=
  HatP1.exacto_40_37
theorem exacto_40_38 : pairOK_exacto t40 t38 = true :=
  HatP1.exacto_40_38
theorem exacto_40_39 : pairOK_exacto t40 t39 = true :=
  HatP1.exacto_40_39
theorem exacto_40_41 : pairOK_exacto t40 t41 = true :=
  HatP1.exacto_40_41
theorem exacto_40_42 : pairOK_exacto t40 t42 = true :=
  HatP1.exacto_40_42
theorem exacto_40_43 : pairOK_exacto t40 t43 = true :=
  HatP1.exacto_40_43
theorem exacto_40_44 : pairOK_exacto t40 t44 = true :=
  HatP1.exacto_40_44
theorem exacto_40_45 : pairOK_exacto t40 t45 = true :=
  HatP1.exacto_40_45
theorem exacto_40_46 : pairOK_exacto t40 t46 = true :=
  HatP1.exacto_40_46
theorem exacto_40_47 : pairOK_exacto t40 t47 = true :=
  HatP1.exacto_40_47
theorem exacto_40_48 : pairOK_exacto t40 t48 = true :=
  HatP1.exacto_40_48
theorem exacto_40_49 : pairOK_exacto t40 t49 = true :=
  HatP1.exacto_40_49
theorem exacto_40_50 : pairOK_exacto t40 t50 = true :=
  HatP1.exacto_40_50
theorem exacto_40_51 : pairOK_exacto t40 t51 = true :=
  HatP1.exacto_40_51
theorem exacto_40_52 : pairOK_exacto t40 t52 = true :=
  HatP1.exacto_40_52
theorem exacto_40_53 : pairOK_exacto t40 t53 = true :=
  HatP1.exacto_40_53
theorem exacto_40_54 : pairOK_exacto t40 t54 = true :=
  HatP1.exacto_40_54
theorem exacto_40_55 : pairOK_exacto t40 t55 = true :=
  HatP1.exacto_40_55
theorem exacto_40_56 : pairOK_exacto t40 t56 = true :=
  HatP1.exacto_40_56
theorem exacto_40_58 : pairOK_exacto t40 t58 = true :=
  HatP1.exacto_40_58
theorem exacto_40_59 : pairOK_exacto t40 t59 = true :=
  HatP1.exacto_40_59
theorem exacto_40_60 : pairOK_exacto t40 t60 = true :=
  HatP1.exacto_40_60
theorem exacto_40_61 : pairOK_exacto t40 t61 = true :=
  HatP1.exacto_40_61
theorem exacto_40_62 : pairOK_exacto t40 t62 = true :=
  HatP1.exacto_40_62
theorem exacto_40_63 : pairOK_exacto t40 t63 = true :=
  HatP1.exacto_40_63
theorem exacto_40_64 : pairOK_exacto t40 t64 = true :=
  HatP1.exacto_40_64
theorem exacto_40_65 : pairOK_exacto t40 t65 = true :=
  HatP1.exacto_40_65
theorem exacto_40_66 : pairOK_exacto t40 t66 = true :=
  HatP1.exacto_40_66
theorem exacto_40_67 : pairOK_exacto t40 t67 = true :=
  HatP1.exacto_40_67
theorem exacto_40_68 : pairOK_exacto t40 t68 = true :=
  HatP1.exacto_40_68
theorem exacto_40_69 : pairOK_exacto t40 t69 = true :=
  HatP1.exacto_40_69
theorem exacto_40_70 : pairOK_exacto t40 t70 = true :=
  HatP1.exacto_40_70
theorem exacto_40_71 : pairOK_exacto t40 t71 = true :=
  HatP1.exacto_40_71
theorem exacto_40_72 : pairOK_exacto t40 t72 = true :=
  HatP1.exacto_40_72
theorem exacto_40_73 : pairOK_exacto t40 t73 = true :=
  HatP1.exacto_40_73
theorem exacto_40_74 : pairOK_exacto t40 t74 = true :=
  HatP1.exacto_40_74
theorem exacto_40_75 : pairOK_exacto t40 t75 = true :=
  HatP1.exacto_40_75
theorem exacto_40_76 : pairOK_exacto t40 t76 = true :=
  HatP1.exacto_40_76
theorem exacto_41_0 : pairOK_exacto t41 t0 = true :=
  HatP1.exacto_41_0
theorem exacto_41_1 : pairOK_exacto t41 t1 = true :=
  HatP1.exacto_41_1
theorem exacto_41_2 : pairOK_exacto t41 t2 = true :=
  HatP1.exacto_41_2
theorem exacto_41_3 : pairOK_exacto t41 t3 = true :=
  HatP1.exacto_41_3
theorem exacto_41_4 : pairOK_exacto t41 t4 = true :=
  HatP1.exacto_41_4
theorem exacto_41_5 : pairOK_exacto t41 t5 = true :=
  HatP1.exacto_41_5
theorem exacto_41_6 : pairOK_exacto t41 t6 = true :=
  HatP1.exacto_41_6
theorem exacto_41_7 : pairOK_exacto t41 t7 = true :=
  HatP1.exacto_41_7
theorem exacto_41_8 : pairOK_exacto t41 t8 = true :=
  HatP1.exacto_41_8
theorem exacto_41_9 : pairOK_exacto t41 t9 = true :=
  HatP1.exacto_41_9
theorem exacto_41_10 : pairOK_exacto t41 t10 = true :=
  HatP1.exacto_41_10
theorem exacto_41_11 : pairOK_exacto t41 t11 = true :=
  HatP1.exacto_41_11
theorem exacto_41_12 : pairOK_exacto t41 t12 = true :=
  HatP1.exacto_41_12
theorem exacto_41_13 : pairOK_exacto t41 t13 = true :=
  HatP1.exacto_41_13
theorem exacto_41_14 : pairOK_exacto t41 t14 = true :=
  HatP1.exacto_41_14
theorem exacto_41_15 : pairOK_exacto t41 t15 = true :=
  HatP1.exacto_41_15
theorem exacto_41_16 : pairOK_exacto t41 t16 = true :=
  HatP1.exacto_41_16
theorem exacto_41_17 : pairOK_exacto t41 t17 = true :=
  HatP1.exacto_41_17
theorem exacto_41_18 : pairOK_exacto t41 t18 = true :=
  HatP1.exacto_41_18
theorem exacto_41_19 : pairOK_exacto t41 t19 = true :=
  HatP1.exacto_41_19
theorem exacto_41_20 : pairOK_exacto t41 t20 = true :=
  HatP1.exacto_41_20
theorem exacto_41_21 : pairOK_exacto t41 t21 = true :=
  HatP1.exacto_41_21
theorem exacto_41_22 : pairOK_exacto t41 t22 = true :=
  HatP1.exacto_41_22
theorem exacto_41_23 : pairOK_exacto t41 t23 = true :=
  HatP1.exacto_41_23
theorem exacto_41_24 : pairOK_exacto t41 t24 = true :=
  HatP1.exacto_41_24
theorem exacto_41_25 : pairOK_exacto t41 t25 = true :=
  HatP1.exacto_41_25
theorem exacto_41_26 : pairOK_exacto t41 t26 = true :=
  HatP1.exacto_41_26
theorem exacto_41_27 : pairOK_exacto t41 t27 = true :=
  HatP1.exacto_41_27
theorem exacto_41_28 : pairOK_exacto t41 t28 = true :=
  HatP1.exacto_41_28
theorem exacto_41_29 : pairOK_exacto t41 t29 = true :=
  HatP1.exacto_41_29
theorem exacto_41_30 : pairOK_exacto t41 t30 = true :=
  HatP1.exacto_41_30
theorem exacto_41_31 : pairOK_exacto t41 t31 = true :=
  HatP1.exacto_41_31
theorem exacto_41_32 : pairOK_exacto t41 t32 = true :=
  HatP1.exacto_41_32
theorem exacto_41_33 : pairOK_exacto t41 t33 = true :=
  HatP1.exacto_41_33
theorem exacto_41_34 : pairOK_exacto t41 t34 = true :=
  HatP1.exacto_41_34
theorem exacto_41_35 : pairOK_exacto t41 t35 = true :=
  HatP1.exacto_41_35
theorem exacto_41_36 : pairOK_exacto t41 t36 = true :=
  HatP1.exacto_41_36
theorem exacto_41_37 : pairOK_exacto t41 t37 = true :=
  HatP1.exacto_41_37
theorem exacto_41_38 : pairOK_exacto t41 t38 = true :=
  HatP1.exacto_41_38
theorem exacto_41_39 : pairOK_exacto t41 t39 = true :=
  HatP1.exacto_41_39
theorem exacto_41_40 : pairOK_exacto t41 t40 = true :=
  HatP1.exacto_41_40
theorem exacto_41_42 : pairOK_exacto t41 t42 = true :=
  HatP1.exacto_41_42
theorem exacto_41_43 : pairOK_exacto t41 t43 = true :=
  HatP1.exacto_41_43
theorem exacto_41_44 : pairOK_exacto t41 t44 = true :=
  HatP1.exacto_41_44
theorem exacto_41_45 : pairOK_exacto t41 t45 = true :=
  HatP1.exacto_41_45
theorem exacto_41_46 : pairOK_exacto t41 t46 = true :=
  HatP1.exacto_41_46
theorem exacto_41_47 : pairOK_exacto t41 t47 = true :=
  HatP1.exacto_41_47
theorem exacto_41_48 : pairOK_exacto t41 t48 = true :=
  HatP1.exacto_41_48
theorem exacto_41_49 : pairOK_exacto t41 t49 = true :=
  HatP1.exacto_41_49
theorem exacto_41_50 : pairOK_exacto t41 t50 = true :=
  HatP1.exacto_41_50
theorem exacto_41_51 : pairOK_exacto t41 t51 = true :=
  HatP1.exacto_41_51
theorem exacto_41_52 : pairOK_exacto t41 t52 = true :=
  HatP1.exacto_41_52
theorem exacto_41_53 : pairOK_exacto t41 t53 = true :=
  HatP1.exacto_41_53
theorem exacto_41_54 : pairOK_exacto t41 t54 = true :=
  HatP1.exacto_41_54
theorem exacto_41_55 : pairOK_exacto t41 t55 = true :=
  HatP1.exacto_41_55
theorem exacto_41_56 : pairOK_exacto t41 t56 = true :=
  HatP1.exacto_41_56
theorem exacto_41_58 : pairOK_exacto t41 t58 = true :=
  HatP1.exacto_41_58
theorem exacto_41_59 : pairOK_exacto t41 t59 = true :=
  HatP1.exacto_41_59
theorem exacto_41_60 : pairOK_exacto t41 t60 = true :=
  HatP1.exacto_41_60
theorem exacto_41_61 : pairOK_exacto t41 t61 = true :=
  HatP1.exacto_41_61
theorem exacto_41_62 : pairOK_exacto t41 t62 = true :=
  HatP1.exacto_41_62
theorem exacto_41_63 : pairOK_exacto t41 t63 = true :=
  HatP1.exacto_41_63
theorem exacto_41_64 : pairOK_exacto t41 t64 = true :=
  HatP1.exacto_41_64
theorem exacto_41_65 : pairOK_exacto t41 t65 = true :=
  HatP1.exacto_41_65
theorem exacto_41_66 : pairOK_exacto t41 t66 = true :=
  HatP1.exacto_41_66
theorem exacto_41_67 : pairOK_exacto t41 t67 = true :=
  HatP1.exacto_41_67
theorem exacto_41_68 : pairOK_exacto t41 t68 = true :=
  HatP1.exacto_41_68
theorem exacto_41_69 : pairOK_exacto t41 t69 = true :=
  HatP1.exacto_41_69
theorem exacto_41_70 : pairOK_exacto t41 t70 = true :=
  HatP1.exacto_41_70
theorem exacto_41_71 : pairOK_exacto t41 t71 = true :=
  HatP1.exacto_41_71
theorem exacto_41_72 : pairOK_exacto t41 t72 = true :=
  HatP1.exacto_41_72
theorem exacto_41_73 : pairOK_exacto t41 t73 = true :=
  HatP1.exacto_41_73
theorem exacto_41_74 : pairOK_exacto t41 t74 = true :=
  HatP1.exacto_41_74
theorem exacto_41_75 : pairOK_exacto t41 t75 = true :=
  HatP1.exacto_41_75
theorem exacto_41_76 : pairOK_exacto t41 t76 = true :=
  HatP1.exacto_41_76
theorem exacto_42_0 : pairOK_exacto t42 t0 = true :=
  HatP1.exacto_42_0
theorem exacto_42_1 : pairOK_exacto t42 t1 = true :=
  HatP1.exacto_42_1
theorem exacto_42_2 : pairOK_exacto t42 t2 = true :=
  HatP1.exacto_42_2
theorem exacto_42_3 : pairOK_exacto t42 t3 = true :=
  HatP1.exacto_42_3
theorem exacto_42_4 : pairOK_exacto t42 t4 = true :=
  HatP1.exacto_42_4
theorem exacto_42_5 : pairOK_exacto t42 t5 = true :=
  HatP1.exacto_42_5
theorem exacto_42_6 : pairOK_exacto t42 t6 = true :=
  HatP1.exacto_42_6
theorem exacto_42_7 : pairOK_exacto t42 t7 = true :=
  HatP1.exacto_42_7
theorem exacto_42_8 : pairOK_exacto t42 t8 = true :=
  HatP1.exacto_42_8
theorem exacto_42_9 : pairOK_exacto t42 t9 = true :=
  HatP1.exacto_42_9
theorem exacto_42_10 : pairOK_exacto t42 t10 = true :=
  HatP1.exacto_42_10
theorem exacto_42_11 : pairOK_exacto t42 t11 = true :=
  HatP1.exacto_42_11
theorem exacto_42_12 : pairOK_exacto t42 t12 = true :=
  HatP1.exacto_42_12
theorem exacto_42_13 : pairOK_exacto t42 t13 = true :=
  HatP1.exacto_42_13
theorem exacto_42_14 : pairOK_exacto t42 t14 = true :=
  HatP1.exacto_42_14
theorem exacto_42_15 : pairOK_exacto t42 t15 = true :=
  HatP1.exacto_42_15
theorem exacto_42_16 : pairOK_exacto t42 t16 = true :=
  HatP1.exacto_42_16
theorem exacto_42_17 : pairOK_exacto t42 t17 = true :=
  HatP1.exacto_42_17
theorem exacto_42_18 : pairOK_exacto t42 t18 = true :=
  HatP1.exacto_42_18
theorem exacto_42_19 : pairOK_exacto t42 t19 = true :=
  HatP1.exacto_42_19
theorem exacto_42_20 : pairOK_exacto t42 t20 = true :=
  HatP1.exacto_42_20
theorem exacto_42_21 : pairOK_exacto t42 t21 = true :=
  HatP1.exacto_42_21
theorem exacto_42_22 : pairOK_exacto t42 t22 = true :=
  HatP1.exacto_42_22
theorem exacto_42_23 : pairOK_exacto t42 t23 = true :=
  HatP1.exacto_42_23
theorem exacto_42_24 : pairOK_exacto t42 t24 = true :=
  HatP1.exacto_42_24
theorem exacto_42_25 : pairOK_exacto t42 t25 = true :=
  HatP1.exacto_42_25
theorem exacto_42_26 : pairOK_exacto t42 t26 = true :=
  HatP1.exacto_42_26
theorem exacto_42_27 : pairOK_exacto t42 t27 = true :=
  HatP1.exacto_42_27
theorem exacto_42_28 : pairOK_exacto t42 t28 = true :=
  HatP1.exacto_42_28
theorem exacto_42_29 : pairOK_exacto t42 t29 = true :=
  HatP1.exacto_42_29
theorem exacto_42_30 : pairOK_exacto t42 t30 = true :=
  HatP1.exacto_42_30
theorem exacto_42_31 : pairOK_exacto t42 t31 = true :=
  HatP1.exacto_42_31
theorem exacto_42_32 : pairOK_exacto t42 t32 = true :=
  HatP1.exacto_42_32
theorem exacto_42_33 : pairOK_exacto t42 t33 = true :=
  HatP1.exacto_42_33
theorem exacto_42_34 : pairOK_exacto t42 t34 = true :=
  HatP1.exacto_42_34
theorem exacto_42_35 : pairOK_exacto t42 t35 = true :=
  HatP1.exacto_42_35
theorem exacto_42_36 : pairOK_exacto t42 t36 = true :=
  HatP1.exacto_42_36
theorem exacto_42_37 : pairOK_exacto t42 t37 = true :=
  HatP1.exacto_42_37
theorem exacto_42_38 : pairOK_exacto t42 t38 = true :=
  HatP1.exacto_42_38
theorem exacto_42_39 : pairOK_exacto t42 t39 = true :=
  HatP1.exacto_42_39
theorem exacto_42_40 : pairOK_exacto t42 t40 = true :=
  HatP1.exacto_42_40
theorem exacto_42_41 : pairOK_exacto t42 t41 = true :=
  HatP1.exacto_42_41
theorem exacto_42_43 : pairOK_exacto t42 t43 = true :=
  HatP1.exacto_42_43
theorem exacto_42_44 : pairOK_exacto t42 t44 = true :=
  HatP1.exacto_42_44
theorem exacto_42_45 : pairOK_exacto t42 t45 = true :=
  HatP1.exacto_42_45
theorem exacto_42_46 : pairOK_exacto t42 t46 = true :=
  HatP1.exacto_42_46
theorem exacto_42_47 : pairOK_exacto t42 t47 = true :=
  HatP1.exacto_42_47
theorem exacto_42_48 : pairOK_exacto t42 t48 = true :=
  HatP1.exacto_42_48
theorem exacto_42_49 : pairOK_exacto t42 t49 = true :=
  HatP1.exacto_42_49
theorem exacto_42_50 : pairOK_exacto t42 t50 = true :=
  HatP1.exacto_42_50
theorem exacto_42_51 : pairOK_exacto t42 t51 = true :=
  HatP1.exacto_42_51
theorem exacto_42_52 : pairOK_exacto t42 t52 = true :=
  HatP1.exacto_42_52
theorem exacto_42_53 : pairOK_exacto t42 t53 = true :=
  HatP1.exacto_42_53
theorem exacto_42_54 : pairOK_exacto t42 t54 = true :=
  HatP1.exacto_42_54
theorem exacto_42_55 : pairOK_exacto t42 t55 = true :=
  HatP1.exacto_42_55
theorem exacto_42_56 : pairOK_exacto t42 t56 = true :=
  HatP1.exacto_42_56
theorem exacto_42_58 : pairOK_exacto t42 t58 = true :=
  HatP1.exacto_42_58
theorem exacto_42_59 : pairOK_exacto t42 t59 = true :=
  HatP1.exacto_42_59
theorem exacto_42_60 : pairOK_exacto t42 t60 = true :=
  HatP1.exacto_42_60
theorem exacto_42_61 : pairOK_exacto t42 t61 = true :=
  HatP1.exacto_42_61
theorem exacto_42_62 : pairOK_exacto t42 t62 = true :=
  HatP1.exacto_42_62
theorem exacto_42_63 : pairOK_exacto t42 t63 = true :=
  HatP1.exacto_42_63
theorem exacto_42_64 : pairOK_exacto t42 t64 = true :=
  HatP1.exacto_42_64
theorem exacto_42_65 : pairOK_exacto t42 t65 = true :=
  HatP1.exacto_42_65
theorem exacto_42_66 : pairOK_exacto t42 t66 = true :=
  HatP1.exacto_42_66
theorem exacto_42_67 : pairOK_exacto t42 t67 = true :=
  HatP1.exacto_42_67
theorem exacto_42_68 : pairOK_exacto t42 t68 = true :=
  HatP1.exacto_42_68
theorem exacto_42_69 : pairOK_exacto t42 t69 = true :=
  HatP1.exacto_42_69
theorem exacto_42_70 : pairOK_exacto t42 t70 = true :=
  HatP1.exacto_42_70
theorem exacto_42_71 : pairOK_exacto t42 t71 = true :=
  HatP1.exacto_42_71
theorem exacto_42_72 : pairOK_exacto t42 t72 = true :=
  HatP1.exacto_42_72
theorem exacto_42_73 : pairOK_exacto t42 t73 = true :=
  HatP1.exacto_42_73
theorem exacto_42_74 : pairOK_exacto t42 t74 = true :=
  HatP1.exacto_42_74
theorem exacto_42_75 : pairOK_exacto t42 t75 = true :=
  HatP1.exacto_42_75
theorem exacto_42_76 : pairOK_exacto t42 t76 = true :=
  HatP1.exacto_42_76
theorem exacto_43_0 : pairOK_exacto t43 t0 = true :=
  HatP1.exacto_43_0
theorem exacto_43_1 : pairOK_exacto t43 t1 = true :=
  HatP1.exacto_43_1
theorem exacto_43_2 : pairOK_exacto t43 t2 = true :=
  HatP1.exacto_43_2
theorem exacto_43_3 : pairOK_exacto t43 t3 = true :=
  HatP1.exacto_43_3
theorem exacto_43_4 : pairOK_exacto t43 t4 = true :=
  HatP1.exacto_43_4
theorem exacto_43_5 : pairOK_exacto t43 t5 = true :=
  HatP1.exacto_43_5
theorem exacto_43_6 : pairOK_exacto t43 t6 = true :=
  HatP1.exacto_43_6
theorem exacto_43_7 : pairOK_exacto t43 t7 = true :=
  HatP1.exacto_43_7
theorem exacto_43_8 : pairOK_exacto t43 t8 = true :=
  HatP1.exacto_43_8
theorem exacto_43_9 : pairOK_exacto t43 t9 = true :=
  HatP1.exacto_43_9
theorem exacto_43_10 : pairOK_exacto t43 t10 = true :=
  HatP1.exacto_43_10
theorem exacto_43_11 : pairOK_exacto t43 t11 = true :=
  HatP1.exacto_43_11
theorem exacto_43_12 : pairOK_exacto t43 t12 = true :=
  HatP1.exacto_43_12
theorem exacto_43_13 : pairOK_exacto t43 t13 = true :=
  HatP1.exacto_43_13
theorem exacto_43_14 : pairOK_exacto t43 t14 = true :=
  HatP1.exacto_43_14
theorem exacto_43_15 : pairOK_exacto t43 t15 = true :=
  HatP1.exacto_43_15
theorem exacto_43_16 : pairOK_exacto t43 t16 = true :=
  HatP1.exacto_43_16
theorem exacto_43_17 : pairOK_exacto t43 t17 = true :=
  HatP1.exacto_43_17
theorem exacto_43_18 : pairOK_exacto t43 t18 = true :=
  HatP1.exacto_43_18
theorem exacto_43_19 : pairOK_exacto t43 t19 = true :=
  HatP1.exacto_43_19
theorem exacto_43_20 : pairOK_exacto t43 t20 = true :=
  HatP1.exacto_43_20
theorem exacto_43_21 : pairOK_exacto t43 t21 = true :=
  HatP1.exacto_43_21
theorem exacto_43_22 : pairOK_exacto t43 t22 = true :=
  HatP1.exacto_43_22
theorem exacto_43_23 : pairOK_exacto t43 t23 = true :=
  HatP1.exacto_43_23
theorem exacto_43_24 : pairOK_exacto t43 t24 = true :=
  HatP1.exacto_43_24
theorem exacto_43_25 : pairOK_exacto t43 t25 = true :=
  HatP1.exacto_43_25
theorem exacto_43_26 : pairOK_exacto t43 t26 = true :=
  HatP1.exacto_43_26
theorem exacto_43_27 : pairOK_exacto t43 t27 = true :=
  HatP1.exacto_43_27
theorem exacto_43_28 : pairOK_exacto t43 t28 = true :=
  HatP1.exacto_43_28
theorem exacto_43_29 : pairOK_exacto t43 t29 = true :=
  HatP1.exacto_43_29
theorem exacto_43_30 : pairOK_exacto t43 t30 = true :=
  HatP1.exacto_43_30
theorem exacto_43_31 : pairOK_exacto t43 t31 = true :=
  HatP1.exacto_43_31
theorem exacto_43_32 : pairOK_exacto t43 t32 = true :=
  HatP1.exacto_43_32
theorem exacto_43_33 : pairOK_exacto t43 t33 = true :=
  HatP1.exacto_43_33
theorem exacto_43_34 : pairOK_exacto t43 t34 = true :=
  HatP1.exacto_43_34
theorem exacto_43_35 : pairOK_exacto t43 t35 = true :=
  HatP1.exacto_43_35
theorem exacto_43_36 : pairOK_exacto t43 t36 = true :=
  HatP1.exacto_43_36
theorem exacto_43_37 : pairOK_exacto t43 t37 = true :=
  HatP1.exacto_43_37
theorem exacto_43_38 : pairOK_exacto t43 t38 = true :=
  HatP1.exacto_43_38
theorem exacto_43_39 : pairOK_exacto t43 t39 = true :=
  HatP1.exacto_43_39
theorem exacto_43_40 : pairOK_exacto t43 t40 = true :=
  HatP1.exacto_43_40
theorem exacto_43_41 : pairOK_exacto t43 t41 = true :=
  HatP1.exacto_43_41
theorem exacto_43_42 : pairOK_exacto t43 t42 = true :=
  HatP1.exacto_43_42
theorem exacto_43_44 : pairOK_exacto t43 t44 = true :=
  HatP1.exacto_43_44
theorem exacto_43_45 : pairOK_exacto t43 t45 = true :=
  HatP1.exacto_43_45
theorem exacto_43_46 : pairOK_exacto t43 t46 = true :=
  HatP1.exacto_43_46
theorem exacto_43_47 : pairOK_exacto t43 t47 = true :=
  HatP1.exacto_43_47
theorem exacto_43_48 : pairOK_exacto t43 t48 = true :=
  HatP1.exacto_43_48
theorem exacto_43_49 : pairOK_exacto t43 t49 = true :=
  HatP1.exacto_43_49
theorem exacto_43_50 : pairOK_exacto t43 t50 = true :=
  HatP1.exacto_43_50
theorem exacto_43_51 : pairOK_exacto t43 t51 = true :=
  HatP1.exacto_43_51
theorem exacto_43_52 : pairOK_exacto t43 t52 = true :=
  HatP1.exacto_43_52
theorem exacto_43_53 : pairOK_exacto t43 t53 = true :=
  HatP1.exacto_43_53
theorem exacto_43_54 : pairOK_exacto t43 t54 = true :=
  HatP1.exacto_43_54
theorem exacto_43_55 : pairOK_exacto t43 t55 = true :=
  HatP1.exacto_43_55
theorem exacto_43_56 : pairOK_exacto t43 t56 = true :=
  HatP1.exacto_43_56
theorem exacto_43_58 : pairOK_exacto t43 t58 = true :=
  HatP1.exacto_43_58
theorem exacto_43_59 : pairOK_exacto t43 t59 = true :=
  HatP1.exacto_43_59
theorem exacto_43_60 : pairOK_exacto t43 t60 = true :=
  HatP1.exacto_43_60
theorem exacto_43_61 : pairOK_exacto t43 t61 = true :=
  HatP1.exacto_43_61
theorem exacto_43_62 : pairOK_exacto t43 t62 = true :=
  HatP1.exacto_43_62
theorem exacto_43_63 : pairOK_exacto t43 t63 = true :=
  HatP1.exacto_43_63
theorem exacto_43_64 : pairOK_exacto t43 t64 = true :=
  HatP1.exacto_43_64
theorem exacto_43_65 : pairOK_exacto t43 t65 = true :=
  HatP1.exacto_43_65
theorem exacto_43_66 : pairOK_exacto t43 t66 = true :=
  HatP1.exacto_43_66
theorem exacto_43_67 : pairOK_exacto t43 t67 = true :=
  HatP1.exacto_43_67
theorem exacto_43_68 : pairOK_exacto t43 t68 = true :=
  HatP1.exacto_43_68
theorem exacto_43_69 : pairOK_exacto t43 t69 = true :=
  HatP1.exacto_43_69
theorem exacto_43_70 : pairOK_exacto t43 t70 = true :=
  HatP1.exacto_43_70
theorem exacto_43_71 : pairOK_exacto t43 t71 = true :=
  HatP1.exacto_43_71
theorem exacto_43_72 : pairOK_exacto t43 t72 = true :=
  HatP1.exacto_43_72
theorem exacto_43_73 : pairOK_exacto t43 t73 = true :=
  HatP1.exacto_43_73
theorem exacto_43_74 : pairOK_exacto t43 t74 = true :=
  HatP1.exacto_43_74
theorem exacto_43_75 : pairOK_exacto t43 t75 = true :=
  HatP1.exacto_43_75
theorem exacto_43_76 : pairOK_exacto t43 t76 = true :=
  HatP1.exacto_43_76
theorem exacto_44_0 : pairOK_exacto t44 t0 = true :=
  HatP1.exacto_44_0
theorem exacto_44_1 : pairOK_exacto t44 t1 = true :=
  HatP1.exacto_44_1
theorem exacto_44_2 : pairOK_exacto t44 t2 = true :=
  HatP1.exacto_44_2
theorem exacto_44_3 : pairOK_exacto t44 t3 = true :=
  HatP1.exacto_44_3
theorem exacto_44_4 : pairOK_exacto t44 t4 = true :=
  HatP1.exacto_44_4
theorem exacto_44_5 : pairOK_exacto t44 t5 = true :=
  HatP1.exacto_44_5
theorem exacto_44_6 : pairOK_exacto t44 t6 = true :=
  HatP1.exacto_44_6
theorem exacto_44_7 : pairOK_exacto t44 t7 = true :=
  HatP1.exacto_44_7
theorem exacto_44_8 : pairOK_exacto t44 t8 = true :=
  HatP1.exacto_44_8
theorem exacto_44_9 : pairOK_exacto t44 t9 = true :=
  HatP1.exacto_44_9
theorem exacto_44_10 : pairOK_exacto t44 t10 = true :=
  HatP1.exacto_44_10
theorem exacto_44_11 : pairOK_exacto t44 t11 = true :=
  HatP1.exacto_44_11
theorem exacto_44_12 : pairOK_exacto t44 t12 = true :=
  HatP1.exacto_44_12
theorem exacto_44_13 : pairOK_exacto t44 t13 = true :=
  HatP1.exacto_44_13
theorem exacto_44_14 : pairOK_exacto t44 t14 = true :=
  HatP1.exacto_44_14
theorem exacto_44_15 : pairOK_exacto t44 t15 = true :=
  HatP1.exacto_44_15
theorem exacto_44_16 : pairOK_exacto t44 t16 = true :=
  HatP1.exacto_44_16
theorem exacto_44_17 : pairOK_exacto t44 t17 = true :=
  HatP1.exacto_44_17
theorem exacto_44_18 : pairOK_exacto t44 t18 = true :=
  HatP1.exacto_44_18
theorem exacto_44_19 : pairOK_exacto t44 t19 = true :=
  HatP1.exacto_44_19
theorem exacto_44_20 : pairOK_exacto t44 t20 = true :=
  HatP1.exacto_44_20
theorem exacto_44_21 : pairOK_exacto t44 t21 = true :=
  HatP1.exacto_44_21
theorem exacto_44_22 : pairOK_exacto t44 t22 = true :=
  HatP1.exacto_44_22
theorem exacto_44_23 : pairOK_exacto t44 t23 = true :=
  HatP1.exacto_44_23
theorem exacto_44_24 : pairOK_exacto t44 t24 = true :=
  HatP1.exacto_44_24
theorem exacto_44_25 : pairOK_exacto t44 t25 = true :=
  HatP1.exacto_44_25
theorem exacto_44_26 : pairOK_exacto t44 t26 = true :=
  HatP1.exacto_44_26
theorem exacto_44_27 : pairOK_exacto t44 t27 = true :=
  HatP1.exacto_44_27
theorem exacto_44_28 : pairOK_exacto t44 t28 = true :=
  HatP1.exacto_44_28
theorem exacto_44_29 : pairOK_exacto t44 t29 = true :=
  HatP1.exacto_44_29
theorem exacto_44_30 : pairOK_exacto t44 t30 = true :=
  HatP1.exacto_44_30
theorem exacto_44_31 : pairOK_exacto t44 t31 = true :=
  HatP1.exacto_44_31
theorem exacto_44_32 : pairOK_exacto t44 t32 = true :=
  HatP1.exacto_44_32
theorem exacto_44_33 : pairOK_exacto t44 t33 = true :=
  HatP1.exacto_44_33
theorem exacto_44_34 : pairOK_exacto t44 t34 = true :=
  HatP1.exacto_44_34
theorem exacto_44_35 : pairOK_exacto t44 t35 = true :=
  HatP1.exacto_44_35
theorem exacto_44_36 : pairOK_exacto t44 t36 = true :=
  HatP1.exacto_44_36
theorem exacto_44_37 : pairOK_exacto t44 t37 = true :=
  HatP1.exacto_44_37
theorem exacto_44_38 : pairOK_exacto t44 t38 = true :=
  HatP1.exacto_44_38
theorem exacto_44_39 : pairOK_exacto t44 t39 = true :=
  HatP1.exacto_44_39
theorem exacto_44_40 : pairOK_exacto t44 t40 = true :=
  HatP1.exacto_44_40
theorem exacto_44_41 : pairOK_exacto t44 t41 = true :=
  HatP1.exacto_44_41
theorem exacto_44_42 : pairOK_exacto t44 t42 = true :=
  HatP1.exacto_44_42
theorem exacto_44_43 : pairOK_exacto t44 t43 = true :=
  HatP1.exacto_44_43
theorem exacto_44_45 : pairOK_exacto t44 t45 = true :=
  HatP1.exacto_44_45
theorem exacto_44_46 : pairOK_exacto t44 t46 = true :=
  HatP1.exacto_44_46
theorem exacto_44_47 : pairOK_exacto t44 t47 = true :=
  HatP1.exacto_44_47
theorem exacto_44_48 : pairOK_exacto t44 t48 = true :=
  HatP1.exacto_44_48
theorem exacto_44_49 : pairOK_exacto t44 t49 = true :=
  HatP1.exacto_44_49
theorem exacto_44_50 : pairOK_exacto t44 t50 = true :=
  HatP1.exacto_44_50
theorem exacto_44_51 : pairOK_exacto t44 t51 = true :=
  HatP1.exacto_44_51
theorem exacto_44_52 : pairOK_exacto t44 t52 = true :=
  HatP1.exacto_44_52
theorem exacto_44_53 : pairOK_exacto t44 t53 = true :=
  HatP1.exacto_44_53
theorem exacto_44_54 : pairOK_exacto t44 t54 = true :=
  HatP1.exacto_44_54
theorem exacto_44_55 : pairOK_exacto t44 t55 = true :=
  HatP1.exacto_44_55
theorem exacto_44_56 : pairOK_exacto t44 t56 = true :=
  HatP1.exacto_44_56
theorem exacto_44_58 : pairOK_exacto t44 t58 = true :=
  HatP1.exacto_44_58
theorem exacto_44_59 : pairOK_exacto t44 t59 = true :=
  HatP1.exacto_44_59
theorem exacto_44_60 : pairOK_exacto t44 t60 = true :=
  HatP1.exacto_44_60
theorem exacto_44_61 : pairOK_exacto t44 t61 = true :=
  HatP1.exacto_44_61
theorem exacto_44_62 : pairOK_exacto t44 t62 = true :=
  HatP1.exacto_44_62
theorem exacto_44_63 : pairOK_exacto t44 t63 = true :=
  HatP1.exacto_44_63
theorem exacto_44_64 : pairOK_exacto t44 t64 = true :=
  HatP1.exacto_44_64
theorem exacto_44_65 : pairOK_exacto t44 t65 = true :=
  HatP1.exacto_44_65
theorem exacto_44_66 : pairOK_exacto t44 t66 = true :=
  HatP1.exacto_44_66
theorem exacto_44_67 : pairOK_exacto t44 t67 = true :=
  HatP1.exacto_44_67
theorem exacto_44_68 : pairOK_exacto t44 t68 = true :=
  HatP1.exacto_44_68
theorem exacto_44_69 : pairOK_exacto t44 t69 = true :=
  HatP1.exacto_44_69
theorem exacto_44_70 : pairOK_exacto t44 t70 = true :=
  HatP1.exacto_44_70
theorem exacto_44_71 : pairOK_exacto t44 t71 = true :=
  HatP1.exacto_44_71
theorem exacto_44_72 : pairOK_exacto t44 t72 = true :=
  HatP1.exacto_44_72
theorem exacto_44_73 : pairOK_exacto t44 t73 = true :=
  HatP1.exacto_44_73
theorem exacto_44_74 : pairOK_exacto t44 t74 = true :=
  HatP1.exacto_44_74
theorem exacto_44_75 : pairOK_exacto t44 t75 = true :=
  HatP1.exacto_44_75
theorem exacto_44_76 : pairOK_exacto t44 t76 = true :=
  HatP1.exacto_44_76
theorem exacto_45_0 : pairOK_exacto t45 t0 = true :=
  HatP1.exacto_45_0
theorem exacto_45_1 : pairOK_exacto t45 t1 = true :=
  HatP1.exacto_45_1
theorem exacto_45_2 : pairOK_exacto t45 t2 = true :=
  HatP1.exacto_45_2
theorem exacto_45_3 : pairOK_exacto t45 t3 = true :=
  HatP1.exacto_45_3
theorem exacto_45_4 : pairOK_exacto t45 t4 = true :=
  HatP1.exacto_45_4
theorem exacto_45_5 : pairOK_exacto t45 t5 = true :=
  HatP1.exacto_45_5
theorem exacto_45_6 : pairOK_exacto t45 t6 = true :=
  HatP1.exacto_45_6
theorem exacto_45_7 : pairOK_exacto t45 t7 = true :=
  HatP1.exacto_45_7
theorem exacto_45_8 : pairOK_exacto t45 t8 = true :=
  HatP1.exacto_45_8
theorem exacto_45_9 : pairOK_exacto t45 t9 = true :=
  HatP1.exacto_45_9
theorem exacto_45_10 : pairOK_exacto t45 t10 = true :=
  HatP1.exacto_45_10
theorem exacto_45_11 : pairOK_exacto t45 t11 = true :=
  HatP1.exacto_45_11
theorem exacto_45_12 : pairOK_exacto t45 t12 = true :=
  HatP1.exacto_45_12
theorem exacto_45_13 : pairOK_exacto t45 t13 = true :=
  HatP1.exacto_45_13
theorem exacto_45_14 : pairOK_exacto t45 t14 = true :=
  HatP1.exacto_45_14
theorem exacto_45_15 : pairOK_exacto t45 t15 = true :=
  HatP1.exacto_45_15
theorem exacto_45_16 : pairOK_exacto t45 t16 = true :=
  HatP1.exacto_45_16
theorem exacto_45_17 : pairOK_exacto t45 t17 = true :=
  HatP1.exacto_45_17
theorem exacto_45_18 : pairOK_exacto t45 t18 = true :=
  HatP1.exacto_45_18
theorem exacto_45_19 : pairOK_exacto t45 t19 = true :=
  HatP1.exacto_45_19
theorem exacto_45_20 : pairOK_exacto t45 t20 = true :=
  HatP1.exacto_45_20
theorem exacto_45_21 : pairOK_exacto t45 t21 = true :=
  HatP1.exacto_45_21
theorem exacto_45_22 : pairOK_exacto t45 t22 = true :=
  HatP1.exacto_45_22
theorem exacto_45_23 : pairOK_exacto t45 t23 = true :=
  HatP1.exacto_45_23
theorem exacto_45_24 : pairOK_exacto t45 t24 = true :=
  HatP1.exacto_45_24
theorem exacto_45_25 : pairOK_exacto t45 t25 = true :=
  HatP1.exacto_45_25
theorem exacto_45_26 : pairOK_exacto t45 t26 = true :=
  HatP1.exacto_45_26
theorem exacto_45_27 : pairOK_exacto t45 t27 = true :=
  HatP1.exacto_45_27
theorem exacto_45_28 : pairOK_exacto t45 t28 = true :=
  HatP1.exacto_45_28
theorem exacto_45_29 : pairOK_exacto t45 t29 = true :=
  HatP1.exacto_45_29
theorem exacto_45_30 : pairOK_exacto t45 t30 = true :=
  HatP1.exacto_45_30
theorem exacto_45_31 : pairOK_exacto t45 t31 = true :=
  HatP1.exacto_45_31
theorem exacto_45_32 : pairOK_exacto t45 t32 = true :=
  HatP1.exacto_45_32
theorem exacto_45_33 : pairOK_exacto t45 t33 = true :=
  HatP1.exacto_45_33
theorem exacto_45_34 : pairOK_exacto t45 t34 = true :=
  HatP1.exacto_45_34
theorem exacto_45_35 : pairOK_exacto t45 t35 = true :=
  HatP1.exacto_45_35
theorem exacto_45_36 : pairOK_exacto t45 t36 = true :=
  HatP1.exacto_45_36
theorem exacto_45_37 : pairOK_exacto t45 t37 = true :=
  HatP1.exacto_45_37
theorem exacto_45_38 : pairOK_exacto t45 t38 = true :=
  HatP1.exacto_45_38
theorem exacto_45_39 : pairOK_exacto t45 t39 = true :=
  HatP1.exacto_45_39
theorem exacto_45_40 : pairOK_exacto t45 t40 = true :=
  HatP1.exacto_45_40
theorem exacto_45_41 : pairOK_exacto t45 t41 = true :=
  HatP1.exacto_45_41
theorem exacto_45_42 : pairOK_exacto t45 t42 = true :=
  HatP1.exacto_45_42
theorem exacto_45_43 : pairOK_exacto t45 t43 = true :=
  HatP1.exacto_45_43
theorem exacto_45_44 : pairOK_exacto t45 t44 = true :=
  HatP1.exacto_45_44
theorem exacto_45_46 : pairOK_exacto t45 t46 = true :=
  HatP1.exacto_45_46
theorem exacto_45_47 : pairOK_exacto t45 t47 = true :=
  HatP1.exacto_45_47
theorem exacto_45_48 : pairOK_exacto t45 t48 = true :=
  HatP1.exacto_45_48
theorem exacto_45_49 : pairOK_exacto t45 t49 = true :=
  HatP1.exacto_45_49
theorem exacto_45_50 : pairOK_exacto t45 t50 = true :=
  HatP1.exacto_45_50
theorem exacto_45_51 : pairOK_exacto t45 t51 = true :=
  HatP1.exacto_45_51
theorem exacto_45_52 : pairOK_exacto t45 t52 = true :=
  HatP1.exacto_45_52
theorem exacto_45_53 : pairOK_exacto t45 t53 = true :=
  HatP1.exacto_45_53
theorem exacto_45_54 : pairOK_exacto t45 t54 = true :=
  HatP1.exacto_45_54
theorem exacto_45_55 : pairOK_exacto t45 t55 = true :=
  HatP1.exacto_45_55
theorem exacto_45_56 : pairOK_exacto t45 t56 = true :=
  HatP1.exacto_45_56
theorem exacto_45_58 : pairOK_exacto t45 t58 = true :=
  HatP1.exacto_45_58
theorem exacto_45_59 : pairOK_exacto t45 t59 = true :=
  HatP1.exacto_45_59
theorem exacto_45_60 : pairOK_exacto t45 t60 = true :=
  HatP1.exacto_45_60
theorem exacto_45_61 : pairOK_exacto t45 t61 = true :=
  HatP1.exacto_45_61
theorem exacto_45_62 : pairOK_exacto t45 t62 = true :=
  HatP1.exacto_45_62
theorem exacto_45_63 : pairOK_exacto t45 t63 = true :=
  HatP1.exacto_45_63
theorem exacto_45_64 : pairOK_exacto t45 t64 = true :=
  HatP1.exacto_45_64
theorem exacto_45_65 : pairOK_exacto t45 t65 = true :=
  HatP1.exacto_45_65
theorem exacto_45_66 : pairOK_exacto t45 t66 = true :=
  HatP1.exacto_45_66
theorem exacto_45_67 : pairOK_exacto t45 t67 = true :=
  HatP1.exacto_45_67
theorem exacto_45_68 : pairOK_exacto t45 t68 = true :=
  HatP1.exacto_45_68
theorem exacto_45_69 : pairOK_exacto t45 t69 = true :=
  HatP1.exacto_45_69
theorem exacto_45_70 : pairOK_exacto t45 t70 = true :=
  HatP1.exacto_45_70
theorem exacto_45_71 : pairOK_exacto t45 t71 = true :=
  HatP1.exacto_45_71
theorem exacto_45_72 : pairOK_exacto t45 t72 = true :=
  HatP1.exacto_45_72
theorem exacto_45_73 : pairOK_exacto t45 t73 = true :=
  HatP1.exacto_45_73
theorem exacto_45_74 : pairOK_exacto t45 t74 = true :=
  HatP1.exacto_45_74
theorem exacto_45_75 : pairOK_exacto t45 t75 = true :=
  HatP1.exacto_45_75
theorem exacto_45_76 : pairOK_exacto t45 t76 = true :=
  HatP1.exacto_45_76
theorem exacto_46_0 : pairOK_exacto t46 t0 = true :=
  HatP1.exacto_46_0
theorem exacto_46_1 : pairOK_exacto t46 t1 = true :=
  HatP1.exacto_46_1
theorem exacto_46_2 : pairOK_exacto t46 t2 = true :=
  HatP1.exacto_46_2
theorem exacto_46_3 : pairOK_exacto t46 t3 = true :=
  HatP1.exacto_46_3
theorem exacto_46_4 : pairOK_exacto t46 t4 = true :=
  HatP1.exacto_46_4
theorem exacto_46_5 : pairOK_exacto t46 t5 = true :=
  HatP1.exacto_46_5
theorem exacto_46_6 : pairOK_exacto t46 t6 = true :=
  HatP1.exacto_46_6
theorem exacto_46_7 : pairOK_exacto t46 t7 = true :=
  HatP1.exacto_46_7
theorem exacto_46_8 : pairOK_exacto t46 t8 = true :=
  HatP1.exacto_46_8
theorem exacto_46_9 : pairOK_exacto t46 t9 = true :=
  HatP1.exacto_46_9
theorem exacto_46_10 : pairOK_exacto t46 t10 = true :=
  HatP1.exacto_46_10
theorem exacto_46_11 : pairOK_exacto t46 t11 = true :=
  HatP1.exacto_46_11
theorem exacto_46_12 : pairOK_exacto t46 t12 = true :=
  HatP1.exacto_46_12
theorem exacto_46_13 : pairOK_exacto t46 t13 = true :=
  HatP1.exacto_46_13
theorem exacto_46_14 : pairOK_exacto t46 t14 = true :=
  HatP1.exacto_46_14
theorem exacto_46_15 : pairOK_exacto t46 t15 = true :=
  HatP1.exacto_46_15
theorem exacto_46_16 : pairOK_exacto t46 t16 = true :=
  HatP1.exacto_46_16
theorem exacto_46_17 : pairOK_exacto t46 t17 = true :=
  HatP1.exacto_46_17
theorem exacto_46_18 : pairOK_exacto t46 t18 = true :=
  HatP1.exacto_46_18
theorem exacto_46_19 : pairOK_exacto t46 t19 = true :=
  HatP1.exacto_46_19
theorem exacto_46_20 : pairOK_exacto t46 t20 = true :=
  HatP1.exacto_46_20
theorem exacto_46_21 : pairOK_exacto t46 t21 = true :=
  HatP1.exacto_46_21
theorem exacto_46_22 : pairOK_exacto t46 t22 = true :=
  HatP1.exacto_46_22
theorem exacto_46_23 : pairOK_exacto t46 t23 = true :=
  HatP1.exacto_46_23
theorem exacto_46_24 : pairOK_exacto t46 t24 = true :=
  HatP1.exacto_46_24
theorem exacto_46_25 : pairOK_exacto t46 t25 = true :=
  HatP1.exacto_46_25
theorem exacto_46_26 : pairOK_exacto t46 t26 = true :=
  HatP1.exacto_46_26
theorem exacto_46_27 : pairOK_exacto t46 t27 = true :=
  HatP1.exacto_46_27
theorem exacto_46_28 : pairOK_exacto t46 t28 = true :=
  HatP1.exacto_46_28
theorem exacto_46_29 : pairOK_exacto t46 t29 = true :=
  HatP1.exacto_46_29
theorem exacto_46_30 : pairOK_exacto t46 t30 = true :=
  HatP1.exacto_46_30
theorem exacto_46_31 : pairOK_exacto t46 t31 = true :=
  HatP1.exacto_46_31
theorem exacto_46_32 : pairOK_exacto t46 t32 = true :=
  HatP1.exacto_46_32
theorem exacto_46_33 : pairOK_exacto t46 t33 = true :=
  HatP1.exacto_46_33
theorem exacto_46_34 : pairOK_exacto t46 t34 = true :=
  HatP1.exacto_46_34
theorem exacto_46_35 : pairOK_exacto t46 t35 = true :=
  HatP1.exacto_46_35
theorem exacto_46_36 : pairOK_exacto t46 t36 = true :=
  HatP1.exacto_46_36
theorem exacto_46_37 : pairOK_exacto t46 t37 = true :=
  HatP1.exacto_46_37
theorem exacto_46_38 : pairOK_exacto t46 t38 = true :=
  HatP1.exacto_46_38
theorem exacto_46_39 : pairOK_exacto t46 t39 = true :=
  HatP1.exacto_46_39
theorem exacto_46_40 : pairOK_exacto t46 t40 = true :=
  HatP1.exacto_46_40
theorem exacto_46_41 : pairOK_exacto t46 t41 = true :=
  HatP1.exacto_46_41
theorem exacto_46_42 : pairOK_exacto t46 t42 = true :=
  HatP1.exacto_46_42
theorem exacto_46_43 : pairOK_exacto t46 t43 = true :=
  HatP1.exacto_46_43
theorem exacto_46_44 : pairOK_exacto t46 t44 = true :=
  HatP1.exacto_46_44
theorem exacto_46_45 : pairOK_exacto t46 t45 = true :=
  HatP1.exacto_46_45
theorem exacto_46_47 : pairOK_exacto t46 t47 = true :=
  HatP1.exacto_46_47
theorem exacto_46_48 : pairOK_exacto t46 t48 = true :=
  HatP1.exacto_46_48
theorem exacto_46_49 : pairOK_exacto t46 t49 = true :=
  HatP1.exacto_46_49
theorem exacto_46_50 : pairOK_exacto t46 t50 = true :=
  HatP1.exacto_46_50
theorem exacto_46_51 : pairOK_exacto t46 t51 = true :=
  HatP1.exacto_46_51
theorem exacto_46_52 : pairOK_exacto t46 t52 = true :=
  HatP1.exacto_46_52
theorem exacto_46_53 : pairOK_exacto t46 t53 = true :=
  HatP1.exacto_46_53
theorem exacto_46_54 : pairOK_exacto t46 t54 = true :=
  HatP1.exacto_46_54
theorem exacto_46_55 : pairOK_exacto t46 t55 = true :=
  HatP1.exacto_46_55
theorem exacto_46_56 : pairOK_exacto t46 t56 = true :=
  HatP1.exacto_46_56
theorem exacto_46_58 : pairOK_exacto t46 t58 = true :=
  HatP1.exacto_46_58
theorem exacto_46_59 : pairOK_exacto t46 t59 = true :=
  HatP1.exacto_46_59
theorem exacto_46_60 : pairOK_exacto t46 t60 = true :=
  HatP1.exacto_46_60
theorem exacto_46_61 : pairOK_exacto t46 t61 = true :=
  HatP1.exacto_46_61
theorem exacto_46_62 : pairOK_exacto t46 t62 = true :=
  HatP1.exacto_46_62
theorem exacto_46_63 : pairOK_exacto t46 t63 = true :=
  HatP1.exacto_46_63
theorem exacto_46_64 : pairOK_exacto t46 t64 = true :=
  HatP1.exacto_46_64
theorem exacto_46_65 : pairOK_exacto t46 t65 = true :=
  HatP1.exacto_46_65
theorem exacto_46_66 : pairOK_exacto t46 t66 = true :=
  HatP1.exacto_46_66
theorem exacto_46_67 : pairOK_exacto t46 t67 = true :=
  HatP1.exacto_46_67
theorem exacto_46_68 : pairOK_exacto t46 t68 = true :=
  HatP1.exacto_46_68
theorem exacto_46_69 : pairOK_exacto t46 t69 = true :=
  HatP1.exacto_46_69
theorem exacto_46_70 : pairOK_exacto t46 t70 = true :=
  HatP1.exacto_46_70
theorem exacto_46_71 : pairOK_exacto t46 t71 = true :=
  HatP1.exacto_46_71
theorem exacto_46_72 : pairOK_exacto t46 t72 = true :=
  HatP1.exacto_46_72
theorem exacto_46_73 : pairOK_exacto t46 t73 = true :=
  HatP1.exacto_46_73
theorem exacto_46_74 : pairOK_exacto t46 t74 = true :=
  HatP1.exacto_46_74
theorem exacto_46_75 : pairOK_exacto t46 t75 = true :=
  HatP1.exacto_46_75
theorem exacto_46_76 : pairOK_exacto t46 t76 = true :=
  HatP1.exacto_46_76
theorem exacto_47_0 : pairOK_exacto t47 t0 = true :=
  HatP1.exacto_47_0
theorem exacto_47_1 : pairOK_exacto t47 t1 = true :=
  HatP1.exacto_47_1
theorem exacto_47_2 : pairOK_exacto t47 t2 = true :=
  HatP1.exacto_47_2
theorem exacto_47_3 : pairOK_exacto t47 t3 = true :=
  HatP1.exacto_47_3
theorem exacto_47_4 : pairOK_exacto t47 t4 = true :=
  HatP1.exacto_47_4
theorem exacto_47_5 : pairOK_exacto t47 t5 = true :=
  HatP1.exacto_47_5
theorem exacto_47_6 : pairOK_exacto t47 t6 = true :=
  HatP1.exacto_47_6
theorem exacto_47_7 : pairOK_exacto t47 t7 = true :=
  HatP1.exacto_47_7
theorem exacto_47_8 : pairOK_exacto t47 t8 = true :=
  HatP1.exacto_47_8
theorem exacto_47_9 : pairOK_exacto t47 t9 = true :=
  HatP1.exacto_47_9
theorem exacto_47_10 : pairOK_exacto t47 t10 = true :=
  HatP1.exacto_47_10
theorem exacto_47_11 : pairOK_exacto t47 t11 = true :=
  HatP1.exacto_47_11
theorem exacto_47_12 : pairOK_exacto t47 t12 = true :=
  HatP1.exacto_47_12
theorem exacto_47_13 : pairOK_exacto t47 t13 = true :=
  HatP1.exacto_47_13
theorem exacto_47_14 : pairOK_exacto t47 t14 = true :=
  HatP1.exacto_47_14
theorem exacto_47_15 : pairOK_exacto t47 t15 = true :=
  HatP1.exacto_47_15
theorem exacto_47_16 : pairOK_exacto t47 t16 = true :=
  HatP1.exacto_47_16
theorem exacto_47_17 : pairOK_exacto t47 t17 = true :=
  HatP1.exacto_47_17
theorem exacto_47_18 : pairOK_exacto t47 t18 = true :=
  HatP1.exacto_47_18
theorem exacto_47_19 : pairOK_exacto t47 t19 = true :=
  HatP1.exacto_47_19
theorem exacto_47_20 : pairOK_exacto t47 t20 = true :=
  HatP1.exacto_47_20
theorem exacto_47_21 : pairOK_exacto t47 t21 = true :=
  HatP1.exacto_47_21
theorem exacto_47_22 : pairOK_exacto t47 t22 = true :=
  HatP1.exacto_47_22
theorem exacto_47_23 : pairOK_exacto t47 t23 = true :=
  HatP1.exacto_47_23
theorem exacto_47_24 : pairOK_exacto t47 t24 = true :=
  HatP1.exacto_47_24
theorem exacto_47_25 : pairOK_exacto t47 t25 = true :=
  HatP1.exacto_47_25
theorem exacto_47_26 : pairOK_exacto t47 t26 = true :=
  HatP1.exacto_47_26
theorem exacto_47_27 : pairOK_exacto t47 t27 = true :=
  HatP1.exacto_47_27
theorem exacto_47_28 : pairOK_exacto t47 t28 = true :=
  HatP1.exacto_47_28
theorem exacto_47_29 : pairOK_exacto t47 t29 = true :=
  HatP1.exacto_47_29
theorem exacto_47_30 : pairOK_exacto t47 t30 = true :=
  HatP1.exacto_47_30
theorem exacto_47_31 : pairOK_exacto t47 t31 = true :=
  HatP1.exacto_47_31
theorem exacto_47_32 : pairOK_exacto t47 t32 = true :=
  HatP1.exacto_47_32
theorem exacto_47_33 : pairOK_exacto t47 t33 = true :=
  HatP1.exacto_47_33
theorem exacto_47_34 : pairOK_exacto t47 t34 = true :=
  HatP1.exacto_47_34
theorem exacto_47_35 : pairOK_exacto t47 t35 = true :=
  HatP1.exacto_47_35
theorem exacto_47_36 : pairOK_exacto t47 t36 = true :=
  HatP1.exacto_47_36
theorem exacto_47_37 : pairOK_exacto t47 t37 = true :=
  HatP1.exacto_47_37
theorem exacto_47_38 : pairOK_exacto t47 t38 = true :=
  HatP1.exacto_47_38
theorem exacto_47_39 : pairOK_exacto t47 t39 = true :=
  HatP1.exacto_47_39
theorem exacto_47_40 : pairOK_exacto t47 t40 = true :=
  HatP1.exacto_47_40
theorem exacto_47_41 : pairOK_exacto t47 t41 = true :=
  HatP1.exacto_47_41
theorem exacto_47_42 : pairOK_exacto t47 t42 = true :=
  HatP1.exacto_47_42
theorem exacto_47_43 : pairOK_exacto t47 t43 = true :=
  HatP1.exacto_47_43
theorem exacto_47_44 : pairOK_exacto t47 t44 = true :=
  HatP1.exacto_47_44
theorem exacto_47_45 : pairOK_exacto t47 t45 = true :=
  HatP1.exacto_47_45
theorem exacto_47_46 : pairOK_exacto t47 t46 = true :=
  HatP1.exacto_47_46
theorem exacto_47_48 : pairOK_exacto t47 t48 = true :=
  HatP1.exacto_47_48
theorem exacto_47_49 : pairOK_exacto t47 t49 = true :=
  HatP1.exacto_47_49
theorem exacto_47_50 : pairOK_exacto t47 t50 = true :=
  HatP1.exacto_47_50
theorem exacto_47_51 : pairOK_exacto t47 t51 = true :=
  HatP1.exacto_47_51
theorem exacto_47_52 : pairOK_exacto t47 t52 = true :=
  HatP1.exacto_47_52
theorem exacto_47_53 : pairOK_exacto t47 t53 = true :=
  HatP1.exacto_47_53
theorem exacto_47_54 : pairOK_exacto t47 t54 = true :=
  HatP1.exacto_47_54
theorem exacto_47_55 : pairOK_exacto t47 t55 = true :=
  HatP1.exacto_47_55
theorem exacto_47_56 : pairOK_exacto t47 t56 = true :=
  HatP1.exacto_47_56
theorem exacto_47_58 : pairOK_exacto t47 t58 = true :=
  HatP1.exacto_47_58
theorem exacto_47_59 : pairOK_exacto t47 t59 = true :=
  HatP1.exacto_47_59
theorem exacto_47_60 : pairOK_exacto t47 t60 = true :=
  HatP1.exacto_47_60
theorem exacto_47_61 : pairOK_exacto t47 t61 = true :=
  HatP1.exacto_47_61
theorem exacto_47_62 : pairOK_exacto t47 t62 = true :=
  HatP1.exacto_47_62
theorem exacto_47_63 : pairOK_exacto t47 t63 = true :=
  HatP1.exacto_47_63
theorem exacto_47_64 : pairOK_exacto t47 t64 = true :=
  HatP1.exacto_47_64
theorem exacto_47_65 : pairOK_exacto t47 t65 = true :=
  HatP1.exacto_47_65
theorem exacto_47_66 : pairOK_exacto t47 t66 = true :=
  HatP1.exacto_47_66
theorem exacto_47_67 : pairOK_exacto t47 t67 = true :=
  HatP1.exacto_47_67
theorem exacto_47_68 : pairOK_exacto t47 t68 = true :=
  HatP1.exacto_47_68
theorem exacto_47_69 : pairOK_exacto t47 t69 = true :=
  HatP1.exacto_47_69
theorem exacto_47_70 : pairOK_exacto t47 t70 = true :=
  HatP1.exacto_47_70
theorem exacto_47_71 : pairOK_exacto t47 t71 = true :=
  HatP1.exacto_47_71
theorem exacto_47_72 : pairOK_exacto t47 t72 = true :=
  HatP1.exacto_47_72
theorem exacto_47_73 : pairOK_exacto t47 t73 = true :=
  HatP1.exacto_47_73
theorem exacto_47_74 : pairOK_exacto t47 t74 = true :=
  HatP1.exacto_47_74
theorem exacto_47_75 : pairOK_exacto t47 t75 = true :=
  HatP1.exacto_47_75
theorem exacto_47_76 : pairOK_exacto t47 t76 = true :=
  HatP1.exacto_47_76
theorem exacto_48_0 : pairOK_exacto t48 t0 = true :=
  HatP1.exacto_48_0
theorem exacto_48_1 : pairOK_exacto t48 t1 = true :=
  HatP1.exacto_48_1
theorem exacto_48_2 : pairOK_exacto t48 t2 = true :=
  HatP1.exacto_48_2
theorem exacto_48_3 : pairOK_exacto t48 t3 = true :=
  HatP1.exacto_48_3
theorem exacto_48_4 : pairOK_exacto t48 t4 = true :=
  HatP1.exacto_48_4
theorem exacto_48_5 : pairOK_exacto t48 t5 = true :=
  HatP1.exacto_48_5
theorem exacto_48_6 : pairOK_exacto t48 t6 = true :=
  HatP1.exacto_48_6
theorem exacto_48_7 : pairOK_exacto t48 t7 = true :=
  HatP1.exacto_48_7
theorem exacto_48_8 : pairOK_exacto t48 t8 = true :=
  HatP1.exacto_48_8
theorem exacto_48_9 : pairOK_exacto t48 t9 = true :=
  HatP1.exacto_48_9
theorem exacto_48_10 : pairOK_exacto t48 t10 = true :=
  HatP1.exacto_48_10
theorem exacto_48_11 : pairOK_exacto t48 t11 = true :=
  HatP1.exacto_48_11
theorem exacto_48_12 : pairOK_exacto t48 t12 = true :=
  HatP1.exacto_48_12
theorem exacto_48_13 : pairOK_exacto t48 t13 = true :=
  HatP1.exacto_48_13
theorem exacto_48_14 : pairOK_exacto t48 t14 = true :=
  HatP1.exacto_48_14
theorem exacto_48_15 : pairOK_exacto t48 t15 = true :=
  HatP1.exacto_48_15
theorem exacto_48_16 : pairOK_exacto t48 t16 = true :=
  HatP1.exacto_48_16
theorem exacto_48_17 : pairOK_exacto t48 t17 = true :=
  HatP1.exacto_48_17
theorem exacto_48_18 : pairOK_exacto t48 t18 = true :=
  HatP1.exacto_48_18
theorem exacto_48_19 : pairOK_exacto t48 t19 = true :=
  HatP1.exacto_48_19
theorem exacto_48_20 : pairOK_exacto t48 t20 = true :=
  HatP1.exacto_48_20
theorem exacto_48_21 : pairOK_exacto t48 t21 = true :=
  HatP1.exacto_48_21
theorem exacto_48_22 : pairOK_exacto t48 t22 = true :=
  HatP1.exacto_48_22
theorem exacto_48_23 : pairOK_exacto t48 t23 = true :=
  HatP1.exacto_48_23
theorem exacto_48_24 : pairOK_exacto t48 t24 = true :=
  HatP1.exacto_48_24
theorem exacto_48_25 : pairOK_exacto t48 t25 = true :=
  HatP1.exacto_48_25
theorem exacto_48_26 : pairOK_exacto t48 t26 = true :=
  HatP1.exacto_48_26
theorem exacto_48_27 : pairOK_exacto t48 t27 = true :=
  HatP1.exacto_48_27
theorem exacto_48_28 : pairOK_exacto t48 t28 = true :=
  HatP1.exacto_48_28
theorem exacto_48_29 : pairOK_exacto t48 t29 = true :=
  HatP1.exacto_48_29
theorem exacto_48_30 : pairOK_exacto t48 t30 = true :=
  HatP1.exacto_48_30
theorem exacto_48_31 : pairOK_exacto t48 t31 = true :=
  HatP1.exacto_48_31
theorem exacto_48_32 : pairOK_exacto t48 t32 = true :=
  HatP1.exacto_48_32
theorem exacto_48_33 : pairOK_exacto t48 t33 = true :=
  HatP1.exacto_48_33
theorem exacto_48_34 : pairOK_exacto t48 t34 = true :=
  HatP1.exacto_48_34
theorem exacto_48_35 : pairOK_exacto t48 t35 = true :=
  HatP1.exacto_48_35
theorem exacto_48_36 : pairOK_exacto t48 t36 = true :=
  HatP1.exacto_48_36
theorem exacto_48_37 : pairOK_exacto t48 t37 = true :=
  HatP1.exacto_48_37
theorem exacto_48_38 : pairOK_exacto t48 t38 = true :=
  HatP1.exacto_48_38
theorem exacto_48_39 : pairOK_exacto t48 t39 = true :=
  HatP1.exacto_48_39
theorem exacto_48_40 : pairOK_exacto t48 t40 = true :=
  HatP1.exacto_48_40
theorem exacto_48_41 : pairOK_exacto t48 t41 = true :=
  HatP1.exacto_48_41
theorem exacto_48_42 : pairOK_exacto t48 t42 = true :=
  HatP1.exacto_48_42
theorem exacto_48_43 : pairOK_exacto t48 t43 = true :=
  HatP1.exacto_48_43
theorem exacto_48_44 : pairOK_exacto t48 t44 = true :=
  HatP1.exacto_48_44
theorem exacto_48_45 : pairOK_exacto t48 t45 = true :=
  HatP1.exacto_48_45
theorem exacto_48_46 : pairOK_exacto t48 t46 = true :=
  HatP1.exacto_48_46
theorem exacto_48_47 : pairOK_exacto t48 t47 = true :=
  HatP1.exacto_48_47
theorem exacto_48_49 : pairOK_exacto t48 t49 = true :=
  HatP1.exacto_48_49
theorem exacto_48_50 : pairOK_exacto t48 t50 = true :=
  HatP1.exacto_48_50
theorem exacto_48_51 : pairOK_exacto t48 t51 = true :=
  HatP1.exacto_48_51
theorem exacto_48_52 : pairOK_exacto t48 t52 = true :=
  HatP1.exacto_48_52
theorem exacto_48_53 : pairOK_exacto t48 t53 = true :=
  HatP1.exacto_48_53
theorem exacto_48_54 : pairOK_exacto t48 t54 = true :=
  HatP1.exacto_48_54
theorem exacto_48_55 : pairOK_exacto t48 t55 = true :=
  HatP1.exacto_48_55
theorem exacto_48_56 : pairOK_exacto t48 t56 = true :=
  HatP1.exacto_48_56
theorem exacto_48_58 : pairOK_exacto t48 t58 = true :=
  HatP1.exacto_48_58
theorem exacto_48_59 : pairOK_exacto t48 t59 = true :=
  HatP1.exacto_48_59
theorem exacto_48_60 : pairOK_exacto t48 t60 = true :=
  HatP1.exacto_48_60
theorem exacto_48_61 : pairOK_exacto t48 t61 = true :=
  HatP1.exacto_48_61
theorem exacto_48_62 : pairOK_exacto t48 t62 = true :=
  HatP1.exacto_48_62
theorem exacto_48_63 : pairOK_exacto t48 t63 = true :=
  HatP1.exacto_48_63
theorem exacto_48_64 : pairOK_exacto t48 t64 = true :=
  HatP1.exacto_48_64
theorem exacto_48_65 : pairOK_exacto t48 t65 = true :=
  HatP1.exacto_48_65
theorem exacto_48_66 : pairOK_exacto t48 t66 = true :=
  HatP1.exacto_48_66
theorem exacto_48_67 : pairOK_exacto t48 t67 = true :=
  HatP1.exacto_48_67
theorem exacto_48_68 : pairOK_exacto t48 t68 = true :=
  HatP1.exacto_48_68
theorem exacto_48_69 : pairOK_exacto t48 t69 = true :=
  HatP1.exacto_48_69
theorem exacto_48_70 : pairOK_exacto t48 t70 = true :=
  HatP1.exacto_48_70
theorem exacto_48_71 : pairOK_exacto t48 t71 = true :=
  HatP1.exacto_48_71
theorem exacto_48_72 : pairOK_exacto t48 t72 = true :=
  HatP1.exacto_48_72
theorem exacto_48_73 : pairOK_exacto t48 t73 = true :=
  HatP1.exacto_48_73
theorem exacto_48_74 : pairOK_exacto t48 t74 = true :=
  HatP1.exacto_48_74
theorem exacto_48_75 : pairOK_exacto t48 t75 = true :=
  HatP1.exacto_48_75
theorem exacto_48_76 : pairOK_exacto t48 t76 = true :=
  HatP1.exacto_48_76
theorem exacto_49_0 : pairOK_exacto t49 t0 = true :=
  HatP1.exacto_49_0
theorem exacto_49_1 : pairOK_exacto t49 t1 = true :=
  HatP1.exacto_49_1
theorem exacto_49_2 : pairOK_exacto t49 t2 = true :=
  HatP1.exacto_49_2
theorem exacto_49_3 : pairOK_exacto t49 t3 = true :=
  HatP1.exacto_49_3
theorem exacto_49_4 : pairOK_exacto t49 t4 = true :=
  HatP1.exacto_49_4
theorem exacto_49_5 : pairOK_exacto t49 t5 = true :=
  HatP1.exacto_49_5
theorem exacto_49_6 : pairOK_exacto t49 t6 = true :=
  HatP1.exacto_49_6
theorem exacto_49_7 : pairOK_exacto t49 t7 = true :=
  HatP1.exacto_49_7
theorem exacto_49_8 : pairOK_exacto t49 t8 = true :=
  HatP1.exacto_49_8
theorem exacto_49_9 : pairOK_exacto t49 t9 = true :=
  HatP1.exacto_49_9
theorem exacto_49_10 : pairOK_exacto t49 t10 = true :=
  HatP1.exacto_49_10
theorem exacto_49_11 : pairOK_exacto t49 t11 = true :=
  HatP1.exacto_49_11
theorem exacto_49_12 : pairOK_exacto t49 t12 = true :=
  HatP1.exacto_49_12
theorem exacto_49_13 : pairOK_exacto t49 t13 = true :=
  HatP1.exacto_49_13
theorem exacto_49_14 : pairOK_exacto t49 t14 = true :=
  HatP1.exacto_49_14
theorem exacto_49_15 : pairOK_exacto t49 t15 = true :=
  HatP1.exacto_49_15
theorem exacto_49_16 : pairOK_exacto t49 t16 = true :=
  HatP1.exacto_49_16
theorem exacto_49_17 : pairOK_exacto t49 t17 = true :=
  HatP1.exacto_49_17
theorem exacto_49_18 : pairOK_exacto t49 t18 = true :=
  HatP1.exacto_49_18
theorem exacto_49_19 : pairOK_exacto t49 t19 = true :=
  HatP1.exacto_49_19
theorem exacto_49_20 : pairOK_exacto t49 t20 = true :=
  HatP1.exacto_49_20
theorem exacto_49_21 : pairOK_exacto t49 t21 = true :=
  HatP1.exacto_49_21
theorem exacto_49_22 : pairOK_exacto t49 t22 = true :=
  HatP1.exacto_49_22
theorem exacto_49_23 : pairOK_exacto t49 t23 = true :=
  HatP1.exacto_49_23
theorem exacto_49_24 : pairOK_exacto t49 t24 = true :=
  HatP1.exacto_49_24
theorem exacto_49_25 : pairOK_exacto t49 t25 = true :=
  HatP1.exacto_49_25
theorem exacto_49_26 : pairOK_exacto t49 t26 = true :=
  HatP1.exacto_49_26
theorem exacto_49_27 : pairOK_exacto t49 t27 = true :=
  HatP1.exacto_49_27
theorem exacto_49_28 : pairOK_exacto t49 t28 = true :=
  HatP1.exacto_49_28
theorem exacto_49_29 : pairOK_exacto t49 t29 = true :=
  HatP1.exacto_49_29
theorem exacto_49_30 : pairOK_exacto t49 t30 = true :=
  HatP1.exacto_49_30
theorem exacto_49_31 : pairOK_exacto t49 t31 = true :=
  HatP1.exacto_49_31
theorem exacto_49_32 : pairOK_exacto t49 t32 = true :=
  HatP1.exacto_49_32
theorem exacto_49_33 : pairOK_exacto t49 t33 = true :=
  HatP1.exacto_49_33
theorem exacto_49_34 : pairOK_exacto t49 t34 = true :=
  HatP1.exacto_49_34
theorem exacto_49_35 : pairOK_exacto t49 t35 = true :=
  HatP1.exacto_49_35
theorem exacto_49_36 : pairOK_exacto t49 t36 = true :=
  HatP1.exacto_49_36
theorem exacto_49_37 : pairOK_exacto t49 t37 = true :=
  HatP1.exacto_49_37
theorem exacto_49_38 : pairOK_exacto t49 t38 = true :=
  HatP1.exacto_49_38
theorem exacto_49_39 : pairOK_exacto t49 t39 = true :=
  HatP1.exacto_49_39
theorem exacto_49_40 : pairOK_exacto t49 t40 = true :=
  HatP1.exacto_49_40
theorem exacto_49_41 : pairOK_exacto t49 t41 = true :=
  HatP1.exacto_49_41
theorem exacto_49_42 : pairOK_exacto t49 t42 = true :=
  HatP1.exacto_49_42
theorem exacto_49_43 : pairOK_exacto t49 t43 = true :=
  HatP1.exacto_49_43
theorem exacto_49_44 : pairOK_exacto t49 t44 = true :=
  HatP1.exacto_49_44
theorem exacto_49_45 : pairOK_exacto t49 t45 = true :=
  HatP1.exacto_49_45
theorem exacto_49_46 : pairOK_exacto t49 t46 = true :=
  HatP1.exacto_49_46
theorem exacto_49_47 : pairOK_exacto t49 t47 = true :=
  HatP1.exacto_49_47
theorem exacto_49_48 : pairOK_exacto t49 t48 = true :=
  HatP1.exacto_49_48
theorem exacto_49_50 : pairOK_exacto t49 t50 = true :=
  HatP1.exacto_49_50
theorem exacto_49_51 : pairOK_exacto t49 t51 = true :=
  HatP1.exacto_49_51
theorem exacto_49_52 : pairOK_exacto t49 t52 = true :=
  HatP1.exacto_49_52
theorem exacto_49_53 : pairOK_exacto t49 t53 = true :=
  HatP1.exacto_49_53
theorem exacto_49_54 : pairOK_exacto t49 t54 = true :=
  HatP1.exacto_49_54
theorem exacto_49_55 : pairOK_exacto t49 t55 = true :=
  HatP1.exacto_49_55
theorem exacto_49_56 : pairOK_exacto t49 t56 = true :=
  HatP1.exacto_49_56
theorem exacto_49_58 : pairOK_exacto t49 t58 = true :=
  HatP1.exacto_49_58
theorem exacto_49_59 : pairOK_exacto t49 t59 = true :=
  HatP1.exacto_49_59
theorem exacto_49_60 : pairOK_exacto t49 t60 = true :=
  HatP1.exacto_49_60
theorem exacto_49_61 : pairOK_exacto t49 t61 = true :=
  HatP1.exacto_49_61
theorem exacto_49_62 : pairOK_exacto t49 t62 = true :=
  HatP1.exacto_49_62
theorem exacto_49_63 : pairOK_exacto t49 t63 = true :=
  HatP1.exacto_49_63
theorem exacto_49_64 : pairOK_exacto t49 t64 = true :=
  HatP1.exacto_49_64
theorem exacto_49_65 : pairOK_exacto t49 t65 = true :=
  HatP1.exacto_49_65
theorem exacto_49_66 : pairOK_exacto t49 t66 = true :=
  HatP1.exacto_49_66
theorem exacto_49_67 : pairOK_exacto t49 t67 = true :=
  HatP1.exacto_49_67
theorem exacto_49_68 : pairOK_exacto t49 t68 = true :=
  HatP1.exacto_49_68
theorem exacto_49_69 : pairOK_exacto t49 t69 = true :=
  HatP1.exacto_49_69
theorem exacto_49_70 : pairOK_exacto t49 t70 = true :=
  HatP1.exacto_49_70
theorem exacto_49_71 : pairOK_exacto t49 t71 = true :=
  HatP1.exacto_49_71
theorem exacto_49_72 : pairOK_exacto t49 t72 = true :=
  HatP1.exacto_49_72
theorem exacto_49_73 : pairOK_exacto t49 t73 = true :=
  HatP1.exacto_49_73
theorem exacto_49_74 : pairOK_exacto t49 t74 = true :=
  HatP1.exacto_49_74
theorem exacto_49_75 : pairOK_exacto t49 t75 = true :=
  HatP1.exacto_49_75
theorem exacto_49_76 : pairOK_exacto t49 t76 = true :=
  HatP1.exacto_49_76
theorem exacto_50_0 : pairOK_exacto t50 t0 = true :=
  HatP1.exacto_50_0
theorem exacto_50_1 : pairOK_exacto t50 t1 = true :=
  HatP1.exacto_50_1
theorem exacto_50_2 : pairOK_exacto t50 t2 = true :=
  HatP1.exacto_50_2
theorem exacto_50_3 : pairOK_exacto t50 t3 = true :=
  HatP1.exacto_50_3
theorem exacto_50_4 : pairOK_exacto t50 t4 = true :=
  HatP1.exacto_50_4
theorem exacto_50_5 : pairOK_exacto t50 t5 = true :=
  HatP1.exacto_50_5
theorem exacto_50_6 : pairOK_exacto t50 t6 = true :=
  HatP1.exacto_50_6
theorem exacto_50_7 : pairOK_exacto t50 t7 = true :=
  HatP1.exacto_50_7
theorem exacto_50_8 : pairOK_exacto t50 t8 = true :=
  HatP1.exacto_50_8
theorem exacto_50_9 : pairOK_exacto t50 t9 = true :=
  HatP1.exacto_50_9
theorem exacto_50_10 : pairOK_exacto t50 t10 = true :=
  HatP1.exacto_50_10
theorem exacto_50_11 : pairOK_exacto t50 t11 = true :=
  HatP1.exacto_50_11
theorem exacto_50_12 : pairOK_exacto t50 t12 = true :=
  HatP1.exacto_50_12
theorem exacto_50_13 : pairOK_exacto t50 t13 = true :=
  HatP1.exacto_50_13
theorem exacto_50_14 : pairOK_exacto t50 t14 = true :=
  HatP1.exacto_50_14
theorem exacto_50_15 : pairOK_exacto t50 t15 = true :=
  HatP1.exacto_50_15
theorem exacto_50_16 : pairOK_exacto t50 t16 = true :=
  HatP1.exacto_50_16
theorem exacto_50_17 : pairOK_exacto t50 t17 = true :=
  HatP1.exacto_50_17
theorem exacto_50_18 : pairOK_exacto t50 t18 = true :=
  HatP1.exacto_50_18
theorem exacto_50_19 : pairOK_exacto t50 t19 = true :=
  HatP1.exacto_50_19
theorem exacto_50_20 : pairOK_exacto t50 t20 = true :=
  HatP1.exacto_50_20
theorem exacto_50_21 : pairOK_exacto t50 t21 = true :=
  HatP1.exacto_50_21
theorem exacto_50_22 : pairOK_exacto t50 t22 = true :=
  HatP1.exacto_50_22
theorem exacto_50_23 : pairOK_exacto t50 t23 = true :=
  HatP1.exacto_50_23
theorem exacto_50_24 : pairOK_exacto t50 t24 = true :=
  HatP1.exacto_50_24
theorem exacto_50_25 : pairOK_exacto t50 t25 = true :=
  HatP1.exacto_50_25
theorem exacto_50_26 : pairOK_exacto t50 t26 = true :=
  HatP1.exacto_50_26
theorem exacto_50_27 : pairOK_exacto t50 t27 = true :=
  HatP1.exacto_50_27
theorem exacto_50_28 : pairOK_exacto t50 t28 = true :=
  HatP1.exacto_50_28
theorem exacto_50_29 : pairOK_exacto t50 t29 = true :=
  HatP1.exacto_50_29
theorem exacto_50_30 : pairOK_exacto t50 t30 = true :=
  HatP1.exacto_50_30
theorem exacto_50_31 : pairOK_exacto t50 t31 = true :=
  HatP1.exacto_50_31
theorem exacto_50_32 : pairOK_exacto t50 t32 = true :=
  HatP1.exacto_50_32
theorem exacto_50_33 : pairOK_exacto t50 t33 = true :=
  HatP1.exacto_50_33
theorem exacto_50_34 : pairOK_exacto t50 t34 = true :=
  HatP1.exacto_50_34
theorem exacto_50_35 : pairOK_exacto t50 t35 = true :=
  HatP1.exacto_50_35
theorem exacto_50_36 : pairOK_exacto t50 t36 = true :=
  HatP1.exacto_50_36
theorem exacto_50_37 : pairOK_exacto t50 t37 = true :=
  HatP1.exacto_50_37
theorem exacto_50_38 : pairOK_exacto t50 t38 = true :=
  HatP1.exacto_50_38
theorem exacto_50_39 : pairOK_exacto t50 t39 = true :=
  HatP1.exacto_50_39
theorem exacto_50_40 : pairOK_exacto t50 t40 = true :=
  HatP1.exacto_50_40
theorem exacto_50_41 : pairOK_exacto t50 t41 = true :=
  HatP1.exacto_50_41
theorem exacto_50_42 : pairOK_exacto t50 t42 = true :=
  HatP1.exacto_50_42
theorem exacto_50_43 : pairOK_exacto t50 t43 = true :=
  HatP1.exacto_50_43
theorem exacto_50_44 : pairOK_exacto t50 t44 = true :=
  HatP1.exacto_50_44
theorem exacto_50_45 : pairOK_exacto t50 t45 = true :=
  HatP1.exacto_50_45
theorem exacto_50_46 : pairOK_exacto t50 t46 = true :=
  HatP1.exacto_50_46
theorem exacto_50_47 : pairOK_exacto t50 t47 = true :=
  HatP1.exacto_50_47
theorem exacto_50_48 : pairOK_exacto t50 t48 = true :=
  HatP1.exacto_50_48
theorem exacto_50_49 : pairOK_exacto t50 t49 = true :=
  HatP1.exacto_50_49
theorem exacto_50_51 : pairOK_exacto t50 t51 = true :=
  HatP1.exacto_50_51
theorem exacto_50_52 : pairOK_exacto t50 t52 = true :=
  HatP1.exacto_50_52
theorem exacto_50_53 : pairOK_exacto t50 t53 = true :=
  HatP1.exacto_50_53
theorem exacto_50_54 : pairOK_exacto t50 t54 = true :=
  HatP1.exacto_50_54
theorem exacto_50_55 : pairOK_exacto t50 t55 = true :=
  HatP1.exacto_50_55
theorem exacto_50_56 : pairOK_exacto t50 t56 = true :=
  HatP1.exacto_50_56
theorem exacto_50_58 : pairOK_exacto t50 t58 = true :=
  HatP1.exacto_50_58
theorem exacto_50_59 : pairOK_exacto t50 t59 = true :=
  HatP1.exacto_50_59
theorem exacto_50_60 : pairOK_exacto t50 t60 = true :=
  HatP1.exacto_50_60
theorem exacto_50_61 : pairOK_exacto t50 t61 = true :=
  HatP1.exacto_50_61
theorem exacto_50_62 : pairOK_exacto t50 t62 = true :=
  HatP1.exacto_50_62
theorem exacto_50_63 : pairOK_exacto t50 t63 = true :=
  HatP1.exacto_50_63
theorem exacto_50_64 : pairOK_exacto t50 t64 = true :=
  HatP1.exacto_50_64
theorem exacto_50_65 : pairOK_exacto t50 t65 = true :=
  HatP1.exacto_50_65
theorem exacto_50_66 : pairOK_exacto t50 t66 = true :=
  HatP1.exacto_50_66
theorem exacto_50_67 : pairOK_exacto t50 t67 = true :=
  HatP1.exacto_50_67
theorem exacto_50_68 : pairOK_exacto t50 t68 = true :=
  HatP1.exacto_50_68
theorem exacto_50_69 : pairOK_exacto t50 t69 = true :=
  HatP1.exacto_50_69
theorem exacto_50_70 : pairOK_exacto t50 t70 = true :=
  HatP1.exacto_50_70
theorem exacto_50_71 : pairOK_exacto t50 t71 = true :=
  HatP1.exacto_50_71
theorem exacto_50_72 : pairOK_exacto t50 t72 = true :=
  HatP1.exacto_50_72
theorem exacto_50_73 : pairOK_exacto t50 t73 = true :=
  HatP1.exacto_50_73
theorem exacto_50_74 : pairOK_exacto t50 t74 = true :=
  HatP1.exacto_50_74
theorem exacto_50_75 : pairOK_exacto t50 t75 = true :=
  HatP1.exacto_50_75
theorem exacto_50_76 : pairOK_exacto t50 t76 = true :=
  HatP1.exacto_50_76
theorem exacto_51_0 : pairOK_exacto t51 t0 = true :=
  HatP1.exacto_51_0
theorem exacto_51_1 : pairOK_exacto t51 t1 = true :=
  HatP1.exacto_51_1
theorem exacto_51_2 : pairOK_exacto t51 t2 = true :=
  HatP1.exacto_51_2
theorem exacto_51_3 : pairOK_exacto t51 t3 = true :=
  HatP1.exacto_51_3
theorem exacto_51_4 : pairOK_exacto t51 t4 = true :=
  HatP1.exacto_51_4
theorem exacto_51_5 : pairOK_exacto t51 t5 = true :=
  HatP1.exacto_51_5
theorem exacto_51_6 : pairOK_exacto t51 t6 = true :=
  HatP1.exacto_51_6
theorem exacto_51_7 : pairOK_exacto t51 t7 = true :=
  HatP1.exacto_51_7
theorem exacto_51_8 : pairOK_exacto t51 t8 = true :=
  HatP1.exacto_51_8
theorem exacto_51_9 : pairOK_exacto t51 t9 = true :=
  HatP1.exacto_51_9
theorem exacto_51_10 : pairOK_exacto t51 t10 = true :=
  HatP1.exacto_51_10
theorem exacto_51_11 : pairOK_exacto t51 t11 = true :=
  HatP1.exacto_51_11
theorem exacto_51_12 : pairOK_exacto t51 t12 = true :=
  HatP1.exacto_51_12
theorem exacto_51_13 : pairOK_exacto t51 t13 = true :=
  HatP1.exacto_51_13
theorem exacto_51_14 : pairOK_exacto t51 t14 = true :=
  HatP1.exacto_51_14
theorem exacto_51_15 : pairOK_exacto t51 t15 = true :=
  HatP1.exacto_51_15
theorem exacto_51_16 : pairOK_exacto t51 t16 = true :=
  HatP1.exacto_51_16
theorem exacto_51_17 : pairOK_exacto t51 t17 = true :=
  HatP1.exacto_51_17
theorem exacto_51_18 : pairOK_exacto t51 t18 = true :=
  HatP1.exacto_51_18
theorem exacto_51_19 : pairOK_exacto t51 t19 = true :=
  HatP1.exacto_51_19
theorem exacto_51_20 : pairOK_exacto t51 t20 = true :=
  HatP1.exacto_51_20
theorem exacto_51_21 : pairOK_exacto t51 t21 = true :=
  HatP1.exacto_51_21
theorem exacto_51_22 : pairOK_exacto t51 t22 = true :=
  HatP1.exacto_51_22
theorem exacto_51_23 : pairOK_exacto t51 t23 = true :=
  HatP1.exacto_51_23
theorem exacto_51_24 : pairOK_exacto t51 t24 = true :=
  HatP1.exacto_51_24
theorem exacto_51_25 : pairOK_exacto t51 t25 = true :=
  HatP1.exacto_51_25
theorem exacto_51_26 : pairOK_exacto t51 t26 = true :=
  HatP1.exacto_51_26
theorem exacto_51_27 : pairOK_exacto t51 t27 = true :=
  HatP1.exacto_51_27
theorem exacto_51_28 : pairOK_exacto t51 t28 = true :=
  HatP1.exacto_51_28
theorem exacto_51_29 : pairOK_exacto t51 t29 = true :=
  HatP1.exacto_51_29
theorem exacto_51_30 : pairOK_exacto t51 t30 = true :=
  HatP1.exacto_51_30
theorem exacto_51_31 : pairOK_exacto t51 t31 = true :=
  HatP1.exacto_51_31
theorem exacto_51_32 : pairOK_exacto t51 t32 = true :=
  HatP1.exacto_51_32
theorem exacto_51_33 : pairOK_exacto t51 t33 = true :=
  HatP1.exacto_51_33
theorem exacto_51_34 : pairOK_exacto t51 t34 = true :=
  HatP1.exacto_51_34
theorem exacto_51_35 : pairOK_exacto t51 t35 = true :=
  HatP1.exacto_51_35
theorem exacto_51_36 : pairOK_exacto t51 t36 = true :=
  HatP1.exacto_51_36
theorem exacto_51_37 : pairOK_exacto t51 t37 = true :=
  HatP1.exacto_51_37
theorem exacto_51_38 : pairOK_exacto t51 t38 = true :=
  HatP1.exacto_51_38
theorem exacto_51_39 : pairOK_exacto t51 t39 = true :=
  HatP1.exacto_51_39
theorem exacto_51_40 : pairOK_exacto t51 t40 = true :=
  HatP1.exacto_51_40
theorem exacto_51_41 : pairOK_exacto t51 t41 = true :=
  HatP1.exacto_51_41
theorem exacto_51_42 : pairOK_exacto t51 t42 = true :=
  HatP1.exacto_51_42
theorem exacto_51_43 : pairOK_exacto t51 t43 = true :=
  HatP1.exacto_51_43
theorem exacto_51_44 : pairOK_exacto t51 t44 = true :=
  HatP1.exacto_51_44
theorem exacto_51_45 : pairOK_exacto t51 t45 = true :=
  HatP1.exacto_51_45
theorem exacto_51_46 : pairOK_exacto t51 t46 = true :=
  HatP1.exacto_51_46
theorem exacto_51_47 : pairOK_exacto t51 t47 = true :=
  HatP1.exacto_51_47
theorem exacto_51_48 : pairOK_exacto t51 t48 = true :=
  HatP1.exacto_51_48
theorem exacto_51_49 : pairOK_exacto t51 t49 = true :=
  HatP1.exacto_51_49
theorem exacto_51_50 : pairOK_exacto t51 t50 = true :=
  HatP1.exacto_51_50
theorem exacto_51_52 : pairOK_exacto t51 t52 = true :=
  HatP1.exacto_51_52
theorem exacto_51_53 : pairOK_exacto t51 t53 = true :=
  HatP1.exacto_51_53
theorem exacto_51_54 : pairOK_exacto t51 t54 = true :=
  HatP1.exacto_51_54
theorem exacto_51_55 : pairOK_exacto t51 t55 = true :=
  HatP1.exacto_51_55
theorem exacto_51_56 : pairOK_exacto t51 t56 = true :=
  HatP1.exacto_51_56
theorem exacto_51_58 : pairOK_exacto t51 t58 = true :=
  HatP1.exacto_51_58
theorem exacto_51_59 : pairOK_exacto t51 t59 = true :=
  HatP1.exacto_51_59
theorem exacto_51_60 : pairOK_exacto t51 t60 = true :=
  HatP1.exacto_51_60
theorem exacto_51_61 : pairOK_exacto t51 t61 = true :=
  HatP1.exacto_51_61
theorem exacto_51_62 : pairOK_exacto t51 t62 = true :=
  HatP1.exacto_51_62
theorem exacto_51_63 : pairOK_exacto t51 t63 = true :=
  HatP1.exacto_51_63
theorem exacto_51_64 : pairOK_exacto t51 t64 = true :=
  HatP1.exacto_51_64
theorem exacto_51_65 : pairOK_exacto t51 t65 = true :=
  HatP1.exacto_51_65
theorem exacto_51_66 : pairOK_exacto t51 t66 = true :=
  HatP1.exacto_51_66
theorem exacto_51_67 : pairOK_exacto t51 t67 = true :=
  HatP1.exacto_51_67
theorem exacto_51_68 : pairOK_exacto t51 t68 = true :=
  HatP1.exacto_51_68
theorem exacto_51_69 : pairOK_exacto t51 t69 = true :=
  HatP1.exacto_51_69
theorem exacto_51_70 : pairOK_exacto t51 t70 = true :=
  HatP1.exacto_51_70
theorem exacto_51_71 : pairOK_exacto t51 t71 = true :=
  HatP1.exacto_51_71
theorem exacto_51_72 : pairOK_exacto t51 t72 = true :=
  HatP1.exacto_51_72
theorem exacto_51_73 : pairOK_exacto t51 t73 = true :=
  HatP1.exacto_51_73
theorem exacto_51_74 : pairOK_exacto t51 t74 = true :=
  HatP1.exacto_51_74
theorem exacto_51_75 : pairOK_exacto t51 t75 = true :=
  HatP1.exacto_51_75
theorem exacto_51_76 : pairOK_exacto t51 t76 = true :=
  HatP1.exacto_51_76
theorem exacto_52_0 : pairOK_exacto t52 t0 = true :=
  HatP1.exacto_52_0
theorem exacto_52_1 : pairOK_exacto t52 t1 = true :=
  HatP1.exacto_52_1
theorem exacto_52_2 : pairOK_exacto t52 t2 = true :=
  HatP1.exacto_52_2
theorem exacto_52_3 : pairOK_exacto t52 t3 = true :=
  HatP1.exacto_52_3
theorem exacto_52_4 : pairOK_exacto t52 t4 = true :=
  HatP1.exacto_52_4
theorem exacto_52_5 : pairOK_exacto t52 t5 = true :=
  HatP1.exacto_52_5
theorem exacto_52_6 : pairOK_exacto t52 t6 = true :=
  HatP1.exacto_52_6
theorem exacto_52_7 : pairOK_exacto t52 t7 = true :=
  HatP1.exacto_52_7
theorem exacto_52_8 : pairOK_exacto t52 t8 = true :=
  HatP1.exacto_52_8
theorem exacto_52_9 : pairOK_exacto t52 t9 = true :=
  HatP1.exacto_52_9
theorem exacto_52_10 : pairOK_exacto t52 t10 = true :=
  HatP1.exacto_52_10
theorem exacto_52_11 : pairOK_exacto t52 t11 = true :=
  HatP1.exacto_52_11
theorem exacto_52_12 : pairOK_exacto t52 t12 = true :=
  HatP1.exacto_52_12
theorem exacto_52_13 : pairOK_exacto t52 t13 = true :=
  HatP1.exacto_52_13
theorem exacto_52_14 : pairOK_exacto t52 t14 = true :=
  HatP1.exacto_52_14
theorem exacto_52_15 : pairOK_exacto t52 t15 = true :=
  HatP1.exacto_52_15
theorem exacto_52_16 : pairOK_exacto t52 t16 = true :=
  HatP1.exacto_52_16
theorem exacto_52_17 : pairOK_exacto t52 t17 = true :=
  HatP1.exacto_52_17
theorem exacto_52_18 : pairOK_exacto t52 t18 = true :=
  HatP1.exacto_52_18
theorem exacto_52_19 : pairOK_exacto t52 t19 = true :=
  HatP1.exacto_52_19
theorem exacto_52_20 : pairOK_exacto t52 t20 = true :=
  HatP1.exacto_52_20
theorem exacto_52_21 : pairOK_exacto t52 t21 = true :=
  HatP1.exacto_52_21
theorem exacto_52_22 : pairOK_exacto t52 t22 = true :=
  HatP1.exacto_52_22
theorem exacto_52_23 : pairOK_exacto t52 t23 = true :=
  HatP1.exacto_52_23
theorem exacto_52_24 : pairOK_exacto t52 t24 = true :=
  HatP1.exacto_52_24
theorem exacto_52_25 : pairOK_exacto t52 t25 = true :=
  HatP1.exacto_52_25
theorem exacto_52_26 : pairOK_exacto t52 t26 = true :=
  HatP1.exacto_52_26
theorem exacto_52_27 : pairOK_exacto t52 t27 = true :=
  HatP1.exacto_52_27
theorem exacto_52_28 : pairOK_exacto t52 t28 = true :=
  HatP1.exacto_52_28
theorem exacto_52_29 : pairOK_exacto t52 t29 = true :=
  HatP1.exacto_52_29
theorem exacto_52_30 : pairOK_exacto t52 t30 = true :=
  HatP1.exacto_52_30
theorem exacto_52_31 : pairOK_exacto t52 t31 = true :=
  HatP1.exacto_52_31
theorem exacto_52_32 : pairOK_exacto t52 t32 = true :=
  HatP1.exacto_52_32
theorem exacto_52_33 : pairOK_exacto t52 t33 = true :=
  HatP1.exacto_52_33
theorem exacto_52_34 : pairOK_exacto t52 t34 = true :=
  HatP1.exacto_52_34
theorem exacto_52_35 : pairOK_exacto t52 t35 = true :=
  HatP1.exacto_52_35
theorem exacto_52_36 : pairOK_exacto t52 t36 = true :=
  HatP1.exacto_52_36
theorem exacto_52_37 : pairOK_exacto t52 t37 = true :=
  HatP1.exacto_52_37
theorem exacto_52_38 : pairOK_exacto t52 t38 = true :=
  HatP1.exacto_52_38
theorem exacto_52_39 : pairOK_exacto t52 t39 = true :=
  HatP1.exacto_52_39
theorem exacto_52_40 : pairOK_exacto t52 t40 = true :=
  HatP1.exacto_52_40
theorem exacto_52_41 : pairOK_exacto t52 t41 = true :=
  HatP1.exacto_52_41
theorem exacto_52_42 : pairOK_exacto t52 t42 = true :=
  HatP1.exacto_52_42
theorem exacto_52_43 : pairOK_exacto t52 t43 = true :=
  HatP1.exacto_52_43
theorem exacto_52_44 : pairOK_exacto t52 t44 = true :=
  HatP1.exacto_52_44
theorem exacto_52_45 : pairOK_exacto t52 t45 = true :=
  HatP1.exacto_52_45
theorem exacto_52_46 : pairOK_exacto t52 t46 = true :=
  HatP1.exacto_52_46
theorem exacto_52_47 : pairOK_exacto t52 t47 = true :=
  HatP1.exacto_52_47
theorem exacto_52_48 : pairOK_exacto t52 t48 = true :=
  HatP1.exacto_52_48
theorem exacto_52_49 : pairOK_exacto t52 t49 = true :=
  HatP1.exacto_52_49
theorem exacto_52_50 : pairOK_exacto t52 t50 = true :=
  HatP1.exacto_52_50
theorem exacto_52_51 : pairOK_exacto t52 t51 = true :=
  HatP1.exacto_52_51
theorem exacto_52_53 : pairOK_exacto t52 t53 = true :=
  HatP1.exacto_52_53
theorem exacto_52_54 : pairOK_exacto t52 t54 = true :=
  HatP1.exacto_52_54
theorem exacto_52_55 : pairOK_exacto t52 t55 = true :=
  HatP1.exacto_52_55
theorem exacto_52_56 : pairOK_exacto t52 t56 = true :=
  HatP1.exacto_52_56
theorem exacto_52_58 : pairOK_exacto t52 t58 = true :=
  HatP1.exacto_52_58
theorem exacto_52_59 : pairOK_exacto t52 t59 = true :=
  HatP1.exacto_52_59
theorem exacto_52_60 : pairOK_exacto t52 t60 = true :=
  HatP1.exacto_52_60
theorem exacto_52_61 : pairOK_exacto t52 t61 = true :=
  HatP1.exacto_52_61
theorem exacto_52_62 : pairOK_exacto t52 t62 = true :=
  HatP1.exacto_52_62
theorem exacto_52_63 : pairOK_exacto t52 t63 = true :=
  HatP1.exacto_52_63
theorem exacto_52_64 : pairOK_exacto t52 t64 = true :=
  HatP1.exacto_52_64
theorem exacto_52_65 : pairOK_exacto t52 t65 = true :=
  HatP1.exacto_52_65
theorem exacto_52_66 : pairOK_exacto t52 t66 = true :=
  HatP1.exacto_52_66
theorem exacto_52_67 : pairOK_exacto t52 t67 = true :=
  HatP1.exacto_52_67
theorem exacto_52_68 : pairOK_exacto t52 t68 = true :=
  HatP1.exacto_52_68
theorem exacto_52_69 : pairOK_exacto t52 t69 = true :=
  HatP1.exacto_52_69
theorem exacto_52_70 : pairOK_exacto t52 t70 = true :=
  HatP1.exacto_52_70
theorem exacto_52_71 : pairOK_exacto t52 t71 = true :=
  HatP1.exacto_52_71
theorem exacto_52_72 : pairOK_exacto t52 t72 = true :=
  HatP1.exacto_52_72
theorem exacto_52_73 : pairOK_exacto t52 t73 = true :=
  HatP1.exacto_52_73
theorem exacto_52_74 : pairOK_exacto t52 t74 = true :=
  HatP1.exacto_52_74
theorem exacto_52_75 : pairOK_exacto t52 t75 = true :=
  HatP1.exacto_52_75
theorem exacto_52_76 : pairOK_exacto t52 t76 = true :=
  HatP1.exacto_52_76
theorem exacto_53_0 : pairOK_exacto t53 t0 = true :=
  HatP1.exacto_53_0
theorem exacto_53_1 : pairOK_exacto t53 t1 = true :=
  HatP1.exacto_53_1
theorem exacto_53_2 : pairOK_exacto t53 t2 = true :=
  HatP1.exacto_53_2
theorem exacto_53_3 : pairOK_exacto t53 t3 = true :=
  HatP1.exacto_53_3
theorem exacto_53_4 : pairOK_exacto t53 t4 = true :=
  HatP1.exacto_53_4
theorem exacto_53_5 : pairOK_exacto t53 t5 = true :=
  HatP1.exacto_53_5
theorem exacto_53_6 : pairOK_exacto t53 t6 = true :=
  HatP1.exacto_53_6
theorem exacto_53_7 : pairOK_exacto t53 t7 = true :=
  HatP1.exacto_53_7
theorem exacto_53_8 : pairOK_exacto t53 t8 = true :=
  HatP1.exacto_53_8
theorem exacto_53_9 : pairOK_exacto t53 t9 = true :=
  HatP1.exacto_53_9
theorem exacto_53_10 : pairOK_exacto t53 t10 = true :=
  HatP1.exacto_53_10
theorem exacto_53_11 : pairOK_exacto t53 t11 = true :=
  HatP1.exacto_53_11
theorem exacto_53_12 : pairOK_exacto t53 t12 = true :=
  HatP1.exacto_53_12
theorem exacto_53_13 : pairOK_exacto t53 t13 = true :=
  HatP1.exacto_53_13
theorem exacto_53_14 : pairOK_exacto t53 t14 = true :=
  HatP1.exacto_53_14
theorem exacto_53_15 : pairOK_exacto t53 t15 = true :=
  HatP1.exacto_53_15
theorem exacto_53_16 : pairOK_exacto t53 t16 = true :=
  HatP1.exacto_53_16
theorem exacto_53_17 : pairOK_exacto t53 t17 = true :=
  HatP1.exacto_53_17
theorem exacto_53_18 : pairOK_exacto t53 t18 = true :=
  HatP1.exacto_53_18
theorem exacto_53_19 : pairOK_exacto t53 t19 = true :=
  HatP1.exacto_53_19
theorem exacto_53_20 : pairOK_exacto t53 t20 = true :=
  HatP1.exacto_53_20
theorem exacto_53_21 : pairOK_exacto t53 t21 = true :=
  HatP1.exacto_53_21
theorem exacto_53_22 : pairOK_exacto t53 t22 = true :=
  HatP1.exacto_53_22
theorem exacto_53_23 : pairOK_exacto t53 t23 = true :=
  HatP1.exacto_53_23
theorem exacto_53_24 : pairOK_exacto t53 t24 = true :=
  HatP1.exacto_53_24
theorem exacto_53_25 : pairOK_exacto t53 t25 = true :=
  HatP1.exacto_53_25
theorem exacto_53_26 : pairOK_exacto t53 t26 = true :=
  HatP1.exacto_53_26
theorem exacto_53_27 : pairOK_exacto t53 t27 = true :=
  HatP1.exacto_53_27
theorem exacto_53_28 : pairOK_exacto t53 t28 = true :=
  HatP1.exacto_53_28
theorem exacto_53_29 : pairOK_exacto t53 t29 = true :=
  HatP1.exacto_53_29
theorem exacto_53_30 : pairOK_exacto t53 t30 = true :=
  HatP1.exacto_53_30
theorem exacto_53_31 : pairOK_exacto t53 t31 = true :=
  HatP1.exacto_53_31
theorem exacto_53_32 : pairOK_exacto t53 t32 = true :=
  HatP1.exacto_53_32
theorem exacto_53_33 : pairOK_exacto t53 t33 = true :=
  HatP1.exacto_53_33
theorem exacto_53_34 : pairOK_exacto t53 t34 = true :=
  HatP1.exacto_53_34
theorem exacto_53_35 : pairOK_exacto t53 t35 = true :=
  HatP1.exacto_53_35
theorem exacto_53_36 : pairOK_exacto t53 t36 = true :=
  HatP1.exacto_53_36
theorem exacto_53_37 : pairOK_exacto t53 t37 = true :=
  HatP1.exacto_53_37
theorem exacto_53_38 : pairOK_exacto t53 t38 = true :=
  HatP1.exacto_53_38
theorem exacto_53_39 : pairOK_exacto t53 t39 = true :=
  HatP1.exacto_53_39
theorem exacto_53_40 : pairOK_exacto t53 t40 = true :=
  HatP1.exacto_53_40
theorem exacto_53_41 : pairOK_exacto t53 t41 = true :=
  HatP1.exacto_53_41
theorem exacto_53_42 : pairOK_exacto t53 t42 = true :=
  HatP1.exacto_53_42
theorem exacto_53_43 : pairOK_exacto t53 t43 = true :=
  HatP1.exacto_53_43
theorem exacto_53_44 : pairOK_exacto t53 t44 = true :=
  HatP1.exacto_53_44
theorem exacto_53_45 : pairOK_exacto t53 t45 = true :=
  HatP1.exacto_53_45
theorem exacto_53_46 : pairOK_exacto t53 t46 = true :=
  HatP1.exacto_53_46
theorem exacto_53_47 : pairOK_exacto t53 t47 = true :=
  HatP1.exacto_53_47
theorem exacto_53_48 : pairOK_exacto t53 t48 = true :=
  HatP1.exacto_53_48
theorem exacto_53_49 : pairOK_exacto t53 t49 = true :=
  HatP1.exacto_53_49
theorem exacto_53_50 : pairOK_exacto t53 t50 = true :=
  HatP1.exacto_53_50
theorem exacto_53_51 : pairOK_exacto t53 t51 = true :=
  HatP1.exacto_53_51
theorem exacto_53_52 : pairOK_exacto t53 t52 = true :=
  HatP1.exacto_53_52
theorem exacto_53_54 : pairOK_exacto t53 t54 = true :=
  HatP1.exacto_53_54
theorem exacto_53_55 : pairOK_exacto t53 t55 = true :=
  HatP1.exacto_53_55
theorem exacto_53_56 : pairOK_exacto t53 t56 = true :=
  HatP1.exacto_53_56
theorem exacto_53_58 : pairOK_exacto t53 t58 = true :=
  HatP1.exacto_53_58
theorem exacto_53_59 : pairOK_exacto t53 t59 = true :=
  HatP1.exacto_53_59
theorem exacto_53_60 : pairOK_exacto t53 t60 = true :=
  HatP1.exacto_53_60
theorem exacto_53_61 : pairOK_exacto t53 t61 = true :=
  HatP1.exacto_53_61
theorem exacto_53_62 : pairOK_exacto t53 t62 = true :=
  HatP1.exacto_53_62
theorem exacto_53_63 : pairOK_exacto t53 t63 = true :=
  HatP1.exacto_53_63
theorem exacto_53_64 : pairOK_exacto t53 t64 = true :=
  HatP1.exacto_53_64
theorem exacto_53_65 : pairOK_exacto t53 t65 = true :=
  HatP1.exacto_53_65
theorem exacto_53_66 : pairOK_exacto t53 t66 = true :=
  HatP1.exacto_53_66
theorem exacto_53_67 : pairOK_exacto t53 t67 = true :=
  HatP1.exacto_53_67
theorem exacto_53_68 : pairOK_exacto t53 t68 = true :=
  HatP1.exacto_53_68
theorem exacto_53_69 : pairOK_exacto t53 t69 = true :=
  HatP1.exacto_53_69
theorem exacto_53_70 : pairOK_exacto t53 t70 = true :=
  HatP1.exacto_53_70
theorem exacto_53_71 : pairOK_exacto t53 t71 = true :=
  HatP1.exacto_53_71
theorem exacto_53_72 : pairOK_exacto t53 t72 = true :=
  HatP1.exacto_53_72
theorem exacto_53_73 : pairOK_exacto t53 t73 = true :=
  HatP1.exacto_53_73
theorem exacto_53_74 : pairOK_exacto t53 t74 = true :=
  HatP1.exacto_53_74
theorem exacto_53_75 : pairOK_exacto t53 t75 = true :=
  HatP1.exacto_53_75
theorem exacto_53_76 : pairOK_exacto t53 t76 = true :=
  HatP1.exacto_53_76
theorem exacto_54_0 : pairOK_exacto t54 t0 = true :=
  HatP1.exacto_54_0
theorem exacto_54_1 : pairOK_exacto t54 t1 = true :=
  HatP1.exacto_54_1
theorem exacto_54_2 : pairOK_exacto t54 t2 = true :=
  HatP1.exacto_54_2
theorem exacto_54_3 : pairOK_exacto t54 t3 = true :=
  HatP1.exacto_54_3
theorem exacto_54_4 : pairOK_exacto t54 t4 = true :=
  HatP1.exacto_54_4
theorem exacto_54_5 : pairOK_exacto t54 t5 = true :=
  HatP1.exacto_54_5
theorem exacto_54_6 : pairOK_exacto t54 t6 = true :=
  HatP1.exacto_54_6
theorem exacto_54_7 : pairOK_exacto t54 t7 = true :=
  HatP1.exacto_54_7
theorem exacto_54_8 : pairOK_exacto t54 t8 = true :=
  HatP1.exacto_54_8
theorem exacto_54_9 : pairOK_exacto t54 t9 = true :=
  HatP1.exacto_54_9
theorem exacto_54_10 : pairOK_exacto t54 t10 = true :=
  HatP1.exacto_54_10
theorem exacto_54_11 : pairOK_exacto t54 t11 = true :=
  HatP1.exacto_54_11
theorem exacto_54_12 : pairOK_exacto t54 t12 = true :=
  HatP1.exacto_54_12
theorem exacto_54_13 : pairOK_exacto t54 t13 = true :=
  HatP1.exacto_54_13
theorem exacto_54_14 : pairOK_exacto t54 t14 = true :=
  HatP1.exacto_54_14
theorem exacto_54_15 : pairOK_exacto t54 t15 = true :=
  HatP1.exacto_54_15
theorem exacto_54_16 : pairOK_exacto t54 t16 = true :=
  HatP1.exacto_54_16
theorem exacto_54_17 : pairOK_exacto t54 t17 = true :=
  HatP1.exacto_54_17
theorem exacto_54_18 : pairOK_exacto t54 t18 = true :=
  HatP1.exacto_54_18
theorem exacto_54_19 : pairOK_exacto t54 t19 = true :=
  HatP1.exacto_54_19
theorem exacto_54_20 : pairOK_exacto t54 t20 = true :=
  HatP1.exacto_54_20
theorem exacto_54_21 : pairOK_exacto t54 t21 = true :=
  HatP1.exacto_54_21
theorem exacto_54_22 : pairOK_exacto t54 t22 = true :=
  HatP1.exacto_54_22
theorem exacto_54_23 : pairOK_exacto t54 t23 = true :=
  HatP1.exacto_54_23
theorem exacto_54_24 : pairOK_exacto t54 t24 = true :=
  HatP1.exacto_54_24
theorem exacto_54_25 : pairOK_exacto t54 t25 = true :=
  HatP1.exacto_54_25
theorem exacto_54_26 : pairOK_exacto t54 t26 = true :=
  HatP1.exacto_54_26
theorem exacto_54_27 : pairOK_exacto t54 t27 = true :=
  HatP1.exacto_54_27
theorem exacto_54_28 : pairOK_exacto t54 t28 = true :=
  HatP1.exacto_54_28
theorem exacto_54_29 : pairOK_exacto t54 t29 = true :=
  HatP1.exacto_54_29
theorem exacto_54_30 : pairOK_exacto t54 t30 = true :=
  HatP1.exacto_54_30
theorem exacto_54_31 : pairOK_exacto t54 t31 = true :=
  HatP1.exacto_54_31
theorem exacto_54_32 : pairOK_exacto t54 t32 = true :=
  HatP1.exacto_54_32
theorem exacto_54_33 : pairOK_exacto t54 t33 = true :=
  HatP1.exacto_54_33
theorem exacto_54_34 : pairOK_exacto t54 t34 = true :=
  HatP1.exacto_54_34
theorem exacto_54_35 : pairOK_exacto t54 t35 = true :=
  HatP1.exacto_54_35
theorem exacto_54_36 : pairOK_exacto t54 t36 = true :=
  HatP1.exacto_54_36
theorem exacto_54_37 : pairOK_exacto t54 t37 = true :=
  HatP1.exacto_54_37
theorem exacto_54_38 : pairOK_exacto t54 t38 = true :=
  HatP1.exacto_54_38
theorem exacto_54_39 : pairOK_exacto t54 t39 = true :=
  HatP1.exacto_54_39
theorem exacto_54_40 : pairOK_exacto t54 t40 = true :=
  HatP1.exacto_54_40
theorem exacto_54_41 : pairOK_exacto t54 t41 = true :=
  HatP1.exacto_54_41
theorem exacto_54_42 : pairOK_exacto t54 t42 = true :=
  HatP1.exacto_54_42
theorem exacto_54_43 : pairOK_exacto t54 t43 = true :=
  HatP1.exacto_54_43
theorem exacto_54_44 : pairOK_exacto t54 t44 = true :=
  HatP1.exacto_54_44
theorem exacto_54_45 : pairOK_exacto t54 t45 = true :=
  HatP1.exacto_54_45
theorem exacto_54_46 : pairOK_exacto t54 t46 = true :=
  HatP1.exacto_54_46
theorem exacto_54_47 : pairOK_exacto t54 t47 = true :=
  HatP1.exacto_54_47
theorem exacto_54_48 : pairOK_exacto t54 t48 = true :=
  HatP1.exacto_54_48
theorem exacto_54_49 : pairOK_exacto t54 t49 = true :=
  HatP1.exacto_54_49
theorem exacto_54_50 : pairOK_exacto t54 t50 = true :=
  HatP1.exacto_54_50
theorem exacto_54_51 : pairOK_exacto t54 t51 = true :=
  HatP1.exacto_54_51
theorem exacto_54_52 : pairOK_exacto t54 t52 = true :=
  HatP1.exacto_54_52
theorem exacto_54_53 : pairOK_exacto t54 t53 = true :=
  HatP1.exacto_54_53
theorem exacto_54_55 : pairOK_exacto t54 t55 = true :=
  HatP1.exacto_54_55
theorem exacto_54_56 : pairOK_exacto t54 t56 = true :=
  HatP1.exacto_54_56
theorem exacto_54_58 : pairOK_exacto t54 t58 = true :=
  HatP1.exacto_54_58
theorem exacto_54_59 : pairOK_exacto t54 t59 = true :=
  HatP1.exacto_54_59
theorem exacto_54_60 : pairOK_exacto t54 t60 = true :=
  HatP1.exacto_54_60
theorem exacto_54_61 : pairOK_exacto t54 t61 = true :=
  HatP1.exacto_54_61
theorem exacto_54_62 : pairOK_exacto t54 t62 = true :=
  HatP1.exacto_54_62
theorem exacto_54_63 : pairOK_exacto t54 t63 = true :=
  HatP1.exacto_54_63
theorem exacto_54_64 : pairOK_exacto t54 t64 = true :=
  HatP1.exacto_54_64
theorem exacto_54_65 : pairOK_exacto t54 t65 = true :=
  HatP1.exacto_54_65
theorem exacto_54_66 : pairOK_exacto t54 t66 = true :=
  HatP1.exacto_54_66
theorem exacto_54_67 : pairOK_exacto t54 t67 = true :=
  HatP1.exacto_54_67
theorem exacto_54_68 : pairOK_exacto t54 t68 = true :=
  HatP1.exacto_54_68
theorem exacto_54_69 : pairOK_exacto t54 t69 = true :=
  HatP1.exacto_54_69
theorem exacto_54_70 : pairOK_exacto t54 t70 = true :=
  HatP1.exacto_54_70
theorem exacto_54_71 : pairOK_exacto t54 t71 = true :=
  HatP1.exacto_54_71
theorem exacto_54_72 : pairOK_exacto t54 t72 = true :=
  HatP1.exacto_54_72
theorem exacto_54_73 : pairOK_exacto t54 t73 = true :=
  HatP1.exacto_54_73
theorem exacto_54_74 : pairOK_exacto t54 t74 = true :=
  HatP1.exacto_54_74
theorem exacto_54_75 : pairOK_exacto t54 t75 = true :=
  HatP1.exacto_54_75
theorem exacto_54_76 : pairOK_exacto t54 t76 = true :=
  HatP1.exacto_54_76
theorem exacto_55_0 : pairOK_exacto t55 t0 = true :=
  HatP1.exacto_55_0
theorem exacto_55_1 : pairOK_exacto t55 t1 = true :=
  HatP1.exacto_55_1
theorem exacto_55_2 : pairOK_exacto t55 t2 = true :=
  HatP1.exacto_55_2
theorem exacto_55_3 : pairOK_exacto t55 t3 = true :=
  HatP1.exacto_55_3
theorem exacto_55_4 : pairOK_exacto t55 t4 = true :=
  HatP1.exacto_55_4
theorem exacto_55_5 : pairOK_exacto t55 t5 = true :=
  HatP1.exacto_55_5
theorem exacto_55_6 : pairOK_exacto t55 t6 = true :=
  HatP1.exacto_55_6
theorem exacto_55_7 : pairOK_exacto t55 t7 = true :=
  HatP1.exacto_55_7
theorem exacto_55_8 : pairOK_exacto t55 t8 = true :=
  HatP1.exacto_55_8
theorem exacto_55_9 : pairOK_exacto t55 t9 = true :=
  HatP1.exacto_55_9
theorem exacto_55_10 : pairOK_exacto t55 t10 = true :=
  HatP1.exacto_55_10
theorem exacto_55_11 : pairOK_exacto t55 t11 = true :=
  HatP1.exacto_55_11
theorem exacto_55_12 : pairOK_exacto t55 t12 = true :=
  HatP1.exacto_55_12
theorem exacto_55_13 : pairOK_exacto t55 t13 = true :=
  HatP1.exacto_55_13
theorem exacto_55_14 : pairOK_exacto t55 t14 = true :=
  HatP1.exacto_55_14
theorem exacto_55_15 : pairOK_exacto t55 t15 = true :=
  HatP1.exacto_55_15
theorem exacto_55_16 : pairOK_exacto t55 t16 = true :=
  HatP1.exacto_55_16
theorem exacto_55_17 : pairOK_exacto t55 t17 = true :=
  HatP1.exacto_55_17
theorem exacto_55_18 : pairOK_exacto t55 t18 = true :=
  HatP1.exacto_55_18
theorem exacto_55_19 : pairOK_exacto t55 t19 = true :=
  HatP1.exacto_55_19
theorem exacto_55_20 : pairOK_exacto t55 t20 = true :=
  HatP1.exacto_55_20
theorem exacto_55_21 : pairOK_exacto t55 t21 = true :=
  HatP1.exacto_55_21
theorem exacto_55_22 : pairOK_exacto t55 t22 = true :=
  HatP1.exacto_55_22
theorem exacto_55_23 : pairOK_exacto t55 t23 = true :=
  HatP1.exacto_55_23
theorem exacto_55_24 : pairOK_exacto t55 t24 = true :=
  HatP1.exacto_55_24
theorem exacto_55_25 : pairOK_exacto t55 t25 = true :=
  HatP1.exacto_55_25
theorem exacto_55_26 : pairOK_exacto t55 t26 = true :=
  HatP1.exacto_55_26
theorem exacto_55_27 : pairOK_exacto t55 t27 = true :=
  HatP1.exacto_55_27
theorem exacto_55_28 : pairOK_exacto t55 t28 = true :=
  HatP1.exacto_55_28
theorem exacto_55_29 : pairOK_exacto t55 t29 = true :=
  HatP1.exacto_55_29
theorem exacto_55_30 : pairOK_exacto t55 t30 = true :=
  HatP1.exacto_55_30
theorem exacto_55_31 : pairOK_exacto t55 t31 = true :=
  HatP1.exacto_55_31
theorem exacto_55_32 : pairOK_exacto t55 t32 = true :=
  HatP1.exacto_55_32
theorem exacto_55_33 : pairOK_exacto t55 t33 = true :=
  HatP1.exacto_55_33
theorem exacto_55_34 : pairOK_exacto t55 t34 = true :=
  HatP1.exacto_55_34
theorem exacto_55_35 : pairOK_exacto t55 t35 = true :=
  HatP1.exacto_55_35
theorem exacto_55_36 : pairOK_exacto t55 t36 = true :=
  HatP1.exacto_55_36
theorem exacto_55_37 : pairOK_exacto t55 t37 = true :=
  HatP1.exacto_55_37
theorem exacto_55_38 : pairOK_exacto t55 t38 = true :=
  HatP1.exacto_55_38
theorem exacto_55_39 : pairOK_exacto t55 t39 = true :=
  HatP1.exacto_55_39
theorem exacto_55_40 : pairOK_exacto t55 t40 = true :=
  HatP1.exacto_55_40
theorem exacto_55_41 : pairOK_exacto t55 t41 = true :=
  HatP1.exacto_55_41
theorem exacto_55_42 : pairOK_exacto t55 t42 = true :=
  HatP1.exacto_55_42
theorem exacto_55_43 : pairOK_exacto t55 t43 = true :=
  HatP1.exacto_55_43
theorem exacto_55_44 : pairOK_exacto t55 t44 = true :=
  HatP1.exacto_55_44
theorem exacto_55_45 : pairOK_exacto t55 t45 = true :=
  HatP1.exacto_55_45
theorem exacto_55_46 : pairOK_exacto t55 t46 = true :=
  HatP1.exacto_55_46
theorem exacto_55_47 : pairOK_exacto t55 t47 = true :=
  HatP1.exacto_55_47
theorem exacto_55_48 : pairOK_exacto t55 t48 = true :=
  HatP1.exacto_55_48
theorem exacto_55_49 : pairOK_exacto t55 t49 = true :=
  HatP1.exacto_55_49
theorem exacto_55_50 : pairOK_exacto t55 t50 = true :=
  HatP1.exacto_55_50
theorem exacto_55_51 : pairOK_exacto t55 t51 = true :=
  HatP1.exacto_55_51
theorem exacto_55_52 : pairOK_exacto t55 t52 = true :=
  HatP1.exacto_55_52
theorem exacto_55_53 : pairOK_exacto t55 t53 = true :=
  HatP1.exacto_55_53
theorem exacto_55_54 : pairOK_exacto t55 t54 = true :=
  HatP1.exacto_55_54
theorem exacto_55_56 : pairOK_exacto t55 t56 = true :=
  HatP1.exacto_55_56
theorem exacto_55_58 : pairOK_exacto t55 t58 = true :=
  HatP1.exacto_55_58
theorem exacto_55_59 : pairOK_exacto t55 t59 = true :=
  HatP1.exacto_55_59
theorem exacto_55_60 : pairOK_exacto t55 t60 = true :=
  HatP1.exacto_55_60
theorem exacto_55_61 : pairOK_exacto t55 t61 = true :=
  HatP1.exacto_55_61
theorem exacto_55_62 : pairOK_exacto t55 t62 = true :=
  HatP1.exacto_55_62
theorem exacto_55_63 : pairOK_exacto t55 t63 = true :=
  HatP1.exacto_55_63
theorem exacto_55_64 : pairOK_exacto t55 t64 = true :=
  HatP1.exacto_55_64
theorem exacto_55_65 : pairOK_exacto t55 t65 = true :=
  HatP1.exacto_55_65
theorem exacto_55_66 : pairOK_exacto t55 t66 = true :=
  HatP1.exacto_55_66
theorem exacto_55_67 : pairOK_exacto t55 t67 = true :=
  HatP1.exacto_55_67
theorem exacto_55_68 : pairOK_exacto t55 t68 = true :=
  HatP1.exacto_55_68
theorem exacto_55_69 : pairOK_exacto t55 t69 = true :=
  HatP1.exacto_55_69
theorem exacto_55_70 : pairOK_exacto t55 t70 = true :=
  HatP1.exacto_55_70
theorem exacto_55_71 : pairOK_exacto t55 t71 = true :=
  HatP1.exacto_55_71
theorem exacto_55_72 : pairOK_exacto t55 t72 = true :=
  HatP1.exacto_55_72
theorem exacto_55_73 : pairOK_exacto t55 t73 = true :=
  HatP1.exacto_55_73
theorem exacto_55_74 : pairOK_exacto t55 t74 = true :=
  HatP1.exacto_55_74
theorem exacto_55_75 : pairOK_exacto t55 t75 = true :=
  HatP1.exacto_55_75
theorem exacto_55_76 : pairOK_exacto t55 t76 = true :=
  HatP1.exacto_55_76
theorem exacto_56_0 : pairOK_exacto t56 t0 = true :=
  HatP1.exacto_56_0
theorem exacto_56_1 : pairOK_exacto t56 t1 = true :=
  HatP1.exacto_56_1
theorem exacto_56_2 : pairOK_exacto t56 t2 = true :=
  HatP1.exacto_56_2
theorem exacto_56_3 : pairOK_exacto t56 t3 = true :=
  HatP1.exacto_56_3
theorem exacto_56_4 : pairOK_exacto t56 t4 = true :=
  HatP1.exacto_56_4
theorem exacto_56_5 : pairOK_exacto t56 t5 = true :=
  HatP1.exacto_56_5
theorem exacto_56_6 : pairOK_exacto t56 t6 = true :=
  HatP1.exacto_56_6
theorem exacto_56_7 : pairOK_exacto t56 t7 = true :=
  HatP1.exacto_56_7
theorem exacto_56_8 : pairOK_exacto t56 t8 = true :=
  HatP1.exacto_56_8
theorem exacto_56_9 : pairOK_exacto t56 t9 = true :=
  HatP1.exacto_56_9
theorem exacto_56_10 : pairOK_exacto t56 t10 = true :=
  HatP1.exacto_56_10
theorem exacto_56_11 : pairOK_exacto t56 t11 = true :=
  HatP1.exacto_56_11
theorem exacto_56_12 : pairOK_exacto t56 t12 = true :=
  HatP1.exacto_56_12
theorem exacto_56_13 : pairOK_exacto t56 t13 = true :=
  HatP1.exacto_56_13
theorem exacto_56_14 : pairOK_exacto t56 t14 = true :=
  HatP1.exacto_56_14
theorem exacto_56_15 : pairOK_exacto t56 t15 = true :=
  HatP1.exacto_56_15
theorem exacto_56_16 : pairOK_exacto t56 t16 = true :=
  HatP1.exacto_56_16
theorem exacto_56_17 : pairOK_exacto t56 t17 = true :=
  HatP1.exacto_56_17
theorem exacto_56_18 : pairOK_exacto t56 t18 = true :=
  HatP1.exacto_56_18
theorem exacto_56_19 : pairOK_exacto t56 t19 = true :=
  HatP1.exacto_56_19
theorem exacto_56_20 : pairOK_exacto t56 t20 = true :=
  HatP1.exacto_56_20
theorem exacto_56_21 : pairOK_exacto t56 t21 = true :=
  HatP1.exacto_56_21
theorem exacto_56_22 : pairOK_exacto t56 t22 = true :=
  HatP1.exacto_56_22
theorem exacto_56_23 : pairOK_exacto t56 t23 = true :=
  HatP1.exacto_56_23
theorem exacto_56_24 : pairOK_exacto t56 t24 = true :=
  HatP1.exacto_56_24
theorem exacto_56_25 : pairOK_exacto t56 t25 = true :=
  HatP1.exacto_56_25
theorem exacto_56_26 : pairOK_exacto t56 t26 = true :=
  HatP1.exacto_56_26
theorem exacto_56_27 : pairOK_exacto t56 t27 = true :=
  HatP1.exacto_56_27
theorem exacto_56_28 : pairOK_exacto t56 t28 = true :=
  HatP1.exacto_56_28
theorem exacto_56_29 : pairOK_exacto t56 t29 = true :=
  HatP1.exacto_56_29
theorem exacto_56_30 : pairOK_exacto t56 t30 = true :=
  HatP1.exacto_56_30
theorem exacto_56_31 : pairOK_exacto t56 t31 = true :=
  HatP1.exacto_56_31
theorem exacto_56_32 : pairOK_exacto t56 t32 = true :=
  HatP1.exacto_56_32
theorem exacto_56_33 : pairOK_exacto t56 t33 = true :=
  HatP1.exacto_56_33
theorem exacto_56_34 : pairOK_exacto t56 t34 = true :=
  HatP1.exacto_56_34
theorem exacto_56_35 : pairOK_exacto t56 t35 = true :=
  HatP1.exacto_56_35
theorem exacto_56_36 : pairOK_exacto t56 t36 = true :=
  HatP1.exacto_56_36
theorem exacto_56_37 : pairOK_exacto t56 t37 = true :=
  HatP1.exacto_56_37
theorem exacto_56_38 : pairOK_exacto t56 t38 = true :=
  HatP1.exacto_56_38
theorem exacto_56_39 : pairOK_exacto t56 t39 = true :=
  HatP1.exacto_56_39
theorem exacto_56_40 : pairOK_exacto t56 t40 = true :=
  HatP1.exacto_56_40
theorem exacto_56_41 : pairOK_exacto t56 t41 = true :=
  HatP1.exacto_56_41
theorem exacto_56_42 : pairOK_exacto t56 t42 = true :=
  HatP1.exacto_56_42
theorem exacto_56_43 : pairOK_exacto t56 t43 = true :=
  HatP1.exacto_56_43
theorem exacto_56_44 : pairOK_exacto t56 t44 = true :=
  HatP1.exacto_56_44
theorem exacto_56_45 : pairOK_exacto t56 t45 = true :=
  HatP1.exacto_56_45
theorem exacto_56_46 : pairOK_exacto t56 t46 = true :=
  HatP1.exacto_56_46
theorem exacto_56_47 : pairOK_exacto t56 t47 = true :=
  HatP1.exacto_56_47
theorem exacto_56_48 : pairOK_exacto t56 t48 = true :=
  HatP1.exacto_56_48
theorem exacto_56_49 : pairOK_exacto t56 t49 = true :=
  HatP1.exacto_56_49
theorem exacto_56_50 : pairOK_exacto t56 t50 = true :=
  HatP1.exacto_56_50
theorem exacto_56_51 : pairOK_exacto t56 t51 = true :=
  HatP1.exacto_56_51
theorem exacto_56_52 : pairOK_exacto t56 t52 = true :=
  HatP1.exacto_56_52
theorem exacto_56_53 : pairOK_exacto t56 t53 = true :=
  HatP1.exacto_56_53
theorem exacto_56_54 : pairOK_exacto t56 t54 = true :=
  HatP1.exacto_56_54
theorem exacto_56_55 : pairOK_exacto t56 t55 = true :=
  HatP1.exacto_56_55
theorem exacto_56_58 : pairOK_exacto t56 t58 = true :=
  HatP1.exacto_56_58
theorem exacto_56_59 : pairOK_exacto t56 t59 = true :=
  HatP1.exacto_56_59
theorem exacto_56_60 : pairOK_exacto t56 t60 = true :=
  HatP1.exacto_56_60
theorem exacto_56_61 : pairOK_exacto t56 t61 = true :=
  HatP1.exacto_56_61
theorem exacto_56_62 : pairOK_exacto t56 t62 = true :=
  HatP1.exacto_56_62
theorem exacto_56_63 : pairOK_exacto t56 t63 = true :=
  HatP1.exacto_56_63
theorem exacto_56_64 : pairOK_exacto t56 t64 = true :=
  HatP1.exacto_56_64
theorem exacto_56_65 : pairOK_exacto t56 t65 = true :=
  HatP1.exacto_56_65
theorem exacto_56_66 : pairOK_exacto t56 t66 = true :=
  HatP1.exacto_56_66
theorem exacto_56_67 : pairOK_exacto t56 t67 = true :=
  HatP1.exacto_56_67
theorem exacto_56_68 : pairOK_exacto t56 t68 = true :=
  HatP1.exacto_56_68
theorem exacto_56_69 : pairOK_exacto t56 t69 = true :=
  HatP1.exacto_56_69
theorem exacto_56_70 : pairOK_exacto t56 t70 = true :=
  HatP1.exacto_56_70
theorem exacto_56_71 : pairOK_exacto t56 t71 = true :=
  HatP1.exacto_56_71
theorem exacto_56_72 : pairOK_exacto t56 t72 = true :=
  HatP1.exacto_56_72
theorem exacto_56_73 : pairOK_exacto t56 t73 = true :=
  HatP1.exacto_56_73
theorem exacto_56_74 : pairOK_exacto t56 t74 = true :=
  HatP1.exacto_56_74
theorem exacto_56_75 : pairOK_exacto t56 t75 = true :=
  HatP1.exacto_56_75
theorem exacto_56_76 : pairOK_exacto t56 t76 = true :=
  HatP1.exacto_56_76
theorem exacto_58_0 : pairOK_exacto t58 t0 = true :=
  HatP1.exacto_58_0
theorem exacto_58_1 : pairOK_exacto t58 t1 = true :=
  HatP1.exacto_58_1
theorem exacto_58_2 : pairOK_exacto t58 t2 = true :=
  HatP1.exacto_58_2
theorem exacto_58_3 : pairOK_exacto t58 t3 = true :=
  HatP1.exacto_58_3
theorem exacto_58_4 : pairOK_exacto t58 t4 = true :=
  HatP1.exacto_58_4
theorem exacto_58_5 : pairOK_exacto t58 t5 = true :=
  HatP1.exacto_58_5
theorem exacto_58_6 : pairOK_exacto t58 t6 = true :=
  HatP1.exacto_58_6
theorem exacto_58_7 : pairOK_exacto t58 t7 = true :=
  HatP1.exacto_58_7
theorem exacto_58_8 : pairOK_exacto t58 t8 = true :=
  HatP1.exacto_58_8
theorem exacto_58_9 : pairOK_exacto t58 t9 = true :=
  HatP1.exacto_58_9
theorem exacto_58_10 : pairOK_exacto t58 t10 = true :=
  HatP1.exacto_58_10
theorem exacto_58_11 : pairOK_exacto t58 t11 = true :=
  HatP1.exacto_58_11
theorem exacto_58_12 : pairOK_exacto t58 t12 = true :=
  HatP1.exacto_58_12
theorem exacto_58_13 : pairOK_exacto t58 t13 = true :=
  HatP1.exacto_58_13
theorem exacto_58_14 : pairOK_exacto t58 t14 = true :=
  HatP1.exacto_58_14
theorem exacto_58_15 : pairOK_exacto t58 t15 = true :=
  HatP1.exacto_58_15
theorem exacto_58_16 : pairOK_exacto t58 t16 = true :=
  HatP1.exacto_58_16
theorem exacto_58_17 : pairOK_exacto t58 t17 = true :=
  HatP1.exacto_58_17
theorem exacto_58_18 : pairOK_exacto t58 t18 = true :=
  HatP1.exacto_58_18
theorem exacto_58_19 : pairOK_exacto t58 t19 = true :=
  HatP1.exacto_58_19
theorem exacto_58_20 : pairOK_exacto t58 t20 = true :=
  HatP1.exacto_58_20
theorem exacto_58_21 : pairOK_exacto t58 t21 = true :=
  HatP1.exacto_58_21
theorem exacto_58_22 : pairOK_exacto t58 t22 = true :=
  HatP1.exacto_58_22
theorem exacto_58_23 : pairOK_exacto t58 t23 = true :=
  HatP1.exacto_58_23
theorem exacto_58_24 : pairOK_exacto t58 t24 = true :=
  HatP1.exacto_58_24
theorem exacto_58_25 : pairOK_exacto t58 t25 = true :=
  HatP1.exacto_58_25
theorem exacto_58_26 : pairOK_exacto t58 t26 = true :=
  HatP1.exacto_58_26
theorem exacto_58_27 : pairOK_exacto t58 t27 = true :=
  HatP1.exacto_58_27
theorem exacto_58_28 : pairOK_exacto t58 t28 = true :=
  HatP1.exacto_58_28
theorem exacto_58_29 : pairOK_exacto t58 t29 = true :=
  HatP1.exacto_58_29
theorem exacto_58_30 : pairOK_exacto t58 t30 = true :=
  HatP1.exacto_58_30
theorem exacto_58_31 : pairOK_exacto t58 t31 = true :=
  HatP1.exacto_58_31
theorem exacto_58_32 : pairOK_exacto t58 t32 = true :=
  HatP1.exacto_58_32
theorem exacto_58_33 : pairOK_exacto t58 t33 = true :=
  HatP1.exacto_58_33
theorem exacto_58_34 : pairOK_exacto t58 t34 = true :=
  HatP1.exacto_58_34
theorem exacto_58_35 : pairOK_exacto t58 t35 = true :=
  HatP1.exacto_58_35
theorem exacto_58_36 : pairOK_exacto t58 t36 = true :=
  HatP1.exacto_58_36
theorem exacto_58_37 : pairOK_exacto t58 t37 = true :=
  HatP1.exacto_58_37
theorem exacto_58_38 : pairOK_exacto t58 t38 = true :=
  HatP1.exacto_58_38
theorem exacto_58_39 : pairOK_exacto t58 t39 = true :=
  HatP1.exacto_58_39
theorem exacto_58_40 : pairOK_exacto t58 t40 = true :=
  HatP1.exacto_58_40
theorem exacto_58_41 : pairOK_exacto t58 t41 = true :=
  HatP1.exacto_58_41
theorem exacto_58_42 : pairOK_exacto t58 t42 = true :=
  HatP1.exacto_58_42
theorem exacto_58_43 : pairOK_exacto t58 t43 = true :=
  HatP1.exacto_58_43
theorem exacto_58_44 : pairOK_exacto t58 t44 = true :=
  HatP1.exacto_58_44
theorem exacto_58_45 : pairOK_exacto t58 t45 = true :=
  HatP1.exacto_58_45
theorem exacto_58_46 : pairOK_exacto t58 t46 = true :=
  HatP1.exacto_58_46
theorem exacto_58_47 : pairOK_exacto t58 t47 = true :=
  HatP1.exacto_58_47
theorem exacto_58_48 : pairOK_exacto t58 t48 = true :=
  HatP1.exacto_58_48
theorem exacto_58_49 : pairOK_exacto t58 t49 = true :=
  HatP1.exacto_58_49
theorem exacto_58_50 : pairOK_exacto t58 t50 = true :=
  HatP1.exacto_58_50
theorem exacto_58_51 : pairOK_exacto t58 t51 = true :=
  HatP1.exacto_58_51
theorem exacto_58_52 : pairOK_exacto t58 t52 = true :=
  HatP1.exacto_58_52
theorem exacto_58_53 : pairOK_exacto t58 t53 = true :=
  HatP1.exacto_58_53
theorem exacto_58_54 : pairOK_exacto t58 t54 = true :=
  HatP1.exacto_58_54
theorem exacto_58_55 : pairOK_exacto t58 t55 = true :=
  HatP1.exacto_58_55
theorem exacto_58_56 : pairOK_exacto t58 t56 = true :=
  HatP1.exacto_58_56
theorem exacto_58_59 : pairOK_exacto t58 t59 = true :=
  HatP1.exacto_58_59
theorem exacto_58_60 : pairOK_exacto t58 t60 = true :=
  HatP1.exacto_58_60
theorem exacto_58_61 : pairOK_exacto t58 t61 = true :=
  HatP1.exacto_58_61
theorem exacto_58_62 : pairOK_exacto t58 t62 = true :=
  HatP1.exacto_58_62
theorem exacto_58_63 : pairOK_exacto t58 t63 = true :=
  HatP1.exacto_58_63
theorem exacto_58_64 : pairOK_exacto t58 t64 = true :=
  HatP1.exacto_58_64
theorem exacto_58_65 : pairOK_exacto t58 t65 = true :=
  HatP1.exacto_58_65
theorem exacto_58_66 : pairOK_exacto t58 t66 = true :=
  HatP1.exacto_58_66
theorem exacto_58_67 : pairOK_exacto t58 t67 = true :=
  HatP1.exacto_58_67
theorem exacto_58_68 : pairOK_exacto t58 t68 = true :=
  HatP1.exacto_58_68
theorem exacto_58_69 : pairOK_exacto t58 t69 = true :=
  HatP1.exacto_58_69
theorem exacto_58_70 : pairOK_exacto t58 t70 = true :=
  HatP1.exacto_58_70
theorem exacto_58_71 : pairOK_exacto t58 t71 = true :=
  HatP1.exacto_58_71
theorem exacto_58_72 : pairOK_exacto t58 t72 = true :=
  HatP1.exacto_58_72
theorem exacto_58_73 : pairOK_exacto t58 t73 = true :=
  HatP1.exacto_58_73
theorem exacto_58_74 : pairOK_exacto t58 t74 = true :=
  HatP1.exacto_58_74
theorem exacto_58_75 : pairOK_exacto t58 t75 = true :=
  HatP1.exacto_58_75
theorem exacto_58_76 : pairOK_exacto t58 t76 = true :=
  HatP1.exacto_58_76
theorem exacto_59_0 : pairOK_exacto t59 t0 = true :=
  HatP1.exacto_59_0
theorem exacto_59_1 : pairOK_exacto t59 t1 = true :=
  HatP1.exacto_59_1
theorem exacto_59_2 : pairOK_exacto t59 t2 = true :=
  HatP1.exacto_59_2
theorem exacto_59_3 : pairOK_exacto t59 t3 = true :=
  HatP1.exacto_59_3
theorem exacto_59_4 : pairOK_exacto t59 t4 = true :=
  HatP1.exacto_59_4
theorem exacto_59_5 : pairOK_exacto t59 t5 = true :=
  HatP1.exacto_59_5
theorem exacto_59_6 : pairOK_exacto t59 t6 = true :=
  HatP1.exacto_59_6
theorem exacto_59_7 : pairOK_exacto t59 t7 = true :=
  HatP1.exacto_59_7
theorem exacto_59_8 : pairOK_exacto t59 t8 = true :=
  HatP1.exacto_59_8
theorem exacto_59_9 : pairOK_exacto t59 t9 = true :=
  HatP1.exacto_59_9
theorem exacto_59_10 : pairOK_exacto t59 t10 = true :=
  HatP1.exacto_59_10
theorem exacto_59_11 : pairOK_exacto t59 t11 = true :=
  HatP1.exacto_59_11
theorem exacto_59_12 : pairOK_exacto t59 t12 = true :=
  HatP1.exacto_59_12
theorem exacto_59_13 : pairOK_exacto t59 t13 = true :=
  HatP1.exacto_59_13
theorem exacto_59_14 : pairOK_exacto t59 t14 = true :=
  HatP1.exacto_59_14
theorem exacto_59_15 : pairOK_exacto t59 t15 = true :=
  HatP1.exacto_59_15
theorem exacto_59_16 : pairOK_exacto t59 t16 = true :=
  HatP1.exacto_59_16
theorem exacto_59_17 : pairOK_exacto t59 t17 = true :=
  HatP1.exacto_59_17
theorem exacto_59_18 : pairOK_exacto t59 t18 = true :=
  HatP1.exacto_59_18
theorem exacto_59_19 : pairOK_exacto t59 t19 = true :=
  HatP1.exacto_59_19
theorem exacto_59_20 : pairOK_exacto t59 t20 = true :=
  HatP1.exacto_59_20
theorem exacto_59_21 : pairOK_exacto t59 t21 = true :=
  HatP1.exacto_59_21
theorem exacto_59_22 : pairOK_exacto t59 t22 = true :=
  HatP1.exacto_59_22
theorem exacto_59_23 : pairOK_exacto t59 t23 = true :=
  HatP1.exacto_59_23
theorem exacto_59_24 : pairOK_exacto t59 t24 = true :=
  HatP1.exacto_59_24
theorem exacto_59_25 : pairOK_exacto t59 t25 = true :=
  HatP1.exacto_59_25
theorem exacto_59_26 : pairOK_exacto t59 t26 = true :=
  HatP1.exacto_59_26
theorem exacto_59_27 : pairOK_exacto t59 t27 = true :=
  HatP1.exacto_59_27
theorem exacto_59_28 : pairOK_exacto t59 t28 = true :=
  HatP1.exacto_59_28
theorem exacto_59_29 : pairOK_exacto t59 t29 = true :=
  HatP1.exacto_59_29
theorem exacto_59_30 : pairOK_exacto t59 t30 = true :=
  HatP1.exacto_59_30
theorem exacto_59_31 : pairOK_exacto t59 t31 = true :=
  HatP1.exacto_59_31
theorem exacto_59_32 : pairOK_exacto t59 t32 = true :=
  HatP1.exacto_59_32
theorem exacto_59_33 : pairOK_exacto t59 t33 = true :=
  HatP1.exacto_59_33
theorem exacto_59_34 : pairOK_exacto t59 t34 = true :=
  HatP1.exacto_59_34
theorem exacto_59_35 : pairOK_exacto t59 t35 = true :=
  HatP1.exacto_59_35
theorem exacto_59_36 : pairOK_exacto t59 t36 = true :=
  HatP1.exacto_59_36
theorem exacto_59_37 : pairOK_exacto t59 t37 = true :=
  HatP1.exacto_59_37
theorem exacto_59_38 : pairOK_exacto t59 t38 = true :=
  HatP1.exacto_59_38
theorem exacto_59_39 : pairOK_exacto t59 t39 = true :=
  HatP1.exacto_59_39
theorem exacto_59_40 : pairOK_exacto t59 t40 = true :=
  HatP1.exacto_59_40
theorem exacto_59_41 : pairOK_exacto t59 t41 = true :=
  HatP1.exacto_59_41
theorem exacto_59_42 : pairOK_exacto t59 t42 = true :=
  HatP1.exacto_59_42
theorem exacto_59_43 : pairOK_exacto t59 t43 = true :=
  HatP1.exacto_59_43
theorem exacto_59_44 : pairOK_exacto t59 t44 = true :=
  HatP1.exacto_59_44
theorem exacto_59_45 : pairOK_exacto t59 t45 = true :=
  HatP1.exacto_59_45
theorem exacto_59_46 : pairOK_exacto t59 t46 = true :=
  HatP1.exacto_59_46
theorem exacto_59_47 : pairOK_exacto t59 t47 = true :=
  HatP1.exacto_59_47
theorem exacto_59_48 : pairOK_exacto t59 t48 = true :=
  HatP1.exacto_59_48
theorem exacto_59_49 : pairOK_exacto t59 t49 = true :=
  HatP1.exacto_59_49
theorem exacto_59_50 : pairOK_exacto t59 t50 = true :=
  HatP1.exacto_59_50
theorem exacto_59_51 : pairOK_exacto t59 t51 = true :=
  HatP1.exacto_59_51
theorem exacto_59_52 : pairOK_exacto t59 t52 = true :=
  HatP1.exacto_59_52
theorem exacto_59_53 : pairOK_exacto t59 t53 = true :=
  HatP1.exacto_59_53
theorem exacto_59_54 : pairOK_exacto t59 t54 = true :=
  HatP1.exacto_59_54
theorem exacto_59_55 : pairOK_exacto t59 t55 = true :=
  HatP1.exacto_59_55
theorem exacto_59_56 : pairOK_exacto t59 t56 = true :=
  HatP1.exacto_59_56
theorem exacto_59_58 : pairOK_exacto t59 t58 = true :=
  HatP1.exacto_59_58
theorem exacto_59_60 : pairOK_exacto t59 t60 = true :=
  HatP1.exacto_59_60
theorem exacto_59_61 : pairOK_exacto t59 t61 = true :=
  HatP1.exacto_59_61
theorem exacto_59_62 : pairOK_exacto t59 t62 = true :=
  HatP1.exacto_59_62
theorem exacto_59_63 : pairOK_exacto t59 t63 = true :=
  HatP1.exacto_59_63
theorem exacto_59_64 : pairOK_exacto t59 t64 = true :=
  HatP1.exacto_59_64
theorem exacto_59_65 : pairOK_exacto t59 t65 = true :=
  HatP1.exacto_59_65
theorem exacto_59_66 : pairOK_exacto t59 t66 = true :=
  HatP1.exacto_59_66
theorem exacto_59_67 : pairOK_exacto t59 t67 = true :=
  HatP1.exacto_59_67
theorem exacto_59_68 : pairOK_exacto t59 t68 = true :=
  HatP1.exacto_59_68
theorem exacto_59_69 : pairOK_exacto t59 t69 = true :=
  HatP1.exacto_59_69
theorem exacto_59_70 : pairOK_exacto t59 t70 = true :=
  HatP1.exacto_59_70
theorem exacto_59_71 : pairOK_exacto t59 t71 = true :=
  HatP1.exacto_59_71
theorem exacto_59_72 : pairOK_exacto t59 t72 = true :=
  HatP1.exacto_59_72
theorem exacto_59_73 : pairOK_exacto t59 t73 = true :=
  HatP1.exacto_59_73
theorem exacto_59_74 : pairOK_exacto t59 t74 = true :=
  HatP1.exacto_59_74
theorem exacto_59_75 : pairOK_exacto t59 t75 = true :=
  HatP1.exacto_59_75
theorem exacto_59_76 : pairOK_exacto t59 t76 = true :=
  HatP1.exacto_59_76
theorem exacto_60_0 : pairOK_exacto t60 t0 = true :=
  HatP1.exacto_60_0
theorem exacto_60_1 : pairOK_exacto t60 t1 = true :=
  HatP1.exacto_60_1
theorem exacto_60_2 : pairOK_exacto t60 t2 = true :=
  HatP1.exacto_60_2
theorem exacto_60_3 : pairOK_exacto t60 t3 = true :=
  HatP1.exacto_60_3
theorem exacto_60_4 : pairOK_exacto t60 t4 = true :=
  HatP1.exacto_60_4
theorem exacto_60_5 : pairOK_exacto t60 t5 = true :=
  HatP1.exacto_60_5
theorem exacto_60_6 : pairOK_exacto t60 t6 = true :=
  HatP1.exacto_60_6
theorem exacto_60_7 : pairOK_exacto t60 t7 = true :=
  HatP1.exacto_60_7
theorem exacto_60_8 : pairOK_exacto t60 t8 = true :=
  HatP1.exacto_60_8
theorem exacto_60_9 : pairOK_exacto t60 t9 = true :=
  HatP1.exacto_60_9
theorem exacto_60_10 : pairOK_exacto t60 t10 = true :=
  HatP1.exacto_60_10
theorem exacto_60_11 : pairOK_exacto t60 t11 = true :=
  HatP1.exacto_60_11
theorem exacto_60_12 : pairOK_exacto t60 t12 = true :=
  HatP1.exacto_60_12
theorem exacto_60_13 : pairOK_exacto t60 t13 = true :=
  HatP1.exacto_60_13
theorem exacto_60_14 : pairOK_exacto t60 t14 = true :=
  HatP1.exacto_60_14
theorem exacto_60_15 : pairOK_exacto t60 t15 = true :=
  HatP1.exacto_60_15
theorem exacto_60_16 : pairOK_exacto t60 t16 = true :=
  HatP1.exacto_60_16
theorem exacto_60_17 : pairOK_exacto t60 t17 = true :=
  HatP1.exacto_60_17
theorem exacto_60_18 : pairOK_exacto t60 t18 = true :=
  HatP1.exacto_60_18
theorem exacto_60_19 : pairOK_exacto t60 t19 = true :=
  HatP1.exacto_60_19
theorem exacto_60_20 : pairOK_exacto t60 t20 = true :=
  HatP1.exacto_60_20
theorem exacto_60_21 : pairOK_exacto t60 t21 = true :=
  HatP1.exacto_60_21
theorem exacto_60_22 : pairOK_exacto t60 t22 = true :=
  HatP1.exacto_60_22
theorem exacto_60_23 : pairOK_exacto t60 t23 = true :=
  HatP1.exacto_60_23
theorem exacto_60_24 : pairOK_exacto t60 t24 = true :=
  HatP1.exacto_60_24
theorem exacto_60_25 : pairOK_exacto t60 t25 = true :=
  HatP1.exacto_60_25
theorem exacto_60_26 : pairOK_exacto t60 t26 = true :=
  HatP1.exacto_60_26
theorem exacto_60_27 : pairOK_exacto t60 t27 = true :=
  HatP1.exacto_60_27
theorem exacto_60_28 : pairOK_exacto t60 t28 = true :=
  HatP1.exacto_60_28
theorem exacto_60_29 : pairOK_exacto t60 t29 = true :=
  HatP1.exacto_60_29
theorem exacto_60_30 : pairOK_exacto t60 t30 = true :=
  HatP1.exacto_60_30
theorem exacto_60_31 : pairOK_exacto t60 t31 = true :=
  HatP1.exacto_60_31
theorem exacto_60_32 : pairOK_exacto t60 t32 = true :=
  HatP1.exacto_60_32
theorem exacto_60_33 : pairOK_exacto t60 t33 = true :=
  HatP1.exacto_60_33
theorem exacto_60_34 : pairOK_exacto t60 t34 = true :=
  HatP1.exacto_60_34
theorem exacto_60_35 : pairOK_exacto t60 t35 = true :=
  HatP1.exacto_60_35
theorem exacto_60_36 : pairOK_exacto t60 t36 = true :=
  HatP1.exacto_60_36
theorem exacto_60_37 : pairOK_exacto t60 t37 = true :=
  HatP1.exacto_60_37
theorem exacto_60_38 : pairOK_exacto t60 t38 = true :=
  HatP1.exacto_60_38
theorem exacto_60_39 : pairOK_exacto t60 t39 = true :=
  HatP1.exacto_60_39
theorem exacto_60_40 : pairOK_exacto t60 t40 = true :=
  HatP1.exacto_60_40
theorem exacto_60_41 : pairOK_exacto t60 t41 = true :=
  HatP1.exacto_60_41
theorem exacto_60_42 : pairOK_exacto t60 t42 = true :=
  HatP1.exacto_60_42
theorem exacto_60_43 : pairOK_exacto t60 t43 = true :=
  HatP1.exacto_60_43
theorem exacto_60_44 : pairOK_exacto t60 t44 = true :=
  HatP1.exacto_60_44
theorem exacto_60_45 : pairOK_exacto t60 t45 = true :=
  HatP1.exacto_60_45
theorem exacto_60_46 : pairOK_exacto t60 t46 = true :=
  HatP1.exacto_60_46
theorem exacto_60_47 : pairOK_exacto t60 t47 = true :=
  HatP1.exacto_60_47
theorem exacto_60_48 : pairOK_exacto t60 t48 = true :=
  HatP1.exacto_60_48
theorem exacto_60_49 : pairOK_exacto t60 t49 = true :=
  HatP1.exacto_60_49
theorem exacto_60_50 : pairOK_exacto t60 t50 = true :=
  HatP1.exacto_60_50
theorem exacto_60_51 : pairOK_exacto t60 t51 = true :=
  HatP1.exacto_60_51
theorem exacto_60_52 : pairOK_exacto t60 t52 = true :=
  HatP1.exacto_60_52
theorem exacto_60_53 : pairOK_exacto t60 t53 = true :=
  HatP1.exacto_60_53
theorem exacto_60_54 : pairOK_exacto t60 t54 = true :=
  HatP1.exacto_60_54
theorem exacto_60_55 : pairOK_exacto t60 t55 = true :=
  HatP1.exacto_60_55
theorem exacto_60_56 : pairOK_exacto t60 t56 = true :=
  HatP1.exacto_60_56
theorem exacto_60_58 : pairOK_exacto t60 t58 = true :=
  HatP1.exacto_60_58
theorem exacto_60_59 : pairOK_exacto t60 t59 = true :=
  HatP1.exacto_60_59
theorem exacto_60_61 : pairOK_exacto t60 t61 = true :=
  HatP1.exacto_60_61
theorem exacto_60_62 : pairOK_exacto t60 t62 = true :=
  HatP1.exacto_60_62
theorem exacto_60_63 : pairOK_exacto t60 t63 = true :=
  HatP1.exacto_60_63
theorem exacto_60_64 : pairOK_exacto t60 t64 = true :=
  HatP1.exacto_60_64
theorem exacto_60_65 : pairOK_exacto t60 t65 = true :=
  HatP1.exacto_60_65
theorem exacto_60_66 : pairOK_exacto t60 t66 = true :=
  HatP1.exacto_60_66
theorem exacto_60_67 : pairOK_exacto t60 t67 = true :=
  HatP1.exacto_60_67
theorem exacto_60_68 : pairOK_exacto t60 t68 = true :=
  HatP1.exacto_60_68
theorem exacto_60_69 : pairOK_exacto t60 t69 = true :=
  HatP1.exacto_60_69
theorem exacto_60_70 : pairOK_exacto t60 t70 = true :=
  HatP1.exacto_60_70
theorem exacto_60_71 : pairOK_exacto t60 t71 = true :=
  HatP1.exacto_60_71
theorem exacto_60_72 : pairOK_exacto t60 t72 = true :=
  HatP1.exacto_60_72
theorem exacto_60_73 : pairOK_exacto t60 t73 = true :=
  HatP1.exacto_60_73
theorem exacto_60_74 : pairOK_exacto t60 t74 = true :=
  HatP1.exacto_60_74
theorem exacto_60_75 : pairOK_exacto t60 t75 = true :=
  HatP1.exacto_60_75
theorem exacto_60_76 : pairOK_exacto t60 t76 = true :=
  HatP1.exacto_60_76
theorem exacto_61_0 : pairOK_exacto t61 t0 = true :=
  HatP1.exacto_61_0
theorem exacto_61_1 : pairOK_exacto t61 t1 = true :=
  HatP1.exacto_61_1
theorem exacto_61_2 : pairOK_exacto t61 t2 = true :=
  HatP1.exacto_61_2
theorem exacto_61_3 : pairOK_exacto t61 t3 = true :=
  HatP1.exacto_61_3
theorem exacto_61_4 : pairOK_exacto t61 t4 = true :=
  HatP1.exacto_61_4
theorem exacto_61_5 : pairOK_exacto t61 t5 = true :=
  HatP1.exacto_61_5
theorem exacto_61_6 : pairOK_exacto t61 t6 = true :=
  HatP1.exacto_61_6
theorem exacto_61_7 : pairOK_exacto t61 t7 = true :=
  HatP1.exacto_61_7
theorem exacto_61_8 : pairOK_exacto t61 t8 = true :=
  HatP1.exacto_61_8
theorem exacto_61_9 : pairOK_exacto t61 t9 = true :=
  HatP1.exacto_61_9
theorem exacto_61_10 : pairOK_exacto t61 t10 = true :=
  HatP1.exacto_61_10
theorem exacto_61_11 : pairOK_exacto t61 t11 = true :=
  HatP1.exacto_61_11
theorem exacto_61_12 : pairOK_exacto t61 t12 = true :=
  HatP1.exacto_61_12
theorem exacto_61_13 : pairOK_exacto t61 t13 = true :=
  HatP1.exacto_61_13
theorem exacto_61_14 : pairOK_exacto t61 t14 = true :=
  HatP1.exacto_61_14
theorem exacto_61_15 : pairOK_exacto t61 t15 = true :=
  HatP1.exacto_61_15
theorem exacto_61_16 : pairOK_exacto t61 t16 = true :=
  HatP1.exacto_61_16
theorem exacto_61_17 : pairOK_exacto t61 t17 = true :=
  HatP1.exacto_61_17
theorem exacto_61_18 : pairOK_exacto t61 t18 = true :=
  HatP1.exacto_61_18
theorem exacto_61_19 : pairOK_exacto t61 t19 = true :=
  HatP1.exacto_61_19
theorem exacto_61_20 : pairOK_exacto t61 t20 = true :=
  HatP1.exacto_61_20
theorem exacto_61_21 : pairOK_exacto t61 t21 = true :=
  HatP1.exacto_61_21
theorem exacto_61_22 : pairOK_exacto t61 t22 = true :=
  HatP1.exacto_61_22
theorem exacto_61_23 : pairOK_exacto t61 t23 = true :=
  HatP1.exacto_61_23
theorem exacto_61_24 : pairOK_exacto t61 t24 = true :=
  HatP1.exacto_61_24
theorem exacto_61_25 : pairOK_exacto t61 t25 = true :=
  HatP1.exacto_61_25
theorem exacto_61_26 : pairOK_exacto t61 t26 = true :=
  HatP1.exacto_61_26
theorem exacto_61_27 : pairOK_exacto t61 t27 = true :=
  HatP1.exacto_61_27
theorem exacto_61_28 : pairOK_exacto t61 t28 = true :=
  HatP1.exacto_61_28
theorem exacto_61_29 : pairOK_exacto t61 t29 = true :=
  HatP1.exacto_61_29
theorem exacto_61_30 : pairOK_exacto t61 t30 = true :=
  HatP1.exacto_61_30
theorem exacto_61_31 : pairOK_exacto t61 t31 = true :=
  HatP1.exacto_61_31
theorem exacto_61_32 : pairOK_exacto t61 t32 = true :=
  HatP1.exacto_61_32
theorem exacto_61_33 : pairOK_exacto t61 t33 = true :=
  HatP1.exacto_61_33
theorem exacto_61_34 : pairOK_exacto t61 t34 = true :=
  HatP1.exacto_61_34
theorem exacto_61_35 : pairOK_exacto t61 t35 = true :=
  HatP1.exacto_61_35
theorem exacto_61_36 : pairOK_exacto t61 t36 = true :=
  HatP1.exacto_61_36
theorem exacto_61_37 : pairOK_exacto t61 t37 = true :=
  HatP1.exacto_61_37
theorem exacto_61_38 : pairOK_exacto t61 t38 = true :=
  HatP1.exacto_61_38
theorem exacto_61_39 : pairOK_exacto t61 t39 = true :=
  HatP1.exacto_61_39
theorem exacto_61_40 : pairOK_exacto t61 t40 = true :=
  HatP1.exacto_61_40
theorem exacto_61_41 : pairOK_exacto t61 t41 = true :=
  HatP1.exacto_61_41
theorem exacto_61_42 : pairOK_exacto t61 t42 = true :=
  HatP1.exacto_61_42
theorem exacto_61_43 : pairOK_exacto t61 t43 = true :=
  HatP1.exacto_61_43
theorem exacto_61_44 : pairOK_exacto t61 t44 = true :=
  HatP1.exacto_61_44
theorem exacto_61_45 : pairOK_exacto t61 t45 = true :=
  HatP1.exacto_61_45
theorem exacto_61_46 : pairOK_exacto t61 t46 = true :=
  HatP1.exacto_61_46
theorem exacto_61_47 : pairOK_exacto t61 t47 = true :=
  HatP1.exacto_61_47
theorem exacto_61_48 : pairOK_exacto t61 t48 = true :=
  HatP1.exacto_61_48
theorem exacto_61_49 : pairOK_exacto t61 t49 = true :=
  HatP1.exacto_61_49
theorem exacto_61_50 : pairOK_exacto t61 t50 = true :=
  HatP1.exacto_61_50
theorem exacto_61_51 : pairOK_exacto t61 t51 = true :=
  HatP1.exacto_61_51
theorem exacto_61_52 : pairOK_exacto t61 t52 = true :=
  HatP1.exacto_61_52
theorem exacto_61_53 : pairOK_exacto t61 t53 = true :=
  HatP1.exacto_61_53
theorem exacto_61_54 : pairOK_exacto t61 t54 = true :=
  HatP1.exacto_61_54
theorem exacto_61_55 : pairOK_exacto t61 t55 = true :=
  HatP1.exacto_61_55
theorem exacto_61_56 : pairOK_exacto t61 t56 = true :=
  HatP1.exacto_61_56
theorem exacto_61_58 : pairOK_exacto t61 t58 = true :=
  HatP1.exacto_61_58
theorem exacto_61_59 : pairOK_exacto t61 t59 = true :=
  HatP1.exacto_61_59
theorem exacto_61_60 : pairOK_exacto t61 t60 = true :=
  HatP1.exacto_61_60
theorem exacto_61_62 : pairOK_exacto t61 t62 = true :=
  HatP1.exacto_61_62
theorem exacto_61_63 : pairOK_exacto t61 t63 = true :=
  HatP1.exacto_61_63
theorem exacto_61_64 : pairOK_exacto t61 t64 = true :=
  HatP1.exacto_61_64
theorem exacto_61_65 : pairOK_exacto t61 t65 = true :=
  HatP1.exacto_61_65
theorem exacto_61_66 : pairOK_exacto t61 t66 = true :=
  HatP1.exacto_61_66
theorem exacto_61_67 : pairOK_exacto t61 t67 = true :=
  HatP1.exacto_61_67
theorem exacto_61_68 : pairOK_exacto t61 t68 = true :=
  HatP1.exacto_61_68
theorem exacto_61_69 : pairOK_exacto t61 t69 = true :=
  HatP1.exacto_61_69
theorem exacto_61_70 : pairOK_exacto t61 t70 = true :=
  HatP1.exacto_61_70
theorem exacto_61_71 : pairOK_exacto t61 t71 = true :=
  HatP1.exacto_61_71
theorem exacto_61_72 : pairOK_exacto t61 t72 = true :=
  HatP1.exacto_61_72
theorem exacto_61_73 : pairOK_exacto t61 t73 = true :=
  HatP1.exacto_61_73
theorem exacto_61_74 : pairOK_exacto t61 t74 = true :=
  HatP1.exacto_61_74
theorem exacto_61_75 : pairOK_exacto t61 t75 = true :=
  HatP1.exacto_61_75
theorem exacto_61_76 : pairOK_exacto t61 t76 = true :=
  HatP1.exacto_61_76
theorem exacto_62_0 : pairOK_exacto t62 t0 = true :=
  HatP1.exacto_62_0
theorem exacto_62_1 : pairOK_exacto t62 t1 = true :=
  HatP1.exacto_62_1
theorem exacto_62_2 : pairOK_exacto t62 t2 = true :=
  HatP1.exacto_62_2
theorem exacto_62_3 : pairOK_exacto t62 t3 = true :=
  HatP1.exacto_62_3
theorem exacto_62_4 : pairOK_exacto t62 t4 = true :=
  HatP1.exacto_62_4
theorem exacto_62_5 : pairOK_exacto t62 t5 = true :=
  HatP1.exacto_62_5
theorem exacto_62_6 : pairOK_exacto t62 t6 = true :=
  HatP1.exacto_62_6
theorem exacto_62_7 : pairOK_exacto t62 t7 = true :=
  HatP1.exacto_62_7
theorem exacto_62_8 : pairOK_exacto t62 t8 = true :=
  HatP1.exacto_62_8
theorem exacto_62_9 : pairOK_exacto t62 t9 = true :=
  HatP1.exacto_62_9
theorem exacto_62_10 : pairOK_exacto t62 t10 = true :=
  HatP1.exacto_62_10
theorem exacto_62_11 : pairOK_exacto t62 t11 = true :=
  HatP1.exacto_62_11
theorem exacto_62_12 : pairOK_exacto t62 t12 = true :=
  HatP1.exacto_62_12
theorem exacto_62_13 : pairOK_exacto t62 t13 = true :=
  HatP1.exacto_62_13
theorem exacto_62_14 : pairOK_exacto t62 t14 = true :=
  HatP1.exacto_62_14
theorem exacto_62_15 : pairOK_exacto t62 t15 = true :=
  HatP1.exacto_62_15
theorem exacto_62_16 : pairOK_exacto t62 t16 = true :=
  HatP1.exacto_62_16
theorem exacto_62_17 : pairOK_exacto t62 t17 = true :=
  HatP1.exacto_62_17
theorem exacto_62_18 : pairOK_exacto t62 t18 = true :=
  HatP1.exacto_62_18
theorem exacto_62_19 : pairOK_exacto t62 t19 = true :=
  HatP1.exacto_62_19
theorem exacto_62_20 : pairOK_exacto t62 t20 = true :=
  HatP1.exacto_62_20
theorem exacto_62_21 : pairOK_exacto t62 t21 = true :=
  HatP1.exacto_62_21
theorem exacto_62_22 : pairOK_exacto t62 t22 = true :=
  HatP1.exacto_62_22
theorem exacto_62_23 : pairOK_exacto t62 t23 = true :=
  HatP1.exacto_62_23
theorem exacto_62_24 : pairOK_exacto t62 t24 = true :=
  HatP1.exacto_62_24
theorem exacto_62_25 : pairOK_exacto t62 t25 = true :=
  HatP1.exacto_62_25
theorem exacto_62_26 : pairOK_exacto t62 t26 = true :=
  HatP1.exacto_62_26
theorem exacto_62_27 : pairOK_exacto t62 t27 = true :=
  HatP1.exacto_62_27
theorem exacto_62_28 : pairOK_exacto t62 t28 = true :=
  HatP1.exacto_62_28
theorem exacto_62_29 : pairOK_exacto t62 t29 = true :=
  HatP1.exacto_62_29
theorem exacto_62_30 : pairOK_exacto t62 t30 = true :=
  HatP1.exacto_62_30
theorem exacto_62_31 : pairOK_exacto t62 t31 = true :=
  HatP1.exacto_62_31
theorem exacto_62_32 : pairOK_exacto t62 t32 = true :=
  HatP1.exacto_62_32
theorem exacto_62_33 : pairOK_exacto t62 t33 = true :=
  HatP1.exacto_62_33
theorem exacto_62_34 : pairOK_exacto t62 t34 = true :=
  HatP1.exacto_62_34
theorem exacto_62_35 : pairOK_exacto t62 t35 = true :=
  HatP1.exacto_62_35
theorem exacto_62_36 : pairOK_exacto t62 t36 = true :=
  HatP1.exacto_62_36
theorem exacto_62_37 : pairOK_exacto t62 t37 = true :=
  HatP1.exacto_62_37
theorem exacto_62_38 : pairOK_exacto t62 t38 = true :=
  HatP1.exacto_62_38
theorem exacto_62_39 : pairOK_exacto t62 t39 = true :=
  HatP1.exacto_62_39
theorem exacto_62_40 : pairOK_exacto t62 t40 = true :=
  HatP1.exacto_62_40
theorem exacto_62_41 : pairOK_exacto t62 t41 = true :=
  HatP1.exacto_62_41
theorem exacto_62_42 : pairOK_exacto t62 t42 = true :=
  HatP1.exacto_62_42
theorem exacto_62_43 : pairOK_exacto t62 t43 = true :=
  HatP1.exacto_62_43
theorem exacto_62_44 : pairOK_exacto t62 t44 = true :=
  HatP1.exacto_62_44
theorem exacto_62_45 : pairOK_exacto t62 t45 = true :=
  HatP1.exacto_62_45
theorem exacto_62_46 : pairOK_exacto t62 t46 = true :=
  HatP1.exacto_62_46
theorem exacto_62_47 : pairOK_exacto t62 t47 = true :=
  HatP1.exacto_62_47
theorem exacto_62_48 : pairOK_exacto t62 t48 = true :=
  HatP1.exacto_62_48
theorem exacto_62_49 : pairOK_exacto t62 t49 = true :=
  HatP1.exacto_62_49
theorem exacto_62_50 : pairOK_exacto t62 t50 = true :=
  HatP1.exacto_62_50
theorem exacto_62_51 : pairOK_exacto t62 t51 = true :=
  HatP1.exacto_62_51
theorem exacto_62_52 : pairOK_exacto t62 t52 = true :=
  HatP1.exacto_62_52
theorem exacto_62_53 : pairOK_exacto t62 t53 = true :=
  HatP1.exacto_62_53
theorem exacto_62_54 : pairOK_exacto t62 t54 = true :=
  HatP1.exacto_62_54
theorem exacto_62_55 : pairOK_exacto t62 t55 = true :=
  HatP1.exacto_62_55
theorem exacto_62_56 : pairOK_exacto t62 t56 = true :=
  HatP1.exacto_62_56
theorem exacto_62_58 : pairOK_exacto t62 t58 = true :=
  HatP1.exacto_62_58
theorem exacto_62_59 : pairOK_exacto t62 t59 = true :=
  HatP1.exacto_62_59
theorem exacto_62_60 : pairOK_exacto t62 t60 = true :=
  HatP1.exacto_62_60
theorem exacto_62_61 : pairOK_exacto t62 t61 = true :=
  HatP1.exacto_62_61
theorem exacto_62_63 : pairOK_exacto t62 t63 = true :=
  HatP1.exacto_62_63
theorem exacto_62_64 : pairOK_exacto t62 t64 = true :=
  HatP1.exacto_62_64
theorem exacto_62_65 : pairOK_exacto t62 t65 = true :=
  HatP1.exacto_62_65
theorem exacto_62_66 : pairOK_exacto t62 t66 = true :=
  HatP1.exacto_62_66
theorem exacto_62_67 : pairOK_exacto t62 t67 = true :=
  HatP1.exacto_62_67
theorem exacto_62_68 : pairOK_exacto t62 t68 = true :=
  HatP1.exacto_62_68
theorem exacto_62_69 : pairOK_exacto t62 t69 = true :=
  HatP1.exacto_62_69
theorem exacto_62_70 : pairOK_exacto t62 t70 = true :=
  HatP1.exacto_62_70
theorem exacto_62_71 : pairOK_exacto t62 t71 = true :=
  HatP1.exacto_62_71
theorem exacto_62_72 : pairOK_exacto t62 t72 = true :=
  HatP1.exacto_62_72
theorem exacto_62_73 : pairOK_exacto t62 t73 = true :=
  HatP1.exacto_62_73
theorem exacto_62_74 : pairOK_exacto t62 t74 = true :=
  HatP1.exacto_62_74
theorem exacto_62_75 : pairOK_exacto t62 t75 = true :=
  HatP1.exacto_62_75
theorem exacto_62_76 : pairOK_exacto t62 t76 = true :=
  HatP1.exacto_62_76
theorem exacto_63_0 : pairOK_exacto t63 t0 = true :=
  HatP1.exacto_63_0
theorem exacto_63_1 : pairOK_exacto t63 t1 = true :=
  HatP1.exacto_63_1
theorem exacto_63_2 : pairOK_exacto t63 t2 = true :=
  HatP1.exacto_63_2
theorem exacto_63_3 : pairOK_exacto t63 t3 = true :=
  HatP1.exacto_63_3
theorem exacto_63_4 : pairOK_exacto t63 t4 = true :=
  HatP1.exacto_63_4
theorem exacto_63_5 : pairOK_exacto t63 t5 = true :=
  HatP1.exacto_63_5
theorem exacto_63_6 : pairOK_exacto t63 t6 = true :=
  HatP1.exacto_63_6
theorem exacto_63_7 : pairOK_exacto t63 t7 = true :=
  HatP1.exacto_63_7
theorem exacto_63_8 : pairOK_exacto t63 t8 = true :=
  HatP1.exacto_63_8
theorem exacto_63_9 : pairOK_exacto t63 t9 = true :=
  HatP1.exacto_63_9
theorem exacto_63_10 : pairOK_exacto t63 t10 = true :=
  HatP1.exacto_63_10
theorem exacto_63_11 : pairOK_exacto t63 t11 = true :=
  HatP1.exacto_63_11
theorem exacto_63_12 : pairOK_exacto t63 t12 = true :=
  HatP1.exacto_63_12
theorem exacto_63_13 : pairOK_exacto t63 t13 = true :=
  HatP1.exacto_63_13
theorem exacto_63_14 : pairOK_exacto t63 t14 = true :=
  HatP1.exacto_63_14
theorem exacto_63_15 : pairOK_exacto t63 t15 = true :=
  HatP1.exacto_63_15
theorem exacto_63_16 : pairOK_exacto t63 t16 = true :=
  HatP1.exacto_63_16
theorem exacto_63_17 : pairOK_exacto t63 t17 = true :=
  HatP1.exacto_63_17
theorem exacto_63_18 : pairOK_exacto t63 t18 = true :=
  HatP1.exacto_63_18
theorem exacto_63_19 : pairOK_exacto t63 t19 = true :=
  HatP1.exacto_63_19
theorem exacto_63_20 : pairOK_exacto t63 t20 = true :=
  HatP1.exacto_63_20
theorem exacto_63_21 : pairOK_exacto t63 t21 = true :=
  HatP1.exacto_63_21
theorem exacto_63_22 : pairOK_exacto t63 t22 = true :=
  HatP1.exacto_63_22
theorem exacto_63_23 : pairOK_exacto t63 t23 = true :=
  HatP1.exacto_63_23
theorem exacto_63_24 : pairOK_exacto t63 t24 = true :=
  HatP1.exacto_63_24
theorem exacto_63_25 : pairOK_exacto t63 t25 = true :=
  HatP1.exacto_63_25
theorem exacto_63_26 : pairOK_exacto t63 t26 = true :=
  HatP1.exacto_63_26
theorem exacto_63_27 : pairOK_exacto t63 t27 = true :=
  HatP1.exacto_63_27
theorem exacto_63_28 : pairOK_exacto t63 t28 = true :=
  HatP1.exacto_63_28
theorem exacto_63_29 : pairOK_exacto t63 t29 = true :=
  HatP1.exacto_63_29
theorem exacto_63_30 : pairOK_exacto t63 t30 = true :=
  HatP1.exacto_63_30
theorem exacto_63_31 : pairOK_exacto t63 t31 = true :=
  HatP1.exacto_63_31
theorem exacto_63_32 : pairOK_exacto t63 t32 = true :=
  HatP1.exacto_63_32
theorem exacto_63_33 : pairOK_exacto t63 t33 = true :=
  HatP1.exacto_63_33
theorem exacto_63_34 : pairOK_exacto t63 t34 = true :=
  HatP1.exacto_63_34
theorem exacto_63_35 : pairOK_exacto t63 t35 = true :=
  HatP1.exacto_63_35
theorem exacto_63_36 : pairOK_exacto t63 t36 = true :=
  HatP1.exacto_63_36
theorem exacto_63_37 : pairOK_exacto t63 t37 = true :=
  HatP1.exacto_63_37
theorem exacto_63_38 : pairOK_exacto t63 t38 = true :=
  HatP1.exacto_63_38
theorem exacto_63_39 : pairOK_exacto t63 t39 = true :=
  HatP1.exacto_63_39
theorem exacto_63_40 : pairOK_exacto t63 t40 = true :=
  HatP1.exacto_63_40
theorem exacto_63_41 : pairOK_exacto t63 t41 = true :=
  HatP1.exacto_63_41
theorem exacto_63_42 : pairOK_exacto t63 t42 = true :=
  HatP1.exacto_63_42
theorem exacto_63_43 : pairOK_exacto t63 t43 = true :=
  HatP1.exacto_63_43
theorem exacto_63_44 : pairOK_exacto t63 t44 = true :=
  HatP1.exacto_63_44
theorem exacto_63_45 : pairOK_exacto t63 t45 = true :=
  HatP1.exacto_63_45
theorem exacto_63_46 : pairOK_exacto t63 t46 = true :=
  HatP1.exacto_63_46
theorem exacto_63_47 : pairOK_exacto t63 t47 = true :=
  HatP1.exacto_63_47
theorem exacto_63_48 : pairOK_exacto t63 t48 = true :=
  HatP1.exacto_63_48
theorem exacto_63_49 : pairOK_exacto t63 t49 = true :=
  HatP1.exacto_63_49
theorem exacto_63_50 : pairOK_exacto t63 t50 = true :=
  HatP1.exacto_63_50
theorem exacto_63_51 : pairOK_exacto t63 t51 = true :=
  HatP1.exacto_63_51
theorem exacto_63_52 : pairOK_exacto t63 t52 = true :=
  HatP1.exacto_63_52
theorem exacto_63_53 : pairOK_exacto t63 t53 = true :=
  HatP1.exacto_63_53
theorem exacto_63_54 : pairOK_exacto t63 t54 = true :=
  HatP1.exacto_63_54
theorem exacto_63_55 : pairOK_exacto t63 t55 = true :=
  HatP1.exacto_63_55
theorem exacto_63_56 : pairOK_exacto t63 t56 = true :=
  HatP1.exacto_63_56
theorem exacto_63_58 : pairOK_exacto t63 t58 = true :=
  HatP1.exacto_63_58
theorem exacto_63_59 : pairOK_exacto t63 t59 = true :=
  HatP1.exacto_63_59
theorem exacto_63_60 : pairOK_exacto t63 t60 = true :=
  HatP1.exacto_63_60
theorem exacto_63_61 : pairOK_exacto t63 t61 = true :=
  HatP1.exacto_63_61
theorem exacto_63_62 : pairOK_exacto t63 t62 = true :=
  HatP1.exacto_63_62
theorem exacto_63_64 : pairOK_exacto t63 t64 = true :=
  HatP1.exacto_63_64
theorem exacto_63_65 : pairOK_exacto t63 t65 = true :=
  HatP1.exacto_63_65
theorem exacto_63_66 : pairOK_exacto t63 t66 = true :=
  HatP1.exacto_63_66
theorem exacto_63_67 : pairOK_exacto t63 t67 = true :=
  HatP1.exacto_63_67
theorem exacto_63_68 : pairOK_exacto t63 t68 = true :=
  HatP1.exacto_63_68
theorem exacto_63_69 : pairOK_exacto t63 t69 = true :=
  HatP1.exacto_63_69
theorem exacto_63_70 : pairOK_exacto t63 t70 = true :=
  HatP1.exacto_63_70
theorem exacto_63_71 : pairOK_exacto t63 t71 = true :=
  HatP1.exacto_63_71
theorem exacto_63_72 : pairOK_exacto t63 t72 = true :=
  HatP1.exacto_63_72
theorem exacto_63_73 : pairOK_exacto t63 t73 = true :=
  HatP1.exacto_63_73
theorem exacto_63_74 : pairOK_exacto t63 t74 = true :=
  HatP1.exacto_63_74
theorem exacto_63_75 : pairOK_exacto t63 t75 = true :=
  HatP1.exacto_63_75
theorem exacto_63_76 : pairOK_exacto t63 t76 = true :=
  HatP1.exacto_63_76
theorem exacto_64_0 : pairOK_exacto t64 t0 = true :=
  HatP1.exacto_64_0
theorem exacto_64_1 : pairOK_exacto t64 t1 = true :=
  HatP1.exacto_64_1
theorem exacto_64_2 : pairOK_exacto t64 t2 = true :=
  HatP1.exacto_64_2
theorem exacto_64_3 : pairOK_exacto t64 t3 = true :=
  HatP1.exacto_64_3
theorem exacto_64_4 : pairOK_exacto t64 t4 = true :=
  HatP1.exacto_64_4
theorem exacto_64_5 : pairOK_exacto t64 t5 = true :=
  HatP1.exacto_64_5
theorem exacto_64_6 : pairOK_exacto t64 t6 = true :=
  HatP1.exacto_64_6
theorem exacto_64_7 : pairOK_exacto t64 t7 = true :=
  HatP1.exacto_64_7
theorem exacto_64_8 : pairOK_exacto t64 t8 = true :=
  HatP1.exacto_64_8
theorem exacto_64_9 : pairOK_exacto t64 t9 = true :=
  HatP1.exacto_64_9
theorem exacto_64_10 : pairOK_exacto t64 t10 = true :=
  HatP1.exacto_64_10
theorem exacto_64_11 : pairOK_exacto t64 t11 = true :=
  HatP1.exacto_64_11
theorem exacto_64_12 : pairOK_exacto t64 t12 = true :=
  HatP1.exacto_64_12
theorem exacto_64_13 : pairOK_exacto t64 t13 = true :=
  HatP1.exacto_64_13
theorem exacto_64_14 : pairOK_exacto t64 t14 = true :=
  HatP1.exacto_64_14
theorem exacto_64_15 : pairOK_exacto t64 t15 = true :=
  HatP1.exacto_64_15
theorem exacto_64_16 : pairOK_exacto t64 t16 = true :=
  HatP1.exacto_64_16
theorem exacto_64_17 : pairOK_exacto t64 t17 = true :=
  HatP1.exacto_64_17
theorem exacto_64_18 : pairOK_exacto t64 t18 = true :=
  HatP1.exacto_64_18
theorem exacto_64_19 : pairOK_exacto t64 t19 = true :=
  HatP1.exacto_64_19
theorem exacto_64_20 : pairOK_exacto t64 t20 = true :=
  HatP1.exacto_64_20
theorem exacto_64_21 : pairOK_exacto t64 t21 = true :=
  HatP1.exacto_64_21
theorem exacto_64_22 : pairOK_exacto t64 t22 = true :=
  HatP1.exacto_64_22
theorem exacto_64_23 : pairOK_exacto t64 t23 = true :=
  HatP1.exacto_64_23
theorem exacto_64_24 : pairOK_exacto t64 t24 = true :=
  HatP1.exacto_64_24
theorem exacto_64_25 : pairOK_exacto t64 t25 = true :=
  HatP1.exacto_64_25
theorem exacto_64_26 : pairOK_exacto t64 t26 = true :=
  HatP1.exacto_64_26
theorem exacto_64_27 : pairOK_exacto t64 t27 = true :=
  HatP1.exacto_64_27
theorem exacto_64_28 : pairOK_exacto t64 t28 = true :=
  HatP1.exacto_64_28
theorem exacto_64_29 : pairOK_exacto t64 t29 = true :=
  HatP1.exacto_64_29
theorem exacto_64_30 : pairOK_exacto t64 t30 = true :=
  HatP1.exacto_64_30
theorem exacto_64_31 : pairOK_exacto t64 t31 = true :=
  HatP1.exacto_64_31
theorem exacto_64_32 : pairOK_exacto t64 t32 = true :=
  HatP1.exacto_64_32
theorem exacto_64_33 : pairOK_exacto t64 t33 = true :=
  HatP1.exacto_64_33
theorem exacto_64_34 : pairOK_exacto t64 t34 = true :=
  HatP1.exacto_64_34
theorem exacto_64_35 : pairOK_exacto t64 t35 = true :=
  HatP1.exacto_64_35
theorem exacto_64_36 : pairOK_exacto t64 t36 = true :=
  HatP1.exacto_64_36
theorem exacto_64_37 : pairOK_exacto t64 t37 = true :=
  HatP1.exacto_64_37
theorem exacto_64_38 : pairOK_exacto t64 t38 = true :=
  HatP1.exacto_64_38
theorem exacto_64_39 : pairOK_exacto t64 t39 = true :=
  HatP1.exacto_64_39
theorem exacto_64_40 : pairOK_exacto t64 t40 = true :=
  HatP1.exacto_64_40
theorem exacto_64_41 : pairOK_exacto t64 t41 = true :=
  HatP1.exacto_64_41
theorem exacto_64_42 : pairOK_exacto t64 t42 = true :=
  HatP1.exacto_64_42
theorem exacto_64_43 : pairOK_exacto t64 t43 = true :=
  HatP1.exacto_64_43
theorem exacto_64_44 : pairOK_exacto t64 t44 = true :=
  HatP1.exacto_64_44
theorem exacto_64_45 : pairOK_exacto t64 t45 = true :=
  HatP1.exacto_64_45
theorem exacto_64_46 : pairOK_exacto t64 t46 = true :=
  HatP1.exacto_64_46
theorem exacto_64_47 : pairOK_exacto t64 t47 = true :=
  HatP1.exacto_64_47
theorem exacto_64_48 : pairOK_exacto t64 t48 = true :=
  HatP1.exacto_64_48
theorem exacto_64_49 : pairOK_exacto t64 t49 = true :=
  HatP1.exacto_64_49
theorem exacto_64_50 : pairOK_exacto t64 t50 = true :=
  HatP1.exacto_64_50
theorem exacto_64_51 : pairOK_exacto t64 t51 = true :=
  HatP1.exacto_64_51
theorem exacto_64_52 : pairOK_exacto t64 t52 = true :=
  HatP1.exacto_64_52
theorem exacto_64_53 : pairOK_exacto t64 t53 = true :=
  HatP1.exacto_64_53
theorem exacto_64_54 : pairOK_exacto t64 t54 = true :=
  HatP1.exacto_64_54
theorem exacto_64_55 : pairOK_exacto t64 t55 = true :=
  HatP1.exacto_64_55
theorem exacto_64_56 : pairOK_exacto t64 t56 = true :=
  HatP1.exacto_64_56
theorem exacto_64_58 : pairOK_exacto t64 t58 = true :=
  HatP1.exacto_64_58
theorem exacto_64_59 : pairOK_exacto t64 t59 = true :=
  HatP1.exacto_64_59
theorem exacto_64_60 : pairOK_exacto t64 t60 = true :=
  HatP1.exacto_64_60
theorem exacto_64_61 : pairOK_exacto t64 t61 = true :=
  HatP1.exacto_64_61
theorem exacto_64_62 : pairOK_exacto t64 t62 = true :=
  HatP1.exacto_64_62
theorem exacto_64_63 : pairOK_exacto t64 t63 = true :=
  HatP1.exacto_64_63
theorem exacto_64_65 : pairOK_exacto t64 t65 = true :=
  HatP1.exacto_64_65
theorem exacto_64_66 : pairOK_exacto t64 t66 = true :=
  HatP1.exacto_64_66
theorem exacto_64_67 : pairOK_exacto t64 t67 = true :=
  HatP1.exacto_64_67
theorem exacto_64_68 : pairOK_exacto t64 t68 = true :=
  HatP1.exacto_64_68
theorem exacto_64_69 : pairOK_exacto t64 t69 = true :=
  HatP1.exacto_64_69
theorem exacto_64_70 : pairOK_exacto t64 t70 = true :=
  HatP1.exacto_64_70
theorem exacto_64_71 : pairOK_exacto t64 t71 = true :=
  HatP1.exacto_64_71
theorem exacto_64_72 : pairOK_exacto t64 t72 = true :=
  HatP1.exacto_64_72
theorem exacto_64_73 : pairOK_exacto t64 t73 = true :=
  HatP1.exacto_64_73
theorem exacto_64_74 : pairOK_exacto t64 t74 = true :=
  HatP1.exacto_64_74
theorem exacto_64_75 : pairOK_exacto t64 t75 = true :=
  HatP1.exacto_64_75
theorem exacto_64_76 : pairOK_exacto t64 t76 = true :=
  HatP1.exacto_64_76
theorem exacto_65_0 : pairOK_exacto t65 t0 = true :=
  HatP1.exacto_65_0
theorem exacto_65_1 : pairOK_exacto t65 t1 = true :=
  HatP1.exacto_65_1
theorem exacto_65_2 : pairOK_exacto t65 t2 = true :=
  HatP1.exacto_65_2
theorem exacto_65_3 : pairOK_exacto t65 t3 = true :=
  HatP1.exacto_65_3
theorem exacto_65_4 : pairOK_exacto t65 t4 = true :=
  HatP1.exacto_65_4
theorem exacto_65_5 : pairOK_exacto t65 t5 = true :=
  HatP1.exacto_65_5
theorem exacto_65_6 : pairOK_exacto t65 t6 = true :=
  HatP1.exacto_65_6
theorem exacto_65_7 : pairOK_exacto t65 t7 = true :=
  HatP1.exacto_65_7
theorem exacto_65_8 : pairOK_exacto t65 t8 = true :=
  HatP1.exacto_65_8
theorem exacto_65_9 : pairOK_exacto t65 t9 = true :=
  HatP1.exacto_65_9
theorem exacto_65_10 : pairOK_exacto t65 t10 = true :=
  HatP1.exacto_65_10
theorem exacto_65_11 : pairOK_exacto t65 t11 = true :=
  HatP1.exacto_65_11
theorem exacto_65_12 : pairOK_exacto t65 t12 = true :=
  HatP1.exacto_65_12
theorem exacto_65_13 : pairOK_exacto t65 t13 = true :=
  HatP1.exacto_65_13
theorem exacto_65_14 : pairOK_exacto t65 t14 = true :=
  HatP1.exacto_65_14
theorem exacto_65_15 : pairOK_exacto t65 t15 = true :=
  HatP1.exacto_65_15
theorem exacto_65_16 : pairOK_exacto t65 t16 = true :=
  HatP1.exacto_65_16
theorem exacto_65_17 : pairOK_exacto t65 t17 = true :=
  HatP1.exacto_65_17
theorem exacto_65_18 : pairOK_exacto t65 t18 = true :=
  HatP1.exacto_65_18
theorem exacto_65_19 : pairOK_exacto t65 t19 = true :=
  HatP1.exacto_65_19
theorem exacto_65_20 : pairOK_exacto t65 t20 = true :=
  HatP1.exacto_65_20
theorem exacto_65_21 : pairOK_exacto t65 t21 = true :=
  HatP1.exacto_65_21
theorem exacto_65_22 : pairOK_exacto t65 t22 = true :=
  HatP1.exacto_65_22
theorem exacto_65_23 : pairOK_exacto t65 t23 = true :=
  HatP1.exacto_65_23
theorem exacto_65_24 : pairOK_exacto t65 t24 = true :=
  HatP1.exacto_65_24
theorem exacto_65_25 : pairOK_exacto t65 t25 = true :=
  HatP1.exacto_65_25
theorem exacto_65_26 : pairOK_exacto t65 t26 = true :=
  HatP1.exacto_65_26
theorem exacto_65_27 : pairOK_exacto t65 t27 = true :=
  HatP1.exacto_65_27
theorem exacto_65_28 : pairOK_exacto t65 t28 = true :=
  HatP1.exacto_65_28
theorem exacto_65_29 : pairOK_exacto t65 t29 = true :=
  HatP1.exacto_65_29
theorem exacto_65_30 : pairOK_exacto t65 t30 = true :=
  HatP1.exacto_65_30
theorem exacto_65_31 : pairOK_exacto t65 t31 = true :=
  HatP1.exacto_65_31
theorem exacto_65_32 : pairOK_exacto t65 t32 = true :=
  HatP1.exacto_65_32
theorem exacto_65_33 : pairOK_exacto t65 t33 = true :=
  HatP1.exacto_65_33
theorem exacto_65_34 : pairOK_exacto t65 t34 = true :=
  HatP1.exacto_65_34
theorem exacto_65_35 : pairOK_exacto t65 t35 = true :=
  HatP1.exacto_65_35
theorem exacto_65_36 : pairOK_exacto t65 t36 = true :=
  HatP1.exacto_65_36
theorem exacto_65_37 : pairOK_exacto t65 t37 = true :=
  HatP1.exacto_65_37
theorem exacto_65_38 : pairOK_exacto t65 t38 = true :=
  HatP1.exacto_65_38
theorem exacto_65_39 : pairOK_exacto t65 t39 = true :=
  HatP1.exacto_65_39
theorem exacto_65_40 : pairOK_exacto t65 t40 = true :=
  HatP1.exacto_65_40
theorem exacto_65_41 : pairOK_exacto t65 t41 = true :=
  HatP1.exacto_65_41
theorem exacto_65_42 : pairOK_exacto t65 t42 = true :=
  HatP1.exacto_65_42
theorem exacto_65_43 : pairOK_exacto t65 t43 = true :=
  HatP1.exacto_65_43
theorem exacto_65_44 : pairOK_exacto t65 t44 = true :=
  HatP1.exacto_65_44
theorem exacto_65_45 : pairOK_exacto t65 t45 = true :=
  HatP1.exacto_65_45
theorem exacto_65_46 : pairOK_exacto t65 t46 = true :=
  HatP1.exacto_65_46
theorem exacto_65_47 : pairOK_exacto t65 t47 = true :=
  HatP1.exacto_65_47
theorem exacto_65_48 : pairOK_exacto t65 t48 = true :=
  HatP1.exacto_65_48
theorem exacto_65_49 : pairOK_exacto t65 t49 = true :=
  HatP1.exacto_65_49
theorem exacto_65_50 : pairOK_exacto t65 t50 = true :=
  HatP1.exacto_65_50
theorem exacto_65_51 : pairOK_exacto t65 t51 = true :=
  HatP1.exacto_65_51
theorem exacto_65_52 : pairOK_exacto t65 t52 = true :=
  HatP1.exacto_65_52
theorem exacto_65_53 : pairOK_exacto t65 t53 = true :=
  HatP1.exacto_65_53
theorem exacto_65_54 : pairOK_exacto t65 t54 = true :=
  HatP1.exacto_65_54
theorem exacto_65_55 : pairOK_exacto t65 t55 = true :=
  HatP1.exacto_65_55
theorem exacto_65_56 : pairOK_exacto t65 t56 = true :=
  HatP1.exacto_65_56
theorem exacto_65_58 : pairOK_exacto t65 t58 = true :=
  HatP1.exacto_65_58
theorem exacto_65_59 : pairOK_exacto t65 t59 = true :=
  HatP1.exacto_65_59
theorem exacto_65_60 : pairOK_exacto t65 t60 = true :=
  HatP1.exacto_65_60
theorem exacto_65_61 : pairOK_exacto t65 t61 = true :=
  HatP1.exacto_65_61
theorem exacto_65_62 : pairOK_exacto t65 t62 = true :=
  HatP1.exacto_65_62
theorem exacto_65_63 : pairOK_exacto t65 t63 = true :=
  HatP1.exacto_65_63
theorem exacto_65_64 : pairOK_exacto t65 t64 = true :=
  HatP1.exacto_65_64
theorem exacto_65_66 : pairOK_exacto t65 t66 = true :=
  HatP1.exacto_65_66
theorem exacto_65_67 : pairOK_exacto t65 t67 = true :=
  HatP1.exacto_65_67
theorem exacto_65_68 : pairOK_exacto t65 t68 = true :=
  HatP1.exacto_65_68
theorem exacto_65_69 : pairOK_exacto t65 t69 = true :=
  HatP1.exacto_65_69
theorem exacto_65_70 : pairOK_exacto t65 t70 = true :=
  HatP1.exacto_65_70
theorem exacto_65_71 : pairOK_exacto t65 t71 = true :=
  HatP1.exacto_65_71
theorem exacto_65_72 : pairOK_exacto t65 t72 = true :=
  HatP1.exacto_65_72
theorem exacto_65_73 : pairOK_exacto t65 t73 = true :=
  HatP1.exacto_65_73
theorem exacto_65_74 : pairOK_exacto t65 t74 = true :=
  HatP1.exacto_65_74
theorem exacto_65_75 : pairOK_exacto t65 t75 = true :=
  HatP1.exacto_65_75
theorem exacto_65_76 : pairOK_exacto t65 t76 = true :=
  HatP1.exacto_65_76
theorem exacto_66_0 : pairOK_exacto t66 t0 = true :=
  HatP1.exacto_66_0
theorem exacto_66_1 : pairOK_exacto t66 t1 = true :=
  HatP1.exacto_66_1
theorem exacto_66_2 : pairOK_exacto t66 t2 = true :=
  HatP1.exacto_66_2
theorem exacto_66_3 : pairOK_exacto t66 t3 = true :=
  HatP1.exacto_66_3
theorem exacto_66_4 : pairOK_exacto t66 t4 = true :=
  HatP1.exacto_66_4
theorem exacto_66_5 : pairOK_exacto t66 t5 = true :=
  HatP1.exacto_66_5
theorem exacto_66_6 : pairOK_exacto t66 t6 = true :=
  HatP1.exacto_66_6
theorem exacto_66_7 : pairOK_exacto t66 t7 = true :=
  HatP1.exacto_66_7
theorem exacto_66_8 : pairOK_exacto t66 t8 = true :=
  HatP1.exacto_66_8
theorem exacto_66_9 : pairOK_exacto t66 t9 = true :=
  HatP1.exacto_66_9
theorem exacto_66_10 : pairOK_exacto t66 t10 = true :=
  HatP1.exacto_66_10
theorem exacto_66_11 : pairOK_exacto t66 t11 = true :=
  HatP1.exacto_66_11
theorem exacto_66_12 : pairOK_exacto t66 t12 = true :=
  HatP1.exacto_66_12
theorem exacto_66_13 : pairOK_exacto t66 t13 = true :=
  HatP1.exacto_66_13
theorem exacto_66_14 : pairOK_exacto t66 t14 = true :=
  HatP1.exacto_66_14
theorem exacto_66_15 : pairOK_exacto t66 t15 = true :=
  HatP1.exacto_66_15
theorem exacto_66_16 : pairOK_exacto t66 t16 = true :=
  HatP1.exacto_66_16
theorem exacto_66_17 : pairOK_exacto t66 t17 = true :=
  HatP1.exacto_66_17
theorem exacto_66_18 : pairOK_exacto t66 t18 = true :=
  HatP1.exacto_66_18
theorem exacto_66_19 : pairOK_exacto t66 t19 = true :=
  HatP1.exacto_66_19
theorem exacto_66_20 : pairOK_exacto t66 t20 = true :=
  HatP1.exacto_66_20
theorem exacto_66_21 : pairOK_exacto t66 t21 = true :=
  HatP1.exacto_66_21
theorem exacto_66_22 : pairOK_exacto t66 t22 = true :=
  HatP1.exacto_66_22
theorem exacto_66_23 : pairOK_exacto t66 t23 = true :=
  HatP1.exacto_66_23
theorem exacto_66_24 : pairOK_exacto t66 t24 = true :=
  HatP1.exacto_66_24
theorem exacto_66_25 : pairOK_exacto t66 t25 = true :=
  HatP1.exacto_66_25
theorem exacto_66_26 : pairOK_exacto t66 t26 = true :=
  HatP1.exacto_66_26
theorem exacto_66_27 : pairOK_exacto t66 t27 = true :=
  HatP1.exacto_66_27
theorem exacto_66_28 : pairOK_exacto t66 t28 = true :=
  HatP1.exacto_66_28
theorem exacto_66_29 : pairOK_exacto t66 t29 = true :=
  HatP1.exacto_66_29
theorem exacto_66_30 : pairOK_exacto t66 t30 = true :=
  HatP1.exacto_66_30
theorem exacto_66_31 : pairOK_exacto t66 t31 = true :=
  HatP1.exacto_66_31
theorem exacto_66_32 : pairOK_exacto t66 t32 = true :=
  HatP1.exacto_66_32
theorem exacto_66_33 : pairOK_exacto t66 t33 = true :=
  HatP1.exacto_66_33
theorem exacto_66_34 : pairOK_exacto t66 t34 = true :=
  HatP1.exacto_66_34
theorem exacto_66_35 : pairOK_exacto t66 t35 = true :=
  HatP1.exacto_66_35
theorem exacto_66_36 : pairOK_exacto t66 t36 = true :=
  HatP1.exacto_66_36
theorem exacto_66_37 : pairOK_exacto t66 t37 = true :=
  HatP1.exacto_66_37
theorem exacto_66_38 : pairOK_exacto t66 t38 = true :=
  HatP1.exacto_66_38
theorem exacto_66_39 : pairOK_exacto t66 t39 = true :=
  HatP1.exacto_66_39
theorem exacto_66_40 : pairOK_exacto t66 t40 = true :=
  HatP1.exacto_66_40
theorem exacto_66_41 : pairOK_exacto t66 t41 = true :=
  HatP1.exacto_66_41
theorem exacto_66_42 : pairOK_exacto t66 t42 = true :=
  HatP1.exacto_66_42
theorem exacto_66_43 : pairOK_exacto t66 t43 = true :=
  HatP1.exacto_66_43
theorem exacto_66_44 : pairOK_exacto t66 t44 = true :=
  HatP1.exacto_66_44
theorem exacto_66_45 : pairOK_exacto t66 t45 = true :=
  HatP1.exacto_66_45
theorem exacto_66_46 : pairOK_exacto t66 t46 = true :=
  HatP1.exacto_66_46
theorem exacto_66_47 : pairOK_exacto t66 t47 = true :=
  HatP1.exacto_66_47
theorem exacto_66_48 : pairOK_exacto t66 t48 = true :=
  HatP1.exacto_66_48
theorem exacto_66_49 : pairOK_exacto t66 t49 = true :=
  HatP1.exacto_66_49
theorem exacto_66_50 : pairOK_exacto t66 t50 = true :=
  HatP1.exacto_66_50
theorem exacto_66_51 : pairOK_exacto t66 t51 = true :=
  HatP1.exacto_66_51
theorem exacto_66_52 : pairOK_exacto t66 t52 = true :=
  HatP1.exacto_66_52
theorem exacto_66_53 : pairOK_exacto t66 t53 = true :=
  HatP1.exacto_66_53
theorem exacto_66_54 : pairOK_exacto t66 t54 = true :=
  HatP1.exacto_66_54
theorem exacto_66_55 : pairOK_exacto t66 t55 = true :=
  HatP1.exacto_66_55
theorem exacto_66_56 : pairOK_exacto t66 t56 = true :=
  HatP1.exacto_66_56
theorem exacto_66_58 : pairOK_exacto t66 t58 = true :=
  HatP1.exacto_66_58
theorem exacto_66_59 : pairOK_exacto t66 t59 = true :=
  HatP1.exacto_66_59
theorem exacto_66_60 : pairOK_exacto t66 t60 = true :=
  HatP1.exacto_66_60
theorem exacto_66_61 : pairOK_exacto t66 t61 = true :=
  HatP1.exacto_66_61
theorem exacto_66_62 : pairOK_exacto t66 t62 = true :=
  HatP1.exacto_66_62
theorem exacto_66_63 : pairOK_exacto t66 t63 = true :=
  HatP1.exacto_66_63
theorem exacto_66_64 : pairOK_exacto t66 t64 = true :=
  HatP1.exacto_66_64
theorem exacto_66_65 : pairOK_exacto t66 t65 = true :=
  HatP1.exacto_66_65
theorem exacto_66_67 : pairOK_exacto t66 t67 = true :=
  HatP1.exacto_66_67
theorem exacto_66_68 : pairOK_exacto t66 t68 = true :=
  HatP1.exacto_66_68
theorem exacto_66_69 : pairOK_exacto t66 t69 = true :=
  HatP1.exacto_66_69
theorem exacto_66_70 : pairOK_exacto t66 t70 = true :=
  HatP1.exacto_66_70
theorem exacto_66_71 : pairOK_exacto t66 t71 = true :=
  HatP1.exacto_66_71
theorem exacto_66_72 : pairOK_exacto t66 t72 = true :=
  HatP1.exacto_66_72
theorem exacto_66_73 : pairOK_exacto t66 t73 = true :=
  HatP1.exacto_66_73
theorem exacto_66_74 : pairOK_exacto t66 t74 = true :=
  HatP1.exacto_66_74
theorem exacto_66_75 : pairOK_exacto t66 t75 = true :=
  HatP1.exacto_66_75
theorem exacto_66_76 : pairOK_exacto t66 t76 = true :=
  HatP1.exacto_66_76
theorem exacto_67_0 : pairOK_exacto t67 t0 = true :=
  HatP1.exacto_67_0
theorem exacto_67_1 : pairOK_exacto t67 t1 = true :=
  HatP1.exacto_67_1
theorem exacto_67_2 : pairOK_exacto t67 t2 = true :=
  HatP1.exacto_67_2
theorem exacto_67_3 : pairOK_exacto t67 t3 = true :=
  HatP1.exacto_67_3
theorem exacto_67_4 : pairOK_exacto t67 t4 = true :=
  HatP1.exacto_67_4
theorem exacto_67_5 : pairOK_exacto t67 t5 = true :=
  HatP1.exacto_67_5
theorem exacto_67_6 : pairOK_exacto t67 t6 = true :=
  HatP1.exacto_67_6
theorem exacto_67_7 : pairOK_exacto t67 t7 = true :=
  HatP1.exacto_67_7
theorem exacto_67_8 : pairOK_exacto t67 t8 = true :=
  HatP1.exacto_67_8
theorem exacto_67_9 : pairOK_exacto t67 t9 = true :=
  HatP1.exacto_67_9
theorem exacto_67_10 : pairOK_exacto t67 t10 = true :=
  HatP1.exacto_67_10
theorem exacto_67_11 : pairOK_exacto t67 t11 = true :=
  HatP1.exacto_67_11
theorem exacto_67_12 : pairOK_exacto t67 t12 = true :=
  HatP1.exacto_67_12
theorem exacto_67_13 : pairOK_exacto t67 t13 = true :=
  HatP1.exacto_67_13
theorem exacto_67_14 : pairOK_exacto t67 t14 = true :=
  HatP1.exacto_67_14
theorem exacto_67_15 : pairOK_exacto t67 t15 = true :=
  HatP1.exacto_67_15
theorem exacto_67_16 : pairOK_exacto t67 t16 = true :=
  HatP1.exacto_67_16
theorem exacto_67_17 : pairOK_exacto t67 t17 = true :=
  HatP1.exacto_67_17
theorem exacto_67_18 : pairOK_exacto t67 t18 = true :=
  HatP1.exacto_67_18
theorem exacto_67_19 : pairOK_exacto t67 t19 = true :=
  HatP1.exacto_67_19
theorem exacto_67_20 : pairOK_exacto t67 t20 = true :=
  HatP1.exacto_67_20
theorem exacto_67_21 : pairOK_exacto t67 t21 = true :=
  HatP1.exacto_67_21
theorem exacto_67_22 : pairOK_exacto t67 t22 = true :=
  HatP1.exacto_67_22
theorem exacto_67_23 : pairOK_exacto t67 t23 = true :=
  HatP1.exacto_67_23
theorem exacto_67_24 : pairOK_exacto t67 t24 = true :=
  HatP1.exacto_67_24
theorem exacto_67_25 : pairOK_exacto t67 t25 = true :=
  HatP1.exacto_67_25
theorem exacto_67_26 : pairOK_exacto t67 t26 = true :=
  HatP1.exacto_67_26
theorem exacto_67_27 : pairOK_exacto t67 t27 = true :=
  HatP1.exacto_67_27
theorem exacto_67_28 : pairOK_exacto t67 t28 = true :=
  HatP1.exacto_67_28
theorem exacto_67_29 : pairOK_exacto t67 t29 = true :=
  HatP1.exacto_67_29
theorem exacto_67_30 : pairOK_exacto t67 t30 = true :=
  HatP1.exacto_67_30
theorem exacto_67_31 : pairOK_exacto t67 t31 = true :=
  HatP1.exacto_67_31
theorem exacto_67_32 : pairOK_exacto t67 t32 = true :=
  HatP1.exacto_67_32
theorem exacto_67_33 : pairOK_exacto t67 t33 = true :=
  HatP1.exacto_67_33
theorem exacto_67_34 : pairOK_exacto t67 t34 = true :=
  HatP1.exacto_67_34
theorem exacto_67_35 : pairOK_exacto t67 t35 = true :=
  HatP1.exacto_67_35
theorem exacto_67_36 : pairOK_exacto t67 t36 = true :=
  HatP1.exacto_67_36
theorem exacto_67_37 : pairOK_exacto t67 t37 = true :=
  HatP1.exacto_67_37
theorem exacto_67_38 : pairOK_exacto t67 t38 = true :=
  HatP1.exacto_67_38
theorem exacto_67_39 : pairOK_exacto t67 t39 = true :=
  HatP1.exacto_67_39
theorem exacto_67_40 : pairOK_exacto t67 t40 = true :=
  HatP1.exacto_67_40
theorem exacto_67_41 : pairOK_exacto t67 t41 = true :=
  HatP1.exacto_67_41
theorem exacto_67_42 : pairOK_exacto t67 t42 = true :=
  HatP1.exacto_67_42
theorem exacto_67_43 : pairOK_exacto t67 t43 = true :=
  HatP1.exacto_67_43
theorem exacto_67_44 : pairOK_exacto t67 t44 = true :=
  HatP1.exacto_67_44
theorem exacto_67_45 : pairOK_exacto t67 t45 = true :=
  HatP1.exacto_67_45
theorem exacto_67_46 : pairOK_exacto t67 t46 = true :=
  HatP1.exacto_67_46
theorem exacto_67_47 : pairOK_exacto t67 t47 = true :=
  HatP1.exacto_67_47
theorem exacto_67_48 : pairOK_exacto t67 t48 = true :=
  HatP1.exacto_67_48
theorem exacto_67_49 : pairOK_exacto t67 t49 = true :=
  HatP1.exacto_67_49
theorem exacto_67_50 : pairOK_exacto t67 t50 = true :=
  HatP1.exacto_67_50
theorem exacto_67_51 : pairOK_exacto t67 t51 = true :=
  HatP1.exacto_67_51
theorem exacto_67_52 : pairOK_exacto t67 t52 = true :=
  HatP1.exacto_67_52
theorem exacto_67_53 : pairOK_exacto t67 t53 = true :=
  HatP1.exacto_67_53
theorem exacto_67_54 : pairOK_exacto t67 t54 = true :=
  HatP1.exacto_67_54
theorem exacto_67_55 : pairOK_exacto t67 t55 = true :=
  HatP1.exacto_67_55
theorem exacto_67_56 : pairOK_exacto t67 t56 = true :=
  HatP1.exacto_67_56
theorem exacto_67_58 : pairOK_exacto t67 t58 = true :=
  HatP1.exacto_67_58
theorem exacto_67_59 : pairOK_exacto t67 t59 = true :=
  HatP1.exacto_67_59
theorem exacto_67_60 : pairOK_exacto t67 t60 = true :=
  HatP1.exacto_67_60
theorem exacto_67_61 : pairOK_exacto t67 t61 = true :=
  HatP1.exacto_67_61
theorem exacto_67_62 : pairOK_exacto t67 t62 = true :=
  HatP1.exacto_67_62
theorem exacto_67_63 : pairOK_exacto t67 t63 = true :=
  HatP1.exacto_67_63
theorem exacto_67_64 : pairOK_exacto t67 t64 = true :=
  HatP1.exacto_67_64
theorem exacto_67_65 : pairOK_exacto t67 t65 = true :=
  HatP1.exacto_67_65
theorem exacto_67_66 : pairOK_exacto t67 t66 = true :=
  HatP1.exacto_67_66
theorem exacto_67_68 : pairOK_exacto t67 t68 = true :=
  HatP1.exacto_67_68
theorem exacto_67_69 : pairOK_exacto t67 t69 = true :=
  HatP1.exacto_67_69
theorem exacto_67_70 : pairOK_exacto t67 t70 = true :=
  HatP1.exacto_67_70
theorem exacto_67_71 : pairOK_exacto t67 t71 = true :=
  HatP1.exacto_67_71
theorem exacto_67_72 : pairOK_exacto t67 t72 = true :=
  HatP1.exacto_67_72
theorem exacto_67_73 : pairOK_exacto t67 t73 = true :=
  HatP1.exacto_67_73
theorem exacto_67_74 : pairOK_exacto t67 t74 = true :=
  HatP1.exacto_67_74
theorem exacto_67_75 : pairOK_exacto t67 t75 = true :=
  HatP1.exacto_67_75
theorem exacto_67_76 : pairOK_exacto t67 t76 = true :=
  HatP1.exacto_67_76
theorem exacto_68_0 : pairOK_exacto t68 t0 = true :=
  HatP1.exacto_68_0
theorem exacto_68_1 : pairOK_exacto t68 t1 = true :=
  HatP1.exacto_68_1
theorem exacto_68_2 : pairOK_exacto t68 t2 = true :=
  HatP1.exacto_68_2
theorem exacto_68_3 : pairOK_exacto t68 t3 = true :=
  HatP1.exacto_68_3
theorem exacto_68_4 : pairOK_exacto t68 t4 = true :=
  HatP1.exacto_68_4
theorem exacto_68_5 : pairOK_exacto t68 t5 = true :=
  HatP1.exacto_68_5
theorem exacto_68_6 : pairOK_exacto t68 t6 = true :=
  HatP1.exacto_68_6
theorem exacto_68_7 : pairOK_exacto t68 t7 = true :=
  HatP1.exacto_68_7
theorem exacto_68_8 : pairOK_exacto t68 t8 = true :=
  HatP1.exacto_68_8
theorem exacto_68_9 : pairOK_exacto t68 t9 = true :=
  HatP1.exacto_68_9
theorem exacto_68_10 : pairOK_exacto t68 t10 = true :=
  HatP1.exacto_68_10
theorem exacto_68_11 : pairOK_exacto t68 t11 = true :=
  HatP1.exacto_68_11
theorem exacto_68_12 : pairOK_exacto t68 t12 = true :=
  HatP1.exacto_68_12
theorem exacto_68_13 : pairOK_exacto t68 t13 = true :=
  HatP1.exacto_68_13
theorem exacto_68_14 : pairOK_exacto t68 t14 = true :=
  HatP1.exacto_68_14
theorem exacto_68_15 : pairOK_exacto t68 t15 = true :=
  HatP1.exacto_68_15
theorem exacto_68_16 : pairOK_exacto t68 t16 = true :=
  HatP1.exacto_68_16
theorem exacto_68_17 : pairOK_exacto t68 t17 = true :=
  HatP1.exacto_68_17
theorem exacto_68_18 : pairOK_exacto t68 t18 = true :=
  HatP1.exacto_68_18
theorem exacto_68_19 : pairOK_exacto t68 t19 = true :=
  HatP1.exacto_68_19
theorem exacto_68_20 : pairOK_exacto t68 t20 = true :=
  HatP1.exacto_68_20
theorem exacto_68_21 : pairOK_exacto t68 t21 = true :=
  HatP1.exacto_68_21
theorem exacto_68_22 : pairOK_exacto t68 t22 = true :=
  HatP1.exacto_68_22
theorem exacto_68_23 : pairOK_exacto t68 t23 = true :=
  HatP1.exacto_68_23
theorem exacto_68_24 : pairOK_exacto t68 t24 = true :=
  HatP1.exacto_68_24
theorem exacto_68_25 : pairOK_exacto t68 t25 = true :=
  HatP1.exacto_68_25
theorem exacto_68_26 : pairOK_exacto t68 t26 = true :=
  HatP1.exacto_68_26
theorem exacto_68_27 : pairOK_exacto t68 t27 = true :=
  HatP1.exacto_68_27
theorem exacto_68_28 : pairOK_exacto t68 t28 = true :=
  HatP1.exacto_68_28
theorem exacto_68_29 : pairOK_exacto t68 t29 = true :=
  HatP1.exacto_68_29
theorem exacto_68_30 : pairOK_exacto t68 t30 = true :=
  HatP1.exacto_68_30
theorem exacto_68_31 : pairOK_exacto t68 t31 = true :=
  HatP1.exacto_68_31
theorem exacto_68_32 : pairOK_exacto t68 t32 = true :=
  HatP1.exacto_68_32
theorem exacto_68_33 : pairOK_exacto t68 t33 = true :=
  HatP1.exacto_68_33
theorem exacto_68_34 : pairOK_exacto t68 t34 = true :=
  HatP1.exacto_68_34
theorem exacto_68_35 : pairOK_exacto t68 t35 = true :=
  HatP1.exacto_68_35
theorem exacto_68_36 : pairOK_exacto t68 t36 = true :=
  HatP1.exacto_68_36
theorem exacto_68_37 : pairOK_exacto t68 t37 = true :=
  HatP1.exacto_68_37
theorem exacto_68_38 : pairOK_exacto t68 t38 = true :=
  HatP1.exacto_68_38
theorem exacto_68_39 : pairOK_exacto t68 t39 = true :=
  HatP1.exacto_68_39
theorem exacto_68_40 : pairOK_exacto t68 t40 = true :=
  HatP1.exacto_68_40
theorem exacto_68_41 : pairOK_exacto t68 t41 = true :=
  HatP1.exacto_68_41
theorem exacto_68_42 : pairOK_exacto t68 t42 = true :=
  HatP1.exacto_68_42
theorem exacto_68_43 : pairOK_exacto t68 t43 = true :=
  HatP1.exacto_68_43
theorem exacto_68_44 : pairOK_exacto t68 t44 = true :=
  HatP1.exacto_68_44
theorem exacto_68_45 : pairOK_exacto t68 t45 = true :=
  HatP1.exacto_68_45
theorem exacto_68_46 : pairOK_exacto t68 t46 = true :=
  HatP1.exacto_68_46
theorem exacto_68_47 : pairOK_exacto t68 t47 = true :=
  HatP1.exacto_68_47
theorem exacto_68_48 : pairOK_exacto t68 t48 = true :=
  HatP1.exacto_68_48
theorem exacto_68_49 : pairOK_exacto t68 t49 = true :=
  HatP1.exacto_68_49
theorem exacto_68_50 : pairOK_exacto t68 t50 = true :=
  HatP1.exacto_68_50
theorem exacto_68_51 : pairOK_exacto t68 t51 = true :=
  HatP1.exacto_68_51
theorem exacto_68_52 : pairOK_exacto t68 t52 = true :=
  HatP1.exacto_68_52
theorem exacto_68_53 : pairOK_exacto t68 t53 = true :=
  HatP1.exacto_68_53
theorem exacto_68_54 : pairOK_exacto t68 t54 = true :=
  HatP1.exacto_68_54
theorem exacto_68_55 : pairOK_exacto t68 t55 = true :=
  HatP1.exacto_68_55
theorem exacto_68_56 : pairOK_exacto t68 t56 = true :=
  HatP1.exacto_68_56
theorem exacto_68_58 : pairOK_exacto t68 t58 = true :=
  HatP1.exacto_68_58
theorem exacto_68_59 : pairOK_exacto t68 t59 = true :=
  HatP1.exacto_68_59
theorem exacto_68_60 : pairOK_exacto t68 t60 = true :=
  HatP1.exacto_68_60
theorem exacto_68_61 : pairOK_exacto t68 t61 = true :=
  HatP1.exacto_68_61
theorem exacto_68_62 : pairOK_exacto t68 t62 = true :=
  HatP1.exacto_68_62
theorem exacto_68_63 : pairOK_exacto t68 t63 = true :=
  HatP1.exacto_68_63
theorem exacto_68_64 : pairOK_exacto t68 t64 = true :=
  HatP1.exacto_68_64
theorem exacto_68_65 : pairOK_exacto t68 t65 = true :=
  HatP1.exacto_68_65
theorem exacto_68_66 : pairOK_exacto t68 t66 = true :=
  HatP1.exacto_68_66
theorem exacto_68_67 : pairOK_exacto t68 t67 = true :=
  HatP1.exacto_68_67
theorem exacto_68_69 : pairOK_exacto t68 t69 = true :=
  HatP1.exacto_68_69
theorem exacto_68_70 : pairOK_exacto t68 t70 = true :=
  HatP1.exacto_68_70
theorem exacto_68_71 : pairOK_exacto t68 t71 = true :=
  HatP1.exacto_68_71
theorem exacto_68_72 : pairOK_exacto t68 t72 = true :=
  HatP1.exacto_68_72
theorem exacto_68_73 : pairOK_exacto t68 t73 = true :=
  HatP1.exacto_68_73
theorem exacto_68_74 : pairOK_exacto t68 t74 = true :=
  HatP1.exacto_68_74
theorem exacto_68_75 : pairOK_exacto t68 t75 = true :=
  HatP1.exacto_68_75
theorem exacto_68_76 : pairOK_exacto t68 t76 = true :=
  HatP1.exacto_68_76
theorem exacto_69_0 : pairOK_exacto t69 t0 = true :=
  HatP1.exacto_69_0
theorem exacto_69_1 : pairOK_exacto t69 t1 = true :=
  HatP1.exacto_69_1
theorem exacto_69_2 : pairOK_exacto t69 t2 = true :=
  HatP1.exacto_69_2
theorem exacto_69_3 : pairOK_exacto t69 t3 = true :=
  HatP1.exacto_69_3
theorem exacto_69_4 : pairOK_exacto t69 t4 = true :=
  HatP1.exacto_69_4
theorem exacto_69_5 : pairOK_exacto t69 t5 = true :=
  HatP1.exacto_69_5
theorem exacto_69_6 : pairOK_exacto t69 t6 = true :=
  HatP1.exacto_69_6
theorem exacto_69_7 : pairOK_exacto t69 t7 = true :=
  HatP1.exacto_69_7
theorem exacto_69_8 : pairOK_exacto t69 t8 = true :=
  HatP1.exacto_69_8
theorem exacto_69_9 : pairOK_exacto t69 t9 = true :=
  HatP1.exacto_69_9
theorem exacto_69_10 : pairOK_exacto t69 t10 = true :=
  HatP1.exacto_69_10
theorem exacto_69_11 : pairOK_exacto t69 t11 = true :=
  HatP1.exacto_69_11
theorem exacto_69_12 : pairOK_exacto t69 t12 = true :=
  HatP1.exacto_69_12
theorem exacto_69_13 : pairOK_exacto t69 t13 = true :=
  HatP1.exacto_69_13
theorem exacto_69_14 : pairOK_exacto t69 t14 = true :=
  HatP1.exacto_69_14
theorem exacto_69_15 : pairOK_exacto t69 t15 = true :=
  HatP1.exacto_69_15
theorem exacto_69_16 : pairOK_exacto t69 t16 = true :=
  HatP1.exacto_69_16
theorem exacto_69_17 : pairOK_exacto t69 t17 = true :=
  HatP1.exacto_69_17
theorem exacto_69_18 : pairOK_exacto t69 t18 = true :=
  HatP1.exacto_69_18
theorem exacto_69_19 : pairOK_exacto t69 t19 = true :=
  HatP1.exacto_69_19
theorem exacto_69_20 : pairOK_exacto t69 t20 = true :=
  HatP1.exacto_69_20
theorem exacto_69_21 : pairOK_exacto t69 t21 = true :=
  HatP1.exacto_69_21
theorem exacto_69_22 : pairOK_exacto t69 t22 = true :=
  HatP1.exacto_69_22
theorem exacto_69_23 : pairOK_exacto t69 t23 = true :=
  HatP1.exacto_69_23
theorem exacto_69_24 : pairOK_exacto t69 t24 = true :=
  HatP1.exacto_69_24
theorem exacto_69_25 : pairOK_exacto t69 t25 = true :=
  HatP1.exacto_69_25
theorem exacto_69_26 : pairOK_exacto t69 t26 = true :=
  HatP1.exacto_69_26
theorem exacto_69_27 : pairOK_exacto t69 t27 = true :=
  HatP1.exacto_69_27
theorem exacto_69_28 : pairOK_exacto t69 t28 = true :=
  HatP1.exacto_69_28
theorem exacto_69_29 : pairOK_exacto t69 t29 = true :=
  HatP1.exacto_69_29
theorem exacto_69_30 : pairOK_exacto t69 t30 = true :=
  HatP1.exacto_69_30
theorem exacto_69_31 : pairOK_exacto t69 t31 = true :=
  HatP1.exacto_69_31
theorem exacto_69_32 : pairOK_exacto t69 t32 = true :=
  HatP1.exacto_69_32
theorem exacto_69_33 : pairOK_exacto t69 t33 = true :=
  HatP1.exacto_69_33
theorem exacto_69_34 : pairOK_exacto t69 t34 = true :=
  HatP1.exacto_69_34
theorem exacto_69_35 : pairOK_exacto t69 t35 = true :=
  HatP1.exacto_69_35
theorem exacto_69_36 : pairOK_exacto t69 t36 = true :=
  HatP1.exacto_69_36
theorem exacto_69_37 : pairOK_exacto t69 t37 = true :=
  HatP1.exacto_69_37
theorem exacto_69_38 : pairOK_exacto t69 t38 = true :=
  HatP1.exacto_69_38
theorem exacto_69_39 : pairOK_exacto t69 t39 = true :=
  HatP1.exacto_69_39
theorem exacto_69_40 : pairOK_exacto t69 t40 = true :=
  HatP1.exacto_69_40
theorem exacto_69_41 : pairOK_exacto t69 t41 = true :=
  HatP1.exacto_69_41
theorem exacto_69_42 : pairOK_exacto t69 t42 = true :=
  HatP1.exacto_69_42
theorem exacto_69_43 : pairOK_exacto t69 t43 = true :=
  HatP1.exacto_69_43
theorem exacto_69_44 : pairOK_exacto t69 t44 = true :=
  HatP1.exacto_69_44
theorem exacto_69_45 : pairOK_exacto t69 t45 = true :=
  HatP1.exacto_69_45
theorem exacto_69_46 : pairOK_exacto t69 t46 = true :=
  HatP1.exacto_69_46
theorem exacto_69_47 : pairOK_exacto t69 t47 = true :=
  HatP1.exacto_69_47
theorem exacto_69_48 : pairOK_exacto t69 t48 = true :=
  HatP1.exacto_69_48
theorem exacto_69_49 : pairOK_exacto t69 t49 = true :=
  HatP1.exacto_69_49
theorem exacto_69_50 : pairOK_exacto t69 t50 = true :=
  HatP1.exacto_69_50
theorem exacto_69_51 : pairOK_exacto t69 t51 = true :=
  HatP1.exacto_69_51
theorem exacto_69_52 : pairOK_exacto t69 t52 = true :=
  HatP1.exacto_69_52
theorem exacto_69_53 : pairOK_exacto t69 t53 = true :=
  HatP1.exacto_69_53
theorem exacto_69_54 : pairOK_exacto t69 t54 = true :=
  HatP1.exacto_69_54
theorem exacto_69_55 : pairOK_exacto t69 t55 = true :=
  HatP1.exacto_69_55
theorem exacto_69_56 : pairOK_exacto t69 t56 = true :=
  HatP1.exacto_69_56
theorem exacto_69_58 : pairOK_exacto t69 t58 = true :=
  HatP1.exacto_69_58
theorem exacto_69_59 : pairOK_exacto t69 t59 = true :=
  HatP1.exacto_69_59
theorem exacto_69_60 : pairOK_exacto t69 t60 = true :=
  HatP1.exacto_69_60
theorem exacto_69_61 : pairOK_exacto t69 t61 = true :=
  HatP1.exacto_69_61
theorem exacto_69_62 : pairOK_exacto t69 t62 = true :=
  HatP1.exacto_69_62
theorem exacto_69_63 : pairOK_exacto t69 t63 = true :=
  HatP1.exacto_69_63
theorem exacto_69_64 : pairOK_exacto t69 t64 = true :=
  HatP1.exacto_69_64
theorem exacto_69_65 : pairOK_exacto t69 t65 = true :=
  HatP1.exacto_69_65
theorem exacto_69_66 : pairOK_exacto t69 t66 = true :=
  HatP1.exacto_69_66
theorem exacto_69_67 : pairOK_exacto t69 t67 = true :=
  HatP1.exacto_69_67
theorem exacto_69_68 : pairOK_exacto t69 t68 = true :=
  HatP1.exacto_69_68
theorem exacto_69_70 : pairOK_exacto t69 t70 = true :=
  HatP1.exacto_69_70
theorem exacto_69_71 : pairOK_exacto t69 t71 = true :=
  HatP1.exacto_69_71
theorem exacto_69_72 : pairOK_exacto t69 t72 = true :=
  HatP1.exacto_69_72
theorem exacto_69_73 : pairOK_exacto t69 t73 = true :=
  HatP1.exacto_69_73
theorem exacto_69_74 : pairOK_exacto t69 t74 = true :=
  HatP1.exacto_69_74
theorem exacto_69_75 : pairOK_exacto t69 t75 = true :=
  HatP1.exacto_69_75
theorem exacto_69_76 : pairOK_exacto t69 t76 = true :=
  HatP1.exacto_69_76
theorem exacto_70_0 : pairOK_exacto t70 t0 = true :=
  HatP1.exacto_70_0
theorem exacto_70_1 : pairOK_exacto t70 t1 = true :=
  HatP1.exacto_70_1
theorem exacto_70_2 : pairOK_exacto t70 t2 = true :=
  HatP1.exacto_70_2
theorem exacto_70_3 : pairOK_exacto t70 t3 = true :=
  HatP1.exacto_70_3
theorem exacto_70_4 : pairOK_exacto t70 t4 = true :=
  HatP1.exacto_70_4
theorem exacto_70_5 : pairOK_exacto t70 t5 = true :=
  HatP1.exacto_70_5
theorem exacto_70_6 : pairOK_exacto t70 t6 = true :=
  HatP1.exacto_70_6
theorem exacto_70_7 : pairOK_exacto t70 t7 = true :=
  HatP1.exacto_70_7
theorem exacto_70_8 : pairOK_exacto t70 t8 = true :=
  HatP1.exacto_70_8
theorem exacto_70_9 : pairOK_exacto t70 t9 = true :=
  HatP1.exacto_70_9
theorem exacto_70_10 : pairOK_exacto t70 t10 = true :=
  HatP1.exacto_70_10
theorem exacto_70_11 : pairOK_exacto t70 t11 = true :=
  HatP1.exacto_70_11
theorem exacto_70_12 : pairOK_exacto t70 t12 = true :=
  HatP1.exacto_70_12
theorem exacto_70_13 : pairOK_exacto t70 t13 = true :=
  HatP1.exacto_70_13
theorem exacto_70_14 : pairOK_exacto t70 t14 = true :=
  HatP1.exacto_70_14
theorem exacto_70_15 : pairOK_exacto t70 t15 = true :=
  HatP1.exacto_70_15
theorem exacto_70_16 : pairOK_exacto t70 t16 = true :=
  HatP1.exacto_70_16
theorem exacto_70_17 : pairOK_exacto t70 t17 = true :=
  HatP1.exacto_70_17
theorem exacto_70_18 : pairOK_exacto t70 t18 = true :=
  HatP1.exacto_70_18
theorem exacto_70_19 : pairOK_exacto t70 t19 = true :=
  HatP1.exacto_70_19
theorem exacto_70_20 : pairOK_exacto t70 t20 = true :=
  HatP1.exacto_70_20
theorem exacto_70_21 : pairOK_exacto t70 t21 = true :=
  HatP1.exacto_70_21
theorem exacto_70_22 : pairOK_exacto t70 t22 = true :=
  HatP1.exacto_70_22
theorem exacto_70_23 : pairOK_exacto t70 t23 = true :=
  HatP1.exacto_70_23
theorem exacto_70_24 : pairOK_exacto t70 t24 = true :=
  HatP1.exacto_70_24
theorem exacto_70_25 : pairOK_exacto t70 t25 = true :=
  HatP1.exacto_70_25
theorem exacto_70_26 : pairOK_exacto t70 t26 = true :=
  HatP1.exacto_70_26
theorem exacto_70_27 : pairOK_exacto t70 t27 = true :=
  HatP1.exacto_70_27
theorem exacto_70_28 : pairOK_exacto t70 t28 = true :=
  HatP1.exacto_70_28
theorem exacto_70_29 : pairOK_exacto t70 t29 = true :=
  HatP1.exacto_70_29
theorem exacto_70_30 : pairOK_exacto t70 t30 = true :=
  HatP1.exacto_70_30
theorem exacto_70_31 : pairOK_exacto t70 t31 = true :=
  HatP1.exacto_70_31
theorem exacto_70_32 : pairOK_exacto t70 t32 = true :=
  HatP1.exacto_70_32
theorem exacto_70_33 : pairOK_exacto t70 t33 = true :=
  HatP1.exacto_70_33
theorem exacto_70_34 : pairOK_exacto t70 t34 = true :=
  HatP1.exacto_70_34
theorem exacto_70_35 : pairOK_exacto t70 t35 = true :=
  HatP1.exacto_70_35
theorem exacto_70_36 : pairOK_exacto t70 t36 = true :=
  HatP1.exacto_70_36
theorem exacto_70_37 : pairOK_exacto t70 t37 = true :=
  HatP1.exacto_70_37
theorem exacto_70_38 : pairOK_exacto t70 t38 = true :=
  HatP1.exacto_70_38
theorem exacto_70_39 : pairOK_exacto t70 t39 = true :=
  HatP1.exacto_70_39
theorem exacto_70_40 : pairOK_exacto t70 t40 = true :=
  HatP1.exacto_70_40
theorem exacto_70_41 : pairOK_exacto t70 t41 = true :=
  HatP1.exacto_70_41
theorem exacto_70_42 : pairOK_exacto t70 t42 = true :=
  HatP1.exacto_70_42
theorem exacto_70_43 : pairOK_exacto t70 t43 = true :=
  HatP1.exacto_70_43
theorem exacto_70_44 : pairOK_exacto t70 t44 = true :=
  HatP1.exacto_70_44
theorem exacto_70_45 : pairOK_exacto t70 t45 = true :=
  HatP1.exacto_70_45
theorem exacto_70_46 : pairOK_exacto t70 t46 = true :=
  HatP1.exacto_70_46
theorem exacto_70_47 : pairOK_exacto t70 t47 = true :=
  HatP1.exacto_70_47
theorem exacto_70_48 : pairOK_exacto t70 t48 = true :=
  HatP1.exacto_70_48
theorem exacto_70_49 : pairOK_exacto t70 t49 = true :=
  HatP1.exacto_70_49
theorem exacto_70_50 : pairOK_exacto t70 t50 = true :=
  HatP1.exacto_70_50
theorem exacto_70_51 : pairOK_exacto t70 t51 = true :=
  HatP1.exacto_70_51
theorem exacto_70_52 : pairOK_exacto t70 t52 = true :=
  HatP1.exacto_70_52
theorem exacto_70_53 : pairOK_exacto t70 t53 = true :=
  HatP1.exacto_70_53
theorem exacto_70_54 : pairOK_exacto t70 t54 = true :=
  HatP1.exacto_70_54
theorem exacto_70_55 : pairOK_exacto t70 t55 = true :=
  HatP1.exacto_70_55
theorem exacto_70_56 : pairOK_exacto t70 t56 = true :=
  HatP1.exacto_70_56
theorem exacto_70_58 : pairOK_exacto t70 t58 = true :=
  HatP1.exacto_70_58
theorem exacto_70_59 : pairOK_exacto t70 t59 = true :=
  HatP1.exacto_70_59
theorem exacto_70_60 : pairOK_exacto t70 t60 = true :=
  HatP1.exacto_70_60
theorem exacto_70_61 : pairOK_exacto t70 t61 = true :=
  HatP1.exacto_70_61
theorem exacto_70_62 : pairOK_exacto t70 t62 = true :=
  HatP1.exacto_70_62
theorem exacto_70_63 : pairOK_exacto t70 t63 = true :=
  HatP1.exacto_70_63
theorem exacto_70_64 : pairOK_exacto t70 t64 = true :=
  HatP1.exacto_70_64
theorem exacto_70_65 : pairOK_exacto t70 t65 = true :=
  HatP1.exacto_70_65
theorem exacto_70_66 : pairOK_exacto t70 t66 = true :=
  HatP1.exacto_70_66
theorem exacto_70_67 : pairOK_exacto t70 t67 = true :=
  HatP1.exacto_70_67
theorem exacto_70_68 : pairOK_exacto t70 t68 = true :=
  HatP1.exacto_70_68
theorem exacto_70_69 : pairOK_exacto t70 t69 = true :=
  HatP1.exacto_70_69
theorem exacto_70_71 : pairOK_exacto t70 t71 = true :=
  HatP1.exacto_70_71
theorem exacto_70_72 : pairOK_exacto t70 t72 = true :=
  HatP1.exacto_70_72
theorem exacto_70_73 : pairOK_exacto t70 t73 = true :=
  HatP1.exacto_70_73
theorem exacto_70_74 : pairOK_exacto t70 t74 = true :=
  HatP1.exacto_70_74
theorem exacto_70_75 : pairOK_exacto t70 t75 = true :=
  HatP1.exacto_70_75
theorem exacto_70_76 : pairOK_exacto t70 t76 = true :=
  HatP1.exacto_70_76
theorem exacto_71_0 : pairOK_exacto t71 t0 = true :=
  HatP1.exacto_71_0
theorem exacto_71_1 : pairOK_exacto t71 t1 = true :=
  HatP1.exacto_71_1
theorem exacto_71_2 : pairOK_exacto t71 t2 = true :=
  HatP1.exacto_71_2
theorem exacto_71_3 : pairOK_exacto t71 t3 = true :=
  HatP1.exacto_71_3
theorem exacto_71_4 : pairOK_exacto t71 t4 = true :=
  HatP1.exacto_71_4
theorem exacto_71_5 : pairOK_exacto t71 t5 = true :=
  HatP1.exacto_71_5
theorem exacto_71_6 : pairOK_exacto t71 t6 = true :=
  HatP1.exacto_71_6
theorem exacto_71_7 : pairOK_exacto t71 t7 = true :=
  HatP1.exacto_71_7
theorem exacto_71_8 : pairOK_exacto t71 t8 = true :=
  HatP1.exacto_71_8
theorem exacto_71_9 : pairOK_exacto t71 t9 = true :=
  HatP1.exacto_71_9
theorem exacto_71_10 : pairOK_exacto t71 t10 = true :=
  HatP1.exacto_71_10
theorem exacto_71_11 : pairOK_exacto t71 t11 = true :=
  HatP1.exacto_71_11
theorem exacto_71_12 : pairOK_exacto t71 t12 = true :=
  HatP1.exacto_71_12
theorem exacto_71_13 : pairOK_exacto t71 t13 = true :=
  HatP1.exacto_71_13
theorem exacto_71_14 : pairOK_exacto t71 t14 = true :=
  HatP1.exacto_71_14
theorem exacto_71_15 : pairOK_exacto t71 t15 = true :=
  HatP1.exacto_71_15
theorem exacto_71_16 : pairOK_exacto t71 t16 = true :=
  HatP1.exacto_71_16
theorem exacto_71_17 : pairOK_exacto t71 t17 = true :=
  HatP1.exacto_71_17
theorem exacto_71_18 : pairOK_exacto t71 t18 = true :=
  HatP1.exacto_71_18
theorem exacto_71_19 : pairOK_exacto t71 t19 = true :=
  HatP1.exacto_71_19
theorem exacto_71_20 : pairOK_exacto t71 t20 = true :=
  HatP1.exacto_71_20
theorem exacto_71_21 : pairOK_exacto t71 t21 = true :=
  HatP1.exacto_71_21
theorem exacto_71_22 : pairOK_exacto t71 t22 = true :=
  HatP1.exacto_71_22
theorem exacto_71_23 : pairOK_exacto t71 t23 = true :=
  HatP1.exacto_71_23
theorem exacto_71_24 : pairOK_exacto t71 t24 = true :=
  HatP1.exacto_71_24
theorem exacto_71_25 : pairOK_exacto t71 t25 = true :=
  HatP1.exacto_71_25
theorem exacto_71_26 : pairOK_exacto t71 t26 = true :=
  HatP1.exacto_71_26
theorem exacto_71_27 : pairOK_exacto t71 t27 = true :=
  HatP1.exacto_71_27
theorem exacto_71_28 : pairOK_exacto t71 t28 = true :=
  HatP1.exacto_71_28
theorem exacto_71_29 : pairOK_exacto t71 t29 = true :=
  HatP1.exacto_71_29
theorem exacto_71_30 : pairOK_exacto t71 t30 = true :=
  HatP1.exacto_71_30
theorem exacto_71_31 : pairOK_exacto t71 t31 = true :=
  HatP1.exacto_71_31
theorem exacto_71_32 : pairOK_exacto t71 t32 = true :=
  HatP1.exacto_71_32
theorem exacto_71_33 : pairOK_exacto t71 t33 = true :=
  HatP1.exacto_71_33
theorem exacto_71_34 : pairOK_exacto t71 t34 = true :=
  HatP1.exacto_71_34
theorem exacto_71_35 : pairOK_exacto t71 t35 = true :=
  HatP1.exacto_71_35
theorem exacto_71_36 : pairOK_exacto t71 t36 = true :=
  HatP1.exacto_71_36
theorem exacto_71_37 : pairOK_exacto t71 t37 = true :=
  HatP1.exacto_71_37
theorem exacto_71_38 : pairOK_exacto t71 t38 = true :=
  HatP1.exacto_71_38
theorem exacto_71_39 : pairOK_exacto t71 t39 = true :=
  HatP1.exacto_71_39
theorem exacto_71_40 : pairOK_exacto t71 t40 = true :=
  HatP1.exacto_71_40
theorem exacto_71_41 : pairOK_exacto t71 t41 = true :=
  HatP1.exacto_71_41
theorem exacto_71_42 : pairOK_exacto t71 t42 = true :=
  HatP1.exacto_71_42
theorem exacto_71_43 : pairOK_exacto t71 t43 = true :=
  HatP1.exacto_71_43
theorem exacto_71_44 : pairOK_exacto t71 t44 = true :=
  HatP1.exacto_71_44
theorem exacto_71_45 : pairOK_exacto t71 t45 = true :=
  HatP1.exacto_71_45
theorem exacto_71_46 : pairOK_exacto t71 t46 = true :=
  HatP1.exacto_71_46
theorem exacto_71_47 : pairOK_exacto t71 t47 = true :=
  HatP1.exacto_71_47
theorem exacto_71_48 : pairOK_exacto t71 t48 = true :=
  HatP1.exacto_71_48
theorem exacto_71_49 : pairOK_exacto t71 t49 = true :=
  HatP1.exacto_71_49
theorem exacto_71_50 : pairOK_exacto t71 t50 = true :=
  HatP1.exacto_71_50
theorem exacto_71_51 : pairOK_exacto t71 t51 = true :=
  HatP1.exacto_71_51
theorem exacto_71_52 : pairOK_exacto t71 t52 = true :=
  HatP1.exacto_71_52
theorem exacto_71_53 : pairOK_exacto t71 t53 = true :=
  HatP1.exacto_71_53
theorem exacto_71_54 : pairOK_exacto t71 t54 = true :=
  HatP1.exacto_71_54
theorem exacto_71_55 : pairOK_exacto t71 t55 = true :=
  HatP1.exacto_71_55
theorem exacto_71_56 : pairOK_exacto t71 t56 = true :=
  HatP1.exacto_71_56
theorem exacto_71_58 : pairOK_exacto t71 t58 = true :=
  HatP1.exacto_71_58
theorem exacto_71_59 : pairOK_exacto t71 t59 = true :=
  HatP1.exacto_71_59
theorem exacto_71_60 : pairOK_exacto t71 t60 = true :=
  HatP1.exacto_71_60
theorem exacto_71_61 : pairOK_exacto t71 t61 = true :=
  HatP1.exacto_71_61
theorem exacto_71_62 : pairOK_exacto t71 t62 = true :=
  HatP1.exacto_71_62
theorem exacto_71_63 : pairOK_exacto t71 t63 = true :=
  HatP1.exacto_71_63
theorem exacto_71_64 : pairOK_exacto t71 t64 = true :=
  HatP1.exacto_71_64
theorem exacto_71_65 : pairOK_exacto t71 t65 = true :=
  HatP1.exacto_71_65
theorem exacto_71_66 : pairOK_exacto t71 t66 = true :=
  HatP1.exacto_71_66
theorem exacto_71_67 : pairOK_exacto t71 t67 = true :=
  HatP1.exacto_71_67
theorem exacto_71_68 : pairOK_exacto t71 t68 = true :=
  HatP1.exacto_71_68
theorem exacto_71_69 : pairOK_exacto t71 t69 = true :=
  HatP1.exacto_71_69
theorem exacto_71_70 : pairOK_exacto t71 t70 = true :=
  HatP1.exacto_71_70
theorem exacto_71_72 : pairOK_exacto t71 t72 = true :=
  HatP1.exacto_71_72
theorem exacto_71_73 : pairOK_exacto t71 t73 = true :=
  HatP1.exacto_71_73
theorem exacto_71_74 : pairOK_exacto t71 t74 = true :=
  HatP1.exacto_71_74
theorem exacto_71_75 : pairOK_exacto t71 t75 = true :=
  HatP1.exacto_71_75
theorem exacto_71_76 : pairOK_exacto t71 t76 = true :=
  HatP1.exacto_71_76
theorem exacto_72_0 : pairOK_exacto t72 t0 = true :=
  HatP1.exacto_72_0
theorem exacto_72_1 : pairOK_exacto t72 t1 = true :=
  HatP1.exacto_72_1
theorem exacto_72_2 : pairOK_exacto t72 t2 = true :=
  HatP1.exacto_72_2
theorem exacto_72_3 : pairOK_exacto t72 t3 = true :=
  HatP1.exacto_72_3
theorem exacto_72_4 : pairOK_exacto t72 t4 = true :=
  HatP1.exacto_72_4
theorem exacto_72_5 : pairOK_exacto t72 t5 = true :=
  HatP1.exacto_72_5
theorem exacto_72_6 : pairOK_exacto t72 t6 = true :=
  HatP1.exacto_72_6
theorem exacto_72_7 : pairOK_exacto t72 t7 = true :=
  HatP1.exacto_72_7
theorem exacto_72_8 : pairOK_exacto t72 t8 = true :=
  HatP1.exacto_72_8
theorem exacto_72_9 : pairOK_exacto t72 t9 = true :=
  HatP1.exacto_72_9
theorem exacto_72_10 : pairOK_exacto t72 t10 = true :=
  HatP1.exacto_72_10
theorem exacto_72_11 : pairOK_exacto t72 t11 = true :=
  HatP1.exacto_72_11
theorem exacto_72_12 : pairOK_exacto t72 t12 = true :=
  HatP1.exacto_72_12
theorem exacto_72_13 : pairOK_exacto t72 t13 = true :=
  HatP1.exacto_72_13
theorem exacto_72_14 : pairOK_exacto t72 t14 = true :=
  HatP1.exacto_72_14
theorem exacto_72_15 : pairOK_exacto t72 t15 = true :=
  HatP1.exacto_72_15
theorem exacto_72_16 : pairOK_exacto t72 t16 = true :=
  HatP1.exacto_72_16
theorem exacto_72_17 : pairOK_exacto t72 t17 = true :=
  HatP1.exacto_72_17
theorem exacto_72_18 : pairOK_exacto t72 t18 = true :=
  HatP1.exacto_72_18
theorem exacto_72_19 : pairOK_exacto t72 t19 = true :=
  HatP1.exacto_72_19
theorem exacto_72_20 : pairOK_exacto t72 t20 = true :=
  HatP1.exacto_72_20
theorem exacto_72_21 : pairOK_exacto t72 t21 = true :=
  HatP1.exacto_72_21
theorem exacto_72_22 : pairOK_exacto t72 t22 = true :=
  HatP1.exacto_72_22
theorem exacto_72_23 : pairOK_exacto t72 t23 = true :=
  HatP1.exacto_72_23
theorem exacto_72_24 : pairOK_exacto t72 t24 = true :=
  HatP1.exacto_72_24
theorem exacto_72_25 : pairOK_exacto t72 t25 = true :=
  HatP1.exacto_72_25
theorem exacto_72_26 : pairOK_exacto t72 t26 = true :=
  HatP1.exacto_72_26
theorem exacto_72_27 : pairOK_exacto t72 t27 = true :=
  HatP1.exacto_72_27
theorem exacto_72_28 : pairOK_exacto t72 t28 = true :=
  HatP1.exacto_72_28
theorem exacto_72_29 : pairOK_exacto t72 t29 = true :=
  HatP1.exacto_72_29
theorem exacto_72_30 : pairOK_exacto t72 t30 = true :=
  HatP1.exacto_72_30
theorem exacto_72_31 : pairOK_exacto t72 t31 = true :=
  HatP1.exacto_72_31
theorem exacto_72_32 : pairOK_exacto t72 t32 = true :=
  HatP1.exacto_72_32
theorem exacto_72_33 : pairOK_exacto t72 t33 = true :=
  HatP1.exacto_72_33
theorem exacto_72_34 : pairOK_exacto t72 t34 = true :=
  HatP1.exacto_72_34
theorem exacto_72_35 : pairOK_exacto t72 t35 = true :=
  HatP1.exacto_72_35
theorem exacto_72_36 : pairOK_exacto t72 t36 = true :=
  HatP1.exacto_72_36
theorem exacto_72_37 : pairOK_exacto t72 t37 = true :=
  HatP1.exacto_72_37
theorem exacto_72_38 : pairOK_exacto t72 t38 = true :=
  HatP1.exacto_72_38
theorem exacto_72_39 : pairOK_exacto t72 t39 = true :=
  HatP1.exacto_72_39
theorem exacto_72_40 : pairOK_exacto t72 t40 = true :=
  HatP1.exacto_72_40
theorem exacto_72_41 : pairOK_exacto t72 t41 = true :=
  HatP1.exacto_72_41
theorem exacto_72_42 : pairOK_exacto t72 t42 = true :=
  HatP1.exacto_72_42
theorem exacto_72_43 : pairOK_exacto t72 t43 = true :=
  HatP1.exacto_72_43
theorem exacto_72_44 : pairOK_exacto t72 t44 = true :=
  HatP1.exacto_72_44
theorem exacto_72_45 : pairOK_exacto t72 t45 = true :=
  HatP1.exacto_72_45
theorem exacto_72_46 : pairOK_exacto t72 t46 = true :=
  HatP1.exacto_72_46
theorem exacto_72_47 : pairOK_exacto t72 t47 = true :=
  HatP1.exacto_72_47
theorem exacto_72_48 : pairOK_exacto t72 t48 = true :=
  HatP1.exacto_72_48
theorem exacto_72_49 : pairOK_exacto t72 t49 = true :=
  HatP1.exacto_72_49
theorem exacto_72_50 : pairOK_exacto t72 t50 = true :=
  HatP1.exacto_72_50
theorem exacto_72_51 : pairOK_exacto t72 t51 = true :=
  HatP1.exacto_72_51
theorem exacto_72_52 : pairOK_exacto t72 t52 = true :=
  HatP1.exacto_72_52
theorem exacto_72_53 : pairOK_exacto t72 t53 = true :=
  HatP1.exacto_72_53
theorem exacto_72_54 : pairOK_exacto t72 t54 = true :=
  HatP1.exacto_72_54
theorem exacto_72_55 : pairOK_exacto t72 t55 = true :=
  HatP1.exacto_72_55
theorem exacto_72_56 : pairOK_exacto t72 t56 = true :=
  HatP1.exacto_72_56
theorem exacto_72_58 : pairOK_exacto t72 t58 = true :=
  HatP1.exacto_72_58
theorem exacto_72_59 : pairOK_exacto t72 t59 = true :=
  HatP1.exacto_72_59
theorem exacto_72_60 : pairOK_exacto t72 t60 = true :=
  HatP1.exacto_72_60
theorem exacto_72_61 : pairOK_exacto t72 t61 = true :=
  HatP1.exacto_72_61
theorem exacto_72_62 : pairOK_exacto t72 t62 = true :=
  HatP1.exacto_72_62
theorem exacto_72_63 : pairOK_exacto t72 t63 = true :=
  HatP1.exacto_72_63
theorem exacto_72_64 : pairOK_exacto t72 t64 = true :=
  HatP1.exacto_72_64
theorem exacto_72_65 : pairOK_exacto t72 t65 = true :=
  HatP1.exacto_72_65
theorem exacto_72_66 : pairOK_exacto t72 t66 = true :=
  HatP1.exacto_72_66
theorem exacto_72_67 : pairOK_exacto t72 t67 = true :=
  HatP1.exacto_72_67
theorem exacto_72_68 : pairOK_exacto t72 t68 = true :=
  HatP1.exacto_72_68
theorem exacto_72_69 : pairOK_exacto t72 t69 = true :=
  HatP1.exacto_72_69
theorem exacto_72_70 : pairOK_exacto t72 t70 = true :=
  HatP1.exacto_72_70
theorem exacto_72_71 : pairOK_exacto t72 t71 = true :=
  HatP1.exacto_72_71
theorem exacto_72_73 : pairOK_exacto t72 t73 = true :=
  HatP1.exacto_72_73
theorem exacto_72_74 : pairOK_exacto t72 t74 = true :=
  HatP1.exacto_72_74
theorem exacto_72_75 : pairOK_exacto t72 t75 = true :=
  HatP1.exacto_72_75
theorem exacto_72_76 : pairOK_exacto t72 t76 = true :=
  HatP1.exacto_72_76
theorem exacto_73_0 : pairOK_exacto t73 t0 = true :=
  HatP1.exacto_73_0
theorem exacto_73_1 : pairOK_exacto t73 t1 = true :=
  HatP1.exacto_73_1
theorem exacto_73_2 : pairOK_exacto t73 t2 = true :=
  HatP1.exacto_73_2
theorem exacto_73_3 : pairOK_exacto t73 t3 = true :=
  HatP1.exacto_73_3
theorem exacto_73_4 : pairOK_exacto t73 t4 = true :=
  HatP1.exacto_73_4
theorem exacto_73_5 : pairOK_exacto t73 t5 = true :=
  HatP1.exacto_73_5
theorem exacto_73_6 : pairOK_exacto t73 t6 = true :=
  HatP1.exacto_73_6
theorem exacto_73_7 : pairOK_exacto t73 t7 = true :=
  HatP1.exacto_73_7
theorem exacto_73_8 : pairOK_exacto t73 t8 = true :=
  HatP1.exacto_73_8
theorem exacto_73_9 : pairOK_exacto t73 t9 = true :=
  HatP1.exacto_73_9
theorem exacto_73_10 : pairOK_exacto t73 t10 = true :=
  HatP1.exacto_73_10
theorem exacto_73_11 : pairOK_exacto t73 t11 = true :=
  HatP1.exacto_73_11
theorem exacto_73_12 : pairOK_exacto t73 t12 = true :=
  HatP1.exacto_73_12
theorem exacto_73_13 : pairOK_exacto t73 t13 = true :=
  HatP1.exacto_73_13
theorem exacto_73_14 : pairOK_exacto t73 t14 = true :=
  HatP1.exacto_73_14
theorem exacto_73_15 : pairOK_exacto t73 t15 = true :=
  HatP1.exacto_73_15
theorem exacto_73_16 : pairOK_exacto t73 t16 = true :=
  HatP1.exacto_73_16
theorem exacto_73_17 : pairOK_exacto t73 t17 = true :=
  HatP1.exacto_73_17
theorem exacto_73_18 : pairOK_exacto t73 t18 = true :=
  HatP1.exacto_73_18
theorem exacto_73_19 : pairOK_exacto t73 t19 = true :=
  HatP1.exacto_73_19
theorem exacto_73_20 : pairOK_exacto t73 t20 = true :=
  HatP1.exacto_73_20
theorem exacto_73_21 : pairOK_exacto t73 t21 = true :=
  HatP1.exacto_73_21
theorem exacto_73_22 : pairOK_exacto t73 t22 = true :=
  HatP1.exacto_73_22
theorem exacto_73_23 : pairOK_exacto t73 t23 = true :=
  HatP1.exacto_73_23
theorem exacto_73_24 : pairOK_exacto t73 t24 = true :=
  HatP1.exacto_73_24
theorem exacto_73_25 : pairOK_exacto t73 t25 = true :=
  HatP1.exacto_73_25
theorem exacto_73_26 : pairOK_exacto t73 t26 = true :=
  HatP1.exacto_73_26
theorem exacto_73_27 : pairOK_exacto t73 t27 = true :=
  HatP1.exacto_73_27
theorem exacto_73_28 : pairOK_exacto t73 t28 = true :=
  HatP1.exacto_73_28
theorem exacto_73_29 : pairOK_exacto t73 t29 = true :=
  HatP1.exacto_73_29
theorem exacto_73_30 : pairOK_exacto t73 t30 = true :=
  HatP1.exacto_73_30
theorem exacto_73_31 : pairOK_exacto t73 t31 = true :=
  HatP1.exacto_73_31
theorem exacto_73_32 : pairOK_exacto t73 t32 = true :=
  HatP1.exacto_73_32
theorem exacto_73_33 : pairOK_exacto t73 t33 = true :=
  HatP1.exacto_73_33
theorem exacto_73_34 : pairOK_exacto t73 t34 = true :=
  HatP1.exacto_73_34
theorem exacto_73_35 : pairOK_exacto t73 t35 = true :=
  HatP1.exacto_73_35
theorem exacto_73_36 : pairOK_exacto t73 t36 = true :=
  HatP1.exacto_73_36
theorem exacto_73_37 : pairOK_exacto t73 t37 = true :=
  HatP1.exacto_73_37
theorem exacto_73_38 : pairOK_exacto t73 t38 = true :=
  HatP1.exacto_73_38
theorem exacto_73_39 : pairOK_exacto t73 t39 = true :=
  HatP1.exacto_73_39
theorem exacto_73_40 : pairOK_exacto t73 t40 = true :=
  HatP1.exacto_73_40
theorem exacto_73_41 : pairOK_exacto t73 t41 = true :=
  HatP1.exacto_73_41
theorem exacto_73_42 : pairOK_exacto t73 t42 = true :=
  HatP1.exacto_73_42
theorem exacto_73_43 : pairOK_exacto t73 t43 = true :=
  HatP1.exacto_73_43
theorem exacto_73_44 : pairOK_exacto t73 t44 = true :=
  HatP1.exacto_73_44
theorem exacto_73_45 : pairOK_exacto t73 t45 = true :=
  HatP1.exacto_73_45
theorem exacto_73_46 : pairOK_exacto t73 t46 = true :=
  HatP1.exacto_73_46
theorem exacto_73_47 : pairOK_exacto t73 t47 = true :=
  HatP1.exacto_73_47
theorem exacto_73_48 : pairOK_exacto t73 t48 = true :=
  HatP1.exacto_73_48
theorem exacto_73_49 : pairOK_exacto t73 t49 = true :=
  HatP1.exacto_73_49
theorem exacto_73_50 : pairOK_exacto t73 t50 = true :=
  HatP1.exacto_73_50
theorem exacto_73_51 : pairOK_exacto t73 t51 = true :=
  HatP1.exacto_73_51
theorem exacto_73_52 : pairOK_exacto t73 t52 = true :=
  HatP1.exacto_73_52
theorem exacto_73_53 : pairOK_exacto t73 t53 = true :=
  HatP1.exacto_73_53
theorem exacto_73_54 : pairOK_exacto t73 t54 = true :=
  HatP1.exacto_73_54
theorem exacto_73_55 : pairOK_exacto t73 t55 = true :=
  HatP1.exacto_73_55
theorem exacto_73_56 : pairOK_exacto t73 t56 = true :=
  HatP1.exacto_73_56
theorem exacto_73_58 : pairOK_exacto t73 t58 = true :=
  HatP1.exacto_73_58
theorem exacto_73_59 : pairOK_exacto t73 t59 = true :=
  HatP1.exacto_73_59
theorem exacto_73_60 : pairOK_exacto t73 t60 = true :=
  HatP1.exacto_73_60
theorem exacto_73_61 : pairOK_exacto t73 t61 = true :=
  HatP1.exacto_73_61
theorem exacto_73_62 : pairOK_exacto t73 t62 = true :=
  HatP1.exacto_73_62
theorem exacto_73_63 : pairOK_exacto t73 t63 = true :=
  HatP1.exacto_73_63
theorem exacto_73_64 : pairOK_exacto t73 t64 = true :=
  HatP1.exacto_73_64
theorem exacto_73_65 : pairOK_exacto t73 t65 = true :=
  HatP1.exacto_73_65
theorem exacto_73_66 : pairOK_exacto t73 t66 = true :=
  HatP1.exacto_73_66
theorem exacto_73_67 : pairOK_exacto t73 t67 = true :=
  HatP1.exacto_73_67
theorem exacto_73_68 : pairOK_exacto t73 t68 = true :=
  HatP1.exacto_73_68
theorem exacto_73_69 : pairOK_exacto t73 t69 = true :=
  HatP1.exacto_73_69
theorem exacto_73_70 : pairOK_exacto t73 t70 = true :=
  HatP1.exacto_73_70
theorem exacto_73_71 : pairOK_exacto t73 t71 = true :=
  HatP1.exacto_73_71
theorem exacto_73_72 : pairOK_exacto t73 t72 = true :=
  HatP1.exacto_73_72
theorem exacto_73_74 : pairOK_exacto t73 t74 = true :=
  HatP1.exacto_73_74
theorem exacto_73_75 : pairOK_exacto t73 t75 = true :=
  HatP1.exacto_73_75
theorem exacto_73_76 : pairOK_exacto t73 t76 = true :=
  HatP1.exacto_73_76
theorem exacto_74_0 : pairOK_exacto t74 t0 = true :=
  HatP1.exacto_74_0
theorem exacto_74_1 : pairOK_exacto t74 t1 = true :=
  HatP1.exacto_74_1
theorem exacto_74_2 : pairOK_exacto t74 t2 = true :=
  HatP1.exacto_74_2
theorem exacto_74_3 : pairOK_exacto t74 t3 = true :=
  HatP1.exacto_74_3
theorem exacto_74_4 : pairOK_exacto t74 t4 = true :=
  HatP1.exacto_74_4
theorem exacto_74_5 : pairOK_exacto t74 t5 = true :=
  HatP1.exacto_74_5
theorem exacto_74_6 : pairOK_exacto t74 t6 = true :=
  HatP1.exacto_74_6
theorem exacto_74_7 : pairOK_exacto t74 t7 = true :=
  HatP1.exacto_74_7
theorem exacto_74_8 : pairOK_exacto t74 t8 = true :=
  HatP1.exacto_74_8
theorem exacto_74_9 : pairOK_exacto t74 t9 = true :=
  HatP1.exacto_74_9
theorem exacto_74_10 : pairOK_exacto t74 t10 = true :=
  HatP1.exacto_74_10
theorem exacto_74_11 : pairOK_exacto t74 t11 = true :=
  HatP1.exacto_74_11
theorem exacto_74_12 : pairOK_exacto t74 t12 = true :=
  HatP1.exacto_74_12
theorem exacto_74_13 : pairOK_exacto t74 t13 = true :=
  HatP1.exacto_74_13
theorem exacto_74_14 : pairOK_exacto t74 t14 = true :=
  HatP1.exacto_74_14
theorem exacto_74_15 : pairOK_exacto t74 t15 = true :=
  HatP1.exacto_74_15
theorem exacto_74_16 : pairOK_exacto t74 t16 = true :=
  HatP1.exacto_74_16
theorem exacto_74_17 : pairOK_exacto t74 t17 = true :=
  HatP1.exacto_74_17
theorem exacto_74_18 : pairOK_exacto t74 t18 = true :=
  HatP1.exacto_74_18
theorem exacto_74_19 : pairOK_exacto t74 t19 = true :=
  HatP1.exacto_74_19
theorem exacto_74_20 : pairOK_exacto t74 t20 = true :=
  HatP1.exacto_74_20
theorem exacto_74_21 : pairOK_exacto t74 t21 = true :=
  HatP1.exacto_74_21
theorem exacto_74_22 : pairOK_exacto t74 t22 = true :=
  HatP1.exacto_74_22
theorem exacto_74_23 : pairOK_exacto t74 t23 = true :=
  HatP1.exacto_74_23
theorem exacto_74_24 : pairOK_exacto t74 t24 = true :=
  HatP1.exacto_74_24
theorem exacto_74_25 : pairOK_exacto t74 t25 = true :=
  HatP1.exacto_74_25
theorem exacto_74_26 : pairOK_exacto t74 t26 = true :=
  HatP1.exacto_74_26
theorem exacto_74_27 : pairOK_exacto t74 t27 = true :=
  HatP1.exacto_74_27
theorem exacto_74_28 : pairOK_exacto t74 t28 = true :=
  HatP1.exacto_74_28
theorem exacto_74_29 : pairOK_exacto t74 t29 = true :=
  HatP1.exacto_74_29
theorem exacto_74_30 : pairOK_exacto t74 t30 = true :=
  HatP1.exacto_74_30
theorem exacto_74_31 : pairOK_exacto t74 t31 = true :=
  HatP1.exacto_74_31
theorem exacto_74_32 : pairOK_exacto t74 t32 = true :=
  HatP1.exacto_74_32
theorem exacto_74_33 : pairOK_exacto t74 t33 = true :=
  HatP1.exacto_74_33
theorem exacto_74_34 : pairOK_exacto t74 t34 = true :=
  HatP1.exacto_74_34
theorem exacto_74_35 : pairOK_exacto t74 t35 = true :=
  HatP1.exacto_74_35
theorem exacto_74_36 : pairOK_exacto t74 t36 = true :=
  HatP1.exacto_74_36
theorem exacto_74_37 : pairOK_exacto t74 t37 = true :=
  HatP1.exacto_74_37
theorem exacto_74_38 : pairOK_exacto t74 t38 = true :=
  HatP1.exacto_74_38
theorem exacto_74_39 : pairOK_exacto t74 t39 = true :=
  HatP1.exacto_74_39
theorem exacto_74_40 : pairOK_exacto t74 t40 = true :=
  HatP1.exacto_74_40
theorem exacto_74_41 : pairOK_exacto t74 t41 = true :=
  HatP1.exacto_74_41
theorem exacto_74_42 : pairOK_exacto t74 t42 = true :=
  HatP1.exacto_74_42
theorem exacto_74_43 : pairOK_exacto t74 t43 = true :=
  HatP1.exacto_74_43
theorem exacto_74_44 : pairOK_exacto t74 t44 = true :=
  HatP1.exacto_74_44
theorem exacto_74_45 : pairOK_exacto t74 t45 = true :=
  HatP1.exacto_74_45
theorem exacto_74_46 : pairOK_exacto t74 t46 = true :=
  HatP1.exacto_74_46
theorem exacto_74_47 : pairOK_exacto t74 t47 = true :=
  HatP1.exacto_74_47
theorem exacto_74_48 : pairOK_exacto t74 t48 = true :=
  HatP1.exacto_74_48
theorem exacto_74_49 : pairOK_exacto t74 t49 = true :=
  HatP1.exacto_74_49
theorem exacto_74_50 : pairOK_exacto t74 t50 = true :=
  HatP1.exacto_74_50
theorem exacto_74_51 : pairOK_exacto t74 t51 = true :=
  HatP1.exacto_74_51
theorem exacto_74_52 : pairOK_exacto t74 t52 = true :=
  HatP1.exacto_74_52
theorem exacto_74_53 : pairOK_exacto t74 t53 = true :=
  HatP1.exacto_74_53
theorem exacto_74_54 : pairOK_exacto t74 t54 = true :=
  HatP1.exacto_74_54
theorem exacto_74_55 : pairOK_exacto t74 t55 = true :=
  HatP1.exacto_74_55
theorem exacto_74_56 : pairOK_exacto t74 t56 = true :=
  HatP1.exacto_74_56
theorem exacto_74_58 : pairOK_exacto t74 t58 = true :=
  HatP1.exacto_74_58
theorem exacto_74_59 : pairOK_exacto t74 t59 = true :=
  HatP1.exacto_74_59
theorem exacto_74_60 : pairOK_exacto t74 t60 = true :=
  HatP1.exacto_74_60
theorem exacto_74_61 : pairOK_exacto t74 t61 = true :=
  HatP1.exacto_74_61
theorem exacto_74_62 : pairOK_exacto t74 t62 = true :=
  HatP1.exacto_74_62
theorem exacto_74_63 : pairOK_exacto t74 t63 = true :=
  HatP1.exacto_74_63
theorem exacto_74_64 : pairOK_exacto t74 t64 = true :=
  HatP1.exacto_74_64
theorem exacto_74_65 : pairOK_exacto t74 t65 = true :=
  HatP1.exacto_74_65
theorem exacto_74_66 : pairOK_exacto t74 t66 = true :=
  HatP1.exacto_74_66
theorem exacto_74_67 : pairOK_exacto t74 t67 = true :=
  HatP1.exacto_74_67
theorem exacto_74_68 : pairOK_exacto t74 t68 = true :=
  HatP1.exacto_74_68
theorem exacto_74_69 : pairOK_exacto t74 t69 = true :=
  HatP1.exacto_74_69
theorem exacto_74_70 : pairOK_exacto t74 t70 = true :=
  HatP1.exacto_74_70
theorem exacto_74_71 : pairOK_exacto t74 t71 = true :=
  HatP1.exacto_74_71
theorem exacto_74_72 : pairOK_exacto t74 t72 = true :=
  HatP1.exacto_74_72
theorem exacto_74_73 : pairOK_exacto t74 t73 = true :=
  HatP1.exacto_74_73
theorem exacto_74_75 : pairOK_exacto t74 t75 = true :=
  HatP1.exacto_74_75
theorem exacto_74_76 : pairOK_exacto t74 t76 = true :=
  HatP1.exacto_74_76
theorem exacto_75_0 : pairOK_exacto t75 t0 = true :=
  HatP1.exacto_75_0
theorem exacto_75_1 : pairOK_exacto t75 t1 = true :=
  HatP1.exacto_75_1
theorem exacto_75_2 : pairOK_exacto t75 t2 = true :=
  HatP1.exacto_75_2
theorem exacto_75_3 : pairOK_exacto t75 t3 = true :=
  HatP1.exacto_75_3
theorem exacto_75_4 : pairOK_exacto t75 t4 = true :=
  HatP1.exacto_75_4
theorem exacto_75_5 : pairOK_exacto t75 t5 = true :=
  HatP1.exacto_75_5
theorem exacto_75_6 : pairOK_exacto t75 t6 = true :=
  HatP1.exacto_75_6
theorem exacto_75_7 : pairOK_exacto t75 t7 = true :=
  HatP1.exacto_75_7
theorem exacto_75_8 : pairOK_exacto t75 t8 = true :=
  HatP1.exacto_75_8
theorem exacto_75_9 : pairOK_exacto t75 t9 = true :=
  HatP1.exacto_75_9
theorem exacto_75_10 : pairOK_exacto t75 t10 = true :=
  HatP1.exacto_75_10
theorem exacto_75_11 : pairOK_exacto t75 t11 = true :=
  HatP1.exacto_75_11
theorem exacto_75_12 : pairOK_exacto t75 t12 = true :=
  HatP1.exacto_75_12
theorem exacto_75_13 : pairOK_exacto t75 t13 = true :=
  HatP1.exacto_75_13
theorem exacto_75_14 : pairOK_exacto t75 t14 = true :=
  HatP1.exacto_75_14
theorem exacto_75_15 : pairOK_exacto t75 t15 = true :=
  HatP1.exacto_75_15
theorem exacto_75_16 : pairOK_exacto t75 t16 = true :=
  HatP1.exacto_75_16
theorem exacto_75_17 : pairOK_exacto t75 t17 = true :=
  HatP1.exacto_75_17
theorem exacto_75_18 : pairOK_exacto t75 t18 = true :=
  HatP1.exacto_75_18
theorem exacto_75_19 : pairOK_exacto t75 t19 = true :=
  HatP1.exacto_75_19
theorem exacto_75_20 : pairOK_exacto t75 t20 = true :=
  HatP1.exacto_75_20
theorem exacto_75_21 : pairOK_exacto t75 t21 = true :=
  HatP1.exacto_75_21
theorem exacto_75_22 : pairOK_exacto t75 t22 = true :=
  HatP1.exacto_75_22
theorem exacto_75_23 : pairOK_exacto t75 t23 = true :=
  HatP1.exacto_75_23
theorem exacto_75_24 : pairOK_exacto t75 t24 = true :=
  HatP1.exacto_75_24
theorem exacto_75_25 : pairOK_exacto t75 t25 = true :=
  HatP1.exacto_75_25
theorem exacto_75_26 : pairOK_exacto t75 t26 = true :=
  HatP1.exacto_75_26
theorem exacto_75_27 : pairOK_exacto t75 t27 = true :=
  HatP1.exacto_75_27
theorem exacto_75_28 : pairOK_exacto t75 t28 = true :=
  HatP1.exacto_75_28
theorem exacto_75_29 : pairOK_exacto t75 t29 = true :=
  HatP1.exacto_75_29
theorem exacto_75_30 : pairOK_exacto t75 t30 = true :=
  HatP1.exacto_75_30
theorem exacto_75_31 : pairOK_exacto t75 t31 = true :=
  HatP1.exacto_75_31
theorem exacto_75_32 : pairOK_exacto t75 t32 = true :=
  HatP1.exacto_75_32
theorem exacto_75_33 : pairOK_exacto t75 t33 = true :=
  HatP1.exacto_75_33
theorem exacto_75_34 : pairOK_exacto t75 t34 = true :=
  HatP1.exacto_75_34
theorem exacto_75_35 : pairOK_exacto t75 t35 = true :=
  HatP1.exacto_75_35
theorem exacto_75_36 : pairOK_exacto t75 t36 = true :=
  HatP1.exacto_75_36
theorem exacto_75_37 : pairOK_exacto t75 t37 = true :=
  HatP1.exacto_75_37
theorem exacto_75_38 : pairOK_exacto t75 t38 = true :=
  HatP1.exacto_75_38
theorem exacto_75_39 : pairOK_exacto t75 t39 = true :=
  HatP1.exacto_75_39
theorem exacto_75_40 : pairOK_exacto t75 t40 = true :=
  HatP1.exacto_75_40
theorem exacto_75_41 : pairOK_exacto t75 t41 = true :=
  HatP1.exacto_75_41
theorem exacto_75_42 : pairOK_exacto t75 t42 = true :=
  HatP1.exacto_75_42
theorem exacto_75_43 : pairOK_exacto t75 t43 = true :=
  HatP1.exacto_75_43
theorem exacto_75_44 : pairOK_exacto t75 t44 = true :=
  HatP1.exacto_75_44
theorem exacto_75_45 : pairOK_exacto t75 t45 = true :=
  HatP1.exacto_75_45
theorem exacto_75_46 : pairOK_exacto t75 t46 = true :=
  HatP1.exacto_75_46
theorem exacto_75_47 : pairOK_exacto t75 t47 = true :=
  HatP1.exacto_75_47
theorem exacto_75_48 : pairOK_exacto t75 t48 = true :=
  HatP1.exacto_75_48
theorem exacto_75_49 : pairOK_exacto t75 t49 = true :=
  HatP1.exacto_75_49
theorem exacto_75_50 : pairOK_exacto t75 t50 = true :=
  HatP1.exacto_75_50
theorem exacto_75_51 : pairOK_exacto t75 t51 = true :=
  HatP1.exacto_75_51
theorem exacto_75_52 : pairOK_exacto t75 t52 = true :=
  HatP1.exacto_75_52
theorem exacto_75_53 : pairOK_exacto t75 t53 = true :=
  HatP1.exacto_75_53
theorem exacto_75_54 : pairOK_exacto t75 t54 = true :=
  HatP1.exacto_75_54
theorem exacto_75_55 : pairOK_exacto t75 t55 = true :=
  HatP1.exacto_75_55
theorem exacto_75_56 : pairOK_exacto t75 t56 = true :=
  HatP1.exacto_75_56
theorem exacto_75_58 : pairOK_exacto t75 t58 = true :=
  HatP1.exacto_75_58
theorem exacto_75_59 : pairOK_exacto t75 t59 = true :=
  HatP1.exacto_75_59
theorem exacto_75_60 : pairOK_exacto t75 t60 = true :=
  HatP1.exacto_75_60
theorem exacto_75_61 : pairOK_exacto t75 t61 = true :=
  HatP1.exacto_75_61
theorem exacto_75_62 : pairOK_exacto t75 t62 = true :=
  HatP1.exacto_75_62
theorem exacto_75_63 : pairOK_exacto t75 t63 = true :=
  HatP1.exacto_75_63
theorem exacto_75_64 : pairOK_exacto t75 t64 = true :=
  HatP1.exacto_75_64
theorem exacto_75_65 : pairOK_exacto t75 t65 = true :=
  HatP1.exacto_75_65
theorem exacto_75_66 : pairOK_exacto t75 t66 = true :=
  HatP1.exacto_75_66
theorem exacto_75_67 : pairOK_exacto t75 t67 = true :=
  HatP1.exacto_75_67
theorem exacto_75_68 : pairOK_exacto t75 t68 = true :=
  HatP1.exacto_75_68
theorem exacto_75_69 : pairOK_exacto t75 t69 = true :=
  HatP1.exacto_75_69
theorem exacto_75_70 : pairOK_exacto t75 t70 = true :=
  HatP1.exacto_75_70
theorem exacto_75_71 : pairOK_exacto t75 t71 = true :=
  HatP1.exacto_75_71
theorem exacto_75_72 : pairOK_exacto t75 t72 = true :=
  HatP1.exacto_75_72
theorem exacto_75_73 : pairOK_exacto t75 t73 = true :=
  HatP1.exacto_75_73
theorem exacto_75_74 : pairOK_exacto t75 t74 = true :=
  HatP1.exacto_75_74
theorem exacto_75_76 : pairOK_exacto t75 t76 = true :=
  HatP1.exacto_75_76
theorem exacto_76_0 : pairOK_exacto t76 t0 = true :=
  HatP1.exacto_76_0
theorem exacto_76_1 : pairOK_exacto t76 t1 = true :=
  HatP1.exacto_76_1
theorem exacto_76_2 : pairOK_exacto t76 t2 = true :=
  HatP1.exacto_76_2
theorem exacto_76_3 : pairOK_exacto t76 t3 = true :=
  HatP1.exacto_76_3
theorem exacto_76_4 : pairOK_exacto t76 t4 = true :=
  HatP1.exacto_76_4
theorem exacto_76_5 : pairOK_exacto t76 t5 = true :=
  HatP1.exacto_76_5
theorem exacto_76_6 : pairOK_exacto t76 t6 = true :=
  HatP1.exacto_76_6
theorem exacto_76_7 : pairOK_exacto t76 t7 = true :=
  HatP1.exacto_76_7
theorem exacto_76_8 : pairOK_exacto t76 t8 = true :=
  HatP1.exacto_76_8
theorem exacto_76_9 : pairOK_exacto t76 t9 = true :=
  HatP1.exacto_76_9
theorem exacto_76_10 : pairOK_exacto t76 t10 = true :=
  HatP1.exacto_76_10
theorem exacto_76_11 : pairOK_exacto t76 t11 = true :=
  HatP1.exacto_76_11
theorem exacto_76_12 : pairOK_exacto t76 t12 = true :=
  HatP1.exacto_76_12
theorem exacto_76_13 : pairOK_exacto t76 t13 = true :=
  HatP1.exacto_76_13
theorem exacto_76_14 : pairOK_exacto t76 t14 = true :=
  HatP1.exacto_76_14
theorem exacto_76_15 : pairOK_exacto t76 t15 = true :=
  HatP1.exacto_76_15
theorem exacto_76_16 : pairOK_exacto t76 t16 = true :=
  HatP1.exacto_76_16
theorem exacto_76_17 : pairOK_exacto t76 t17 = true :=
  HatP1.exacto_76_17
theorem exacto_76_18 : pairOK_exacto t76 t18 = true :=
  HatP1.exacto_76_18
theorem exacto_76_19 : pairOK_exacto t76 t19 = true :=
  HatP1.exacto_76_19
theorem exacto_76_20 : pairOK_exacto t76 t20 = true :=
  HatP1.exacto_76_20
theorem exacto_76_21 : pairOK_exacto t76 t21 = true :=
  HatP1.exacto_76_21
theorem exacto_76_22 : pairOK_exacto t76 t22 = true :=
  HatP1.exacto_76_22
theorem exacto_76_23 : pairOK_exacto t76 t23 = true :=
  HatP1.exacto_76_23
theorem exacto_76_24 : pairOK_exacto t76 t24 = true :=
  HatP1.exacto_76_24
theorem exacto_76_25 : pairOK_exacto t76 t25 = true :=
  HatP1.exacto_76_25
theorem exacto_76_26 : pairOK_exacto t76 t26 = true :=
  HatP1.exacto_76_26
theorem exacto_76_27 : pairOK_exacto t76 t27 = true :=
  HatP1.exacto_76_27
theorem exacto_76_28 : pairOK_exacto t76 t28 = true :=
  HatP1.exacto_76_28
theorem exacto_76_29 : pairOK_exacto t76 t29 = true :=
  HatP1.exacto_76_29
theorem exacto_76_30 : pairOK_exacto t76 t30 = true :=
  HatP1.exacto_76_30
theorem exacto_76_31 : pairOK_exacto t76 t31 = true :=
  HatP1.exacto_76_31
theorem exacto_76_32 : pairOK_exacto t76 t32 = true :=
  HatP1.exacto_76_32
theorem exacto_76_33 : pairOK_exacto t76 t33 = true :=
  HatP1.exacto_76_33
theorem exacto_76_34 : pairOK_exacto t76 t34 = true :=
  HatP1.exacto_76_34
theorem exacto_76_35 : pairOK_exacto t76 t35 = true :=
  HatP1.exacto_76_35
theorem exacto_76_36 : pairOK_exacto t76 t36 = true :=
  HatP1.exacto_76_36
theorem exacto_76_37 : pairOK_exacto t76 t37 = true :=
  HatP1.exacto_76_37
theorem exacto_76_38 : pairOK_exacto t76 t38 = true :=
  HatP1.exacto_76_38
theorem exacto_76_39 : pairOK_exacto t76 t39 = true :=
  HatP1.exacto_76_39
theorem exacto_76_40 : pairOK_exacto t76 t40 = true :=
  HatP1.exacto_76_40
theorem exacto_76_41 : pairOK_exacto t76 t41 = true :=
  HatP1.exacto_76_41
theorem exacto_76_42 : pairOK_exacto t76 t42 = true :=
  HatP1.exacto_76_42
theorem exacto_76_43 : pairOK_exacto t76 t43 = true :=
  HatP1.exacto_76_43
theorem exacto_76_44 : pairOK_exacto t76 t44 = true :=
  HatP1.exacto_76_44
theorem exacto_76_45 : pairOK_exacto t76 t45 = true :=
  HatP1.exacto_76_45
theorem exacto_76_46 : pairOK_exacto t76 t46 = true :=
  HatP1.exacto_76_46
theorem exacto_76_47 : pairOK_exacto t76 t47 = true :=
  HatP1.exacto_76_47
theorem exacto_76_48 : pairOK_exacto t76 t48 = true :=
  HatP1.exacto_76_48
theorem exacto_76_49 : pairOK_exacto t76 t49 = true :=
  HatP1.exacto_76_49
theorem exacto_76_50 : pairOK_exacto t76 t50 = true :=
  HatP1.exacto_76_50
theorem exacto_76_51 : pairOK_exacto t76 t51 = true :=
  HatP1.exacto_76_51
theorem exacto_76_52 : pairOK_exacto t76 t52 = true :=
  HatP1.exacto_76_52
theorem exacto_76_53 : pairOK_exacto t76 t53 = true :=
  HatP1.exacto_76_53
theorem exacto_76_54 : pairOK_exacto t76 t54 = true :=
  HatP1.exacto_76_54
theorem exacto_76_55 : pairOK_exacto t76 t55 = true :=
  HatP1.exacto_76_55
theorem exacto_76_56 : pairOK_exacto t76 t56 = true :=
  HatP1.exacto_76_56
theorem exacto_76_58 : pairOK_exacto t76 t58 = true :=
  HatP1.exacto_76_58
theorem exacto_76_59 : pairOK_exacto t76 t59 = true :=
  HatP1.exacto_76_59
theorem exacto_76_60 : pairOK_exacto t76 t60 = true :=
  HatP1.exacto_76_60
theorem exacto_76_61 : pairOK_exacto t76 t61 = true :=
  HatP1.exacto_76_61
theorem exacto_76_62 : pairOK_exacto t76 t62 = true :=
  HatP1.exacto_76_62
theorem exacto_76_63 : pairOK_exacto t76 t63 = true :=
  HatP1.exacto_76_63
theorem exacto_76_64 : pairOK_exacto t76 t64 = true :=
  HatP1.exacto_76_64
theorem exacto_76_65 : pairOK_exacto t76 t65 = true :=
  HatP1.exacto_76_65
theorem exacto_76_66 : pairOK_exacto t76 t66 = true :=
  HatP1.exacto_76_66
theorem exacto_76_67 : pairOK_exacto t76 t67 = true :=
  HatP1.exacto_76_67
theorem exacto_76_68 : pairOK_exacto t76 t68 = true :=
  HatP1.exacto_76_68
theorem exacto_76_69 : pairOK_exacto t76 t69 = true :=
  HatP1.exacto_76_69
theorem exacto_76_70 : pairOK_exacto t76 t70 = true :=
  HatP1.exacto_76_70
theorem exacto_76_71 : pairOK_exacto t76 t71 = true :=
  HatP1.exacto_76_71
theorem exacto_76_72 : pairOK_exacto t76 t72 = true :=
  HatP1.exacto_76_72
theorem exacto_76_73 : pairOK_exacto t76 t73 = true :=
  HatP1.exacto_76_73
theorem exacto_76_74 : pairOK_exacto t76 t74 = true :=
  HatP1.exacto_76_74
theorem exacto_76_75 : pairOK_exacto t76 t75 = true :=
  HatP1.exacto_76_75

-- 152 parejas nuevas con la ficha 57

theorem h14exacto_57_0 : pairOK_exacto u57 t0 = true := by decide
theorem h14exacto_0_57 : pairOK_exacto t0 u57 = true := by decide
theorem h14exacto_57_1 : pairOK_exacto u57 t1 = true := by decide
theorem h14exacto_1_57 : pairOK_exacto t1 u57 = true := by decide
theorem h14exacto_57_2 : pairOK_exacto u57 t2 = true := by decide
theorem h14exacto_2_57 : pairOK_exacto t2 u57 = true := by decide
theorem h14exacto_57_3 : pairOK_exacto u57 t3 = true := by decide
theorem h14exacto_3_57 : pairOK_exacto t3 u57 = true := by decide
theorem h14exacto_57_4 : pairOK_exacto u57 t4 = true := by decide
theorem h14exacto_4_57 : pairOK_exacto t4 u57 = true := by decide
theorem h14exacto_57_5 : pairOK_exacto u57 t5 = true := by decide
theorem h14exacto_5_57 : pairOK_exacto t5 u57 = true := by decide
theorem h14exacto_57_6 : pairOK_exacto u57 t6 = true := by decide
theorem h14exacto_6_57 : pairOK_exacto t6 u57 = true := by decide
theorem h14exacto_57_7 : pairOK_exacto u57 t7 = true := by decide
theorem h14exacto_7_57 : pairOK_exacto t7 u57 = true := by decide
theorem h14exacto_57_8 : pairOK_exacto u57 t8 = true := by decide
theorem h14exacto_8_57 : pairOK_exacto t8 u57 = true := by decide
theorem h14exacto_57_9 : pairOK_exacto u57 t9 = true := by decide
theorem h14exacto_9_57 : pairOK_exacto t9 u57 = true := by decide
theorem h14exacto_57_10 : pairOK_exacto u57 t10 = true := by decide
theorem h14exacto_10_57 : pairOK_exacto t10 u57 = true := by decide
theorem h14exacto_57_11 : pairOK_exacto u57 t11 = true := by decide
theorem h14exacto_11_57 : pairOK_exacto t11 u57 = true := by decide
theorem h14exacto_57_12 : pairOK_exacto u57 t12 = true := by decide
theorem h14exacto_12_57 : pairOK_exacto t12 u57 = true := by decide
theorem h14exacto_57_13 : pairOK_exacto u57 t13 = true := by decide
theorem h14exacto_13_57 : pairOK_exacto t13 u57 = true := by decide
theorem h14exacto_57_14 : pairOK_exacto u57 t14 = true := by decide
theorem h14exacto_14_57 : pairOK_exacto t14 u57 = true := by decide
theorem h14exacto_57_15 : pairOK_exacto u57 t15 = true := by decide
theorem h14exacto_15_57 : pairOK_exacto t15 u57 = true := by decide
theorem h14exacto_57_16 : pairOK_exacto u57 t16 = true := by decide
theorem h14exacto_16_57 : pairOK_exacto t16 u57 = true := by decide
theorem h14exacto_57_17 : pairOK_exacto u57 t17 = true := by decide
theorem h14exacto_17_57 : pairOK_exacto t17 u57 = true := by decide
theorem h14exacto_57_18 : pairOK_exacto u57 t18 = true := by decide
theorem h14exacto_18_57 : pairOK_exacto t18 u57 = true := by decide
theorem h14exacto_57_19 : pairOK_exacto u57 t19 = true := by decide
theorem h14exacto_19_57 : pairOK_exacto t19 u57 = true := by decide
theorem h14exacto_57_20 : pairOK_exacto u57 t20 = true := by decide
theorem h14exacto_20_57 : pairOK_exacto t20 u57 = true := by decide
theorem h14exacto_57_21 : pairOK_exacto u57 t21 = true := by decide
theorem h14exacto_21_57 : pairOK_exacto t21 u57 = true := by decide
theorem h14exacto_57_22 : pairOK_exacto u57 t22 = true := by decide
theorem h14exacto_22_57 : pairOK_exacto t22 u57 = true := by decide
theorem h14exacto_57_23 : pairOK_exacto u57 t23 = true := by decide
theorem h14exacto_23_57 : pairOK_exacto t23 u57 = true := by decide
theorem h14exacto_57_24 : pairOK_exacto u57 t24 = true := by decide
theorem h14exacto_24_57 : pairOK_exacto t24 u57 = true := by decide
theorem h14exacto_57_25 : pairOK_exacto u57 t25 = true := by decide
theorem h14exacto_25_57 : pairOK_exacto t25 u57 = true := by decide
theorem h14exacto_57_26 : pairOK_exacto u57 t26 = true := by decide
theorem h14exacto_26_57 : pairOK_exacto t26 u57 = true := by decide
theorem h14exacto_57_27 : pairOK_exacto u57 t27 = true := by decide
theorem h14exacto_27_57 : pairOK_exacto t27 u57 = true := by decide
theorem h14exacto_57_28 : pairOK_exacto u57 t28 = true := by decide
theorem h14exacto_28_57 : pairOK_exacto t28 u57 = true := by decide
theorem h14exacto_57_29 : pairOK_exacto u57 t29 = true := by decide
theorem h14exacto_29_57 : pairOK_exacto t29 u57 = true := by decide
theorem h14exacto_57_30 : pairOK_exacto u57 t30 = true := by decide
theorem h14exacto_30_57 : pairOK_exacto t30 u57 = true := by decide
theorem h14exacto_57_31 : pairOK_exacto u57 t31 = true := by decide
theorem h14exacto_31_57 : pairOK_exacto t31 u57 = true := by decide
theorem h14exacto_57_32 : pairOK_exacto u57 t32 = true := by decide
theorem h14exacto_32_57 : pairOK_exacto t32 u57 = true := by decide
theorem h14exacto_57_33 : pairOK_exacto u57 t33 = true := by decide
theorem h14exacto_33_57 : pairOK_exacto t33 u57 = true := by decide
theorem h14exacto_57_34 : pairOK_exacto u57 t34 = true := by decide
theorem h14exacto_34_57 : pairOK_exacto t34 u57 = true := by decide
theorem h14exacto_57_35 : pairOK_exacto u57 t35 = true := by decide
theorem h14exacto_35_57 : pairOK_exacto t35 u57 = true := by decide
theorem h14exacto_57_36 : pairOK_exacto u57 t36 = true := by decide
theorem h14exacto_36_57 : pairOK_exacto t36 u57 = true := by decide
theorem h14exacto_57_37 : pairOK_exacto u57 t37 = true := by decide
theorem h14exacto_37_57 : pairOK_exacto t37 u57 = true := by decide
theorem h14exacto_57_38 : pairOK_exacto u57 t38 = true := by decide
theorem h14exacto_38_57 : pairOK_exacto t38 u57 = true := by decide
theorem h14exacto_57_39 : pairOK_exacto u57 t39 = true := by decide
theorem h14exacto_39_57 : pairOK_exacto t39 u57 = true := by decide
theorem h14exacto_57_40 : pairOK_exacto u57 t40 = true := by decide
theorem h14exacto_40_57 : pairOK_exacto t40 u57 = true := by decide
theorem h14exacto_57_41 : pairOK_exacto u57 t41 = true := by decide
theorem h14exacto_41_57 : pairOK_exacto t41 u57 = true := by decide
theorem h14exacto_57_42 : pairOK_exacto u57 t42 = true := by decide
theorem h14exacto_42_57 : pairOK_exacto t42 u57 = true := by decide
theorem h14exacto_57_43 : pairOK_exacto u57 t43 = true := by decide
theorem h14exacto_43_57 : pairOK_exacto t43 u57 = true := by decide
theorem h14exacto_57_44 : pairOK_exacto u57 t44 = true := by decide
theorem h14exacto_44_57 : pairOK_exacto t44 u57 = true := by decide
theorem h14exacto_57_45 : pairOK_exacto u57 t45 = true := by decide
theorem h14exacto_45_57 : pairOK_exacto t45 u57 = true := by decide
theorem h14exacto_57_46 : pairOK_exacto u57 t46 = true := by decide
theorem h14exacto_46_57 : pairOK_exacto t46 u57 = true := by decide
theorem h14exacto_57_47 : pairOK_exacto u57 t47 = true := by decide
theorem h14exacto_47_57 : pairOK_exacto t47 u57 = true := by decide
theorem h14exacto_57_48 : pairOK_exacto u57 t48 = true := by decide
theorem h14exacto_48_57 : pairOK_exacto t48 u57 = true := by decide
theorem h14exacto_57_49 : pairOK_exacto u57 t49 = true := by decide
theorem h14exacto_49_57 : pairOK_exacto t49 u57 = true := by decide
theorem h14exacto_57_50 : pairOK_exacto u57 t50 = true := by decide
theorem h14exacto_50_57 : pairOK_exacto t50 u57 = true := by decide
theorem h14exacto_57_51 : pairOK_exacto u57 t51 = true := by decide
theorem h14exacto_51_57 : pairOK_exacto t51 u57 = true := by decide
theorem h14exacto_57_52 : pairOK_exacto u57 t52 = true := by decide
theorem h14exacto_52_57 : pairOK_exacto t52 u57 = true := by decide
theorem h14exacto_57_53 : pairOK_exacto u57 t53 = true := by decide
theorem h14exacto_53_57 : pairOK_exacto t53 u57 = true := by decide
theorem h14exacto_57_54 : pairOK_exacto u57 t54 = true := by decide
theorem h14exacto_54_57 : pairOK_exacto t54 u57 = true := by decide
theorem h14exacto_57_55 : pairOK_exacto u57 t55 = true := by decide
theorem h14exacto_55_57 : pairOK_exacto t55 u57 = true := by decide
theorem h14exacto_57_56 : pairOK_exacto u57 t56 = true := by decide
theorem h14exacto_56_57 : pairOK_exacto t56 u57 = true := by decide
theorem h14exacto_57_58 : pairOK_exacto u57 t58 = true := by decide
theorem h14exacto_58_57 : pairOK_exacto t58 u57 = true := by decide
theorem h14exacto_57_59 : pairOK_exacto u57 t59 = true := by decide
theorem h14exacto_59_57 : pairOK_exacto t59 u57 = true := by decide
theorem h14exacto_57_60 : pairOK_exacto u57 t60 = true := by decide
theorem h14exacto_60_57 : pairOK_exacto t60 u57 = true := by decide
theorem h14exacto_57_61 : pairOK_exacto u57 t61 = true := by decide
theorem h14exacto_61_57 : pairOK_exacto t61 u57 = true := by decide
theorem h14exacto_57_62 : pairOK_exacto u57 t62 = true := by decide
theorem h14exacto_62_57 : pairOK_exacto t62 u57 = true := by decide
theorem h14exacto_57_63 : pairOK_exacto u57 t63 = true := by decide
theorem h14exacto_63_57 : pairOK_exacto t63 u57 = true := by decide
theorem h14exacto_57_64 : pairOK_exacto u57 t64 = true := by decide
theorem h14exacto_64_57 : pairOK_exacto t64 u57 = true := by decide
theorem h14exacto_57_65 : pairOK_exacto u57 t65 = true := by decide
theorem h14exacto_65_57 : pairOK_exacto t65 u57 = true := by decide
theorem h14exacto_57_66 : pairOK_exacto u57 t66 = true := by decide
theorem h14exacto_66_57 : pairOK_exacto t66 u57 = true := by decide
theorem h14exacto_57_67 : pairOK_exacto u57 t67 = true := by decide
theorem h14exacto_67_57 : pairOK_exacto t67 u57 = true := by decide
theorem h14exacto_57_68 : pairOK_exacto u57 t68 = true := by decide
theorem h14exacto_68_57 : pairOK_exacto t68 u57 = true := by decide
theorem h14exacto_57_69 : pairOK_exacto u57 t69 = true := by decide
theorem h14exacto_69_57 : pairOK_exacto t69 u57 = true := by decide
theorem h14exacto_57_70 : pairOK_exacto u57 t70 = true := by decide
theorem h14exacto_70_57 : pairOK_exacto t70 u57 = true := by decide
theorem h14exacto_57_71 : pairOK_exacto u57 t71 = true := by decide
theorem h14exacto_71_57 : pairOK_exacto t71 u57 = true := by decide
theorem h14exacto_57_72 : pairOK_exacto u57 t72 = true := by decide
theorem h14exacto_72_57 : pairOK_exacto t72 u57 = true := by decide
theorem h14exacto_57_73 : pairOK_exacto u57 t73 = true := by decide
theorem h14exacto_73_57 : pairOK_exacto t73 u57 = true := by decide
theorem h14exacto_57_74 : pairOK_exacto u57 t74 = true := by decide
theorem h14exacto_74_57 : pairOK_exacto t74 u57 = true := by decide
theorem h14exacto_57_75 : pairOK_exacto u57 t75 = true := by decide
theorem h14exacto_75_57 : pairOK_exacto t75 u57 = true := by decide
theorem h14exacto_57_76 : pairOK_exacto u57 t76 = true := by decide
theorem h14exacto_76_57 : pairOK_exacto t76 u57 = true := by decide

-- las 77 filas de separacion exacta, por reescritura

theorem exactoRow_t0 : exactoRow t0 = true := by
  simp [tilesH14, exactoRow, exacto_0_1, exacto_0_2, exacto_0_3, exacto_0_4, exacto_0_5, exacto_0_6, exacto_0_7, exacto_0_8, exacto_0_9, exacto_0_10, exacto_0_11, exacto_0_12, exacto_0_13, exacto_0_14, exacto_0_15, exacto_0_16, exacto_0_17, exacto_0_18, exacto_0_19, exacto_0_20, exacto_0_21, exacto_0_22, exacto_0_23, exacto_0_24, exacto_0_25, exacto_0_26, exacto_0_27, exacto_0_28, exacto_0_29, exacto_0_30, exacto_0_31, exacto_0_32, exacto_0_33, exacto_0_34, exacto_0_35, exacto_0_36, exacto_0_37, exacto_0_38, exacto_0_39, exacto_0_40, exacto_0_41, exacto_0_42, exacto_0_43, exacto_0_44, exacto_0_45, exacto_0_46, exacto_0_47, exacto_0_48, exacto_0_49, exacto_0_50, exacto_0_51, exacto_0_52, exacto_0_53, exacto_0_54, exacto_0_55, exacto_0_56, h14exacto_0_57, exacto_0_58, exacto_0_59, exacto_0_60, exacto_0_61, exacto_0_62, exacto_0_63, exacto_0_64, exacto_0_65, exacto_0_66, exacto_0_67, exacto_0_68, exacto_0_69, exacto_0_70, exacto_0_71, exacto_0_72, exacto_0_73, exacto_0_74, exacto_0_75, exacto_0_76]
theorem exactoRow_t1 : exactoRow t1 = true := by
  simp [tilesH14, exactoRow, exacto_1_0, exacto_1_2, exacto_1_3, exacto_1_4, exacto_1_5, exacto_1_6, exacto_1_7, exacto_1_8, exacto_1_9, exacto_1_10, exacto_1_11, exacto_1_12, exacto_1_13, exacto_1_14, exacto_1_15, exacto_1_16, exacto_1_17, exacto_1_18, exacto_1_19, exacto_1_20, exacto_1_21, exacto_1_22, exacto_1_23, exacto_1_24, exacto_1_25, exacto_1_26, exacto_1_27, exacto_1_28, exacto_1_29, exacto_1_30, exacto_1_31, exacto_1_32, exacto_1_33, exacto_1_34, exacto_1_35, exacto_1_36, exacto_1_37, exacto_1_38, exacto_1_39, exacto_1_40, exacto_1_41, exacto_1_42, exacto_1_43, exacto_1_44, exacto_1_45, exacto_1_46, exacto_1_47, exacto_1_48, exacto_1_49, exacto_1_50, exacto_1_51, exacto_1_52, exacto_1_53, exacto_1_54, exacto_1_55, exacto_1_56, h14exacto_1_57, exacto_1_58, exacto_1_59, exacto_1_60, exacto_1_61, exacto_1_62, exacto_1_63, exacto_1_64, exacto_1_65, exacto_1_66, exacto_1_67, exacto_1_68, exacto_1_69, exacto_1_70, exacto_1_71, exacto_1_72, exacto_1_73, exacto_1_74, exacto_1_75, exacto_1_76]
theorem exactoRow_t2 : exactoRow t2 = true := by
  simp [tilesH14, exactoRow, exacto_2_0, exacto_2_1, exacto_2_3, exacto_2_4, exacto_2_5, exacto_2_6, exacto_2_7, exacto_2_8, exacto_2_9, exacto_2_10, exacto_2_11, exacto_2_12, exacto_2_13, exacto_2_14, exacto_2_15, exacto_2_16, exacto_2_17, exacto_2_18, exacto_2_19, exacto_2_20, exacto_2_21, exacto_2_22, exacto_2_23, exacto_2_24, exacto_2_25, exacto_2_26, exacto_2_27, exacto_2_28, exacto_2_29, exacto_2_30, exacto_2_31, exacto_2_32, exacto_2_33, exacto_2_34, exacto_2_35, exacto_2_36, exacto_2_37, exacto_2_38, exacto_2_39, exacto_2_40, exacto_2_41, exacto_2_42, exacto_2_43, exacto_2_44, exacto_2_45, exacto_2_46, exacto_2_47, exacto_2_48, exacto_2_49, exacto_2_50, exacto_2_51, exacto_2_52, exacto_2_53, exacto_2_54, exacto_2_55, exacto_2_56, h14exacto_2_57, exacto_2_58, exacto_2_59, exacto_2_60, exacto_2_61, exacto_2_62, exacto_2_63, exacto_2_64, exacto_2_65, exacto_2_66, exacto_2_67, exacto_2_68, exacto_2_69, exacto_2_70, exacto_2_71, exacto_2_72, exacto_2_73, exacto_2_74, exacto_2_75, exacto_2_76]
theorem exactoRow_t3 : exactoRow t3 = true := by
  simp [tilesH14, exactoRow, exacto_3_0, exacto_3_1, exacto_3_2, exacto_3_4, exacto_3_5, exacto_3_6, exacto_3_7, exacto_3_8, exacto_3_9, exacto_3_10, exacto_3_11, exacto_3_12, exacto_3_13, exacto_3_14, exacto_3_15, exacto_3_16, exacto_3_17, exacto_3_18, exacto_3_19, exacto_3_20, exacto_3_21, exacto_3_22, exacto_3_23, exacto_3_24, exacto_3_25, exacto_3_26, exacto_3_27, exacto_3_28, exacto_3_29, exacto_3_30, exacto_3_31, exacto_3_32, exacto_3_33, exacto_3_34, exacto_3_35, exacto_3_36, exacto_3_37, exacto_3_38, exacto_3_39, exacto_3_40, exacto_3_41, exacto_3_42, exacto_3_43, exacto_3_44, exacto_3_45, exacto_3_46, exacto_3_47, exacto_3_48, exacto_3_49, exacto_3_50, exacto_3_51, exacto_3_52, exacto_3_53, exacto_3_54, exacto_3_55, exacto_3_56, h14exacto_3_57, exacto_3_58, exacto_3_59, exacto_3_60, exacto_3_61, exacto_3_62, exacto_3_63, exacto_3_64, exacto_3_65, exacto_3_66, exacto_3_67, exacto_3_68, exacto_3_69, exacto_3_70, exacto_3_71, exacto_3_72, exacto_3_73, exacto_3_74, exacto_3_75, exacto_3_76]
theorem exactoRow_t4 : exactoRow t4 = true := by
  simp [tilesH14, exactoRow, exacto_4_0, exacto_4_1, exacto_4_2, exacto_4_3, exacto_4_5, exacto_4_6, exacto_4_7, exacto_4_8, exacto_4_9, exacto_4_10, exacto_4_11, exacto_4_12, exacto_4_13, exacto_4_14, exacto_4_15, exacto_4_16, exacto_4_17, exacto_4_18, exacto_4_19, exacto_4_20, exacto_4_21, exacto_4_22, exacto_4_23, exacto_4_24, exacto_4_25, exacto_4_26, exacto_4_27, exacto_4_28, exacto_4_29, exacto_4_30, exacto_4_31, exacto_4_32, exacto_4_33, exacto_4_34, exacto_4_35, exacto_4_36, exacto_4_37, exacto_4_38, exacto_4_39, exacto_4_40, exacto_4_41, exacto_4_42, exacto_4_43, exacto_4_44, exacto_4_45, exacto_4_46, exacto_4_47, exacto_4_48, exacto_4_49, exacto_4_50, exacto_4_51, exacto_4_52, exacto_4_53, exacto_4_54, exacto_4_55, exacto_4_56, h14exacto_4_57, exacto_4_58, exacto_4_59, exacto_4_60, exacto_4_61, exacto_4_62, exacto_4_63, exacto_4_64, exacto_4_65, exacto_4_66, exacto_4_67, exacto_4_68, exacto_4_69, exacto_4_70, exacto_4_71, exacto_4_72, exacto_4_73, exacto_4_74, exacto_4_75, exacto_4_76]
theorem exactoRow_t5 : exactoRow t5 = true := by
  simp [tilesH14, exactoRow, exacto_5_0, exacto_5_1, exacto_5_2, exacto_5_3, exacto_5_4, exacto_5_6, exacto_5_7, exacto_5_8, exacto_5_9, exacto_5_10, exacto_5_11, exacto_5_12, exacto_5_13, exacto_5_14, exacto_5_15, exacto_5_16, exacto_5_17, exacto_5_18, exacto_5_19, exacto_5_20, exacto_5_21, exacto_5_22, exacto_5_23, exacto_5_24, exacto_5_25, exacto_5_26, exacto_5_27, exacto_5_28, exacto_5_29, exacto_5_30, exacto_5_31, exacto_5_32, exacto_5_33, exacto_5_34, exacto_5_35, exacto_5_36, exacto_5_37, exacto_5_38, exacto_5_39, exacto_5_40, exacto_5_41, exacto_5_42, exacto_5_43, exacto_5_44, exacto_5_45, exacto_5_46, exacto_5_47, exacto_5_48, exacto_5_49, exacto_5_50, exacto_5_51, exacto_5_52, exacto_5_53, exacto_5_54, exacto_5_55, exacto_5_56, h14exacto_5_57, exacto_5_58, exacto_5_59, exacto_5_60, exacto_5_61, exacto_5_62, exacto_5_63, exacto_5_64, exacto_5_65, exacto_5_66, exacto_5_67, exacto_5_68, exacto_5_69, exacto_5_70, exacto_5_71, exacto_5_72, exacto_5_73, exacto_5_74, exacto_5_75, exacto_5_76]
theorem exactoRow_t6 : exactoRow t6 = true := by
  simp [tilesH14, exactoRow, exacto_6_0, exacto_6_1, exacto_6_2, exacto_6_3, exacto_6_4, exacto_6_5, exacto_6_7, exacto_6_8, exacto_6_9, exacto_6_10, exacto_6_11, exacto_6_12, exacto_6_13, exacto_6_14, exacto_6_15, exacto_6_16, exacto_6_17, exacto_6_18, exacto_6_19, exacto_6_20, exacto_6_21, exacto_6_22, exacto_6_23, exacto_6_24, exacto_6_25, exacto_6_26, exacto_6_27, exacto_6_28, exacto_6_29, exacto_6_30, exacto_6_31, exacto_6_32, exacto_6_33, exacto_6_34, exacto_6_35, exacto_6_36, exacto_6_37, exacto_6_38, exacto_6_39, exacto_6_40, exacto_6_41, exacto_6_42, exacto_6_43, exacto_6_44, exacto_6_45, exacto_6_46, exacto_6_47, exacto_6_48, exacto_6_49, exacto_6_50, exacto_6_51, exacto_6_52, exacto_6_53, exacto_6_54, exacto_6_55, exacto_6_56, h14exacto_6_57, exacto_6_58, exacto_6_59, exacto_6_60, exacto_6_61, exacto_6_62, exacto_6_63, exacto_6_64, exacto_6_65, exacto_6_66, exacto_6_67, exacto_6_68, exacto_6_69, exacto_6_70, exacto_6_71, exacto_6_72, exacto_6_73, exacto_6_74, exacto_6_75, exacto_6_76]
theorem exactoRow_t7 : exactoRow t7 = true := by
  simp [tilesH14, exactoRow, exacto_7_0, exacto_7_1, exacto_7_2, exacto_7_3, exacto_7_4, exacto_7_5, exacto_7_6, exacto_7_8, exacto_7_9, exacto_7_10, exacto_7_11, exacto_7_12, exacto_7_13, exacto_7_14, exacto_7_15, exacto_7_16, exacto_7_17, exacto_7_18, exacto_7_19, exacto_7_20, exacto_7_21, exacto_7_22, exacto_7_23, exacto_7_24, exacto_7_25, exacto_7_26, exacto_7_27, exacto_7_28, exacto_7_29, exacto_7_30, exacto_7_31, exacto_7_32, exacto_7_33, exacto_7_34, exacto_7_35, exacto_7_36, exacto_7_37, exacto_7_38, exacto_7_39, exacto_7_40, exacto_7_41, exacto_7_42, exacto_7_43, exacto_7_44, exacto_7_45, exacto_7_46, exacto_7_47, exacto_7_48, exacto_7_49, exacto_7_50, exacto_7_51, exacto_7_52, exacto_7_53, exacto_7_54, exacto_7_55, exacto_7_56, h14exacto_7_57, exacto_7_58, exacto_7_59, exacto_7_60, exacto_7_61, exacto_7_62, exacto_7_63, exacto_7_64, exacto_7_65, exacto_7_66, exacto_7_67, exacto_7_68, exacto_7_69, exacto_7_70, exacto_7_71, exacto_7_72, exacto_7_73, exacto_7_74, exacto_7_75, exacto_7_76]
theorem exactoRow_t8 : exactoRow t8 = true := by
  simp [tilesH14, exactoRow, exacto_8_0, exacto_8_1, exacto_8_2, exacto_8_3, exacto_8_4, exacto_8_5, exacto_8_6, exacto_8_7, exacto_8_9, exacto_8_10, exacto_8_11, exacto_8_12, exacto_8_13, exacto_8_14, exacto_8_15, exacto_8_16, exacto_8_17, exacto_8_18, exacto_8_19, exacto_8_20, exacto_8_21, exacto_8_22, exacto_8_23, exacto_8_24, exacto_8_25, exacto_8_26, exacto_8_27, exacto_8_28, exacto_8_29, exacto_8_30, exacto_8_31, exacto_8_32, exacto_8_33, exacto_8_34, exacto_8_35, exacto_8_36, exacto_8_37, exacto_8_38, exacto_8_39, exacto_8_40, exacto_8_41, exacto_8_42, exacto_8_43, exacto_8_44, exacto_8_45, exacto_8_46, exacto_8_47, exacto_8_48, exacto_8_49, exacto_8_50, exacto_8_51, exacto_8_52, exacto_8_53, exacto_8_54, exacto_8_55, exacto_8_56, h14exacto_8_57, exacto_8_58, exacto_8_59, exacto_8_60, exacto_8_61, exacto_8_62, exacto_8_63, exacto_8_64, exacto_8_65, exacto_8_66, exacto_8_67, exacto_8_68, exacto_8_69, exacto_8_70, exacto_8_71, exacto_8_72, exacto_8_73, exacto_8_74, exacto_8_75, exacto_8_76]
theorem exactoRow_t9 : exactoRow t9 = true := by
  simp [tilesH14, exactoRow, exacto_9_0, exacto_9_1, exacto_9_2, exacto_9_3, exacto_9_4, exacto_9_5, exacto_9_6, exacto_9_7, exacto_9_8, exacto_9_10, exacto_9_11, exacto_9_12, exacto_9_13, exacto_9_14, exacto_9_15, exacto_9_16, exacto_9_17, exacto_9_18, exacto_9_19, exacto_9_20, exacto_9_21, exacto_9_22, exacto_9_23, exacto_9_24, exacto_9_25, exacto_9_26, exacto_9_27, exacto_9_28, exacto_9_29, exacto_9_30, exacto_9_31, exacto_9_32, exacto_9_33, exacto_9_34, exacto_9_35, exacto_9_36, exacto_9_37, exacto_9_38, exacto_9_39, exacto_9_40, exacto_9_41, exacto_9_42, exacto_9_43, exacto_9_44, exacto_9_45, exacto_9_46, exacto_9_47, exacto_9_48, exacto_9_49, exacto_9_50, exacto_9_51, exacto_9_52, exacto_9_53, exacto_9_54, exacto_9_55, exacto_9_56, h14exacto_9_57, exacto_9_58, exacto_9_59, exacto_9_60, exacto_9_61, exacto_9_62, exacto_9_63, exacto_9_64, exacto_9_65, exacto_9_66, exacto_9_67, exacto_9_68, exacto_9_69, exacto_9_70, exacto_9_71, exacto_9_72, exacto_9_73, exacto_9_74, exacto_9_75, exacto_9_76]
theorem exactoRow_t10 : exactoRow t10 = true := by
  simp [tilesH14, exactoRow, exacto_10_0, exacto_10_1, exacto_10_2, exacto_10_3, exacto_10_4, exacto_10_5, exacto_10_6, exacto_10_7, exacto_10_8, exacto_10_9, exacto_10_11, exacto_10_12, exacto_10_13, exacto_10_14, exacto_10_15, exacto_10_16, exacto_10_17, exacto_10_18, exacto_10_19, exacto_10_20, exacto_10_21, exacto_10_22, exacto_10_23, exacto_10_24, exacto_10_25, exacto_10_26, exacto_10_27, exacto_10_28, exacto_10_29, exacto_10_30, exacto_10_31, exacto_10_32, exacto_10_33, exacto_10_34, exacto_10_35, exacto_10_36, exacto_10_37, exacto_10_38, exacto_10_39, exacto_10_40, exacto_10_41, exacto_10_42, exacto_10_43, exacto_10_44, exacto_10_45, exacto_10_46, exacto_10_47, exacto_10_48, exacto_10_49, exacto_10_50, exacto_10_51, exacto_10_52, exacto_10_53, exacto_10_54, exacto_10_55, exacto_10_56, h14exacto_10_57, exacto_10_58, exacto_10_59, exacto_10_60, exacto_10_61, exacto_10_62, exacto_10_63, exacto_10_64, exacto_10_65, exacto_10_66, exacto_10_67, exacto_10_68, exacto_10_69, exacto_10_70, exacto_10_71, exacto_10_72, exacto_10_73, exacto_10_74, exacto_10_75, exacto_10_76]
theorem exactoRow_t11 : exactoRow t11 = true := by
  simp [tilesH14, exactoRow, exacto_11_0, exacto_11_1, exacto_11_2, exacto_11_3, exacto_11_4, exacto_11_5, exacto_11_6, exacto_11_7, exacto_11_8, exacto_11_9, exacto_11_10, exacto_11_12, exacto_11_13, exacto_11_14, exacto_11_15, exacto_11_16, exacto_11_17, exacto_11_18, exacto_11_19, exacto_11_20, exacto_11_21, exacto_11_22, exacto_11_23, exacto_11_24, exacto_11_25, exacto_11_26, exacto_11_27, exacto_11_28, exacto_11_29, exacto_11_30, exacto_11_31, exacto_11_32, exacto_11_33, exacto_11_34, exacto_11_35, exacto_11_36, exacto_11_37, exacto_11_38, exacto_11_39, exacto_11_40, exacto_11_41, exacto_11_42, exacto_11_43, exacto_11_44, exacto_11_45, exacto_11_46, exacto_11_47, exacto_11_48, exacto_11_49, exacto_11_50, exacto_11_51, exacto_11_52, exacto_11_53, exacto_11_54, exacto_11_55, exacto_11_56, h14exacto_11_57, exacto_11_58, exacto_11_59, exacto_11_60, exacto_11_61, exacto_11_62, exacto_11_63, exacto_11_64, exacto_11_65, exacto_11_66, exacto_11_67, exacto_11_68, exacto_11_69, exacto_11_70, exacto_11_71, exacto_11_72, exacto_11_73, exacto_11_74, exacto_11_75, exacto_11_76]
theorem exactoRow_t12 : exactoRow t12 = true := by
  simp [tilesH14, exactoRow, exacto_12_0, exacto_12_1, exacto_12_2, exacto_12_3, exacto_12_4, exacto_12_5, exacto_12_6, exacto_12_7, exacto_12_8, exacto_12_9, exacto_12_10, exacto_12_11, exacto_12_13, exacto_12_14, exacto_12_15, exacto_12_16, exacto_12_17, exacto_12_18, exacto_12_19, exacto_12_20, exacto_12_21, exacto_12_22, exacto_12_23, exacto_12_24, exacto_12_25, exacto_12_26, exacto_12_27, exacto_12_28, exacto_12_29, exacto_12_30, exacto_12_31, exacto_12_32, exacto_12_33, exacto_12_34, exacto_12_35, exacto_12_36, exacto_12_37, exacto_12_38, exacto_12_39, exacto_12_40, exacto_12_41, exacto_12_42, exacto_12_43, exacto_12_44, exacto_12_45, exacto_12_46, exacto_12_47, exacto_12_48, exacto_12_49, exacto_12_50, exacto_12_51, exacto_12_52, exacto_12_53, exacto_12_54, exacto_12_55, exacto_12_56, h14exacto_12_57, exacto_12_58, exacto_12_59, exacto_12_60, exacto_12_61, exacto_12_62, exacto_12_63, exacto_12_64, exacto_12_65, exacto_12_66, exacto_12_67, exacto_12_68, exacto_12_69, exacto_12_70, exacto_12_71, exacto_12_72, exacto_12_73, exacto_12_74, exacto_12_75, exacto_12_76]
theorem exactoRow_t13 : exactoRow t13 = true := by
  simp [tilesH14, exactoRow, exacto_13_0, exacto_13_1, exacto_13_2, exacto_13_3, exacto_13_4, exacto_13_5, exacto_13_6, exacto_13_7, exacto_13_8, exacto_13_9, exacto_13_10, exacto_13_11, exacto_13_12, exacto_13_14, exacto_13_15, exacto_13_16, exacto_13_17, exacto_13_18, exacto_13_19, exacto_13_20, exacto_13_21, exacto_13_22, exacto_13_23, exacto_13_24, exacto_13_25, exacto_13_26, exacto_13_27, exacto_13_28, exacto_13_29, exacto_13_30, exacto_13_31, exacto_13_32, exacto_13_33, exacto_13_34, exacto_13_35, exacto_13_36, exacto_13_37, exacto_13_38, exacto_13_39, exacto_13_40, exacto_13_41, exacto_13_42, exacto_13_43, exacto_13_44, exacto_13_45, exacto_13_46, exacto_13_47, exacto_13_48, exacto_13_49, exacto_13_50, exacto_13_51, exacto_13_52, exacto_13_53, exacto_13_54, exacto_13_55, exacto_13_56, h14exacto_13_57, exacto_13_58, exacto_13_59, exacto_13_60, exacto_13_61, exacto_13_62, exacto_13_63, exacto_13_64, exacto_13_65, exacto_13_66, exacto_13_67, exacto_13_68, exacto_13_69, exacto_13_70, exacto_13_71, exacto_13_72, exacto_13_73, exacto_13_74, exacto_13_75, exacto_13_76]
theorem exactoRow_t14 : exactoRow t14 = true := by
  simp [tilesH14, exactoRow, exacto_14_0, exacto_14_1, exacto_14_2, exacto_14_3, exacto_14_4, exacto_14_5, exacto_14_6, exacto_14_7, exacto_14_8, exacto_14_9, exacto_14_10, exacto_14_11, exacto_14_12, exacto_14_13, exacto_14_15, exacto_14_16, exacto_14_17, exacto_14_18, exacto_14_19, exacto_14_20, exacto_14_21, exacto_14_22, exacto_14_23, exacto_14_24, exacto_14_25, exacto_14_26, exacto_14_27, exacto_14_28, exacto_14_29, exacto_14_30, exacto_14_31, exacto_14_32, exacto_14_33, exacto_14_34, exacto_14_35, exacto_14_36, exacto_14_37, exacto_14_38, exacto_14_39, exacto_14_40, exacto_14_41, exacto_14_42, exacto_14_43, exacto_14_44, exacto_14_45, exacto_14_46, exacto_14_47, exacto_14_48, exacto_14_49, exacto_14_50, exacto_14_51, exacto_14_52, exacto_14_53, exacto_14_54, exacto_14_55, exacto_14_56, h14exacto_14_57, exacto_14_58, exacto_14_59, exacto_14_60, exacto_14_61, exacto_14_62, exacto_14_63, exacto_14_64, exacto_14_65, exacto_14_66, exacto_14_67, exacto_14_68, exacto_14_69, exacto_14_70, exacto_14_71, exacto_14_72, exacto_14_73, exacto_14_74, exacto_14_75, exacto_14_76]
theorem exactoRow_t15 : exactoRow t15 = true := by
  simp [tilesH14, exactoRow, exacto_15_0, exacto_15_1, exacto_15_2, exacto_15_3, exacto_15_4, exacto_15_5, exacto_15_6, exacto_15_7, exacto_15_8, exacto_15_9, exacto_15_10, exacto_15_11, exacto_15_12, exacto_15_13, exacto_15_14, exacto_15_16, exacto_15_17, exacto_15_18, exacto_15_19, exacto_15_20, exacto_15_21, exacto_15_22, exacto_15_23, exacto_15_24, exacto_15_25, exacto_15_26, exacto_15_27, exacto_15_28, exacto_15_29, exacto_15_30, exacto_15_31, exacto_15_32, exacto_15_33, exacto_15_34, exacto_15_35, exacto_15_36, exacto_15_37, exacto_15_38, exacto_15_39, exacto_15_40, exacto_15_41, exacto_15_42, exacto_15_43, exacto_15_44, exacto_15_45, exacto_15_46, exacto_15_47, exacto_15_48, exacto_15_49, exacto_15_50, exacto_15_51, exacto_15_52, exacto_15_53, exacto_15_54, exacto_15_55, exacto_15_56, h14exacto_15_57, exacto_15_58, exacto_15_59, exacto_15_60, exacto_15_61, exacto_15_62, exacto_15_63, exacto_15_64, exacto_15_65, exacto_15_66, exacto_15_67, exacto_15_68, exacto_15_69, exacto_15_70, exacto_15_71, exacto_15_72, exacto_15_73, exacto_15_74, exacto_15_75, exacto_15_76]
theorem exactoRow_t16 : exactoRow t16 = true := by
  simp [tilesH14, exactoRow, exacto_16_0, exacto_16_1, exacto_16_2, exacto_16_3, exacto_16_4, exacto_16_5, exacto_16_6, exacto_16_7, exacto_16_8, exacto_16_9, exacto_16_10, exacto_16_11, exacto_16_12, exacto_16_13, exacto_16_14, exacto_16_15, exacto_16_17, exacto_16_18, exacto_16_19, exacto_16_20, exacto_16_21, exacto_16_22, exacto_16_23, exacto_16_24, exacto_16_25, exacto_16_26, exacto_16_27, exacto_16_28, exacto_16_29, exacto_16_30, exacto_16_31, exacto_16_32, exacto_16_33, exacto_16_34, exacto_16_35, exacto_16_36, exacto_16_37, exacto_16_38, exacto_16_39, exacto_16_40, exacto_16_41, exacto_16_42, exacto_16_43, exacto_16_44, exacto_16_45, exacto_16_46, exacto_16_47, exacto_16_48, exacto_16_49, exacto_16_50, exacto_16_51, exacto_16_52, exacto_16_53, exacto_16_54, exacto_16_55, exacto_16_56, h14exacto_16_57, exacto_16_58, exacto_16_59, exacto_16_60, exacto_16_61, exacto_16_62, exacto_16_63, exacto_16_64, exacto_16_65, exacto_16_66, exacto_16_67, exacto_16_68, exacto_16_69, exacto_16_70, exacto_16_71, exacto_16_72, exacto_16_73, exacto_16_74, exacto_16_75, exacto_16_76]
theorem exactoRow_t17 : exactoRow t17 = true := by
  simp [tilesH14, exactoRow, exacto_17_0, exacto_17_1, exacto_17_2, exacto_17_3, exacto_17_4, exacto_17_5, exacto_17_6, exacto_17_7, exacto_17_8, exacto_17_9, exacto_17_10, exacto_17_11, exacto_17_12, exacto_17_13, exacto_17_14, exacto_17_15, exacto_17_16, exacto_17_18, exacto_17_19, exacto_17_20, exacto_17_21, exacto_17_22, exacto_17_23, exacto_17_24, exacto_17_25, exacto_17_26, exacto_17_27, exacto_17_28, exacto_17_29, exacto_17_30, exacto_17_31, exacto_17_32, exacto_17_33, exacto_17_34, exacto_17_35, exacto_17_36, exacto_17_37, exacto_17_38, exacto_17_39, exacto_17_40, exacto_17_41, exacto_17_42, exacto_17_43, exacto_17_44, exacto_17_45, exacto_17_46, exacto_17_47, exacto_17_48, exacto_17_49, exacto_17_50, exacto_17_51, exacto_17_52, exacto_17_53, exacto_17_54, exacto_17_55, exacto_17_56, h14exacto_17_57, exacto_17_58, exacto_17_59, exacto_17_60, exacto_17_61, exacto_17_62, exacto_17_63, exacto_17_64, exacto_17_65, exacto_17_66, exacto_17_67, exacto_17_68, exacto_17_69, exacto_17_70, exacto_17_71, exacto_17_72, exacto_17_73, exacto_17_74, exacto_17_75, exacto_17_76]
theorem exactoRow_t18 : exactoRow t18 = true := by
  simp [tilesH14, exactoRow, exacto_18_0, exacto_18_1, exacto_18_2, exacto_18_3, exacto_18_4, exacto_18_5, exacto_18_6, exacto_18_7, exacto_18_8, exacto_18_9, exacto_18_10, exacto_18_11, exacto_18_12, exacto_18_13, exacto_18_14, exacto_18_15, exacto_18_16, exacto_18_17, exacto_18_19, exacto_18_20, exacto_18_21, exacto_18_22, exacto_18_23, exacto_18_24, exacto_18_25, exacto_18_26, exacto_18_27, exacto_18_28, exacto_18_29, exacto_18_30, exacto_18_31, exacto_18_32, exacto_18_33, exacto_18_34, exacto_18_35, exacto_18_36, exacto_18_37, exacto_18_38, exacto_18_39, exacto_18_40, exacto_18_41, exacto_18_42, exacto_18_43, exacto_18_44, exacto_18_45, exacto_18_46, exacto_18_47, exacto_18_48, exacto_18_49, exacto_18_50, exacto_18_51, exacto_18_52, exacto_18_53, exacto_18_54, exacto_18_55, exacto_18_56, h14exacto_18_57, exacto_18_58, exacto_18_59, exacto_18_60, exacto_18_61, exacto_18_62, exacto_18_63, exacto_18_64, exacto_18_65, exacto_18_66, exacto_18_67, exacto_18_68, exacto_18_69, exacto_18_70, exacto_18_71, exacto_18_72, exacto_18_73, exacto_18_74, exacto_18_75, exacto_18_76]
theorem exactoRow_t19 : exactoRow t19 = true := by
  simp [tilesH14, exactoRow, exacto_19_0, exacto_19_1, exacto_19_2, exacto_19_3, exacto_19_4, exacto_19_5, exacto_19_6, exacto_19_7, exacto_19_8, exacto_19_9, exacto_19_10, exacto_19_11, exacto_19_12, exacto_19_13, exacto_19_14, exacto_19_15, exacto_19_16, exacto_19_17, exacto_19_18, exacto_19_20, exacto_19_21, exacto_19_22, exacto_19_23, exacto_19_24, exacto_19_25, exacto_19_26, exacto_19_27, exacto_19_28, exacto_19_29, exacto_19_30, exacto_19_31, exacto_19_32, exacto_19_33, exacto_19_34, exacto_19_35, exacto_19_36, exacto_19_37, exacto_19_38, exacto_19_39, exacto_19_40, exacto_19_41, exacto_19_42, exacto_19_43, exacto_19_44, exacto_19_45, exacto_19_46, exacto_19_47, exacto_19_48, exacto_19_49, exacto_19_50, exacto_19_51, exacto_19_52, exacto_19_53, exacto_19_54, exacto_19_55, exacto_19_56, h14exacto_19_57, exacto_19_58, exacto_19_59, exacto_19_60, exacto_19_61, exacto_19_62, exacto_19_63, exacto_19_64, exacto_19_65, exacto_19_66, exacto_19_67, exacto_19_68, exacto_19_69, exacto_19_70, exacto_19_71, exacto_19_72, exacto_19_73, exacto_19_74, exacto_19_75, exacto_19_76]
theorem exactoRow_t20 : exactoRow t20 = true := by
  simp [tilesH14, exactoRow, exacto_20_0, exacto_20_1, exacto_20_2, exacto_20_3, exacto_20_4, exacto_20_5, exacto_20_6, exacto_20_7, exacto_20_8, exacto_20_9, exacto_20_10, exacto_20_11, exacto_20_12, exacto_20_13, exacto_20_14, exacto_20_15, exacto_20_16, exacto_20_17, exacto_20_18, exacto_20_19, exacto_20_21, exacto_20_22, exacto_20_23, exacto_20_24, exacto_20_25, exacto_20_26, exacto_20_27, exacto_20_28, exacto_20_29, exacto_20_30, exacto_20_31, exacto_20_32, exacto_20_33, exacto_20_34, exacto_20_35, exacto_20_36, exacto_20_37, exacto_20_38, exacto_20_39, exacto_20_40, exacto_20_41, exacto_20_42, exacto_20_43, exacto_20_44, exacto_20_45, exacto_20_46, exacto_20_47, exacto_20_48, exacto_20_49, exacto_20_50, exacto_20_51, exacto_20_52, exacto_20_53, exacto_20_54, exacto_20_55, exacto_20_56, h14exacto_20_57, exacto_20_58, exacto_20_59, exacto_20_60, exacto_20_61, exacto_20_62, exacto_20_63, exacto_20_64, exacto_20_65, exacto_20_66, exacto_20_67, exacto_20_68, exacto_20_69, exacto_20_70, exacto_20_71, exacto_20_72, exacto_20_73, exacto_20_74, exacto_20_75, exacto_20_76]
theorem exactoRow_t21 : exactoRow t21 = true := by
  simp [tilesH14, exactoRow, exacto_21_0, exacto_21_1, exacto_21_2, exacto_21_3, exacto_21_4, exacto_21_5, exacto_21_6, exacto_21_7, exacto_21_8, exacto_21_9, exacto_21_10, exacto_21_11, exacto_21_12, exacto_21_13, exacto_21_14, exacto_21_15, exacto_21_16, exacto_21_17, exacto_21_18, exacto_21_19, exacto_21_20, exacto_21_22, exacto_21_23, exacto_21_24, exacto_21_25, exacto_21_26, exacto_21_27, exacto_21_28, exacto_21_29, exacto_21_30, exacto_21_31, exacto_21_32, exacto_21_33, exacto_21_34, exacto_21_35, exacto_21_36, exacto_21_37, exacto_21_38, exacto_21_39, exacto_21_40, exacto_21_41, exacto_21_42, exacto_21_43, exacto_21_44, exacto_21_45, exacto_21_46, exacto_21_47, exacto_21_48, exacto_21_49, exacto_21_50, exacto_21_51, exacto_21_52, exacto_21_53, exacto_21_54, exacto_21_55, exacto_21_56, h14exacto_21_57, exacto_21_58, exacto_21_59, exacto_21_60, exacto_21_61, exacto_21_62, exacto_21_63, exacto_21_64, exacto_21_65, exacto_21_66, exacto_21_67, exacto_21_68, exacto_21_69, exacto_21_70, exacto_21_71, exacto_21_72, exacto_21_73, exacto_21_74, exacto_21_75, exacto_21_76]
theorem exactoRow_t22 : exactoRow t22 = true := by
  simp [tilesH14, exactoRow, exacto_22_0, exacto_22_1, exacto_22_2, exacto_22_3, exacto_22_4, exacto_22_5, exacto_22_6, exacto_22_7, exacto_22_8, exacto_22_9, exacto_22_10, exacto_22_11, exacto_22_12, exacto_22_13, exacto_22_14, exacto_22_15, exacto_22_16, exacto_22_17, exacto_22_18, exacto_22_19, exacto_22_20, exacto_22_21, exacto_22_23, exacto_22_24, exacto_22_25, exacto_22_26, exacto_22_27, exacto_22_28, exacto_22_29, exacto_22_30, exacto_22_31, exacto_22_32, exacto_22_33, exacto_22_34, exacto_22_35, exacto_22_36, exacto_22_37, exacto_22_38, exacto_22_39, exacto_22_40, exacto_22_41, exacto_22_42, exacto_22_43, exacto_22_44, exacto_22_45, exacto_22_46, exacto_22_47, exacto_22_48, exacto_22_49, exacto_22_50, exacto_22_51, exacto_22_52, exacto_22_53, exacto_22_54, exacto_22_55, exacto_22_56, h14exacto_22_57, exacto_22_58, exacto_22_59, exacto_22_60, exacto_22_61, exacto_22_62, exacto_22_63, exacto_22_64, exacto_22_65, exacto_22_66, exacto_22_67, exacto_22_68, exacto_22_69, exacto_22_70, exacto_22_71, exacto_22_72, exacto_22_73, exacto_22_74, exacto_22_75, exacto_22_76]
theorem exactoRow_t23 : exactoRow t23 = true := by
  simp [tilesH14, exactoRow, exacto_23_0, exacto_23_1, exacto_23_2, exacto_23_3, exacto_23_4, exacto_23_5, exacto_23_6, exacto_23_7, exacto_23_8, exacto_23_9, exacto_23_10, exacto_23_11, exacto_23_12, exacto_23_13, exacto_23_14, exacto_23_15, exacto_23_16, exacto_23_17, exacto_23_18, exacto_23_19, exacto_23_20, exacto_23_21, exacto_23_22, exacto_23_24, exacto_23_25, exacto_23_26, exacto_23_27, exacto_23_28, exacto_23_29, exacto_23_30, exacto_23_31, exacto_23_32, exacto_23_33, exacto_23_34, exacto_23_35, exacto_23_36, exacto_23_37, exacto_23_38, exacto_23_39, exacto_23_40, exacto_23_41, exacto_23_42, exacto_23_43, exacto_23_44, exacto_23_45, exacto_23_46, exacto_23_47, exacto_23_48, exacto_23_49, exacto_23_50, exacto_23_51, exacto_23_52, exacto_23_53, exacto_23_54, exacto_23_55, exacto_23_56, h14exacto_23_57, exacto_23_58, exacto_23_59, exacto_23_60, exacto_23_61, exacto_23_62, exacto_23_63, exacto_23_64, exacto_23_65, exacto_23_66, exacto_23_67, exacto_23_68, exacto_23_69, exacto_23_70, exacto_23_71, exacto_23_72, exacto_23_73, exacto_23_74, exacto_23_75, exacto_23_76]
theorem exactoRow_t24 : exactoRow t24 = true := by
  simp [tilesH14, exactoRow, exacto_24_0, exacto_24_1, exacto_24_2, exacto_24_3, exacto_24_4, exacto_24_5, exacto_24_6, exacto_24_7, exacto_24_8, exacto_24_9, exacto_24_10, exacto_24_11, exacto_24_12, exacto_24_13, exacto_24_14, exacto_24_15, exacto_24_16, exacto_24_17, exacto_24_18, exacto_24_19, exacto_24_20, exacto_24_21, exacto_24_22, exacto_24_23, exacto_24_25, exacto_24_26, exacto_24_27, exacto_24_28, exacto_24_29, exacto_24_30, exacto_24_31, exacto_24_32, exacto_24_33, exacto_24_34, exacto_24_35, exacto_24_36, exacto_24_37, exacto_24_38, exacto_24_39, exacto_24_40, exacto_24_41, exacto_24_42, exacto_24_43, exacto_24_44, exacto_24_45, exacto_24_46, exacto_24_47, exacto_24_48, exacto_24_49, exacto_24_50, exacto_24_51, exacto_24_52, exacto_24_53, exacto_24_54, exacto_24_55, exacto_24_56, h14exacto_24_57, exacto_24_58, exacto_24_59, exacto_24_60, exacto_24_61, exacto_24_62, exacto_24_63, exacto_24_64, exacto_24_65, exacto_24_66, exacto_24_67, exacto_24_68, exacto_24_69, exacto_24_70, exacto_24_71, exacto_24_72, exacto_24_73, exacto_24_74, exacto_24_75, exacto_24_76]
theorem exactoRow_t25 : exactoRow t25 = true := by
  simp [tilesH14, exactoRow, exacto_25_0, exacto_25_1, exacto_25_2, exacto_25_3, exacto_25_4, exacto_25_5, exacto_25_6, exacto_25_7, exacto_25_8, exacto_25_9, exacto_25_10, exacto_25_11, exacto_25_12, exacto_25_13, exacto_25_14, exacto_25_15, exacto_25_16, exacto_25_17, exacto_25_18, exacto_25_19, exacto_25_20, exacto_25_21, exacto_25_22, exacto_25_23, exacto_25_24, exacto_25_26, exacto_25_27, exacto_25_28, exacto_25_29, exacto_25_30, exacto_25_31, exacto_25_32, exacto_25_33, exacto_25_34, exacto_25_35, exacto_25_36, exacto_25_37, exacto_25_38, exacto_25_39, exacto_25_40, exacto_25_41, exacto_25_42, exacto_25_43, exacto_25_44, exacto_25_45, exacto_25_46, exacto_25_47, exacto_25_48, exacto_25_49, exacto_25_50, exacto_25_51, exacto_25_52, exacto_25_53, exacto_25_54, exacto_25_55, exacto_25_56, h14exacto_25_57, exacto_25_58, exacto_25_59, exacto_25_60, exacto_25_61, exacto_25_62, exacto_25_63, exacto_25_64, exacto_25_65, exacto_25_66, exacto_25_67, exacto_25_68, exacto_25_69, exacto_25_70, exacto_25_71, exacto_25_72, exacto_25_73, exacto_25_74, exacto_25_75, exacto_25_76]
theorem exactoRow_t26 : exactoRow t26 = true := by
  simp [tilesH14, exactoRow, exacto_26_0, exacto_26_1, exacto_26_2, exacto_26_3, exacto_26_4, exacto_26_5, exacto_26_6, exacto_26_7, exacto_26_8, exacto_26_9, exacto_26_10, exacto_26_11, exacto_26_12, exacto_26_13, exacto_26_14, exacto_26_15, exacto_26_16, exacto_26_17, exacto_26_18, exacto_26_19, exacto_26_20, exacto_26_21, exacto_26_22, exacto_26_23, exacto_26_24, exacto_26_25, exacto_26_27, exacto_26_28, exacto_26_29, exacto_26_30, exacto_26_31, exacto_26_32, exacto_26_33, exacto_26_34, exacto_26_35, exacto_26_36, exacto_26_37, exacto_26_38, exacto_26_39, exacto_26_40, exacto_26_41, exacto_26_42, exacto_26_43, exacto_26_44, exacto_26_45, exacto_26_46, exacto_26_47, exacto_26_48, exacto_26_49, exacto_26_50, exacto_26_51, exacto_26_52, exacto_26_53, exacto_26_54, exacto_26_55, exacto_26_56, h14exacto_26_57, exacto_26_58, exacto_26_59, exacto_26_60, exacto_26_61, exacto_26_62, exacto_26_63, exacto_26_64, exacto_26_65, exacto_26_66, exacto_26_67, exacto_26_68, exacto_26_69, exacto_26_70, exacto_26_71, exacto_26_72, exacto_26_73, exacto_26_74, exacto_26_75, exacto_26_76]
theorem exactoRow_t27 : exactoRow t27 = true := by
  simp [tilesH14, exactoRow, exacto_27_0, exacto_27_1, exacto_27_2, exacto_27_3, exacto_27_4, exacto_27_5, exacto_27_6, exacto_27_7, exacto_27_8, exacto_27_9, exacto_27_10, exacto_27_11, exacto_27_12, exacto_27_13, exacto_27_14, exacto_27_15, exacto_27_16, exacto_27_17, exacto_27_18, exacto_27_19, exacto_27_20, exacto_27_21, exacto_27_22, exacto_27_23, exacto_27_24, exacto_27_25, exacto_27_26, exacto_27_28, exacto_27_29, exacto_27_30, exacto_27_31, exacto_27_32, exacto_27_33, exacto_27_34, exacto_27_35, exacto_27_36, exacto_27_37, exacto_27_38, exacto_27_39, exacto_27_40, exacto_27_41, exacto_27_42, exacto_27_43, exacto_27_44, exacto_27_45, exacto_27_46, exacto_27_47, exacto_27_48, exacto_27_49, exacto_27_50, exacto_27_51, exacto_27_52, exacto_27_53, exacto_27_54, exacto_27_55, exacto_27_56, h14exacto_27_57, exacto_27_58, exacto_27_59, exacto_27_60, exacto_27_61, exacto_27_62, exacto_27_63, exacto_27_64, exacto_27_65, exacto_27_66, exacto_27_67, exacto_27_68, exacto_27_69, exacto_27_70, exacto_27_71, exacto_27_72, exacto_27_73, exacto_27_74, exacto_27_75, exacto_27_76]
theorem exactoRow_t28 : exactoRow t28 = true := by
  simp [tilesH14, exactoRow, exacto_28_0, exacto_28_1, exacto_28_2, exacto_28_3, exacto_28_4, exacto_28_5, exacto_28_6, exacto_28_7, exacto_28_8, exacto_28_9, exacto_28_10, exacto_28_11, exacto_28_12, exacto_28_13, exacto_28_14, exacto_28_15, exacto_28_16, exacto_28_17, exacto_28_18, exacto_28_19, exacto_28_20, exacto_28_21, exacto_28_22, exacto_28_23, exacto_28_24, exacto_28_25, exacto_28_26, exacto_28_27, exacto_28_29, exacto_28_30, exacto_28_31, exacto_28_32, exacto_28_33, exacto_28_34, exacto_28_35, exacto_28_36, exacto_28_37, exacto_28_38, exacto_28_39, exacto_28_40, exacto_28_41, exacto_28_42, exacto_28_43, exacto_28_44, exacto_28_45, exacto_28_46, exacto_28_47, exacto_28_48, exacto_28_49, exacto_28_50, exacto_28_51, exacto_28_52, exacto_28_53, exacto_28_54, exacto_28_55, exacto_28_56, h14exacto_28_57, exacto_28_58, exacto_28_59, exacto_28_60, exacto_28_61, exacto_28_62, exacto_28_63, exacto_28_64, exacto_28_65, exacto_28_66, exacto_28_67, exacto_28_68, exacto_28_69, exacto_28_70, exacto_28_71, exacto_28_72, exacto_28_73, exacto_28_74, exacto_28_75, exacto_28_76]
theorem exactoRow_t29 : exactoRow t29 = true := by
  simp [tilesH14, exactoRow, exacto_29_0, exacto_29_1, exacto_29_2, exacto_29_3, exacto_29_4, exacto_29_5, exacto_29_6, exacto_29_7, exacto_29_8, exacto_29_9, exacto_29_10, exacto_29_11, exacto_29_12, exacto_29_13, exacto_29_14, exacto_29_15, exacto_29_16, exacto_29_17, exacto_29_18, exacto_29_19, exacto_29_20, exacto_29_21, exacto_29_22, exacto_29_23, exacto_29_24, exacto_29_25, exacto_29_26, exacto_29_27, exacto_29_28, exacto_29_30, exacto_29_31, exacto_29_32, exacto_29_33, exacto_29_34, exacto_29_35, exacto_29_36, exacto_29_37, exacto_29_38, exacto_29_39, exacto_29_40, exacto_29_41, exacto_29_42, exacto_29_43, exacto_29_44, exacto_29_45, exacto_29_46, exacto_29_47, exacto_29_48, exacto_29_49, exacto_29_50, exacto_29_51, exacto_29_52, exacto_29_53, exacto_29_54, exacto_29_55, exacto_29_56, h14exacto_29_57, exacto_29_58, exacto_29_59, exacto_29_60, exacto_29_61, exacto_29_62, exacto_29_63, exacto_29_64, exacto_29_65, exacto_29_66, exacto_29_67, exacto_29_68, exacto_29_69, exacto_29_70, exacto_29_71, exacto_29_72, exacto_29_73, exacto_29_74, exacto_29_75, exacto_29_76]
theorem exactoRow_t30 : exactoRow t30 = true := by
  simp [tilesH14, exactoRow, exacto_30_0, exacto_30_1, exacto_30_2, exacto_30_3, exacto_30_4, exacto_30_5, exacto_30_6, exacto_30_7, exacto_30_8, exacto_30_9, exacto_30_10, exacto_30_11, exacto_30_12, exacto_30_13, exacto_30_14, exacto_30_15, exacto_30_16, exacto_30_17, exacto_30_18, exacto_30_19, exacto_30_20, exacto_30_21, exacto_30_22, exacto_30_23, exacto_30_24, exacto_30_25, exacto_30_26, exacto_30_27, exacto_30_28, exacto_30_29, exacto_30_31, exacto_30_32, exacto_30_33, exacto_30_34, exacto_30_35, exacto_30_36, exacto_30_37, exacto_30_38, exacto_30_39, exacto_30_40, exacto_30_41, exacto_30_42, exacto_30_43, exacto_30_44, exacto_30_45, exacto_30_46, exacto_30_47, exacto_30_48, exacto_30_49, exacto_30_50, exacto_30_51, exacto_30_52, exacto_30_53, exacto_30_54, exacto_30_55, exacto_30_56, h14exacto_30_57, exacto_30_58, exacto_30_59, exacto_30_60, exacto_30_61, exacto_30_62, exacto_30_63, exacto_30_64, exacto_30_65, exacto_30_66, exacto_30_67, exacto_30_68, exacto_30_69, exacto_30_70, exacto_30_71, exacto_30_72, exacto_30_73, exacto_30_74, exacto_30_75, exacto_30_76]
theorem exactoRow_t31 : exactoRow t31 = true := by
  simp [tilesH14, exactoRow, exacto_31_0, exacto_31_1, exacto_31_2, exacto_31_3, exacto_31_4, exacto_31_5, exacto_31_6, exacto_31_7, exacto_31_8, exacto_31_9, exacto_31_10, exacto_31_11, exacto_31_12, exacto_31_13, exacto_31_14, exacto_31_15, exacto_31_16, exacto_31_17, exacto_31_18, exacto_31_19, exacto_31_20, exacto_31_21, exacto_31_22, exacto_31_23, exacto_31_24, exacto_31_25, exacto_31_26, exacto_31_27, exacto_31_28, exacto_31_29, exacto_31_30, exacto_31_32, exacto_31_33, exacto_31_34, exacto_31_35, exacto_31_36, exacto_31_37, exacto_31_38, exacto_31_39, exacto_31_40, exacto_31_41, exacto_31_42, exacto_31_43, exacto_31_44, exacto_31_45, exacto_31_46, exacto_31_47, exacto_31_48, exacto_31_49, exacto_31_50, exacto_31_51, exacto_31_52, exacto_31_53, exacto_31_54, exacto_31_55, exacto_31_56, h14exacto_31_57, exacto_31_58, exacto_31_59, exacto_31_60, exacto_31_61, exacto_31_62, exacto_31_63, exacto_31_64, exacto_31_65, exacto_31_66, exacto_31_67, exacto_31_68, exacto_31_69, exacto_31_70, exacto_31_71, exacto_31_72, exacto_31_73, exacto_31_74, exacto_31_75, exacto_31_76]
theorem exactoRow_t32 : exactoRow t32 = true := by
  simp [tilesH14, exactoRow, exacto_32_0, exacto_32_1, exacto_32_2, exacto_32_3, exacto_32_4, exacto_32_5, exacto_32_6, exacto_32_7, exacto_32_8, exacto_32_9, exacto_32_10, exacto_32_11, exacto_32_12, exacto_32_13, exacto_32_14, exacto_32_15, exacto_32_16, exacto_32_17, exacto_32_18, exacto_32_19, exacto_32_20, exacto_32_21, exacto_32_22, exacto_32_23, exacto_32_24, exacto_32_25, exacto_32_26, exacto_32_27, exacto_32_28, exacto_32_29, exacto_32_30, exacto_32_31, exacto_32_33, exacto_32_34, exacto_32_35, exacto_32_36, exacto_32_37, exacto_32_38, exacto_32_39, exacto_32_40, exacto_32_41, exacto_32_42, exacto_32_43, exacto_32_44, exacto_32_45, exacto_32_46, exacto_32_47, exacto_32_48, exacto_32_49, exacto_32_50, exacto_32_51, exacto_32_52, exacto_32_53, exacto_32_54, exacto_32_55, exacto_32_56, h14exacto_32_57, exacto_32_58, exacto_32_59, exacto_32_60, exacto_32_61, exacto_32_62, exacto_32_63, exacto_32_64, exacto_32_65, exacto_32_66, exacto_32_67, exacto_32_68, exacto_32_69, exacto_32_70, exacto_32_71, exacto_32_72, exacto_32_73, exacto_32_74, exacto_32_75, exacto_32_76]
theorem exactoRow_t33 : exactoRow t33 = true := by
  simp [tilesH14, exactoRow, exacto_33_0, exacto_33_1, exacto_33_2, exacto_33_3, exacto_33_4, exacto_33_5, exacto_33_6, exacto_33_7, exacto_33_8, exacto_33_9, exacto_33_10, exacto_33_11, exacto_33_12, exacto_33_13, exacto_33_14, exacto_33_15, exacto_33_16, exacto_33_17, exacto_33_18, exacto_33_19, exacto_33_20, exacto_33_21, exacto_33_22, exacto_33_23, exacto_33_24, exacto_33_25, exacto_33_26, exacto_33_27, exacto_33_28, exacto_33_29, exacto_33_30, exacto_33_31, exacto_33_32, exacto_33_34, exacto_33_35, exacto_33_36, exacto_33_37, exacto_33_38, exacto_33_39, exacto_33_40, exacto_33_41, exacto_33_42, exacto_33_43, exacto_33_44, exacto_33_45, exacto_33_46, exacto_33_47, exacto_33_48, exacto_33_49, exacto_33_50, exacto_33_51, exacto_33_52, exacto_33_53, exacto_33_54, exacto_33_55, exacto_33_56, h14exacto_33_57, exacto_33_58, exacto_33_59, exacto_33_60, exacto_33_61, exacto_33_62, exacto_33_63, exacto_33_64, exacto_33_65, exacto_33_66, exacto_33_67, exacto_33_68, exacto_33_69, exacto_33_70, exacto_33_71, exacto_33_72, exacto_33_73, exacto_33_74, exacto_33_75, exacto_33_76]
theorem exactoRow_t34 : exactoRow t34 = true := by
  simp [tilesH14, exactoRow, exacto_34_0, exacto_34_1, exacto_34_2, exacto_34_3, exacto_34_4, exacto_34_5, exacto_34_6, exacto_34_7, exacto_34_8, exacto_34_9, exacto_34_10, exacto_34_11, exacto_34_12, exacto_34_13, exacto_34_14, exacto_34_15, exacto_34_16, exacto_34_17, exacto_34_18, exacto_34_19, exacto_34_20, exacto_34_21, exacto_34_22, exacto_34_23, exacto_34_24, exacto_34_25, exacto_34_26, exacto_34_27, exacto_34_28, exacto_34_29, exacto_34_30, exacto_34_31, exacto_34_32, exacto_34_33, exacto_34_35, exacto_34_36, exacto_34_37, exacto_34_38, exacto_34_39, exacto_34_40, exacto_34_41, exacto_34_42, exacto_34_43, exacto_34_44, exacto_34_45, exacto_34_46, exacto_34_47, exacto_34_48, exacto_34_49, exacto_34_50, exacto_34_51, exacto_34_52, exacto_34_53, exacto_34_54, exacto_34_55, exacto_34_56, h14exacto_34_57, exacto_34_58, exacto_34_59, exacto_34_60, exacto_34_61, exacto_34_62, exacto_34_63, exacto_34_64, exacto_34_65, exacto_34_66, exacto_34_67, exacto_34_68, exacto_34_69, exacto_34_70, exacto_34_71, exacto_34_72, exacto_34_73, exacto_34_74, exacto_34_75, exacto_34_76]
theorem exactoRow_t35 : exactoRow t35 = true := by
  simp [tilesH14, exactoRow, exacto_35_0, exacto_35_1, exacto_35_2, exacto_35_3, exacto_35_4, exacto_35_5, exacto_35_6, exacto_35_7, exacto_35_8, exacto_35_9, exacto_35_10, exacto_35_11, exacto_35_12, exacto_35_13, exacto_35_14, exacto_35_15, exacto_35_16, exacto_35_17, exacto_35_18, exacto_35_19, exacto_35_20, exacto_35_21, exacto_35_22, exacto_35_23, exacto_35_24, exacto_35_25, exacto_35_26, exacto_35_27, exacto_35_28, exacto_35_29, exacto_35_30, exacto_35_31, exacto_35_32, exacto_35_33, exacto_35_34, exacto_35_36, exacto_35_37, exacto_35_38, exacto_35_39, exacto_35_40, exacto_35_41, exacto_35_42, exacto_35_43, exacto_35_44, exacto_35_45, exacto_35_46, exacto_35_47, exacto_35_48, exacto_35_49, exacto_35_50, exacto_35_51, exacto_35_52, exacto_35_53, exacto_35_54, exacto_35_55, exacto_35_56, h14exacto_35_57, exacto_35_58, exacto_35_59, exacto_35_60, exacto_35_61, exacto_35_62, exacto_35_63, exacto_35_64, exacto_35_65, exacto_35_66, exacto_35_67, exacto_35_68, exacto_35_69, exacto_35_70, exacto_35_71, exacto_35_72, exacto_35_73, exacto_35_74, exacto_35_75, exacto_35_76]
theorem exactoRow_t36 : exactoRow t36 = true := by
  simp [tilesH14, exactoRow, exacto_36_0, exacto_36_1, exacto_36_2, exacto_36_3, exacto_36_4, exacto_36_5, exacto_36_6, exacto_36_7, exacto_36_8, exacto_36_9, exacto_36_10, exacto_36_11, exacto_36_12, exacto_36_13, exacto_36_14, exacto_36_15, exacto_36_16, exacto_36_17, exacto_36_18, exacto_36_19, exacto_36_20, exacto_36_21, exacto_36_22, exacto_36_23, exacto_36_24, exacto_36_25, exacto_36_26, exacto_36_27, exacto_36_28, exacto_36_29, exacto_36_30, exacto_36_31, exacto_36_32, exacto_36_33, exacto_36_34, exacto_36_35, exacto_36_37, exacto_36_38, exacto_36_39, exacto_36_40, exacto_36_41, exacto_36_42, exacto_36_43, exacto_36_44, exacto_36_45, exacto_36_46, exacto_36_47, exacto_36_48, exacto_36_49, exacto_36_50, exacto_36_51, exacto_36_52, exacto_36_53, exacto_36_54, exacto_36_55, exacto_36_56, h14exacto_36_57, exacto_36_58, exacto_36_59, exacto_36_60, exacto_36_61, exacto_36_62, exacto_36_63, exacto_36_64, exacto_36_65, exacto_36_66, exacto_36_67, exacto_36_68, exacto_36_69, exacto_36_70, exacto_36_71, exacto_36_72, exacto_36_73, exacto_36_74, exacto_36_75, exacto_36_76]
theorem exactoRow_t37 : exactoRow t37 = true := by
  simp [tilesH14, exactoRow, exacto_37_0, exacto_37_1, exacto_37_2, exacto_37_3, exacto_37_4, exacto_37_5, exacto_37_6, exacto_37_7, exacto_37_8, exacto_37_9, exacto_37_10, exacto_37_11, exacto_37_12, exacto_37_13, exacto_37_14, exacto_37_15, exacto_37_16, exacto_37_17, exacto_37_18, exacto_37_19, exacto_37_20, exacto_37_21, exacto_37_22, exacto_37_23, exacto_37_24, exacto_37_25, exacto_37_26, exacto_37_27, exacto_37_28, exacto_37_29, exacto_37_30, exacto_37_31, exacto_37_32, exacto_37_33, exacto_37_34, exacto_37_35, exacto_37_36, exacto_37_38, exacto_37_39, exacto_37_40, exacto_37_41, exacto_37_42, exacto_37_43, exacto_37_44, exacto_37_45, exacto_37_46, exacto_37_47, exacto_37_48, exacto_37_49, exacto_37_50, exacto_37_51, exacto_37_52, exacto_37_53, exacto_37_54, exacto_37_55, exacto_37_56, h14exacto_37_57, exacto_37_58, exacto_37_59, exacto_37_60, exacto_37_61, exacto_37_62, exacto_37_63, exacto_37_64, exacto_37_65, exacto_37_66, exacto_37_67, exacto_37_68, exacto_37_69, exacto_37_70, exacto_37_71, exacto_37_72, exacto_37_73, exacto_37_74, exacto_37_75, exacto_37_76]
theorem exactoRow_t38 : exactoRow t38 = true := by
  simp [tilesH14, exactoRow, exacto_38_0, exacto_38_1, exacto_38_2, exacto_38_3, exacto_38_4, exacto_38_5, exacto_38_6, exacto_38_7, exacto_38_8, exacto_38_9, exacto_38_10, exacto_38_11, exacto_38_12, exacto_38_13, exacto_38_14, exacto_38_15, exacto_38_16, exacto_38_17, exacto_38_18, exacto_38_19, exacto_38_20, exacto_38_21, exacto_38_22, exacto_38_23, exacto_38_24, exacto_38_25, exacto_38_26, exacto_38_27, exacto_38_28, exacto_38_29, exacto_38_30, exacto_38_31, exacto_38_32, exacto_38_33, exacto_38_34, exacto_38_35, exacto_38_36, exacto_38_37, exacto_38_39, exacto_38_40, exacto_38_41, exacto_38_42, exacto_38_43, exacto_38_44, exacto_38_45, exacto_38_46, exacto_38_47, exacto_38_48, exacto_38_49, exacto_38_50, exacto_38_51, exacto_38_52, exacto_38_53, exacto_38_54, exacto_38_55, exacto_38_56, h14exacto_38_57, exacto_38_58, exacto_38_59, exacto_38_60, exacto_38_61, exacto_38_62, exacto_38_63, exacto_38_64, exacto_38_65, exacto_38_66, exacto_38_67, exacto_38_68, exacto_38_69, exacto_38_70, exacto_38_71, exacto_38_72, exacto_38_73, exacto_38_74, exacto_38_75, exacto_38_76]
theorem exactoRow_t39 : exactoRow t39 = true := by
  simp [tilesH14, exactoRow, exacto_39_0, exacto_39_1, exacto_39_2, exacto_39_3, exacto_39_4, exacto_39_5, exacto_39_6, exacto_39_7, exacto_39_8, exacto_39_9, exacto_39_10, exacto_39_11, exacto_39_12, exacto_39_13, exacto_39_14, exacto_39_15, exacto_39_16, exacto_39_17, exacto_39_18, exacto_39_19, exacto_39_20, exacto_39_21, exacto_39_22, exacto_39_23, exacto_39_24, exacto_39_25, exacto_39_26, exacto_39_27, exacto_39_28, exacto_39_29, exacto_39_30, exacto_39_31, exacto_39_32, exacto_39_33, exacto_39_34, exacto_39_35, exacto_39_36, exacto_39_37, exacto_39_38, exacto_39_40, exacto_39_41, exacto_39_42, exacto_39_43, exacto_39_44, exacto_39_45, exacto_39_46, exacto_39_47, exacto_39_48, exacto_39_49, exacto_39_50, exacto_39_51, exacto_39_52, exacto_39_53, exacto_39_54, exacto_39_55, exacto_39_56, h14exacto_39_57, exacto_39_58, exacto_39_59, exacto_39_60, exacto_39_61, exacto_39_62, exacto_39_63, exacto_39_64, exacto_39_65, exacto_39_66, exacto_39_67, exacto_39_68, exacto_39_69, exacto_39_70, exacto_39_71, exacto_39_72, exacto_39_73, exacto_39_74, exacto_39_75, exacto_39_76]
theorem exactoRow_t40 : exactoRow t40 = true := by
  simp [tilesH14, exactoRow, exacto_40_0, exacto_40_1, exacto_40_2, exacto_40_3, exacto_40_4, exacto_40_5, exacto_40_6, exacto_40_7, exacto_40_8, exacto_40_9, exacto_40_10, exacto_40_11, exacto_40_12, exacto_40_13, exacto_40_14, exacto_40_15, exacto_40_16, exacto_40_17, exacto_40_18, exacto_40_19, exacto_40_20, exacto_40_21, exacto_40_22, exacto_40_23, exacto_40_24, exacto_40_25, exacto_40_26, exacto_40_27, exacto_40_28, exacto_40_29, exacto_40_30, exacto_40_31, exacto_40_32, exacto_40_33, exacto_40_34, exacto_40_35, exacto_40_36, exacto_40_37, exacto_40_38, exacto_40_39, exacto_40_41, exacto_40_42, exacto_40_43, exacto_40_44, exacto_40_45, exacto_40_46, exacto_40_47, exacto_40_48, exacto_40_49, exacto_40_50, exacto_40_51, exacto_40_52, exacto_40_53, exacto_40_54, exacto_40_55, exacto_40_56, h14exacto_40_57, exacto_40_58, exacto_40_59, exacto_40_60, exacto_40_61, exacto_40_62, exacto_40_63, exacto_40_64, exacto_40_65, exacto_40_66, exacto_40_67, exacto_40_68, exacto_40_69, exacto_40_70, exacto_40_71, exacto_40_72, exacto_40_73, exacto_40_74, exacto_40_75, exacto_40_76]
theorem exactoRow_t41 : exactoRow t41 = true := by
  simp [tilesH14, exactoRow, exacto_41_0, exacto_41_1, exacto_41_2, exacto_41_3, exacto_41_4, exacto_41_5, exacto_41_6, exacto_41_7, exacto_41_8, exacto_41_9, exacto_41_10, exacto_41_11, exacto_41_12, exacto_41_13, exacto_41_14, exacto_41_15, exacto_41_16, exacto_41_17, exacto_41_18, exacto_41_19, exacto_41_20, exacto_41_21, exacto_41_22, exacto_41_23, exacto_41_24, exacto_41_25, exacto_41_26, exacto_41_27, exacto_41_28, exacto_41_29, exacto_41_30, exacto_41_31, exacto_41_32, exacto_41_33, exacto_41_34, exacto_41_35, exacto_41_36, exacto_41_37, exacto_41_38, exacto_41_39, exacto_41_40, exacto_41_42, exacto_41_43, exacto_41_44, exacto_41_45, exacto_41_46, exacto_41_47, exacto_41_48, exacto_41_49, exacto_41_50, exacto_41_51, exacto_41_52, exacto_41_53, exacto_41_54, exacto_41_55, exacto_41_56, h14exacto_41_57, exacto_41_58, exacto_41_59, exacto_41_60, exacto_41_61, exacto_41_62, exacto_41_63, exacto_41_64, exacto_41_65, exacto_41_66, exacto_41_67, exacto_41_68, exacto_41_69, exacto_41_70, exacto_41_71, exacto_41_72, exacto_41_73, exacto_41_74, exacto_41_75, exacto_41_76]
theorem exactoRow_t42 : exactoRow t42 = true := by
  simp [tilesH14, exactoRow, exacto_42_0, exacto_42_1, exacto_42_2, exacto_42_3, exacto_42_4, exacto_42_5, exacto_42_6, exacto_42_7, exacto_42_8, exacto_42_9, exacto_42_10, exacto_42_11, exacto_42_12, exacto_42_13, exacto_42_14, exacto_42_15, exacto_42_16, exacto_42_17, exacto_42_18, exacto_42_19, exacto_42_20, exacto_42_21, exacto_42_22, exacto_42_23, exacto_42_24, exacto_42_25, exacto_42_26, exacto_42_27, exacto_42_28, exacto_42_29, exacto_42_30, exacto_42_31, exacto_42_32, exacto_42_33, exacto_42_34, exacto_42_35, exacto_42_36, exacto_42_37, exacto_42_38, exacto_42_39, exacto_42_40, exacto_42_41, exacto_42_43, exacto_42_44, exacto_42_45, exacto_42_46, exacto_42_47, exacto_42_48, exacto_42_49, exacto_42_50, exacto_42_51, exacto_42_52, exacto_42_53, exacto_42_54, exacto_42_55, exacto_42_56, h14exacto_42_57, exacto_42_58, exacto_42_59, exacto_42_60, exacto_42_61, exacto_42_62, exacto_42_63, exacto_42_64, exacto_42_65, exacto_42_66, exacto_42_67, exacto_42_68, exacto_42_69, exacto_42_70, exacto_42_71, exacto_42_72, exacto_42_73, exacto_42_74, exacto_42_75, exacto_42_76]
theorem exactoRow_t43 : exactoRow t43 = true := by
  simp [tilesH14, exactoRow, exacto_43_0, exacto_43_1, exacto_43_2, exacto_43_3, exacto_43_4, exacto_43_5, exacto_43_6, exacto_43_7, exacto_43_8, exacto_43_9, exacto_43_10, exacto_43_11, exacto_43_12, exacto_43_13, exacto_43_14, exacto_43_15, exacto_43_16, exacto_43_17, exacto_43_18, exacto_43_19, exacto_43_20, exacto_43_21, exacto_43_22, exacto_43_23, exacto_43_24, exacto_43_25, exacto_43_26, exacto_43_27, exacto_43_28, exacto_43_29, exacto_43_30, exacto_43_31, exacto_43_32, exacto_43_33, exacto_43_34, exacto_43_35, exacto_43_36, exacto_43_37, exacto_43_38, exacto_43_39, exacto_43_40, exacto_43_41, exacto_43_42, exacto_43_44, exacto_43_45, exacto_43_46, exacto_43_47, exacto_43_48, exacto_43_49, exacto_43_50, exacto_43_51, exacto_43_52, exacto_43_53, exacto_43_54, exacto_43_55, exacto_43_56, h14exacto_43_57, exacto_43_58, exacto_43_59, exacto_43_60, exacto_43_61, exacto_43_62, exacto_43_63, exacto_43_64, exacto_43_65, exacto_43_66, exacto_43_67, exacto_43_68, exacto_43_69, exacto_43_70, exacto_43_71, exacto_43_72, exacto_43_73, exacto_43_74, exacto_43_75, exacto_43_76]
theorem exactoRow_t44 : exactoRow t44 = true := by
  simp [tilesH14, exactoRow, exacto_44_0, exacto_44_1, exacto_44_2, exacto_44_3, exacto_44_4, exacto_44_5, exacto_44_6, exacto_44_7, exacto_44_8, exacto_44_9, exacto_44_10, exacto_44_11, exacto_44_12, exacto_44_13, exacto_44_14, exacto_44_15, exacto_44_16, exacto_44_17, exacto_44_18, exacto_44_19, exacto_44_20, exacto_44_21, exacto_44_22, exacto_44_23, exacto_44_24, exacto_44_25, exacto_44_26, exacto_44_27, exacto_44_28, exacto_44_29, exacto_44_30, exacto_44_31, exacto_44_32, exacto_44_33, exacto_44_34, exacto_44_35, exacto_44_36, exacto_44_37, exacto_44_38, exacto_44_39, exacto_44_40, exacto_44_41, exacto_44_42, exacto_44_43, exacto_44_45, exacto_44_46, exacto_44_47, exacto_44_48, exacto_44_49, exacto_44_50, exacto_44_51, exacto_44_52, exacto_44_53, exacto_44_54, exacto_44_55, exacto_44_56, h14exacto_44_57, exacto_44_58, exacto_44_59, exacto_44_60, exacto_44_61, exacto_44_62, exacto_44_63, exacto_44_64, exacto_44_65, exacto_44_66, exacto_44_67, exacto_44_68, exacto_44_69, exacto_44_70, exacto_44_71, exacto_44_72, exacto_44_73, exacto_44_74, exacto_44_75, exacto_44_76]
theorem exactoRow_t45 : exactoRow t45 = true := by
  simp [tilesH14, exactoRow, exacto_45_0, exacto_45_1, exacto_45_2, exacto_45_3, exacto_45_4, exacto_45_5, exacto_45_6, exacto_45_7, exacto_45_8, exacto_45_9, exacto_45_10, exacto_45_11, exacto_45_12, exacto_45_13, exacto_45_14, exacto_45_15, exacto_45_16, exacto_45_17, exacto_45_18, exacto_45_19, exacto_45_20, exacto_45_21, exacto_45_22, exacto_45_23, exacto_45_24, exacto_45_25, exacto_45_26, exacto_45_27, exacto_45_28, exacto_45_29, exacto_45_30, exacto_45_31, exacto_45_32, exacto_45_33, exacto_45_34, exacto_45_35, exacto_45_36, exacto_45_37, exacto_45_38, exacto_45_39, exacto_45_40, exacto_45_41, exacto_45_42, exacto_45_43, exacto_45_44, exacto_45_46, exacto_45_47, exacto_45_48, exacto_45_49, exacto_45_50, exacto_45_51, exacto_45_52, exacto_45_53, exacto_45_54, exacto_45_55, exacto_45_56, h14exacto_45_57, exacto_45_58, exacto_45_59, exacto_45_60, exacto_45_61, exacto_45_62, exacto_45_63, exacto_45_64, exacto_45_65, exacto_45_66, exacto_45_67, exacto_45_68, exacto_45_69, exacto_45_70, exacto_45_71, exacto_45_72, exacto_45_73, exacto_45_74, exacto_45_75, exacto_45_76]
theorem exactoRow_t46 : exactoRow t46 = true := by
  simp [tilesH14, exactoRow, exacto_46_0, exacto_46_1, exacto_46_2, exacto_46_3, exacto_46_4, exacto_46_5, exacto_46_6, exacto_46_7, exacto_46_8, exacto_46_9, exacto_46_10, exacto_46_11, exacto_46_12, exacto_46_13, exacto_46_14, exacto_46_15, exacto_46_16, exacto_46_17, exacto_46_18, exacto_46_19, exacto_46_20, exacto_46_21, exacto_46_22, exacto_46_23, exacto_46_24, exacto_46_25, exacto_46_26, exacto_46_27, exacto_46_28, exacto_46_29, exacto_46_30, exacto_46_31, exacto_46_32, exacto_46_33, exacto_46_34, exacto_46_35, exacto_46_36, exacto_46_37, exacto_46_38, exacto_46_39, exacto_46_40, exacto_46_41, exacto_46_42, exacto_46_43, exacto_46_44, exacto_46_45, exacto_46_47, exacto_46_48, exacto_46_49, exacto_46_50, exacto_46_51, exacto_46_52, exacto_46_53, exacto_46_54, exacto_46_55, exacto_46_56, h14exacto_46_57, exacto_46_58, exacto_46_59, exacto_46_60, exacto_46_61, exacto_46_62, exacto_46_63, exacto_46_64, exacto_46_65, exacto_46_66, exacto_46_67, exacto_46_68, exacto_46_69, exacto_46_70, exacto_46_71, exacto_46_72, exacto_46_73, exacto_46_74, exacto_46_75, exacto_46_76]
theorem exactoRow_t47 : exactoRow t47 = true := by
  simp [tilesH14, exactoRow, exacto_47_0, exacto_47_1, exacto_47_2, exacto_47_3, exacto_47_4, exacto_47_5, exacto_47_6, exacto_47_7, exacto_47_8, exacto_47_9, exacto_47_10, exacto_47_11, exacto_47_12, exacto_47_13, exacto_47_14, exacto_47_15, exacto_47_16, exacto_47_17, exacto_47_18, exacto_47_19, exacto_47_20, exacto_47_21, exacto_47_22, exacto_47_23, exacto_47_24, exacto_47_25, exacto_47_26, exacto_47_27, exacto_47_28, exacto_47_29, exacto_47_30, exacto_47_31, exacto_47_32, exacto_47_33, exacto_47_34, exacto_47_35, exacto_47_36, exacto_47_37, exacto_47_38, exacto_47_39, exacto_47_40, exacto_47_41, exacto_47_42, exacto_47_43, exacto_47_44, exacto_47_45, exacto_47_46, exacto_47_48, exacto_47_49, exacto_47_50, exacto_47_51, exacto_47_52, exacto_47_53, exacto_47_54, exacto_47_55, exacto_47_56, h14exacto_47_57, exacto_47_58, exacto_47_59, exacto_47_60, exacto_47_61, exacto_47_62, exacto_47_63, exacto_47_64, exacto_47_65, exacto_47_66, exacto_47_67, exacto_47_68, exacto_47_69, exacto_47_70, exacto_47_71, exacto_47_72, exacto_47_73, exacto_47_74, exacto_47_75, exacto_47_76]
theorem exactoRow_t48 : exactoRow t48 = true := by
  simp [tilesH14, exactoRow, exacto_48_0, exacto_48_1, exacto_48_2, exacto_48_3, exacto_48_4, exacto_48_5, exacto_48_6, exacto_48_7, exacto_48_8, exacto_48_9, exacto_48_10, exacto_48_11, exacto_48_12, exacto_48_13, exacto_48_14, exacto_48_15, exacto_48_16, exacto_48_17, exacto_48_18, exacto_48_19, exacto_48_20, exacto_48_21, exacto_48_22, exacto_48_23, exacto_48_24, exacto_48_25, exacto_48_26, exacto_48_27, exacto_48_28, exacto_48_29, exacto_48_30, exacto_48_31, exacto_48_32, exacto_48_33, exacto_48_34, exacto_48_35, exacto_48_36, exacto_48_37, exacto_48_38, exacto_48_39, exacto_48_40, exacto_48_41, exacto_48_42, exacto_48_43, exacto_48_44, exacto_48_45, exacto_48_46, exacto_48_47, exacto_48_49, exacto_48_50, exacto_48_51, exacto_48_52, exacto_48_53, exacto_48_54, exacto_48_55, exacto_48_56, h14exacto_48_57, exacto_48_58, exacto_48_59, exacto_48_60, exacto_48_61, exacto_48_62, exacto_48_63, exacto_48_64, exacto_48_65, exacto_48_66, exacto_48_67, exacto_48_68, exacto_48_69, exacto_48_70, exacto_48_71, exacto_48_72, exacto_48_73, exacto_48_74, exacto_48_75, exacto_48_76]
theorem exactoRow_t49 : exactoRow t49 = true := by
  simp [tilesH14, exactoRow, exacto_49_0, exacto_49_1, exacto_49_2, exacto_49_3, exacto_49_4, exacto_49_5, exacto_49_6, exacto_49_7, exacto_49_8, exacto_49_9, exacto_49_10, exacto_49_11, exacto_49_12, exacto_49_13, exacto_49_14, exacto_49_15, exacto_49_16, exacto_49_17, exacto_49_18, exacto_49_19, exacto_49_20, exacto_49_21, exacto_49_22, exacto_49_23, exacto_49_24, exacto_49_25, exacto_49_26, exacto_49_27, exacto_49_28, exacto_49_29, exacto_49_30, exacto_49_31, exacto_49_32, exacto_49_33, exacto_49_34, exacto_49_35, exacto_49_36, exacto_49_37, exacto_49_38, exacto_49_39, exacto_49_40, exacto_49_41, exacto_49_42, exacto_49_43, exacto_49_44, exacto_49_45, exacto_49_46, exacto_49_47, exacto_49_48, exacto_49_50, exacto_49_51, exacto_49_52, exacto_49_53, exacto_49_54, exacto_49_55, exacto_49_56, h14exacto_49_57, exacto_49_58, exacto_49_59, exacto_49_60, exacto_49_61, exacto_49_62, exacto_49_63, exacto_49_64, exacto_49_65, exacto_49_66, exacto_49_67, exacto_49_68, exacto_49_69, exacto_49_70, exacto_49_71, exacto_49_72, exacto_49_73, exacto_49_74, exacto_49_75, exacto_49_76]
theorem exactoRow_t50 : exactoRow t50 = true := by
  simp [tilesH14, exactoRow, exacto_50_0, exacto_50_1, exacto_50_2, exacto_50_3, exacto_50_4, exacto_50_5, exacto_50_6, exacto_50_7, exacto_50_8, exacto_50_9, exacto_50_10, exacto_50_11, exacto_50_12, exacto_50_13, exacto_50_14, exacto_50_15, exacto_50_16, exacto_50_17, exacto_50_18, exacto_50_19, exacto_50_20, exacto_50_21, exacto_50_22, exacto_50_23, exacto_50_24, exacto_50_25, exacto_50_26, exacto_50_27, exacto_50_28, exacto_50_29, exacto_50_30, exacto_50_31, exacto_50_32, exacto_50_33, exacto_50_34, exacto_50_35, exacto_50_36, exacto_50_37, exacto_50_38, exacto_50_39, exacto_50_40, exacto_50_41, exacto_50_42, exacto_50_43, exacto_50_44, exacto_50_45, exacto_50_46, exacto_50_47, exacto_50_48, exacto_50_49, exacto_50_51, exacto_50_52, exacto_50_53, exacto_50_54, exacto_50_55, exacto_50_56, h14exacto_50_57, exacto_50_58, exacto_50_59, exacto_50_60, exacto_50_61, exacto_50_62, exacto_50_63, exacto_50_64, exacto_50_65, exacto_50_66, exacto_50_67, exacto_50_68, exacto_50_69, exacto_50_70, exacto_50_71, exacto_50_72, exacto_50_73, exacto_50_74, exacto_50_75, exacto_50_76]
theorem exactoRow_t51 : exactoRow t51 = true := by
  simp [tilesH14, exactoRow, exacto_51_0, exacto_51_1, exacto_51_2, exacto_51_3, exacto_51_4, exacto_51_5, exacto_51_6, exacto_51_7, exacto_51_8, exacto_51_9, exacto_51_10, exacto_51_11, exacto_51_12, exacto_51_13, exacto_51_14, exacto_51_15, exacto_51_16, exacto_51_17, exacto_51_18, exacto_51_19, exacto_51_20, exacto_51_21, exacto_51_22, exacto_51_23, exacto_51_24, exacto_51_25, exacto_51_26, exacto_51_27, exacto_51_28, exacto_51_29, exacto_51_30, exacto_51_31, exacto_51_32, exacto_51_33, exacto_51_34, exacto_51_35, exacto_51_36, exacto_51_37, exacto_51_38, exacto_51_39, exacto_51_40, exacto_51_41, exacto_51_42, exacto_51_43, exacto_51_44, exacto_51_45, exacto_51_46, exacto_51_47, exacto_51_48, exacto_51_49, exacto_51_50, exacto_51_52, exacto_51_53, exacto_51_54, exacto_51_55, exacto_51_56, h14exacto_51_57, exacto_51_58, exacto_51_59, exacto_51_60, exacto_51_61, exacto_51_62, exacto_51_63, exacto_51_64, exacto_51_65, exacto_51_66, exacto_51_67, exacto_51_68, exacto_51_69, exacto_51_70, exacto_51_71, exacto_51_72, exacto_51_73, exacto_51_74, exacto_51_75, exacto_51_76]
theorem exactoRow_t52 : exactoRow t52 = true := by
  simp [tilesH14, exactoRow, exacto_52_0, exacto_52_1, exacto_52_2, exacto_52_3, exacto_52_4, exacto_52_5, exacto_52_6, exacto_52_7, exacto_52_8, exacto_52_9, exacto_52_10, exacto_52_11, exacto_52_12, exacto_52_13, exacto_52_14, exacto_52_15, exacto_52_16, exacto_52_17, exacto_52_18, exacto_52_19, exacto_52_20, exacto_52_21, exacto_52_22, exacto_52_23, exacto_52_24, exacto_52_25, exacto_52_26, exacto_52_27, exacto_52_28, exacto_52_29, exacto_52_30, exacto_52_31, exacto_52_32, exacto_52_33, exacto_52_34, exacto_52_35, exacto_52_36, exacto_52_37, exacto_52_38, exacto_52_39, exacto_52_40, exacto_52_41, exacto_52_42, exacto_52_43, exacto_52_44, exacto_52_45, exacto_52_46, exacto_52_47, exacto_52_48, exacto_52_49, exacto_52_50, exacto_52_51, exacto_52_53, exacto_52_54, exacto_52_55, exacto_52_56, h14exacto_52_57, exacto_52_58, exacto_52_59, exacto_52_60, exacto_52_61, exacto_52_62, exacto_52_63, exacto_52_64, exacto_52_65, exacto_52_66, exacto_52_67, exacto_52_68, exacto_52_69, exacto_52_70, exacto_52_71, exacto_52_72, exacto_52_73, exacto_52_74, exacto_52_75, exacto_52_76]
theorem exactoRow_t53 : exactoRow t53 = true := by
  simp [tilesH14, exactoRow, exacto_53_0, exacto_53_1, exacto_53_2, exacto_53_3, exacto_53_4, exacto_53_5, exacto_53_6, exacto_53_7, exacto_53_8, exacto_53_9, exacto_53_10, exacto_53_11, exacto_53_12, exacto_53_13, exacto_53_14, exacto_53_15, exacto_53_16, exacto_53_17, exacto_53_18, exacto_53_19, exacto_53_20, exacto_53_21, exacto_53_22, exacto_53_23, exacto_53_24, exacto_53_25, exacto_53_26, exacto_53_27, exacto_53_28, exacto_53_29, exacto_53_30, exacto_53_31, exacto_53_32, exacto_53_33, exacto_53_34, exacto_53_35, exacto_53_36, exacto_53_37, exacto_53_38, exacto_53_39, exacto_53_40, exacto_53_41, exacto_53_42, exacto_53_43, exacto_53_44, exacto_53_45, exacto_53_46, exacto_53_47, exacto_53_48, exacto_53_49, exacto_53_50, exacto_53_51, exacto_53_52, exacto_53_54, exacto_53_55, exacto_53_56, h14exacto_53_57, exacto_53_58, exacto_53_59, exacto_53_60, exacto_53_61, exacto_53_62, exacto_53_63, exacto_53_64, exacto_53_65, exacto_53_66, exacto_53_67, exacto_53_68, exacto_53_69, exacto_53_70, exacto_53_71, exacto_53_72, exacto_53_73, exacto_53_74, exacto_53_75, exacto_53_76]
theorem exactoRow_t54 : exactoRow t54 = true := by
  simp [tilesH14, exactoRow, exacto_54_0, exacto_54_1, exacto_54_2, exacto_54_3, exacto_54_4, exacto_54_5, exacto_54_6, exacto_54_7, exacto_54_8, exacto_54_9, exacto_54_10, exacto_54_11, exacto_54_12, exacto_54_13, exacto_54_14, exacto_54_15, exacto_54_16, exacto_54_17, exacto_54_18, exacto_54_19, exacto_54_20, exacto_54_21, exacto_54_22, exacto_54_23, exacto_54_24, exacto_54_25, exacto_54_26, exacto_54_27, exacto_54_28, exacto_54_29, exacto_54_30, exacto_54_31, exacto_54_32, exacto_54_33, exacto_54_34, exacto_54_35, exacto_54_36, exacto_54_37, exacto_54_38, exacto_54_39, exacto_54_40, exacto_54_41, exacto_54_42, exacto_54_43, exacto_54_44, exacto_54_45, exacto_54_46, exacto_54_47, exacto_54_48, exacto_54_49, exacto_54_50, exacto_54_51, exacto_54_52, exacto_54_53, exacto_54_55, exacto_54_56, h14exacto_54_57, exacto_54_58, exacto_54_59, exacto_54_60, exacto_54_61, exacto_54_62, exacto_54_63, exacto_54_64, exacto_54_65, exacto_54_66, exacto_54_67, exacto_54_68, exacto_54_69, exacto_54_70, exacto_54_71, exacto_54_72, exacto_54_73, exacto_54_74, exacto_54_75, exacto_54_76]
theorem exactoRow_t55 : exactoRow t55 = true := by
  simp [tilesH14, exactoRow, exacto_55_0, exacto_55_1, exacto_55_2, exacto_55_3, exacto_55_4, exacto_55_5, exacto_55_6, exacto_55_7, exacto_55_8, exacto_55_9, exacto_55_10, exacto_55_11, exacto_55_12, exacto_55_13, exacto_55_14, exacto_55_15, exacto_55_16, exacto_55_17, exacto_55_18, exacto_55_19, exacto_55_20, exacto_55_21, exacto_55_22, exacto_55_23, exacto_55_24, exacto_55_25, exacto_55_26, exacto_55_27, exacto_55_28, exacto_55_29, exacto_55_30, exacto_55_31, exacto_55_32, exacto_55_33, exacto_55_34, exacto_55_35, exacto_55_36, exacto_55_37, exacto_55_38, exacto_55_39, exacto_55_40, exacto_55_41, exacto_55_42, exacto_55_43, exacto_55_44, exacto_55_45, exacto_55_46, exacto_55_47, exacto_55_48, exacto_55_49, exacto_55_50, exacto_55_51, exacto_55_52, exacto_55_53, exacto_55_54, exacto_55_56, h14exacto_55_57, exacto_55_58, exacto_55_59, exacto_55_60, exacto_55_61, exacto_55_62, exacto_55_63, exacto_55_64, exacto_55_65, exacto_55_66, exacto_55_67, exacto_55_68, exacto_55_69, exacto_55_70, exacto_55_71, exacto_55_72, exacto_55_73, exacto_55_74, exacto_55_75, exacto_55_76]
theorem exactoRow_t56 : exactoRow t56 = true := by
  simp [tilesH14, exactoRow, exacto_56_0, exacto_56_1, exacto_56_2, exacto_56_3, exacto_56_4, exacto_56_5, exacto_56_6, exacto_56_7, exacto_56_8, exacto_56_9, exacto_56_10, exacto_56_11, exacto_56_12, exacto_56_13, exacto_56_14, exacto_56_15, exacto_56_16, exacto_56_17, exacto_56_18, exacto_56_19, exacto_56_20, exacto_56_21, exacto_56_22, exacto_56_23, exacto_56_24, exacto_56_25, exacto_56_26, exacto_56_27, exacto_56_28, exacto_56_29, exacto_56_30, exacto_56_31, exacto_56_32, exacto_56_33, exacto_56_34, exacto_56_35, exacto_56_36, exacto_56_37, exacto_56_38, exacto_56_39, exacto_56_40, exacto_56_41, exacto_56_42, exacto_56_43, exacto_56_44, exacto_56_45, exacto_56_46, exacto_56_47, exacto_56_48, exacto_56_49, exacto_56_50, exacto_56_51, exacto_56_52, exacto_56_53, exacto_56_54, exacto_56_55, h14exacto_56_57, exacto_56_58, exacto_56_59, exacto_56_60, exacto_56_61, exacto_56_62, exacto_56_63, exacto_56_64, exacto_56_65, exacto_56_66, exacto_56_67, exacto_56_68, exacto_56_69, exacto_56_70, exacto_56_71, exacto_56_72, exacto_56_73, exacto_56_74, exacto_56_75, exacto_56_76]
theorem exactoRow_u57 : exactoRow u57 = true := by
  simp [tilesH14, exactoRow, h14exacto_57_0, h14exacto_57_1, h14exacto_57_2, h14exacto_57_3, h14exacto_57_4, h14exacto_57_5, h14exacto_57_6, h14exacto_57_7, h14exacto_57_8, h14exacto_57_9, h14exacto_57_10, h14exacto_57_11, h14exacto_57_12, h14exacto_57_13, h14exacto_57_14, h14exacto_57_15, h14exacto_57_16, h14exacto_57_17, h14exacto_57_18, h14exacto_57_19, h14exacto_57_20, h14exacto_57_21, h14exacto_57_22, h14exacto_57_23, h14exacto_57_24, h14exacto_57_25, h14exacto_57_26, h14exacto_57_27, h14exacto_57_28, h14exacto_57_29, h14exacto_57_30, h14exacto_57_31, h14exacto_57_32, h14exacto_57_33, h14exacto_57_34, h14exacto_57_35, h14exacto_57_36, h14exacto_57_37, h14exacto_57_38, h14exacto_57_39, h14exacto_57_40, h14exacto_57_41, h14exacto_57_42, h14exacto_57_43, h14exacto_57_44, h14exacto_57_45, h14exacto_57_46, h14exacto_57_47, h14exacto_57_48, h14exacto_57_49, h14exacto_57_50, h14exacto_57_51, h14exacto_57_52, h14exacto_57_53, h14exacto_57_54, h14exacto_57_55, h14exacto_57_56, h14exacto_57_58, h14exacto_57_59, h14exacto_57_60, h14exacto_57_61, h14exacto_57_62, h14exacto_57_63, h14exacto_57_64, h14exacto_57_65, h14exacto_57_66, h14exacto_57_67, h14exacto_57_68, h14exacto_57_69, h14exacto_57_70, h14exacto_57_71, h14exacto_57_72, h14exacto_57_73, h14exacto_57_74, h14exacto_57_75, h14exacto_57_76]
theorem exactoRow_t58 : exactoRow t58 = true := by
  simp [tilesH14, exactoRow, exacto_58_0, exacto_58_1, exacto_58_2, exacto_58_3, exacto_58_4, exacto_58_5, exacto_58_6, exacto_58_7, exacto_58_8, exacto_58_9, exacto_58_10, exacto_58_11, exacto_58_12, exacto_58_13, exacto_58_14, exacto_58_15, exacto_58_16, exacto_58_17, exacto_58_18, exacto_58_19, exacto_58_20, exacto_58_21, exacto_58_22, exacto_58_23, exacto_58_24, exacto_58_25, exacto_58_26, exacto_58_27, exacto_58_28, exacto_58_29, exacto_58_30, exacto_58_31, exacto_58_32, exacto_58_33, exacto_58_34, exacto_58_35, exacto_58_36, exacto_58_37, exacto_58_38, exacto_58_39, exacto_58_40, exacto_58_41, exacto_58_42, exacto_58_43, exacto_58_44, exacto_58_45, exacto_58_46, exacto_58_47, exacto_58_48, exacto_58_49, exacto_58_50, exacto_58_51, exacto_58_52, exacto_58_53, exacto_58_54, exacto_58_55, exacto_58_56, h14exacto_58_57, exacto_58_59, exacto_58_60, exacto_58_61, exacto_58_62, exacto_58_63, exacto_58_64, exacto_58_65, exacto_58_66, exacto_58_67, exacto_58_68, exacto_58_69, exacto_58_70, exacto_58_71, exacto_58_72, exacto_58_73, exacto_58_74, exacto_58_75, exacto_58_76]
theorem exactoRow_t59 : exactoRow t59 = true := by
  simp [tilesH14, exactoRow, exacto_59_0, exacto_59_1, exacto_59_2, exacto_59_3, exacto_59_4, exacto_59_5, exacto_59_6, exacto_59_7, exacto_59_8, exacto_59_9, exacto_59_10, exacto_59_11, exacto_59_12, exacto_59_13, exacto_59_14, exacto_59_15, exacto_59_16, exacto_59_17, exacto_59_18, exacto_59_19, exacto_59_20, exacto_59_21, exacto_59_22, exacto_59_23, exacto_59_24, exacto_59_25, exacto_59_26, exacto_59_27, exacto_59_28, exacto_59_29, exacto_59_30, exacto_59_31, exacto_59_32, exacto_59_33, exacto_59_34, exacto_59_35, exacto_59_36, exacto_59_37, exacto_59_38, exacto_59_39, exacto_59_40, exacto_59_41, exacto_59_42, exacto_59_43, exacto_59_44, exacto_59_45, exacto_59_46, exacto_59_47, exacto_59_48, exacto_59_49, exacto_59_50, exacto_59_51, exacto_59_52, exacto_59_53, exacto_59_54, exacto_59_55, exacto_59_56, h14exacto_59_57, exacto_59_58, exacto_59_60, exacto_59_61, exacto_59_62, exacto_59_63, exacto_59_64, exacto_59_65, exacto_59_66, exacto_59_67, exacto_59_68, exacto_59_69, exacto_59_70, exacto_59_71, exacto_59_72, exacto_59_73, exacto_59_74, exacto_59_75, exacto_59_76]
theorem exactoRow_t60 : exactoRow t60 = true := by
  simp [tilesH14, exactoRow, exacto_60_0, exacto_60_1, exacto_60_2, exacto_60_3, exacto_60_4, exacto_60_5, exacto_60_6, exacto_60_7, exacto_60_8, exacto_60_9, exacto_60_10, exacto_60_11, exacto_60_12, exacto_60_13, exacto_60_14, exacto_60_15, exacto_60_16, exacto_60_17, exacto_60_18, exacto_60_19, exacto_60_20, exacto_60_21, exacto_60_22, exacto_60_23, exacto_60_24, exacto_60_25, exacto_60_26, exacto_60_27, exacto_60_28, exacto_60_29, exacto_60_30, exacto_60_31, exacto_60_32, exacto_60_33, exacto_60_34, exacto_60_35, exacto_60_36, exacto_60_37, exacto_60_38, exacto_60_39, exacto_60_40, exacto_60_41, exacto_60_42, exacto_60_43, exacto_60_44, exacto_60_45, exacto_60_46, exacto_60_47, exacto_60_48, exacto_60_49, exacto_60_50, exacto_60_51, exacto_60_52, exacto_60_53, exacto_60_54, exacto_60_55, exacto_60_56, h14exacto_60_57, exacto_60_58, exacto_60_59, exacto_60_61, exacto_60_62, exacto_60_63, exacto_60_64, exacto_60_65, exacto_60_66, exacto_60_67, exacto_60_68, exacto_60_69, exacto_60_70, exacto_60_71, exacto_60_72, exacto_60_73, exacto_60_74, exacto_60_75, exacto_60_76]
theorem exactoRow_t61 : exactoRow t61 = true := by
  simp [tilesH14, exactoRow, exacto_61_0, exacto_61_1, exacto_61_2, exacto_61_3, exacto_61_4, exacto_61_5, exacto_61_6, exacto_61_7, exacto_61_8, exacto_61_9, exacto_61_10, exacto_61_11, exacto_61_12, exacto_61_13, exacto_61_14, exacto_61_15, exacto_61_16, exacto_61_17, exacto_61_18, exacto_61_19, exacto_61_20, exacto_61_21, exacto_61_22, exacto_61_23, exacto_61_24, exacto_61_25, exacto_61_26, exacto_61_27, exacto_61_28, exacto_61_29, exacto_61_30, exacto_61_31, exacto_61_32, exacto_61_33, exacto_61_34, exacto_61_35, exacto_61_36, exacto_61_37, exacto_61_38, exacto_61_39, exacto_61_40, exacto_61_41, exacto_61_42, exacto_61_43, exacto_61_44, exacto_61_45, exacto_61_46, exacto_61_47, exacto_61_48, exacto_61_49, exacto_61_50, exacto_61_51, exacto_61_52, exacto_61_53, exacto_61_54, exacto_61_55, exacto_61_56, h14exacto_61_57, exacto_61_58, exacto_61_59, exacto_61_60, exacto_61_62, exacto_61_63, exacto_61_64, exacto_61_65, exacto_61_66, exacto_61_67, exacto_61_68, exacto_61_69, exacto_61_70, exacto_61_71, exacto_61_72, exacto_61_73, exacto_61_74, exacto_61_75, exacto_61_76]
theorem exactoRow_t62 : exactoRow t62 = true := by
  simp [tilesH14, exactoRow, exacto_62_0, exacto_62_1, exacto_62_2, exacto_62_3, exacto_62_4, exacto_62_5, exacto_62_6, exacto_62_7, exacto_62_8, exacto_62_9, exacto_62_10, exacto_62_11, exacto_62_12, exacto_62_13, exacto_62_14, exacto_62_15, exacto_62_16, exacto_62_17, exacto_62_18, exacto_62_19, exacto_62_20, exacto_62_21, exacto_62_22, exacto_62_23, exacto_62_24, exacto_62_25, exacto_62_26, exacto_62_27, exacto_62_28, exacto_62_29, exacto_62_30, exacto_62_31, exacto_62_32, exacto_62_33, exacto_62_34, exacto_62_35, exacto_62_36, exacto_62_37, exacto_62_38, exacto_62_39, exacto_62_40, exacto_62_41, exacto_62_42, exacto_62_43, exacto_62_44, exacto_62_45, exacto_62_46, exacto_62_47, exacto_62_48, exacto_62_49, exacto_62_50, exacto_62_51, exacto_62_52, exacto_62_53, exacto_62_54, exacto_62_55, exacto_62_56, h14exacto_62_57, exacto_62_58, exacto_62_59, exacto_62_60, exacto_62_61, exacto_62_63, exacto_62_64, exacto_62_65, exacto_62_66, exacto_62_67, exacto_62_68, exacto_62_69, exacto_62_70, exacto_62_71, exacto_62_72, exacto_62_73, exacto_62_74, exacto_62_75, exacto_62_76]
theorem exactoRow_t63 : exactoRow t63 = true := by
  simp [tilesH14, exactoRow, exacto_63_0, exacto_63_1, exacto_63_2, exacto_63_3, exacto_63_4, exacto_63_5, exacto_63_6, exacto_63_7, exacto_63_8, exacto_63_9, exacto_63_10, exacto_63_11, exacto_63_12, exacto_63_13, exacto_63_14, exacto_63_15, exacto_63_16, exacto_63_17, exacto_63_18, exacto_63_19, exacto_63_20, exacto_63_21, exacto_63_22, exacto_63_23, exacto_63_24, exacto_63_25, exacto_63_26, exacto_63_27, exacto_63_28, exacto_63_29, exacto_63_30, exacto_63_31, exacto_63_32, exacto_63_33, exacto_63_34, exacto_63_35, exacto_63_36, exacto_63_37, exacto_63_38, exacto_63_39, exacto_63_40, exacto_63_41, exacto_63_42, exacto_63_43, exacto_63_44, exacto_63_45, exacto_63_46, exacto_63_47, exacto_63_48, exacto_63_49, exacto_63_50, exacto_63_51, exacto_63_52, exacto_63_53, exacto_63_54, exacto_63_55, exacto_63_56, h14exacto_63_57, exacto_63_58, exacto_63_59, exacto_63_60, exacto_63_61, exacto_63_62, exacto_63_64, exacto_63_65, exacto_63_66, exacto_63_67, exacto_63_68, exacto_63_69, exacto_63_70, exacto_63_71, exacto_63_72, exacto_63_73, exacto_63_74, exacto_63_75, exacto_63_76]
theorem exactoRow_t64 : exactoRow t64 = true := by
  simp [tilesH14, exactoRow, exacto_64_0, exacto_64_1, exacto_64_2, exacto_64_3, exacto_64_4, exacto_64_5, exacto_64_6, exacto_64_7, exacto_64_8, exacto_64_9, exacto_64_10, exacto_64_11, exacto_64_12, exacto_64_13, exacto_64_14, exacto_64_15, exacto_64_16, exacto_64_17, exacto_64_18, exacto_64_19, exacto_64_20, exacto_64_21, exacto_64_22, exacto_64_23, exacto_64_24, exacto_64_25, exacto_64_26, exacto_64_27, exacto_64_28, exacto_64_29, exacto_64_30, exacto_64_31, exacto_64_32, exacto_64_33, exacto_64_34, exacto_64_35, exacto_64_36, exacto_64_37, exacto_64_38, exacto_64_39, exacto_64_40, exacto_64_41, exacto_64_42, exacto_64_43, exacto_64_44, exacto_64_45, exacto_64_46, exacto_64_47, exacto_64_48, exacto_64_49, exacto_64_50, exacto_64_51, exacto_64_52, exacto_64_53, exacto_64_54, exacto_64_55, exacto_64_56, h14exacto_64_57, exacto_64_58, exacto_64_59, exacto_64_60, exacto_64_61, exacto_64_62, exacto_64_63, exacto_64_65, exacto_64_66, exacto_64_67, exacto_64_68, exacto_64_69, exacto_64_70, exacto_64_71, exacto_64_72, exacto_64_73, exacto_64_74, exacto_64_75, exacto_64_76]
theorem exactoRow_t65 : exactoRow t65 = true := by
  simp [tilesH14, exactoRow, exacto_65_0, exacto_65_1, exacto_65_2, exacto_65_3, exacto_65_4, exacto_65_5, exacto_65_6, exacto_65_7, exacto_65_8, exacto_65_9, exacto_65_10, exacto_65_11, exacto_65_12, exacto_65_13, exacto_65_14, exacto_65_15, exacto_65_16, exacto_65_17, exacto_65_18, exacto_65_19, exacto_65_20, exacto_65_21, exacto_65_22, exacto_65_23, exacto_65_24, exacto_65_25, exacto_65_26, exacto_65_27, exacto_65_28, exacto_65_29, exacto_65_30, exacto_65_31, exacto_65_32, exacto_65_33, exacto_65_34, exacto_65_35, exacto_65_36, exacto_65_37, exacto_65_38, exacto_65_39, exacto_65_40, exacto_65_41, exacto_65_42, exacto_65_43, exacto_65_44, exacto_65_45, exacto_65_46, exacto_65_47, exacto_65_48, exacto_65_49, exacto_65_50, exacto_65_51, exacto_65_52, exacto_65_53, exacto_65_54, exacto_65_55, exacto_65_56, h14exacto_65_57, exacto_65_58, exacto_65_59, exacto_65_60, exacto_65_61, exacto_65_62, exacto_65_63, exacto_65_64, exacto_65_66, exacto_65_67, exacto_65_68, exacto_65_69, exacto_65_70, exacto_65_71, exacto_65_72, exacto_65_73, exacto_65_74, exacto_65_75, exacto_65_76]
theorem exactoRow_t66 : exactoRow t66 = true := by
  simp [tilesH14, exactoRow, exacto_66_0, exacto_66_1, exacto_66_2, exacto_66_3, exacto_66_4, exacto_66_5, exacto_66_6, exacto_66_7, exacto_66_8, exacto_66_9, exacto_66_10, exacto_66_11, exacto_66_12, exacto_66_13, exacto_66_14, exacto_66_15, exacto_66_16, exacto_66_17, exacto_66_18, exacto_66_19, exacto_66_20, exacto_66_21, exacto_66_22, exacto_66_23, exacto_66_24, exacto_66_25, exacto_66_26, exacto_66_27, exacto_66_28, exacto_66_29, exacto_66_30, exacto_66_31, exacto_66_32, exacto_66_33, exacto_66_34, exacto_66_35, exacto_66_36, exacto_66_37, exacto_66_38, exacto_66_39, exacto_66_40, exacto_66_41, exacto_66_42, exacto_66_43, exacto_66_44, exacto_66_45, exacto_66_46, exacto_66_47, exacto_66_48, exacto_66_49, exacto_66_50, exacto_66_51, exacto_66_52, exacto_66_53, exacto_66_54, exacto_66_55, exacto_66_56, h14exacto_66_57, exacto_66_58, exacto_66_59, exacto_66_60, exacto_66_61, exacto_66_62, exacto_66_63, exacto_66_64, exacto_66_65, exacto_66_67, exacto_66_68, exacto_66_69, exacto_66_70, exacto_66_71, exacto_66_72, exacto_66_73, exacto_66_74, exacto_66_75, exacto_66_76]
theorem exactoRow_t67 : exactoRow t67 = true := by
  simp [tilesH14, exactoRow, exacto_67_0, exacto_67_1, exacto_67_2, exacto_67_3, exacto_67_4, exacto_67_5, exacto_67_6, exacto_67_7, exacto_67_8, exacto_67_9, exacto_67_10, exacto_67_11, exacto_67_12, exacto_67_13, exacto_67_14, exacto_67_15, exacto_67_16, exacto_67_17, exacto_67_18, exacto_67_19, exacto_67_20, exacto_67_21, exacto_67_22, exacto_67_23, exacto_67_24, exacto_67_25, exacto_67_26, exacto_67_27, exacto_67_28, exacto_67_29, exacto_67_30, exacto_67_31, exacto_67_32, exacto_67_33, exacto_67_34, exacto_67_35, exacto_67_36, exacto_67_37, exacto_67_38, exacto_67_39, exacto_67_40, exacto_67_41, exacto_67_42, exacto_67_43, exacto_67_44, exacto_67_45, exacto_67_46, exacto_67_47, exacto_67_48, exacto_67_49, exacto_67_50, exacto_67_51, exacto_67_52, exacto_67_53, exacto_67_54, exacto_67_55, exacto_67_56, h14exacto_67_57, exacto_67_58, exacto_67_59, exacto_67_60, exacto_67_61, exacto_67_62, exacto_67_63, exacto_67_64, exacto_67_65, exacto_67_66, exacto_67_68, exacto_67_69, exacto_67_70, exacto_67_71, exacto_67_72, exacto_67_73, exacto_67_74, exacto_67_75, exacto_67_76]
theorem exactoRow_t68 : exactoRow t68 = true := by
  simp [tilesH14, exactoRow, exacto_68_0, exacto_68_1, exacto_68_2, exacto_68_3, exacto_68_4, exacto_68_5, exacto_68_6, exacto_68_7, exacto_68_8, exacto_68_9, exacto_68_10, exacto_68_11, exacto_68_12, exacto_68_13, exacto_68_14, exacto_68_15, exacto_68_16, exacto_68_17, exacto_68_18, exacto_68_19, exacto_68_20, exacto_68_21, exacto_68_22, exacto_68_23, exacto_68_24, exacto_68_25, exacto_68_26, exacto_68_27, exacto_68_28, exacto_68_29, exacto_68_30, exacto_68_31, exacto_68_32, exacto_68_33, exacto_68_34, exacto_68_35, exacto_68_36, exacto_68_37, exacto_68_38, exacto_68_39, exacto_68_40, exacto_68_41, exacto_68_42, exacto_68_43, exacto_68_44, exacto_68_45, exacto_68_46, exacto_68_47, exacto_68_48, exacto_68_49, exacto_68_50, exacto_68_51, exacto_68_52, exacto_68_53, exacto_68_54, exacto_68_55, exacto_68_56, h14exacto_68_57, exacto_68_58, exacto_68_59, exacto_68_60, exacto_68_61, exacto_68_62, exacto_68_63, exacto_68_64, exacto_68_65, exacto_68_66, exacto_68_67, exacto_68_69, exacto_68_70, exacto_68_71, exacto_68_72, exacto_68_73, exacto_68_74, exacto_68_75, exacto_68_76]
theorem exactoRow_t69 : exactoRow t69 = true := by
  simp [tilesH14, exactoRow, exacto_69_0, exacto_69_1, exacto_69_2, exacto_69_3, exacto_69_4, exacto_69_5, exacto_69_6, exacto_69_7, exacto_69_8, exacto_69_9, exacto_69_10, exacto_69_11, exacto_69_12, exacto_69_13, exacto_69_14, exacto_69_15, exacto_69_16, exacto_69_17, exacto_69_18, exacto_69_19, exacto_69_20, exacto_69_21, exacto_69_22, exacto_69_23, exacto_69_24, exacto_69_25, exacto_69_26, exacto_69_27, exacto_69_28, exacto_69_29, exacto_69_30, exacto_69_31, exacto_69_32, exacto_69_33, exacto_69_34, exacto_69_35, exacto_69_36, exacto_69_37, exacto_69_38, exacto_69_39, exacto_69_40, exacto_69_41, exacto_69_42, exacto_69_43, exacto_69_44, exacto_69_45, exacto_69_46, exacto_69_47, exacto_69_48, exacto_69_49, exacto_69_50, exacto_69_51, exacto_69_52, exacto_69_53, exacto_69_54, exacto_69_55, exacto_69_56, h14exacto_69_57, exacto_69_58, exacto_69_59, exacto_69_60, exacto_69_61, exacto_69_62, exacto_69_63, exacto_69_64, exacto_69_65, exacto_69_66, exacto_69_67, exacto_69_68, exacto_69_70, exacto_69_71, exacto_69_72, exacto_69_73, exacto_69_74, exacto_69_75, exacto_69_76]
theorem exactoRow_t70 : exactoRow t70 = true := by
  simp [tilesH14, exactoRow, exacto_70_0, exacto_70_1, exacto_70_2, exacto_70_3, exacto_70_4, exacto_70_5, exacto_70_6, exacto_70_7, exacto_70_8, exacto_70_9, exacto_70_10, exacto_70_11, exacto_70_12, exacto_70_13, exacto_70_14, exacto_70_15, exacto_70_16, exacto_70_17, exacto_70_18, exacto_70_19, exacto_70_20, exacto_70_21, exacto_70_22, exacto_70_23, exacto_70_24, exacto_70_25, exacto_70_26, exacto_70_27, exacto_70_28, exacto_70_29, exacto_70_30, exacto_70_31, exacto_70_32, exacto_70_33, exacto_70_34, exacto_70_35, exacto_70_36, exacto_70_37, exacto_70_38, exacto_70_39, exacto_70_40, exacto_70_41, exacto_70_42, exacto_70_43, exacto_70_44, exacto_70_45, exacto_70_46, exacto_70_47, exacto_70_48, exacto_70_49, exacto_70_50, exacto_70_51, exacto_70_52, exacto_70_53, exacto_70_54, exacto_70_55, exacto_70_56, h14exacto_70_57, exacto_70_58, exacto_70_59, exacto_70_60, exacto_70_61, exacto_70_62, exacto_70_63, exacto_70_64, exacto_70_65, exacto_70_66, exacto_70_67, exacto_70_68, exacto_70_69, exacto_70_71, exacto_70_72, exacto_70_73, exacto_70_74, exacto_70_75, exacto_70_76]
theorem exactoRow_t71 : exactoRow t71 = true := by
  simp [tilesH14, exactoRow, exacto_71_0, exacto_71_1, exacto_71_2, exacto_71_3, exacto_71_4, exacto_71_5, exacto_71_6, exacto_71_7, exacto_71_8, exacto_71_9, exacto_71_10, exacto_71_11, exacto_71_12, exacto_71_13, exacto_71_14, exacto_71_15, exacto_71_16, exacto_71_17, exacto_71_18, exacto_71_19, exacto_71_20, exacto_71_21, exacto_71_22, exacto_71_23, exacto_71_24, exacto_71_25, exacto_71_26, exacto_71_27, exacto_71_28, exacto_71_29, exacto_71_30, exacto_71_31, exacto_71_32, exacto_71_33, exacto_71_34, exacto_71_35, exacto_71_36, exacto_71_37, exacto_71_38, exacto_71_39, exacto_71_40, exacto_71_41, exacto_71_42, exacto_71_43, exacto_71_44, exacto_71_45, exacto_71_46, exacto_71_47, exacto_71_48, exacto_71_49, exacto_71_50, exacto_71_51, exacto_71_52, exacto_71_53, exacto_71_54, exacto_71_55, exacto_71_56, h14exacto_71_57, exacto_71_58, exacto_71_59, exacto_71_60, exacto_71_61, exacto_71_62, exacto_71_63, exacto_71_64, exacto_71_65, exacto_71_66, exacto_71_67, exacto_71_68, exacto_71_69, exacto_71_70, exacto_71_72, exacto_71_73, exacto_71_74, exacto_71_75, exacto_71_76]
theorem exactoRow_t72 : exactoRow t72 = true := by
  simp [tilesH14, exactoRow, exacto_72_0, exacto_72_1, exacto_72_2, exacto_72_3, exacto_72_4, exacto_72_5, exacto_72_6, exacto_72_7, exacto_72_8, exacto_72_9, exacto_72_10, exacto_72_11, exacto_72_12, exacto_72_13, exacto_72_14, exacto_72_15, exacto_72_16, exacto_72_17, exacto_72_18, exacto_72_19, exacto_72_20, exacto_72_21, exacto_72_22, exacto_72_23, exacto_72_24, exacto_72_25, exacto_72_26, exacto_72_27, exacto_72_28, exacto_72_29, exacto_72_30, exacto_72_31, exacto_72_32, exacto_72_33, exacto_72_34, exacto_72_35, exacto_72_36, exacto_72_37, exacto_72_38, exacto_72_39, exacto_72_40, exacto_72_41, exacto_72_42, exacto_72_43, exacto_72_44, exacto_72_45, exacto_72_46, exacto_72_47, exacto_72_48, exacto_72_49, exacto_72_50, exacto_72_51, exacto_72_52, exacto_72_53, exacto_72_54, exacto_72_55, exacto_72_56, h14exacto_72_57, exacto_72_58, exacto_72_59, exacto_72_60, exacto_72_61, exacto_72_62, exacto_72_63, exacto_72_64, exacto_72_65, exacto_72_66, exacto_72_67, exacto_72_68, exacto_72_69, exacto_72_70, exacto_72_71, exacto_72_73, exacto_72_74, exacto_72_75, exacto_72_76]
theorem exactoRow_t73 : exactoRow t73 = true := by
  simp [tilesH14, exactoRow, exacto_73_0, exacto_73_1, exacto_73_2, exacto_73_3, exacto_73_4, exacto_73_5, exacto_73_6, exacto_73_7, exacto_73_8, exacto_73_9, exacto_73_10, exacto_73_11, exacto_73_12, exacto_73_13, exacto_73_14, exacto_73_15, exacto_73_16, exacto_73_17, exacto_73_18, exacto_73_19, exacto_73_20, exacto_73_21, exacto_73_22, exacto_73_23, exacto_73_24, exacto_73_25, exacto_73_26, exacto_73_27, exacto_73_28, exacto_73_29, exacto_73_30, exacto_73_31, exacto_73_32, exacto_73_33, exacto_73_34, exacto_73_35, exacto_73_36, exacto_73_37, exacto_73_38, exacto_73_39, exacto_73_40, exacto_73_41, exacto_73_42, exacto_73_43, exacto_73_44, exacto_73_45, exacto_73_46, exacto_73_47, exacto_73_48, exacto_73_49, exacto_73_50, exacto_73_51, exacto_73_52, exacto_73_53, exacto_73_54, exacto_73_55, exacto_73_56, h14exacto_73_57, exacto_73_58, exacto_73_59, exacto_73_60, exacto_73_61, exacto_73_62, exacto_73_63, exacto_73_64, exacto_73_65, exacto_73_66, exacto_73_67, exacto_73_68, exacto_73_69, exacto_73_70, exacto_73_71, exacto_73_72, exacto_73_74, exacto_73_75, exacto_73_76]
theorem exactoRow_t74 : exactoRow t74 = true := by
  simp [tilesH14, exactoRow, exacto_74_0, exacto_74_1, exacto_74_2, exacto_74_3, exacto_74_4, exacto_74_5, exacto_74_6, exacto_74_7, exacto_74_8, exacto_74_9, exacto_74_10, exacto_74_11, exacto_74_12, exacto_74_13, exacto_74_14, exacto_74_15, exacto_74_16, exacto_74_17, exacto_74_18, exacto_74_19, exacto_74_20, exacto_74_21, exacto_74_22, exacto_74_23, exacto_74_24, exacto_74_25, exacto_74_26, exacto_74_27, exacto_74_28, exacto_74_29, exacto_74_30, exacto_74_31, exacto_74_32, exacto_74_33, exacto_74_34, exacto_74_35, exacto_74_36, exacto_74_37, exacto_74_38, exacto_74_39, exacto_74_40, exacto_74_41, exacto_74_42, exacto_74_43, exacto_74_44, exacto_74_45, exacto_74_46, exacto_74_47, exacto_74_48, exacto_74_49, exacto_74_50, exacto_74_51, exacto_74_52, exacto_74_53, exacto_74_54, exacto_74_55, exacto_74_56, h14exacto_74_57, exacto_74_58, exacto_74_59, exacto_74_60, exacto_74_61, exacto_74_62, exacto_74_63, exacto_74_64, exacto_74_65, exacto_74_66, exacto_74_67, exacto_74_68, exacto_74_69, exacto_74_70, exacto_74_71, exacto_74_72, exacto_74_73, exacto_74_75, exacto_74_76]
theorem exactoRow_t75 : exactoRow t75 = true := by
  simp [tilesH14, exactoRow, exacto_75_0, exacto_75_1, exacto_75_2, exacto_75_3, exacto_75_4, exacto_75_5, exacto_75_6, exacto_75_7, exacto_75_8, exacto_75_9, exacto_75_10, exacto_75_11, exacto_75_12, exacto_75_13, exacto_75_14, exacto_75_15, exacto_75_16, exacto_75_17, exacto_75_18, exacto_75_19, exacto_75_20, exacto_75_21, exacto_75_22, exacto_75_23, exacto_75_24, exacto_75_25, exacto_75_26, exacto_75_27, exacto_75_28, exacto_75_29, exacto_75_30, exacto_75_31, exacto_75_32, exacto_75_33, exacto_75_34, exacto_75_35, exacto_75_36, exacto_75_37, exacto_75_38, exacto_75_39, exacto_75_40, exacto_75_41, exacto_75_42, exacto_75_43, exacto_75_44, exacto_75_45, exacto_75_46, exacto_75_47, exacto_75_48, exacto_75_49, exacto_75_50, exacto_75_51, exacto_75_52, exacto_75_53, exacto_75_54, exacto_75_55, exacto_75_56, h14exacto_75_57, exacto_75_58, exacto_75_59, exacto_75_60, exacto_75_61, exacto_75_62, exacto_75_63, exacto_75_64, exacto_75_65, exacto_75_66, exacto_75_67, exacto_75_68, exacto_75_69, exacto_75_70, exacto_75_71, exacto_75_72, exacto_75_73, exacto_75_74, exacto_75_76]
theorem exactoRow_t76 : exactoRow t76 = true := by
  simp [tilesH14, exactoRow, exacto_76_0, exacto_76_1, exacto_76_2, exacto_76_3, exacto_76_4, exacto_76_5, exacto_76_6, exacto_76_7, exacto_76_8, exacto_76_9, exacto_76_10, exacto_76_11, exacto_76_12, exacto_76_13, exacto_76_14, exacto_76_15, exacto_76_16, exacto_76_17, exacto_76_18, exacto_76_19, exacto_76_20, exacto_76_21, exacto_76_22, exacto_76_23, exacto_76_24, exacto_76_25, exacto_76_26, exacto_76_27, exacto_76_28, exacto_76_29, exacto_76_30, exacto_76_31, exacto_76_32, exacto_76_33, exacto_76_34, exacto_76_35, exacto_76_36, exacto_76_37, exacto_76_38, exacto_76_39, exacto_76_40, exacto_76_41, exacto_76_42, exacto_76_43, exacto_76_44, exacto_76_45, exacto_76_46, exacto_76_47, exacto_76_48, exacto_76_49, exacto_76_50, exacto_76_51, exacto_76_52, exacto_76_53, exacto_76_54, exacto_76_55, exacto_76_56, h14exacto_76_57, exacto_76_58, exacto_76_59, exacto_76_60, exacto_76_61, exacto_76_62, exacto_76_63, exacto_76_64, exacto_76_65, exacto_76_66, exacto_76_67, exacto_76_68, exacto_76_69, exacto_76_70, exacto_76_71, exacto_76_72, exacto_76_73, exacto_76_74, exacto_76_75]

theorem exactoRow_all : tilesH14.all exactoRow = true := by
  simp [tilesH14, exactoRow_t0, exactoRow_t1, exactoRow_t2, exactoRow_t3, exactoRow_t4, exactoRow_t5, exactoRow_t6, exactoRow_t7, exactoRow_t8, exactoRow_t9, exactoRow_t10, exactoRow_t11, exactoRow_t12, exactoRow_t13, exactoRow_t14, exactoRow_t15, exactoRow_t16, exactoRow_t17, exactoRow_t18, exactoRow_t19, exactoRow_t20, exactoRow_t21, exactoRow_t22, exactoRow_t23, exactoRow_t24, exactoRow_t25, exactoRow_t26, exactoRow_t27, exactoRow_t28, exactoRow_t29, exactoRow_t30, exactoRow_t31, exactoRow_t32, exactoRow_t33, exactoRow_t34, exactoRow_t35, exactoRow_t36, exactoRow_t37, exactoRow_t38, exactoRow_t39, exactoRow_t40, exactoRow_t41, exactoRow_t42, exactoRow_t43, exactoRow_t44, exactoRow_t45, exactoRow_t46, exactoRow_t47, exactoRow_t48, exactoRow_t49, exactoRow_t50, exactoRow_t51, exactoRow_t52, exactoRow_t53, exactoRow_t54, exactoRow_t55, exactoRow_t56, exactoRow_u57, exactoRow_t58, exactoRow_t59, exactoRow_t60, exactoRow_t61, exactoRow_t62, exactoRow_t63, exactoRow_t64, exactoRow_t65, exactoRow_t66, exactoRow_t67, exactoRow_t68, exactoRow_t69, exactoRow_t70, exactoRow_t71, exactoRow_t72, exactoRow_t73, exactoRow_t74, exactoRow_t75, exactoRow_t76]

/-- **Separacion exacta**: las 5 852 parejas ordenadas. -/
theorem separacion_H14 :
    ∀ t ∈ tilesH14, ∀ s ∈ tilesH14, t ≠ s → pairOK_exacto t s = true := by
  intro t ht s hs hne
  have h1 : exactoRow t = true := (List.all_eq_true.mp exactoRow_all) t ht
  have h2 : ((s == t) || pairOK_exacto t s) = true :=
    (List.all_eq_true.mp h1) s hs
  rcases (Bool.or_eq_true _ _).mp h2 with hst | h0
  · exact absurd (beq_iff_eq.mp hst).symm hne
  · exact h0

/-- Las 4 aristas que la ficha 57 comparte con `t62` (misma
orientacion: los interiores quedan a lados opuestos). -/
theorem arista_57_62_0 :
    (P (1664) (-312), P (1586) (-338)) ∈ edgesOf u57.verts ∧
    (P (1664) (-312), P (1586) (-338)) ∈ edgesOf t62.verts := by decide
theorem arista_57_62_1 :
    (P (1820) (-312), P (1768) (-312)) ∈ edgesOf u57.verts ∧
    (P (1820) (-312), P (1768) (-312)) ∈ edgesOf t62.verts := by decide
theorem arista_57_62_2 :
    (P (1768) (-312), P (1742) (-338)) ∈ edgesOf u57.verts ∧
    (P (1768) (-312), P (1742) (-338)) ∈ edgesOf t62.verts := by decide
theorem arista_57_62_3 :
    (P (1742) (-338), P (1664) (-312)) ∈ edgesOf u57.verts ∧
    (P (1742) (-338), P (1664) (-312)) ∈ edgesOf t62.verts := by decide

theorem aristas_57_62_cuatro :
    ((edgesOf u57.verts).filter (fun e => e ∈ edgesOf t62.verts)).length = 4 :=
  by decide

#print axioms HatP1H14.winding_self_H14
#print axioms HatP1H14.winding_disjoint_H14
#print axioms HatP1H14.separacion_H14
#print axioms HatP1H14.aristas_57_62_cuatro

end HatP1H14
