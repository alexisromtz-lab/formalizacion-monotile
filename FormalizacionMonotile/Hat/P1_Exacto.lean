import FormalizacionMonotile.Hat.P1_Podado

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

-- la clausula colineal es falsa en las 504 parejas verdaderas
theorem colf_0_2 : colOverlapTile t0 t2 = false := by
  unfold colOverlapTile
  rw [edges_t0, edges_t2]
  decide
theorem colf_0_3 : colOverlapTile t0 t3 = false := by
  unfold colOverlapTile
  rw [edges_t0, edges_t3]
  decide
theorem colf_0_4 : colOverlapTile t0 t4 = false := by
  unfold colOverlapTile
  rw [edges_t0, edges_t4]
  decide
theorem colf_0_5 : colOverlapTile t0 t5 = false := by
  unfold colOverlapTile
  rw [edges_t0, edges_t5]
  decide
theorem colf_0_18 : colOverlapTile t0 t18 = false := by
  unfold colOverlapTile
  rw [edges_t0, edges_t18]
  decide
theorem colf_0_19 : colOverlapTile t0 t19 = false := by
  unfold colOverlapTile
  rw [edges_t0, edges_t19]
  decide
theorem colf_1_2 : colOverlapTile t1 t2 = false := by
  unfold colOverlapTile
  rw [edges_t1, edges_t2]
  decide
theorem colf_1_3 : colOverlapTile t1 t3 = false := by
  unfold colOverlapTile
  rw [edges_t1, edges_t3]
  decide
theorem colf_1_4 : colOverlapTile t1 t4 = false := by
  unfold colOverlapTile
  rw [edges_t1, edges_t4]
  decide
theorem colf_1_5 : colOverlapTile t1 t5 = false := by
  unfold colOverlapTile
  rw [edges_t1, edges_t5]
  decide
theorem colf_1_24 : colOverlapTile t1 t24 = false := by
  unfold colOverlapTile
  rw [edges_t1, edges_t24]
  decide
theorem colf_1_74 : colOverlapTile t1 t74 = false := by
  unfold colOverlapTile
  rw [edges_t1, edges_t74]
  decide
theorem colf_2_0 : colOverlapTile t2 t0 = false := by
  unfold colOverlapTile
  rw [edges_t2, edges_t0]
  decide
theorem colf_2_1 : colOverlapTile t2 t1 = false := by
  unfold colOverlapTile
  rw [edges_t2, edges_t1]
  decide
theorem colf_2_3 : colOverlapTile t2 t3 = false := by
  unfold colOverlapTile
  rw [edges_t2, edges_t3]
  decide
theorem colf_2_19 : colOverlapTile t2 t19 = false := by
  unfold colOverlapTile
  rw [edges_t2, edges_t19]
  decide
theorem colf_2_45 : colOverlapTile t2 t45 = false := by
  unfold colOverlapTile
  rw [edges_t2, edges_t45]
  decide
theorem colf_2_47 : colOverlapTile t2 t47 = false := by
  unfold colOverlapTile
  rw [edges_t2, edges_t47]
  decide
theorem colf_2_72 : colOverlapTile t2 t72 = false := by
  unfold colOverlapTile
  rw [edges_t2, edges_t72]
  decide
theorem colf_2_74 : colOverlapTile t2 t74 = false := by
  unfold colOverlapTile
  rw [edges_t2, edges_t74]
  decide
theorem colf_3_0 : colOverlapTile t3 t0 = false := by
  unfold colOverlapTile
  rw [edges_t3, edges_t0]
  decide
theorem colf_3_1 : colOverlapTile t3 t1 = false := by
  unfold colOverlapTile
  rw [edges_t3, edges_t1]
  decide
theorem colf_3_2 : colOverlapTile t3 t2 = false := by
  unfold colOverlapTile
  rw [edges_t3, edges_t2]
  decide
theorem colf_3_4 : colOverlapTile t3 t4 = false := by
  unfold colOverlapTile
  rw [edges_t3, edges_t4]
  decide
theorem colf_3_5 : colOverlapTile t3 t5 = false := by
  unfold colOverlapTile
  rw [edges_t3, edges_t5]
  decide
theorem colf_3_19 : colOverlapTile t3 t19 = false := by
  unfold colOverlapTile
  rw [edges_t3, edges_t19]
  decide
theorem colf_3_74 : colOverlapTile t3 t74 = false := by
  unfold colOverlapTile
  rw [edges_t3, edges_t74]
  decide
theorem colf_4_0 : colOverlapTile t4 t0 = false := by
  unfold colOverlapTile
  rw [edges_t4, edges_t0]
  decide
theorem colf_4_1 : colOverlapTile t4 t1 = false := by
  unfold colOverlapTile
  rw [edges_t4, edges_t1]
  decide
theorem colf_4_3 : colOverlapTile t4 t3 = false := by
  unfold colOverlapTile
  rw [edges_t4, edges_t3]
  decide
theorem colf_4_5 : colOverlapTile t4 t5 = false := by
  unfold colOverlapTile
  rw [edges_t4, edges_t5]
  decide
theorem colf_4_7 : colOverlapTile t4 t7 = false := by
  unfold colOverlapTile
  rw [edges_t4, edges_t7]
  decide
theorem colf_4_8 : colOverlapTile t4 t8 = false := by
  unfold colOverlapTile
  rw [edges_t4, edges_t8]
  decide
theorem colf_4_23 : colOverlapTile t4 t23 = false := by
  unfold colOverlapTile
  rw [edges_t4, edges_t23]
  decide
theorem colf_4_24 : colOverlapTile t4 t24 = false := by
  unfold colOverlapTile
  rw [edges_t4, edges_t24]
  decide
theorem colf_5_0 : colOverlapTile t5 t0 = false := by
  unfold colOverlapTile
  rw [edges_t5, edges_t0]
  decide
theorem colf_5_1 : colOverlapTile t5 t1 = false := by
  unfold colOverlapTile
  rw [edges_t5, edges_t1]
  decide
theorem colf_5_3 : colOverlapTile t5 t3 = false := by
  unfold colOverlapTile
  rw [edges_t5, edges_t3]
  decide
theorem colf_5_4 : colOverlapTile t5 t4 = false := by
  unfold colOverlapTile
  rw [edges_t5, edges_t4]
  decide
theorem colf_5_8 : colOverlapTile t5 t8 = false := by
  unfold colOverlapTile
  rw [edges_t5, edges_t8]
  decide
theorem colf_5_9 : colOverlapTile t5 t9 = false := by
  unfold colOverlapTile
  rw [edges_t5, edges_t9]
  decide
theorem colf_6_7 : colOverlapTile t6 t7 = false := by
  unfold colOverlapTile
  rw [edges_t6, edges_t7]
  decide
theorem colf_6_8 : colOverlapTile t6 t8 = false := by
  unfold colOverlapTile
  rw [edges_t6, edges_t8]
  decide
theorem colf_6_9 : colOverlapTile t6 t9 = false := by
  unfold colOverlapTile
  rw [edges_t6, edges_t9]
  decide
theorem colf_6_11 : colOverlapTile t6 t11 = false := by
  unfold colOverlapTile
  rw [edges_t6, edges_t11]
  decide
theorem colf_6_20 : colOverlapTile t6 t20 = false := by
  unfold colOverlapTile
  rw [edges_t6, edges_t20]
  decide
theorem colf_6_21 : colOverlapTile t6 t21 = false := by
  unfold colOverlapTile
  rw [edges_t6, edges_t21]
  decide
theorem colf_7_4 : colOverlapTile t7 t4 = false := by
  unfold colOverlapTile
  rw [edges_t7, edges_t4]
  decide
theorem colf_7_6 : colOverlapTile t7 t6 = false := by
  unfold colOverlapTile
  rw [edges_t7, edges_t6]
  decide
theorem colf_7_8 : colOverlapTile t7 t8 = false := by
  unfold colOverlapTile
  rw [edges_t7, edges_t8]
  decide
theorem colf_7_9 : colOverlapTile t7 t9 = false := by
  unfold colOverlapTile
  rw [edges_t7, edges_t9]
  decide
theorem colf_7_10 : colOverlapTile t7 t10 = false := by
  unfold colOverlapTile
  rw [edges_t7, edges_t10]
  decide
theorem colf_7_11 : colOverlapTile t7 t11 = false := by
  unfold colOverlapTile
  rw [edges_t7, edges_t11]
  decide
theorem colf_7_23 : colOverlapTile t7 t23 = false := by
  unfold colOverlapTile
  rw [edges_t7, edges_t23]
  decide
theorem colf_8_4 : colOverlapTile t8 t4 = false := by
  unfold colOverlapTile
  rw [edges_t8, edges_t4]
  decide
theorem colf_8_5 : colOverlapTile t8 t5 = false := by
  unfold colOverlapTile
  rw [edges_t8, edges_t5]
  decide
theorem colf_8_6 : colOverlapTile t8 t6 = false := by
  unfold colOverlapTile
  rw [edges_t8, edges_t6]
  decide
theorem colf_8_7 : colOverlapTile t8 t7 = false := by
  unfold colOverlapTile
  rw [edges_t8, edges_t7]
  decide
theorem colf_8_9 : colOverlapTile t8 t9 = false := by
  unfold colOverlapTile
  rw [edges_t8, edges_t9]
  decide
theorem colf_8_11 : colOverlapTile t8 t11 = false := by
  unfold colOverlapTile
  rw [edges_t8, edges_t11]
  decide
theorem colf_8_21 : colOverlapTile t8 t21 = false := by
  unfold colOverlapTile
  rw [edges_t8, edges_t21]
  decide
theorem colf_9_5 : colOverlapTile t9 t5 = false := by
  unfold colOverlapTile
  rw [edges_t9, edges_t5]
  decide
theorem colf_9_6 : colOverlapTile t9 t6 = false := by
  unfold colOverlapTile
  rw [edges_t9, edges_t6]
  decide
theorem colf_9_7 : colOverlapTile t9 t7 = false := by
  unfold colOverlapTile
  rw [edges_t9, edges_t7]
  decide
theorem colf_9_8 : colOverlapTile t9 t8 = false := by
  unfold colOverlapTile
  rw [edges_t9, edges_t8]
  decide
theorem colf_9_10 : colOverlapTile t9 t10 = false := by
  unfold colOverlapTile
  rw [edges_t9, edges_t10]
  decide
theorem colf_9_11 : colOverlapTile t9 t11 = false := by
  unfold colOverlapTile
  rw [edges_t9, edges_t11]
  decide
theorem colf_9_21 : colOverlapTile t9 t21 = false := by
  unfold colOverlapTile
  rw [edges_t9, edges_t21]
  decide
theorem colf_9_23 : colOverlapTile t9 t23 = false := by
  unfold colOverlapTile
  rw [edges_t9, edges_t23]
  decide
theorem colf_10_7 : colOverlapTile t10 t7 = false := by
  unfold colOverlapTile
  rw [edges_t10, edges_t7]
  decide
theorem colf_10_9 : colOverlapTile t10 t9 = false := by
  unfold colOverlapTile
  rw [edges_t10, edges_t9]
  decide
theorem colf_10_11 : colOverlapTile t10 t11 = false := by
  unfold colOverlapTile
  rw [edges_t10, edges_t11]
  decide
theorem colf_10_13 : colOverlapTile t10 t13 = false := by
  unfold colOverlapTile
  rw [edges_t10, edges_t13]
  decide
theorem colf_10_14 : colOverlapTile t10 t14 = false := by
  unfold colOverlapTile
  rw [edges_t10, edges_t14]
  decide
theorem colf_10_15 : colOverlapTile t10 t15 = false := by
  unfold colOverlapTile
  rw [edges_t10, edges_t15]
  decide
theorem colf_10_22 : colOverlapTile t10 t22 = false := by
  unfold colOverlapTile
  rw [edges_t10, edges_t22]
  decide
theorem colf_10_23 : colOverlapTile t10 t23 = false := by
  unfold colOverlapTile
  rw [edges_t10, edges_t23]
  decide
theorem colf_11_6 : colOverlapTile t11 t6 = false := by
  unfold colOverlapTile
  rw [edges_t11, edges_t6]
  decide
theorem colf_11_7 : colOverlapTile t11 t7 = false := by
  unfold colOverlapTile
  rw [edges_t11, edges_t7]
  decide
theorem colf_11_8 : colOverlapTile t11 t8 = false := by
  unfold colOverlapTile
  rw [edges_t11, edges_t8]
  decide
theorem colf_11_9 : colOverlapTile t11 t9 = false := by
  unfold colOverlapTile
  rw [edges_t11, edges_t9]
  decide
theorem colf_11_10 : colOverlapTile t11 t10 = false := by
  unfold colOverlapTile
  rw [edges_t11, edges_t10]
  decide
theorem colf_11_13 : colOverlapTile t11 t13 = false := by
  unfold colOverlapTile
  rw [edges_t11, edges_t13]
  decide
theorem colf_11_14 : colOverlapTile t11 t14 = false := by
  unfold colOverlapTile
  rw [edges_t11, edges_t14]
  decide
theorem colf_12_14 : colOverlapTile t12 t14 = false := by
  unfold colOverlapTile
  rw [edges_t12, edges_t14]
  decide
theorem colf_12_15 : colOverlapTile t12 t15 = false := by
  unfold colOverlapTile
  rw [edges_t12, edges_t15]
  decide
theorem colf_12_16 : colOverlapTile t12 t16 = false := by
  unfold colOverlapTile
  rw [edges_t12, edges_t16]
  decide
theorem colf_12_17 : colOverlapTile t12 t17 = false := by
  unfold colOverlapTile
  rw [edges_t12, edges_t17]
  decide
theorem colf_12_54 : colOverlapTile t12 t54 = false := by
  unfold colOverlapTile
  rw [edges_t12, edges_t54]
  decide
theorem colf_12_58 : colOverlapTile t12 t58 = false := by
  unfold colOverlapTile
  rw [edges_t12, edges_t58]
  decide
theorem colf_12_61 : colOverlapTile t12 t61 = false := by
  unfold colOverlapTile
  rw [edges_t12, edges_t61]
  decide
theorem colf_12_76 : colOverlapTile t12 t76 = false := by
  unfold colOverlapTile
  rw [edges_t12, edges_t76]
  decide
theorem colf_13_10 : colOverlapTile t13 t10 = false := by
  unfold colOverlapTile
  rw [edges_t13, edges_t10]
  decide
theorem colf_13_11 : colOverlapTile t13 t11 = false := by
  unfold colOverlapTile
  rw [edges_t13, edges_t11]
  decide
theorem colf_13_14 : colOverlapTile t13 t14 = false := by
  unfold colOverlapTile
  rw [edges_t13, edges_t14]
  decide
theorem colf_13_15 : colOverlapTile t13 t15 = false := by
  unfold colOverlapTile
  rw [edges_t13, edges_t15]
  decide
theorem colf_13_22 : colOverlapTile t13 t22 = false := by
  unfold colOverlapTile
  rw [edges_t13, edges_t22]
  decide
theorem colf_13_23 : colOverlapTile t13 t23 = false := by
  unfold colOverlapTile
  rw [edges_t13, edges_t23]
  decide
theorem colf_13_75 : colOverlapTile t13 t75 = false := by
  unfold colOverlapTile
  rw [edges_t13, edges_t75]
  decide
theorem colf_13_76 : colOverlapTile t13 t76 = false := by
  unfold colOverlapTile
  rw [edges_t13, edges_t76]
  decide
theorem colf_14_10 : colOverlapTile t14 t10 = false := by
  unfold colOverlapTile
  rw [edges_t14, edges_t10]
  decide
theorem colf_14_11 : colOverlapTile t14 t11 = false := by
  unfold colOverlapTile
  rw [edges_t14, edges_t11]
  decide
theorem colf_14_12 : colOverlapTile t14 t12 = false := by
  unfold colOverlapTile
  rw [edges_t14, edges_t12]
  decide
theorem colf_14_13 : colOverlapTile t14 t13 = false := by
  unfold colOverlapTile
  rw [edges_t14, edges_t13]
  decide
theorem colf_14_15 : colOverlapTile t14 t15 = false := by
  unfold colOverlapTile
  rw [edges_t14, edges_t15]
  decide
theorem colf_14_16 : colOverlapTile t14 t16 = false := by
  unfold colOverlapTile
  rw [edges_t14, edges_t16]
  decide
theorem colf_14_17 : colOverlapTile t14 t17 = false := by
  unfold colOverlapTile
  rw [edges_t14, edges_t17]
  decide
theorem colf_15_10 : colOverlapTile t15 t10 = false := by
  unfold colOverlapTile
  rw [edges_t15, edges_t10]
  decide
theorem colf_15_12 : colOverlapTile t15 t12 = false := by
  unfold colOverlapTile
  rw [edges_t15, edges_t12]
  decide
theorem colf_15_13 : colOverlapTile t15 t13 = false := by
  unfold colOverlapTile
  rw [edges_t15, edges_t13]
  decide
theorem colf_15_14 : colOverlapTile t15 t14 = false := by
  unfold colOverlapTile
  rw [edges_t15, edges_t14]
  decide
theorem colf_15_16 : colOverlapTile t15 t16 = false := by
  unfold colOverlapTile
  rw [edges_t15, edges_t16]
  decide
theorem colf_15_17 : colOverlapTile t15 t17 = false := by
  unfold colOverlapTile
  rw [edges_t15, edges_t17]
  decide
theorem colf_15_75 : colOverlapTile t15 t75 = false := by
  unfold colOverlapTile
  rw [edges_t15, edges_t75]
  decide
theorem colf_15_76 : colOverlapTile t15 t76 = false := by
  unfold colOverlapTile
  rw [edges_t15, edges_t76]
  decide
theorem colf_16_12 : colOverlapTile t16 t12 = false := by
  unfold colOverlapTile
  rw [edges_t16, edges_t12]
  decide
theorem colf_16_14 : colOverlapTile t16 t14 = false := by
  unfold colOverlapTile
  rw [edges_t16, edges_t14]
  decide
theorem colf_16_15 : colOverlapTile t16 t15 = false := by
  unfold colOverlapTile
  rw [edges_t16, edges_t15]
  decide
theorem colf_16_17 : colOverlapTile t16 t17 = false := by
  unfold colOverlapTile
  rw [edges_t16, edges_t17]
  decide
theorem colf_16_58 : colOverlapTile t16 t58 = false := by
  unfold colOverlapTile
  rw [edges_t16, edges_t58]
  decide
theorem colf_16_60 : colOverlapTile t16 t60 = false := by
  unfold colOverlapTile
  rw [edges_t16, edges_t60]
  decide
theorem colf_16_61 : colOverlapTile t16 t61 = false := by
  unfold colOverlapTile
  rw [edges_t16, edges_t61]
  decide
theorem colf_17_12 : colOverlapTile t17 t12 = false := by
  unfold colOverlapTile
  rw [edges_t17, edges_t12]
  decide
theorem colf_17_14 : colOverlapTile t17 t14 = false := by
  unfold colOverlapTile
  rw [edges_t17, edges_t14]
  decide
theorem colf_17_15 : colOverlapTile t17 t15 = false := by
  unfold colOverlapTile
  rw [edges_t17, edges_t15]
  decide
theorem colf_17_16 : colOverlapTile t17 t16 = false := by
  unfold colOverlapTile
  rw [edges_t17, edges_t16]
  decide
theorem colf_18_0 : colOverlapTile t18 t0 = false := by
  unfold colOverlapTile
  rw [edges_t18, edges_t0]
  decide
theorem colf_18_19 : colOverlapTile t18 t19 = false := by
  unfold colOverlapTile
  rw [edges_t18, edges_t19]
  decide
theorem colf_19_0 : colOverlapTile t19 t0 = false := by
  unfold colOverlapTile
  rw [edges_t19, edges_t0]
  decide
theorem colf_19_2 : colOverlapTile t19 t2 = false := by
  unfold colOverlapTile
  rw [edges_t19, edges_t2]
  decide
theorem colf_19_3 : colOverlapTile t19 t3 = false := by
  unfold colOverlapTile
  rw [edges_t19, edges_t3]
  decide
theorem colf_19_18 : colOverlapTile t19 t18 = false := by
  unfold colOverlapTile
  rw [edges_t19, edges_t18]
  decide
theorem colf_19_72 : colOverlapTile t19 t72 = false := by
  unfold colOverlapTile
  rw [edges_t19, edges_t72]
  decide
theorem colf_20_6 : colOverlapTile t20 t6 = false := by
  unfold colOverlapTile
  rw [edges_t20, edges_t6]
  decide
theorem colf_20_21 : colOverlapTile t20 t21 = false := by
  unfold colOverlapTile
  rw [edges_t20, edges_t21]
  decide
theorem colf_21_6 : colOverlapTile t21 t6 = false := by
  unfold colOverlapTile
  rw [edges_t21, edges_t6]
  decide
theorem colf_21_8 : colOverlapTile t21 t8 = false := by
  unfold colOverlapTile
  rw [edges_t21, edges_t8]
  decide
theorem colf_21_9 : colOverlapTile t21 t9 = false := by
  unfold colOverlapTile
  rw [edges_t21, edges_t9]
  decide
theorem colf_21_20 : colOverlapTile t21 t20 = false := by
  unfold colOverlapTile
  rw [edges_t21, edges_t20]
  decide
theorem colf_22_10 : colOverlapTile t22 t10 = false := by
  unfold colOverlapTile
  rw [edges_t22, edges_t10]
  decide
theorem colf_22_13 : colOverlapTile t22 t13 = false := by
  unfold colOverlapTile
  rw [edges_t22, edges_t13]
  decide
theorem colf_22_23 : colOverlapTile t22 t23 = false := by
  unfold colOverlapTile
  rw [edges_t22, edges_t23]
  decide
theorem colf_22_24 : colOverlapTile t22 t24 = false := by
  unfold colOverlapTile
  rw [edges_t22, edges_t24]
  decide
theorem colf_22_25 : colOverlapTile t22 t25 = false := by
  unfold colOverlapTile
  rw [edges_t22, edges_t25]
  decide
theorem colf_22_27 : colOverlapTile t22 t27 = false := by
  unfold colOverlapTile
  rw [edges_t22, edges_t27]
  decide
theorem colf_22_48 : colOverlapTile t22 t48 = false := by
  unfold colOverlapTile
  rw [edges_t22, edges_t48]
  decide
theorem colf_22_49 : colOverlapTile t22 t49 = false := by
  unfold colOverlapTile
  rw [edges_t22, edges_t49]
  decide
theorem colf_22_75 : colOverlapTile t22 t75 = false := by
  unfold colOverlapTile
  rw [edges_t22, edges_t75]
  decide
theorem colf_23_4 : colOverlapTile t23 t4 = false := by
  unfold colOverlapTile
  rw [edges_t23, edges_t4]
  decide
theorem colf_23_7 : colOverlapTile t23 t7 = false := by
  unfold colOverlapTile
  rw [edges_t23, edges_t7]
  decide
theorem colf_23_9 : colOverlapTile t23 t9 = false := by
  unfold colOverlapTile
  rw [edges_t23, edges_t9]
  decide
theorem colf_23_10 : colOverlapTile t23 t10 = false := by
  unfold colOverlapTile
  rw [edges_t23, edges_t10]
  decide
theorem colf_23_13 : colOverlapTile t23 t13 = false := by
  unfold colOverlapTile
  rw [edges_t23, edges_t13]
  decide
theorem colf_23_22 : colOverlapTile t23 t22 = false := by
  unfold colOverlapTile
  rw [edges_t23, edges_t22]
  decide
theorem colf_23_24 : colOverlapTile t23 t24 = false := by
  unfold colOverlapTile
  rw [edges_t23, edges_t24]
  decide
theorem colf_23_25 : colOverlapTile t23 t25 = false := by
  unfold colOverlapTile
  rw [edges_t23, edges_t25]
  decide
theorem colf_23_27 : colOverlapTile t23 t27 = false := by
  unfold colOverlapTile
  rw [edges_t23, edges_t27]
  decide
theorem colf_24_1 : colOverlapTile t24 t1 = false := by
  unfold colOverlapTile
  rw [edges_t24, edges_t1]
  decide
theorem colf_24_4 : colOverlapTile t24 t4 = false := by
  unfold colOverlapTile
  rw [edges_t24, edges_t4]
  decide
theorem colf_24_22 : colOverlapTile t24 t22 = false := by
  unfold colOverlapTile
  rw [edges_t24, edges_t22]
  decide
theorem colf_24_23 : colOverlapTile t24 t23 = false := by
  unfold colOverlapTile
  rw [edges_t24, edges_t23]
  decide
theorem colf_24_26 : colOverlapTile t24 t26 = false := by
  unfold colOverlapTile
  rw [edges_t24, edges_t26]
  decide
theorem colf_24_27 : colOverlapTile t24 t27 = false := by
  unfold colOverlapTile
  rw [edges_t24, edges_t27]
  decide
theorem colf_24_74 : colOverlapTile t24 t74 = false := by
  unfold colOverlapTile
  rw [edges_t24, edges_t74]
  decide
theorem colf_25_22 : colOverlapTile t25 t22 = false := by
  unfold colOverlapTile
  rw [edges_t25, edges_t22]
  decide
theorem colf_25_23 : colOverlapTile t25 t23 = false := by
  unfold colOverlapTile
  rw [edges_t25, edges_t23]
  decide
theorem colf_25_26 : colOverlapTile t25 t26 = false := by
  unfold colOverlapTile
  rw [edges_t25, edges_t26]
  decide
theorem colf_25_27 : colOverlapTile t25 t27 = false := by
  unfold colOverlapTile
  rw [edges_t25, edges_t27]
  decide
theorem colf_25_28 : colOverlapTile t25 t28 = false := by
  unfold colOverlapTile
  rw [edges_t25, edges_t28]
  decide
theorem colf_25_31 : colOverlapTile t25 t31 = false := by
  unfold colOverlapTile
  rw [edges_t25, edges_t31]
  decide
theorem colf_25_48 : colOverlapTile t25 t48 = false := by
  unfold colOverlapTile
  rw [edges_t25, edges_t48]
  decide
theorem colf_25_49 : colOverlapTile t25 t49 = false := by
  unfold colOverlapTile
  rw [edges_t25, edges_t49]
  decide
theorem colf_26_24 : colOverlapTile t26 t24 = false := by
  unfold colOverlapTile
  rw [edges_t26, edges_t24]
  decide
theorem colf_26_25 : colOverlapTile t26 t25 = false := by
  unfold colOverlapTile
  rw [edges_t26, edges_t25]
  decide
theorem colf_26_27 : colOverlapTile t26 t27 = false := by
  unfold colOverlapTile
  rw [edges_t26, edges_t27]
  decide
theorem colf_26_28 : colOverlapTile t26 t28 = false := by
  unfold colOverlapTile
  rw [edges_t26, edges_t28]
  decide
theorem colf_26_29 : colOverlapTile t26 t29 = false := by
  unfold colOverlapTile
  rw [edges_t26, edges_t29]
  decide
theorem colf_26_30 : colOverlapTile t26 t30 = false := by
  unfold colOverlapTile
  rw [edges_t26, edges_t30]
  decide
theorem colf_26_46 : colOverlapTile t26 t46 = false := by
  unfold colOverlapTile
  rw [edges_t26, edges_t46]
  decide
theorem colf_26_47 : colOverlapTile t26 t47 = false := by
  unfold colOverlapTile
  rw [edges_t26, edges_t47]
  decide
theorem colf_26_74 : colOverlapTile t26 t74 = false := by
  unfold colOverlapTile
  rw [edges_t26, edges_t74]
  decide
theorem colf_27_22 : colOverlapTile t27 t22 = false := by
  unfold colOverlapTile
  rw [edges_t27, edges_t22]
  decide
theorem colf_27_23 : colOverlapTile t27 t23 = false := by
  unfold colOverlapTile
  rw [edges_t27, edges_t23]
  decide
theorem colf_27_24 : colOverlapTile t27 t24 = false := by
  unfold colOverlapTile
  rw [edges_t27, edges_t24]
  decide
theorem colf_27_25 : colOverlapTile t27 t25 = false := by
  unfold colOverlapTile
  rw [edges_t27, edges_t25]
  decide
theorem colf_27_26 : colOverlapTile t27 t26 = false := by
  unfold colOverlapTile
  rw [edges_t27, edges_t26]
  decide
theorem colf_27_28 : colOverlapTile t27 t28 = false := by
  unfold colOverlapTile
  rw [edges_t27, edges_t28]
  decide
theorem colf_27_74 : colOverlapTile t27 t74 = false := by
  unfold colOverlapTile
  rw [edges_t27, edges_t74]
  decide
theorem colf_28_25 : colOverlapTile t28 t25 = false := by
  unfold colOverlapTile
  rw [edges_t28, edges_t25]
  decide
theorem colf_28_26 : colOverlapTile t28 t26 = false := by
  unfold colOverlapTile
  rw [edges_t28, edges_t26]
  decide
theorem colf_28_27 : colOverlapTile t28 t27 = false := by
  unfold colOverlapTile
  rw [edges_t28, edges_t27]
  decide
theorem colf_28_29 : colOverlapTile t28 t29 = false := by
  unfold colOverlapTile
  rw [edges_t28, edges_t29]
  decide
theorem colf_28_31 : colOverlapTile t28 t31 = false := by
  unfold colOverlapTile
  rw [edges_t28, edges_t31]
  decide
theorem colf_28_33 : colOverlapTile t28 t33 = false := by
  unfold colOverlapTile
  rw [edges_t28, edges_t33]
  decide
theorem colf_28_48 : colOverlapTile t28 t48 = false := by
  unfold colOverlapTile
  rw [edges_t28, edges_t48]
  decide
theorem colf_28_49 : colOverlapTile t28 t49 = false := by
  unfold colOverlapTile
  rw [edges_t28, edges_t49]
  decide
theorem colf_29_26 : colOverlapTile t29 t26 = false := by
  unfold colOverlapTile
  rw [edges_t29, edges_t26]
  decide
theorem colf_29_28 : colOverlapTile t29 t28 = false := by
  unfold colOverlapTile
  rw [edges_t29, edges_t28]
  decide
theorem colf_29_30 : colOverlapTile t29 t30 = false := by
  unfold colOverlapTile
  rw [edges_t29, edges_t30]
  decide
theorem colf_29_31 : colOverlapTile t29 t31 = false := by
  unfold colOverlapTile
  rw [edges_t29, edges_t31]
  decide
theorem colf_29_33 : colOverlapTile t29 t33 = false := by
  unfold colOverlapTile
  rw [edges_t29, edges_t33]
  decide
theorem colf_29_43 : colOverlapTile t29 t43 = false := by
  unfold colOverlapTile
  rw [edges_t29, edges_t43]
  decide
theorem colf_29_46 : colOverlapTile t29 t46 = false := by
  unfold colOverlapTile
  rw [edges_t29, edges_t46]
  decide
theorem colf_30_26 : colOverlapTile t30 t26 = false := by
  unfold colOverlapTile
  rw [edges_t30, edges_t26]
  decide
theorem colf_30_29 : colOverlapTile t30 t29 = false := by
  unfold colOverlapTile
  rw [edges_t30, edges_t29]
  decide
theorem colf_30_32 : colOverlapTile t30 t32 = false := by
  unfold colOverlapTile
  rw [edges_t30, edges_t32]
  decide
theorem colf_30_33 : colOverlapTile t30 t33 = false := by
  unfold colOverlapTile
  rw [edges_t30, edges_t33]
  decide
theorem colf_30_34 : colOverlapTile t30 t34 = false := by
  unfold colOverlapTile
  rw [edges_t30, edges_t34]
  decide
theorem colf_30_35 : colOverlapTile t30 t35 = false := by
  unfold colOverlapTile
  rw [edges_t30, edges_t35]
  decide
theorem colf_30_43 : colOverlapTile t30 t43 = false := by
  unfold colOverlapTile
  rw [edges_t30, edges_t43]
  decide
theorem colf_30_46 : colOverlapTile t30 t46 = false := by
  unfold colOverlapTile
  rw [edges_t30, edges_t46]
  decide
theorem colf_31_25 : colOverlapTile t31 t25 = false := by
  unfold colOverlapTile
  rw [edges_t31, edges_t25]
  decide
theorem colf_31_28 : colOverlapTile t31 t28 = false := by
  unfold colOverlapTile
  rw [edges_t31, edges_t28]
  decide
theorem colf_31_29 : colOverlapTile t31 t29 = false := by
  unfold colOverlapTile
  rw [edges_t31, edges_t29]
  decide
theorem colf_31_32 : colOverlapTile t31 t32 = false := by
  unfold colOverlapTile
  rw [edges_t31, edges_t32]
  decide
theorem colf_31_33 : colOverlapTile t31 t33 = false := by
  unfold colOverlapTile
  rw [edges_t31, edges_t33]
  decide
theorem colf_31_49 : colOverlapTile t31 t49 = false := by
  unfold colOverlapTile
  rw [edges_t31, edges_t49]
  decide
theorem colf_31_50 : colOverlapTile t31 t50 = false := by
  unfold colOverlapTile
  rw [edges_t31, edges_t50]
  decide
theorem colf_32_30 : colOverlapTile t32 t30 = false := by
  unfold colOverlapTile
  rw [edges_t32, edges_t30]
  decide
theorem colf_32_31 : colOverlapTile t32 t31 = false := by
  unfold colOverlapTile
  rw [edges_t32, edges_t31]
  decide
theorem colf_32_33 : colOverlapTile t32 t33 = false := by
  unfold colOverlapTile
  rw [edges_t32, edges_t33]
  decide
theorem colf_32_34 : colOverlapTile t32 t34 = false := by
  unfold colOverlapTile
  rw [edges_t32, edges_t34]
  decide
theorem colf_32_35 : colOverlapTile t32 t35 = false := by
  unfold colOverlapTile
  rw [edges_t32, edges_t35]
  decide
theorem colf_33_28 : colOverlapTile t33 t28 = false := by
  unfold colOverlapTile
  rw [edges_t33, edges_t28]
  decide
theorem colf_33_29 : colOverlapTile t33 t29 = false := by
  unfold colOverlapTile
  rw [edges_t33, edges_t29]
  decide
theorem colf_33_30 : colOverlapTile t33 t30 = false := by
  unfold colOverlapTile
  rw [edges_t33, edges_t30]
  decide
theorem colf_33_31 : colOverlapTile t33 t31 = false := by
  unfold colOverlapTile
  rw [edges_t33, edges_t31]
  decide
theorem colf_33_32 : colOverlapTile t33 t32 = false := by
  unfold colOverlapTile
  rw [edges_t33, edges_t32]
  decide
theorem colf_33_34 : colOverlapTile t33 t34 = false := by
  unfold colOverlapTile
  rw [edges_t33, edges_t34]
  decide
theorem colf_33_35 : colOverlapTile t33 t35 = false := by
  unfold colOverlapTile
  rw [edges_t33, edges_t35]
  decide
theorem colf_34_30 : colOverlapTile t34 t30 = false := by
  unfold colOverlapTile
  rw [edges_t34, edges_t30]
  decide
theorem colf_34_32 : colOverlapTile t34 t32 = false := by
  unfold colOverlapTile
  rw [edges_t34, edges_t32]
  decide
theorem colf_34_33 : colOverlapTile t34 t33 = false := by
  unfold colOverlapTile
  rw [edges_t34, edges_t33]
  decide
theorem colf_34_35 : colOverlapTile t34 t35 = false := by
  unfold colOverlapTile
  rw [edges_t34, edges_t35]
  decide
theorem colf_34_37 : colOverlapTile t34 t37 = false := by
  unfold colOverlapTile
  rw [edges_t34, edges_t37]
  decide
theorem colf_34_38 : colOverlapTile t34 t38 = false := by
  unfold colOverlapTile
  rw [edges_t34, edges_t38]
  decide
theorem colf_34_42 : colOverlapTile t34 t42 = false := by
  unfold colOverlapTile
  rw [edges_t34, edges_t42]
  decide
theorem colf_34_43 : colOverlapTile t34 t43 = false := by
  unfold colOverlapTile
  rw [edges_t34, edges_t43]
  decide
theorem colf_34_46 : colOverlapTile t34 t46 = false := by
  unfold colOverlapTile
  rw [edges_t34, edges_t46]
  decide
theorem colf_35_30 : colOverlapTile t35 t30 = false := by
  unfold colOverlapTile
  rw [edges_t35, edges_t30]
  decide
theorem colf_35_32 : colOverlapTile t35 t32 = false := by
  unfold colOverlapTile
  rw [edges_t35, edges_t32]
  decide
theorem colf_35_33 : colOverlapTile t35 t33 = false := by
  unfold colOverlapTile
  rw [edges_t35, edges_t33]
  decide
theorem colf_35_34 : colOverlapTile t35 t34 = false := by
  unfold colOverlapTile
  rw [edges_t35, edges_t34]
  decide
theorem colf_35_38 : colOverlapTile t35 t38 = false := by
  unfold colOverlapTile
  rw [edges_t35, edges_t38]
  decide
theorem colf_35_39 : colOverlapTile t35 t39 = false := by
  unfold colOverlapTile
  rw [edges_t35, edges_t39]
  decide
theorem colf_36_37 : colOverlapTile t36 t37 = false := by
  unfold colOverlapTile
  rw [edges_t36, edges_t37]
  decide
theorem colf_36_38 : colOverlapTile t36 t38 = false := by
  unfold colOverlapTile
  rw [edges_t36, edges_t38]
  decide
theorem colf_36_39 : colOverlapTile t36 t39 = false := by
  unfold colOverlapTile
  rw [edges_t36, edges_t39]
  decide
theorem colf_36_41 : colOverlapTile t36 t41 = false := by
  unfold colOverlapTile
  rw [edges_t36, edges_t41]
  decide
theorem colf_37_34 : colOverlapTile t37 t34 = false := by
  unfold colOverlapTile
  rw [edges_t37, edges_t34]
  decide
theorem colf_37_36 : colOverlapTile t37 t36 = false := by
  unfold colOverlapTile
  rw [edges_t37, edges_t36]
  decide
theorem colf_37_38 : colOverlapTile t37 t38 = false := by
  unfold colOverlapTile
  rw [edges_t37, edges_t38]
  decide
theorem colf_37_39 : colOverlapTile t37 t39 = false := by
  unfold colOverlapTile
  rw [edges_t37, edges_t39]
  decide
theorem colf_37_40 : colOverlapTile t37 t40 = false := by
  unfold colOverlapTile
  rw [edges_t37, edges_t40]
  decide
theorem colf_37_41 : colOverlapTile t37 t41 = false := by
  unfold colOverlapTile
  rw [edges_t37, edges_t41]
  decide
theorem colf_37_42 : colOverlapTile t37 t42 = false := by
  unfold colOverlapTile
  rw [edges_t37, edges_t42]
  decide
theorem colf_38_34 : colOverlapTile t38 t34 = false := by
  unfold colOverlapTile
  rw [edges_t38, edges_t34]
  decide
theorem colf_38_35 : colOverlapTile t38 t35 = false := by
  unfold colOverlapTile
  rw [edges_t38, edges_t35]
  decide
theorem colf_38_36 : colOverlapTile t38 t36 = false := by
  unfold colOverlapTile
  rw [edges_t38, edges_t36]
  decide
theorem colf_38_37 : colOverlapTile t38 t37 = false := by
  unfold colOverlapTile
  rw [edges_t38, edges_t37]
  decide
theorem colf_38_39 : colOverlapTile t38 t39 = false := by
  unfold colOverlapTile
  rw [edges_t38, edges_t39]
  decide
theorem colf_38_41 : colOverlapTile t38 t41 = false := by
  unfold colOverlapTile
  rw [edges_t38, edges_t41]
  decide
theorem colf_39_35 : colOverlapTile t39 t35 = false := by
  unfold colOverlapTile
  rw [edges_t39, edges_t35]
  decide
theorem colf_39_36 : colOverlapTile t39 t36 = false := by
  unfold colOverlapTile
  rw [edges_t39, edges_t36]
  decide
theorem colf_39_37 : colOverlapTile t39 t37 = false := by
  unfold colOverlapTile
  rw [edges_t39, edges_t37]
  decide
theorem colf_39_38 : colOverlapTile t39 t38 = false := by
  unfold colOverlapTile
  rw [edges_t39, edges_t38]
  decide
theorem colf_39_40 : colOverlapTile t39 t40 = false := by
  unfold colOverlapTile
  rw [edges_t39, edges_t40]
  decide
theorem colf_39_41 : colOverlapTile t39 t41 = false := by
  unfold colOverlapTile
  rw [edges_t39, edges_t41]
  decide
theorem colf_39_42 : colOverlapTile t39 t42 = false := by
  unfold colOverlapTile
  rw [edges_t39, edges_t42]
  decide
theorem colf_40_37 : colOverlapTile t40 t37 = false := by
  unfold colOverlapTile
  rw [edges_t40, edges_t37]
  decide
theorem colf_40_39 : colOverlapTile t40 t39 = false := by
  unfold colOverlapTile
  rw [edges_t40, edges_t39]
  decide
theorem colf_40_41 : colOverlapTile t40 t41 = false := by
  unfold colOverlapTile
  rw [edges_t40, edges_t41]
  decide
theorem colf_40_42 : colOverlapTile t40 t42 = false := by
  unfold colOverlapTile
  rw [edges_t40, edges_t42]
  decide
theorem colf_41_36 : colOverlapTile t41 t36 = false := by
  unfold colOverlapTile
  rw [edges_t41, edges_t36]
  decide
theorem colf_41_37 : colOverlapTile t41 t37 = false := by
  unfold colOverlapTile
  rw [edges_t41, edges_t37]
  decide
theorem colf_41_38 : colOverlapTile t41 t38 = false := by
  unfold colOverlapTile
  rw [edges_t41, edges_t38]
  decide
theorem colf_41_39 : colOverlapTile t41 t39 = false := by
  unfold colOverlapTile
  rw [edges_t41, edges_t39]
  decide
theorem colf_41_40 : colOverlapTile t41 t40 = false := by
  unfold colOverlapTile
  rw [edges_t41, edges_t40]
  decide
theorem colf_42_34 : colOverlapTile t42 t34 = false := by
  unfold colOverlapTile
  rw [edges_t42, edges_t34]
  decide
theorem colf_42_37 : colOverlapTile t42 t37 = false := by
  unfold colOverlapTile
  rw [edges_t42, edges_t37]
  decide
theorem colf_42_39 : colOverlapTile t42 t39 = false := by
  unfold colOverlapTile
  rw [edges_t42, edges_t39]
  decide
theorem colf_42_40 : colOverlapTile t42 t40 = false := by
  unfold colOverlapTile
  rw [edges_t42, edges_t40]
  decide
theorem colf_42_43 : colOverlapTile t42 t43 = false := by
  unfold colOverlapTile
  rw [edges_t42, edges_t43]
  decide
theorem colf_42_44 : colOverlapTile t42 t44 = false := by
  unfold colOverlapTile
  rw [edges_t42, edges_t44]
  decide
theorem colf_43_29 : colOverlapTile t43 t29 = false := by
  unfold colOverlapTile
  rw [edges_t43, edges_t29]
  decide
theorem colf_43_30 : colOverlapTile t43 t30 = false := by
  unfold colOverlapTile
  rw [edges_t43, edges_t30]
  decide
theorem colf_43_34 : colOverlapTile t43 t34 = false := by
  unfold colOverlapTile
  rw [edges_t43, edges_t34]
  decide
theorem colf_43_42 : colOverlapTile t43 t42 = false := by
  unfold colOverlapTile
  rw [edges_t43, edges_t42]
  decide
theorem colf_43_44 : colOverlapTile t43 t44 = false := by
  unfold colOverlapTile
  rw [edges_t43, edges_t44]
  decide
theorem colf_43_46 : colOverlapTile t43 t46 = false := by
  unfold colOverlapTile
  rw [edges_t43, edges_t46]
  decide
theorem colf_43_47 : colOverlapTile t43 t47 = false := by
  unfold colOverlapTile
  rw [edges_t43, edges_t47]
  decide
theorem colf_44_42 : colOverlapTile t44 t42 = false := by
  unfold colOverlapTile
  rw [edges_t44, edges_t42]
  decide
theorem colf_44_43 : colOverlapTile t44 t43 = false := by
  unfold colOverlapTile
  rw [edges_t44, edges_t43]
  decide
theorem colf_44_45 : colOverlapTile t44 t45 = false := by
  unfold colOverlapTile
  rw [edges_t44, edges_t45]
  decide
theorem colf_44_46 : colOverlapTile t44 t46 = false := by
  unfold colOverlapTile
  rw [edges_t44, edges_t46]
  decide
theorem colf_44_47 : colOverlapTile t44 t47 = false := by
  unfold colOverlapTile
  rw [edges_t44, edges_t47]
  decide
theorem colf_44_73 : colOverlapTile t44 t73 = false := by
  unfold colOverlapTile
  rw [edges_t44, edges_t73]
  decide
theorem colf_45_2 : colOverlapTile t45 t2 = false := by
  unfold colOverlapTile
  rw [edges_t45, edges_t2]
  decide
theorem colf_45_44 : colOverlapTile t45 t44 = false := by
  unfold colOverlapTile
  rw [edges_t45, edges_t44]
  decide
theorem colf_45_46 : colOverlapTile t45 t46 = false := by
  unfold colOverlapTile
  rw [edges_t45, edges_t46]
  decide
theorem colf_45_47 : colOverlapTile t45 t47 = false := by
  unfold colOverlapTile
  rw [edges_t45, edges_t47]
  decide
theorem colf_45_72 : colOverlapTile t45 t72 = false := by
  unfold colOverlapTile
  rw [edges_t45, edges_t72]
  decide
theorem colf_45_73 : colOverlapTile t45 t73 = false := by
  unfold colOverlapTile
  rw [edges_t45, edges_t73]
  decide
theorem colf_45_74 : colOverlapTile t45 t74 = false := by
  unfold colOverlapTile
  rw [edges_t45, edges_t74]
  decide
theorem colf_46_26 : colOverlapTile t46 t26 = false := by
  unfold colOverlapTile
  rw [edges_t46, edges_t26]
  decide
theorem colf_46_29 : colOverlapTile t46 t29 = false := by
  unfold colOverlapTile
  rw [edges_t46, edges_t29]
  decide
theorem colf_46_30 : colOverlapTile t46 t30 = false := by
  unfold colOverlapTile
  rw [edges_t46, edges_t30]
  decide
theorem colf_46_34 : colOverlapTile t46 t34 = false := by
  unfold colOverlapTile
  rw [edges_t46, edges_t34]
  decide
theorem colf_46_43 : colOverlapTile t46 t43 = false := by
  unfold colOverlapTile
  rw [edges_t46, edges_t43]
  decide
theorem colf_46_44 : colOverlapTile t46 t44 = false := by
  unfold colOverlapTile
  rw [edges_t46, edges_t44]
  decide
theorem colf_46_45 : colOverlapTile t46 t45 = false := by
  unfold colOverlapTile
  rw [edges_t46, edges_t45]
  decide
theorem colf_46_47 : colOverlapTile t46 t47 = false := by
  unfold colOverlapTile
  rw [edges_t46, edges_t47]
  decide
theorem colf_46_73 : colOverlapTile t46 t73 = false := by
  unfold colOverlapTile
  rw [edges_t46, edges_t73]
  decide
theorem colf_46_74 : colOverlapTile t46 t74 = false := by
  unfold colOverlapTile
  rw [edges_t46, edges_t74]
  decide
theorem colf_47_2 : colOverlapTile t47 t2 = false := by
  unfold colOverlapTile
  rw [edges_t47, edges_t2]
  decide
theorem colf_47_26 : colOverlapTile t47 t26 = false := by
  unfold colOverlapTile
  rw [edges_t47, edges_t26]
  decide
theorem colf_47_43 : colOverlapTile t47 t43 = false := by
  unfold colOverlapTile
  rw [edges_t47, edges_t43]
  decide
theorem colf_47_44 : colOverlapTile t47 t44 = false := by
  unfold colOverlapTile
  rw [edges_t47, edges_t44]
  decide
theorem colf_47_45 : colOverlapTile t47 t45 = false := by
  unfold colOverlapTile
  rw [edges_t47, edges_t45]
  decide
theorem colf_47_46 : colOverlapTile t47 t46 = false := by
  unfold colOverlapTile
  rw [edges_t47, edges_t46]
  decide
theorem colf_47_72 : colOverlapTile t47 t72 = false := by
  unfold colOverlapTile
  rw [edges_t47, edges_t72]
  decide
theorem colf_47_73 : colOverlapTile t47 t73 = false := by
  unfold colOverlapTile
  rw [edges_t47, edges_t73]
  decide
theorem colf_48_22 : colOverlapTile t48 t22 = false := by
  unfold colOverlapTile
  rw [edges_t48, edges_t22]
  decide
theorem colf_48_25 : colOverlapTile t48 t25 = false := by
  unfold colOverlapTile
  rw [edges_t48, edges_t25]
  decide
theorem colf_48_28 : colOverlapTile t48 t28 = false := by
  unfold colOverlapTile
  rw [edges_t48, edges_t28]
  decide
theorem colf_48_49 : colOverlapTile t48 t49 = false := by
  unfold colOverlapTile
  rw [edges_t48, edges_t49]
  decide
theorem colf_48_51 : colOverlapTile t48 t51 = false := by
  unfold colOverlapTile
  rw [edges_t48, edges_t51]
  decide
theorem colf_48_53 : colOverlapTile t48 t53 = false := by
  unfold colOverlapTile
  rw [edges_t48, edges_t53]
  decide
theorem colf_48_75 : colOverlapTile t48 t75 = false := by
  unfold colOverlapTile
  rw [edges_t48, edges_t75]
  decide
theorem colf_49_22 : colOverlapTile t49 t22 = false := by
  unfold colOverlapTile
  rw [edges_t49, edges_t22]
  decide
theorem colf_49_25 : colOverlapTile t49 t25 = false := by
  unfold colOverlapTile
  rw [edges_t49, edges_t25]
  decide
theorem colf_49_28 : colOverlapTile t49 t28 = false := by
  unfold colOverlapTile
  rw [edges_t49, edges_t28]
  decide
theorem colf_49_31 : colOverlapTile t49 t31 = false := by
  unfold colOverlapTile
  rw [edges_t49, edges_t31]
  decide
theorem colf_49_48 : colOverlapTile t49 t48 = false := by
  unfold colOverlapTile
  rw [edges_t49, edges_t48]
  decide
theorem colf_49_50 : colOverlapTile t49 t50 = false := by
  unfold colOverlapTile
  rw [edges_t49, edges_t50]
  decide
theorem colf_49_51 : colOverlapTile t49 t51 = false := by
  unfold colOverlapTile
  rw [edges_t49, edges_t51]
  decide
theorem colf_49_52 : colOverlapTile t49 t52 = false := by
  unfold colOverlapTile
  rw [edges_t49, edges_t52]
  decide
theorem colf_49_53 : colOverlapTile t49 t53 = false := by
  unfold colOverlapTile
  rw [edges_t49, edges_t53]
  decide
theorem colf_50_31 : colOverlapTile t50 t31 = false := by
  unfold colOverlapTile
  rw [edges_t50, edges_t31]
  decide
theorem colf_50_49 : colOverlapTile t50 t49 = false := by
  unfold colOverlapTile
  rw [edges_t50, edges_t49]
  decide
theorem colf_50_51 : colOverlapTile t50 t51 = false := by
  unfold colOverlapTile
  rw [edges_t50, edges_t51]
  decide
theorem colf_50_52 : colOverlapTile t50 t52 = false := by
  unfold colOverlapTile
  rw [edges_t50, edges_t52]
  decide
theorem colf_50_53 : colOverlapTile t50 t53 = false := by
  unfold colOverlapTile
  rw [edges_t50, edges_t53]
  decide
theorem colf_51_48 : colOverlapTile t51 t48 = false := by
  unfold colOverlapTile
  rw [edges_t51, edges_t48]
  decide
theorem colf_51_49 : colOverlapTile t51 t49 = false := by
  unfold colOverlapTile
  rw [edges_t51, edges_t49]
  decide
theorem colf_51_50 : colOverlapTile t51 t50 = false := by
  unfold colOverlapTile
  rw [edges_t51, edges_t50]
  decide
theorem colf_51_52 : colOverlapTile t51 t52 = false := by
  unfold colOverlapTile
  rw [edges_t51, edges_t52]
  decide
theorem colf_51_53 : colOverlapTile t51 t53 = false := by
  unfold colOverlapTile
  rw [edges_t51, edges_t53]
  decide
theorem colf_51_54 : colOverlapTile t51 t54 = false := by
  unfold colOverlapTile
  rw [edges_t51, edges_t54]
  decide
theorem colf_51_75 : colOverlapTile t51 t75 = false := by
  unfold colOverlapTile
  rw [edges_t51, edges_t75]
  decide
theorem colf_52_49 : colOverlapTile t52 t49 = false := by
  unfold colOverlapTile
  rw [edges_t52, edges_t49]
  decide
theorem colf_52_50 : colOverlapTile t52 t50 = false := by
  unfold colOverlapTile
  rw [edges_t52, edges_t50]
  decide
theorem colf_52_51 : colOverlapTile t52 t51 = false := by
  unfold colOverlapTile
  rw [edges_t52, edges_t51]
  decide
theorem colf_52_53 : colOverlapTile t52 t53 = false := by
  unfold colOverlapTile
  rw [edges_t52, edges_t53]
  decide
theorem colf_52_54 : colOverlapTile t52 t54 = false := by
  unfold colOverlapTile
  rw [edges_t52, edges_t54]
  decide
theorem colf_52_55 : colOverlapTile t52 t55 = false := by
  unfold colOverlapTile
  rw [edges_t52, edges_t55]
  decide
theorem colf_53_48 : colOverlapTile t53 t48 = false := by
  unfold colOverlapTile
  rw [edges_t53, edges_t48]
  decide
theorem colf_53_49 : colOverlapTile t53 t49 = false := by
  unfold colOverlapTile
  rw [edges_t53, edges_t49]
  decide
theorem colf_53_50 : colOverlapTile t53 t50 = false := by
  unfold colOverlapTile
  rw [edges_t53, edges_t50]
  decide
theorem colf_53_51 : colOverlapTile t53 t51 = false := by
  unfold colOverlapTile
  rw [edges_t53, edges_t51]
  decide
theorem colf_53_52 : colOverlapTile t53 t52 = false := by
  unfold colOverlapTile
  rw [edges_t53, edges_t52]
  decide
theorem colf_53_55 : colOverlapTile t53 t55 = false := by
  unfold colOverlapTile
  rw [edges_t53, edges_t55]
  decide
theorem colf_53_75 : colOverlapTile t53 t75 = false := by
  unfold colOverlapTile
  rw [edges_t53, edges_t75]
  decide
theorem colf_54_12 : colOverlapTile t54 t12 = false := by
  unfold colOverlapTile
  rw [edges_t54, edges_t12]
  decide
theorem colf_54_51 : colOverlapTile t54 t51 = false := by
  unfold colOverlapTile
  rw [edges_t54, edges_t51]
  decide
theorem colf_54_52 : colOverlapTile t54 t52 = false := by
  unfold colOverlapTile
  rw [edges_t54, edges_t52]
  decide
theorem colf_54_55 : colOverlapTile t54 t55 = false := by
  unfold colOverlapTile
  rw [edges_t54, edges_t55]
  decide
theorem colf_54_57 : colOverlapTile t54 t57 = false := by
  unfold colOverlapTile
  rw [edges_t54, edges_t57]
  decide
theorem colf_54_58 : colOverlapTile t54 t58 = false := by
  unfold colOverlapTile
  rw [edges_t54, edges_t58]
  decide
theorem colf_54_59 : colOverlapTile t54 t59 = false := by
  unfold colOverlapTile
  rw [edges_t54, edges_t59]
  decide
theorem colf_54_75 : colOverlapTile t54 t75 = false := by
  unfold colOverlapTile
  rw [edges_t54, edges_t75]
  decide
theorem colf_54_76 : colOverlapTile t54 t76 = false := by
  unfold colOverlapTile
  rw [edges_t54, edges_t76]
  decide
theorem colf_55_52 : colOverlapTile t55 t52 = false := by
  unfold colOverlapTile
  rw [edges_t55, edges_t52]
  decide
theorem colf_55_53 : colOverlapTile t55 t53 = false := by
  unfold colOverlapTile
  rw [edges_t55, edges_t53]
  decide
theorem colf_55_54 : colOverlapTile t55 t54 = false := by
  unfold colOverlapTile
  rw [edges_t55, edges_t54]
  decide
theorem colf_55_58 : colOverlapTile t55 t58 = false := by
  unfold colOverlapTile
  rw [edges_t55, edges_t58]
  decide
theorem colf_55_59 : colOverlapTile t55 t59 = false := by
  unfold colOverlapTile
  rw [edges_t55, edges_t59]
  decide
theorem colf_56_57 : colOverlapTile t56 t57 = false := by
  unfold colOverlapTile
  rw [edges_t56, edges_t57]
  decide
theorem colf_56_58 : colOverlapTile t56 t58 = false := by
  unfold colOverlapTile
  rw [edges_t56, edges_t58]
  decide
theorem colf_56_59 : colOverlapTile t56 t59 = false := by
  unfold colOverlapTile
  rw [edges_t56, edges_t59]
  decide
theorem colf_56_60 : colOverlapTile t56 t60 = false := by
  unfold colOverlapTile
  rw [edges_t56, edges_t60]
  decide
theorem colf_56_61 : colOverlapTile t56 t61 = false := by
  unfold colOverlapTile
  rw [edges_t56, edges_t61]
  decide
theorem colf_56_63 : colOverlapTile t56 t63 = false := by
  unfold colOverlapTile
  rw [edges_t56, edges_t63]
  decide
theorem colf_57_54 : colOverlapTile t57 t54 = false := by
  unfold colOverlapTile
  rw [edges_t57, edges_t54]
  decide
theorem colf_57_56 : colOverlapTile t57 t56 = false := by
  unfold colOverlapTile
  rw [edges_t57, edges_t56]
  decide
theorem colf_57_58 : colOverlapTile t57 t58 = false := by
  unfold colOverlapTile
  rw [edges_t57, edges_t58]
  decide
theorem colf_57_59 : colOverlapTile t57 t59 = false := by
  unfold colOverlapTile
  rw [edges_t57, edges_t59]
  decide
theorem colf_57_62 : colOverlapTile t57 t62 = false := by
  unfold colOverlapTile
  rw [edges_t57, edges_t62]
  decide
theorem colf_57_63 : colOverlapTile t57 t63 = false := by
  unfold colOverlapTile
  rw [edges_t57, edges_t63]
  decide
theorem colf_58_12 : colOverlapTile t58 t12 = false := by
  unfold colOverlapTile
  rw [edges_t58, edges_t12]
  decide
theorem colf_58_16 : colOverlapTile t58 t16 = false := by
  unfold colOverlapTile
  rw [edges_t58, edges_t16]
  decide
theorem colf_58_54 : colOverlapTile t58 t54 = false := by
  unfold colOverlapTile
  rw [edges_t58, edges_t54]
  decide
theorem colf_58_55 : colOverlapTile t58 t55 = false := by
  unfold colOverlapTile
  rw [edges_t58, edges_t55]
  decide
theorem colf_58_56 : colOverlapTile t58 t56 = false := by
  unfold colOverlapTile
  rw [edges_t58, edges_t56]
  decide
theorem colf_58_57 : colOverlapTile t58 t57 = false := by
  unfold colOverlapTile
  rw [edges_t58, edges_t57]
  decide
theorem colf_58_59 : colOverlapTile t58 t59 = false := by
  unfold colOverlapTile
  rw [edges_t58, edges_t59]
  decide
theorem colf_58_61 : colOverlapTile t58 t61 = false := by
  unfold colOverlapTile
  rw [edges_t58, edges_t61]
  decide
theorem colf_58_63 : colOverlapTile t58 t63 = false := by
  unfold colOverlapTile
  rw [edges_t58, edges_t63]
  decide
theorem colf_58_76 : colOverlapTile t58 t76 = false := by
  unfold colOverlapTile
  rw [edges_t58, edges_t76]
  decide
theorem colf_59_54 : colOverlapTile t59 t54 = false := by
  unfold colOverlapTile
  rw [edges_t59, edges_t54]
  decide
theorem colf_59_55 : colOverlapTile t59 t55 = false := by
  unfold colOverlapTile
  rw [edges_t59, edges_t55]
  decide
theorem colf_59_56 : colOverlapTile t59 t56 = false := by
  unfold colOverlapTile
  rw [edges_t59, edges_t56]
  decide
theorem colf_59_57 : colOverlapTile t59 t57 = false := by
  unfold colOverlapTile
  rw [edges_t59, edges_t57]
  decide
theorem colf_59_58 : colOverlapTile t59 t58 = false := by
  unfold colOverlapTile
  rw [edges_t59, edges_t58]
  decide
theorem colf_59_61 : colOverlapTile t59 t61 = false := by
  unfold colOverlapTile
  rw [edges_t59, edges_t61]
  decide
theorem colf_59_62 : colOverlapTile t59 t62 = false := by
  unfold colOverlapTile
  rw [edges_t59, edges_t62]
  decide
theorem colf_59_63 : colOverlapTile t59 t63 = false := by
  unfold colOverlapTile
  rw [edges_t59, edges_t63]
  decide
theorem colf_60_16 : colOverlapTile t60 t16 = false := by
  unfold colOverlapTile
  rw [edges_t60, edges_t16]
  decide
theorem colf_60_56 : colOverlapTile t60 t56 = false := by
  unfold colOverlapTile
  rw [edges_t60, edges_t56]
  decide
theorem colf_60_61 : colOverlapTile t60 t61 = false := by
  unfold colOverlapTile
  rw [edges_t60, edges_t61]
  decide
theorem colf_61_12 : colOverlapTile t61 t12 = false := by
  unfold colOverlapTile
  rw [edges_t61, edges_t12]
  decide
theorem colf_61_16 : colOverlapTile t61 t16 = false := by
  unfold colOverlapTile
  rw [edges_t61, edges_t16]
  decide
theorem colf_61_56 : colOverlapTile t61 t56 = false := by
  unfold colOverlapTile
  rw [edges_t61, edges_t56]
  decide
theorem colf_61_58 : colOverlapTile t61 t58 = false := by
  unfold colOverlapTile
  rw [edges_t61, edges_t58]
  decide
theorem colf_61_59 : colOverlapTile t61 t59 = false := by
  unfold colOverlapTile
  rw [edges_t61, edges_t59]
  decide
theorem colf_61_60 : colOverlapTile t61 t60 = false := by
  unfold colOverlapTile
  rw [edges_t61, edges_t60]
  decide
theorem colf_61_76 : colOverlapTile t61 t76 = false := by
  unfold colOverlapTile
  rw [edges_t61, edges_t76]
  decide
theorem colf_62_57 : colOverlapTile t62 t57 = false := by
  unfold colOverlapTile
  rw [edges_t62, edges_t57]
  decide
theorem colf_62_59 : colOverlapTile t62 t59 = false := by
  unfold colOverlapTile
  rw [edges_t62, edges_t59]
  decide
theorem colf_62_63 : colOverlapTile t62 t63 = false := by
  unfold colOverlapTile
  rw [edges_t62, edges_t63]
  decide
theorem colf_62_65 : colOverlapTile t62 t65 = false := by
  unfold colOverlapTile
  rw [edges_t62, edges_t65]
  decide
theorem colf_62_66 : colOverlapTile t62 t66 = false := by
  unfold colOverlapTile
  rw [edges_t62, edges_t66]
  decide
theorem colf_62_67 : colOverlapTile t62 t67 = false := by
  unfold colOverlapTile
  rw [edges_t62, edges_t67]
  decide
theorem colf_63_56 : colOverlapTile t63 t56 = false := by
  unfold colOverlapTile
  rw [edges_t63, edges_t56]
  decide
theorem colf_63_57 : colOverlapTile t63 t57 = false := by
  unfold colOverlapTile
  rw [edges_t63, edges_t57]
  decide
theorem colf_63_58 : colOverlapTile t63 t58 = false := by
  unfold colOverlapTile
  rw [edges_t63, edges_t58]
  decide
theorem colf_63_59 : colOverlapTile t63 t59 = false := by
  unfold colOverlapTile
  rw [edges_t63, edges_t59]
  decide
theorem colf_63_62 : colOverlapTile t63 t62 = false := by
  unfold colOverlapTile
  rw [edges_t63, edges_t62]
  decide
theorem colf_63_65 : colOverlapTile t63 t65 = false := by
  unfold colOverlapTile
  rw [edges_t63, edges_t65]
  decide
theorem colf_63_66 : colOverlapTile t63 t66 = false := by
  unfold colOverlapTile
  rw [edges_t63, edges_t66]
  decide
theorem colf_64_66 : colOverlapTile t64 t66 = false := by
  unfold colOverlapTile
  rw [edges_t64, edges_t66]
  decide
theorem colf_64_67 : colOverlapTile t64 t67 = false := by
  unfold colOverlapTile
  rw [edges_t64, edges_t67]
  decide
theorem colf_64_68 : colOverlapTile t64 t68 = false := by
  unfold colOverlapTile
  rw [edges_t64, edges_t68]
  decide
theorem colf_64_69 : colOverlapTile t64 t69 = false := by
  unfold colOverlapTile
  rw [edges_t64, edges_t69]
  decide
theorem colf_64_71 : colOverlapTile t64 t71 = false := by
  unfold colOverlapTile
  rw [edges_t64, edges_t71]
  decide
theorem colf_65_62 : colOverlapTile t65 t62 = false := by
  unfold colOverlapTile
  rw [edges_t65, edges_t62]
  decide
theorem colf_65_63 : colOverlapTile t65 t63 = false := by
  unfold colOverlapTile
  rw [edges_t65, edges_t63]
  decide
theorem colf_65_66 : colOverlapTile t65 t66 = false := by
  unfold colOverlapTile
  rw [edges_t65, edges_t66]
  decide
theorem colf_65_67 : colOverlapTile t65 t67 = false := by
  unfold colOverlapTile
  rw [edges_t65, edges_t67]
  decide
theorem colf_65_70 : colOverlapTile t65 t70 = false := by
  unfold colOverlapTile
  rw [edges_t65, edges_t70]
  decide
theorem colf_65_71 : colOverlapTile t65 t71 = false := by
  unfold colOverlapTile
  rw [edges_t65, edges_t71]
  decide
theorem colf_66_62 : colOverlapTile t66 t62 = false := by
  unfold colOverlapTile
  rw [edges_t66, edges_t62]
  decide
theorem colf_66_63 : colOverlapTile t66 t63 = false := by
  unfold colOverlapTile
  rw [edges_t66, edges_t63]
  decide
theorem colf_66_64 : colOverlapTile t66 t64 = false := by
  unfold colOverlapTile
  rw [edges_t66, edges_t64]
  decide
theorem colf_66_65 : colOverlapTile t66 t65 = false := by
  unfold colOverlapTile
  rw [edges_t66, edges_t65]
  decide
theorem colf_66_67 : colOverlapTile t66 t67 = false := by
  unfold colOverlapTile
  rw [edges_t66, edges_t67]
  decide
theorem colf_66_68 : colOverlapTile t66 t68 = false := by
  unfold colOverlapTile
  rw [edges_t66, edges_t68]
  decide
theorem colf_66_69 : colOverlapTile t66 t69 = false := by
  unfold colOverlapTile
  rw [edges_t66, edges_t69]
  decide
theorem colf_67_62 : colOverlapTile t67 t62 = false := by
  unfold colOverlapTile
  rw [edges_t67, edges_t62]
  decide
theorem colf_67_64 : colOverlapTile t67 t64 = false := by
  unfold colOverlapTile
  rw [edges_t67, edges_t64]
  decide
theorem colf_67_65 : colOverlapTile t67 t65 = false := by
  unfold colOverlapTile
  rw [edges_t67, edges_t65]
  decide
theorem colf_67_66 : colOverlapTile t67 t66 = false := by
  unfold colOverlapTile
  rw [edges_t67, edges_t66]
  decide
theorem colf_67_68 : colOverlapTile t67 t68 = false := by
  unfold colOverlapTile
  rw [edges_t67, edges_t68]
  decide
theorem colf_67_69 : colOverlapTile t67 t69 = false := by
  unfold colOverlapTile
  rw [edges_t67, edges_t69]
  decide
theorem colf_67_70 : colOverlapTile t67 t70 = false := by
  unfold colOverlapTile
  rw [edges_t67, edges_t70]
  decide
theorem colf_67_71 : colOverlapTile t67 t71 = false := by
  unfold colOverlapTile
  rw [edges_t67, edges_t71]
  decide
theorem colf_68_64 : colOverlapTile t68 t64 = false := by
  unfold colOverlapTile
  rw [edges_t68, edges_t64]
  decide
theorem colf_68_66 : colOverlapTile t68 t66 = false := by
  unfold colOverlapTile
  rw [edges_t68, edges_t66]
  decide
theorem colf_68_67 : colOverlapTile t68 t67 = false := by
  unfold colOverlapTile
  rw [edges_t68, edges_t67]
  decide
theorem colf_68_69 : colOverlapTile t68 t69 = false := by
  unfold colOverlapTile
  rw [edges_t68, edges_t69]
  decide
theorem colf_69_64 : colOverlapTile t69 t64 = false := by
  unfold colOverlapTile
  rw [edges_t69, edges_t64]
  decide
theorem colf_69_66 : colOverlapTile t69 t66 = false := by
  unfold colOverlapTile
  rw [edges_t69, edges_t66]
  decide
theorem colf_69_67 : colOverlapTile t69 t67 = false := by
  unfold colOverlapTile
  rw [edges_t69, edges_t67]
  decide
theorem colf_69_68 : colOverlapTile t69 t68 = false := by
  unfold colOverlapTile
  rw [edges_t69, edges_t68]
  decide
theorem colf_70_65 : colOverlapTile t70 t65 = false := by
  unfold colOverlapTile
  rw [edges_t70, edges_t65]
  decide
theorem colf_70_67 : colOverlapTile t70 t67 = false := by
  unfold colOverlapTile
  rw [edges_t70, edges_t67]
  decide
theorem colf_70_71 : colOverlapTile t70 t71 = false := by
  unfold colOverlapTile
  rw [edges_t70, edges_t71]
  decide
theorem colf_71_64 : colOverlapTile t71 t64 = false := by
  unfold colOverlapTile
  rw [edges_t71, edges_t64]
  decide
theorem colf_71_65 : colOverlapTile t71 t65 = false := by
  unfold colOverlapTile
  rw [edges_t71, edges_t65]
  decide
theorem colf_71_67 : colOverlapTile t71 t67 = false := by
  unfold colOverlapTile
  rw [edges_t71, edges_t67]
  decide
theorem colf_71_70 : colOverlapTile t71 t70 = false := by
  unfold colOverlapTile
  rw [edges_t71, edges_t70]
  decide
theorem colf_72_2 : colOverlapTile t72 t2 = false := by
  unfold colOverlapTile
  rw [edges_t72, edges_t2]
  decide
theorem colf_72_19 : colOverlapTile t72 t19 = false := by
  unfold colOverlapTile
  rw [edges_t72, edges_t19]
  decide
theorem colf_72_45 : colOverlapTile t72 t45 = false := by
  unfold colOverlapTile
  rw [edges_t72, edges_t45]
  decide
theorem colf_72_47 : colOverlapTile t72 t47 = false := by
  unfold colOverlapTile
  rw [edges_t72, edges_t47]
  decide
theorem colf_72_73 : colOverlapTile t72 t73 = false := by
  unfold colOverlapTile
  rw [edges_t72, edges_t73]
  decide
theorem colf_73_44 : colOverlapTile t73 t44 = false := by
  unfold colOverlapTile
  rw [edges_t73, edges_t44]
  decide
theorem colf_73_45 : colOverlapTile t73 t45 = false := by
  unfold colOverlapTile
  rw [edges_t73, edges_t45]
  decide
theorem colf_73_46 : colOverlapTile t73 t46 = false := by
  unfold colOverlapTile
  rw [edges_t73, edges_t46]
  decide
theorem colf_73_47 : colOverlapTile t73 t47 = false := by
  unfold colOverlapTile
  rw [edges_t73, edges_t47]
  decide
theorem colf_73_72 : colOverlapTile t73 t72 = false := by
  unfold colOverlapTile
  rw [edges_t73, edges_t72]
  decide
theorem colf_74_1 : colOverlapTile t74 t1 = false := by
  unfold colOverlapTile
  rw [edges_t74, edges_t1]
  decide
theorem colf_74_2 : colOverlapTile t74 t2 = false := by
  unfold colOverlapTile
  rw [edges_t74, edges_t2]
  decide
theorem colf_74_3 : colOverlapTile t74 t3 = false := by
  unfold colOverlapTile
  rw [edges_t74, edges_t3]
  decide
theorem colf_74_24 : colOverlapTile t74 t24 = false := by
  unfold colOverlapTile
  rw [edges_t74, edges_t24]
  decide
theorem colf_74_26 : colOverlapTile t74 t26 = false := by
  unfold colOverlapTile
  rw [edges_t74, edges_t26]
  decide
theorem colf_74_27 : colOverlapTile t74 t27 = false := by
  unfold colOverlapTile
  rw [edges_t74, edges_t27]
  decide
theorem colf_74_45 : colOverlapTile t74 t45 = false := by
  unfold colOverlapTile
  rw [edges_t74, edges_t45]
  decide
theorem colf_74_46 : colOverlapTile t74 t46 = false := by
  unfold colOverlapTile
  rw [edges_t74, edges_t46]
  decide
theorem colf_75_13 : colOverlapTile t75 t13 = false := by
  unfold colOverlapTile
  rw [edges_t75, edges_t13]
  decide
theorem colf_75_15 : colOverlapTile t75 t15 = false := by
  unfold colOverlapTile
  rw [edges_t75, edges_t15]
  decide
theorem colf_75_22 : colOverlapTile t75 t22 = false := by
  unfold colOverlapTile
  rw [edges_t75, edges_t22]
  decide
theorem colf_75_48 : colOverlapTile t75 t48 = false := by
  unfold colOverlapTile
  rw [edges_t75, edges_t48]
  decide
theorem colf_75_51 : colOverlapTile t75 t51 = false := by
  unfold colOverlapTile
  rw [edges_t75, edges_t51]
  decide
theorem colf_75_53 : colOverlapTile t75 t53 = false := by
  unfold colOverlapTile
  rw [edges_t75, edges_t53]
  decide
theorem colf_75_54 : colOverlapTile t75 t54 = false := by
  unfold colOverlapTile
  rw [edges_t75, edges_t54]
  decide
theorem colf_75_76 : colOverlapTile t75 t76 = false := by
  unfold colOverlapTile
  rw [edges_t75, edges_t76]
  decide
theorem colf_76_12 : colOverlapTile t76 t12 = false := by
  unfold colOverlapTile
  rw [edges_t76, edges_t12]
  decide
theorem colf_76_13 : colOverlapTile t76 t13 = false := by
  unfold colOverlapTile
  rw [edges_t76, edges_t13]
  decide
theorem colf_76_15 : colOverlapTile t76 t15 = false := by
  unfold colOverlapTile
  rw [edges_t76, edges_t15]
  decide
theorem colf_76_54 : colOverlapTile t76 t54 = false := by
  unfold colOverlapTile
  rw [edges_t76, edges_t54]
  decide
theorem colf_76_58 : colOverlapTile t76 t58 = false := by
  unfold colOverlapTile
  rw [edges_t76, edges_t58]
  decide
theorem colf_76_61 : colOverlapTile t76 t61 = false := by
  unfold colOverlapTile
  rw [edges_t76, edges_t61]
  decide
theorem colf_76_75 : colOverlapTile t76 t75 = false := by
  unfold colOverlapTile
  rw [edges_t76, edges_t75]
  decide

-- el unico solape colineal del parche: (55, 57), en ambos ordenes
theorem col_55_57 : colOverlapTile t55 t57 = true := by
  unfold colOverlapTile
  rw [edges_t55, edges_t57]
  decide
theorem col_57_55 : colOverlapTile t57 t55 = true := by
  unfold colOverlapTile
  rw [edges_t57, edges_t55]
  decide

-- las 5 850 parejas ordenadas que sobreviven a la clausula exacta
theorem exacto_0_1 : pairOK_exacto t0 t1 = true :=
  pairOK_exacto_of_box t0 t1 (bbox t0.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_0_2 : pairOK_exacto t0 t2 = true :=
  pairOK_exacto_of_edges t0 t2 (bbox t0.verts) (bbox t2.verts) rfl rfl (by
    rw [par_0_2]
    simp [colf_0_2])
theorem exacto_0_3 : pairOK_exacto t0 t3 = true :=
  pairOK_exacto_of_edges t0 t3 (bbox t0.verts) (bbox t3.verts) rfl rfl (by
    rw [par_0_3]
    simp [colf_0_3])
theorem exacto_0_4 : pairOK_exacto t0 t4 = true :=
  pairOK_exacto_of_edges t0 t4 (bbox t0.verts) (bbox t4.verts) rfl rfl (by
    rw [par_0_4]
    simp [colf_0_4])
theorem exacto_0_5 : pairOK_exacto t0 t5 = true :=
  pairOK_exacto_of_edges t0 t5 (bbox t0.verts) (bbox t5.verts) rfl rfl (by
    rw [par_0_5]
    simp [colf_0_5])
theorem exacto_0_6 : pairOK_exacto t0 t6 = true :=
  pairOK_exacto_of_box t0 t6 (bbox t0.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_0_7 : pairOK_exacto t0 t7 = true :=
  pairOK_exacto_of_box t0 t7 (bbox t0.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_0_8 : pairOK_exacto t0 t8 = true :=
  pairOK_exacto_of_box t0 t8 (bbox t0.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_0_9 : pairOK_exacto t0 t9 = true :=
  pairOK_exacto_of_box t0 t9 (bbox t0.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_0_10 : pairOK_exacto t0 t10 = true :=
  pairOK_exacto_of_box t0 t10 (bbox t0.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_0_11 : pairOK_exacto t0 t11 = true :=
  pairOK_exacto_of_box t0 t11 (bbox t0.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_0_12 : pairOK_exacto t0 t12 = true :=
  pairOK_exacto_of_box t0 t12 (bbox t0.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_0_13 : pairOK_exacto t0 t13 = true :=
  pairOK_exacto_of_box t0 t13 (bbox t0.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_0_14 : pairOK_exacto t0 t14 = true :=
  pairOK_exacto_of_box t0 t14 (bbox t0.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_0_15 : pairOK_exacto t0 t15 = true :=
  pairOK_exacto_of_box t0 t15 (bbox t0.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_0_16 : pairOK_exacto t0 t16 = true :=
  pairOK_exacto_of_box t0 t16 (bbox t0.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_0_17 : pairOK_exacto t0 t17 = true :=
  pairOK_exacto_of_box t0 t17 (bbox t0.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_0_18 : pairOK_exacto t0 t18 = true :=
  pairOK_exacto_of_edges t0 t18 (bbox t0.verts) (bbox t18.verts) rfl rfl (by
    rw [par_0_18]
    simp [colf_0_18])
theorem exacto_0_19 : pairOK_exacto t0 t19 = true :=
  pairOK_exacto_of_edges t0 t19 (bbox t0.verts) (bbox t19.verts) rfl rfl (by
    rw [par_0_19]
    simp [colf_0_19])
theorem exacto_0_20 : pairOK_exacto t0 t20 = true :=
  pairOK_exacto_of_box t0 t20 (bbox t0.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_0_21 : pairOK_exacto t0 t21 = true :=
  pairOK_exacto_of_box t0 t21 (bbox t0.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_0_22 : pairOK_exacto t0 t22 = true :=
  pairOK_exacto_of_box t0 t22 (bbox t0.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_0_23 : pairOK_exacto t0 t23 = true :=
  pairOK_exacto_of_box t0 t23 (bbox t0.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_0_24 : pairOK_exacto t0 t24 = true :=
  pairOK_exacto_of_box t0 t24 (bbox t0.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_0_25 : pairOK_exacto t0 t25 = true :=
  pairOK_exacto_of_box t0 t25 (bbox t0.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_0_26 : pairOK_exacto t0 t26 = true :=
  pairOK_exacto_of_box t0 t26 (bbox t0.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_0_27 : pairOK_exacto t0 t27 = true :=
  pairOK_exacto_of_box t0 t27 (bbox t0.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_0_28 : pairOK_exacto t0 t28 = true :=
  pairOK_exacto_of_box t0 t28 (bbox t0.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_0_29 : pairOK_exacto t0 t29 = true :=
  pairOK_exacto_of_box t0 t29 (bbox t0.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_0_30 : pairOK_exacto t0 t30 = true :=
  pairOK_exacto_of_box t0 t30 (bbox t0.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_0_31 : pairOK_exacto t0 t31 = true :=
  pairOK_exacto_of_box t0 t31 (bbox t0.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_0_32 : pairOK_exacto t0 t32 = true :=
  pairOK_exacto_of_box t0 t32 (bbox t0.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_0_33 : pairOK_exacto t0 t33 = true :=
  pairOK_exacto_of_box t0 t33 (bbox t0.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_0_34 : pairOK_exacto t0 t34 = true :=
  pairOK_exacto_of_box t0 t34 (bbox t0.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_0_35 : pairOK_exacto t0 t35 = true :=
  pairOK_exacto_of_box t0 t35 (bbox t0.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_0_36 : pairOK_exacto t0 t36 = true :=
  pairOK_exacto_of_box t0 t36 (bbox t0.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_0_37 : pairOK_exacto t0 t37 = true :=
  pairOK_exacto_of_box t0 t37 (bbox t0.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_0_38 : pairOK_exacto t0 t38 = true :=
  pairOK_exacto_of_box t0 t38 (bbox t0.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_0_39 : pairOK_exacto t0 t39 = true :=
  pairOK_exacto_of_box t0 t39 (bbox t0.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_0_40 : pairOK_exacto t0 t40 = true :=
  pairOK_exacto_of_box t0 t40 (bbox t0.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_0_41 : pairOK_exacto t0 t41 = true :=
  pairOK_exacto_of_box t0 t41 (bbox t0.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_0_42 : pairOK_exacto t0 t42 = true :=
  pairOK_exacto_of_box t0 t42 (bbox t0.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_0_43 : pairOK_exacto t0 t43 = true :=
  pairOK_exacto_of_box t0 t43 (bbox t0.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_0_44 : pairOK_exacto t0 t44 = true :=
  pairOK_exacto_of_box t0 t44 (bbox t0.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_0_45 : pairOK_exacto t0 t45 = true :=
  pairOK_exacto_of_box t0 t45 (bbox t0.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_0_46 : pairOK_exacto t0 t46 = true :=
  pairOK_exacto_of_box t0 t46 (bbox t0.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_0_47 : pairOK_exacto t0 t47 = true :=
  pairOK_exacto_of_box t0 t47 (bbox t0.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_0_48 : pairOK_exacto t0 t48 = true :=
  pairOK_exacto_of_box t0 t48 (bbox t0.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_0_49 : pairOK_exacto t0 t49 = true :=
  pairOK_exacto_of_box t0 t49 (bbox t0.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_0_50 : pairOK_exacto t0 t50 = true :=
  pairOK_exacto_of_box t0 t50 (bbox t0.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_0_51 : pairOK_exacto t0 t51 = true :=
  pairOK_exacto_of_box t0 t51 (bbox t0.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_0_52 : pairOK_exacto t0 t52 = true :=
  pairOK_exacto_of_box t0 t52 (bbox t0.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_0_53 : pairOK_exacto t0 t53 = true :=
  pairOK_exacto_of_box t0 t53 (bbox t0.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_0_54 : pairOK_exacto t0 t54 = true :=
  pairOK_exacto_of_box t0 t54 (bbox t0.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_0_55 : pairOK_exacto t0 t55 = true :=
  pairOK_exacto_of_box t0 t55 (bbox t0.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_0_56 : pairOK_exacto t0 t56 = true :=
  pairOK_exacto_of_box t0 t56 (bbox t0.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_0_57 : pairOK_exacto t0 t57 = true :=
  pairOK_exacto_of_box t0 t57 (bbox t0.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_0_58 : pairOK_exacto t0 t58 = true :=
  pairOK_exacto_of_box t0 t58 (bbox t0.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_0_59 : pairOK_exacto t0 t59 = true :=
  pairOK_exacto_of_box t0 t59 (bbox t0.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_0_60 : pairOK_exacto t0 t60 = true :=
  pairOK_exacto_of_box t0 t60 (bbox t0.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_0_61 : pairOK_exacto t0 t61 = true :=
  pairOK_exacto_of_box t0 t61 (bbox t0.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_0_62 : pairOK_exacto t0 t62 = true :=
  pairOK_exacto_of_box t0 t62 (bbox t0.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_0_63 : pairOK_exacto t0 t63 = true :=
  pairOK_exacto_of_box t0 t63 (bbox t0.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_0_64 : pairOK_exacto t0 t64 = true :=
  pairOK_exacto_of_box t0 t64 (bbox t0.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_0_65 : pairOK_exacto t0 t65 = true :=
  pairOK_exacto_of_box t0 t65 (bbox t0.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_0_66 : pairOK_exacto t0 t66 = true :=
  pairOK_exacto_of_box t0 t66 (bbox t0.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_0_67 : pairOK_exacto t0 t67 = true :=
  pairOK_exacto_of_box t0 t67 (bbox t0.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_0_68 : pairOK_exacto t0 t68 = true :=
  pairOK_exacto_of_box t0 t68 (bbox t0.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_0_69 : pairOK_exacto t0 t69 = true :=
  pairOK_exacto_of_box t0 t69 (bbox t0.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_0_70 : pairOK_exacto t0 t70 = true :=
  pairOK_exacto_of_box t0 t70 (bbox t0.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_0_71 : pairOK_exacto t0 t71 = true :=
  pairOK_exacto_of_box t0 t71 (bbox t0.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_0_72 : pairOK_exacto t0 t72 = true :=
  pairOK_exacto_of_box t0 t72 (bbox t0.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_0_73 : pairOK_exacto t0 t73 = true :=
  pairOK_exacto_of_box t0 t73 (bbox t0.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_0_74 : pairOK_exacto t0 t74 = true :=
  pairOK_exacto_of_box t0 t74 (bbox t0.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_0_75 : pairOK_exacto t0 t75 = true :=
  pairOK_exacto_of_box t0 t75 (bbox t0.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_0_76 : pairOK_exacto t0 t76 = true :=
  pairOK_exacto_of_box t0 t76 (bbox t0.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_1_0 : pairOK_exacto t1 t0 = true :=
  pairOK_exacto_of_box t1 t0 (bbox t1.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_1_2 : pairOK_exacto t1 t2 = true :=
  pairOK_exacto_of_edges t1 t2 (bbox t1.verts) (bbox t2.verts) rfl rfl (by
    rw [par_1_2]
    simp [colf_1_2])
theorem exacto_1_3 : pairOK_exacto t1 t3 = true :=
  pairOK_exacto_of_edges t1 t3 (bbox t1.verts) (bbox t3.verts) rfl rfl (by
    rw [par_1_3]
    simp [colf_1_3])
theorem exacto_1_4 : pairOK_exacto t1 t4 = true :=
  pairOK_exacto_of_edges t1 t4 (bbox t1.verts) (bbox t4.verts) rfl rfl (by
    rw [par_1_4]
    simp [colf_1_4])
theorem exacto_1_5 : pairOK_exacto t1 t5 = true :=
  pairOK_exacto_of_edges t1 t5 (bbox t1.verts) (bbox t5.verts) rfl rfl (by
    rw [par_1_5]
    simp [colf_1_5])
theorem exacto_1_6 : pairOK_exacto t1 t6 = true :=
  pairOK_exacto_of_box t1 t6 (bbox t1.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_1_7 : pairOK_exacto t1 t7 = true :=
  pairOK_exacto_of_box t1 t7 (bbox t1.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_1_8 : pairOK_exacto t1 t8 = true :=
  pairOK_exacto_of_box t1 t8 (bbox t1.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_1_9 : pairOK_exacto t1 t9 = true :=
  pairOK_exacto_of_box t1 t9 (bbox t1.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_1_10 : pairOK_exacto t1 t10 = true :=
  pairOK_exacto_of_box t1 t10 (bbox t1.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_1_11 : pairOK_exacto t1 t11 = true :=
  pairOK_exacto_of_box t1 t11 (bbox t1.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_1_12 : pairOK_exacto t1 t12 = true :=
  pairOK_exacto_of_box t1 t12 (bbox t1.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_1_13 : pairOK_exacto t1 t13 = true :=
  pairOK_exacto_of_box t1 t13 (bbox t1.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_1_14 : pairOK_exacto t1 t14 = true :=
  pairOK_exacto_of_box t1 t14 (bbox t1.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_1_15 : pairOK_exacto t1 t15 = true :=
  pairOK_exacto_of_box t1 t15 (bbox t1.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_1_16 : pairOK_exacto t1 t16 = true :=
  pairOK_exacto_of_box t1 t16 (bbox t1.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_1_17 : pairOK_exacto t1 t17 = true :=
  pairOK_exacto_of_box t1 t17 (bbox t1.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_1_18 : pairOK_exacto t1 t18 = true :=
  pairOK_exacto_of_box t1 t18 (bbox t1.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_1_19 : pairOK_exacto t1 t19 = true :=
  pairOK_exacto_of_box t1 t19 (bbox t1.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_1_20 : pairOK_exacto t1 t20 = true :=
  pairOK_exacto_of_box t1 t20 (bbox t1.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_1_21 : pairOK_exacto t1 t21 = true :=
  pairOK_exacto_of_box t1 t21 (bbox t1.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_1_22 : pairOK_exacto t1 t22 = true :=
  pairOK_exacto_of_box t1 t22 (bbox t1.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_1_23 : pairOK_exacto t1 t23 = true :=
  pairOK_exacto_of_box t1 t23 (bbox t1.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_1_24 : pairOK_exacto t1 t24 = true :=
  pairOK_exacto_of_edges t1 t24 (bbox t1.verts) (bbox t24.verts) rfl rfl (by
    rw [par_1_24]
    simp [colf_1_24])
theorem exacto_1_25 : pairOK_exacto t1 t25 = true :=
  pairOK_exacto_of_box t1 t25 (bbox t1.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_1_26 : pairOK_exacto t1 t26 = true :=
  pairOK_exacto_of_box t1 t26 (bbox t1.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_1_27 : pairOK_exacto t1 t27 = true :=
  pairOK_exacto_of_box t1 t27 (bbox t1.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_1_28 : pairOK_exacto t1 t28 = true :=
  pairOK_exacto_of_box t1 t28 (bbox t1.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_1_29 : pairOK_exacto t1 t29 = true :=
  pairOK_exacto_of_box t1 t29 (bbox t1.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_1_30 : pairOK_exacto t1 t30 = true :=
  pairOK_exacto_of_box t1 t30 (bbox t1.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_1_31 : pairOK_exacto t1 t31 = true :=
  pairOK_exacto_of_box t1 t31 (bbox t1.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_1_32 : pairOK_exacto t1 t32 = true :=
  pairOK_exacto_of_box t1 t32 (bbox t1.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_1_33 : pairOK_exacto t1 t33 = true :=
  pairOK_exacto_of_box t1 t33 (bbox t1.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_1_34 : pairOK_exacto t1 t34 = true :=
  pairOK_exacto_of_box t1 t34 (bbox t1.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_1_35 : pairOK_exacto t1 t35 = true :=
  pairOK_exacto_of_box t1 t35 (bbox t1.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_1_36 : pairOK_exacto t1 t36 = true :=
  pairOK_exacto_of_box t1 t36 (bbox t1.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_1_37 : pairOK_exacto t1 t37 = true :=
  pairOK_exacto_of_box t1 t37 (bbox t1.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_1_38 : pairOK_exacto t1 t38 = true :=
  pairOK_exacto_of_box t1 t38 (bbox t1.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_1_39 : pairOK_exacto t1 t39 = true :=
  pairOK_exacto_of_box t1 t39 (bbox t1.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_1_40 : pairOK_exacto t1 t40 = true :=
  pairOK_exacto_of_box t1 t40 (bbox t1.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_1_41 : pairOK_exacto t1 t41 = true :=
  pairOK_exacto_of_box t1 t41 (bbox t1.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_1_42 : pairOK_exacto t1 t42 = true :=
  pairOK_exacto_of_box t1 t42 (bbox t1.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_1_43 : pairOK_exacto t1 t43 = true :=
  pairOK_exacto_of_box t1 t43 (bbox t1.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_1_44 : pairOK_exacto t1 t44 = true :=
  pairOK_exacto_of_box t1 t44 (bbox t1.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_1_45 : pairOK_exacto t1 t45 = true :=
  pairOK_exacto_of_box t1 t45 (bbox t1.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_1_46 : pairOK_exacto t1 t46 = true :=
  pairOK_exacto_of_box t1 t46 (bbox t1.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_1_47 : pairOK_exacto t1 t47 = true :=
  pairOK_exacto_of_box t1 t47 (bbox t1.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_1_48 : pairOK_exacto t1 t48 = true :=
  pairOK_exacto_of_box t1 t48 (bbox t1.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_1_49 : pairOK_exacto t1 t49 = true :=
  pairOK_exacto_of_box t1 t49 (bbox t1.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_1_50 : pairOK_exacto t1 t50 = true :=
  pairOK_exacto_of_box t1 t50 (bbox t1.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_1_51 : pairOK_exacto t1 t51 = true :=
  pairOK_exacto_of_box t1 t51 (bbox t1.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_1_52 : pairOK_exacto t1 t52 = true :=
  pairOK_exacto_of_box t1 t52 (bbox t1.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_1_53 : pairOK_exacto t1 t53 = true :=
  pairOK_exacto_of_box t1 t53 (bbox t1.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_1_54 : pairOK_exacto t1 t54 = true :=
  pairOK_exacto_of_box t1 t54 (bbox t1.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_1_55 : pairOK_exacto t1 t55 = true :=
  pairOK_exacto_of_box t1 t55 (bbox t1.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_1_56 : pairOK_exacto t1 t56 = true :=
  pairOK_exacto_of_box t1 t56 (bbox t1.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_1_57 : pairOK_exacto t1 t57 = true :=
  pairOK_exacto_of_box t1 t57 (bbox t1.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_1_58 : pairOK_exacto t1 t58 = true :=
  pairOK_exacto_of_box t1 t58 (bbox t1.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_1_59 : pairOK_exacto t1 t59 = true :=
  pairOK_exacto_of_box t1 t59 (bbox t1.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_1_60 : pairOK_exacto t1 t60 = true :=
  pairOK_exacto_of_box t1 t60 (bbox t1.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_1_61 : pairOK_exacto t1 t61 = true :=
  pairOK_exacto_of_box t1 t61 (bbox t1.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_1_62 : pairOK_exacto t1 t62 = true :=
  pairOK_exacto_of_box t1 t62 (bbox t1.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_1_63 : pairOK_exacto t1 t63 = true :=
  pairOK_exacto_of_box t1 t63 (bbox t1.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_1_64 : pairOK_exacto t1 t64 = true :=
  pairOK_exacto_of_box t1 t64 (bbox t1.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_1_65 : pairOK_exacto t1 t65 = true :=
  pairOK_exacto_of_box t1 t65 (bbox t1.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_1_66 : pairOK_exacto t1 t66 = true :=
  pairOK_exacto_of_box t1 t66 (bbox t1.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_1_67 : pairOK_exacto t1 t67 = true :=
  pairOK_exacto_of_box t1 t67 (bbox t1.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_1_68 : pairOK_exacto t1 t68 = true :=
  pairOK_exacto_of_box t1 t68 (bbox t1.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_1_69 : pairOK_exacto t1 t69 = true :=
  pairOK_exacto_of_box t1 t69 (bbox t1.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_1_70 : pairOK_exacto t1 t70 = true :=
  pairOK_exacto_of_box t1 t70 (bbox t1.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_1_71 : pairOK_exacto t1 t71 = true :=
  pairOK_exacto_of_box t1 t71 (bbox t1.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_1_72 : pairOK_exacto t1 t72 = true :=
  pairOK_exacto_of_box t1 t72 (bbox t1.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_1_73 : pairOK_exacto t1 t73 = true :=
  pairOK_exacto_of_box t1 t73 (bbox t1.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_1_74 : pairOK_exacto t1 t74 = true :=
  pairOK_exacto_of_edges t1 t74 (bbox t1.verts) (bbox t74.verts) rfl rfl (by
    rw [par_1_74]
    simp [colf_1_74])
theorem exacto_1_75 : pairOK_exacto t1 t75 = true :=
  pairOK_exacto_of_box t1 t75 (bbox t1.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_1_76 : pairOK_exacto t1 t76 = true :=
  pairOK_exacto_of_box t1 t76 (bbox t1.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_2_0 : pairOK_exacto t2 t0 = true :=
  pairOK_exacto_of_edges t2 t0 (bbox t2.verts) (bbox t0.verts) rfl rfl (by
    rw [pairOK_comm, par_0_2]
    simp [colf_2_0])
theorem exacto_2_1 : pairOK_exacto t2 t1 = true :=
  pairOK_exacto_of_edges t2 t1 (bbox t2.verts) (bbox t1.verts) rfl rfl (by
    rw [pairOK_comm, par_1_2]
    simp [colf_2_1])
theorem exacto_2_3 : pairOK_exacto t2 t3 = true :=
  pairOK_exacto_of_edges t2 t3 (bbox t2.verts) (bbox t3.verts) rfl rfl (by
    rw [par_2_3]
    simp [colf_2_3])
theorem exacto_2_4 : pairOK_exacto t2 t4 = true :=
  pairOK_exacto_of_box t2 t4 (bbox t2.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_2_5 : pairOK_exacto t2 t5 = true :=
  pairOK_exacto_of_box t2 t5 (bbox t2.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_2_6 : pairOK_exacto t2 t6 = true :=
  pairOK_exacto_of_box t2 t6 (bbox t2.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_2_7 : pairOK_exacto t2 t7 = true :=
  pairOK_exacto_of_box t2 t7 (bbox t2.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_2_8 : pairOK_exacto t2 t8 = true :=
  pairOK_exacto_of_box t2 t8 (bbox t2.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_2_9 : pairOK_exacto t2 t9 = true :=
  pairOK_exacto_of_box t2 t9 (bbox t2.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_2_10 : pairOK_exacto t2 t10 = true :=
  pairOK_exacto_of_box t2 t10 (bbox t2.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_2_11 : pairOK_exacto t2 t11 = true :=
  pairOK_exacto_of_box t2 t11 (bbox t2.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_2_12 : pairOK_exacto t2 t12 = true :=
  pairOK_exacto_of_box t2 t12 (bbox t2.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_2_13 : pairOK_exacto t2 t13 = true :=
  pairOK_exacto_of_box t2 t13 (bbox t2.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_2_14 : pairOK_exacto t2 t14 = true :=
  pairOK_exacto_of_box t2 t14 (bbox t2.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_2_15 : pairOK_exacto t2 t15 = true :=
  pairOK_exacto_of_box t2 t15 (bbox t2.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_2_16 : pairOK_exacto t2 t16 = true :=
  pairOK_exacto_of_box t2 t16 (bbox t2.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_2_17 : pairOK_exacto t2 t17 = true :=
  pairOK_exacto_of_box t2 t17 (bbox t2.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_2_18 : pairOK_exacto t2 t18 = true :=
  pairOK_exacto_of_box t2 t18 (bbox t2.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_2_19 : pairOK_exacto t2 t19 = true :=
  pairOK_exacto_of_edges t2 t19 (bbox t2.verts) (bbox t19.verts) rfl rfl (by
    rw [par_2_19]
    simp [colf_2_19])
theorem exacto_2_20 : pairOK_exacto t2 t20 = true :=
  pairOK_exacto_of_box t2 t20 (bbox t2.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_2_21 : pairOK_exacto t2 t21 = true :=
  pairOK_exacto_of_box t2 t21 (bbox t2.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_2_22 : pairOK_exacto t2 t22 = true :=
  pairOK_exacto_of_box t2 t22 (bbox t2.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_2_23 : pairOK_exacto t2 t23 = true :=
  pairOK_exacto_of_box t2 t23 (bbox t2.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_2_24 : pairOK_exacto t2 t24 = true :=
  pairOK_exacto_of_box t2 t24 (bbox t2.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_2_25 : pairOK_exacto t2 t25 = true :=
  pairOK_exacto_of_box t2 t25 (bbox t2.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_2_26 : pairOK_exacto t2 t26 = true :=
  pairOK_exacto_of_box t2 t26 (bbox t2.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_2_27 : pairOK_exacto t2 t27 = true :=
  pairOK_exacto_of_box t2 t27 (bbox t2.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_2_28 : pairOK_exacto t2 t28 = true :=
  pairOK_exacto_of_box t2 t28 (bbox t2.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_2_29 : pairOK_exacto t2 t29 = true :=
  pairOK_exacto_of_box t2 t29 (bbox t2.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_2_30 : pairOK_exacto t2 t30 = true :=
  pairOK_exacto_of_box t2 t30 (bbox t2.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_2_31 : pairOK_exacto t2 t31 = true :=
  pairOK_exacto_of_box t2 t31 (bbox t2.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_2_32 : pairOK_exacto t2 t32 = true :=
  pairOK_exacto_of_box t2 t32 (bbox t2.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_2_33 : pairOK_exacto t2 t33 = true :=
  pairOK_exacto_of_box t2 t33 (bbox t2.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_2_34 : pairOK_exacto t2 t34 = true :=
  pairOK_exacto_of_box t2 t34 (bbox t2.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_2_35 : pairOK_exacto t2 t35 = true :=
  pairOK_exacto_of_box t2 t35 (bbox t2.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_2_36 : pairOK_exacto t2 t36 = true :=
  pairOK_exacto_of_box t2 t36 (bbox t2.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_2_37 : pairOK_exacto t2 t37 = true :=
  pairOK_exacto_of_box t2 t37 (bbox t2.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_2_38 : pairOK_exacto t2 t38 = true :=
  pairOK_exacto_of_box t2 t38 (bbox t2.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_2_39 : pairOK_exacto t2 t39 = true :=
  pairOK_exacto_of_box t2 t39 (bbox t2.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_2_40 : pairOK_exacto t2 t40 = true :=
  pairOK_exacto_of_box t2 t40 (bbox t2.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_2_41 : pairOK_exacto t2 t41 = true :=
  pairOK_exacto_of_box t2 t41 (bbox t2.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_2_42 : pairOK_exacto t2 t42 = true :=
  pairOK_exacto_of_box t2 t42 (bbox t2.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_2_43 : pairOK_exacto t2 t43 = true :=
  pairOK_exacto_of_box t2 t43 (bbox t2.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_2_44 : pairOK_exacto t2 t44 = true :=
  pairOK_exacto_of_box t2 t44 (bbox t2.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_2_45 : pairOK_exacto t2 t45 = true :=
  pairOK_exacto_of_edges t2 t45 (bbox t2.verts) (bbox t45.verts) rfl rfl (by
    rw [par_2_45]
    simp [colf_2_45])
theorem exacto_2_46 : pairOK_exacto t2 t46 = true :=
  pairOK_exacto_of_box t2 t46 (bbox t2.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_2_47 : pairOK_exacto t2 t47 = true :=
  pairOK_exacto_of_edges t2 t47 (bbox t2.verts) (bbox t47.verts) rfl rfl (by
    rw [par_2_47]
    simp [colf_2_47])
theorem exacto_2_48 : pairOK_exacto t2 t48 = true :=
  pairOK_exacto_of_box t2 t48 (bbox t2.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_2_49 : pairOK_exacto t2 t49 = true :=
  pairOK_exacto_of_box t2 t49 (bbox t2.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_2_50 : pairOK_exacto t2 t50 = true :=
  pairOK_exacto_of_box t2 t50 (bbox t2.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_2_51 : pairOK_exacto t2 t51 = true :=
  pairOK_exacto_of_box t2 t51 (bbox t2.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_2_52 : pairOK_exacto t2 t52 = true :=
  pairOK_exacto_of_box t2 t52 (bbox t2.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_2_53 : pairOK_exacto t2 t53 = true :=
  pairOK_exacto_of_box t2 t53 (bbox t2.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_2_54 : pairOK_exacto t2 t54 = true :=
  pairOK_exacto_of_box t2 t54 (bbox t2.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_2_55 : pairOK_exacto t2 t55 = true :=
  pairOK_exacto_of_box t2 t55 (bbox t2.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_2_56 : pairOK_exacto t2 t56 = true :=
  pairOK_exacto_of_box t2 t56 (bbox t2.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_2_57 : pairOK_exacto t2 t57 = true :=
  pairOK_exacto_of_box t2 t57 (bbox t2.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_2_58 : pairOK_exacto t2 t58 = true :=
  pairOK_exacto_of_box t2 t58 (bbox t2.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_2_59 : pairOK_exacto t2 t59 = true :=
  pairOK_exacto_of_box t2 t59 (bbox t2.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_2_60 : pairOK_exacto t2 t60 = true :=
  pairOK_exacto_of_box t2 t60 (bbox t2.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_2_61 : pairOK_exacto t2 t61 = true :=
  pairOK_exacto_of_box t2 t61 (bbox t2.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_2_62 : pairOK_exacto t2 t62 = true :=
  pairOK_exacto_of_box t2 t62 (bbox t2.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_2_63 : pairOK_exacto t2 t63 = true :=
  pairOK_exacto_of_box t2 t63 (bbox t2.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_2_64 : pairOK_exacto t2 t64 = true :=
  pairOK_exacto_of_box t2 t64 (bbox t2.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_2_65 : pairOK_exacto t2 t65 = true :=
  pairOK_exacto_of_box t2 t65 (bbox t2.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_2_66 : pairOK_exacto t2 t66 = true :=
  pairOK_exacto_of_box t2 t66 (bbox t2.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_2_67 : pairOK_exacto t2 t67 = true :=
  pairOK_exacto_of_box t2 t67 (bbox t2.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_2_68 : pairOK_exacto t2 t68 = true :=
  pairOK_exacto_of_box t2 t68 (bbox t2.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_2_69 : pairOK_exacto t2 t69 = true :=
  pairOK_exacto_of_box t2 t69 (bbox t2.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_2_70 : pairOK_exacto t2 t70 = true :=
  pairOK_exacto_of_box t2 t70 (bbox t2.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_2_71 : pairOK_exacto t2 t71 = true :=
  pairOK_exacto_of_box t2 t71 (bbox t2.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_2_72 : pairOK_exacto t2 t72 = true :=
  pairOK_exacto_of_edges t2 t72 (bbox t2.verts) (bbox t72.verts) rfl rfl (by
    rw [par_2_72]
    simp [colf_2_72])
theorem exacto_2_73 : pairOK_exacto t2 t73 = true :=
  pairOK_exacto_of_box t2 t73 (bbox t2.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_2_74 : pairOK_exacto t2 t74 = true :=
  pairOK_exacto_of_edges t2 t74 (bbox t2.verts) (bbox t74.verts) rfl rfl (by
    rw [par_2_74]
    simp [colf_2_74])
theorem exacto_2_75 : pairOK_exacto t2 t75 = true :=
  pairOK_exacto_of_box t2 t75 (bbox t2.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_2_76 : pairOK_exacto t2 t76 = true :=
  pairOK_exacto_of_box t2 t76 (bbox t2.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_3_0 : pairOK_exacto t3 t0 = true :=
  pairOK_exacto_of_edges t3 t0 (bbox t3.verts) (bbox t0.verts) rfl rfl (by
    rw [pairOK_comm, par_0_3]
    simp [colf_3_0])
theorem exacto_3_1 : pairOK_exacto t3 t1 = true :=
  pairOK_exacto_of_edges t3 t1 (bbox t3.verts) (bbox t1.verts) rfl rfl (by
    rw [pairOK_comm, par_1_3]
    simp [colf_3_1])
theorem exacto_3_2 : pairOK_exacto t3 t2 = true :=
  pairOK_exacto_of_edges t3 t2 (bbox t3.verts) (bbox t2.verts) rfl rfl (by
    rw [pairOK_comm, par_2_3]
    simp [colf_3_2])
theorem exacto_3_4 : pairOK_exacto t3 t4 = true :=
  pairOK_exacto_of_edges t3 t4 (bbox t3.verts) (bbox t4.verts) rfl rfl (by
    rw [par_3_4]
    simp [colf_3_4])
theorem exacto_3_5 : pairOK_exacto t3 t5 = true :=
  pairOK_exacto_of_edges t3 t5 (bbox t3.verts) (bbox t5.verts) rfl rfl (by
    rw [par_3_5]
    simp [colf_3_5])
theorem exacto_3_6 : pairOK_exacto t3 t6 = true :=
  pairOK_exacto_of_box t3 t6 (bbox t3.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_3_7 : pairOK_exacto t3 t7 = true :=
  pairOK_exacto_of_box t3 t7 (bbox t3.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_3_8 : pairOK_exacto t3 t8 = true :=
  pairOK_exacto_of_box t3 t8 (bbox t3.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_3_9 : pairOK_exacto t3 t9 = true :=
  pairOK_exacto_of_box t3 t9 (bbox t3.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_3_10 : pairOK_exacto t3 t10 = true :=
  pairOK_exacto_of_box t3 t10 (bbox t3.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_3_11 : pairOK_exacto t3 t11 = true :=
  pairOK_exacto_of_box t3 t11 (bbox t3.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_3_12 : pairOK_exacto t3 t12 = true :=
  pairOK_exacto_of_box t3 t12 (bbox t3.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_3_13 : pairOK_exacto t3 t13 = true :=
  pairOK_exacto_of_box t3 t13 (bbox t3.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_3_14 : pairOK_exacto t3 t14 = true :=
  pairOK_exacto_of_box t3 t14 (bbox t3.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_3_15 : pairOK_exacto t3 t15 = true :=
  pairOK_exacto_of_box t3 t15 (bbox t3.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_3_16 : pairOK_exacto t3 t16 = true :=
  pairOK_exacto_of_box t3 t16 (bbox t3.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_3_17 : pairOK_exacto t3 t17 = true :=
  pairOK_exacto_of_box t3 t17 (bbox t3.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_3_18 : pairOK_exacto t3 t18 = true :=
  pairOK_exacto_of_box t3 t18 (bbox t3.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_3_19 : pairOK_exacto t3 t19 = true :=
  pairOK_exacto_of_edges t3 t19 (bbox t3.verts) (bbox t19.verts) rfl rfl (by
    rw [par_3_19]
    simp [colf_3_19])
theorem exacto_3_20 : pairOK_exacto t3 t20 = true :=
  pairOK_exacto_of_box t3 t20 (bbox t3.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_3_21 : pairOK_exacto t3 t21 = true :=
  pairOK_exacto_of_box t3 t21 (bbox t3.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_3_22 : pairOK_exacto t3 t22 = true :=
  pairOK_exacto_of_box t3 t22 (bbox t3.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_3_23 : pairOK_exacto t3 t23 = true :=
  pairOK_exacto_of_box t3 t23 (bbox t3.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_3_24 : pairOK_exacto t3 t24 = true :=
  pairOK_exacto_of_box t3 t24 (bbox t3.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_3_25 : pairOK_exacto t3 t25 = true :=
  pairOK_exacto_of_box t3 t25 (bbox t3.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_3_26 : pairOK_exacto t3 t26 = true :=
  pairOK_exacto_of_box t3 t26 (bbox t3.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_3_27 : pairOK_exacto t3 t27 = true :=
  pairOK_exacto_of_box t3 t27 (bbox t3.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_3_28 : pairOK_exacto t3 t28 = true :=
  pairOK_exacto_of_box t3 t28 (bbox t3.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_3_29 : pairOK_exacto t3 t29 = true :=
  pairOK_exacto_of_box t3 t29 (bbox t3.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_3_30 : pairOK_exacto t3 t30 = true :=
  pairOK_exacto_of_box t3 t30 (bbox t3.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_3_31 : pairOK_exacto t3 t31 = true :=
  pairOK_exacto_of_box t3 t31 (bbox t3.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_3_32 : pairOK_exacto t3 t32 = true :=
  pairOK_exacto_of_box t3 t32 (bbox t3.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_3_33 : pairOK_exacto t3 t33 = true :=
  pairOK_exacto_of_box t3 t33 (bbox t3.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_3_34 : pairOK_exacto t3 t34 = true :=
  pairOK_exacto_of_box t3 t34 (bbox t3.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_3_35 : pairOK_exacto t3 t35 = true :=
  pairOK_exacto_of_box t3 t35 (bbox t3.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_3_36 : pairOK_exacto t3 t36 = true :=
  pairOK_exacto_of_box t3 t36 (bbox t3.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_3_37 : pairOK_exacto t3 t37 = true :=
  pairOK_exacto_of_box t3 t37 (bbox t3.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_3_38 : pairOK_exacto t3 t38 = true :=
  pairOK_exacto_of_box t3 t38 (bbox t3.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_3_39 : pairOK_exacto t3 t39 = true :=
  pairOK_exacto_of_box t3 t39 (bbox t3.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_3_40 : pairOK_exacto t3 t40 = true :=
  pairOK_exacto_of_box t3 t40 (bbox t3.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_3_41 : pairOK_exacto t3 t41 = true :=
  pairOK_exacto_of_box t3 t41 (bbox t3.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_3_42 : pairOK_exacto t3 t42 = true :=
  pairOK_exacto_of_box t3 t42 (bbox t3.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_3_43 : pairOK_exacto t3 t43 = true :=
  pairOK_exacto_of_box t3 t43 (bbox t3.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_3_44 : pairOK_exacto t3 t44 = true :=
  pairOK_exacto_of_box t3 t44 (bbox t3.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_3_45 : pairOK_exacto t3 t45 = true :=
  pairOK_exacto_of_box t3 t45 (bbox t3.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_3_46 : pairOK_exacto t3 t46 = true :=
  pairOK_exacto_of_box t3 t46 (bbox t3.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_3_47 : pairOK_exacto t3 t47 = true :=
  pairOK_exacto_of_box t3 t47 (bbox t3.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_3_48 : pairOK_exacto t3 t48 = true :=
  pairOK_exacto_of_box t3 t48 (bbox t3.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_3_49 : pairOK_exacto t3 t49 = true :=
  pairOK_exacto_of_box t3 t49 (bbox t3.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_3_50 : pairOK_exacto t3 t50 = true :=
  pairOK_exacto_of_box t3 t50 (bbox t3.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_3_51 : pairOK_exacto t3 t51 = true :=
  pairOK_exacto_of_box t3 t51 (bbox t3.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_3_52 : pairOK_exacto t3 t52 = true :=
  pairOK_exacto_of_box t3 t52 (bbox t3.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_3_53 : pairOK_exacto t3 t53 = true :=
  pairOK_exacto_of_box t3 t53 (bbox t3.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_3_54 : pairOK_exacto t3 t54 = true :=
  pairOK_exacto_of_box t3 t54 (bbox t3.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_3_55 : pairOK_exacto t3 t55 = true :=
  pairOK_exacto_of_box t3 t55 (bbox t3.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_3_56 : pairOK_exacto t3 t56 = true :=
  pairOK_exacto_of_box t3 t56 (bbox t3.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_3_57 : pairOK_exacto t3 t57 = true :=
  pairOK_exacto_of_box t3 t57 (bbox t3.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_3_58 : pairOK_exacto t3 t58 = true :=
  pairOK_exacto_of_box t3 t58 (bbox t3.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_3_59 : pairOK_exacto t3 t59 = true :=
  pairOK_exacto_of_box t3 t59 (bbox t3.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_3_60 : pairOK_exacto t3 t60 = true :=
  pairOK_exacto_of_box t3 t60 (bbox t3.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_3_61 : pairOK_exacto t3 t61 = true :=
  pairOK_exacto_of_box t3 t61 (bbox t3.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_3_62 : pairOK_exacto t3 t62 = true :=
  pairOK_exacto_of_box t3 t62 (bbox t3.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_3_63 : pairOK_exacto t3 t63 = true :=
  pairOK_exacto_of_box t3 t63 (bbox t3.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_3_64 : pairOK_exacto t3 t64 = true :=
  pairOK_exacto_of_box t3 t64 (bbox t3.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_3_65 : pairOK_exacto t3 t65 = true :=
  pairOK_exacto_of_box t3 t65 (bbox t3.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_3_66 : pairOK_exacto t3 t66 = true :=
  pairOK_exacto_of_box t3 t66 (bbox t3.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_3_67 : pairOK_exacto t3 t67 = true :=
  pairOK_exacto_of_box t3 t67 (bbox t3.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_3_68 : pairOK_exacto t3 t68 = true :=
  pairOK_exacto_of_box t3 t68 (bbox t3.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_3_69 : pairOK_exacto t3 t69 = true :=
  pairOK_exacto_of_box t3 t69 (bbox t3.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_3_70 : pairOK_exacto t3 t70 = true :=
  pairOK_exacto_of_box t3 t70 (bbox t3.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_3_71 : pairOK_exacto t3 t71 = true :=
  pairOK_exacto_of_box t3 t71 (bbox t3.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_3_72 : pairOK_exacto t3 t72 = true :=
  pairOK_exacto_of_box t3 t72 (bbox t3.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_3_73 : pairOK_exacto t3 t73 = true :=
  pairOK_exacto_of_box t3 t73 (bbox t3.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_3_74 : pairOK_exacto t3 t74 = true :=
  pairOK_exacto_of_edges t3 t74 (bbox t3.verts) (bbox t74.verts) rfl rfl (by
    rw [par_3_74]
    simp [colf_3_74])
theorem exacto_3_75 : pairOK_exacto t3 t75 = true :=
  pairOK_exacto_of_box t3 t75 (bbox t3.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_3_76 : pairOK_exacto t3 t76 = true :=
  pairOK_exacto_of_box t3 t76 (bbox t3.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_4_0 : pairOK_exacto t4 t0 = true :=
  pairOK_exacto_of_edges t4 t0 (bbox t4.verts) (bbox t0.verts) rfl rfl (by
    rw [pairOK_comm, par_0_4]
    simp [colf_4_0])
theorem exacto_4_1 : pairOK_exacto t4 t1 = true :=
  pairOK_exacto_of_edges t4 t1 (bbox t4.verts) (bbox t1.verts) rfl rfl (by
    rw [pairOK_comm, par_1_4]
    simp [colf_4_1])
theorem exacto_4_2 : pairOK_exacto t4 t2 = true :=
  pairOK_exacto_of_box t4 t2 (bbox t4.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_4_3 : pairOK_exacto t4 t3 = true :=
  pairOK_exacto_of_edges t4 t3 (bbox t4.verts) (bbox t3.verts) rfl rfl (by
    rw [pairOK_comm, par_3_4]
    simp [colf_4_3])
theorem exacto_4_5 : pairOK_exacto t4 t5 = true :=
  pairOK_exacto_of_edges t4 t5 (bbox t4.verts) (bbox t5.verts) rfl rfl (by
    rw [par_4_5]
    simp [colf_4_5])
theorem exacto_4_6 : pairOK_exacto t4 t6 = true :=
  pairOK_exacto_of_box t4 t6 (bbox t4.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_4_7 : pairOK_exacto t4 t7 = true :=
  pairOK_exacto_of_edges t4 t7 (bbox t4.verts) (bbox t7.verts) rfl rfl (by
    rw [par_4_7]
    simp [colf_4_7])
theorem exacto_4_8 : pairOK_exacto t4 t8 = true :=
  pairOK_exacto_of_edges t4 t8 (bbox t4.verts) (bbox t8.verts) rfl rfl (by
    rw [par_4_8]
    simp [colf_4_8])
theorem exacto_4_9 : pairOK_exacto t4 t9 = true :=
  pairOK_exacto_of_box t4 t9 (bbox t4.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_4_10 : pairOK_exacto t4 t10 = true :=
  pairOK_exacto_of_box t4 t10 (bbox t4.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_4_11 : pairOK_exacto t4 t11 = true :=
  pairOK_exacto_of_box t4 t11 (bbox t4.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_4_12 : pairOK_exacto t4 t12 = true :=
  pairOK_exacto_of_box t4 t12 (bbox t4.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_4_13 : pairOK_exacto t4 t13 = true :=
  pairOK_exacto_of_box t4 t13 (bbox t4.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_4_14 : pairOK_exacto t4 t14 = true :=
  pairOK_exacto_of_box t4 t14 (bbox t4.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_4_15 : pairOK_exacto t4 t15 = true :=
  pairOK_exacto_of_box t4 t15 (bbox t4.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_4_16 : pairOK_exacto t4 t16 = true :=
  pairOK_exacto_of_box t4 t16 (bbox t4.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_4_17 : pairOK_exacto t4 t17 = true :=
  pairOK_exacto_of_box t4 t17 (bbox t4.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_4_18 : pairOK_exacto t4 t18 = true :=
  pairOK_exacto_of_box t4 t18 (bbox t4.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_4_19 : pairOK_exacto t4 t19 = true :=
  pairOK_exacto_of_box t4 t19 (bbox t4.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_4_20 : pairOK_exacto t4 t20 = true :=
  pairOK_exacto_of_box t4 t20 (bbox t4.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_4_21 : pairOK_exacto t4 t21 = true :=
  pairOK_exacto_of_box t4 t21 (bbox t4.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_4_22 : pairOK_exacto t4 t22 = true :=
  pairOK_exacto_of_box t4 t22 (bbox t4.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_4_23 : pairOK_exacto t4 t23 = true :=
  pairOK_exacto_of_edges t4 t23 (bbox t4.verts) (bbox t23.verts) rfl rfl (by
    rw [par_4_23]
    simp [colf_4_23])
theorem exacto_4_24 : pairOK_exacto t4 t24 = true :=
  pairOK_exacto_of_edges t4 t24 (bbox t4.verts) (bbox t24.verts) rfl rfl (by
    rw [par_4_24]
    simp [colf_4_24])
theorem exacto_4_25 : pairOK_exacto t4 t25 = true :=
  pairOK_exacto_of_box t4 t25 (bbox t4.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_4_26 : pairOK_exacto t4 t26 = true :=
  pairOK_exacto_of_box t4 t26 (bbox t4.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_4_27 : pairOK_exacto t4 t27 = true :=
  pairOK_exacto_of_box t4 t27 (bbox t4.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_4_28 : pairOK_exacto t4 t28 = true :=
  pairOK_exacto_of_box t4 t28 (bbox t4.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_4_29 : pairOK_exacto t4 t29 = true :=
  pairOK_exacto_of_box t4 t29 (bbox t4.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_4_30 : pairOK_exacto t4 t30 = true :=
  pairOK_exacto_of_box t4 t30 (bbox t4.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_4_31 : pairOK_exacto t4 t31 = true :=
  pairOK_exacto_of_box t4 t31 (bbox t4.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_4_32 : pairOK_exacto t4 t32 = true :=
  pairOK_exacto_of_box t4 t32 (bbox t4.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_4_33 : pairOK_exacto t4 t33 = true :=
  pairOK_exacto_of_box t4 t33 (bbox t4.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_4_34 : pairOK_exacto t4 t34 = true :=
  pairOK_exacto_of_box t4 t34 (bbox t4.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_4_35 : pairOK_exacto t4 t35 = true :=
  pairOK_exacto_of_box t4 t35 (bbox t4.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_4_36 : pairOK_exacto t4 t36 = true :=
  pairOK_exacto_of_box t4 t36 (bbox t4.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_4_37 : pairOK_exacto t4 t37 = true :=
  pairOK_exacto_of_box t4 t37 (bbox t4.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_4_38 : pairOK_exacto t4 t38 = true :=
  pairOK_exacto_of_box t4 t38 (bbox t4.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_4_39 : pairOK_exacto t4 t39 = true :=
  pairOK_exacto_of_box t4 t39 (bbox t4.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_4_40 : pairOK_exacto t4 t40 = true :=
  pairOK_exacto_of_box t4 t40 (bbox t4.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_4_41 : pairOK_exacto t4 t41 = true :=
  pairOK_exacto_of_box t4 t41 (bbox t4.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_4_42 : pairOK_exacto t4 t42 = true :=
  pairOK_exacto_of_box t4 t42 (bbox t4.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_4_43 : pairOK_exacto t4 t43 = true :=
  pairOK_exacto_of_box t4 t43 (bbox t4.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_4_44 : pairOK_exacto t4 t44 = true :=
  pairOK_exacto_of_box t4 t44 (bbox t4.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_4_45 : pairOK_exacto t4 t45 = true :=
  pairOK_exacto_of_box t4 t45 (bbox t4.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_4_46 : pairOK_exacto t4 t46 = true :=
  pairOK_exacto_of_box t4 t46 (bbox t4.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_4_47 : pairOK_exacto t4 t47 = true :=
  pairOK_exacto_of_box t4 t47 (bbox t4.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_4_48 : pairOK_exacto t4 t48 = true :=
  pairOK_exacto_of_box t4 t48 (bbox t4.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_4_49 : pairOK_exacto t4 t49 = true :=
  pairOK_exacto_of_box t4 t49 (bbox t4.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_4_50 : pairOK_exacto t4 t50 = true :=
  pairOK_exacto_of_box t4 t50 (bbox t4.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_4_51 : pairOK_exacto t4 t51 = true :=
  pairOK_exacto_of_box t4 t51 (bbox t4.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_4_52 : pairOK_exacto t4 t52 = true :=
  pairOK_exacto_of_box t4 t52 (bbox t4.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_4_53 : pairOK_exacto t4 t53 = true :=
  pairOK_exacto_of_box t4 t53 (bbox t4.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_4_54 : pairOK_exacto t4 t54 = true :=
  pairOK_exacto_of_box t4 t54 (bbox t4.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_4_55 : pairOK_exacto t4 t55 = true :=
  pairOK_exacto_of_box t4 t55 (bbox t4.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_4_56 : pairOK_exacto t4 t56 = true :=
  pairOK_exacto_of_box t4 t56 (bbox t4.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_4_57 : pairOK_exacto t4 t57 = true :=
  pairOK_exacto_of_box t4 t57 (bbox t4.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_4_58 : pairOK_exacto t4 t58 = true :=
  pairOK_exacto_of_box t4 t58 (bbox t4.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_4_59 : pairOK_exacto t4 t59 = true :=
  pairOK_exacto_of_box t4 t59 (bbox t4.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_4_60 : pairOK_exacto t4 t60 = true :=
  pairOK_exacto_of_box t4 t60 (bbox t4.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_4_61 : pairOK_exacto t4 t61 = true :=
  pairOK_exacto_of_box t4 t61 (bbox t4.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_4_62 : pairOK_exacto t4 t62 = true :=
  pairOK_exacto_of_box t4 t62 (bbox t4.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_4_63 : pairOK_exacto t4 t63 = true :=
  pairOK_exacto_of_box t4 t63 (bbox t4.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_4_64 : pairOK_exacto t4 t64 = true :=
  pairOK_exacto_of_box t4 t64 (bbox t4.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_4_65 : pairOK_exacto t4 t65 = true :=
  pairOK_exacto_of_box t4 t65 (bbox t4.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_4_66 : pairOK_exacto t4 t66 = true :=
  pairOK_exacto_of_box t4 t66 (bbox t4.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_4_67 : pairOK_exacto t4 t67 = true :=
  pairOK_exacto_of_box t4 t67 (bbox t4.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_4_68 : pairOK_exacto t4 t68 = true :=
  pairOK_exacto_of_box t4 t68 (bbox t4.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_4_69 : pairOK_exacto t4 t69 = true :=
  pairOK_exacto_of_box t4 t69 (bbox t4.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_4_70 : pairOK_exacto t4 t70 = true :=
  pairOK_exacto_of_box t4 t70 (bbox t4.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_4_71 : pairOK_exacto t4 t71 = true :=
  pairOK_exacto_of_box t4 t71 (bbox t4.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_4_72 : pairOK_exacto t4 t72 = true :=
  pairOK_exacto_of_box t4 t72 (bbox t4.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_4_73 : pairOK_exacto t4 t73 = true :=
  pairOK_exacto_of_box t4 t73 (bbox t4.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_4_74 : pairOK_exacto t4 t74 = true :=
  pairOK_exacto_of_box t4 t74 (bbox t4.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_4_75 : pairOK_exacto t4 t75 = true :=
  pairOK_exacto_of_box t4 t75 (bbox t4.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_4_76 : pairOK_exacto t4 t76 = true :=
  pairOK_exacto_of_box t4 t76 (bbox t4.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_5_0 : pairOK_exacto t5 t0 = true :=
  pairOK_exacto_of_edges t5 t0 (bbox t5.verts) (bbox t0.verts) rfl rfl (by
    rw [pairOK_comm, par_0_5]
    simp [colf_5_0])
theorem exacto_5_1 : pairOK_exacto t5 t1 = true :=
  pairOK_exacto_of_edges t5 t1 (bbox t5.verts) (bbox t1.verts) rfl rfl (by
    rw [pairOK_comm, par_1_5]
    simp [colf_5_1])
theorem exacto_5_2 : pairOK_exacto t5 t2 = true :=
  pairOK_exacto_of_box t5 t2 (bbox t5.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_5_3 : pairOK_exacto t5 t3 = true :=
  pairOK_exacto_of_edges t5 t3 (bbox t5.verts) (bbox t3.verts) rfl rfl (by
    rw [pairOK_comm, par_3_5]
    simp [colf_5_3])
theorem exacto_5_4 : pairOK_exacto t5 t4 = true :=
  pairOK_exacto_of_edges t5 t4 (bbox t5.verts) (bbox t4.verts) rfl rfl (by
    rw [pairOK_comm, par_4_5]
    simp [colf_5_4])
theorem exacto_5_6 : pairOK_exacto t5 t6 = true :=
  pairOK_exacto_of_box t5 t6 (bbox t5.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_5_7 : pairOK_exacto t5 t7 = true :=
  pairOK_exacto_of_box t5 t7 (bbox t5.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_5_8 : pairOK_exacto t5 t8 = true :=
  pairOK_exacto_of_edges t5 t8 (bbox t5.verts) (bbox t8.verts) rfl rfl (by
    rw [par_5_8]
    simp [colf_5_8])
theorem exacto_5_9 : pairOK_exacto t5 t9 = true :=
  pairOK_exacto_of_edges t5 t9 (bbox t5.verts) (bbox t9.verts) rfl rfl (by
    rw [par_5_9]
    simp [colf_5_9])
theorem exacto_5_10 : pairOK_exacto t5 t10 = true :=
  pairOK_exacto_of_box t5 t10 (bbox t5.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_5_11 : pairOK_exacto t5 t11 = true :=
  pairOK_exacto_of_box t5 t11 (bbox t5.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_5_12 : pairOK_exacto t5 t12 = true :=
  pairOK_exacto_of_box t5 t12 (bbox t5.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_5_13 : pairOK_exacto t5 t13 = true :=
  pairOK_exacto_of_box t5 t13 (bbox t5.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_5_14 : pairOK_exacto t5 t14 = true :=
  pairOK_exacto_of_box t5 t14 (bbox t5.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_5_15 : pairOK_exacto t5 t15 = true :=
  pairOK_exacto_of_box t5 t15 (bbox t5.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_5_16 : pairOK_exacto t5 t16 = true :=
  pairOK_exacto_of_box t5 t16 (bbox t5.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_5_17 : pairOK_exacto t5 t17 = true :=
  pairOK_exacto_of_box t5 t17 (bbox t5.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_5_18 : pairOK_exacto t5 t18 = true :=
  pairOK_exacto_of_box t5 t18 (bbox t5.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_5_19 : pairOK_exacto t5 t19 = true :=
  pairOK_exacto_of_box t5 t19 (bbox t5.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_5_20 : pairOK_exacto t5 t20 = true :=
  pairOK_exacto_of_box t5 t20 (bbox t5.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_5_21 : pairOK_exacto t5 t21 = true :=
  pairOK_exacto_of_box t5 t21 (bbox t5.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_5_22 : pairOK_exacto t5 t22 = true :=
  pairOK_exacto_of_box t5 t22 (bbox t5.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_5_23 : pairOK_exacto t5 t23 = true :=
  pairOK_exacto_of_box t5 t23 (bbox t5.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_5_24 : pairOK_exacto t5 t24 = true :=
  pairOK_exacto_of_box t5 t24 (bbox t5.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_5_25 : pairOK_exacto t5 t25 = true :=
  pairOK_exacto_of_box t5 t25 (bbox t5.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_5_26 : pairOK_exacto t5 t26 = true :=
  pairOK_exacto_of_box t5 t26 (bbox t5.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_5_27 : pairOK_exacto t5 t27 = true :=
  pairOK_exacto_of_box t5 t27 (bbox t5.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_5_28 : pairOK_exacto t5 t28 = true :=
  pairOK_exacto_of_box t5 t28 (bbox t5.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_5_29 : pairOK_exacto t5 t29 = true :=
  pairOK_exacto_of_box t5 t29 (bbox t5.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_5_30 : pairOK_exacto t5 t30 = true :=
  pairOK_exacto_of_box t5 t30 (bbox t5.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_5_31 : pairOK_exacto t5 t31 = true :=
  pairOK_exacto_of_box t5 t31 (bbox t5.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_5_32 : pairOK_exacto t5 t32 = true :=
  pairOK_exacto_of_box t5 t32 (bbox t5.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_5_33 : pairOK_exacto t5 t33 = true :=
  pairOK_exacto_of_box t5 t33 (bbox t5.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_5_34 : pairOK_exacto t5 t34 = true :=
  pairOK_exacto_of_box t5 t34 (bbox t5.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_5_35 : pairOK_exacto t5 t35 = true :=
  pairOK_exacto_of_box t5 t35 (bbox t5.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_5_36 : pairOK_exacto t5 t36 = true :=
  pairOK_exacto_of_box t5 t36 (bbox t5.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_5_37 : pairOK_exacto t5 t37 = true :=
  pairOK_exacto_of_box t5 t37 (bbox t5.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_5_38 : pairOK_exacto t5 t38 = true :=
  pairOK_exacto_of_box t5 t38 (bbox t5.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_5_39 : pairOK_exacto t5 t39 = true :=
  pairOK_exacto_of_box t5 t39 (bbox t5.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_5_40 : pairOK_exacto t5 t40 = true :=
  pairOK_exacto_of_box t5 t40 (bbox t5.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_5_41 : pairOK_exacto t5 t41 = true :=
  pairOK_exacto_of_box t5 t41 (bbox t5.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_5_42 : pairOK_exacto t5 t42 = true :=
  pairOK_exacto_of_box t5 t42 (bbox t5.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_5_43 : pairOK_exacto t5 t43 = true :=
  pairOK_exacto_of_box t5 t43 (bbox t5.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_5_44 : pairOK_exacto t5 t44 = true :=
  pairOK_exacto_of_box t5 t44 (bbox t5.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_5_45 : pairOK_exacto t5 t45 = true :=
  pairOK_exacto_of_box t5 t45 (bbox t5.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_5_46 : pairOK_exacto t5 t46 = true :=
  pairOK_exacto_of_box t5 t46 (bbox t5.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_5_47 : pairOK_exacto t5 t47 = true :=
  pairOK_exacto_of_box t5 t47 (bbox t5.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_5_48 : pairOK_exacto t5 t48 = true :=
  pairOK_exacto_of_box t5 t48 (bbox t5.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_5_49 : pairOK_exacto t5 t49 = true :=
  pairOK_exacto_of_box t5 t49 (bbox t5.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_5_50 : pairOK_exacto t5 t50 = true :=
  pairOK_exacto_of_box t5 t50 (bbox t5.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_5_51 : pairOK_exacto t5 t51 = true :=
  pairOK_exacto_of_box t5 t51 (bbox t5.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_5_52 : pairOK_exacto t5 t52 = true :=
  pairOK_exacto_of_box t5 t52 (bbox t5.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_5_53 : pairOK_exacto t5 t53 = true :=
  pairOK_exacto_of_box t5 t53 (bbox t5.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_5_54 : pairOK_exacto t5 t54 = true :=
  pairOK_exacto_of_box t5 t54 (bbox t5.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_5_55 : pairOK_exacto t5 t55 = true :=
  pairOK_exacto_of_box t5 t55 (bbox t5.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_5_56 : pairOK_exacto t5 t56 = true :=
  pairOK_exacto_of_box t5 t56 (bbox t5.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_5_57 : pairOK_exacto t5 t57 = true :=
  pairOK_exacto_of_box t5 t57 (bbox t5.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_5_58 : pairOK_exacto t5 t58 = true :=
  pairOK_exacto_of_box t5 t58 (bbox t5.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_5_59 : pairOK_exacto t5 t59 = true :=
  pairOK_exacto_of_box t5 t59 (bbox t5.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_5_60 : pairOK_exacto t5 t60 = true :=
  pairOK_exacto_of_box t5 t60 (bbox t5.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_5_61 : pairOK_exacto t5 t61 = true :=
  pairOK_exacto_of_box t5 t61 (bbox t5.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_5_62 : pairOK_exacto t5 t62 = true :=
  pairOK_exacto_of_box t5 t62 (bbox t5.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_5_63 : pairOK_exacto t5 t63 = true :=
  pairOK_exacto_of_box t5 t63 (bbox t5.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_5_64 : pairOK_exacto t5 t64 = true :=
  pairOK_exacto_of_box t5 t64 (bbox t5.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_5_65 : pairOK_exacto t5 t65 = true :=
  pairOK_exacto_of_box t5 t65 (bbox t5.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_5_66 : pairOK_exacto t5 t66 = true :=
  pairOK_exacto_of_box t5 t66 (bbox t5.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_5_67 : pairOK_exacto t5 t67 = true :=
  pairOK_exacto_of_box t5 t67 (bbox t5.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_5_68 : pairOK_exacto t5 t68 = true :=
  pairOK_exacto_of_box t5 t68 (bbox t5.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_5_69 : pairOK_exacto t5 t69 = true :=
  pairOK_exacto_of_box t5 t69 (bbox t5.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_5_70 : pairOK_exacto t5 t70 = true :=
  pairOK_exacto_of_box t5 t70 (bbox t5.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_5_71 : pairOK_exacto t5 t71 = true :=
  pairOK_exacto_of_box t5 t71 (bbox t5.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_5_72 : pairOK_exacto t5 t72 = true :=
  pairOK_exacto_of_box t5 t72 (bbox t5.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_5_73 : pairOK_exacto t5 t73 = true :=
  pairOK_exacto_of_box t5 t73 (bbox t5.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_5_74 : pairOK_exacto t5 t74 = true :=
  pairOK_exacto_of_box t5 t74 (bbox t5.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_5_75 : pairOK_exacto t5 t75 = true :=
  pairOK_exacto_of_box t5 t75 (bbox t5.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_5_76 : pairOK_exacto t5 t76 = true :=
  pairOK_exacto_of_box t5 t76 (bbox t5.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_6_0 : pairOK_exacto t6 t0 = true :=
  pairOK_exacto_of_box t6 t0 (bbox t6.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_6_1 : pairOK_exacto t6 t1 = true :=
  pairOK_exacto_of_box t6 t1 (bbox t6.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_6_2 : pairOK_exacto t6 t2 = true :=
  pairOK_exacto_of_box t6 t2 (bbox t6.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_6_3 : pairOK_exacto t6 t3 = true :=
  pairOK_exacto_of_box t6 t3 (bbox t6.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_6_4 : pairOK_exacto t6 t4 = true :=
  pairOK_exacto_of_box t6 t4 (bbox t6.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_6_5 : pairOK_exacto t6 t5 = true :=
  pairOK_exacto_of_box t6 t5 (bbox t6.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_6_7 : pairOK_exacto t6 t7 = true :=
  pairOK_exacto_of_edges t6 t7 (bbox t6.verts) (bbox t7.verts) rfl rfl (by
    rw [par_6_7]
    simp [colf_6_7])
theorem exacto_6_8 : pairOK_exacto t6 t8 = true :=
  pairOK_exacto_of_edges t6 t8 (bbox t6.verts) (bbox t8.verts) rfl rfl (by
    rw [par_6_8]
    simp [colf_6_8])
theorem exacto_6_9 : pairOK_exacto t6 t9 = true :=
  pairOK_exacto_of_edges t6 t9 (bbox t6.verts) (bbox t9.verts) rfl rfl (by
    rw [par_6_9]
    simp [colf_6_9])
theorem exacto_6_10 : pairOK_exacto t6 t10 = true :=
  pairOK_exacto_of_box t6 t10 (bbox t6.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_6_11 : pairOK_exacto t6 t11 = true :=
  pairOK_exacto_of_edges t6 t11 (bbox t6.verts) (bbox t11.verts) rfl rfl (by
    rw [par_6_11]
    simp [colf_6_11])
theorem exacto_6_12 : pairOK_exacto t6 t12 = true :=
  pairOK_exacto_of_box t6 t12 (bbox t6.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_6_13 : pairOK_exacto t6 t13 = true :=
  pairOK_exacto_of_box t6 t13 (bbox t6.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_6_14 : pairOK_exacto t6 t14 = true :=
  pairOK_exacto_of_box t6 t14 (bbox t6.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_6_15 : pairOK_exacto t6 t15 = true :=
  pairOK_exacto_of_box t6 t15 (bbox t6.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_6_16 : pairOK_exacto t6 t16 = true :=
  pairOK_exacto_of_box t6 t16 (bbox t6.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_6_17 : pairOK_exacto t6 t17 = true :=
  pairOK_exacto_of_box t6 t17 (bbox t6.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_6_18 : pairOK_exacto t6 t18 = true :=
  pairOK_exacto_of_box t6 t18 (bbox t6.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_6_19 : pairOK_exacto t6 t19 = true :=
  pairOK_exacto_of_box t6 t19 (bbox t6.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_6_20 : pairOK_exacto t6 t20 = true :=
  pairOK_exacto_of_edges t6 t20 (bbox t6.verts) (bbox t20.verts) rfl rfl (by
    rw [par_6_20]
    simp [colf_6_20])
theorem exacto_6_21 : pairOK_exacto t6 t21 = true :=
  pairOK_exacto_of_edges t6 t21 (bbox t6.verts) (bbox t21.verts) rfl rfl (by
    rw [par_6_21]
    simp [colf_6_21])
theorem exacto_6_22 : pairOK_exacto t6 t22 = true :=
  pairOK_exacto_of_box t6 t22 (bbox t6.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_6_23 : pairOK_exacto t6 t23 = true :=
  pairOK_exacto_of_box t6 t23 (bbox t6.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_6_24 : pairOK_exacto t6 t24 = true :=
  pairOK_exacto_of_box t6 t24 (bbox t6.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_6_25 : pairOK_exacto t6 t25 = true :=
  pairOK_exacto_of_box t6 t25 (bbox t6.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_6_26 : pairOK_exacto t6 t26 = true :=
  pairOK_exacto_of_box t6 t26 (bbox t6.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_6_27 : pairOK_exacto t6 t27 = true :=
  pairOK_exacto_of_box t6 t27 (bbox t6.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_6_28 : pairOK_exacto t6 t28 = true :=
  pairOK_exacto_of_box t6 t28 (bbox t6.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_6_29 : pairOK_exacto t6 t29 = true :=
  pairOK_exacto_of_box t6 t29 (bbox t6.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_6_30 : pairOK_exacto t6 t30 = true :=
  pairOK_exacto_of_box t6 t30 (bbox t6.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_6_31 : pairOK_exacto t6 t31 = true :=
  pairOK_exacto_of_box t6 t31 (bbox t6.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_6_32 : pairOK_exacto t6 t32 = true :=
  pairOK_exacto_of_box t6 t32 (bbox t6.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_6_33 : pairOK_exacto t6 t33 = true :=
  pairOK_exacto_of_box t6 t33 (bbox t6.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_6_34 : pairOK_exacto t6 t34 = true :=
  pairOK_exacto_of_box t6 t34 (bbox t6.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_6_35 : pairOK_exacto t6 t35 = true :=
  pairOK_exacto_of_box t6 t35 (bbox t6.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_6_36 : pairOK_exacto t6 t36 = true :=
  pairOK_exacto_of_box t6 t36 (bbox t6.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_6_37 : pairOK_exacto t6 t37 = true :=
  pairOK_exacto_of_box t6 t37 (bbox t6.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_6_38 : pairOK_exacto t6 t38 = true :=
  pairOK_exacto_of_box t6 t38 (bbox t6.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_6_39 : pairOK_exacto t6 t39 = true :=
  pairOK_exacto_of_box t6 t39 (bbox t6.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_6_40 : pairOK_exacto t6 t40 = true :=
  pairOK_exacto_of_box t6 t40 (bbox t6.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_6_41 : pairOK_exacto t6 t41 = true :=
  pairOK_exacto_of_box t6 t41 (bbox t6.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_6_42 : pairOK_exacto t6 t42 = true :=
  pairOK_exacto_of_box t6 t42 (bbox t6.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_6_43 : pairOK_exacto t6 t43 = true :=
  pairOK_exacto_of_box t6 t43 (bbox t6.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_6_44 : pairOK_exacto t6 t44 = true :=
  pairOK_exacto_of_box t6 t44 (bbox t6.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_6_45 : pairOK_exacto t6 t45 = true :=
  pairOK_exacto_of_box t6 t45 (bbox t6.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_6_46 : pairOK_exacto t6 t46 = true :=
  pairOK_exacto_of_box t6 t46 (bbox t6.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_6_47 : pairOK_exacto t6 t47 = true :=
  pairOK_exacto_of_box t6 t47 (bbox t6.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_6_48 : pairOK_exacto t6 t48 = true :=
  pairOK_exacto_of_box t6 t48 (bbox t6.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_6_49 : pairOK_exacto t6 t49 = true :=
  pairOK_exacto_of_box t6 t49 (bbox t6.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_6_50 : pairOK_exacto t6 t50 = true :=
  pairOK_exacto_of_box t6 t50 (bbox t6.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_6_51 : pairOK_exacto t6 t51 = true :=
  pairOK_exacto_of_box t6 t51 (bbox t6.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_6_52 : pairOK_exacto t6 t52 = true :=
  pairOK_exacto_of_box t6 t52 (bbox t6.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_6_53 : pairOK_exacto t6 t53 = true :=
  pairOK_exacto_of_box t6 t53 (bbox t6.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_6_54 : pairOK_exacto t6 t54 = true :=
  pairOK_exacto_of_box t6 t54 (bbox t6.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_6_55 : pairOK_exacto t6 t55 = true :=
  pairOK_exacto_of_box t6 t55 (bbox t6.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_6_56 : pairOK_exacto t6 t56 = true :=
  pairOK_exacto_of_box t6 t56 (bbox t6.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_6_57 : pairOK_exacto t6 t57 = true :=
  pairOK_exacto_of_box t6 t57 (bbox t6.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_6_58 : pairOK_exacto t6 t58 = true :=
  pairOK_exacto_of_box t6 t58 (bbox t6.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_6_59 : pairOK_exacto t6 t59 = true :=
  pairOK_exacto_of_box t6 t59 (bbox t6.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_6_60 : pairOK_exacto t6 t60 = true :=
  pairOK_exacto_of_box t6 t60 (bbox t6.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_6_61 : pairOK_exacto t6 t61 = true :=
  pairOK_exacto_of_box t6 t61 (bbox t6.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_6_62 : pairOK_exacto t6 t62 = true :=
  pairOK_exacto_of_box t6 t62 (bbox t6.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_6_63 : pairOK_exacto t6 t63 = true :=
  pairOK_exacto_of_box t6 t63 (bbox t6.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_6_64 : pairOK_exacto t6 t64 = true :=
  pairOK_exacto_of_box t6 t64 (bbox t6.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_6_65 : pairOK_exacto t6 t65 = true :=
  pairOK_exacto_of_box t6 t65 (bbox t6.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_6_66 : pairOK_exacto t6 t66 = true :=
  pairOK_exacto_of_box t6 t66 (bbox t6.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_6_67 : pairOK_exacto t6 t67 = true :=
  pairOK_exacto_of_box t6 t67 (bbox t6.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_6_68 : pairOK_exacto t6 t68 = true :=
  pairOK_exacto_of_box t6 t68 (bbox t6.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_6_69 : pairOK_exacto t6 t69 = true :=
  pairOK_exacto_of_box t6 t69 (bbox t6.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_6_70 : pairOK_exacto t6 t70 = true :=
  pairOK_exacto_of_box t6 t70 (bbox t6.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_6_71 : pairOK_exacto t6 t71 = true :=
  pairOK_exacto_of_box t6 t71 (bbox t6.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_6_72 : pairOK_exacto t6 t72 = true :=
  pairOK_exacto_of_box t6 t72 (bbox t6.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_6_73 : pairOK_exacto t6 t73 = true :=
  pairOK_exacto_of_box t6 t73 (bbox t6.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_6_74 : pairOK_exacto t6 t74 = true :=
  pairOK_exacto_of_box t6 t74 (bbox t6.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_6_75 : pairOK_exacto t6 t75 = true :=
  pairOK_exacto_of_box t6 t75 (bbox t6.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_6_76 : pairOK_exacto t6 t76 = true :=
  pairOK_exacto_of_box t6 t76 (bbox t6.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_7_0 : pairOK_exacto t7 t0 = true :=
  pairOK_exacto_of_box t7 t0 (bbox t7.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_7_1 : pairOK_exacto t7 t1 = true :=
  pairOK_exacto_of_box t7 t1 (bbox t7.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_7_2 : pairOK_exacto t7 t2 = true :=
  pairOK_exacto_of_box t7 t2 (bbox t7.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_7_3 : pairOK_exacto t7 t3 = true :=
  pairOK_exacto_of_box t7 t3 (bbox t7.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_7_4 : pairOK_exacto t7 t4 = true :=
  pairOK_exacto_of_edges t7 t4 (bbox t7.verts) (bbox t4.verts) rfl rfl (by
    rw [pairOK_comm, par_4_7]
    simp [colf_7_4])
theorem exacto_7_5 : pairOK_exacto t7 t5 = true :=
  pairOK_exacto_of_box t7 t5 (bbox t7.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_7_6 : pairOK_exacto t7 t6 = true :=
  pairOK_exacto_of_edges t7 t6 (bbox t7.verts) (bbox t6.verts) rfl rfl (by
    rw [pairOK_comm, par_6_7]
    simp [colf_7_6])
theorem exacto_7_8 : pairOK_exacto t7 t8 = true :=
  pairOK_exacto_of_edges t7 t8 (bbox t7.verts) (bbox t8.verts) rfl rfl (by
    rw [par_7_8]
    simp [colf_7_8])
theorem exacto_7_9 : pairOK_exacto t7 t9 = true :=
  pairOK_exacto_of_edges t7 t9 (bbox t7.verts) (bbox t9.verts) rfl rfl (by
    rw [par_7_9]
    simp [colf_7_9])
theorem exacto_7_10 : pairOK_exacto t7 t10 = true :=
  pairOK_exacto_of_edges t7 t10 (bbox t7.verts) (bbox t10.verts) rfl rfl (by
    rw [par_7_10]
    simp [colf_7_10])
theorem exacto_7_11 : pairOK_exacto t7 t11 = true :=
  pairOK_exacto_of_edges t7 t11 (bbox t7.verts) (bbox t11.verts) rfl rfl (by
    rw [par_7_11]
    simp [colf_7_11])
theorem exacto_7_12 : pairOK_exacto t7 t12 = true :=
  pairOK_exacto_of_box t7 t12 (bbox t7.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_7_13 : pairOK_exacto t7 t13 = true :=
  pairOK_exacto_of_box t7 t13 (bbox t7.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_7_14 : pairOK_exacto t7 t14 = true :=
  pairOK_exacto_of_box t7 t14 (bbox t7.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_7_15 : pairOK_exacto t7 t15 = true :=
  pairOK_exacto_of_box t7 t15 (bbox t7.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_7_16 : pairOK_exacto t7 t16 = true :=
  pairOK_exacto_of_box t7 t16 (bbox t7.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_7_17 : pairOK_exacto t7 t17 = true :=
  pairOK_exacto_of_box t7 t17 (bbox t7.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_7_18 : pairOK_exacto t7 t18 = true :=
  pairOK_exacto_of_box t7 t18 (bbox t7.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_7_19 : pairOK_exacto t7 t19 = true :=
  pairOK_exacto_of_box t7 t19 (bbox t7.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_7_20 : pairOK_exacto t7 t20 = true :=
  pairOK_exacto_of_box t7 t20 (bbox t7.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_7_21 : pairOK_exacto t7 t21 = true :=
  pairOK_exacto_of_box t7 t21 (bbox t7.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_7_22 : pairOK_exacto t7 t22 = true :=
  pairOK_exacto_of_box t7 t22 (bbox t7.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_7_23 : pairOK_exacto t7 t23 = true :=
  pairOK_exacto_of_edges t7 t23 (bbox t7.verts) (bbox t23.verts) rfl rfl (by
    rw [par_7_23]
    simp [colf_7_23])
theorem exacto_7_24 : pairOK_exacto t7 t24 = true :=
  pairOK_exacto_of_box t7 t24 (bbox t7.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_7_25 : pairOK_exacto t7 t25 = true :=
  pairOK_exacto_of_box t7 t25 (bbox t7.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_7_26 : pairOK_exacto t7 t26 = true :=
  pairOK_exacto_of_box t7 t26 (bbox t7.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_7_27 : pairOK_exacto t7 t27 = true :=
  pairOK_exacto_of_box t7 t27 (bbox t7.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_7_28 : pairOK_exacto t7 t28 = true :=
  pairOK_exacto_of_box t7 t28 (bbox t7.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_7_29 : pairOK_exacto t7 t29 = true :=
  pairOK_exacto_of_box t7 t29 (bbox t7.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_7_30 : pairOK_exacto t7 t30 = true :=
  pairOK_exacto_of_box t7 t30 (bbox t7.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_7_31 : pairOK_exacto t7 t31 = true :=
  pairOK_exacto_of_box t7 t31 (bbox t7.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_7_32 : pairOK_exacto t7 t32 = true :=
  pairOK_exacto_of_box t7 t32 (bbox t7.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_7_33 : pairOK_exacto t7 t33 = true :=
  pairOK_exacto_of_box t7 t33 (bbox t7.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_7_34 : pairOK_exacto t7 t34 = true :=
  pairOK_exacto_of_box t7 t34 (bbox t7.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_7_35 : pairOK_exacto t7 t35 = true :=
  pairOK_exacto_of_box t7 t35 (bbox t7.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_7_36 : pairOK_exacto t7 t36 = true :=
  pairOK_exacto_of_box t7 t36 (bbox t7.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_7_37 : pairOK_exacto t7 t37 = true :=
  pairOK_exacto_of_box t7 t37 (bbox t7.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_7_38 : pairOK_exacto t7 t38 = true :=
  pairOK_exacto_of_box t7 t38 (bbox t7.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_7_39 : pairOK_exacto t7 t39 = true :=
  pairOK_exacto_of_box t7 t39 (bbox t7.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_7_40 : pairOK_exacto t7 t40 = true :=
  pairOK_exacto_of_box t7 t40 (bbox t7.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_7_41 : pairOK_exacto t7 t41 = true :=
  pairOK_exacto_of_box t7 t41 (bbox t7.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_7_42 : pairOK_exacto t7 t42 = true :=
  pairOK_exacto_of_box t7 t42 (bbox t7.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_7_43 : pairOK_exacto t7 t43 = true :=
  pairOK_exacto_of_box t7 t43 (bbox t7.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_7_44 : pairOK_exacto t7 t44 = true :=
  pairOK_exacto_of_box t7 t44 (bbox t7.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_7_45 : pairOK_exacto t7 t45 = true :=
  pairOK_exacto_of_box t7 t45 (bbox t7.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_7_46 : pairOK_exacto t7 t46 = true :=
  pairOK_exacto_of_box t7 t46 (bbox t7.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_7_47 : pairOK_exacto t7 t47 = true :=
  pairOK_exacto_of_box t7 t47 (bbox t7.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_7_48 : pairOK_exacto t7 t48 = true :=
  pairOK_exacto_of_box t7 t48 (bbox t7.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_7_49 : pairOK_exacto t7 t49 = true :=
  pairOK_exacto_of_box t7 t49 (bbox t7.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_7_50 : pairOK_exacto t7 t50 = true :=
  pairOK_exacto_of_box t7 t50 (bbox t7.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_7_51 : pairOK_exacto t7 t51 = true :=
  pairOK_exacto_of_box t7 t51 (bbox t7.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_7_52 : pairOK_exacto t7 t52 = true :=
  pairOK_exacto_of_box t7 t52 (bbox t7.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_7_53 : pairOK_exacto t7 t53 = true :=
  pairOK_exacto_of_box t7 t53 (bbox t7.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_7_54 : pairOK_exacto t7 t54 = true :=
  pairOK_exacto_of_box t7 t54 (bbox t7.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_7_55 : pairOK_exacto t7 t55 = true :=
  pairOK_exacto_of_box t7 t55 (bbox t7.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_7_56 : pairOK_exacto t7 t56 = true :=
  pairOK_exacto_of_box t7 t56 (bbox t7.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_7_57 : pairOK_exacto t7 t57 = true :=
  pairOK_exacto_of_box t7 t57 (bbox t7.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_7_58 : pairOK_exacto t7 t58 = true :=
  pairOK_exacto_of_box t7 t58 (bbox t7.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_7_59 : pairOK_exacto t7 t59 = true :=
  pairOK_exacto_of_box t7 t59 (bbox t7.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_7_60 : pairOK_exacto t7 t60 = true :=
  pairOK_exacto_of_box t7 t60 (bbox t7.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_7_61 : pairOK_exacto t7 t61 = true :=
  pairOK_exacto_of_box t7 t61 (bbox t7.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_7_62 : pairOK_exacto t7 t62 = true :=
  pairOK_exacto_of_box t7 t62 (bbox t7.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_7_63 : pairOK_exacto t7 t63 = true :=
  pairOK_exacto_of_box t7 t63 (bbox t7.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_7_64 : pairOK_exacto t7 t64 = true :=
  pairOK_exacto_of_box t7 t64 (bbox t7.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_7_65 : pairOK_exacto t7 t65 = true :=
  pairOK_exacto_of_box t7 t65 (bbox t7.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_7_66 : pairOK_exacto t7 t66 = true :=
  pairOK_exacto_of_box t7 t66 (bbox t7.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_7_67 : pairOK_exacto t7 t67 = true :=
  pairOK_exacto_of_box t7 t67 (bbox t7.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_7_68 : pairOK_exacto t7 t68 = true :=
  pairOK_exacto_of_box t7 t68 (bbox t7.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_7_69 : pairOK_exacto t7 t69 = true :=
  pairOK_exacto_of_box t7 t69 (bbox t7.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_7_70 : pairOK_exacto t7 t70 = true :=
  pairOK_exacto_of_box t7 t70 (bbox t7.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_7_71 : pairOK_exacto t7 t71 = true :=
  pairOK_exacto_of_box t7 t71 (bbox t7.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_7_72 : pairOK_exacto t7 t72 = true :=
  pairOK_exacto_of_box t7 t72 (bbox t7.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_7_73 : pairOK_exacto t7 t73 = true :=
  pairOK_exacto_of_box t7 t73 (bbox t7.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_7_74 : pairOK_exacto t7 t74 = true :=
  pairOK_exacto_of_box t7 t74 (bbox t7.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_7_75 : pairOK_exacto t7 t75 = true :=
  pairOK_exacto_of_box t7 t75 (bbox t7.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_7_76 : pairOK_exacto t7 t76 = true :=
  pairOK_exacto_of_box t7 t76 (bbox t7.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_8_0 : pairOK_exacto t8 t0 = true :=
  pairOK_exacto_of_box t8 t0 (bbox t8.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_8_1 : pairOK_exacto t8 t1 = true :=
  pairOK_exacto_of_box t8 t1 (bbox t8.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_8_2 : pairOK_exacto t8 t2 = true :=
  pairOK_exacto_of_box t8 t2 (bbox t8.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_8_3 : pairOK_exacto t8 t3 = true :=
  pairOK_exacto_of_box t8 t3 (bbox t8.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_8_4 : pairOK_exacto t8 t4 = true :=
  pairOK_exacto_of_edges t8 t4 (bbox t8.verts) (bbox t4.verts) rfl rfl (by
    rw [pairOK_comm, par_4_8]
    simp [colf_8_4])
theorem exacto_8_5 : pairOK_exacto t8 t5 = true :=
  pairOK_exacto_of_edges t8 t5 (bbox t8.verts) (bbox t5.verts) rfl rfl (by
    rw [pairOK_comm, par_5_8]
    simp [colf_8_5])
theorem exacto_8_6 : pairOK_exacto t8 t6 = true :=
  pairOK_exacto_of_edges t8 t6 (bbox t8.verts) (bbox t6.verts) rfl rfl (by
    rw [pairOK_comm, par_6_8]
    simp [colf_8_6])
theorem exacto_8_7 : pairOK_exacto t8 t7 = true :=
  pairOK_exacto_of_edges t8 t7 (bbox t8.verts) (bbox t7.verts) rfl rfl (by
    rw [pairOK_comm, par_7_8]
    simp [colf_8_7])
theorem exacto_8_9 : pairOK_exacto t8 t9 = true :=
  pairOK_exacto_of_edges t8 t9 (bbox t8.verts) (bbox t9.verts) rfl rfl (by
    rw [par_8_9]
    simp [colf_8_9])
theorem exacto_8_10 : pairOK_exacto t8 t10 = true :=
  pairOK_exacto_of_box t8 t10 (bbox t8.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_8_11 : pairOK_exacto t8 t11 = true :=
  pairOK_exacto_of_edges t8 t11 (bbox t8.verts) (bbox t11.verts) rfl rfl (by
    rw [par_8_11]
    simp [colf_8_11])
theorem exacto_8_12 : pairOK_exacto t8 t12 = true :=
  pairOK_exacto_of_box t8 t12 (bbox t8.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_8_13 : pairOK_exacto t8 t13 = true :=
  pairOK_exacto_of_box t8 t13 (bbox t8.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_8_14 : pairOK_exacto t8 t14 = true :=
  pairOK_exacto_of_box t8 t14 (bbox t8.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_8_15 : pairOK_exacto t8 t15 = true :=
  pairOK_exacto_of_box t8 t15 (bbox t8.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_8_16 : pairOK_exacto t8 t16 = true :=
  pairOK_exacto_of_box t8 t16 (bbox t8.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_8_17 : pairOK_exacto t8 t17 = true :=
  pairOK_exacto_of_box t8 t17 (bbox t8.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_8_18 : pairOK_exacto t8 t18 = true :=
  pairOK_exacto_of_box t8 t18 (bbox t8.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_8_19 : pairOK_exacto t8 t19 = true :=
  pairOK_exacto_of_box t8 t19 (bbox t8.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_8_20 : pairOK_exacto t8 t20 = true :=
  pairOK_exacto_of_box t8 t20 (bbox t8.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_8_21 : pairOK_exacto t8 t21 = true :=
  pairOK_exacto_of_edges t8 t21 (bbox t8.verts) (bbox t21.verts) rfl rfl (by
    rw [par_8_21]
    simp [colf_8_21])
theorem exacto_8_22 : pairOK_exacto t8 t22 = true :=
  pairOK_exacto_of_box t8 t22 (bbox t8.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_8_23 : pairOK_exacto t8 t23 = true :=
  pairOK_exacto_of_box t8 t23 (bbox t8.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_8_24 : pairOK_exacto t8 t24 = true :=
  pairOK_exacto_of_box t8 t24 (bbox t8.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_8_25 : pairOK_exacto t8 t25 = true :=
  pairOK_exacto_of_box t8 t25 (bbox t8.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_8_26 : pairOK_exacto t8 t26 = true :=
  pairOK_exacto_of_box t8 t26 (bbox t8.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_8_27 : pairOK_exacto t8 t27 = true :=
  pairOK_exacto_of_box t8 t27 (bbox t8.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_8_28 : pairOK_exacto t8 t28 = true :=
  pairOK_exacto_of_box t8 t28 (bbox t8.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_8_29 : pairOK_exacto t8 t29 = true :=
  pairOK_exacto_of_box t8 t29 (bbox t8.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_8_30 : pairOK_exacto t8 t30 = true :=
  pairOK_exacto_of_box t8 t30 (bbox t8.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_8_31 : pairOK_exacto t8 t31 = true :=
  pairOK_exacto_of_box t8 t31 (bbox t8.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_8_32 : pairOK_exacto t8 t32 = true :=
  pairOK_exacto_of_box t8 t32 (bbox t8.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_8_33 : pairOK_exacto t8 t33 = true :=
  pairOK_exacto_of_box t8 t33 (bbox t8.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_8_34 : pairOK_exacto t8 t34 = true :=
  pairOK_exacto_of_box t8 t34 (bbox t8.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_8_35 : pairOK_exacto t8 t35 = true :=
  pairOK_exacto_of_box t8 t35 (bbox t8.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_8_36 : pairOK_exacto t8 t36 = true :=
  pairOK_exacto_of_box t8 t36 (bbox t8.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_8_37 : pairOK_exacto t8 t37 = true :=
  pairOK_exacto_of_box t8 t37 (bbox t8.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_8_38 : pairOK_exacto t8 t38 = true :=
  pairOK_exacto_of_box t8 t38 (bbox t8.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_8_39 : pairOK_exacto t8 t39 = true :=
  pairOK_exacto_of_box t8 t39 (bbox t8.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_8_40 : pairOK_exacto t8 t40 = true :=
  pairOK_exacto_of_box t8 t40 (bbox t8.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_8_41 : pairOK_exacto t8 t41 = true :=
  pairOK_exacto_of_box t8 t41 (bbox t8.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_8_42 : pairOK_exacto t8 t42 = true :=
  pairOK_exacto_of_box t8 t42 (bbox t8.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_8_43 : pairOK_exacto t8 t43 = true :=
  pairOK_exacto_of_box t8 t43 (bbox t8.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_8_44 : pairOK_exacto t8 t44 = true :=
  pairOK_exacto_of_box t8 t44 (bbox t8.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_8_45 : pairOK_exacto t8 t45 = true :=
  pairOK_exacto_of_box t8 t45 (bbox t8.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_8_46 : pairOK_exacto t8 t46 = true :=
  pairOK_exacto_of_box t8 t46 (bbox t8.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_8_47 : pairOK_exacto t8 t47 = true :=
  pairOK_exacto_of_box t8 t47 (bbox t8.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_8_48 : pairOK_exacto t8 t48 = true :=
  pairOK_exacto_of_box t8 t48 (bbox t8.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_8_49 : pairOK_exacto t8 t49 = true :=
  pairOK_exacto_of_box t8 t49 (bbox t8.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_8_50 : pairOK_exacto t8 t50 = true :=
  pairOK_exacto_of_box t8 t50 (bbox t8.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_8_51 : pairOK_exacto t8 t51 = true :=
  pairOK_exacto_of_box t8 t51 (bbox t8.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_8_52 : pairOK_exacto t8 t52 = true :=
  pairOK_exacto_of_box t8 t52 (bbox t8.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_8_53 : pairOK_exacto t8 t53 = true :=
  pairOK_exacto_of_box t8 t53 (bbox t8.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_8_54 : pairOK_exacto t8 t54 = true :=
  pairOK_exacto_of_box t8 t54 (bbox t8.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_8_55 : pairOK_exacto t8 t55 = true :=
  pairOK_exacto_of_box t8 t55 (bbox t8.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_8_56 : pairOK_exacto t8 t56 = true :=
  pairOK_exacto_of_box t8 t56 (bbox t8.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_8_57 : pairOK_exacto t8 t57 = true :=
  pairOK_exacto_of_box t8 t57 (bbox t8.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_8_58 : pairOK_exacto t8 t58 = true :=
  pairOK_exacto_of_box t8 t58 (bbox t8.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_8_59 : pairOK_exacto t8 t59 = true :=
  pairOK_exacto_of_box t8 t59 (bbox t8.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_8_60 : pairOK_exacto t8 t60 = true :=
  pairOK_exacto_of_box t8 t60 (bbox t8.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_8_61 : pairOK_exacto t8 t61 = true :=
  pairOK_exacto_of_box t8 t61 (bbox t8.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_8_62 : pairOK_exacto t8 t62 = true :=
  pairOK_exacto_of_box t8 t62 (bbox t8.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_8_63 : pairOK_exacto t8 t63 = true :=
  pairOK_exacto_of_box t8 t63 (bbox t8.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_8_64 : pairOK_exacto t8 t64 = true :=
  pairOK_exacto_of_box t8 t64 (bbox t8.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_8_65 : pairOK_exacto t8 t65 = true :=
  pairOK_exacto_of_box t8 t65 (bbox t8.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_8_66 : pairOK_exacto t8 t66 = true :=
  pairOK_exacto_of_box t8 t66 (bbox t8.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_8_67 : pairOK_exacto t8 t67 = true :=
  pairOK_exacto_of_box t8 t67 (bbox t8.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_8_68 : pairOK_exacto t8 t68 = true :=
  pairOK_exacto_of_box t8 t68 (bbox t8.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_8_69 : pairOK_exacto t8 t69 = true :=
  pairOK_exacto_of_box t8 t69 (bbox t8.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_8_70 : pairOK_exacto t8 t70 = true :=
  pairOK_exacto_of_box t8 t70 (bbox t8.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_8_71 : pairOK_exacto t8 t71 = true :=
  pairOK_exacto_of_box t8 t71 (bbox t8.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_8_72 : pairOK_exacto t8 t72 = true :=
  pairOK_exacto_of_box t8 t72 (bbox t8.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_8_73 : pairOK_exacto t8 t73 = true :=
  pairOK_exacto_of_box t8 t73 (bbox t8.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_8_74 : pairOK_exacto t8 t74 = true :=
  pairOK_exacto_of_box t8 t74 (bbox t8.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_8_75 : pairOK_exacto t8 t75 = true :=
  pairOK_exacto_of_box t8 t75 (bbox t8.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_8_76 : pairOK_exacto t8 t76 = true :=
  pairOK_exacto_of_box t8 t76 (bbox t8.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_9_0 : pairOK_exacto t9 t0 = true :=
  pairOK_exacto_of_box t9 t0 (bbox t9.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_9_1 : pairOK_exacto t9 t1 = true :=
  pairOK_exacto_of_box t9 t1 (bbox t9.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_9_2 : pairOK_exacto t9 t2 = true :=
  pairOK_exacto_of_box t9 t2 (bbox t9.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_9_3 : pairOK_exacto t9 t3 = true :=
  pairOK_exacto_of_box t9 t3 (bbox t9.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_9_4 : pairOK_exacto t9 t4 = true :=
  pairOK_exacto_of_box t9 t4 (bbox t9.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_9_5 : pairOK_exacto t9 t5 = true :=
  pairOK_exacto_of_edges t9 t5 (bbox t9.verts) (bbox t5.verts) rfl rfl (by
    rw [pairOK_comm, par_5_9]
    simp [colf_9_5])
theorem exacto_9_6 : pairOK_exacto t9 t6 = true :=
  pairOK_exacto_of_edges t9 t6 (bbox t9.verts) (bbox t6.verts) rfl rfl (by
    rw [pairOK_comm, par_6_9]
    simp [colf_9_6])
theorem exacto_9_7 : pairOK_exacto t9 t7 = true :=
  pairOK_exacto_of_edges t9 t7 (bbox t9.verts) (bbox t7.verts) rfl rfl (by
    rw [pairOK_comm, par_7_9]
    simp [colf_9_7])
theorem exacto_9_8 : pairOK_exacto t9 t8 = true :=
  pairOK_exacto_of_edges t9 t8 (bbox t9.verts) (bbox t8.verts) rfl rfl (by
    rw [pairOK_comm, par_8_9]
    simp [colf_9_8])
theorem exacto_9_10 : pairOK_exacto t9 t10 = true :=
  pairOK_exacto_of_edges t9 t10 (bbox t9.verts) (bbox t10.verts) rfl rfl (by
    rw [par_9_10]
    simp [colf_9_10])
theorem exacto_9_11 : pairOK_exacto t9 t11 = true :=
  pairOK_exacto_of_edges t9 t11 (bbox t9.verts) (bbox t11.verts) rfl rfl (by
    rw [par_9_11]
    simp [colf_9_11])
theorem exacto_9_12 : pairOK_exacto t9 t12 = true :=
  pairOK_exacto_of_box t9 t12 (bbox t9.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_9_13 : pairOK_exacto t9 t13 = true :=
  pairOK_exacto_of_box t9 t13 (bbox t9.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_9_14 : pairOK_exacto t9 t14 = true :=
  pairOK_exacto_of_box t9 t14 (bbox t9.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_9_15 : pairOK_exacto t9 t15 = true :=
  pairOK_exacto_of_box t9 t15 (bbox t9.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_9_16 : pairOK_exacto t9 t16 = true :=
  pairOK_exacto_of_box t9 t16 (bbox t9.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_9_17 : pairOK_exacto t9 t17 = true :=
  pairOK_exacto_of_box t9 t17 (bbox t9.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_9_18 : pairOK_exacto t9 t18 = true :=
  pairOK_exacto_of_box t9 t18 (bbox t9.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_9_19 : pairOK_exacto t9 t19 = true :=
  pairOK_exacto_of_box t9 t19 (bbox t9.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_9_20 : pairOK_exacto t9 t20 = true :=
  pairOK_exacto_of_box t9 t20 (bbox t9.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_9_21 : pairOK_exacto t9 t21 = true :=
  pairOK_exacto_of_edges t9 t21 (bbox t9.verts) (bbox t21.verts) rfl rfl (by
    rw [par_9_21]
    simp [colf_9_21])
theorem exacto_9_22 : pairOK_exacto t9 t22 = true :=
  pairOK_exacto_of_box t9 t22 (bbox t9.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_9_23 : pairOK_exacto t9 t23 = true :=
  pairOK_exacto_of_edges t9 t23 (bbox t9.verts) (bbox t23.verts) rfl rfl (by
    rw [par_9_23]
    simp [colf_9_23])
theorem exacto_9_24 : pairOK_exacto t9 t24 = true :=
  pairOK_exacto_of_box t9 t24 (bbox t9.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_9_25 : pairOK_exacto t9 t25 = true :=
  pairOK_exacto_of_box t9 t25 (bbox t9.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_9_26 : pairOK_exacto t9 t26 = true :=
  pairOK_exacto_of_box t9 t26 (bbox t9.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_9_27 : pairOK_exacto t9 t27 = true :=
  pairOK_exacto_of_box t9 t27 (bbox t9.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_9_28 : pairOK_exacto t9 t28 = true :=
  pairOK_exacto_of_box t9 t28 (bbox t9.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_9_29 : pairOK_exacto t9 t29 = true :=
  pairOK_exacto_of_box t9 t29 (bbox t9.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_9_30 : pairOK_exacto t9 t30 = true :=
  pairOK_exacto_of_box t9 t30 (bbox t9.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_9_31 : pairOK_exacto t9 t31 = true :=
  pairOK_exacto_of_box t9 t31 (bbox t9.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_9_32 : pairOK_exacto t9 t32 = true :=
  pairOK_exacto_of_box t9 t32 (bbox t9.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_9_33 : pairOK_exacto t9 t33 = true :=
  pairOK_exacto_of_box t9 t33 (bbox t9.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_9_34 : pairOK_exacto t9 t34 = true :=
  pairOK_exacto_of_box t9 t34 (bbox t9.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_9_35 : pairOK_exacto t9 t35 = true :=
  pairOK_exacto_of_box t9 t35 (bbox t9.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_9_36 : pairOK_exacto t9 t36 = true :=
  pairOK_exacto_of_box t9 t36 (bbox t9.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_9_37 : pairOK_exacto t9 t37 = true :=
  pairOK_exacto_of_box t9 t37 (bbox t9.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_9_38 : pairOK_exacto t9 t38 = true :=
  pairOK_exacto_of_box t9 t38 (bbox t9.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_9_39 : pairOK_exacto t9 t39 = true :=
  pairOK_exacto_of_box t9 t39 (bbox t9.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_9_40 : pairOK_exacto t9 t40 = true :=
  pairOK_exacto_of_box t9 t40 (bbox t9.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_9_41 : pairOK_exacto t9 t41 = true :=
  pairOK_exacto_of_box t9 t41 (bbox t9.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_9_42 : pairOK_exacto t9 t42 = true :=
  pairOK_exacto_of_box t9 t42 (bbox t9.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_9_43 : pairOK_exacto t9 t43 = true :=
  pairOK_exacto_of_box t9 t43 (bbox t9.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_9_44 : pairOK_exacto t9 t44 = true :=
  pairOK_exacto_of_box t9 t44 (bbox t9.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_9_45 : pairOK_exacto t9 t45 = true :=
  pairOK_exacto_of_box t9 t45 (bbox t9.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_9_46 : pairOK_exacto t9 t46 = true :=
  pairOK_exacto_of_box t9 t46 (bbox t9.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_9_47 : pairOK_exacto t9 t47 = true :=
  pairOK_exacto_of_box t9 t47 (bbox t9.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_9_48 : pairOK_exacto t9 t48 = true :=
  pairOK_exacto_of_box t9 t48 (bbox t9.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_9_49 : pairOK_exacto t9 t49 = true :=
  pairOK_exacto_of_box t9 t49 (bbox t9.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_9_50 : pairOK_exacto t9 t50 = true :=
  pairOK_exacto_of_box t9 t50 (bbox t9.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_9_51 : pairOK_exacto t9 t51 = true :=
  pairOK_exacto_of_box t9 t51 (bbox t9.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_9_52 : pairOK_exacto t9 t52 = true :=
  pairOK_exacto_of_box t9 t52 (bbox t9.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_9_53 : pairOK_exacto t9 t53 = true :=
  pairOK_exacto_of_box t9 t53 (bbox t9.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_9_54 : pairOK_exacto t9 t54 = true :=
  pairOK_exacto_of_box t9 t54 (bbox t9.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_9_55 : pairOK_exacto t9 t55 = true :=
  pairOK_exacto_of_box t9 t55 (bbox t9.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_9_56 : pairOK_exacto t9 t56 = true :=
  pairOK_exacto_of_box t9 t56 (bbox t9.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_9_57 : pairOK_exacto t9 t57 = true :=
  pairOK_exacto_of_box t9 t57 (bbox t9.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_9_58 : pairOK_exacto t9 t58 = true :=
  pairOK_exacto_of_box t9 t58 (bbox t9.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_9_59 : pairOK_exacto t9 t59 = true :=
  pairOK_exacto_of_box t9 t59 (bbox t9.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_9_60 : pairOK_exacto t9 t60 = true :=
  pairOK_exacto_of_box t9 t60 (bbox t9.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_9_61 : pairOK_exacto t9 t61 = true :=
  pairOK_exacto_of_box t9 t61 (bbox t9.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_9_62 : pairOK_exacto t9 t62 = true :=
  pairOK_exacto_of_box t9 t62 (bbox t9.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_9_63 : pairOK_exacto t9 t63 = true :=
  pairOK_exacto_of_box t9 t63 (bbox t9.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_9_64 : pairOK_exacto t9 t64 = true :=
  pairOK_exacto_of_box t9 t64 (bbox t9.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_9_65 : pairOK_exacto t9 t65 = true :=
  pairOK_exacto_of_box t9 t65 (bbox t9.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_9_66 : pairOK_exacto t9 t66 = true :=
  pairOK_exacto_of_box t9 t66 (bbox t9.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_9_67 : pairOK_exacto t9 t67 = true :=
  pairOK_exacto_of_box t9 t67 (bbox t9.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_9_68 : pairOK_exacto t9 t68 = true :=
  pairOK_exacto_of_box t9 t68 (bbox t9.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_9_69 : pairOK_exacto t9 t69 = true :=
  pairOK_exacto_of_box t9 t69 (bbox t9.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_9_70 : pairOK_exacto t9 t70 = true :=
  pairOK_exacto_of_box t9 t70 (bbox t9.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_9_71 : pairOK_exacto t9 t71 = true :=
  pairOK_exacto_of_box t9 t71 (bbox t9.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_9_72 : pairOK_exacto t9 t72 = true :=
  pairOK_exacto_of_box t9 t72 (bbox t9.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_9_73 : pairOK_exacto t9 t73 = true :=
  pairOK_exacto_of_box t9 t73 (bbox t9.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_9_74 : pairOK_exacto t9 t74 = true :=
  pairOK_exacto_of_box t9 t74 (bbox t9.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_9_75 : pairOK_exacto t9 t75 = true :=
  pairOK_exacto_of_box t9 t75 (bbox t9.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_9_76 : pairOK_exacto t9 t76 = true :=
  pairOK_exacto_of_box t9 t76 (bbox t9.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_10_0 : pairOK_exacto t10 t0 = true :=
  pairOK_exacto_of_box t10 t0 (bbox t10.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_10_1 : pairOK_exacto t10 t1 = true :=
  pairOK_exacto_of_box t10 t1 (bbox t10.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_10_2 : pairOK_exacto t10 t2 = true :=
  pairOK_exacto_of_box t10 t2 (bbox t10.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_10_3 : pairOK_exacto t10 t3 = true :=
  pairOK_exacto_of_box t10 t3 (bbox t10.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_10_4 : pairOK_exacto t10 t4 = true :=
  pairOK_exacto_of_box t10 t4 (bbox t10.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_10_5 : pairOK_exacto t10 t5 = true :=
  pairOK_exacto_of_box t10 t5 (bbox t10.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_10_6 : pairOK_exacto t10 t6 = true :=
  pairOK_exacto_of_box t10 t6 (bbox t10.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_10_7 : pairOK_exacto t10 t7 = true :=
  pairOK_exacto_of_edges t10 t7 (bbox t10.verts) (bbox t7.verts) rfl rfl (by
    rw [pairOK_comm, par_7_10]
    simp [colf_10_7])
theorem exacto_10_8 : pairOK_exacto t10 t8 = true :=
  pairOK_exacto_of_box t10 t8 (bbox t10.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_10_9 : pairOK_exacto t10 t9 = true :=
  pairOK_exacto_of_edges t10 t9 (bbox t10.verts) (bbox t9.verts) rfl rfl (by
    rw [pairOK_comm, par_9_10]
    simp [colf_10_9])
theorem exacto_10_11 : pairOK_exacto t10 t11 = true :=
  pairOK_exacto_of_edges t10 t11 (bbox t10.verts) (bbox t11.verts) rfl rfl (by
    rw [par_10_11]
    simp [colf_10_11])
theorem exacto_10_12 : pairOK_exacto t10 t12 = true :=
  pairOK_exacto_of_box t10 t12 (bbox t10.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_10_13 : pairOK_exacto t10 t13 = true :=
  pairOK_exacto_of_edges t10 t13 (bbox t10.verts) (bbox t13.verts) rfl rfl (by
    rw [par_10_13]
    simp [colf_10_13])
theorem exacto_10_14 : pairOK_exacto t10 t14 = true :=
  pairOK_exacto_of_edges t10 t14 (bbox t10.verts) (bbox t14.verts) rfl rfl (by
    rw [par_10_14]
    simp [colf_10_14])
theorem exacto_10_15 : pairOK_exacto t10 t15 = true :=
  pairOK_exacto_of_edges t10 t15 (bbox t10.verts) (bbox t15.verts) rfl rfl (by
    rw [par_10_15]
    simp [colf_10_15])
theorem exacto_10_16 : pairOK_exacto t10 t16 = true :=
  pairOK_exacto_of_box t10 t16 (bbox t10.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_10_17 : pairOK_exacto t10 t17 = true :=
  pairOK_exacto_of_box t10 t17 (bbox t10.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_10_18 : pairOK_exacto t10 t18 = true :=
  pairOK_exacto_of_box t10 t18 (bbox t10.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_10_19 : pairOK_exacto t10 t19 = true :=
  pairOK_exacto_of_box t10 t19 (bbox t10.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_10_20 : pairOK_exacto t10 t20 = true :=
  pairOK_exacto_of_box t10 t20 (bbox t10.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_10_21 : pairOK_exacto t10 t21 = true :=
  pairOK_exacto_of_box t10 t21 (bbox t10.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_10_22 : pairOK_exacto t10 t22 = true :=
  pairOK_exacto_of_edges t10 t22 (bbox t10.verts) (bbox t22.verts) rfl rfl (by
    rw [par_10_22]
    simp [colf_10_22])
theorem exacto_10_23 : pairOK_exacto t10 t23 = true :=
  pairOK_exacto_of_edges t10 t23 (bbox t10.verts) (bbox t23.verts) rfl rfl (by
    rw [par_10_23]
    simp [colf_10_23])
theorem exacto_10_24 : pairOK_exacto t10 t24 = true :=
  pairOK_exacto_of_box t10 t24 (bbox t10.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_10_25 : pairOK_exacto t10 t25 = true :=
  pairOK_exacto_of_box t10 t25 (bbox t10.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_10_26 : pairOK_exacto t10 t26 = true :=
  pairOK_exacto_of_box t10 t26 (bbox t10.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_10_27 : pairOK_exacto t10 t27 = true :=
  pairOK_exacto_of_box t10 t27 (bbox t10.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_10_28 : pairOK_exacto t10 t28 = true :=
  pairOK_exacto_of_box t10 t28 (bbox t10.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_10_29 : pairOK_exacto t10 t29 = true :=
  pairOK_exacto_of_box t10 t29 (bbox t10.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_10_30 : pairOK_exacto t10 t30 = true :=
  pairOK_exacto_of_box t10 t30 (bbox t10.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_10_31 : pairOK_exacto t10 t31 = true :=
  pairOK_exacto_of_box t10 t31 (bbox t10.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_10_32 : pairOK_exacto t10 t32 = true :=
  pairOK_exacto_of_box t10 t32 (bbox t10.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_10_33 : pairOK_exacto t10 t33 = true :=
  pairOK_exacto_of_box t10 t33 (bbox t10.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_10_34 : pairOK_exacto t10 t34 = true :=
  pairOK_exacto_of_box t10 t34 (bbox t10.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_10_35 : pairOK_exacto t10 t35 = true :=
  pairOK_exacto_of_box t10 t35 (bbox t10.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_10_36 : pairOK_exacto t10 t36 = true :=
  pairOK_exacto_of_box t10 t36 (bbox t10.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_10_37 : pairOK_exacto t10 t37 = true :=
  pairOK_exacto_of_box t10 t37 (bbox t10.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_10_38 : pairOK_exacto t10 t38 = true :=
  pairOK_exacto_of_box t10 t38 (bbox t10.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_10_39 : pairOK_exacto t10 t39 = true :=
  pairOK_exacto_of_box t10 t39 (bbox t10.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_10_40 : pairOK_exacto t10 t40 = true :=
  pairOK_exacto_of_box t10 t40 (bbox t10.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_10_41 : pairOK_exacto t10 t41 = true :=
  pairOK_exacto_of_box t10 t41 (bbox t10.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_10_42 : pairOK_exacto t10 t42 = true :=
  pairOK_exacto_of_box t10 t42 (bbox t10.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_10_43 : pairOK_exacto t10 t43 = true :=
  pairOK_exacto_of_box t10 t43 (bbox t10.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_10_44 : pairOK_exacto t10 t44 = true :=
  pairOK_exacto_of_box t10 t44 (bbox t10.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_10_45 : pairOK_exacto t10 t45 = true :=
  pairOK_exacto_of_box t10 t45 (bbox t10.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_10_46 : pairOK_exacto t10 t46 = true :=
  pairOK_exacto_of_box t10 t46 (bbox t10.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_10_47 : pairOK_exacto t10 t47 = true :=
  pairOK_exacto_of_box t10 t47 (bbox t10.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_10_48 : pairOK_exacto t10 t48 = true :=
  pairOK_exacto_of_box t10 t48 (bbox t10.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_10_49 : pairOK_exacto t10 t49 = true :=
  pairOK_exacto_of_box t10 t49 (bbox t10.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_10_50 : pairOK_exacto t10 t50 = true :=
  pairOK_exacto_of_box t10 t50 (bbox t10.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_10_51 : pairOK_exacto t10 t51 = true :=
  pairOK_exacto_of_box t10 t51 (bbox t10.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_10_52 : pairOK_exacto t10 t52 = true :=
  pairOK_exacto_of_box t10 t52 (bbox t10.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_10_53 : pairOK_exacto t10 t53 = true :=
  pairOK_exacto_of_box t10 t53 (bbox t10.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_10_54 : pairOK_exacto t10 t54 = true :=
  pairOK_exacto_of_box t10 t54 (bbox t10.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_10_55 : pairOK_exacto t10 t55 = true :=
  pairOK_exacto_of_box t10 t55 (bbox t10.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_10_56 : pairOK_exacto t10 t56 = true :=
  pairOK_exacto_of_box t10 t56 (bbox t10.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_10_57 : pairOK_exacto t10 t57 = true :=
  pairOK_exacto_of_box t10 t57 (bbox t10.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_10_58 : pairOK_exacto t10 t58 = true :=
  pairOK_exacto_of_box t10 t58 (bbox t10.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_10_59 : pairOK_exacto t10 t59 = true :=
  pairOK_exacto_of_box t10 t59 (bbox t10.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_10_60 : pairOK_exacto t10 t60 = true :=
  pairOK_exacto_of_box t10 t60 (bbox t10.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_10_61 : pairOK_exacto t10 t61 = true :=
  pairOK_exacto_of_box t10 t61 (bbox t10.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_10_62 : pairOK_exacto t10 t62 = true :=
  pairOK_exacto_of_box t10 t62 (bbox t10.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_10_63 : pairOK_exacto t10 t63 = true :=
  pairOK_exacto_of_box t10 t63 (bbox t10.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_10_64 : pairOK_exacto t10 t64 = true :=
  pairOK_exacto_of_box t10 t64 (bbox t10.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_10_65 : pairOK_exacto t10 t65 = true :=
  pairOK_exacto_of_box t10 t65 (bbox t10.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_10_66 : pairOK_exacto t10 t66 = true :=
  pairOK_exacto_of_box t10 t66 (bbox t10.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_10_67 : pairOK_exacto t10 t67 = true :=
  pairOK_exacto_of_box t10 t67 (bbox t10.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_10_68 : pairOK_exacto t10 t68 = true :=
  pairOK_exacto_of_box t10 t68 (bbox t10.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_10_69 : pairOK_exacto t10 t69 = true :=
  pairOK_exacto_of_box t10 t69 (bbox t10.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_10_70 : pairOK_exacto t10 t70 = true :=
  pairOK_exacto_of_box t10 t70 (bbox t10.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_10_71 : pairOK_exacto t10 t71 = true :=
  pairOK_exacto_of_box t10 t71 (bbox t10.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_10_72 : pairOK_exacto t10 t72 = true :=
  pairOK_exacto_of_box t10 t72 (bbox t10.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_10_73 : pairOK_exacto t10 t73 = true :=
  pairOK_exacto_of_box t10 t73 (bbox t10.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_10_74 : pairOK_exacto t10 t74 = true :=
  pairOK_exacto_of_box t10 t74 (bbox t10.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_10_75 : pairOK_exacto t10 t75 = true :=
  pairOK_exacto_of_box t10 t75 (bbox t10.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_10_76 : pairOK_exacto t10 t76 = true :=
  pairOK_exacto_of_box t10 t76 (bbox t10.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_11_0 : pairOK_exacto t11 t0 = true :=
  pairOK_exacto_of_box t11 t0 (bbox t11.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_11_1 : pairOK_exacto t11 t1 = true :=
  pairOK_exacto_of_box t11 t1 (bbox t11.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_11_2 : pairOK_exacto t11 t2 = true :=
  pairOK_exacto_of_box t11 t2 (bbox t11.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_11_3 : pairOK_exacto t11 t3 = true :=
  pairOK_exacto_of_box t11 t3 (bbox t11.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_11_4 : pairOK_exacto t11 t4 = true :=
  pairOK_exacto_of_box t11 t4 (bbox t11.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_11_5 : pairOK_exacto t11 t5 = true :=
  pairOK_exacto_of_box t11 t5 (bbox t11.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_11_6 : pairOK_exacto t11 t6 = true :=
  pairOK_exacto_of_edges t11 t6 (bbox t11.verts) (bbox t6.verts) rfl rfl (by
    rw [pairOK_comm, par_6_11]
    simp [colf_11_6])
theorem exacto_11_7 : pairOK_exacto t11 t7 = true :=
  pairOK_exacto_of_edges t11 t7 (bbox t11.verts) (bbox t7.verts) rfl rfl (by
    rw [pairOK_comm, par_7_11]
    simp [colf_11_7])
theorem exacto_11_8 : pairOK_exacto t11 t8 = true :=
  pairOK_exacto_of_edges t11 t8 (bbox t11.verts) (bbox t8.verts) rfl rfl (by
    rw [pairOK_comm, par_8_11]
    simp [colf_11_8])
theorem exacto_11_9 : pairOK_exacto t11 t9 = true :=
  pairOK_exacto_of_edges t11 t9 (bbox t11.verts) (bbox t9.verts) rfl rfl (by
    rw [pairOK_comm, par_9_11]
    simp [colf_11_9])
theorem exacto_11_10 : pairOK_exacto t11 t10 = true :=
  pairOK_exacto_of_edges t11 t10 (bbox t11.verts) (bbox t10.verts) rfl rfl (by
    rw [pairOK_comm, par_10_11]
    simp [colf_11_10])
theorem exacto_11_12 : pairOK_exacto t11 t12 = true :=
  pairOK_exacto_of_box t11 t12 (bbox t11.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_11_13 : pairOK_exacto t11 t13 = true :=
  pairOK_exacto_of_edges t11 t13 (bbox t11.verts) (bbox t13.verts) rfl rfl (by
    rw [par_11_13]
    simp [colf_11_13])
theorem exacto_11_14 : pairOK_exacto t11 t14 = true :=
  pairOK_exacto_of_edges t11 t14 (bbox t11.verts) (bbox t14.verts) rfl rfl (by
    rw [par_11_14]
    simp [colf_11_14])
theorem exacto_11_15 : pairOK_exacto t11 t15 = true :=
  pairOK_exacto_of_box t11 t15 (bbox t11.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_11_16 : pairOK_exacto t11 t16 = true :=
  pairOK_exacto_of_box t11 t16 (bbox t11.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_11_17 : pairOK_exacto t11 t17 = true :=
  pairOK_exacto_of_box t11 t17 (bbox t11.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_11_18 : pairOK_exacto t11 t18 = true :=
  pairOK_exacto_of_box t11 t18 (bbox t11.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_11_19 : pairOK_exacto t11 t19 = true :=
  pairOK_exacto_of_box t11 t19 (bbox t11.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_11_20 : pairOK_exacto t11 t20 = true :=
  pairOK_exacto_of_box t11 t20 (bbox t11.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_11_21 : pairOK_exacto t11 t21 = true :=
  pairOK_exacto_of_box t11 t21 (bbox t11.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_11_22 : pairOK_exacto t11 t22 = true :=
  pairOK_exacto_of_box t11 t22 (bbox t11.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_11_23 : pairOK_exacto t11 t23 = true :=
  pairOK_exacto_of_box t11 t23 (bbox t11.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_11_24 : pairOK_exacto t11 t24 = true :=
  pairOK_exacto_of_box t11 t24 (bbox t11.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_11_25 : pairOK_exacto t11 t25 = true :=
  pairOK_exacto_of_box t11 t25 (bbox t11.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_11_26 : pairOK_exacto t11 t26 = true :=
  pairOK_exacto_of_box t11 t26 (bbox t11.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_11_27 : pairOK_exacto t11 t27 = true :=
  pairOK_exacto_of_box t11 t27 (bbox t11.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_11_28 : pairOK_exacto t11 t28 = true :=
  pairOK_exacto_of_box t11 t28 (bbox t11.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_11_29 : pairOK_exacto t11 t29 = true :=
  pairOK_exacto_of_box t11 t29 (bbox t11.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_11_30 : pairOK_exacto t11 t30 = true :=
  pairOK_exacto_of_box t11 t30 (bbox t11.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_11_31 : pairOK_exacto t11 t31 = true :=
  pairOK_exacto_of_box t11 t31 (bbox t11.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_11_32 : pairOK_exacto t11 t32 = true :=
  pairOK_exacto_of_box t11 t32 (bbox t11.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_11_33 : pairOK_exacto t11 t33 = true :=
  pairOK_exacto_of_box t11 t33 (bbox t11.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_11_34 : pairOK_exacto t11 t34 = true :=
  pairOK_exacto_of_box t11 t34 (bbox t11.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_11_35 : pairOK_exacto t11 t35 = true :=
  pairOK_exacto_of_box t11 t35 (bbox t11.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_11_36 : pairOK_exacto t11 t36 = true :=
  pairOK_exacto_of_box t11 t36 (bbox t11.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_11_37 : pairOK_exacto t11 t37 = true :=
  pairOK_exacto_of_box t11 t37 (bbox t11.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_11_38 : pairOK_exacto t11 t38 = true :=
  pairOK_exacto_of_box t11 t38 (bbox t11.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_11_39 : pairOK_exacto t11 t39 = true :=
  pairOK_exacto_of_box t11 t39 (bbox t11.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_11_40 : pairOK_exacto t11 t40 = true :=
  pairOK_exacto_of_box t11 t40 (bbox t11.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_11_41 : pairOK_exacto t11 t41 = true :=
  pairOK_exacto_of_box t11 t41 (bbox t11.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_11_42 : pairOK_exacto t11 t42 = true :=
  pairOK_exacto_of_box t11 t42 (bbox t11.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_11_43 : pairOK_exacto t11 t43 = true :=
  pairOK_exacto_of_box t11 t43 (bbox t11.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_11_44 : pairOK_exacto t11 t44 = true :=
  pairOK_exacto_of_box t11 t44 (bbox t11.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_11_45 : pairOK_exacto t11 t45 = true :=
  pairOK_exacto_of_box t11 t45 (bbox t11.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_11_46 : pairOK_exacto t11 t46 = true :=
  pairOK_exacto_of_box t11 t46 (bbox t11.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_11_47 : pairOK_exacto t11 t47 = true :=
  pairOK_exacto_of_box t11 t47 (bbox t11.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_11_48 : pairOK_exacto t11 t48 = true :=
  pairOK_exacto_of_box t11 t48 (bbox t11.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_11_49 : pairOK_exacto t11 t49 = true :=
  pairOK_exacto_of_box t11 t49 (bbox t11.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_11_50 : pairOK_exacto t11 t50 = true :=
  pairOK_exacto_of_box t11 t50 (bbox t11.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_11_51 : pairOK_exacto t11 t51 = true :=
  pairOK_exacto_of_box t11 t51 (bbox t11.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_11_52 : pairOK_exacto t11 t52 = true :=
  pairOK_exacto_of_box t11 t52 (bbox t11.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_11_53 : pairOK_exacto t11 t53 = true :=
  pairOK_exacto_of_box t11 t53 (bbox t11.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_11_54 : pairOK_exacto t11 t54 = true :=
  pairOK_exacto_of_box t11 t54 (bbox t11.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_11_55 : pairOK_exacto t11 t55 = true :=
  pairOK_exacto_of_box t11 t55 (bbox t11.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_11_56 : pairOK_exacto t11 t56 = true :=
  pairOK_exacto_of_box t11 t56 (bbox t11.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_11_57 : pairOK_exacto t11 t57 = true :=
  pairOK_exacto_of_box t11 t57 (bbox t11.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_11_58 : pairOK_exacto t11 t58 = true :=
  pairOK_exacto_of_box t11 t58 (bbox t11.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_11_59 : pairOK_exacto t11 t59 = true :=
  pairOK_exacto_of_box t11 t59 (bbox t11.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_11_60 : pairOK_exacto t11 t60 = true :=
  pairOK_exacto_of_box t11 t60 (bbox t11.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_11_61 : pairOK_exacto t11 t61 = true :=
  pairOK_exacto_of_box t11 t61 (bbox t11.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_11_62 : pairOK_exacto t11 t62 = true :=
  pairOK_exacto_of_box t11 t62 (bbox t11.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_11_63 : pairOK_exacto t11 t63 = true :=
  pairOK_exacto_of_box t11 t63 (bbox t11.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_11_64 : pairOK_exacto t11 t64 = true :=
  pairOK_exacto_of_box t11 t64 (bbox t11.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_11_65 : pairOK_exacto t11 t65 = true :=
  pairOK_exacto_of_box t11 t65 (bbox t11.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_11_66 : pairOK_exacto t11 t66 = true :=
  pairOK_exacto_of_box t11 t66 (bbox t11.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_11_67 : pairOK_exacto t11 t67 = true :=
  pairOK_exacto_of_box t11 t67 (bbox t11.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_11_68 : pairOK_exacto t11 t68 = true :=
  pairOK_exacto_of_box t11 t68 (bbox t11.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_11_69 : pairOK_exacto t11 t69 = true :=
  pairOK_exacto_of_box t11 t69 (bbox t11.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_11_70 : pairOK_exacto t11 t70 = true :=
  pairOK_exacto_of_box t11 t70 (bbox t11.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_11_71 : pairOK_exacto t11 t71 = true :=
  pairOK_exacto_of_box t11 t71 (bbox t11.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_11_72 : pairOK_exacto t11 t72 = true :=
  pairOK_exacto_of_box t11 t72 (bbox t11.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_11_73 : pairOK_exacto t11 t73 = true :=
  pairOK_exacto_of_box t11 t73 (bbox t11.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_11_74 : pairOK_exacto t11 t74 = true :=
  pairOK_exacto_of_box t11 t74 (bbox t11.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_11_75 : pairOK_exacto t11 t75 = true :=
  pairOK_exacto_of_box t11 t75 (bbox t11.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_11_76 : pairOK_exacto t11 t76 = true :=
  pairOK_exacto_of_box t11 t76 (bbox t11.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_12_0 : pairOK_exacto t12 t0 = true :=
  pairOK_exacto_of_box t12 t0 (bbox t12.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_12_1 : pairOK_exacto t12 t1 = true :=
  pairOK_exacto_of_box t12 t1 (bbox t12.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_12_2 : pairOK_exacto t12 t2 = true :=
  pairOK_exacto_of_box t12 t2 (bbox t12.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_12_3 : pairOK_exacto t12 t3 = true :=
  pairOK_exacto_of_box t12 t3 (bbox t12.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_12_4 : pairOK_exacto t12 t4 = true :=
  pairOK_exacto_of_box t12 t4 (bbox t12.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_12_5 : pairOK_exacto t12 t5 = true :=
  pairOK_exacto_of_box t12 t5 (bbox t12.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_12_6 : pairOK_exacto t12 t6 = true :=
  pairOK_exacto_of_box t12 t6 (bbox t12.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_12_7 : pairOK_exacto t12 t7 = true :=
  pairOK_exacto_of_box t12 t7 (bbox t12.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_12_8 : pairOK_exacto t12 t8 = true :=
  pairOK_exacto_of_box t12 t8 (bbox t12.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_12_9 : pairOK_exacto t12 t9 = true :=
  pairOK_exacto_of_box t12 t9 (bbox t12.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_12_10 : pairOK_exacto t12 t10 = true :=
  pairOK_exacto_of_box t12 t10 (bbox t12.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_12_11 : pairOK_exacto t12 t11 = true :=
  pairOK_exacto_of_box t12 t11 (bbox t12.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_12_13 : pairOK_exacto t12 t13 = true :=
  pairOK_exacto_of_box t12 t13 (bbox t12.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_12_14 : pairOK_exacto t12 t14 = true :=
  pairOK_exacto_of_edges t12 t14 (bbox t12.verts) (bbox t14.verts) rfl rfl (by
    rw [par_12_14]
    simp [colf_12_14])
theorem exacto_12_15 : pairOK_exacto t12 t15 = true :=
  pairOK_exacto_of_edges t12 t15 (bbox t12.verts) (bbox t15.verts) rfl rfl (by
    rw [par_12_15]
    simp [colf_12_15])
theorem exacto_12_16 : pairOK_exacto t12 t16 = true :=
  pairOK_exacto_of_edges t12 t16 (bbox t12.verts) (bbox t16.verts) rfl rfl (by
    rw [par_12_16]
    simp [colf_12_16])
theorem exacto_12_17 : pairOK_exacto t12 t17 = true :=
  pairOK_exacto_of_edges t12 t17 (bbox t12.verts) (bbox t17.verts) rfl rfl (by
    rw [par_12_17]
    simp [colf_12_17])
theorem exacto_12_18 : pairOK_exacto t12 t18 = true :=
  pairOK_exacto_of_box t12 t18 (bbox t12.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_12_19 : pairOK_exacto t12 t19 = true :=
  pairOK_exacto_of_box t12 t19 (bbox t12.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_12_20 : pairOK_exacto t12 t20 = true :=
  pairOK_exacto_of_box t12 t20 (bbox t12.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_12_21 : pairOK_exacto t12 t21 = true :=
  pairOK_exacto_of_box t12 t21 (bbox t12.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_12_22 : pairOK_exacto t12 t22 = true :=
  pairOK_exacto_of_box t12 t22 (bbox t12.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_12_23 : pairOK_exacto t12 t23 = true :=
  pairOK_exacto_of_box t12 t23 (bbox t12.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_12_24 : pairOK_exacto t12 t24 = true :=
  pairOK_exacto_of_box t12 t24 (bbox t12.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_12_25 : pairOK_exacto t12 t25 = true :=
  pairOK_exacto_of_box t12 t25 (bbox t12.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_12_26 : pairOK_exacto t12 t26 = true :=
  pairOK_exacto_of_box t12 t26 (bbox t12.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_12_27 : pairOK_exacto t12 t27 = true :=
  pairOK_exacto_of_box t12 t27 (bbox t12.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_12_28 : pairOK_exacto t12 t28 = true :=
  pairOK_exacto_of_box t12 t28 (bbox t12.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_12_29 : pairOK_exacto t12 t29 = true :=
  pairOK_exacto_of_box t12 t29 (bbox t12.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_12_30 : pairOK_exacto t12 t30 = true :=
  pairOK_exacto_of_box t12 t30 (bbox t12.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_12_31 : pairOK_exacto t12 t31 = true :=
  pairOK_exacto_of_box t12 t31 (bbox t12.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_12_32 : pairOK_exacto t12 t32 = true :=
  pairOK_exacto_of_box t12 t32 (bbox t12.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_12_33 : pairOK_exacto t12 t33 = true :=
  pairOK_exacto_of_box t12 t33 (bbox t12.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_12_34 : pairOK_exacto t12 t34 = true :=
  pairOK_exacto_of_box t12 t34 (bbox t12.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_12_35 : pairOK_exacto t12 t35 = true :=
  pairOK_exacto_of_box t12 t35 (bbox t12.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_12_36 : pairOK_exacto t12 t36 = true :=
  pairOK_exacto_of_box t12 t36 (bbox t12.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_12_37 : pairOK_exacto t12 t37 = true :=
  pairOK_exacto_of_box t12 t37 (bbox t12.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_12_38 : pairOK_exacto t12 t38 = true :=
  pairOK_exacto_of_box t12 t38 (bbox t12.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_12_39 : pairOK_exacto t12 t39 = true :=
  pairOK_exacto_of_box t12 t39 (bbox t12.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_12_40 : pairOK_exacto t12 t40 = true :=
  pairOK_exacto_of_box t12 t40 (bbox t12.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_12_41 : pairOK_exacto t12 t41 = true :=
  pairOK_exacto_of_box t12 t41 (bbox t12.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_12_42 : pairOK_exacto t12 t42 = true :=
  pairOK_exacto_of_box t12 t42 (bbox t12.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_12_43 : pairOK_exacto t12 t43 = true :=
  pairOK_exacto_of_box t12 t43 (bbox t12.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_12_44 : pairOK_exacto t12 t44 = true :=
  pairOK_exacto_of_box t12 t44 (bbox t12.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_12_45 : pairOK_exacto t12 t45 = true :=
  pairOK_exacto_of_box t12 t45 (bbox t12.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_12_46 : pairOK_exacto t12 t46 = true :=
  pairOK_exacto_of_box t12 t46 (bbox t12.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_12_47 : pairOK_exacto t12 t47 = true :=
  pairOK_exacto_of_box t12 t47 (bbox t12.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_12_48 : pairOK_exacto t12 t48 = true :=
  pairOK_exacto_of_box t12 t48 (bbox t12.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_12_49 : pairOK_exacto t12 t49 = true :=
  pairOK_exacto_of_box t12 t49 (bbox t12.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_12_50 : pairOK_exacto t12 t50 = true :=
  pairOK_exacto_of_box t12 t50 (bbox t12.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_12_51 : pairOK_exacto t12 t51 = true :=
  pairOK_exacto_of_box t12 t51 (bbox t12.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_12_52 : pairOK_exacto t12 t52 = true :=
  pairOK_exacto_of_box t12 t52 (bbox t12.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_12_53 : pairOK_exacto t12 t53 = true :=
  pairOK_exacto_of_box t12 t53 (bbox t12.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_12_54 : pairOK_exacto t12 t54 = true :=
  pairOK_exacto_of_edges t12 t54 (bbox t12.verts) (bbox t54.verts) rfl rfl (by
    rw [par_12_54]
    simp [colf_12_54])
theorem exacto_12_55 : pairOK_exacto t12 t55 = true :=
  pairOK_exacto_of_box t12 t55 (bbox t12.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_12_56 : pairOK_exacto t12 t56 = true :=
  pairOK_exacto_of_box t12 t56 (bbox t12.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_12_57 : pairOK_exacto t12 t57 = true :=
  pairOK_exacto_of_box t12 t57 (bbox t12.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_12_58 : pairOK_exacto t12 t58 = true :=
  pairOK_exacto_of_edges t12 t58 (bbox t12.verts) (bbox t58.verts) rfl rfl (by
    rw [par_12_58]
    simp [colf_12_58])
theorem exacto_12_59 : pairOK_exacto t12 t59 = true :=
  pairOK_exacto_of_box t12 t59 (bbox t12.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_12_60 : pairOK_exacto t12 t60 = true :=
  pairOK_exacto_of_box t12 t60 (bbox t12.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_12_61 : pairOK_exacto t12 t61 = true :=
  pairOK_exacto_of_edges t12 t61 (bbox t12.verts) (bbox t61.verts) rfl rfl (by
    rw [par_12_61]
    simp [colf_12_61])
theorem exacto_12_62 : pairOK_exacto t12 t62 = true :=
  pairOK_exacto_of_box t12 t62 (bbox t12.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_12_63 : pairOK_exacto t12 t63 = true :=
  pairOK_exacto_of_box t12 t63 (bbox t12.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_12_64 : pairOK_exacto t12 t64 = true :=
  pairOK_exacto_of_box t12 t64 (bbox t12.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_12_65 : pairOK_exacto t12 t65 = true :=
  pairOK_exacto_of_box t12 t65 (bbox t12.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_12_66 : pairOK_exacto t12 t66 = true :=
  pairOK_exacto_of_box t12 t66 (bbox t12.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_12_67 : pairOK_exacto t12 t67 = true :=
  pairOK_exacto_of_box t12 t67 (bbox t12.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_12_68 : pairOK_exacto t12 t68 = true :=
  pairOK_exacto_of_box t12 t68 (bbox t12.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_12_69 : pairOK_exacto t12 t69 = true :=
  pairOK_exacto_of_box t12 t69 (bbox t12.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_12_70 : pairOK_exacto t12 t70 = true :=
  pairOK_exacto_of_box t12 t70 (bbox t12.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_12_71 : pairOK_exacto t12 t71 = true :=
  pairOK_exacto_of_box t12 t71 (bbox t12.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_12_72 : pairOK_exacto t12 t72 = true :=
  pairOK_exacto_of_box t12 t72 (bbox t12.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_12_73 : pairOK_exacto t12 t73 = true :=
  pairOK_exacto_of_box t12 t73 (bbox t12.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_12_74 : pairOK_exacto t12 t74 = true :=
  pairOK_exacto_of_box t12 t74 (bbox t12.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_12_75 : pairOK_exacto t12 t75 = true :=
  pairOK_exacto_of_box t12 t75 (bbox t12.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_12_76 : pairOK_exacto t12 t76 = true :=
  pairOK_exacto_of_edges t12 t76 (bbox t12.verts) (bbox t76.verts) rfl rfl (by
    rw [par_12_76]
    simp [colf_12_76])
theorem exacto_13_0 : pairOK_exacto t13 t0 = true :=
  pairOK_exacto_of_box t13 t0 (bbox t13.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_13_1 : pairOK_exacto t13 t1 = true :=
  pairOK_exacto_of_box t13 t1 (bbox t13.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_13_2 : pairOK_exacto t13 t2 = true :=
  pairOK_exacto_of_box t13 t2 (bbox t13.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_13_3 : pairOK_exacto t13 t3 = true :=
  pairOK_exacto_of_box t13 t3 (bbox t13.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_13_4 : pairOK_exacto t13 t4 = true :=
  pairOK_exacto_of_box t13 t4 (bbox t13.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_13_5 : pairOK_exacto t13 t5 = true :=
  pairOK_exacto_of_box t13 t5 (bbox t13.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_13_6 : pairOK_exacto t13 t6 = true :=
  pairOK_exacto_of_box t13 t6 (bbox t13.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_13_7 : pairOK_exacto t13 t7 = true :=
  pairOK_exacto_of_box t13 t7 (bbox t13.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_13_8 : pairOK_exacto t13 t8 = true :=
  pairOK_exacto_of_box t13 t8 (bbox t13.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_13_9 : pairOK_exacto t13 t9 = true :=
  pairOK_exacto_of_box t13 t9 (bbox t13.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_13_10 : pairOK_exacto t13 t10 = true :=
  pairOK_exacto_of_edges t13 t10 (bbox t13.verts) (bbox t10.verts) rfl rfl (by
    rw [pairOK_comm, par_10_13]
    simp [colf_13_10])
theorem exacto_13_11 : pairOK_exacto t13 t11 = true :=
  pairOK_exacto_of_edges t13 t11 (bbox t13.verts) (bbox t11.verts) rfl rfl (by
    rw [pairOK_comm, par_11_13]
    simp [colf_13_11])
theorem exacto_13_12 : pairOK_exacto t13 t12 = true :=
  pairOK_exacto_of_box t13 t12 (bbox t13.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_13_14 : pairOK_exacto t13 t14 = true :=
  pairOK_exacto_of_edges t13 t14 (bbox t13.verts) (bbox t14.verts) rfl rfl (by
    rw [par_13_14]
    simp [colf_13_14])
theorem exacto_13_15 : pairOK_exacto t13 t15 = true :=
  pairOK_exacto_of_edges t13 t15 (bbox t13.verts) (bbox t15.verts) rfl rfl (by
    rw [par_13_15]
    simp [colf_13_15])
theorem exacto_13_16 : pairOK_exacto t13 t16 = true :=
  pairOK_exacto_of_box t13 t16 (bbox t13.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_13_17 : pairOK_exacto t13 t17 = true :=
  pairOK_exacto_of_box t13 t17 (bbox t13.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_13_18 : pairOK_exacto t13 t18 = true :=
  pairOK_exacto_of_box t13 t18 (bbox t13.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_13_19 : pairOK_exacto t13 t19 = true :=
  pairOK_exacto_of_box t13 t19 (bbox t13.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_13_20 : pairOK_exacto t13 t20 = true :=
  pairOK_exacto_of_box t13 t20 (bbox t13.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_13_21 : pairOK_exacto t13 t21 = true :=
  pairOK_exacto_of_box t13 t21 (bbox t13.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_13_22 : pairOK_exacto t13 t22 = true :=
  pairOK_exacto_of_edges t13 t22 (bbox t13.verts) (bbox t22.verts) rfl rfl (by
    rw [par_13_22]
    simp [colf_13_22])
theorem exacto_13_23 : pairOK_exacto t13 t23 = true :=
  pairOK_exacto_of_edges t13 t23 (bbox t13.verts) (bbox t23.verts) rfl rfl (by
    rw [par_13_23]
    simp [colf_13_23])
theorem exacto_13_24 : pairOK_exacto t13 t24 = true :=
  pairOK_exacto_of_box t13 t24 (bbox t13.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_13_25 : pairOK_exacto t13 t25 = true :=
  pairOK_exacto_of_box t13 t25 (bbox t13.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_13_26 : pairOK_exacto t13 t26 = true :=
  pairOK_exacto_of_box t13 t26 (bbox t13.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_13_27 : pairOK_exacto t13 t27 = true :=
  pairOK_exacto_of_box t13 t27 (bbox t13.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_13_28 : pairOK_exacto t13 t28 = true :=
  pairOK_exacto_of_box t13 t28 (bbox t13.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_13_29 : pairOK_exacto t13 t29 = true :=
  pairOK_exacto_of_box t13 t29 (bbox t13.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_13_30 : pairOK_exacto t13 t30 = true :=
  pairOK_exacto_of_box t13 t30 (bbox t13.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_13_31 : pairOK_exacto t13 t31 = true :=
  pairOK_exacto_of_box t13 t31 (bbox t13.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_13_32 : pairOK_exacto t13 t32 = true :=
  pairOK_exacto_of_box t13 t32 (bbox t13.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_13_33 : pairOK_exacto t13 t33 = true :=
  pairOK_exacto_of_box t13 t33 (bbox t13.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_13_34 : pairOK_exacto t13 t34 = true :=
  pairOK_exacto_of_box t13 t34 (bbox t13.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_13_35 : pairOK_exacto t13 t35 = true :=
  pairOK_exacto_of_box t13 t35 (bbox t13.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_13_36 : pairOK_exacto t13 t36 = true :=
  pairOK_exacto_of_box t13 t36 (bbox t13.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_13_37 : pairOK_exacto t13 t37 = true :=
  pairOK_exacto_of_box t13 t37 (bbox t13.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_13_38 : pairOK_exacto t13 t38 = true :=
  pairOK_exacto_of_box t13 t38 (bbox t13.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_13_39 : pairOK_exacto t13 t39 = true :=
  pairOK_exacto_of_box t13 t39 (bbox t13.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_13_40 : pairOK_exacto t13 t40 = true :=
  pairOK_exacto_of_box t13 t40 (bbox t13.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_13_41 : pairOK_exacto t13 t41 = true :=
  pairOK_exacto_of_box t13 t41 (bbox t13.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_13_42 : pairOK_exacto t13 t42 = true :=
  pairOK_exacto_of_box t13 t42 (bbox t13.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_13_43 : pairOK_exacto t13 t43 = true :=
  pairOK_exacto_of_box t13 t43 (bbox t13.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_13_44 : pairOK_exacto t13 t44 = true :=
  pairOK_exacto_of_box t13 t44 (bbox t13.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_13_45 : pairOK_exacto t13 t45 = true :=
  pairOK_exacto_of_box t13 t45 (bbox t13.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_13_46 : pairOK_exacto t13 t46 = true :=
  pairOK_exacto_of_box t13 t46 (bbox t13.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_13_47 : pairOK_exacto t13 t47 = true :=
  pairOK_exacto_of_box t13 t47 (bbox t13.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_13_48 : pairOK_exacto t13 t48 = true :=
  pairOK_exacto_of_box t13 t48 (bbox t13.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_13_49 : pairOK_exacto t13 t49 = true :=
  pairOK_exacto_of_box t13 t49 (bbox t13.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_13_50 : pairOK_exacto t13 t50 = true :=
  pairOK_exacto_of_box t13 t50 (bbox t13.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_13_51 : pairOK_exacto t13 t51 = true :=
  pairOK_exacto_of_box t13 t51 (bbox t13.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_13_52 : pairOK_exacto t13 t52 = true :=
  pairOK_exacto_of_box t13 t52 (bbox t13.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_13_53 : pairOK_exacto t13 t53 = true :=
  pairOK_exacto_of_box t13 t53 (bbox t13.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_13_54 : pairOK_exacto t13 t54 = true :=
  pairOK_exacto_of_box t13 t54 (bbox t13.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_13_55 : pairOK_exacto t13 t55 = true :=
  pairOK_exacto_of_box t13 t55 (bbox t13.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_13_56 : pairOK_exacto t13 t56 = true :=
  pairOK_exacto_of_box t13 t56 (bbox t13.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_13_57 : pairOK_exacto t13 t57 = true :=
  pairOK_exacto_of_box t13 t57 (bbox t13.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_13_58 : pairOK_exacto t13 t58 = true :=
  pairOK_exacto_of_box t13 t58 (bbox t13.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_13_59 : pairOK_exacto t13 t59 = true :=
  pairOK_exacto_of_box t13 t59 (bbox t13.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_13_60 : pairOK_exacto t13 t60 = true :=
  pairOK_exacto_of_box t13 t60 (bbox t13.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_13_61 : pairOK_exacto t13 t61 = true :=
  pairOK_exacto_of_box t13 t61 (bbox t13.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_13_62 : pairOK_exacto t13 t62 = true :=
  pairOK_exacto_of_box t13 t62 (bbox t13.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_13_63 : pairOK_exacto t13 t63 = true :=
  pairOK_exacto_of_box t13 t63 (bbox t13.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_13_64 : pairOK_exacto t13 t64 = true :=
  pairOK_exacto_of_box t13 t64 (bbox t13.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_13_65 : pairOK_exacto t13 t65 = true :=
  pairOK_exacto_of_box t13 t65 (bbox t13.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_13_66 : pairOK_exacto t13 t66 = true :=
  pairOK_exacto_of_box t13 t66 (bbox t13.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_13_67 : pairOK_exacto t13 t67 = true :=
  pairOK_exacto_of_box t13 t67 (bbox t13.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_13_68 : pairOK_exacto t13 t68 = true :=
  pairOK_exacto_of_box t13 t68 (bbox t13.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_13_69 : pairOK_exacto t13 t69 = true :=
  pairOK_exacto_of_box t13 t69 (bbox t13.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_13_70 : pairOK_exacto t13 t70 = true :=
  pairOK_exacto_of_box t13 t70 (bbox t13.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_13_71 : pairOK_exacto t13 t71 = true :=
  pairOK_exacto_of_box t13 t71 (bbox t13.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_13_72 : pairOK_exacto t13 t72 = true :=
  pairOK_exacto_of_box t13 t72 (bbox t13.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_13_73 : pairOK_exacto t13 t73 = true :=
  pairOK_exacto_of_box t13 t73 (bbox t13.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_13_74 : pairOK_exacto t13 t74 = true :=
  pairOK_exacto_of_box t13 t74 (bbox t13.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_13_75 : pairOK_exacto t13 t75 = true :=
  pairOK_exacto_of_edges t13 t75 (bbox t13.verts) (bbox t75.verts) rfl rfl (by
    rw [par_13_75]
    simp [colf_13_75])
theorem exacto_13_76 : pairOK_exacto t13 t76 = true :=
  pairOK_exacto_of_edges t13 t76 (bbox t13.verts) (bbox t76.verts) rfl rfl (by
    rw [par_13_76]
    simp [colf_13_76])
theorem exacto_14_0 : pairOK_exacto t14 t0 = true :=
  pairOK_exacto_of_box t14 t0 (bbox t14.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_14_1 : pairOK_exacto t14 t1 = true :=
  pairOK_exacto_of_box t14 t1 (bbox t14.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_14_2 : pairOK_exacto t14 t2 = true :=
  pairOK_exacto_of_box t14 t2 (bbox t14.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_14_3 : pairOK_exacto t14 t3 = true :=
  pairOK_exacto_of_box t14 t3 (bbox t14.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_14_4 : pairOK_exacto t14 t4 = true :=
  pairOK_exacto_of_box t14 t4 (bbox t14.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_14_5 : pairOK_exacto t14 t5 = true :=
  pairOK_exacto_of_box t14 t5 (bbox t14.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_14_6 : pairOK_exacto t14 t6 = true :=
  pairOK_exacto_of_box t14 t6 (bbox t14.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_14_7 : pairOK_exacto t14 t7 = true :=
  pairOK_exacto_of_box t14 t7 (bbox t14.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_14_8 : pairOK_exacto t14 t8 = true :=
  pairOK_exacto_of_box t14 t8 (bbox t14.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_14_9 : pairOK_exacto t14 t9 = true :=
  pairOK_exacto_of_box t14 t9 (bbox t14.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_14_10 : pairOK_exacto t14 t10 = true :=
  pairOK_exacto_of_edges t14 t10 (bbox t14.verts) (bbox t10.verts) rfl rfl (by
    rw [pairOK_comm, par_10_14]
    simp [colf_14_10])
theorem exacto_14_11 : pairOK_exacto t14 t11 = true :=
  pairOK_exacto_of_edges t14 t11 (bbox t14.verts) (bbox t11.verts) rfl rfl (by
    rw [pairOK_comm, par_11_14]
    simp [colf_14_11])
theorem exacto_14_12 : pairOK_exacto t14 t12 = true :=
  pairOK_exacto_of_edges t14 t12 (bbox t14.verts) (bbox t12.verts) rfl rfl (by
    rw [pairOK_comm, par_12_14]
    simp [colf_14_12])
theorem exacto_14_13 : pairOK_exacto t14 t13 = true :=
  pairOK_exacto_of_edges t14 t13 (bbox t14.verts) (bbox t13.verts) rfl rfl (by
    rw [pairOK_comm, par_13_14]
    simp [colf_14_13])
theorem exacto_14_15 : pairOK_exacto t14 t15 = true :=
  pairOK_exacto_of_edges t14 t15 (bbox t14.verts) (bbox t15.verts) rfl rfl (by
    rw [par_14_15]
    simp [colf_14_15])
theorem exacto_14_16 : pairOK_exacto t14 t16 = true :=
  pairOK_exacto_of_edges t14 t16 (bbox t14.verts) (bbox t16.verts) rfl rfl (by
    rw [par_14_16]
    simp [colf_14_16])
theorem exacto_14_17 : pairOK_exacto t14 t17 = true :=
  pairOK_exacto_of_edges t14 t17 (bbox t14.verts) (bbox t17.verts) rfl rfl (by
    rw [par_14_17]
    simp [colf_14_17])
theorem exacto_14_18 : pairOK_exacto t14 t18 = true :=
  pairOK_exacto_of_box t14 t18 (bbox t14.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_14_19 : pairOK_exacto t14 t19 = true :=
  pairOK_exacto_of_box t14 t19 (bbox t14.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_14_20 : pairOK_exacto t14 t20 = true :=
  pairOK_exacto_of_box t14 t20 (bbox t14.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_14_21 : pairOK_exacto t14 t21 = true :=
  pairOK_exacto_of_box t14 t21 (bbox t14.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_14_22 : pairOK_exacto t14 t22 = true :=
  pairOK_exacto_of_box t14 t22 (bbox t14.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_14_23 : pairOK_exacto t14 t23 = true :=
  pairOK_exacto_of_box t14 t23 (bbox t14.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_14_24 : pairOK_exacto t14 t24 = true :=
  pairOK_exacto_of_box t14 t24 (bbox t14.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_14_25 : pairOK_exacto t14 t25 = true :=
  pairOK_exacto_of_box t14 t25 (bbox t14.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_14_26 : pairOK_exacto t14 t26 = true :=
  pairOK_exacto_of_box t14 t26 (bbox t14.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_14_27 : pairOK_exacto t14 t27 = true :=
  pairOK_exacto_of_box t14 t27 (bbox t14.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_14_28 : pairOK_exacto t14 t28 = true :=
  pairOK_exacto_of_box t14 t28 (bbox t14.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_14_29 : pairOK_exacto t14 t29 = true :=
  pairOK_exacto_of_box t14 t29 (bbox t14.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_14_30 : pairOK_exacto t14 t30 = true :=
  pairOK_exacto_of_box t14 t30 (bbox t14.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_14_31 : pairOK_exacto t14 t31 = true :=
  pairOK_exacto_of_box t14 t31 (bbox t14.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_14_32 : pairOK_exacto t14 t32 = true :=
  pairOK_exacto_of_box t14 t32 (bbox t14.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_14_33 : pairOK_exacto t14 t33 = true :=
  pairOK_exacto_of_box t14 t33 (bbox t14.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_14_34 : pairOK_exacto t14 t34 = true :=
  pairOK_exacto_of_box t14 t34 (bbox t14.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_14_35 : pairOK_exacto t14 t35 = true :=
  pairOK_exacto_of_box t14 t35 (bbox t14.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_14_36 : pairOK_exacto t14 t36 = true :=
  pairOK_exacto_of_box t14 t36 (bbox t14.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_14_37 : pairOK_exacto t14 t37 = true :=
  pairOK_exacto_of_box t14 t37 (bbox t14.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_14_38 : pairOK_exacto t14 t38 = true :=
  pairOK_exacto_of_box t14 t38 (bbox t14.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_14_39 : pairOK_exacto t14 t39 = true :=
  pairOK_exacto_of_box t14 t39 (bbox t14.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_14_40 : pairOK_exacto t14 t40 = true :=
  pairOK_exacto_of_box t14 t40 (bbox t14.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_14_41 : pairOK_exacto t14 t41 = true :=
  pairOK_exacto_of_box t14 t41 (bbox t14.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_14_42 : pairOK_exacto t14 t42 = true :=
  pairOK_exacto_of_box t14 t42 (bbox t14.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_14_43 : pairOK_exacto t14 t43 = true :=
  pairOK_exacto_of_box t14 t43 (bbox t14.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_14_44 : pairOK_exacto t14 t44 = true :=
  pairOK_exacto_of_box t14 t44 (bbox t14.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_14_45 : pairOK_exacto t14 t45 = true :=
  pairOK_exacto_of_box t14 t45 (bbox t14.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_14_46 : pairOK_exacto t14 t46 = true :=
  pairOK_exacto_of_box t14 t46 (bbox t14.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_14_47 : pairOK_exacto t14 t47 = true :=
  pairOK_exacto_of_box t14 t47 (bbox t14.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_14_48 : pairOK_exacto t14 t48 = true :=
  pairOK_exacto_of_box t14 t48 (bbox t14.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_14_49 : pairOK_exacto t14 t49 = true :=
  pairOK_exacto_of_box t14 t49 (bbox t14.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_14_50 : pairOK_exacto t14 t50 = true :=
  pairOK_exacto_of_box t14 t50 (bbox t14.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_14_51 : pairOK_exacto t14 t51 = true :=
  pairOK_exacto_of_box t14 t51 (bbox t14.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_14_52 : pairOK_exacto t14 t52 = true :=
  pairOK_exacto_of_box t14 t52 (bbox t14.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_14_53 : pairOK_exacto t14 t53 = true :=
  pairOK_exacto_of_box t14 t53 (bbox t14.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_14_54 : pairOK_exacto t14 t54 = true :=
  pairOK_exacto_of_box t14 t54 (bbox t14.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_14_55 : pairOK_exacto t14 t55 = true :=
  pairOK_exacto_of_box t14 t55 (bbox t14.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_14_56 : pairOK_exacto t14 t56 = true :=
  pairOK_exacto_of_box t14 t56 (bbox t14.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_14_57 : pairOK_exacto t14 t57 = true :=
  pairOK_exacto_of_box t14 t57 (bbox t14.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_14_58 : pairOK_exacto t14 t58 = true :=
  pairOK_exacto_of_box t14 t58 (bbox t14.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_14_59 : pairOK_exacto t14 t59 = true :=
  pairOK_exacto_of_box t14 t59 (bbox t14.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_14_60 : pairOK_exacto t14 t60 = true :=
  pairOK_exacto_of_box t14 t60 (bbox t14.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_14_61 : pairOK_exacto t14 t61 = true :=
  pairOK_exacto_of_box t14 t61 (bbox t14.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_14_62 : pairOK_exacto t14 t62 = true :=
  pairOK_exacto_of_box t14 t62 (bbox t14.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_14_63 : pairOK_exacto t14 t63 = true :=
  pairOK_exacto_of_box t14 t63 (bbox t14.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_14_64 : pairOK_exacto t14 t64 = true :=
  pairOK_exacto_of_box t14 t64 (bbox t14.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_14_65 : pairOK_exacto t14 t65 = true :=
  pairOK_exacto_of_box t14 t65 (bbox t14.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_14_66 : pairOK_exacto t14 t66 = true :=
  pairOK_exacto_of_box t14 t66 (bbox t14.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_14_67 : pairOK_exacto t14 t67 = true :=
  pairOK_exacto_of_box t14 t67 (bbox t14.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_14_68 : pairOK_exacto t14 t68 = true :=
  pairOK_exacto_of_box t14 t68 (bbox t14.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_14_69 : pairOK_exacto t14 t69 = true :=
  pairOK_exacto_of_box t14 t69 (bbox t14.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_14_70 : pairOK_exacto t14 t70 = true :=
  pairOK_exacto_of_box t14 t70 (bbox t14.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_14_71 : pairOK_exacto t14 t71 = true :=
  pairOK_exacto_of_box t14 t71 (bbox t14.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_14_72 : pairOK_exacto t14 t72 = true :=
  pairOK_exacto_of_box t14 t72 (bbox t14.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_14_73 : pairOK_exacto t14 t73 = true :=
  pairOK_exacto_of_box t14 t73 (bbox t14.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_14_74 : pairOK_exacto t14 t74 = true :=
  pairOK_exacto_of_box t14 t74 (bbox t14.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_14_75 : pairOK_exacto t14 t75 = true :=
  pairOK_exacto_of_box t14 t75 (bbox t14.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_14_76 : pairOK_exacto t14 t76 = true :=
  pairOK_exacto_of_box t14 t76 (bbox t14.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_15_0 : pairOK_exacto t15 t0 = true :=
  pairOK_exacto_of_box t15 t0 (bbox t15.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_15_1 : pairOK_exacto t15 t1 = true :=
  pairOK_exacto_of_box t15 t1 (bbox t15.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_15_2 : pairOK_exacto t15 t2 = true :=
  pairOK_exacto_of_box t15 t2 (bbox t15.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_15_3 : pairOK_exacto t15 t3 = true :=
  pairOK_exacto_of_box t15 t3 (bbox t15.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_15_4 : pairOK_exacto t15 t4 = true :=
  pairOK_exacto_of_box t15 t4 (bbox t15.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_15_5 : pairOK_exacto t15 t5 = true :=
  pairOK_exacto_of_box t15 t5 (bbox t15.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_15_6 : pairOK_exacto t15 t6 = true :=
  pairOK_exacto_of_box t15 t6 (bbox t15.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_15_7 : pairOK_exacto t15 t7 = true :=
  pairOK_exacto_of_box t15 t7 (bbox t15.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_15_8 : pairOK_exacto t15 t8 = true :=
  pairOK_exacto_of_box t15 t8 (bbox t15.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_15_9 : pairOK_exacto t15 t9 = true :=
  pairOK_exacto_of_box t15 t9 (bbox t15.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_15_10 : pairOK_exacto t15 t10 = true :=
  pairOK_exacto_of_edges t15 t10 (bbox t15.verts) (bbox t10.verts) rfl rfl (by
    rw [pairOK_comm, par_10_15]
    simp [colf_15_10])
theorem exacto_15_11 : pairOK_exacto t15 t11 = true :=
  pairOK_exacto_of_box t15 t11 (bbox t15.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_15_12 : pairOK_exacto t15 t12 = true :=
  pairOK_exacto_of_edges t15 t12 (bbox t15.verts) (bbox t12.verts) rfl rfl (by
    rw [pairOK_comm, par_12_15]
    simp [colf_15_12])
theorem exacto_15_13 : pairOK_exacto t15 t13 = true :=
  pairOK_exacto_of_edges t15 t13 (bbox t15.verts) (bbox t13.verts) rfl rfl (by
    rw [pairOK_comm, par_13_15]
    simp [colf_15_13])
theorem exacto_15_14 : pairOK_exacto t15 t14 = true :=
  pairOK_exacto_of_edges t15 t14 (bbox t15.verts) (bbox t14.verts) rfl rfl (by
    rw [pairOK_comm, par_14_15]
    simp [colf_15_14])
theorem exacto_15_16 : pairOK_exacto t15 t16 = true :=
  pairOK_exacto_of_edges t15 t16 (bbox t15.verts) (bbox t16.verts) rfl rfl (by
    rw [par_15_16]
    simp [colf_15_16])
theorem exacto_15_17 : pairOK_exacto t15 t17 = true :=
  pairOK_exacto_of_edges t15 t17 (bbox t15.verts) (bbox t17.verts) rfl rfl (by
    rw [par_15_17]
    simp [colf_15_17])
theorem exacto_15_18 : pairOK_exacto t15 t18 = true :=
  pairOK_exacto_of_box t15 t18 (bbox t15.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_15_19 : pairOK_exacto t15 t19 = true :=
  pairOK_exacto_of_box t15 t19 (bbox t15.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_15_20 : pairOK_exacto t15 t20 = true :=
  pairOK_exacto_of_box t15 t20 (bbox t15.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_15_21 : pairOK_exacto t15 t21 = true :=
  pairOK_exacto_of_box t15 t21 (bbox t15.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_15_22 : pairOK_exacto t15 t22 = true :=
  pairOK_exacto_of_box t15 t22 (bbox t15.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_15_23 : pairOK_exacto t15 t23 = true :=
  pairOK_exacto_of_box t15 t23 (bbox t15.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_15_24 : pairOK_exacto t15 t24 = true :=
  pairOK_exacto_of_box t15 t24 (bbox t15.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_15_25 : pairOK_exacto t15 t25 = true :=
  pairOK_exacto_of_box t15 t25 (bbox t15.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_15_26 : pairOK_exacto t15 t26 = true :=
  pairOK_exacto_of_box t15 t26 (bbox t15.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_15_27 : pairOK_exacto t15 t27 = true :=
  pairOK_exacto_of_box t15 t27 (bbox t15.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_15_28 : pairOK_exacto t15 t28 = true :=
  pairOK_exacto_of_box t15 t28 (bbox t15.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_15_29 : pairOK_exacto t15 t29 = true :=
  pairOK_exacto_of_box t15 t29 (bbox t15.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_15_30 : pairOK_exacto t15 t30 = true :=
  pairOK_exacto_of_box t15 t30 (bbox t15.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_15_31 : pairOK_exacto t15 t31 = true :=
  pairOK_exacto_of_box t15 t31 (bbox t15.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_15_32 : pairOK_exacto t15 t32 = true :=
  pairOK_exacto_of_box t15 t32 (bbox t15.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_15_33 : pairOK_exacto t15 t33 = true :=
  pairOK_exacto_of_box t15 t33 (bbox t15.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_15_34 : pairOK_exacto t15 t34 = true :=
  pairOK_exacto_of_box t15 t34 (bbox t15.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_15_35 : pairOK_exacto t15 t35 = true :=
  pairOK_exacto_of_box t15 t35 (bbox t15.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_15_36 : pairOK_exacto t15 t36 = true :=
  pairOK_exacto_of_box t15 t36 (bbox t15.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_15_37 : pairOK_exacto t15 t37 = true :=
  pairOK_exacto_of_box t15 t37 (bbox t15.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_15_38 : pairOK_exacto t15 t38 = true :=
  pairOK_exacto_of_box t15 t38 (bbox t15.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_15_39 : pairOK_exacto t15 t39 = true :=
  pairOK_exacto_of_box t15 t39 (bbox t15.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_15_40 : pairOK_exacto t15 t40 = true :=
  pairOK_exacto_of_box t15 t40 (bbox t15.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_15_41 : pairOK_exacto t15 t41 = true :=
  pairOK_exacto_of_box t15 t41 (bbox t15.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_15_42 : pairOK_exacto t15 t42 = true :=
  pairOK_exacto_of_box t15 t42 (bbox t15.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_15_43 : pairOK_exacto t15 t43 = true :=
  pairOK_exacto_of_box t15 t43 (bbox t15.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_15_44 : pairOK_exacto t15 t44 = true :=
  pairOK_exacto_of_box t15 t44 (bbox t15.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_15_45 : pairOK_exacto t15 t45 = true :=
  pairOK_exacto_of_box t15 t45 (bbox t15.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_15_46 : pairOK_exacto t15 t46 = true :=
  pairOK_exacto_of_box t15 t46 (bbox t15.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_15_47 : pairOK_exacto t15 t47 = true :=
  pairOK_exacto_of_box t15 t47 (bbox t15.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_15_48 : pairOK_exacto t15 t48 = true :=
  pairOK_exacto_of_box t15 t48 (bbox t15.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_15_49 : pairOK_exacto t15 t49 = true :=
  pairOK_exacto_of_box t15 t49 (bbox t15.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_15_50 : pairOK_exacto t15 t50 = true :=
  pairOK_exacto_of_box t15 t50 (bbox t15.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_15_51 : pairOK_exacto t15 t51 = true :=
  pairOK_exacto_of_box t15 t51 (bbox t15.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_15_52 : pairOK_exacto t15 t52 = true :=
  pairOK_exacto_of_box t15 t52 (bbox t15.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_15_53 : pairOK_exacto t15 t53 = true :=
  pairOK_exacto_of_box t15 t53 (bbox t15.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_15_54 : pairOK_exacto t15 t54 = true :=
  pairOK_exacto_of_box t15 t54 (bbox t15.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_15_55 : pairOK_exacto t15 t55 = true :=
  pairOK_exacto_of_box t15 t55 (bbox t15.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_15_56 : pairOK_exacto t15 t56 = true :=
  pairOK_exacto_of_box t15 t56 (bbox t15.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_15_57 : pairOK_exacto t15 t57 = true :=
  pairOK_exacto_of_box t15 t57 (bbox t15.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_15_58 : pairOK_exacto t15 t58 = true :=
  pairOK_exacto_of_box t15 t58 (bbox t15.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_15_59 : pairOK_exacto t15 t59 = true :=
  pairOK_exacto_of_box t15 t59 (bbox t15.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_15_60 : pairOK_exacto t15 t60 = true :=
  pairOK_exacto_of_box t15 t60 (bbox t15.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_15_61 : pairOK_exacto t15 t61 = true :=
  pairOK_exacto_of_box t15 t61 (bbox t15.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_15_62 : pairOK_exacto t15 t62 = true :=
  pairOK_exacto_of_box t15 t62 (bbox t15.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_15_63 : pairOK_exacto t15 t63 = true :=
  pairOK_exacto_of_box t15 t63 (bbox t15.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_15_64 : pairOK_exacto t15 t64 = true :=
  pairOK_exacto_of_box t15 t64 (bbox t15.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_15_65 : pairOK_exacto t15 t65 = true :=
  pairOK_exacto_of_box t15 t65 (bbox t15.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_15_66 : pairOK_exacto t15 t66 = true :=
  pairOK_exacto_of_box t15 t66 (bbox t15.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_15_67 : pairOK_exacto t15 t67 = true :=
  pairOK_exacto_of_box t15 t67 (bbox t15.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_15_68 : pairOK_exacto t15 t68 = true :=
  pairOK_exacto_of_box t15 t68 (bbox t15.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_15_69 : pairOK_exacto t15 t69 = true :=
  pairOK_exacto_of_box t15 t69 (bbox t15.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_15_70 : pairOK_exacto t15 t70 = true :=
  pairOK_exacto_of_box t15 t70 (bbox t15.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_15_71 : pairOK_exacto t15 t71 = true :=
  pairOK_exacto_of_box t15 t71 (bbox t15.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_15_72 : pairOK_exacto t15 t72 = true :=
  pairOK_exacto_of_box t15 t72 (bbox t15.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_15_73 : pairOK_exacto t15 t73 = true :=
  pairOK_exacto_of_box t15 t73 (bbox t15.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_15_74 : pairOK_exacto t15 t74 = true :=
  pairOK_exacto_of_box t15 t74 (bbox t15.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_15_75 : pairOK_exacto t15 t75 = true :=
  pairOK_exacto_of_edges t15 t75 (bbox t15.verts) (bbox t75.verts) rfl rfl (by
    rw [par_15_75]
    simp [colf_15_75])
theorem exacto_15_76 : pairOK_exacto t15 t76 = true :=
  pairOK_exacto_of_edges t15 t76 (bbox t15.verts) (bbox t76.verts) rfl rfl (by
    rw [par_15_76]
    simp [colf_15_76])
theorem exacto_16_0 : pairOK_exacto t16 t0 = true :=
  pairOK_exacto_of_box t16 t0 (bbox t16.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_16_1 : pairOK_exacto t16 t1 = true :=
  pairOK_exacto_of_box t16 t1 (bbox t16.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_16_2 : pairOK_exacto t16 t2 = true :=
  pairOK_exacto_of_box t16 t2 (bbox t16.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_16_3 : pairOK_exacto t16 t3 = true :=
  pairOK_exacto_of_box t16 t3 (bbox t16.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_16_4 : pairOK_exacto t16 t4 = true :=
  pairOK_exacto_of_box t16 t4 (bbox t16.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_16_5 : pairOK_exacto t16 t5 = true :=
  pairOK_exacto_of_box t16 t5 (bbox t16.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_16_6 : pairOK_exacto t16 t6 = true :=
  pairOK_exacto_of_box t16 t6 (bbox t16.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_16_7 : pairOK_exacto t16 t7 = true :=
  pairOK_exacto_of_box t16 t7 (bbox t16.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_16_8 : pairOK_exacto t16 t8 = true :=
  pairOK_exacto_of_box t16 t8 (bbox t16.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_16_9 : pairOK_exacto t16 t9 = true :=
  pairOK_exacto_of_box t16 t9 (bbox t16.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_16_10 : pairOK_exacto t16 t10 = true :=
  pairOK_exacto_of_box t16 t10 (bbox t16.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_16_11 : pairOK_exacto t16 t11 = true :=
  pairOK_exacto_of_box t16 t11 (bbox t16.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_16_12 : pairOK_exacto t16 t12 = true :=
  pairOK_exacto_of_edges t16 t12 (bbox t16.verts) (bbox t12.verts) rfl rfl (by
    rw [pairOK_comm, par_12_16]
    simp [colf_16_12])
theorem exacto_16_13 : pairOK_exacto t16 t13 = true :=
  pairOK_exacto_of_box t16 t13 (bbox t16.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_16_14 : pairOK_exacto t16 t14 = true :=
  pairOK_exacto_of_edges t16 t14 (bbox t16.verts) (bbox t14.verts) rfl rfl (by
    rw [pairOK_comm, par_14_16]
    simp [colf_16_14])
theorem exacto_16_15 : pairOK_exacto t16 t15 = true :=
  pairOK_exacto_of_edges t16 t15 (bbox t16.verts) (bbox t15.verts) rfl rfl (by
    rw [pairOK_comm, par_15_16]
    simp [colf_16_15])
theorem exacto_16_17 : pairOK_exacto t16 t17 = true :=
  pairOK_exacto_of_edges t16 t17 (bbox t16.verts) (bbox t17.verts) rfl rfl (by
    rw [par_16_17]
    simp [colf_16_17])
theorem exacto_16_18 : pairOK_exacto t16 t18 = true :=
  pairOK_exacto_of_box t16 t18 (bbox t16.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_16_19 : pairOK_exacto t16 t19 = true :=
  pairOK_exacto_of_box t16 t19 (bbox t16.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_16_20 : pairOK_exacto t16 t20 = true :=
  pairOK_exacto_of_box t16 t20 (bbox t16.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_16_21 : pairOK_exacto t16 t21 = true :=
  pairOK_exacto_of_box t16 t21 (bbox t16.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_16_22 : pairOK_exacto t16 t22 = true :=
  pairOK_exacto_of_box t16 t22 (bbox t16.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_16_23 : pairOK_exacto t16 t23 = true :=
  pairOK_exacto_of_box t16 t23 (bbox t16.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_16_24 : pairOK_exacto t16 t24 = true :=
  pairOK_exacto_of_box t16 t24 (bbox t16.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_16_25 : pairOK_exacto t16 t25 = true :=
  pairOK_exacto_of_box t16 t25 (bbox t16.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_16_26 : pairOK_exacto t16 t26 = true :=
  pairOK_exacto_of_box t16 t26 (bbox t16.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_16_27 : pairOK_exacto t16 t27 = true :=
  pairOK_exacto_of_box t16 t27 (bbox t16.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_16_28 : pairOK_exacto t16 t28 = true :=
  pairOK_exacto_of_box t16 t28 (bbox t16.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_16_29 : pairOK_exacto t16 t29 = true :=
  pairOK_exacto_of_box t16 t29 (bbox t16.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_16_30 : pairOK_exacto t16 t30 = true :=
  pairOK_exacto_of_box t16 t30 (bbox t16.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_16_31 : pairOK_exacto t16 t31 = true :=
  pairOK_exacto_of_box t16 t31 (bbox t16.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_16_32 : pairOK_exacto t16 t32 = true :=
  pairOK_exacto_of_box t16 t32 (bbox t16.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_16_33 : pairOK_exacto t16 t33 = true :=
  pairOK_exacto_of_box t16 t33 (bbox t16.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_16_34 : pairOK_exacto t16 t34 = true :=
  pairOK_exacto_of_box t16 t34 (bbox t16.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_16_35 : pairOK_exacto t16 t35 = true :=
  pairOK_exacto_of_box t16 t35 (bbox t16.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_16_36 : pairOK_exacto t16 t36 = true :=
  pairOK_exacto_of_box t16 t36 (bbox t16.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_16_37 : pairOK_exacto t16 t37 = true :=
  pairOK_exacto_of_box t16 t37 (bbox t16.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_16_38 : pairOK_exacto t16 t38 = true :=
  pairOK_exacto_of_box t16 t38 (bbox t16.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_16_39 : pairOK_exacto t16 t39 = true :=
  pairOK_exacto_of_box t16 t39 (bbox t16.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_16_40 : pairOK_exacto t16 t40 = true :=
  pairOK_exacto_of_box t16 t40 (bbox t16.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_16_41 : pairOK_exacto t16 t41 = true :=
  pairOK_exacto_of_box t16 t41 (bbox t16.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_16_42 : pairOK_exacto t16 t42 = true :=
  pairOK_exacto_of_box t16 t42 (bbox t16.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_16_43 : pairOK_exacto t16 t43 = true :=
  pairOK_exacto_of_box t16 t43 (bbox t16.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_16_44 : pairOK_exacto t16 t44 = true :=
  pairOK_exacto_of_box t16 t44 (bbox t16.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_16_45 : pairOK_exacto t16 t45 = true :=
  pairOK_exacto_of_box t16 t45 (bbox t16.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_16_46 : pairOK_exacto t16 t46 = true :=
  pairOK_exacto_of_box t16 t46 (bbox t16.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_16_47 : pairOK_exacto t16 t47 = true :=
  pairOK_exacto_of_box t16 t47 (bbox t16.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_16_48 : pairOK_exacto t16 t48 = true :=
  pairOK_exacto_of_box t16 t48 (bbox t16.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_16_49 : pairOK_exacto t16 t49 = true :=
  pairOK_exacto_of_box t16 t49 (bbox t16.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_16_50 : pairOK_exacto t16 t50 = true :=
  pairOK_exacto_of_box t16 t50 (bbox t16.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_16_51 : pairOK_exacto t16 t51 = true :=
  pairOK_exacto_of_box t16 t51 (bbox t16.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_16_52 : pairOK_exacto t16 t52 = true :=
  pairOK_exacto_of_box t16 t52 (bbox t16.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_16_53 : pairOK_exacto t16 t53 = true :=
  pairOK_exacto_of_box t16 t53 (bbox t16.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_16_54 : pairOK_exacto t16 t54 = true :=
  pairOK_exacto_of_box t16 t54 (bbox t16.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_16_55 : pairOK_exacto t16 t55 = true :=
  pairOK_exacto_of_box t16 t55 (bbox t16.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_16_56 : pairOK_exacto t16 t56 = true :=
  pairOK_exacto_of_box t16 t56 (bbox t16.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_16_57 : pairOK_exacto t16 t57 = true :=
  pairOK_exacto_of_box t16 t57 (bbox t16.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_16_58 : pairOK_exacto t16 t58 = true :=
  pairOK_exacto_of_edges t16 t58 (bbox t16.verts) (bbox t58.verts) rfl rfl (by
    rw [par_16_58]
    simp [colf_16_58])
theorem exacto_16_59 : pairOK_exacto t16 t59 = true :=
  pairOK_exacto_of_box t16 t59 (bbox t16.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_16_60 : pairOK_exacto t16 t60 = true :=
  pairOK_exacto_of_edges t16 t60 (bbox t16.verts) (bbox t60.verts) rfl rfl (by
    rw [par_16_60]
    simp [colf_16_60])
theorem exacto_16_61 : pairOK_exacto t16 t61 = true :=
  pairOK_exacto_of_edges t16 t61 (bbox t16.verts) (bbox t61.verts) rfl rfl (by
    rw [par_16_61]
    simp [colf_16_61])
theorem exacto_16_62 : pairOK_exacto t16 t62 = true :=
  pairOK_exacto_of_box t16 t62 (bbox t16.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_16_63 : pairOK_exacto t16 t63 = true :=
  pairOK_exacto_of_box t16 t63 (bbox t16.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_16_64 : pairOK_exacto t16 t64 = true :=
  pairOK_exacto_of_box t16 t64 (bbox t16.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_16_65 : pairOK_exacto t16 t65 = true :=
  pairOK_exacto_of_box t16 t65 (bbox t16.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_16_66 : pairOK_exacto t16 t66 = true :=
  pairOK_exacto_of_box t16 t66 (bbox t16.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_16_67 : pairOK_exacto t16 t67 = true :=
  pairOK_exacto_of_box t16 t67 (bbox t16.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_16_68 : pairOK_exacto t16 t68 = true :=
  pairOK_exacto_of_box t16 t68 (bbox t16.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_16_69 : pairOK_exacto t16 t69 = true :=
  pairOK_exacto_of_box t16 t69 (bbox t16.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_16_70 : pairOK_exacto t16 t70 = true :=
  pairOK_exacto_of_box t16 t70 (bbox t16.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_16_71 : pairOK_exacto t16 t71 = true :=
  pairOK_exacto_of_box t16 t71 (bbox t16.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_16_72 : pairOK_exacto t16 t72 = true :=
  pairOK_exacto_of_box t16 t72 (bbox t16.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_16_73 : pairOK_exacto t16 t73 = true :=
  pairOK_exacto_of_box t16 t73 (bbox t16.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_16_74 : pairOK_exacto t16 t74 = true :=
  pairOK_exacto_of_box t16 t74 (bbox t16.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_16_75 : pairOK_exacto t16 t75 = true :=
  pairOK_exacto_of_box t16 t75 (bbox t16.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_16_76 : pairOK_exacto t16 t76 = true :=
  pairOK_exacto_of_box t16 t76 (bbox t16.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_17_0 : pairOK_exacto t17 t0 = true :=
  pairOK_exacto_of_box t17 t0 (bbox t17.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_17_1 : pairOK_exacto t17 t1 = true :=
  pairOK_exacto_of_box t17 t1 (bbox t17.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_17_2 : pairOK_exacto t17 t2 = true :=
  pairOK_exacto_of_box t17 t2 (bbox t17.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_17_3 : pairOK_exacto t17 t3 = true :=
  pairOK_exacto_of_box t17 t3 (bbox t17.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_17_4 : pairOK_exacto t17 t4 = true :=
  pairOK_exacto_of_box t17 t4 (bbox t17.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_17_5 : pairOK_exacto t17 t5 = true :=
  pairOK_exacto_of_box t17 t5 (bbox t17.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_17_6 : pairOK_exacto t17 t6 = true :=
  pairOK_exacto_of_box t17 t6 (bbox t17.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_17_7 : pairOK_exacto t17 t7 = true :=
  pairOK_exacto_of_box t17 t7 (bbox t17.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_17_8 : pairOK_exacto t17 t8 = true :=
  pairOK_exacto_of_box t17 t8 (bbox t17.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_17_9 : pairOK_exacto t17 t9 = true :=
  pairOK_exacto_of_box t17 t9 (bbox t17.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_17_10 : pairOK_exacto t17 t10 = true :=
  pairOK_exacto_of_box t17 t10 (bbox t17.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_17_11 : pairOK_exacto t17 t11 = true :=
  pairOK_exacto_of_box t17 t11 (bbox t17.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_17_12 : pairOK_exacto t17 t12 = true :=
  pairOK_exacto_of_edges t17 t12 (bbox t17.verts) (bbox t12.verts) rfl rfl (by
    rw [pairOK_comm, par_12_17]
    simp [colf_17_12])
theorem exacto_17_13 : pairOK_exacto t17 t13 = true :=
  pairOK_exacto_of_box t17 t13 (bbox t17.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_17_14 : pairOK_exacto t17 t14 = true :=
  pairOK_exacto_of_edges t17 t14 (bbox t17.verts) (bbox t14.verts) rfl rfl (by
    rw [pairOK_comm, par_14_17]
    simp [colf_17_14])
theorem exacto_17_15 : pairOK_exacto t17 t15 = true :=
  pairOK_exacto_of_edges t17 t15 (bbox t17.verts) (bbox t15.verts) rfl rfl (by
    rw [pairOK_comm, par_15_17]
    simp [colf_17_15])
theorem exacto_17_16 : pairOK_exacto t17 t16 = true :=
  pairOK_exacto_of_edges t17 t16 (bbox t17.verts) (bbox t16.verts) rfl rfl (by
    rw [pairOK_comm, par_16_17]
    simp [colf_17_16])
theorem exacto_17_18 : pairOK_exacto t17 t18 = true :=
  pairOK_exacto_of_box t17 t18 (bbox t17.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_17_19 : pairOK_exacto t17 t19 = true :=
  pairOK_exacto_of_box t17 t19 (bbox t17.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_17_20 : pairOK_exacto t17 t20 = true :=
  pairOK_exacto_of_box t17 t20 (bbox t17.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_17_21 : pairOK_exacto t17 t21 = true :=
  pairOK_exacto_of_box t17 t21 (bbox t17.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_17_22 : pairOK_exacto t17 t22 = true :=
  pairOK_exacto_of_box t17 t22 (bbox t17.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_17_23 : pairOK_exacto t17 t23 = true :=
  pairOK_exacto_of_box t17 t23 (bbox t17.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_17_24 : pairOK_exacto t17 t24 = true :=
  pairOK_exacto_of_box t17 t24 (bbox t17.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_17_25 : pairOK_exacto t17 t25 = true :=
  pairOK_exacto_of_box t17 t25 (bbox t17.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_17_26 : pairOK_exacto t17 t26 = true :=
  pairOK_exacto_of_box t17 t26 (bbox t17.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_17_27 : pairOK_exacto t17 t27 = true :=
  pairOK_exacto_of_box t17 t27 (bbox t17.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_17_28 : pairOK_exacto t17 t28 = true :=
  pairOK_exacto_of_box t17 t28 (bbox t17.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_17_29 : pairOK_exacto t17 t29 = true :=
  pairOK_exacto_of_box t17 t29 (bbox t17.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_17_30 : pairOK_exacto t17 t30 = true :=
  pairOK_exacto_of_box t17 t30 (bbox t17.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_17_31 : pairOK_exacto t17 t31 = true :=
  pairOK_exacto_of_box t17 t31 (bbox t17.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_17_32 : pairOK_exacto t17 t32 = true :=
  pairOK_exacto_of_box t17 t32 (bbox t17.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_17_33 : pairOK_exacto t17 t33 = true :=
  pairOK_exacto_of_box t17 t33 (bbox t17.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_17_34 : pairOK_exacto t17 t34 = true :=
  pairOK_exacto_of_box t17 t34 (bbox t17.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_17_35 : pairOK_exacto t17 t35 = true :=
  pairOK_exacto_of_box t17 t35 (bbox t17.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_17_36 : pairOK_exacto t17 t36 = true :=
  pairOK_exacto_of_box t17 t36 (bbox t17.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_17_37 : pairOK_exacto t17 t37 = true :=
  pairOK_exacto_of_box t17 t37 (bbox t17.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_17_38 : pairOK_exacto t17 t38 = true :=
  pairOK_exacto_of_box t17 t38 (bbox t17.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_17_39 : pairOK_exacto t17 t39 = true :=
  pairOK_exacto_of_box t17 t39 (bbox t17.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_17_40 : pairOK_exacto t17 t40 = true :=
  pairOK_exacto_of_box t17 t40 (bbox t17.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_17_41 : pairOK_exacto t17 t41 = true :=
  pairOK_exacto_of_box t17 t41 (bbox t17.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_17_42 : pairOK_exacto t17 t42 = true :=
  pairOK_exacto_of_box t17 t42 (bbox t17.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_17_43 : pairOK_exacto t17 t43 = true :=
  pairOK_exacto_of_box t17 t43 (bbox t17.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_17_44 : pairOK_exacto t17 t44 = true :=
  pairOK_exacto_of_box t17 t44 (bbox t17.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_17_45 : pairOK_exacto t17 t45 = true :=
  pairOK_exacto_of_box t17 t45 (bbox t17.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_17_46 : pairOK_exacto t17 t46 = true :=
  pairOK_exacto_of_box t17 t46 (bbox t17.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_17_47 : pairOK_exacto t17 t47 = true :=
  pairOK_exacto_of_box t17 t47 (bbox t17.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_17_48 : pairOK_exacto t17 t48 = true :=
  pairOK_exacto_of_box t17 t48 (bbox t17.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_17_49 : pairOK_exacto t17 t49 = true :=
  pairOK_exacto_of_box t17 t49 (bbox t17.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_17_50 : pairOK_exacto t17 t50 = true :=
  pairOK_exacto_of_box t17 t50 (bbox t17.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_17_51 : pairOK_exacto t17 t51 = true :=
  pairOK_exacto_of_box t17 t51 (bbox t17.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_17_52 : pairOK_exacto t17 t52 = true :=
  pairOK_exacto_of_box t17 t52 (bbox t17.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_17_53 : pairOK_exacto t17 t53 = true :=
  pairOK_exacto_of_box t17 t53 (bbox t17.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_17_54 : pairOK_exacto t17 t54 = true :=
  pairOK_exacto_of_box t17 t54 (bbox t17.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_17_55 : pairOK_exacto t17 t55 = true :=
  pairOK_exacto_of_box t17 t55 (bbox t17.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_17_56 : pairOK_exacto t17 t56 = true :=
  pairOK_exacto_of_box t17 t56 (bbox t17.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_17_57 : pairOK_exacto t17 t57 = true :=
  pairOK_exacto_of_box t17 t57 (bbox t17.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_17_58 : pairOK_exacto t17 t58 = true :=
  pairOK_exacto_of_box t17 t58 (bbox t17.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_17_59 : pairOK_exacto t17 t59 = true :=
  pairOK_exacto_of_box t17 t59 (bbox t17.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_17_60 : pairOK_exacto t17 t60 = true :=
  pairOK_exacto_of_box t17 t60 (bbox t17.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_17_61 : pairOK_exacto t17 t61 = true :=
  pairOK_exacto_of_box t17 t61 (bbox t17.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_17_62 : pairOK_exacto t17 t62 = true :=
  pairOK_exacto_of_box t17 t62 (bbox t17.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_17_63 : pairOK_exacto t17 t63 = true :=
  pairOK_exacto_of_box t17 t63 (bbox t17.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_17_64 : pairOK_exacto t17 t64 = true :=
  pairOK_exacto_of_box t17 t64 (bbox t17.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_17_65 : pairOK_exacto t17 t65 = true :=
  pairOK_exacto_of_box t17 t65 (bbox t17.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_17_66 : pairOK_exacto t17 t66 = true :=
  pairOK_exacto_of_box t17 t66 (bbox t17.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_17_67 : pairOK_exacto t17 t67 = true :=
  pairOK_exacto_of_box t17 t67 (bbox t17.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_17_68 : pairOK_exacto t17 t68 = true :=
  pairOK_exacto_of_box t17 t68 (bbox t17.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_17_69 : pairOK_exacto t17 t69 = true :=
  pairOK_exacto_of_box t17 t69 (bbox t17.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_17_70 : pairOK_exacto t17 t70 = true :=
  pairOK_exacto_of_box t17 t70 (bbox t17.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_17_71 : pairOK_exacto t17 t71 = true :=
  pairOK_exacto_of_box t17 t71 (bbox t17.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_17_72 : pairOK_exacto t17 t72 = true :=
  pairOK_exacto_of_box t17 t72 (bbox t17.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_17_73 : pairOK_exacto t17 t73 = true :=
  pairOK_exacto_of_box t17 t73 (bbox t17.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_17_74 : pairOK_exacto t17 t74 = true :=
  pairOK_exacto_of_box t17 t74 (bbox t17.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_17_75 : pairOK_exacto t17 t75 = true :=
  pairOK_exacto_of_box t17 t75 (bbox t17.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_17_76 : pairOK_exacto t17 t76 = true :=
  pairOK_exacto_of_box t17 t76 (bbox t17.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_18_0 : pairOK_exacto t18 t0 = true :=
  pairOK_exacto_of_edges t18 t0 (bbox t18.verts) (bbox t0.verts) rfl rfl (by
    rw [pairOK_comm, par_0_18]
    simp [colf_18_0])
theorem exacto_18_1 : pairOK_exacto t18 t1 = true :=
  pairOK_exacto_of_box t18 t1 (bbox t18.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_18_2 : pairOK_exacto t18 t2 = true :=
  pairOK_exacto_of_box t18 t2 (bbox t18.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_18_3 : pairOK_exacto t18 t3 = true :=
  pairOK_exacto_of_box t18 t3 (bbox t18.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_18_4 : pairOK_exacto t18 t4 = true :=
  pairOK_exacto_of_box t18 t4 (bbox t18.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_18_5 : pairOK_exacto t18 t5 = true :=
  pairOK_exacto_of_box t18 t5 (bbox t18.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_18_6 : pairOK_exacto t18 t6 = true :=
  pairOK_exacto_of_box t18 t6 (bbox t18.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_18_7 : pairOK_exacto t18 t7 = true :=
  pairOK_exacto_of_box t18 t7 (bbox t18.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_18_8 : pairOK_exacto t18 t8 = true :=
  pairOK_exacto_of_box t18 t8 (bbox t18.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_18_9 : pairOK_exacto t18 t9 = true :=
  pairOK_exacto_of_box t18 t9 (bbox t18.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_18_10 : pairOK_exacto t18 t10 = true :=
  pairOK_exacto_of_box t18 t10 (bbox t18.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_18_11 : pairOK_exacto t18 t11 = true :=
  pairOK_exacto_of_box t18 t11 (bbox t18.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_18_12 : pairOK_exacto t18 t12 = true :=
  pairOK_exacto_of_box t18 t12 (bbox t18.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_18_13 : pairOK_exacto t18 t13 = true :=
  pairOK_exacto_of_box t18 t13 (bbox t18.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_18_14 : pairOK_exacto t18 t14 = true :=
  pairOK_exacto_of_box t18 t14 (bbox t18.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_18_15 : pairOK_exacto t18 t15 = true :=
  pairOK_exacto_of_box t18 t15 (bbox t18.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_18_16 : pairOK_exacto t18 t16 = true :=
  pairOK_exacto_of_box t18 t16 (bbox t18.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_18_17 : pairOK_exacto t18 t17 = true :=
  pairOK_exacto_of_box t18 t17 (bbox t18.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_18_19 : pairOK_exacto t18 t19 = true :=
  pairOK_exacto_of_edges t18 t19 (bbox t18.verts) (bbox t19.verts) rfl rfl (by
    rw [par_18_19]
    simp [colf_18_19])
theorem exacto_18_20 : pairOK_exacto t18 t20 = true :=
  pairOK_exacto_of_box t18 t20 (bbox t18.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_18_21 : pairOK_exacto t18 t21 = true :=
  pairOK_exacto_of_box t18 t21 (bbox t18.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_18_22 : pairOK_exacto t18 t22 = true :=
  pairOK_exacto_of_box t18 t22 (bbox t18.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_18_23 : pairOK_exacto t18 t23 = true :=
  pairOK_exacto_of_box t18 t23 (bbox t18.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_18_24 : pairOK_exacto t18 t24 = true :=
  pairOK_exacto_of_box t18 t24 (bbox t18.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_18_25 : pairOK_exacto t18 t25 = true :=
  pairOK_exacto_of_box t18 t25 (bbox t18.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_18_26 : pairOK_exacto t18 t26 = true :=
  pairOK_exacto_of_box t18 t26 (bbox t18.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_18_27 : pairOK_exacto t18 t27 = true :=
  pairOK_exacto_of_box t18 t27 (bbox t18.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_18_28 : pairOK_exacto t18 t28 = true :=
  pairOK_exacto_of_box t18 t28 (bbox t18.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_18_29 : pairOK_exacto t18 t29 = true :=
  pairOK_exacto_of_box t18 t29 (bbox t18.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_18_30 : pairOK_exacto t18 t30 = true :=
  pairOK_exacto_of_box t18 t30 (bbox t18.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_18_31 : pairOK_exacto t18 t31 = true :=
  pairOK_exacto_of_box t18 t31 (bbox t18.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_18_32 : pairOK_exacto t18 t32 = true :=
  pairOK_exacto_of_box t18 t32 (bbox t18.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_18_33 : pairOK_exacto t18 t33 = true :=
  pairOK_exacto_of_box t18 t33 (bbox t18.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_18_34 : pairOK_exacto t18 t34 = true :=
  pairOK_exacto_of_box t18 t34 (bbox t18.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_18_35 : pairOK_exacto t18 t35 = true :=
  pairOK_exacto_of_box t18 t35 (bbox t18.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_18_36 : pairOK_exacto t18 t36 = true :=
  pairOK_exacto_of_box t18 t36 (bbox t18.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_18_37 : pairOK_exacto t18 t37 = true :=
  pairOK_exacto_of_box t18 t37 (bbox t18.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_18_38 : pairOK_exacto t18 t38 = true :=
  pairOK_exacto_of_box t18 t38 (bbox t18.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_18_39 : pairOK_exacto t18 t39 = true :=
  pairOK_exacto_of_box t18 t39 (bbox t18.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_18_40 : pairOK_exacto t18 t40 = true :=
  pairOK_exacto_of_box t18 t40 (bbox t18.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_18_41 : pairOK_exacto t18 t41 = true :=
  pairOK_exacto_of_box t18 t41 (bbox t18.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_18_42 : pairOK_exacto t18 t42 = true :=
  pairOK_exacto_of_box t18 t42 (bbox t18.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_18_43 : pairOK_exacto t18 t43 = true :=
  pairOK_exacto_of_box t18 t43 (bbox t18.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_18_44 : pairOK_exacto t18 t44 = true :=
  pairOK_exacto_of_box t18 t44 (bbox t18.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_18_45 : pairOK_exacto t18 t45 = true :=
  pairOK_exacto_of_box t18 t45 (bbox t18.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_18_46 : pairOK_exacto t18 t46 = true :=
  pairOK_exacto_of_box t18 t46 (bbox t18.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_18_47 : pairOK_exacto t18 t47 = true :=
  pairOK_exacto_of_box t18 t47 (bbox t18.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_18_48 : pairOK_exacto t18 t48 = true :=
  pairOK_exacto_of_box t18 t48 (bbox t18.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_18_49 : pairOK_exacto t18 t49 = true :=
  pairOK_exacto_of_box t18 t49 (bbox t18.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_18_50 : pairOK_exacto t18 t50 = true :=
  pairOK_exacto_of_box t18 t50 (bbox t18.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_18_51 : pairOK_exacto t18 t51 = true :=
  pairOK_exacto_of_box t18 t51 (bbox t18.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_18_52 : pairOK_exacto t18 t52 = true :=
  pairOK_exacto_of_box t18 t52 (bbox t18.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_18_53 : pairOK_exacto t18 t53 = true :=
  pairOK_exacto_of_box t18 t53 (bbox t18.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_18_54 : pairOK_exacto t18 t54 = true :=
  pairOK_exacto_of_box t18 t54 (bbox t18.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_18_55 : pairOK_exacto t18 t55 = true :=
  pairOK_exacto_of_box t18 t55 (bbox t18.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_18_56 : pairOK_exacto t18 t56 = true :=
  pairOK_exacto_of_box t18 t56 (bbox t18.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_18_57 : pairOK_exacto t18 t57 = true :=
  pairOK_exacto_of_box t18 t57 (bbox t18.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_18_58 : pairOK_exacto t18 t58 = true :=
  pairOK_exacto_of_box t18 t58 (bbox t18.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_18_59 : pairOK_exacto t18 t59 = true :=
  pairOK_exacto_of_box t18 t59 (bbox t18.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_18_60 : pairOK_exacto t18 t60 = true :=
  pairOK_exacto_of_box t18 t60 (bbox t18.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_18_61 : pairOK_exacto t18 t61 = true :=
  pairOK_exacto_of_box t18 t61 (bbox t18.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_18_62 : pairOK_exacto t18 t62 = true :=
  pairOK_exacto_of_box t18 t62 (bbox t18.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_18_63 : pairOK_exacto t18 t63 = true :=
  pairOK_exacto_of_box t18 t63 (bbox t18.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_18_64 : pairOK_exacto t18 t64 = true :=
  pairOK_exacto_of_box t18 t64 (bbox t18.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_18_65 : pairOK_exacto t18 t65 = true :=
  pairOK_exacto_of_box t18 t65 (bbox t18.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_18_66 : pairOK_exacto t18 t66 = true :=
  pairOK_exacto_of_box t18 t66 (bbox t18.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_18_67 : pairOK_exacto t18 t67 = true :=
  pairOK_exacto_of_box t18 t67 (bbox t18.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_18_68 : pairOK_exacto t18 t68 = true :=
  pairOK_exacto_of_box t18 t68 (bbox t18.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_18_69 : pairOK_exacto t18 t69 = true :=
  pairOK_exacto_of_box t18 t69 (bbox t18.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_18_70 : pairOK_exacto t18 t70 = true :=
  pairOK_exacto_of_box t18 t70 (bbox t18.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_18_71 : pairOK_exacto t18 t71 = true :=
  pairOK_exacto_of_box t18 t71 (bbox t18.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_18_72 : pairOK_exacto t18 t72 = true :=
  pairOK_exacto_of_box t18 t72 (bbox t18.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_18_73 : pairOK_exacto t18 t73 = true :=
  pairOK_exacto_of_box t18 t73 (bbox t18.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_18_74 : pairOK_exacto t18 t74 = true :=
  pairOK_exacto_of_box t18 t74 (bbox t18.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_18_75 : pairOK_exacto t18 t75 = true :=
  pairOK_exacto_of_box t18 t75 (bbox t18.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_18_76 : pairOK_exacto t18 t76 = true :=
  pairOK_exacto_of_box t18 t76 (bbox t18.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_19_0 : pairOK_exacto t19 t0 = true :=
  pairOK_exacto_of_edges t19 t0 (bbox t19.verts) (bbox t0.verts) rfl rfl (by
    rw [pairOK_comm, par_0_19]
    simp [colf_19_0])
theorem exacto_19_1 : pairOK_exacto t19 t1 = true :=
  pairOK_exacto_of_box t19 t1 (bbox t19.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_19_2 : pairOK_exacto t19 t2 = true :=
  pairOK_exacto_of_edges t19 t2 (bbox t19.verts) (bbox t2.verts) rfl rfl (by
    rw [pairOK_comm, par_2_19]
    simp [colf_19_2])
theorem exacto_19_3 : pairOK_exacto t19 t3 = true :=
  pairOK_exacto_of_edges t19 t3 (bbox t19.verts) (bbox t3.verts) rfl rfl (by
    rw [pairOK_comm, par_3_19]
    simp [colf_19_3])
theorem exacto_19_4 : pairOK_exacto t19 t4 = true :=
  pairOK_exacto_of_box t19 t4 (bbox t19.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_19_5 : pairOK_exacto t19 t5 = true :=
  pairOK_exacto_of_box t19 t5 (bbox t19.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_19_6 : pairOK_exacto t19 t6 = true :=
  pairOK_exacto_of_box t19 t6 (bbox t19.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_19_7 : pairOK_exacto t19 t7 = true :=
  pairOK_exacto_of_box t19 t7 (bbox t19.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_19_8 : pairOK_exacto t19 t8 = true :=
  pairOK_exacto_of_box t19 t8 (bbox t19.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_19_9 : pairOK_exacto t19 t9 = true :=
  pairOK_exacto_of_box t19 t9 (bbox t19.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_19_10 : pairOK_exacto t19 t10 = true :=
  pairOK_exacto_of_box t19 t10 (bbox t19.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_19_11 : pairOK_exacto t19 t11 = true :=
  pairOK_exacto_of_box t19 t11 (bbox t19.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_19_12 : pairOK_exacto t19 t12 = true :=
  pairOK_exacto_of_box t19 t12 (bbox t19.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_19_13 : pairOK_exacto t19 t13 = true :=
  pairOK_exacto_of_box t19 t13 (bbox t19.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_19_14 : pairOK_exacto t19 t14 = true :=
  pairOK_exacto_of_box t19 t14 (bbox t19.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_19_15 : pairOK_exacto t19 t15 = true :=
  pairOK_exacto_of_box t19 t15 (bbox t19.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_19_16 : pairOK_exacto t19 t16 = true :=
  pairOK_exacto_of_box t19 t16 (bbox t19.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_19_17 : pairOK_exacto t19 t17 = true :=
  pairOK_exacto_of_box t19 t17 (bbox t19.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_19_18 : pairOK_exacto t19 t18 = true :=
  pairOK_exacto_of_edges t19 t18 (bbox t19.verts) (bbox t18.verts) rfl rfl (by
    rw [pairOK_comm, par_18_19]
    simp [colf_19_18])
theorem exacto_19_20 : pairOK_exacto t19 t20 = true :=
  pairOK_exacto_of_box t19 t20 (bbox t19.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_19_21 : pairOK_exacto t19 t21 = true :=
  pairOK_exacto_of_box t19 t21 (bbox t19.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_19_22 : pairOK_exacto t19 t22 = true :=
  pairOK_exacto_of_box t19 t22 (bbox t19.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_19_23 : pairOK_exacto t19 t23 = true :=
  pairOK_exacto_of_box t19 t23 (bbox t19.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_19_24 : pairOK_exacto t19 t24 = true :=
  pairOK_exacto_of_box t19 t24 (bbox t19.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_19_25 : pairOK_exacto t19 t25 = true :=
  pairOK_exacto_of_box t19 t25 (bbox t19.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_19_26 : pairOK_exacto t19 t26 = true :=
  pairOK_exacto_of_box t19 t26 (bbox t19.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_19_27 : pairOK_exacto t19 t27 = true :=
  pairOK_exacto_of_box t19 t27 (bbox t19.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_19_28 : pairOK_exacto t19 t28 = true :=
  pairOK_exacto_of_box t19 t28 (bbox t19.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_19_29 : pairOK_exacto t19 t29 = true :=
  pairOK_exacto_of_box t19 t29 (bbox t19.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_19_30 : pairOK_exacto t19 t30 = true :=
  pairOK_exacto_of_box t19 t30 (bbox t19.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_19_31 : pairOK_exacto t19 t31 = true :=
  pairOK_exacto_of_box t19 t31 (bbox t19.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_19_32 : pairOK_exacto t19 t32 = true :=
  pairOK_exacto_of_box t19 t32 (bbox t19.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_19_33 : pairOK_exacto t19 t33 = true :=
  pairOK_exacto_of_box t19 t33 (bbox t19.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_19_34 : pairOK_exacto t19 t34 = true :=
  pairOK_exacto_of_box t19 t34 (bbox t19.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_19_35 : pairOK_exacto t19 t35 = true :=
  pairOK_exacto_of_box t19 t35 (bbox t19.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_19_36 : pairOK_exacto t19 t36 = true :=
  pairOK_exacto_of_box t19 t36 (bbox t19.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_19_37 : pairOK_exacto t19 t37 = true :=
  pairOK_exacto_of_box t19 t37 (bbox t19.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_19_38 : pairOK_exacto t19 t38 = true :=
  pairOK_exacto_of_box t19 t38 (bbox t19.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_19_39 : pairOK_exacto t19 t39 = true :=
  pairOK_exacto_of_box t19 t39 (bbox t19.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_19_40 : pairOK_exacto t19 t40 = true :=
  pairOK_exacto_of_box t19 t40 (bbox t19.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_19_41 : pairOK_exacto t19 t41 = true :=
  pairOK_exacto_of_box t19 t41 (bbox t19.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_19_42 : pairOK_exacto t19 t42 = true :=
  pairOK_exacto_of_box t19 t42 (bbox t19.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_19_43 : pairOK_exacto t19 t43 = true :=
  pairOK_exacto_of_box t19 t43 (bbox t19.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_19_44 : pairOK_exacto t19 t44 = true :=
  pairOK_exacto_of_box t19 t44 (bbox t19.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_19_45 : pairOK_exacto t19 t45 = true :=
  pairOK_exacto_of_box t19 t45 (bbox t19.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_19_46 : pairOK_exacto t19 t46 = true :=
  pairOK_exacto_of_box t19 t46 (bbox t19.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_19_47 : pairOK_exacto t19 t47 = true :=
  pairOK_exacto_of_box t19 t47 (bbox t19.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_19_48 : pairOK_exacto t19 t48 = true :=
  pairOK_exacto_of_box t19 t48 (bbox t19.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_19_49 : pairOK_exacto t19 t49 = true :=
  pairOK_exacto_of_box t19 t49 (bbox t19.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_19_50 : pairOK_exacto t19 t50 = true :=
  pairOK_exacto_of_box t19 t50 (bbox t19.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_19_51 : pairOK_exacto t19 t51 = true :=
  pairOK_exacto_of_box t19 t51 (bbox t19.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_19_52 : pairOK_exacto t19 t52 = true :=
  pairOK_exacto_of_box t19 t52 (bbox t19.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_19_53 : pairOK_exacto t19 t53 = true :=
  pairOK_exacto_of_box t19 t53 (bbox t19.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_19_54 : pairOK_exacto t19 t54 = true :=
  pairOK_exacto_of_box t19 t54 (bbox t19.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_19_55 : pairOK_exacto t19 t55 = true :=
  pairOK_exacto_of_box t19 t55 (bbox t19.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_19_56 : pairOK_exacto t19 t56 = true :=
  pairOK_exacto_of_box t19 t56 (bbox t19.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_19_57 : pairOK_exacto t19 t57 = true :=
  pairOK_exacto_of_box t19 t57 (bbox t19.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_19_58 : pairOK_exacto t19 t58 = true :=
  pairOK_exacto_of_box t19 t58 (bbox t19.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_19_59 : pairOK_exacto t19 t59 = true :=
  pairOK_exacto_of_box t19 t59 (bbox t19.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_19_60 : pairOK_exacto t19 t60 = true :=
  pairOK_exacto_of_box t19 t60 (bbox t19.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_19_61 : pairOK_exacto t19 t61 = true :=
  pairOK_exacto_of_box t19 t61 (bbox t19.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_19_62 : pairOK_exacto t19 t62 = true :=
  pairOK_exacto_of_box t19 t62 (bbox t19.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_19_63 : pairOK_exacto t19 t63 = true :=
  pairOK_exacto_of_box t19 t63 (bbox t19.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_19_64 : pairOK_exacto t19 t64 = true :=
  pairOK_exacto_of_box t19 t64 (bbox t19.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_19_65 : pairOK_exacto t19 t65 = true :=
  pairOK_exacto_of_box t19 t65 (bbox t19.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_19_66 : pairOK_exacto t19 t66 = true :=
  pairOK_exacto_of_box t19 t66 (bbox t19.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_19_67 : pairOK_exacto t19 t67 = true :=
  pairOK_exacto_of_box t19 t67 (bbox t19.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_19_68 : pairOK_exacto t19 t68 = true :=
  pairOK_exacto_of_box t19 t68 (bbox t19.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_19_69 : pairOK_exacto t19 t69 = true :=
  pairOK_exacto_of_box t19 t69 (bbox t19.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_19_70 : pairOK_exacto t19 t70 = true :=
  pairOK_exacto_of_box t19 t70 (bbox t19.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_19_71 : pairOK_exacto t19 t71 = true :=
  pairOK_exacto_of_box t19 t71 (bbox t19.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_19_72 : pairOK_exacto t19 t72 = true :=
  pairOK_exacto_of_edges t19 t72 (bbox t19.verts) (bbox t72.verts) rfl rfl (by
    rw [par_19_72]
    simp [colf_19_72])
theorem exacto_19_73 : pairOK_exacto t19 t73 = true :=
  pairOK_exacto_of_box t19 t73 (bbox t19.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_19_74 : pairOK_exacto t19 t74 = true :=
  pairOK_exacto_of_box t19 t74 (bbox t19.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_19_75 : pairOK_exacto t19 t75 = true :=
  pairOK_exacto_of_box t19 t75 (bbox t19.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_19_76 : pairOK_exacto t19 t76 = true :=
  pairOK_exacto_of_box t19 t76 (bbox t19.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_20_0 : pairOK_exacto t20 t0 = true :=
  pairOK_exacto_of_box t20 t0 (bbox t20.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_20_1 : pairOK_exacto t20 t1 = true :=
  pairOK_exacto_of_box t20 t1 (bbox t20.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_20_2 : pairOK_exacto t20 t2 = true :=
  pairOK_exacto_of_box t20 t2 (bbox t20.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_20_3 : pairOK_exacto t20 t3 = true :=
  pairOK_exacto_of_box t20 t3 (bbox t20.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_20_4 : pairOK_exacto t20 t4 = true :=
  pairOK_exacto_of_box t20 t4 (bbox t20.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_20_5 : pairOK_exacto t20 t5 = true :=
  pairOK_exacto_of_box t20 t5 (bbox t20.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_20_6 : pairOK_exacto t20 t6 = true :=
  pairOK_exacto_of_edges t20 t6 (bbox t20.verts) (bbox t6.verts) rfl rfl (by
    rw [pairOK_comm, par_6_20]
    simp [colf_20_6])
theorem exacto_20_7 : pairOK_exacto t20 t7 = true :=
  pairOK_exacto_of_box t20 t7 (bbox t20.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_20_8 : pairOK_exacto t20 t8 = true :=
  pairOK_exacto_of_box t20 t8 (bbox t20.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_20_9 : pairOK_exacto t20 t9 = true :=
  pairOK_exacto_of_box t20 t9 (bbox t20.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_20_10 : pairOK_exacto t20 t10 = true :=
  pairOK_exacto_of_box t20 t10 (bbox t20.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_20_11 : pairOK_exacto t20 t11 = true :=
  pairOK_exacto_of_box t20 t11 (bbox t20.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_20_12 : pairOK_exacto t20 t12 = true :=
  pairOK_exacto_of_box t20 t12 (bbox t20.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_20_13 : pairOK_exacto t20 t13 = true :=
  pairOK_exacto_of_box t20 t13 (bbox t20.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_20_14 : pairOK_exacto t20 t14 = true :=
  pairOK_exacto_of_box t20 t14 (bbox t20.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_20_15 : pairOK_exacto t20 t15 = true :=
  pairOK_exacto_of_box t20 t15 (bbox t20.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_20_16 : pairOK_exacto t20 t16 = true :=
  pairOK_exacto_of_box t20 t16 (bbox t20.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_20_17 : pairOK_exacto t20 t17 = true :=
  pairOK_exacto_of_box t20 t17 (bbox t20.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_20_18 : pairOK_exacto t20 t18 = true :=
  pairOK_exacto_of_box t20 t18 (bbox t20.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_20_19 : pairOK_exacto t20 t19 = true :=
  pairOK_exacto_of_box t20 t19 (bbox t20.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_20_21 : pairOK_exacto t20 t21 = true :=
  pairOK_exacto_of_edges t20 t21 (bbox t20.verts) (bbox t21.verts) rfl rfl (by
    rw [par_20_21]
    simp [colf_20_21])
theorem exacto_20_22 : pairOK_exacto t20 t22 = true :=
  pairOK_exacto_of_box t20 t22 (bbox t20.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_20_23 : pairOK_exacto t20 t23 = true :=
  pairOK_exacto_of_box t20 t23 (bbox t20.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_20_24 : pairOK_exacto t20 t24 = true :=
  pairOK_exacto_of_box t20 t24 (bbox t20.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_20_25 : pairOK_exacto t20 t25 = true :=
  pairOK_exacto_of_box t20 t25 (bbox t20.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_20_26 : pairOK_exacto t20 t26 = true :=
  pairOK_exacto_of_box t20 t26 (bbox t20.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_20_27 : pairOK_exacto t20 t27 = true :=
  pairOK_exacto_of_box t20 t27 (bbox t20.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_20_28 : pairOK_exacto t20 t28 = true :=
  pairOK_exacto_of_box t20 t28 (bbox t20.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_20_29 : pairOK_exacto t20 t29 = true :=
  pairOK_exacto_of_box t20 t29 (bbox t20.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_20_30 : pairOK_exacto t20 t30 = true :=
  pairOK_exacto_of_box t20 t30 (bbox t20.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_20_31 : pairOK_exacto t20 t31 = true :=
  pairOK_exacto_of_box t20 t31 (bbox t20.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_20_32 : pairOK_exacto t20 t32 = true :=
  pairOK_exacto_of_box t20 t32 (bbox t20.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_20_33 : pairOK_exacto t20 t33 = true :=
  pairOK_exacto_of_box t20 t33 (bbox t20.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_20_34 : pairOK_exacto t20 t34 = true :=
  pairOK_exacto_of_box t20 t34 (bbox t20.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_20_35 : pairOK_exacto t20 t35 = true :=
  pairOK_exacto_of_box t20 t35 (bbox t20.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_20_36 : pairOK_exacto t20 t36 = true :=
  pairOK_exacto_of_box t20 t36 (bbox t20.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_20_37 : pairOK_exacto t20 t37 = true :=
  pairOK_exacto_of_box t20 t37 (bbox t20.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_20_38 : pairOK_exacto t20 t38 = true :=
  pairOK_exacto_of_box t20 t38 (bbox t20.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_20_39 : pairOK_exacto t20 t39 = true :=
  pairOK_exacto_of_box t20 t39 (bbox t20.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_20_40 : pairOK_exacto t20 t40 = true :=
  pairOK_exacto_of_box t20 t40 (bbox t20.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_20_41 : pairOK_exacto t20 t41 = true :=
  pairOK_exacto_of_box t20 t41 (bbox t20.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_20_42 : pairOK_exacto t20 t42 = true :=
  pairOK_exacto_of_box t20 t42 (bbox t20.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_20_43 : pairOK_exacto t20 t43 = true :=
  pairOK_exacto_of_box t20 t43 (bbox t20.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_20_44 : pairOK_exacto t20 t44 = true :=
  pairOK_exacto_of_box t20 t44 (bbox t20.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_20_45 : pairOK_exacto t20 t45 = true :=
  pairOK_exacto_of_box t20 t45 (bbox t20.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_20_46 : pairOK_exacto t20 t46 = true :=
  pairOK_exacto_of_box t20 t46 (bbox t20.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_20_47 : pairOK_exacto t20 t47 = true :=
  pairOK_exacto_of_box t20 t47 (bbox t20.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_20_48 : pairOK_exacto t20 t48 = true :=
  pairOK_exacto_of_box t20 t48 (bbox t20.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_20_49 : pairOK_exacto t20 t49 = true :=
  pairOK_exacto_of_box t20 t49 (bbox t20.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_20_50 : pairOK_exacto t20 t50 = true :=
  pairOK_exacto_of_box t20 t50 (bbox t20.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_20_51 : pairOK_exacto t20 t51 = true :=
  pairOK_exacto_of_box t20 t51 (bbox t20.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_20_52 : pairOK_exacto t20 t52 = true :=
  pairOK_exacto_of_box t20 t52 (bbox t20.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_20_53 : pairOK_exacto t20 t53 = true :=
  pairOK_exacto_of_box t20 t53 (bbox t20.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_20_54 : pairOK_exacto t20 t54 = true :=
  pairOK_exacto_of_box t20 t54 (bbox t20.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_20_55 : pairOK_exacto t20 t55 = true :=
  pairOK_exacto_of_box t20 t55 (bbox t20.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_20_56 : pairOK_exacto t20 t56 = true :=
  pairOK_exacto_of_box t20 t56 (bbox t20.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_20_57 : pairOK_exacto t20 t57 = true :=
  pairOK_exacto_of_box t20 t57 (bbox t20.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_20_58 : pairOK_exacto t20 t58 = true :=
  pairOK_exacto_of_box t20 t58 (bbox t20.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_20_59 : pairOK_exacto t20 t59 = true :=
  pairOK_exacto_of_box t20 t59 (bbox t20.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_20_60 : pairOK_exacto t20 t60 = true :=
  pairOK_exacto_of_box t20 t60 (bbox t20.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_20_61 : pairOK_exacto t20 t61 = true :=
  pairOK_exacto_of_box t20 t61 (bbox t20.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_20_62 : pairOK_exacto t20 t62 = true :=
  pairOK_exacto_of_box t20 t62 (bbox t20.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_20_63 : pairOK_exacto t20 t63 = true :=
  pairOK_exacto_of_box t20 t63 (bbox t20.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_20_64 : pairOK_exacto t20 t64 = true :=
  pairOK_exacto_of_box t20 t64 (bbox t20.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_20_65 : pairOK_exacto t20 t65 = true :=
  pairOK_exacto_of_box t20 t65 (bbox t20.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_20_66 : pairOK_exacto t20 t66 = true :=
  pairOK_exacto_of_box t20 t66 (bbox t20.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_20_67 : pairOK_exacto t20 t67 = true :=
  pairOK_exacto_of_box t20 t67 (bbox t20.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_20_68 : pairOK_exacto t20 t68 = true :=
  pairOK_exacto_of_box t20 t68 (bbox t20.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_20_69 : pairOK_exacto t20 t69 = true :=
  pairOK_exacto_of_box t20 t69 (bbox t20.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_20_70 : pairOK_exacto t20 t70 = true :=
  pairOK_exacto_of_box t20 t70 (bbox t20.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_20_71 : pairOK_exacto t20 t71 = true :=
  pairOK_exacto_of_box t20 t71 (bbox t20.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_20_72 : pairOK_exacto t20 t72 = true :=
  pairOK_exacto_of_box t20 t72 (bbox t20.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_20_73 : pairOK_exacto t20 t73 = true :=
  pairOK_exacto_of_box t20 t73 (bbox t20.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_20_74 : pairOK_exacto t20 t74 = true :=
  pairOK_exacto_of_box t20 t74 (bbox t20.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_20_75 : pairOK_exacto t20 t75 = true :=
  pairOK_exacto_of_box t20 t75 (bbox t20.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_20_76 : pairOK_exacto t20 t76 = true :=
  pairOK_exacto_of_box t20 t76 (bbox t20.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_21_0 : pairOK_exacto t21 t0 = true :=
  pairOK_exacto_of_box t21 t0 (bbox t21.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_21_1 : pairOK_exacto t21 t1 = true :=
  pairOK_exacto_of_box t21 t1 (bbox t21.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_21_2 : pairOK_exacto t21 t2 = true :=
  pairOK_exacto_of_box t21 t2 (bbox t21.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_21_3 : pairOK_exacto t21 t3 = true :=
  pairOK_exacto_of_box t21 t3 (bbox t21.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_21_4 : pairOK_exacto t21 t4 = true :=
  pairOK_exacto_of_box t21 t4 (bbox t21.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_21_5 : pairOK_exacto t21 t5 = true :=
  pairOK_exacto_of_box t21 t5 (bbox t21.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_21_6 : pairOK_exacto t21 t6 = true :=
  pairOK_exacto_of_edges t21 t6 (bbox t21.verts) (bbox t6.verts) rfl rfl (by
    rw [pairOK_comm, par_6_21]
    simp [colf_21_6])
theorem exacto_21_7 : pairOK_exacto t21 t7 = true :=
  pairOK_exacto_of_box t21 t7 (bbox t21.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_21_8 : pairOK_exacto t21 t8 = true :=
  pairOK_exacto_of_edges t21 t8 (bbox t21.verts) (bbox t8.verts) rfl rfl (by
    rw [pairOK_comm, par_8_21]
    simp [colf_21_8])
theorem exacto_21_9 : pairOK_exacto t21 t9 = true :=
  pairOK_exacto_of_edges t21 t9 (bbox t21.verts) (bbox t9.verts) rfl rfl (by
    rw [pairOK_comm, par_9_21]
    simp [colf_21_9])
theorem exacto_21_10 : pairOK_exacto t21 t10 = true :=
  pairOK_exacto_of_box t21 t10 (bbox t21.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_21_11 : pairOK_exacto t21 t11 = true :=
  pairOK_exacto_of_box t21 t11 (bbox t21.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_21_12 : pairOK_exacto t21 t12 = true :=
  pairOK_exacto_of_box t21 t12 (bbox t21.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_21_13 : pairOK_exacto t21 t13 = true :=
  pairOK_exacto_of_box t21 t13 (bbox t21.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_21_14 : pairOK_exacto t21 t14 = true :=
  pairOK_exacto_of_box t21 t14 (bbox t21.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_21_15 : pairOK_exacto t21 t15 = true :=
  pairOK_exacto_of_box t21 t15 (bbox t21.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_21_16 : pairOK_exacto t21 t16 = true :=
  pairOK_exacto_of_box t21 t16 (bbox t21.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_21_17 : pairOK_exacto t21 t17 = true :=
  pairOK_exacto_of_box t21 t17 (bbox t21.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_21_18 : pairOK_exacto t21 t18 = true :=
  pairOK_exacto_of_box t21 t18 (bbox t21.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_21_19 : pairOK_exacto t21 t19 = true :=
  pairOK_exacto_of_box t21 t19 (bbox t21.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_21_20 : pairOK_exacto t21 t20 = true :=
  pairOK_exacto_of_edges t21 t20 (bbox t21.verts) (bbox t20.verts) rfl rfl (by
    rw [pairOK_comm, par_20_21]
    simp [colf_21_20])
theorem exacto_21_22 : pairOK_exacto t21 t22 = true :=
  pairOK_exacto_of_box t21 t22 (bbox t21.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_21_23 : pairOK_exacto t21 t23 = true :=
  pairOK_exacto_of_box t21 t23 (bbox t21.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_21_24 : pairOK_exacto t21 t24 = true :=
  pairOK_exacto_of_box t21 t24 (bbox t21.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_21_25 : pairOK_exacto t21 t25 = true :=
  pairOK_exacto_of_box t21 t25 (bbox t21.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_21_26 : pairOK_exacto t21 t26 = true :=
  pairOK_exacto_of_box t21 t26 (bbox t21.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_21_27 : pairOK_exacto t21 t27 = true :=
  pairOK_exacto_of_box t21 t27 (bbox t21.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_21_28 : pairOK_exacto t21 t28 = true :=
  pairOK_exacto_of_box t21 t28 (bbox t21.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_21_29 : pairOK_exacto t21 t29 = true :=
  pairOK_exacto_of_box t21 t29 (bbox t21.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_21_30 : pairOK_exacto t21 t30 = true :=
  pairOK_exacto_of_box t21 t30 (bbox t21.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_21_31 : pairOK_exacto t21 t31 = true :=
  pairOK_exacto_of_box t21 t31 (bbox t21.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_21_32 : pairOK_exacto t21 t32 = true :=
  pairOK_exacto_of_box t21 t32 (bbox t21.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_21_33 : pairOK_exacto t21 t33 = true :=
  pairOK_exacto_of_box t21 t33 (bbox t21.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_21_34 : pairOK_exacto t21 t34 = true :=
  pairOK_exacto_of_box t21 t34 (bbox t21.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_21_35 : pairOK_exacto t21 t35 = true :=
  pairOK_exacto_of_box t21 t35 (bbox t21.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_21_36 : pairOK_exacto t21 t36 = true :=
  pairOK_exacto_of_box t21 t36 (bbox t21.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_21_37 : pairOK_exacto t21 t37 = true :=
  pairOK_exacto_of_box t21 t37 (bbox t21.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_21_38 : pairOK_exacto t21 t38 = true :=
  pairOK_exacto_of_box t21 t38 (bbox t21.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_21_39 : pairOK_exacto t21 t39 = true :=
  pairOK_exacto_of_box t21 t39 (bbox t21.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_21_40 : pairOK_exacto t21 t40 = true :=
  pairOK_exacto_of_box t21 t40 (bbox t21.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_21_41 : pairOK_exacto t21 t41 = true :=
  pairOK_exacto_of_box t21 t41 (bbox t21.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_21_42 : pairOK_exacto t21 t42 = true :=
  pairOK_exacto_of_box t21 t42 (bbox t21.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_21_43 : pairOK_exacto t21 t43 = true :=
  pairOK_exacto_of_box t21 t43 (bbox t21.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_21_44 : pairOK_exacto t21 t44 = true :=
  pairOK_exacto_of_box t21 t44 (bbox t21.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_21_45 : pairOK_exacto t21 t45 = true :=
  pairOK_exacto_of_box t21 t45 (bbox t21.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_21_46 : pairOK_exacto t21 t46 = true :=
  pairOK_exacto_of_box t21 t46 (bbox t21.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_21_47 : pairOK_exacto t21 t47 = true :=
  pairOK_exacto_of_box t21 t47 (bbox t21.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_21_48 : pairOK_exacto t21 t48 = true :=
  pairOK_exacto_of_box t21 t48 (bbox t21.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_21_49 : pairOK_exacto t21 t49 = true :=
  pairOK_exacto_of_box t21 t49 (bbox t21.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_21_50 : pairOK_exacto t21 t50 = true :=
  pairOK_exacto_of_box t21 t50 (bbox t21.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_21_51 : pairOK_exacto t21 t51 = true :=
  pairOK_exacto_of_box t21 t51 (bbox t21.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_21_52 : pairOK_exacto t21 t52 = true :=
  pairOK_exacto_of_box t21 t52 (bbox t21.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_21_53 : pairOK_exacto t21 t53 = true :=
  pairOK_exacto_of_box t21 t53 (bbox t21.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_21_54 : pairOK_exacto t21 t54 = true :=
  pairOK_exacto_of_box t21 t54 (bbox t21.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_21_55 : pairOK_exacto t21 t55 = true :=
  pairOK_exacto_of_box t21 t55 (bbox t21.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_21_56 : pairOK_exacto t21 t56 = true :=
  pairOK_exacto_of_box t21 t56 (bbox t21.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_21_57 : pairOK_exacto t21 t57 = true :=
  pairOK_exacto_of_box t21 t57 (bbox t21.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_21_58 : pairOK_exacto t21 t58 = true :=
  pairOK_exacto_of_box t21 t58 (bbox t21.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_21_59 : pairOK_exacto t21 t59 = true :=
  pairOK_exacto_of_box t21 t59 (bbox t21.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_21_60 : pairOK_exacto t21 t60 = true :=
  pairOK_exacto_of_box t21 t60 (bbox t21.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_21_61 : pairOK_exacto t21 t61 = true :=
  pairOK_exacto_of_box t21 t61 (bbox t21.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_21_62 : pairOK_exacto t21 t62 = true :=
  pairOK_exacto_of_box t21 t62 (bbox t21.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_21_63 : pairOK_exacto t21 t63 = true :=
  pairOK_exacto_of_box t21 t63 (bbox t21.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_21_64 : pairOK_exacto t21 t64 = true :=
  pairOK_exacto_of_box t21 t64 (bbox t21.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_21_65 : pairOK_exacto t21 t65 = true :=
  pairOK_exacto_of_box t21 t65 (bbox t21.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_21_66 : pairOK_exacto t21 t66 = true :=
  pairOK_exacto_of_box t21 t66 (bbox t21.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_21_67 : pairOK_exacto t21 t67 = true :=
  pairOK_exacto_of_box t21 t67 (bbox t21.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_21_68 : pairOK_exacto t21 t68 = true :=
  pairOK_exacto_of_box t21 t68 (bbox t21.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_21_69 : pairOK_exacto t21 t69 = true :=
  pairOK_exacto_of_box t21 t69 (bbox t21.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_21_70 : pairOK_exacto t21 t70 = true :=
  pairOK_exacto_of_box t21 t70 (bbox t21.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_21_71 : pairOK_exacto t21 t71 = true :=
  pairOK_exacto_of_box t21 t71 (bbox t21.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_21_72 : pairOK_exacto t21 t72 = true :=
  pairOK_exacto_of_box t21 t72 (bbox t21.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_21_73 : pairOK_exacto t21 t73 = true :=
  pairOK_exacto_of_box t21 t73 (bbox t21.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_21_74 : pairOK_exacto t21 t74 = true :=
  pairOK_exacto_of_box t21 t74 (bbox t21.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_21_75 : pairOK_exacto t21 t75 = true :=
  pairOK_exacto_of_box t21 t75 (bbox t21.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_21_76 : pairOK_exacto t21 t76 = true :=
  pairOK_exacto_of_box t21 t76 (bbox t21.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_22_0 : pairOK_exacto t22 t0 = true :=
  pairOK_exacto_of_box t22 t0 (bbox t22.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_22_1 : pairOK_exacto t22 t1 = true :=
  pairOK_exacto_of_box t22 t1 (bbox t22.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_22_2 : pairOK_exacto t22 t2 = true :=
  pairOK_exacto_of_box t22 t2 (bbox t22.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_22_3 : pairOK_exacto t22 t3 = true :=
  pairOK_exacto_of_box t22 t3 (bbox t22.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_22_4 : pairOK_exacto t22 t4 = true :=
  pairOK_exacto_of_box t22 t4 (bbox t22.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_22_5 : pairOK_exacto t22 t5 = true :=
  pairOK_exacto_of_box t22 t5 (bbox t22.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_22_6 : pairOK_exacto t22 t6 = true :=
  pairOK_exacto_of_box t22 t6 (bbox t22.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_22_7 : pairOK_exacto t22 t7 = true :=
  pairOK_exacto_of_box t22 t7 (bbox t22.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_22_8 : pairOK_exacto t22 t8 = true :=
  pairOK_exacto_of_box t22 t8 (bbox t22.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_22_9 : pairOK_exacto t22 t9 = true :=
  pairOK_exacto_of_box t22 t9 (bbox t22.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_22_10 : pairOK_exacto t22 t10 = true :=
  pairOK_exacto_of_edges t22 t10 (bbox t22.verts) (bbox t10.verts) rfl rfl (by
    rw [pairOK_comm, par_10_22]
    simp [colf_22_10])
theorem exacto_22_11 : pairOK_exacto t22 t11 = true :=
  pairOK_exacto_of_box t22 t11 (bbox t22.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_22_12 : pairOK_exacto t22 t12 = true :=
  pairOK_exacto_of_box t22 t12 (bbox t22.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_22_13 : pairOK_exacto t22 t13 = true :=
  pairOK_exacto_of_edges t22 t13 (bbox t22.verts) (bbox t13.verts) rfl rfl (by
    rw [pairOK_comm, par_13_22]
    simp [colf_22_13])
theorem exacto_22_14 : pairOK_exacto t22 t14 = true :=
  pairOK_exacto_of_box t22 t14 (bbox t22.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_22_15 : pairOK_exacto t22 t15 = true :=
  pairOK_exacto_of_box t22 t15 (bbox t22.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_22_16 : pairOK_exacto t22 t16 = true :=
  pairOK_exacto_of_box t22 t16 (bbox t22.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_22_17 : pairOK_exacto t22 t17 = true :=
  pairOK_exacto_of_box t22 t17 (bbox t22.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_22_18 : pairOK_exacto t22 t18 = true :=
  pairOK_exacto_of_box t22 t18 (bbox t22.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_22_19 : pairOK_exacto t22 t19 = true :=
  pairOK_exacto_of_box t22 t19 (bbox t22.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_22_20 : pairOK_exacto t22 t20 = true :=
  pairOK_exacto_of_box t22 t20 (bbox t22.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_22_21 : pairOK_exacto t22 t21 = true :=
  pairOK_exacto_of_box t22 t21 (bbox t22.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_22_23 : pairOK_exacto t22 t23 = true :=
  pairOK_exacto_of_edges t22 t23 (bbox t22.verts) (bbox t23.verts) rfl rfl (by
    rw [par_22_23]
    simp [colf_22_23])
theorem exacto_22_24 : pairOK_exacto t22 t24 = true :=
  pairOK_exacto_of_edges t22 t24 (bbox t22.verts) (bbox t24.verts) rfl rfl (by
    rw [par_22_24]
    simp [colf_22_24])
theorem exacto_22_25 : pairOK_exacto t22 t25 = true :=
  pairOK_exacto_of_edges t22 t25 (bbox t22.verts) (bbox t25.verts) rfl rfl (by
    rw [par_22_25]
    simp [colf_22_25])
theorem exacto_22_26 : pairOK_exacto t22 t26 = true :=
  pairOK_exacto_of_box t22 t26 (bbox t22.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_22_27 : pairOK_exacto t22 t27 = true :=
  pairOK_exacto_of_edges t22 t27 (bbox t22.verts) (bbox t27.verts) rfl rfl (by
    rw [par_22_27]
    simp [colf_22_27])
theorem exacto_22_28 : pairOK_exacto t22 t28 = true :=
  pairOK_exacto_of_box t22 t28 (bbox t22.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_22_29 : pairOK_exacto t22 t29 = true :=
  pairOK_exacto_of_box t22 t29 (bbox t22.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_22_30 : pairOK_exacto t22 t30 = true :=
  pairOK_exacto_of_box t22 t30 (bbox t22.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_22_31 : pairOK_exacto t22 t31 = true :=
  pairOK_exacto_of_box t22 t31 (bbox t22.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_22_32 : pairOK_exacto t22 t32 = true :=
  pairOK_exacto_of_box t22 t32 (bbox t22.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_22_33 : pairOK_exacto t22 t33 = true :=
  pairOK_exacto_of_box t22 t33 (bbox t22.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_22_34 : pairOK_exacto t22 t34 = true :=
  pairOK_exacto_of_box t22 t34 (bbox t22.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_22_35 : pairOK_exacto t22 t35 = true :=
  pairOK_exacto_of_box t22 t35 (bbox t22.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_22_36 : pairOK_exacto t22 t36 = true :=
  pairOK_exacto_of_box t22 t36 (bbox t22.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_22_37 : pairOK_exacto t22 t37 = true :=
  pairOK_exacto_of_box t22 t37 (bbox t22.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_22_38 : pairOK_exacto t22 t38 = true :=
  pairOK_exacto_of_box t22 t38 (bbox t22.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_22_39 : pairOK_exacto t22 t39 = true :=
  pairOK_exacto_of_box t22 t39 (bbox t22.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_22_40 : pairOK_exacto t22 t40 = true :=
  pairOK_exacto_of_box t22 t40 (bbox t22.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_22_41 : pairOK_exacto t22 t41 = true :=
  pairOK_exacto_of_box t22 t41 (bbox t22.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_22_42 : pairOK_exacto t22 t42 = true :=
  pairOK_exacto_of_box t22 t42 (bbox t22.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_22_43 : pairOK_exacto t22 t43 = true :=
  pairOK_exacto_of_box t22 t43 (bbox t22.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_22_44 : pairOK_exacto t22 t44 = true :=
  pairOK_exacto_of_box t22 t44 (bbox t22.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_22_45 : pairOK_exacto t22 t45 = true :=
  pairOK_exacto_of_box t22 t45 (bbox t22.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_22_46 : pairOK_exacto t22 t46 = true :=
  pairOK_exacto_of_box t22 t46 (bbox t22.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_22_47 : pairOK_exacto t22 t47 = true :=
  pairOK_exacto_of_box t22 t47 (bbox t22.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_22_48 : pairOK_exacto t22 t48 = true :=
  pairOK_exacto_of_edges t22 t48 (bbox t22.verts) (bbox t48.verts) rfl rfl (by
    rw [par_22_48]
    simp [colf_22_48])
theorem exacto_22_49 : pairOK_exacto t22 t49 = true :=
  pairOK_exacto_of_edges t22 t49 (bbox t22.verts) (bbox t49.verts) rfl rfl (by
    rw [par_22_49]
    simp [colf_22_49])
theorem exacto_22_50 : pairOK_exacto t22 t50 = true :=
  pairOK_exacto_of_box t22 t50 (bbox t22.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_22_51 : pairOK_exacto t22 t51 = true :=
  pairOK_exacto_of_box t22 t51 (bbox t22.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_22_52 : pairOK_exacto t22 t52 = true :=
  pairOK_exacto_of_box t22 t52 (bbox t22.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_22_53 : pairOK_exacto t22 t53 = true :=
  pairOK_exacto_of_box t22 t53 (bbox t22.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_22_54 : pairOK_exacto t22 t54 = true :=
  pairOK_exacto_of_box t22 t54 (bbox t22.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_22_55 : pairOK_exacto t22 t55 = true :=
  pairOK_exacto_of_box t22 t55 (bbox t22.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_22_56 : pairOK_exacto t22 t56 = true :=
  pairOK_exacto_of_box t22 t56 (bbox t22.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_22_57 : pairOK_exacto t22 t57 = true :=
  pairOK_exacto_of_box t22 t57 (bbox t22.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_22_58 : pairOK_exacto t22 t58 = true :=
  pairOK_exacto_of_box t22 t58 (bbox t22.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_22_59 : pairOK_exacto t22 t59 = true :=
  pairOK_exacto_of_box t22 t59 (bbox t22.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_22_60 : pairOK_exacto t22 t60 = true :=
  pairOK_exacto_of_box t22 t60 (bbox t22.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_22_61 : pairOK_exacto t22 t61 = true :=
  pairOK_exacto_of_box t22 t61 (bbox t22.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_22_62 : pairOK_exacto t22 t62 = true :=
  pairOK_exacto_of_box t22 t62 (bbox t22.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_22_63 : pairOK_exacto t22 t63 = true :=
  pairOK_exacto_of_box t22 t63 (bbox t22.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_22_64 : pairOK_exacto t22 t64 = true :=
  pairOK_exacto_of_box t22 t64 (bbox t22.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_22_65 : pairOK_exacto t22 t65 = true :=
  pairOK_exacto_of_box t22 t65 (bbox t22.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_22_66 : pairOK_exacto t22 t66 = true :=
  pairOK_exacto_of_box t22 t66 (bbox t22.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_22_67 : pairOK_exacto t22 t67 = true :=
  pairOK_exacto_of_box t22 t67 (bbox t22.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_22_68 : pairOK_exacto t22 t68 = true :=
  pairOK_exacto_of_box t22 t68 (bbox t22.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_22_69 : pairOK_exacto t22 t69 = true :=
  pairOK_exacto_of_box t22 t69 (bbox t22.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_22_70 : pairOK_exacto t22 t70 = true :=
  pairOK_exacto_of_box t22 t70 (bbox t22.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_22_71 : pairOK_exacto t22 t71 = true :=
  pairOK_exacto_of_box t22 t71 (bbox t22.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_22_72 : pairOK_exacto t22 t72 = true :=
  pairOK_exacto_of_box t22 t72 (bbox t22.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_22_73 : pairOK_exacto t22 t73 = true :=
  pairOK_exacto_of_box t22 t73 (bbox t22.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_22_74 : pairOK_exacto t22 t74 = true :=
  pairOK_exacto_of_box t22 t74 (bbox t22.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_22_75 : pairOK_exacto t22 t75 = true :=
  pairOK_exacto_of_edges t22 t75 (bbox t22.verts) (bbox t75.verts) rfl rfl (by
    rw [par_22_75]
    simp [colf_22_75])
theorem exacto_22_76 : pairOK_exacto t22 t76 = true :=
  pairOK_exacto_of_box t22 t76 (bbox t22.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_23_0 : pairOK_exacto t23 t0 = true :=
  pairOK_exacto_of_box t23 t0 (bbox t23.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_23_1 : pairOK_exacto t23 t1 = true :=
  pairOK_exacto_of_box t23 t1 (bbox t23.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_23_2 : pairOK_exacto t23 t2 = true :=
  pairOK_exacto_of_box t23 t2 (bbox t23.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_23_3 : pairOK_exacto t23 t3 = true :=
  pairOK_exacto_of_box t23 t3 (bbox t23.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_23_4 : pairOK_exacto t23 t4 = true :=
  pairOK_exacto_of_edges t23 t4 (bbox t23.verts) (bbox t4.verts) rfl rfl (by
    rw [pairOK_comm, par_4_23]
    simp [colf_23_4])
theorem exacto_23_5 : pairOK_exacto t23 t5 = true :=
  pairOK_exacto_of_box t23 t5 (bbox t23.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_23_6 : pairOK_exacto t23 t6 = true :=
  pairOK_exacto_of_box t23 t6 (bbox t23.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_23_7 : pairOK_exacto t23 t7 = true :=
  pairOK_exacto_of_edges t23 t7 (bbox t23.verts) (bbox t7.verts) rfl rfl (by
    rw [pairOK_comm, par_7_23]
    simp [colf_23_7])
theorem exacto_23_8 : pairOK_exacto t23 t8 = true :=
  pairOK_exacto_of_box t23 t8 (bbox t23.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_23_9 : pairOK_exacto t23 t9 = true :=
  pairOK_exacto_of_edges t23 t9 (bbox t23.verts) (bbox t9.verts) rfl rfl (by
    rw [pairOK_comm, par_9_23]
    simp [colf_23_9])
theorem exacto_23_10 : pairOK_exacto t23 t10 = true :=
  pairOK_exacto_of_edges t23 t10 (bbox t23.verts) (bbox t10.verts) rfl rfl (by
    rw [pairOK_comm, par_10_23]
    simp [colf_23_10])
theorem exacto_23_11 : pairOK_exacto t23 t11 = true :=
  pairOK_exacto_of_box t23 t11 (bbox t23.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_23_12 : pairOK_exacto t23 t12 = true :=
  pairOK_exacto_of_box t23 t12 (bbox t23.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_23_13 : pairOK_exacto t23 t13 = true :=
  pairOK_exacto_of_edges t23 t13 (bbox t23.verts) (bbox t13.verts) rfl rfl (by
    rw [pairOK_comm, par_13_23]
    simp [colf_23_13])
theorem exacto_23_14 : pairOK_exacto t23 t14 = true :=
  pairOK_exacto_of_box t23 t14 (bbox t23.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_23_15 : pairOK_exacto t23 t15 = true :=
  pairOK_exacto_of_box t23 t15 (bbox t23.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_23_16 : pairOK_exacto t23 t16 = true :=
  pairOK_exacto_of_box t23 t16 (bbox t23.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_23_17 : pairOK_exacto t23 t17 = true :=
  pairOK_exacto_of_box t23 t17 (bbox t23.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_23_18 : pairOK_exacto t23 t18 = true :=
  pairOK_exacto_of_box t23 t18 (bbox t23.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_23_19 : pairOK_exacto t23 t19 = true :=
  pairOK_exacto_of_box t23 t19 (bbox t23.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_23_20 : pairOK_exacto t23 t20 = true :=
  pairOK_exacto_of_box t23 t20 (bbox t23.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_23_21 : pairOK_exacto t23 t21 = true :=
  pairOK_exacto_of_box t23 t21 (bbox t23.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_23_22 : pairOK_exacto t23 t22 = true :=
  pairOK_exacto_of_edges t23 t22 (bbox t23.verts) (bbox t22.verts) rfl rfl (by
    rw [pairOK_comm, par_22_23]
    simp [colf_23_22])
theorem exacto_23_24 : pairOK_exacto t23 t24 = true :=
  pairOK_exacto_of_edges t23 t24 (bbox t23.verts) (bbox t24.verts) rfl rfl (by
    rw [par_23_24]
    simp [colf_23_24])
theorem exacto_23_25 : pairOK_exacto t23 t25 = true :=
  pairOK_exacto_of_edges t23 t25 (bbox t23.verts) (bbox t25.verts) rfl rfl (by
    rw [par_23_25]
    simp [colf_23_25])
theorem exacto_23_26 : pairOK_exacto t23 t26 = true :=
  pairOK_exacto_of_box t23 t26 (bbox t23.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_23_27 : pairOK_exacto t23 t27 = true :=
  pairOK_exacto_of_edges t23 t27 (bbox t23.verts) (bbox t27.verts) rfl rfl (by
    rw [par_23_27]
    simp [colf_23_27])
theorem exacto_23_28 : pairOK_exacto t23 t28 = true :=
  pairOK_exacto_of_box t23 t28 (bbox t23.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_23_29 : pairOK_exacto t23 t29 = true :=
  pairOK_exacto_of_box t23 t29 (bbox t23.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_23_30 : pairOK_exacto t23 t30 = true :=
  pairOK_exacto_of_box t23 t30 (bbox t23.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_23_31 : pairOK_exacto t23 t31 = true :=
  pairOK_exacto_of_box t23 t31 (bbox t23.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_23_32 : pairOK_exacto t23 t32 = true :=
  pairOK_exacto_of_box t23 t32 (bbox t23.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_23_33 : pairOK_exacto t23 t33 = true :=
  pairOK_exacto_of_box t23 t33 (bbox t23.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_23_34 : pairOK_exacto t23 t34 = true :=
  pairOK_exacto_of_box t23 t34 (bbox t23.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_23_35 : pairOK_exacto t23 t35 = true :=
  pairOK_exacto_of_box t23 t35 (bbox t23.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_23_36 : pairOK_exacto t23 t36 = true :=
  pairOK_exacto_of_box t23 t36 (bbox t23.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_23_37 : pairOK_exacto t23 t37 = true :=
  pairOK_exacto_of_box t23 t37 (bbox t23.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_23_38 : pairOK_exacto t23 t38 = true :=
  pairOK_exacto_of_box t23 t38 (bbox t23.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_23_39 : pairOK_exacto t23 t39 = true :=
  pairOK_exacto_of_box t23 t39 (bbox t23.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_23_40 : pairOK_exacto t23 t40 = true :=
  pairOK_exacto_of_box t23 t40 (bbox t23.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_23_41 : pairOK_exacto t23 t41 = true :=
  pairOK_exacto_of_box t23 t41 (bbox t23.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_23_42 : pairOK_exacto t23 t42 = true :=
  pairOK_exacto_of_box t23 t42 (bbox t23.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_23_43 : pairOK_exacto t23 t43 = true :=
  pairOK_exacto_of_box t23 t43 (bbox t23.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_23_44 : pairOK_exacto t23 t44 = true :=
  pairOK_exacto_of_box t23 t44 (bbox t23.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_23_45 : pairOK_exacto t23 t45 = true :=
  pairOK_exacto_of_box t23 t45 (bbox t23.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_23_46 : pairOK_exacto t23 t46 = true :=
  pairOK_exacto_of_box t23 t46 (bbox t23.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_23_47 : pairOK_exacto t23 t47 = true :=
  pairOK_exacto_of_box t23 t47 (bbox t23.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_23_48 : pairOK_exacto t23 t48 = true :=
  pairOK_exacto_of_box t23 t48 (bbox t23.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_23_49 : pairOK_exacto t23 t49 = true :=
  pairOK_exacto_of_box t23 t49 (bbox t23.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_23_50 : pairOK_exacto t23 t50 = true :=
  pairOK_exacto_of_box t23 t50 (bbox t23.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_23_51 : pairOK_exacto t23 t51 = true :=
  pairOK_exacto_of_box t23 t51 (bbox t23.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_23_52 : pairOK_exacto t23 t52 = true :=
  pairOK_exacto_of_box t23 t52 (bbox t23.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_23_53 : pairOK_exacto t23 t53 = true :=
  pairOK_exacto_of_box t23 t53 (bbox t23.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_23_54 : pairOK_exacto t23 t54 = true :=
  pairOK_exacto_of_box t23 t54 (bbox t23.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_23_55 : pairOK_exacto t23 t55 = true :=
  pairOK_exacto_of_box t23 t55 (bbox t23.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_23_56 : pairOK_exacto t23 t56 = true :=
  pairOK_exacto_of_box t23 t56 (bbox t23.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_23_57 : pairOK_exacto t23 t57 = true :=
  pairOK_exacto_of_box t23 t57 (bbox t23.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_23_58 : pairOK_exacto t23 t58 = true :=
  pairOK_exacto_of_box t23 t58 (bbox t23.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_23_59 : pairOK_exacto t23 t59 = true :=
  pairOK_exacto_of_box t23 t59 (bbox t23.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_23_60 : pairOK_exacto t23 t60 = true :=
  pairOK_exacto_of_box t23 t60 (bbox t23.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_23_61 : pairOK_exacto t23 t61 = true :=
  pairOK_exacto_of_box t23 t61 (bbox t23.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_23_62 : pairOK_exacto t23 t62 = true :=
  pairOK_exacto_of_box t23 t62 (bbox t23.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_23_63 : pairOK_exacto t23 t63 = true :=
  pairOK_exacto_of_box t23 t63 (bbox t23.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_23_64 : pairOK_exacto t23 t64 = true :=
  pairOK_exacto_of_box t23 t64 (bbox t23.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_23_65 : pairOK_exacto t23 t65 = true :=
  pairOK_exacto_of_box t23 t65 (bbox t23.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_23_66 : pairOK_exacto t23 t66 = true :=
  pairOK_exacto_of_box t23 t66 (bbox t23.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_23_67 : pairOK_exacto t23 t67 = true :=
  pairOK_exacto_of_box t23 t67 (bbox t23.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_23_68 : pairOK_exacto t23 t68 = true :=
  pairOK_exacto_of_box t23 t68 (bbox t23.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_23_69 : pairOK_exacto t23 t69 = true :=
  pairOK_exacto_of_box t23 t69 (bbox t23.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_23_70 : pairOK_exacto t23 t70 = true :=
  pairOK_exacto_of_box t23 t70 (bbox t23.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_23_71 : pairOK_exacto t23 t71 = true :=
  pairOK_exacto_of_box t23 t71 (bbox t23.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_23_72 : pairOK_exacto t23 t72 = true :=
  pairOK_exacto_of_box t23 t72 (bbox t23.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_23_73 : pairOK_exacto t23 t73 = true :=
  pairOK_exacto_of_box t23 t73 (bbox t23.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_23_74 : pairOK_exacto t23 t74 = true :=
  pairOK_exacto_of_box t23 t74 (bbox t23.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_23_75 : pairOK_exacto t23 t75 = true :=
  pairOK_exacto_of_box t23 t75 (bbox t23.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_23_76 : pairOK_exacto t23 t76 = true :=
  pairOK_exacto_of_box t23 t76 (bbox t23.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_24_0 : pairOK_exacto t24 t0 = true :=
  pairOK_exacto_of_box t24 t0 (bbox t24.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_24_1 : pairOK_exacto t24 t1 = true :=
  pairOK_exacto_of_edges t24 t1 (bbox t24.verts) (bbox t1.verts) rfl rfl (by
    rw [pairOK_comm, par_1_24]
    simp [colf_24_1])
theorem exacto_24_2 : pairOK_exacto t24 t2 = true :=
  pairOK_exacto_of_box t24 t2 (bbox t24.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_24_3 : pairOK_exacto t24 t3 = true :=
  pairOK_exacto_of_box t24 t3 (bbox t24.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_24_4 : pairOK_exacto t24 t4 = true :=
  pairOK_exacto_of_edges t24 t4 (bbox t24.verts) (bbox t4.verts) rfl rfl (by
    rw [pairOK_comm, par_4_24]
    simp [colf_24_4])
theorem exacto_24_5 : pairOK_exacto t24 t5 = true :=
  pairOK_exacto_of_box t24 t5 (bbox t24.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_24_6 : pairOK_exacto t24 t6 = true :=
  pairOK_exacto_of_box t24 t6 (bbox t24.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_24_7 : pairOK_exacto t24 t7 = true :=
  pairOK_exacto_of_box t24 t7 (bbox t24.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_24_8 : pairOK_exacto t24 t8 = true :=
  pairOK_exacto_of_box t24 t8 (bbox t24.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_24_9 : pairOK_exacto t24 t9 = true :=
  pairOK_exacto_of_box t24 t9 (bbox t24.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_24_10 : pairOK_exacto t24 t10 = true :=
  pairOK_exacto_of_box t24 t10 (bbox t24.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_24_11 : pairOK_exacto t24 t11 = true :=
  pairOK_exacto_of_box t24 t11 (bbox t24.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_24_12 : pairOK_exacto t24 t12 = true :=
  pairOK_exacto_of_box t24 t12 (bbox t24.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_24_13 : pairOK_exacto t24 t13 = true :=
  pairOK_exacto_of_box t24 t13 (bbox t24.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_24_14 : pairOK_exacto t24 t14 = true :=
  pairOK_exacto_of_box t24 t14 (bbox t24.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_24_15 : pairOK_exacto t24 t15 = true :=
  pairOK_exacto_of_box t24 t15 (bbox t24.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_24_16 : pairOK_exacto t24 t16 = true :=
  pairOK_exacto_of_box t24 t16 (bbox t24.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_24_17 : pairOK_exacto t24 t17 = true :=
  pairOK_exacto_of_box t24 t17 (bbox t24.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_24_18 : pairOK_exacto t24 t18 = true :=
  pairOK_exacto_of_box t24 t18 (bbox t24.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_24_19 : pairOK_exacto t24 t19 = true :=
  pairOK_exacto_of_box t24 t19 (bbox t24.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_24_20 : pairOK_exacto t24 t20 = true :=
  pairOK_exacto_of_box t24 t20 (bbox t24.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_24_21 : pairOK_exacto t24 t21 = true :=
  pairOK_exacto_of_box t24 t21 (bbox t24.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_24_22 : pairOK_exacto t24 t22 = true :=
  pairOK_exacto_of_edges t24 t22 (bbox t24.verts) (bbox t22.verts) rfl rfl (by
    rw [pairOK_comm, par_22_24]
    simp [colf_24_22])
theorem exacto_24_23 : pairOK_exacto t24 t23 = true :=
  pairOK_exacto_of_edges t24 t23 (bbox t24.verts) (bbox t23.verts) rfl rfl (by
    rw [pairOK_comm, par_23_24]
    simp [colf_24_23])
theorem exacto_24_25 : pairOK_exacto t24 t25 = true :=
  pairOK_exacto_of_box t24 t25 (bbox t24.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_24_26 : pairOK_exacto t24 t26 = true :=
  pairOK_exacto_of_edges t24 t26 (bbox t24.verts) (bbox t26.verts) rfl rfl (by
    rw [par_24_26]
    simp [colf_24_26])
theorem exacto_24_27 : pairOK_exacto t24 t27 = true :=
  pairOK_exacto_of_edges t24 t27 (bbox t24.verts) (bbox t27.verts) rfl rfl (by
    rw [par_24_27]
    simp [colf_24_27])
theorem exacto_24_28 : pairOK_exacto t24 t28 = true :=
  pairOK_exacto_of_box t24 t28 (bbox t24.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_24_29 : pairOK_exacto t24 t29 = true :=
  pairOK_exacto_of_box t24 t29 (bbox t24.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_24_30 : pairOK_exacto t24 t30 = true :=
  pairOK_exacto_of_box t24 t30 (bbox t24.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_24_31 : pairOK_exacto t24 t31 = true :=
  pairOK_exacto_of_box t24 t31 (bbox t24.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_24_32 : pairOK_exacto t24 t32 = true :=
  pairOK_exacto_of_box t24 t32 (bbox t24.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_24_33 : pairOK_exacto t24 t33 = true :=
  pairOK_exacto_of_box t24 t33 (bbox t24.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_24_34 : pairOK_exacto t24 t34 = true :=
  pairOK_exacto_of_box t24 t34 (bbox t24.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_24_35 : pairOK_exacto t24 t35 = true :=
  pairOK_exacto_of_box t24 t35 (bbox t24.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_24_36 : pairOK_exacto t24 t36 = true :=
  pairOK_exacto_of_box t24 t36 (bbox t24.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_24_37 : pairOK_exacto t24 t37 = true :=
  pairOK_exacto_of_box t24 t37 (bbox t24.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_24_38 : pairOK_exacto t24 t38 = true :=
  pairOK_exacto_of_box t24 t38 (bbox t24.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_24_39 : pairOK_exacto t24 t39 = true :=
  pairOK_exacto_of_box t24 t39 (bbox t24.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_24_40 : pairOK_exacto t24 t40 = true :=
  pairOK_exacto_of_box t24 t40 (bbox t24.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_24_41 : pairOK_exacto t24 t41 = true :=
  pairOK_exacto_of_box t24 t41 (bbox t24.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_24_42 : pairOK_exacto t24 t42 = true :=
  pairOK_exacto_of_box t24 t42 (bbox t24.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_24_43 : pairOK_exacto t24 t43 = true :=
  pairOK_exacto_of_box t24 t43 (bbox t24.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_24_44 : pairOK_exacto t24 t44 = true :=
  pairOK_exacto_of_box t24 t44 (bbox t24.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_24_45 : pairOK_exacto t24 t45 = true :=
  pairOK_exacto_of_box t24 t45 (bbox t24.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_24_46 : pairOK_exacto t24 t46 = true :=
  pairOK_exacto_of_box t24 t46 (bbox t24.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_24_47 : pairOK_exacto t24 t47 = true :=
  pairOK_exacto_of_box t24 t47 (bbox t24.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_24_48 : pairOK_exacto t24 t48 = true :=
  pairOK_exacto_of_box t24 t48 (bbox t24.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_24_49 : pairOK_exacto t24 t49 = true :=
  pairOK_exacto_of_box t24 t49 (bbox t24.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_24_50 : pairOK_exacto t24 t50 = true :=
  pairOK_exacto_of_box t24 t50 (bbox t24.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_24_51 : pairOK_exacto t24 t51 = true :=
  pairOK_exacto_of_box t24 t51 (bbox t24.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_24_52 : pairOK_exacto t24 t52 = true :=
  pairOK_exacto_of_box t24 t52 (bbox t24.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_24_53 : pairOK_exacto t24 t53 = true :=
  pairOK_exacto_of_box t24 t53 (bbox t24.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_24_54 : pairOK_exacto t24 t54 = true :=
  pairOK_exacto_of_box t24 t54 (bbox t24.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_24_55 : pairOK_exacto t24 t55 = true :=
  pairOK_exacto_of_box t24 t55 (bbox t24.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_24_56 : pairOK_exacto t24 t56 = true :=
  pairOK_exacto_of_box t24 t56 (bbox t24.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_24_57 : pairOK_exacto t24 t57 = true :=
  pairOK_exacto_of_box t24 t57 (bbox t24.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_24_58 : pairOK_exacto t24 t58 = true :=
  pairOK_exacto_of_box t24 t58 (bbox t24.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_24_59 : pairOK_exacto t24 t59 = true :=
  pairOK_exacto_of_box t24 t59 (bbox t24.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_24_60 : pairOK_exacto t24 t60 = true :=
  pairOK_exacto_of_box t24 t60 (bbox t24.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_24_61 : pairOK_exacto t24 t61 = true :=
  pairOK_exacto_of_box t24 t61 (bbox t24.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_24_62 : pairOK_exacto t24 t62 = true :=
  pairOK_exacto_of_box t24 t62 (bbox t24.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_24_63 : pairOK_exacto t24 t63 = true :=
  pairOK_exacto_of_box t24 t63 (bbox t24.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_24_64 : pairOK_exacto t24 t64 = true :=
  pairOK_exacto_of_box t24 t64 (bbox t24.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_24_65 : pairOK_exacto t24 t65 = true :=
  pairOK_exacto_of_box t24 t65 (bbox t24.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_24_66 : pairOK_exacto t24 t66 = true :=
  pairOK_exacto_of_box t24 t66 (bbox t24.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_24_67 : pairOK_exacto t24 t67 = true :=
  pairOK_exacto_of_box t24 t67 (bbox t24.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_24_68 : pairOK_exacto t24 t68 = true :=
  pairOK_exacto_of_box t24 t68 (bbox t24.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_24_69 : pairOK_exacto t24 t69 = true :=
  pairOK_exacto_of_box t24 t69 (bbox t24.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_24_70 : pairOK_exacto t24 t70 = true :=
  pairOK_exacto_of_box t24 t70 (bbox t24.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_24_71 : pairOK_exacto t24 t71 = true :=
  pairOK_exacto_of_box t24 t71 (bbox t24.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_24_72 : pairOK_exacto t24 t72 = true :=
  pairOK_exacto_of_box t24 t72 (bbox t24.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_24_73 : pairOK_exacto t24 t73 = true :=
  pairOK_exacto_of_box t24 t73 (bbox t24.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_24_74 : pairOK_exacto t24 t74 = true :=
  pairOK_exacto_of_edges t24 t74 (bbox t24.verts) (bbox t74.verts) rfl rfl (by
    rw [par_24_74]
    simp [colf_24_74])
theorem exacto_24_75 : pairOK_exacto t24 t75 = true :=
  pairOK_exacto_of_box t24 t75 (bbox t24.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_24_76 : pairOK_exacto t24 t76 = true :=
  pairOK_exacto_of_box t24 t76 (bbox t24.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_25_0 : pairOK_exacto t25 t0 = true :=
  pairOK_exacto_of_box t25 t0 (bbox t25.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_25_1 : pairOK_exacto t25 t1 = true :=
  pairOK_exacto_of_box t25 t1 (bbox t25.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_25_2 : pairOK_exacto t25 t2 = true :=
  pairOK_exacto_of_box t25 t2 (bbox t25.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_25_3 : pairOK_exacto t25 t3 = true :=
  pairOK_exacto_of_box t25 t3 (bbox t25.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_25_4 : pairOK_exacto t25 t4 = true :=
  pairOK_exacto_of_box t25 t4 (bbox t25.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_25_5 : pairOK_exacto t25 t5 = true :=
  pairOK_exacto_of_box t25 t5 (bbox t25.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_25_6 : pairOK_exacto t25 t6 = true :=
  pairOK_exacto_of_box t25 t6 (bbox t25.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_25_7 : pairOK_exacto t25 t7 = true :=
  pairOK_exacto_of_box t25 t7 (bbox t25.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_25_8 : pairOK_exacto t25 t8 = true :=
  pairOK_exacto_of_box t25 t8 (bbox t25.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_25_9 : pairOK_exacto t25 t9 = true :=
  pairOK_exacto_of_box t25 t9 (bbox t25.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_25_10 : pairOK_exacto t25 t10 = true :=
  pairOK_exacto_of_box t25 t10 (bbox t25.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_25_11 : pairOK_exacto t25 t11 = true :=
  pairOK_exacto_of_box t25 t11 (bbox t25.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_25_12 : pairOK_exacto t25 t12 = true :=
  pairOK_exacto_of_box t25 t12 (bbox t25.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_25_13 : pairOK_exacto t25 t13 = true :=
  pairOK_exacto_of_box t25 t13 (bbox t25.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_25_14 : pairOK_exacto t25 t14 = true :=
  pairOK_exacto_of_box t25 t14 (bbox t25.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_25_15 : pairOK_exacto t25 t15 = true :=
  pairOK_exacto_of_box t25 t15 (bbox t25.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_25_16 : pairOK_exacto t25 t16 = true :=
  pairOK_exacto_of_box t25 t16 (bbox t25.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_25_17 : pairOK_exacto t25 t17 = true :=
  pairOK_exacto_of_box t25 t17 (bbox t25.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_25_18 : pairOK_exacto t25 t18 = true :=
  pairOK_exacto_of_box t25 t18 (bbox t25.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_25_19 : pairOK_exacto t25 t19 = true :=
  pairOK_exacto_of_box t25 t19 (bbox t25.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_25_20 : pairOK_exacto t25 t20 = true :=
  pairOK_exacto_of_box t25 t20 (bbox t25.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_25_21 : pairOK_exacto t25 t21 = true :=
  pairOK_exacto_of_box t25 t21 (bbox t25.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_25_22 : pairOK_exacto t25 t22 = true :=
  pairOK_exacto_of_edges t25 t22 (bbox t25.verts) (bbox t22.verts) rfl rfl (by
    rw [pairOK_comm, par_22_25]
    simp [colf_25_22])
theorem exacto_25_23 : pairOK_exacto t25 t23 = true :=
  pairOK_exacto_of_edges t25 t23 (bbox t25.verts) (bbox t23.verts) rfl rfl (by
    rw [pairOK_comm, par_23_25]
    simp [colf_25_23])
theorem exacto_25_24 : pairOK_exacto t25 t24 = true :=
  pairOK_exacto_of_box t25 t24 (bbox t25.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_25_26 : pairOK_exacto t25 t26 = true :=
  pairOK_exacto_of_edges t25 t26 (bbox t25.verts) (bbox t26.verts) rfl rfl (by
    rw [par_25_26]
    simp [colf_25_26])
theorem exacto_25_27 : pairOK_exacto t25 t27 = true :=
  pairOK_exacto_of_edges t25 t27 (bbox t25.verts) (bbox t27.verts) rfl rfl (by
    rw [par_25_27]
    simp [colf_25_27])
theorem exacto_25_28 : pairOK_exacto t25 t28 = true :=
  pairOK_exacto_of_edges t25 t28 (bbox t25.verts) (bbox t28.verts) rfl rfl (by
    rw [par_25_28]
    simp [colf_25_28])
theorem exacto_25_29 : pairOK_exacto t25 t29 = true :=
  pairOK_exacto_of_box t25 t29 (bbox t25.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_25_30 : pairOK_exacto t25 t30 = true :=
  pairOK_exacto_of_box t25 t30 (bbox t25.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_25_31 : pairOK_exacto t25 t31 = true :=
  pairOK_exacto_of_edges t25 t31 (bbox t25.verts) (bbox t31.verts) rfl rfl (by
    rw [par_25_31]
    simp [colf_25_31])
theorem exacto_25_32 : pairOK_exacto t25 t32 = true :=
  pairOK_exacto_of_box t25 t32 (bbox t25.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_25_33 : pairOK_exacto t25 t33 = true :=
  pairOK_exacto_of_box t25 t33 (bbox t25.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_25_34 : pairOK_exacto t25 t34 = true :=
  pairOK_exacto_of_box t25 t34 (bbox t25.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_25_35 : pairOK_exacto t25 t35 = true :=
  pairOK_exacto_of_box t25 t35 (bbox t25.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_25_36 : pairOK_exacto t25 t36 = true :=
  pairOK_exacto_of_box t25 t36 (bbox t25.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_25_37 : pairOK_exacto t25 t37 = true :=
  pairOK_exacto_of_box t25 t37 (bbox t25.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_25_38 : pairOK_exacto t25 t38 = true :=
  pairOK_exacto_of_box t25 t38 (bbox t25.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_25_39 : pairOK_exacto t25 t39 = true :=
  pairOK_exacto_of_box t25 t39 (bbox t25.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_25_40 : pairOK_exacto t25 t40 = true :=
  pairOK_exacto_of_box t25 t40 (bbox t25.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_25_41 : pairOK_exacto t25 t41 = true :=
  pairOK_exacto_of_box t25 t41 (bbox t25.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_25_42 : pairOK_exacto t25 t42 = true :=
  pairOK_exacto_of_box t25 t42 (bbox t25.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_25_43 : pairOK_exacto t25 t43 = true :=
  pairOK_exacto_of_box t25 t43 (bbox t25.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_25_44 : pairOK_exacto t25 t44 = true :=
  pairOK_exacto_of_box t25 t44 (bbox t25.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_25_45 : pairOK_exacto t25 t45 = true :=
  pairOK_exacto_of_box t25 t45 (bbox t25.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_25_46 : pairOK_exacto t25 t46 = true :=
  pairOK_exacto_of_box t25 t46 (bbox t25.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_25_47 : pairOK_exacto t25 t47 = true :=
  pairOK_exacto_of_box t25 t47 (bbox t25.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_25_48 : pairOK_exacto t25 t48 = true :=
  pairOK_exacto_of_edges t25 t48 (bbox t25.verts) (bbox t48.verts) rfl rfl (by
    rw [par_25_48]
    simp [colf_25_48])
theorem exacto_25_49 : pairOK_exacto t25 t49 = true :=
  pairOK_exacto_of_edges t25 t49 (bbox t25.verts) (bbox t49.verts) rfl rfl (by
    rw [par_25_49]
    simp [colf_25_49])
theorem exacto_25_50 : pairOK_exacto t25 t50 = true :=
  pairOK_exacto_of_box t25 t50 (bbox t25.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_25_51 : pairOK_exacto t25 t51 = true :=
  pairOK_exacto_of_box t25 t51 (bbox t25.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_25_52 : pairOK_exacto t25 t52 = true :=
  pairOK_exacto_of_box t25 t52 (bbox t25.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_25_53 : pairOK_exacto t25 t53 = true :=
  pairOK_exacto_of_box t25 t53 (bbox t25.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_25_54 : pairOK_exacto t25 t54 = true :=
  pairOK_exacto_of_box t25 t54 (bbox t25.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_25_55 : pairOK_exacto t25 t55 = true :=
  pairOK_exacto_of_box t25 t55 (bbox t25.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_25_56 : pairOK_exacto t25 t56 = true :=
  pairOK_exacto_of_box t25 t56 (bbox t25.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_25_57 : pairOK_exacto t25 t57 = true :=
  pairOK_exacto_of_box t25 t57 (bbox t25.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_25_58 : pairOK_exacto t25 t58 = true :=
  pairOK_exacto_of_box t25 t58 (bbox t25.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_25_59 : pairOK_exacto t25 t59 = true :=
  pairOK_exacto_of_box t25 t59 (bbox t25.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_25_60 : pairOK_exacto t25 t60 = true :=
  pairOK_exacto_of_box t25 t60 (bbox t25.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_25_61 : pairOK_exacto t25 t61 = true :=
  pairOK_exacto_of_box t25 t61 (bbox t25.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_25_62 : pairOK_exacto t25 t62 = true :=
  pairOK_exacto_of_box t25 t62 (bbox t25.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_25_63 : pairOK_exacto t25 t63 = true :=
  pairOK_exacto_of_box t25 t63 (bbox t25.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_25_64 : pairOK_exacto t25 t64 = true :=
  pairOK_exacto_of_box t25 t64 (bbox t25.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_25_65 : pairOK_exacto t25 t65 = true :=
  pairOK_exacto_of_box t25 t65 (bbox t25.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_25_66 : pairOK_exacto t25 t66 = true :=
  pairOK_exacto_of_box t25 t66 (bbox t25.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_25_67 : pairOK_exacto t25 t67 = true :=
  pairOK_exacto_of_box t25 t67 (bbox t25.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_25_68 : pairOK_exacto t25 t68 = true :=
  pairOK_exacto_of_box t25 t68 (bbox t25.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_25_69 : pairOK_exacto t25 t69 = true :=
  pairOK_exacto_of_box t25 t69 (bbox t25.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_25_70 : pairOK_exacto t25 t70 = true :=
  pairOK_exacto_of_box t25 t70 (bbox t25.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_25_71 : pairOK_exacto t25 t71 = true :=
  pairOK_exacto_of_box t25 t71 (bbox t25.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_25_72 : pairOK_exacto t25 t72 = true :=
  pairOK_exacto_of_box t25 t72 (bbox t25.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_25_73 : pairOK_exacto t25 t73 = true :=
  pairOK_exacto_of_box t25 t73 (bbox t25.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_25_74 : pairOK_exacto t25 t74 = true :=
  pairOK_exacto_of_box t25 t74 (bbox t25.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_25_75 : pairOK_exacto t25 t75 = true :=
  pairOK_exacto_of_box t25 t75 (bbox t25.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_25_76 : pairOK_exacto t25 t76 = true :=
  pairOK_exacto_of_box t25 t76 (bbox t25.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_26_0 : pairOK_exacto t26 t0 = true :=
  pairOK_exacto_of_box t26 t0 (bbox t26.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_26_1 : pairOK_exacto t26 t1 = true :=
  pairOK_exacto_of_box t26 t1 (bbox t26.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_26_2 : pairOK_exacto t26 t2 = true :=
  pairOK_exacto_of_box t26 t2 (bbox t26.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_26_3 : pairOK_exacto t26 t3 = true :=
  pairOK_exacto_of_box t26 t3 (bbox t26.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_26_4 : pairOK_exacto t26 t4 = true :=
  pairOK_exacto_of_box t26 t4 (bbox t26.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_26_5 : pairOK_exacto t26 t5 = true :=
  pairOK_exacto_of_box t26 t5 (bbox t26.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_26_6 : pairOK_exacto t26 t6 = true :=
  pairOK_exacto_of_box t26 t6 (bbox t26.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_26_7 : pairOK_exacto t26 t7 = true :=
  pairOK_exacto_of_box t26 t7 (bbox t26.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_26_8 : pairOK_exacto t26 t8 = true :=
  pairOK_exacto_of_box t26 t8 (bbox t26.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_26_9 : pairOK_exacto t26 t9 = true :=
  pairOK_exacto_of_box t26 t9 (bbox t26.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_26_10 : pairOK_exacto t26 t10 = true :=
  pairOK_exacto_of_box t26 t10 (bbox t26.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_26_11 : pairOK_exacto t26 t11 = true :=
  pairOK_exacto_of_box t26 t11 (bbox t26.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_26_12 : pairOK_exacto t26 t12 = true :=
  pairOK_exacto_of_box t26 t12 (bbox t26.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_26_13 : pairOK_exacto t26 t13 = true :=
  pairOK_exacto_of_box t26 t13 (bbox t26.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_26_14 : pairOK_exacto t26 t14 = true :=
  pairOK_exacto_of_box t26 t14 (bbox t26.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_26_15 : pairOK_exacto t26 t15 = true :=
  pairOK_exacto_of_box t26 t15 (bbox t26.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_26_16 : pairOK_exacto t26 t16 = true :=
  pairOK_exacto_of_box t26 t16 (bbox t26.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_26_17 : pairOK_exacto t26 t17 = true :=
  pairOK_exacto_of_box t26 t17 (bbox t26.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_26_18 : pairOK_exacto t26 t18 = true :=
  pairOK_exacto_of_box t26 t18 (bbox t26.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_26_19 : pairOK_exacto t26 t19 = true :=
  pairOK_exacto_of_box t26 t19 (bbox t26.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_26_20 : pairOK_exacto t26 t20 = true :=
  pairOK_exacto_of_box t26 t20 (bbox t26.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_26_21 : pairOK_exacto t26 t21 = true :=
  pairOK_exacto_of_box t26 t21 (bbox t26.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_26_22 : pairOK_exacto t26 t22 = true :=
  pairOK_exacto_of_box t26 t22 (bbox t26.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_26_23 : pairOK_exacto t26 t23 = true :=
  pairOK_exacto_of_box t26 t23 (bbox t26.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_26_24 : pairOK_exacto t26 t24 = true :=
  pairOK_exacto_of_edges t26 t24 (bbox t26.verts) (bbox t24.verts) rfl rfl (by
    rw [pairOK_comm, par_24_26]
    simp [colf_26_24])
theorem exacto_26_25 : pairOK_exacto t26 t25 = true :=
  pairOK_exacto_of_edges t26 t25 (bbox t26.verts) (bbox t25.verts) rfl rfl (by
    rw [pairOK_comm, par_25_26]
    simp [colf_26_25])
theorem exacto_26_27 : pairOK_exacto t26 t27 = true :=
  pairOK_exacto_of_edges t26 t27 (bbox t26.verts) (bbox t27.verts) rfl rfl (by
    rw [par_26_27]
    simp [colf_26_27])
theorem exacto_26_28 : pairOK_exacto t26 t28 = true :=
  pairOK_exacto_of_edges t26 t28 (bbox t26.verts) (bbox t28.verts) rfl rfl (by
    rw [par_26_28]
    simp [colf_26_28])
theorem exacto_26_29 : pairOK_exacto t26 t29 = true :=
  pairOK_exacto_of_edges t26 t29 (bbox t26.verts) (bbox t29.verts) rfl rfl (by
    rw [par_26_29]
    simp [colf_26_29])
theorem exacto_26_30 : pairOK_exacto t26 t30 = true :=
  pairOK_exacto_of_edges t26 t30 (bbox t26.verts) (bbox t30.verts) rfl rfl (by
    rw [par_26_30]
    simp [colf_26_30])
theorem exacto_26_31 : pairOK_exacto t26 t31 = true :=
  pairOK_exacto_of_box t26 t31 (bbox t26.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_26_32 : pairOK_exacto t26 t32 = true :=
  pairOK_exacto_of_box t26 t32 (bbox t26.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_26_33 : pairOK_exacto t26 t33 = true :=
  pairOK_exacto_of_box t26 t33 (bbox t26.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_26_34 : pairOK_exacto t26 t34 = true :=
  pairOK_exacto_of_box t26 t34 (bbox t26.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_26_35 : pairOK_exacto t26 t35 = true :=
  pairOK_exacto_of_box t26 t35 (bbox t26.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_26_36 : pairOK_exacto t26 t36 = true :=
  pairOK_exacto_of_box t26 t36 (bbox t26.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_26_37 : pairOK_exacto t26 t37 = true :=
  pairOK_exacto_of_box t26 t37 (bbox t26.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_26_38 : pairOK_exacto t26 t38 = true :=
  pairOK_exacto_of_box t26 t38 (bbox t26.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_26_39 : pairOK_exacto t26 t39 = true :=
  pairOK_exacto_of_box t26 t39 (bbox t26.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_26_40 : pairOK_exacto t26 t40 = true :=
  pairOK_exacto_of_box t26 t40 (bbox t26.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_26_41 : pairOK_exacto t26 t41 = true :=
  pairOK_exacto_of_box t26 t41 (bbox t26.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_26_42 : pairOK_exacto t26 t42 = true :=
  pairOK_exacto_of_box t26 t42 (bbox t26.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_26_43 : pairOK_exacto t26 t43 = true :=
  pairOK_exacto_of_box t26 t43 (bbox t26.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_26_44 : pairOK_exacto t26 t44 = true :=
  pairOK_exacto_of_box t26 t44 (bbox t26.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_26_45 : pairOK_exacto t26 t45 = true :=
  pairOK_exacto_of_box t26 t45 (bbox t26.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_26_46 : pairOK_exacto t26 t46 = true :=
  pairOK_exacto_of_edges t26 t46 (bbox t26.verts) (bbox t46.verts) rfl rfl (by
    rw [par_26_46]
    simp [colf_26_46])
theorem exacto_26_47 : pairOK_exacto t26 t47 = true :=
  pairOK_exacto_of_edges t26 t47 (bbox t26.verts) (bbox t47.verts) rfl rfl (by
    rw [par_26_47]
    simp [colf_26_47])
theorem exacto_26_48 : pairOK_exacto t26 t48 = true :=
  pairOK_exacto_of_box t26 t48 (bbox t26.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_26_49 : pairOK_exacto t26 t49 = true :=
  pairOK_exacto_of_box t26 t49 (bbox t26.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_26_50 : pairOK_exacto t26 t50 = true :=
  pairOK_exacto_of_box t26 t50 (bbox t26.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_26_51 : pairOK_exacto t26 t51 = true :=
  pairOK_exacto_of_box t26 t51 (bbox t26.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_26_52 : pairOK_exacto t26 t52 = true :=
  pairOK_exacto_of_box t26 t52 (bbox t26.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_26_53 : pairOK_exacto t26 t53 = true :=
  pairOK_exacto_of_box t26 t53 (bbox t26.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_26_54 : pairOK_exacto t26 t54 = true :=
  pairOK_exacto_of_box t26 t54 (bbox t26.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_26_55 : pairOK_exacto t26 t55 = true :=
  pairOK_exacto_of_box t26 t55 (bbox t26.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_26_56 : pairOK_exacto t26 t56 = true :=
  pairOK_exacto_of_box t26 t56 (bbox t26.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_26_57 : pairOK_exacto t26 t57 = true :=
  pairOK_exacto_of_box t26 t57 (bbox t26.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_26_58 : pairOK_exacto t26 t58 = true :=
  pairOK_exacto_of_box t26 t58 (bbox t26.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_26_59 : pairOK_exacto t26 t59 = true :=
  pairOK_exacto_of_box t26 t59 (bbox t26.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_26_60 : pairOK_exacto t26 t60 = true :=
  pairOK_exacto_of_box t26 t60 (bbox t26.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_26_61 : pairOK_exacto t26 t61 = true :=
  pairOK_exacto_of_box t26 t61 (bbox t26.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_26_62 : pairOK_exacto t26 t62 = true :=
  pairOK_exacto_of_box t26 t62 (bbox t26.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_26_63 : pairOK_exacto t26 t63 = true :=
  pairOK_exacto_of_box t26 t63 (bbox t26.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_26_64 : pairOK_exacto t26 t64 = true :=
  pairOK_exacto_of_box t26 t64 (bbox t26.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_26_65 : pairOK_exacto t26 t65 = true :=
  pairOK_exacto_of_box t26 t65 (bbox t26.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_26_66 : pairOK_exacto t26 t66 = true :=
  pairOK_exacto_of_box t26 t66 (bbox t26.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_26_67 : pairOK_exacto t26 t67 = true :=
  pairOK_exacto_of_box t26 t67 (bbox t26.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_26_68 : pairOK_exacto t26 t68 = true :=
  pairOK_exacto_of_box t26 t68 (bbox t26.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_26_69 : pairOK_exacto t26 t69 = true :=
  pairOK_exacto_of_box t26 t69 (bbox t26.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_26_70 : pairOK_exacto t26 t70 = true :=
  pairOK_exacto_of_box t26 t70 (bbox t26.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_26_71 : pairOK_exacto t26 t71 = true :=
  pairOK_exacto_of_box t26 t71 (bbox t26.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_26_72 : pairOK_exacto t26 t72 = true :=
  pairOK_exacto_of_box t26 t72 (bbox t26.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_26_73 : pairOK_exacto t26 t73 = true :=
  pairOK_exacto_of_box t26 t73 (bbox t26.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_26_74 : pairOK_exacto t26 t74 = true :=
  pairOK_exacto_of_edges t26 t74 (bbox t26.verts) (bbox t74.verts) rfl rfl (by
    rw [par_26_74]
    simp [colf_26_74])
theorem exacto_26_75 : pairOK_exacto t26 t75 = true :=
  pairOK_exacto_of_box t26 t75 (bbox t26.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_26_76 : pairOK_exacto t26 t76 = true :=
  pairOK_exacto_of_box t26 t76 (bbox t26.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_27_0 : pairOK_exacto t27 t0 = true :=
  pairOK_exacto_of_box t27 t0 (bbox t27.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_27_1 : pairOK_exacto t27 t1 = true :=
  pairOK_exacto_of_box t27 t1 (bbox t27.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_27_2 : pairOK_exacto t27 t2 = true :=
  pairOK_exacto_of_box t27 t2 (bbox t27.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_27_3 : pairOK_exacto t27 t3 = true :=
  pairOK_exacto_of_box t27 t3 (bbox t27.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_27_4 : pairOK_exacto t27 t4 = true :=
  pairOK_exacto_of_box t27 t4 (bbox t27.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_27_5 : pairOK_exacto t27 t5 = true :=
  pairOK_exacto_of_box t27 t5 (bbox t27.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_27_6 : pairOK_exacto t27 t6 = true :=
  pairOK_exacto_of_box t27 t6 (bbox t27.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_27_7 : pairOK_exacto t27 t7 = true :=
  pairOK_exacto_of_box t27 t7 (bbox t27.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_27_8 : pairOK_exacto t27 t8 = true :=
  pairOK_exacto_of_box t27 t8 (bbox t27.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_27_9 : pairOK_exacto t27 t9 = true :=
  pairOK_exacto_of_box t27 t9 (bbox t27.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_27_10 : pairOK_exacto t27 t10 = true :=
  pairOK_exacto_of_box t27 t10 (bbox t27.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_27_11 : pairOK_exacto t27 t11 = true :=
  pairOK_exacto_of_box t27 t11 (bbox t27.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_27_12 : pairOK_exacto t27 t12 = true :=
  pairOK_exacto_of_box t27 t12 (bbox t27.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_27_13 : pairOK_exacto t27 t13 = true :=
  pairOK_exacto_of_box t27 t13 (bbox t27.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_27_14 : pairOK_exacto t27 t14 = true :=
  pairOK_exacto_of_box t27 t14 (bbox t27.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_27_15 : pairOK_exacto t27 t15 = true :=
  pairOK_exacto_of_box t27 t15 (bbox t27.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_27_16 : pairOK_exacto t27 t16 = true :=
  pairOK_exacto_of_box t27 t16 (bbox t27.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_27_17 : pairOK_exacto t27 t17 = true :=
  pairOK_exacto_of_box t27 t17 (bbox t27.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_27_18 : pairOK_exacto t27 t18 = true :=
  pairOK_exacto_of_box t27 t18 (bbox t27.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_27_19 : pairOK_exacto t27 t19 = true :=
  pairOK_exacto_of_box t27 t19 (bbox t27.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_27_20 : pairOK_exacto t27 t20 = true :=
  pairOK_exacto_of_box t27 t20 (bbox t27.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_27_21 : pairOK_exacto t27 t21 = true :=
  pairOK_exacto_of_box t27 t21 (bbox t27.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_27_22 : pairOK_exacto t27 t22 = true :=
  pairOK_exacto_of_edges t27 t22 (bbox t27.verts) (bbox t22.verts) rfl rfl (by
    rw [pairOK_comm, par_22_27]
    simp [colf_27_22])
theorem exacto_27_23 : pairOK_exacto t27 t23 = true :=
  pairOK_exacto_of_edges t27 t23 (bbox t27.verts) (bbox t23.verts) rfl rfl (by
    rw [pairOK_comm, par_23_27]
    simp [colf_27_23])
theorem exacto_27_24 : pairOK_exacto t27 t24 = true :=
  pairOK_exacto_of_edges t27 t24 (bbox t27.verts) (bbox t24.verts) rfl rfl (by
    rw [pairOK_comm, par_24_27]
    simp [colf_27_24])
theorem exacto_27_25 : pairOK_exacto t27 t25 = true :=
  pairOK_exacto_of_edges t27 t25 (bbox t27.verts) (bbox t25.verts) rfl rfl (by
    rw [pairOK_comm, par_25_27]
    simp [colf_27_25])
theorem exacto_27_26 : pairOK_exacto t27 t26 = true :=
  pairOK_exacto_of_edges t27 t26 (bbox t27.verts) (bbox t26.verts) rfl rfl (by
    rw [pairOK_comm, par_26_27]
    simp [colf_27_26])
theorem exacto_27_28 : pairOK_exacto t27 t28 = true :=
  pairOK_exacto_of_edges t27 t28 (bbox t27.verts) (bbox t28.verts) rfl rfl (by
    rw [par_27_28]
    simp [colf_27_28])
theorem exacto_27_29 : pairOK_exacto t27 t29 = true :=
  pairOK_exacto_of_box t27 t29 (bbox t27.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_27_30 : pairOK_exacto t27 t30 = true :=
  pairOK_exacto_of_box t27 t30 (bbox t27.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_27_31 : pairOK_exacto t27 t31 = true :=
  pairOK_exacto_of_box t27 t31 (bbox t27.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_27_32 : pairOK_exacto t27 t32 = true :=
  pairOK_exacto_of_box t27 t32 (bbox t27.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_27_33 : pairOK_exacto t27 t33 = true :=
  pairOK_exacto_of_box t27 t33 (bbox t27.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_27_34 : pairOK_exacto t27 t34 = true :=
  pairOK_exacto_of_box t27 t34 (bbox t27.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_27_35 : pairOK_exacto t27 t35 = true :=
  pairOK_exacto_of_box t27 t35 (bbox t27.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_27_36 : pairOK_exacto t27 t36 = true :=
  pairOK_exacto_of_box t27 t36 (bbox t27.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_27_37 : pairOK_exacto t27 t37 = true :=
  pairOK_exacto_of_box t27 t37 (bbox t27.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_27_38 : pairOK_exacto t27 t38 = true :=
  pairOK_exacto_of_box t27 t38 (bbox t27.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_27_39 : pairOK_exacto t27 t39 = true :=
  pairOK_exacto_of_box t27 t39 (bbox t27.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_27_40 : pairOK_exacto t27 t40 = true :=
  pairOK_exacto_of_box t27 t40 (bbox t27.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_27_41 : pairOK_exacto t27 t41 = true :=
  pairOK_exacto_of_box t27 t41 (bbox t27.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_27_42 : pairOK_exacto t27 t42 = true :=
  pairOK_exacto_of_box t27 t42 (bbox t27.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_27_43 : pairOK_exacto t27 t43 = true :=
  pairOK_exacto_of_box t27 t43 (bbox t27.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_27_44 : pairOK_exacto t27 t44 = true :=
  pairOK_exacto_of_box t27 t44 (bbox t27.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_27_45 : pairOK_exacto t27 t45 = true :=
  pairOK_exacto_of_box t27 t45 (bbox t27.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_27_46 : pairOK_exacto t27 t46 = true :=
  pairOK_exacto_of_box t27 t46 (bbox t27.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_27_47 : pairOK_exacto t27 t47 = true :=
  pairOK_exacto_of_box t27 t47 (bbox t27.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_27_48 : pairOK_exacto t27 t48 = true :=
  pairOK_exacto_of_box t27 t48 (bbox t27.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_27_49 : pairOK_exacto t27 t49 = true :=
  pairOK_exacto_of_box t27 t49 (bbox t27.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_27_50 : pairOK_exacto t27 t50 = true :=
  pairOK_exacto_of_box t27 t50 (bbox t27.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_27_51 : pairOK_exacto t27 t51 = true :=
  pairOK_exacto_of_box t27 t51 (bbox t27.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_27_52 : pairOK_exacto t27 t52 = true :=
  pairOK_exacto_of_box t27 t52 (bbox t27.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_27_53 : pairOK_exacto t27 t53 = true :=
  pairOK_exacto_of_box t27 t53 (bbox t27.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_27_54 : pairOK_exacto t27 t54 = true :=
  pairOK_exacto_of_box t27 t54 (bbox t27.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_27_55 : pairOK_exacto t27 t55 = true :=
  pairOK_exacto_of_box t27 t55 (bbox t27.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_27_56 : pairOK_exacto t27 t56 = true :=
  pairOK_exacto_of_box t27 t56 (bbox t27.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_27_57 : pairOK_exacto t27 t57 = true :=
  pairOK_exacto_of_box t27 t57 (bbox t27.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_27_58 : pairOK_exacto t27 t58 = true :=
  pairOK_exacto_of_box t27 t58 (bbox t27.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_27_59 : pairOK_exacto t27 t59 = true :=
  pairOK_exacto_of_box t27 t59 (bbox t27.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_27_60 : pairOK_exacto t27 t60 = true :=
  pairOK_exacto_of_box t27 t60 (bbox t27.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_27_61 : pairOK_exacto t27 t61 = true :=
  pairOK_exacto_of_box t27 t61 (bbox t27.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_27_62 : pairOK_exacto t27 t62 = true :=
  pairOK_exacto_of_box t27 t62 (bbox t27.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_27_63 : pairOK_exacto t27 t63 = true :=
  pairOK_exacto_of_box t27 t63 (bbox t27.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_27_64 : pairOK_exacto t27 t64 = true :=
  pairOK_exacto_of_box t27 t64 (bbox t27.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_27_65 : pairOK_exacto t27 t65 = true :=
  pairOK_exacto_of_box t27 t65 (bbox t27.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_27_66 : pairOK_exacto t27 t66 = true :=
  pairOK_exacto_of_box t27 t66 (bbox t27.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_27_67 : pairOK_exacto t27 t67 = true :=
  pairOK_exacto_of_box t27 t67 (bbox t27.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_27_68 : pairOK_exacto t27 t68 = true :=
  pairOK_exacto_of_box t27 t68 (bbox t27.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_27_69 : pairOK_exacto t27 t69 = true :=
  pairOK_exacto_of_box t27 t69 (bbox t27.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_27_70 : pairOK_exacto t27 t70 = true :=
  pairOK_exacto_of_box t27 t70 (bbox t27.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_27_71 : pairOK_exacto t27 t71 = true :=
  pairOK_exacto_of_box t27 t71 (bbox t27.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_27_72 : pairOK_exacto t27 t72 = true :=
  pairOK_exacto_of_box t27 t72 (bbox t27.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_27_73 : pairOK_exacto t27 t73 = true :=
  pairOK_exacto_of_box t27 t73 (bbox t27.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_27_74 : pairOK_exacto t27 t74 = true :=
  pairOK_exacto_of_edges t27 t74 (bbox t27.verts) (bbox t74.verts) rfl rfl (by
    rw [par_27_74]
    simp [colf_27_74])
theorem exacto_27_75 : pairOK_exacto t27 t75 = true :=
  pairOK_exacto_of_box t27 t75 (bbox t27.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_27_76 : pairOK_exacto t27 t76 = true :=
  pairOK_exacto_of_box t27 t76 (bbox t27.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_28_0 : pairOK_exacto t28 t0 = true :=
  pairOK_exacto_of_box t28 t0 (bbox t28.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_28_1 : pairOK_exacto t28 t1 = true :=
  pairOK_exacto_of_box t28 t1 (bbox t28.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_28_2 : pairOK_exacto t28 t2 = true :=
  pairOK_exacto_of_box t28 t2 (bbox t28.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_28_3 : pairOK_exacto t28 t3 = true :=
  pairOK_exacto_of_box t28 t3 (bbox t28.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_28_4 : pairOK_exacto t28 t4 = true :=
  pairOK_exacto_of_box t28 t4 (bbox t28.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_28_5 : pairOK_exacto t28 t5 = true :=
  pairOK_exacto_of_box t28 t5 (bbox t28.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_28_6 : pairOK_exacto t28 t6 = true :=
  pairOK_exacto_of_box t28 t6 (bbox t28.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_28_7 : pairOK_exacto t28 t7 = true :=
  pairOK_exacto_of_box t28 t7 (bbox t28.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_28_8 : pairOK_exacto t28 t8 = true :=
  pairOK_exacto_of_box t28 t8 (bbox t28.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_28_9 : pairOK_exacto t28 t9 = true :=
  pairOK_exacto_of_box t28 t9 (bbox t28.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_28_10 : pairOK_exacto t28 t10 = true :=
  pairOK_exacto_of_box t28 t10 (bbox t28.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_28_11 : pairOK_exacto t28 t11 = true :=
  pairOK_exacto_of_box t28 t11 (bbox t28.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_28_12 : pairOK_exacto t28 t12 = true :=
  pairOK_exacto_of_box t28 t12 (bbox t28.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_28_13 : pairOK_exacto t28 t13 = true :=
  pairOK_exacto_of_box t28 t13 (bbox t28.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_28_14 : pairOK_exacto t28 t14 = true :=
  pairOK_exacto_of_box t28 t14 (bbox t28.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_28_15 : pairOK_exacto t28 t15 = true :=
  pairOK_exacto_of_box t28 t15 (bbox t28.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_28_16 : pairOK_exacto t28 t16 = true :=
  pairOK_exacto_of_box t28 t16 (bbox t28.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_28_17 : pairOK_exacto t28 t17 = true :=
  pairOK_exacto_of_box t28 t17 (bbox t28.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_28_18 : pairOK_exacto t28 t18 = true :=
  pairOK_exacto_of_box t28 t18 (bbox t28.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_28_19 : pairOK_exacto t28 t19 = true :=
  pairOK_exacto_of_box t28 t19 (bbox t28.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_28_20 : pairOK_exacto t28 t20 = true :=
  pairOK_exacto_of_box t28 t20 (bbox t28.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_28_21 : pairOK_exacto t28 t21 = true :=
  pairOK_exacto_of_box t28 t21 (bbox t28.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_28_22 : pairOK_exacto t28 t22 = true :=
  pairOK_exacto_of_box t28 t22 (bbox t28.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_28_23 : pairOK_exacto t28 t23 = true :=
  pairOK_exacto_of_box t28 t23 (bbox t28.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_28_24 : pairOK_exacto t28 t24 = true :=
  pairOK_exacto_of_box t28 t24 (bbox t28.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_28_25 : pairOK_exacto t28 t25 = true :=
  pairOK_exacto_of_edges t28 t25 (bbox t28.verts) (bbox t25.verts) rfl rfl (by
    rw [pairOK_comm, par_25_28]
    simp [colf_28_25])
theorem exacto_28_26 : pairOK_exacto t28 t26 = true :=
  pairOK_exacto_of_edges t28 t26 (bbox t28.verts) (bbox t26.verts) rfl rfl (by
    rw [pairOK_comm, par_26_28]
    simp [colf_28_26])
theorem exacto_28_27 : pairOK_exacto t28 t27 = true :=
  pairOK_exacto_of_edges t28 t27 (bbox t28.verts) (bbox t27.verts) rfl rfl (by
    rw [pairOK_comm, par_27_28]
    simp [colf_28_27])
theorem exacto_28_29 : pairOK_exacto t28 t29 = true :=
  pairOK_exacto_of_edges t28 t29 (bbox t28.verts) (bbox t29.verts) rfl rfl (by
    rw [par_28_29]
    simp [colf_28_29])
theorem exacto_28_30 : pairOK_exacto t28 t30 = true :=
  pairOK_exacto_of_box t28 t30 (bbox t28.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_28_31 : pairOK_exacto t28 t31 = true :=
  pairOK_exacto_of_edges t28 t31 (bbox t28.verts) (bbox t31.verts) rfl rfl (by
    rw [par_28_31]
    simp [colf_28_31])
theorem exacto_28_32 : pairOK_exacto t28 t32 = true :=
  pairOK_exacto_of_box t28 t32 (bbox t28.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_28_33 : pairOK_exacto t28 t33 = true :=
  pairOK_exacto_of_edges t28 t33 (bbox t28.verts) (bbox t33.verts) rfl rfl (by
    rw [par_28_33]
    simp [colf_28_33])
theorem exacto_28_34 : pairOK_exacto t28 t34 = true :=
  pairOK_exacto_of_box t28 t34 (bbox t28.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_28_35 : pairOK_exacto t28 t35 = true :=
  pairOK_exacto_of_box t28 t35 (bbox t28.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_28_36 : pairOK_exacto t28 t36 = true :=
  pairOK_exacto_of_box t28 t36 (bbox t28.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_28_37 : pairOK_exacto t28 t37 = true :=
  pairOK_exacto_of_box t28 t37 (bbox t28.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_28_38 : pairOK_exacto t28 t38 = true :=
  pairOK_exacto_of_box t28 t38 (bbox t28.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_28_39 : pairOK_exacto t28 t39 = true :=
  pairOK_exacto_of_box t28 t39 (bbox t28.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_28_40 : pairOK_exacto t28 t40 = true :=
  pairOK_exacto_of_box t28 t40 (bbox t28.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_28_41 : pairOK_exacto t28 t41 = true :=
  pairOK_exacto_of_box t28 t41 (bbox t28.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_28_42 : pairOK_exacto t28 t42 = true :=
  pairOK_exacto_of_box t28 t42 (bbox t28.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_28_43 : pairOK_exacto t28 t43 = true :=
  pairOK_exacto_of_box t28 t43 (bbox t28.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_28_44 : pairOK_exacto t28 t44 = true :=
  pairOK_exacto_of_box t28 t44 (bbox t28.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_28_45 : pairOK_exacto t28 t45 = true :=
  pairOK_exacto_of_box t28 t45 (bbox t28.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_28_46 : pairOK_exacto t28 t46 = true :=
  pairOK_exacto_of_box t28 t46 (bbox t28.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_28_47 : pairOK_exacto t28 t47 = true :=
  pairOK_exacto_of_box t28 t47 (bbox t28.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_28_48 : pairOK_exacto t28 t48 = true :=
  pairOK_exacto_of_edges t28 t48 (bbox t28.verts) (bbox t48.verts) rfl rfl (by
    rw [par_28_48]
    simp [colf_28_48])
theorem exacto_28_49 : pairOK_exacto t28 t49 = true :=
  pairOK_exacto_of_edges t28 t49 (bbox t28.verts) (bbox t49.verts) rfl rfl (by
    rw [par_28_49]
    simp [colf_28_49])
theorem exacto_28_50 : pairOK_exacto t28 t50 = true :=
  pairOK_exacto_of_box t28 t50 (bbox t28.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_28_51 : pairOK_exacto t28 t51 = true :=
  pairOK_exacto_of_box t28 t51 (bbox t28.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_28_52 : pairOK_exacto t28 t52 = true :=
  pairOK_exacto_of_box t28 t52 (bbox t28.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_28_53 : pairOK_exacto t28 t53 = true :=
  pairOK_exacto_of_box t28 t53 (bbox t28.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_28_54 : pairOK_exacto t28 t54 = true :=
  pairOK_exacto_of_box t28 t54 (bbox t28.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_28_55 : pairOK_exacto t28 t55 = true :=
  pairOK_exacto_of_box t28 t55 (bbox t28.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_28_56 : pairOK_exacto t28 t56 = true :=
  pairOK_exacto_of_box t28 t56 (bbox t28.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_28_57 : pairOK_exacto t28 t57 = true :=
  pairOK_exacto_of_box t28 t57 (bbox t28.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_28_58 : pairOK_exacto t28 t58 = true :=
  pairOK_exacto_of_box t28 t58 (bbox t28.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_28_59 : pairOK_exacto t28 t59 = true :=
  pairOK_exacto_of_box t28 t59 (bbox t28.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_28_60 : pairOK_exacto t28 t60 = true :=
  pairOK_exacto_of_box t28 t60 (bbox t28.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_28_61 : pairOK_exacto t28 t61 = true :=
  pairOK_exacto_of_box t28 t61 (bbox t28.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_28_62 : pairOK_exacto t28 t62 = true :=
  pairOK_exacto_of_box t28 t62 (bbox t28.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_28_63 : pairOK_exacto t28 t63 = true :=
  pairOK_exacto_of_box t28 t63 (bbox t28.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_28_64 : pairOK_exacto t28 t64 = true :=
  pairOK_exacto_of_box t28 t64 (bbox t28.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_28_65 : pairOK_exacto t28 t65 = true :=
  pairOK_exacto_of_box t28 t65 (bbox t28.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_28_66 : pairOK_exacto t28 t66 = true :=
  pairOK_exacto_of_box t28 t66 (bbox t28.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_28_67 : pairOK_exacto t28 t67 = true :=
  pairOK_exacto_of_box t28 t67 (bbox t28.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_28_68 : pairOK_exacto t28 t68 = true :=
  pairOK_exacto_of_box t28 t68 (bbox t28.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_28_69 : pairOK_exacto t28 t69 = true :=
  pairOK_exacto_of_box t28 t69 (bbox t28.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_28_70 : pairOK_exacto t28 t70 = true :=
  pairOK_exacto_of_box t28 t70 (bbox t28.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_28_71 : pairOK_exacto t28 t71 = true :=
  pairOK_exacto_of_box t28 t71 (bbox t28.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_28_72 : pairOK_exacto t28 t72 = true :=
  pairOK_exacto_of_box t28 t72 (bbox t28.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_28_73 : pairOK_exacto t28 t73 = true :=
  pairOK_exacto_of_box t28 t73 (bbox t28.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_28_74 : pairOK_exacto t28 t74 = true :=
  pairOK_exacto_of_box t28 t74 (bbox t28.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_28_75 : pairOK_exacto t28 t75 = true :=
  pairOK_exacto_of_box t28 t75 (bbox t28.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_28_76 : pairOK_exacto t28 t76 = true :=
  pairOK_exacto_of_box t28 t76 (bbox t28.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_29_0 : pairOK_exacto t29 t0 = true :=
  pairOK_exacto_of_box t29 t0 (bbox t29.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_29_1 : pairOK_exacto t29 t1 = true :=
  pairOK_exacto_of_box t29 t1 (bbox t29.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_29_2 : pairOK_exacto t29 t2 = true :=
  pairOK_exacto_of_box t29 t2 (bbox t29.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_29_3 : pairOK_exacto t29 t3 = true :=
  pairOK_exacto_of_box t29 t3 (bbox t29.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_29_4 : pairOK_exacto t29 t4 = true :=
  pairOK_exacto_of_box t29 t4 (bbox t29.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_29_5 : pairOK_exacto t29 t5 = true :=
  pairOK_exacto_of_box t29 t5 (bbox t29.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_29_6 : pairOK_exacto t29 t6 = true :=
  pairOK_exacto_of_box t29 t6 (bbox t29.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_29_7 : pairOK_exacto t29 t7 = true :=
  pairOK_exacto_of_box t29 t7 (bbox t29.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_29_8 : pairOK_exacto t29 t8 = true :=
  pairOK_exacto_of_box t29 t8 (bbox t29.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_29_9 : pairOK_exacto t29 t9 = true :=
  pairOK_exacto_of_box t29 t9 (bbox t29.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_29_10 : pairOK_exacto t29 t10 = true :=
  pairOK_exacto_of_box t29 t10 (bbox t29.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_29_11 : pairOK_exacto t29 t11 = true :=
  pairOK_exacto_of_box t29 t11 (bbox t29.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_29_12 : pairOK_exacto t29 t12 = true :=
  pairOK_exacto_of_box t29 t12 (bbox t29.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_29_13 : pairOK_exacto t29 t13 = true :=
  pairOK_exacto_of_box t29 t13 (bbox t29.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_29_14 : pairOK_exacto t29 t14 = true :=
  pairOK_exacto_of_box t29 t14 (bbox t29.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_29_15 : pairOK_exacto t29 t15 = true :=
  pairOK_exacto_of_box t29 t15 (bbox t29.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_29_16 : pairOK_exacto t29 t16 = true :=
  pairOK_exacto_of_box t29 t16 (bbox t29.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_29_17 : pairOK_exacto t29 t17 = true :=
  pairOK_exacto_of_box t29 t17 (bbox t29.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_29_18 : pairOK_exacto t29 t18 = true :=
  pairOK_exacto_of_box t29 t18 (bbox t29.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_29_19 : pairOK_exacto t29 t19 = true :=
  pairOK_exacto_of_box t29 t19 (bbox t29.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_29_20 : pairOK_exacto t29 t20 = true :=
  pairOK_exacto_of_box t29 t20 (bbox t29.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_29_21 : pairOK_exacto t29 t21 = true :=
  pairOK_exacto_of_box t29 t21 (bbox t29.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_29_22 : pairOK_exacto t29 t22 = true :=
  pairOK_exacto_of_box t29 t22 (bbox t29.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_29_23 : pairOK_exacto t29 t23 = true :=
  pairOK_exacto_of_box t29 t23 (bbox t29.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_29_24 : pairOK_exacto t29 t24 = true :=
  pairOK_exacto_of_box t29 t24 (bbox t29.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_29_25 : pairOK_exacto t29 t25 = true :=
  pairOK_exacto_of_box t29 t25 (bbox t29.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_29_26 : pairOK_exacto t29 t26 = true :=
  pairOK_exacto_of_edges t29 t26 (bbox t29.verts) (bbox t26.verts) rfl rfl (by
    rw [pairOK_comm, par_26_29]
    simp [colf_29_26])
theorem exacto_29_27 : pairOK_exacto t29 t27 = true :=
  pairOK_exacto_of_box t29 t27 (bbox t29.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_29_28 : pairOK_exacto t29 t28 = true :=
  pairOK_exacto_of_edges t29 t28 (bbox t29.verts) (bbox t28.verts) rfl rfl (by
    rw [pairOK_comm, par_28_29]
    simp [colf_29_28])
theorem exacto_29_30 : pairOK_exacto t29 t30 = true :=
  pairOK_exacto_of_edges t29 t30 (bbox t29.verts) (bbox t30.verts) rfl rfl (by
    rw [par_29_30]
    simp [colf_29_30])
theorem exacto_29_31 : pairOK_exacto t29 t31 = true :=
  pairOK_exacto_of_edges t29 t31 (bbox t29.verts) (bbox t31.verts) rfl rfl (by
    rw [par_29_31]
    simp [colf_29_31])
theorem exacto_29_32 : pairOK_exacto t29 t32 = true :=
  pairOK_exacto_of_box t29 t32 (bbox t29.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_29_33 : pairOK_exacto t29 t33 = true :=
  pairOK_exacto_of_edges t29 t33 (bbox t29.verts) (bbox t33.verts) rfl rfl (by
    rw [par_29_33]
    simp [colf_29_33])
theorem exacto_29_34 : pairOK_exacto t29 t34 = true :=
  pairOK_exacto_of_box t29 t34 (bbox t29.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_29_35 : pairOK_exacto t29 t35 = true :=
  pairOK_exacto_of_box t29 t35 (bbox t29.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_29_36 : pairOK_exacto t29 t36 = true :=
  pairOK_exacto_of_box t29 t36 (bbox t29.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_29_37 : pairOK_exacto t29 t37 = true :=
  pairOK_exacto_of_box t29 t37 (bbox t29.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_29_38 : pairOK_exacto t29 t38 = true :=
  pairOK_exacto_of_box t29 t38 (bbox t29.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_29_39 : pairOK_exacto t29 t39 = true :=
  pairOK_exacto_of_box t29 t39 (bbox t29.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_29_40 : pairOK_exacto t29 t40 = true :=
  pairOK_exacto_of_box t29 t40 (bbox t29.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_29_41 : pairOK_exacto t29 t41 = true :=
  pairOK_exacto_of_box t29 t41 (bbox t29.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_29_42 : pairOK_exacto t29 t42 = true :=
  pairOK_exacto_of_box t29 t42 (bbox t29.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_29_43 : pairOK_exacto t29 t43 = true :=
  pairOK_exacto_of_edges t29 t43 (bbox t29.verts) (bbox t43.verts) rfl rfl (by
    rw [par_29_43]
    simp [colf_29_43])
theorem exacto_29_44 : pairOK_exacto t29 t44 = true :=
  pairOK_exacto_of_box t29 t44 (bbox t29.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_29_45 : pairOK_exacto t29 t45 = true :=
  pairOK_exacto_of_box t29 t45 (bbox t29.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_29_46 : pairOK_exacto t29 t46 = true :=
  pairOK_exacto_of_edges t29 t46 (bbox t29.verts) (bbox t46.verts) rfl rfl (by
    rw [par_29_46]
    simp [colf_29_46])
theorem exacto_29_47 : pairOK_exacto t29 t47 = true :=
  pairOK_exacto_of_box t29 t47 (bbox t29.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_29_48 : pairOK_exacto t29 t48 = true :=
  pairOK_exacto_of_box t29 t48 (bbox t29.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_29_49 : pairOK_exacto t29 t49 = true :=
  pairOK_exacto_of_box t29 t49 (bbox t29.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_29_50 : pairOK_exacto t29 t50 = true :=
  pairOK_exacto_of_box t29 t50 (bbox t29.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_29_51 : pairOK_exacto t29 t51 = true :=
  pairOK_exacto_of_box t29 t51 (bbox t29.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_29_52 : pairOK_exacto t29 t52 = true :=
  pairOK_exacto_of_box t29 t52 (bbox t29.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_29_53 : pairOK_exacto t29 t53 = true :=
  pairOK_exacto_of_box t29 t53 (bbox t29.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_29_54 : pairOK_exacto t29 t54 = true :=
  pairOK_exacto_of_box t29 t54 (bbox t29.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_29_55 : pairOK_exacto t29 t55 = true :=
  pairOK_exacto_of_box t29 t55 (bbox t29.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_29_56 : pairOK_exacto t29 t56 = true :=
  pairOK_exacto_of_box t29 t56 (bbox t29.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_29_57 : pairOK_exacto t29 t57 = true :=
  pairOK_exacto_of_box t29 t57 (bbox t29.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_29_58 : pairOK_exacto t29 t58 = true :=
  pairOK_exacto_of_box t29 t58 (bbox t29.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_29_59 : pairOK_exacto t29 t59 = true :=
  pairOK_exacto_of_box t29 t59 (bbox t29.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_29_60 : pairOK_exacto t29 t60 = true :=
  pairOK_exacto_of_box t29 t60 (bbox t29.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_29_61 : pairOK_exacto t29 t61 = true :=
  pairOK_exacto_of_box t29 t61 (bbox t29.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_29_62 : pairOK_exacto t29 t62 = true :=
  pairOK_exacto_of_box t29 t62 (bbox t29.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_29_63 : pairOK_exacto t29 t63 = true :=
  pairOK_exacto_of_box t29 t63 (bbox t29.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_29_64 : pairOK_exacto t29 t64 = true :=
  pairOK_exacto_of_box t29 t64 (bbox t29.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_29_65 : pairOK_exacto t29 t65 = true :=
  pairOK_exacto_of_box t29 t65 (bbox t29.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_29_66 : pairOK_exacto t29 t66 = true :=
  pairOK_exacto_of_box t29 t66 (bbox t29.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_29_67 : pairOK_exacto t29 t67 = true :=
  pairOK_exacto_of_box t29 t67 (bbox t29.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_29_68 : pairOK_exacto t29 t68 = true :=
  pairOK_exacto_of_box t29 t68 (bbox t29.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_29_69 : pairOK_exacto t29 t69 = true :=
  pairOK_exacto_of_box t29 t69 (bbox t29.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_29_70 : pairOK_exacto t29 t70 = true :=
  pairOK_exacto_of_box t29 t70 (bbox t29.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_29_71 : pairOK_exacto t29 t71 = true :=
  pairOK_exacto_of_box t29 t71 (bbox t29.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_29_72 : pairOK_exacto t29 t72 = true :=
  pairOK_exacto_of_box t29 t72 (bbox t29.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_29_73 : pairOK_exacto t29 t73 = true :=
  pairOK_exacto_of_box t29 t73 (bbox t29.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_29_74 : pairOK_exacto t29 t74 = true :=
  pairOK_exacto_of_box t29 t74 (bbox t29.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_29_75 : pairOK_exacto t29 t75 = true :=
  pairOK_exacto_of_box t29 t75 (bbox t29.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_29_76 : pairOK_exacto t29 t76 = true :=
  pairOK_exacto_of_box t29 t76 (bbox t29.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_30_0 : pairOK_exacto t30 t0 = true :=
  pairOK_exacto_of_box t30 t0 (bbox t30.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_30_1 : pairOK_exacto t30 t1 = true :=
  pairOK_exacto_of_box t30 t1 (bbox t30.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_30_2 : pairOK_exacto t30 t2 = true :=
  pairOK_exacto_of_box t30 t2 (bbox t30.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_30_3 : pairOK_exacto t30 t3 = true :=
  pairOK_exacto_of_box t30 t3 (bbox t30.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_30_4 : pairOK_exacto t30 t4 = true :=
  pairOK_exacto_of_box t30 t4 (bbox t30.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_30_5 : pairOK_exacto t30 t5 = true :=
  pairOK_exacto_of_box t30 t5 (bbox t30.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_30_6 : pairOK_exacto t30 t6 = true :=
  pairOK_exacto_of_box t30 t6 (bbox t30.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_30_7 : pairOK_exacto t30 t7 = true :=
  pairOK_exacto_of_box t30 t7 (bbox t30.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_30_8 : pairOK_exacto t30 t8 = true :=
  pairOK_exacto_of_box t30 t8 (bbox t30.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_30_9 : pairOK_exacto t30 t9 = true :=
  pairOK_exacto_of_box t30 t9 (bbox t30.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_30_10 : pairOK_exacto t30 t10 = true :=
  pairOK_exacto_of_box t30 t10 (bbox t30.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_30_11 : pairOK_exacto t30 t11 = true :=
  pairOK_exacto_of_box t30 t11 (bbox t30.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_30_12 : pairOK_exacto t30 t12 = true :=
  pairOK_exacto_of_box t30 t12 (bbox t30.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_30_13 : pairOK_exacto t30 t13 = true :=
  pairOK_exacto_of_box t30 t13 (bbox t30.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_30_14 : pairOK_exacto t30 t14 = true :=
  pairOK_exacto_of_box t30 t14 (bbox t30.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_30_15 : pairOK_exacto t30 t15 = true :=
  pairOK_exacto_of_box t30 t15 (bbox t30.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_30_16 : pairOK_exacto t30 t16 = true :=
  pairOK_exacto_of_box t30 t16 (bbox t30.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_30_17 : pairOK_exacto t30 t17 = true :=
  pairOK_exacto_of_box t30 t17 (bbox t30.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_30_18 : pairOK_exacto t30 t18 = true :=
  pairOK_exacto_of_box t30 t18 (bbox t30.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_30_19 : pairOK_exacto t30 t19 = true :=
  pairOK_exacto_of_box t30 t19 (bbox t30.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_30_20 : pairOK_exacto t30 t20 = true :=
  pairOK_exacto_of_box t30 t20 (bbox t30.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_30_21 : pairOK_exacto t30 t21 = true :=
  pairOK_exacto_of_box t30 t21 (bbox t30.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_30_22 : pairOK_exacto t30 t22 = true :=
  pairOK_exacto_of_box t30 t22 (bbox t30.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_30_23 : pairOK_exacto t30 t23 = true :=
  pairOK_exacto_of_box t30 t23 (bbox t30.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_30_24 : pairOK_exacto t30 t24 = true :=
  pairOK_exacto_of_box t30 t24 (bbox t30.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_30_25 : pairOK_exacto t30 t25 = true :=
  pairOK_exacto_of_box t30 t25 (bbox t30.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_30_26 : pairOK_exacto t30 t26 = true :=
  pairOK_exacto_of_edges t30 t26 (bbox t30.verts) (bbox t26.verts) rfl rfl (by
    rw [pairOK_comm, par_26_30]
    simp [colf_30_26])
theorem exacto_30_27 : pairOK_exacto t30 t27 = true :=
  pairOK_exacto_of_box t30 t27 (bbox t30.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_30_28 : pairOK_exacto t30 t28 = true :=
  pairOK_exacto_of_box t30 t28 (bbox t30.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_30_29 : pairOK_exacto t30 t29 = true :=
  pairOK_exacto_of_edges t30 t29 (bbox t30.verts) (bbox t29.verts) rfl rfl (by
    rw [pairOK_comm, par_29_30]
    simp [colf_30_29])
theorem exacto_30_31 : pairOK_exacto t30 t31 = true :=
  pairOK_exacto_of_box t30 t31 (bbox t30.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_30_32 : pairOK_exacto t30 t32 = true :=
  pairOK_exacto_of_edges t30 t32 (bbox t30.verts) (bbox t32.verts) rfl rfl (by
    rw [par_30_32]
    simp [colf_30_32])
theorem exacto_30_33 : pairOK_exacto t30 t33 = true :=
  pairOK_exacto_of_edges t30 t33 (bbox t30.verts) (bbox t33.verts) rfl rfl (by
    rw [par_30_33]
    simp [colf_30_33])
theorem exacto_30_34 : pairOK_exacto t30 t34 = true :=
  pairOK_exacto_of_edges t30 t34 (bbox t30.verts) (bbox t34.verts) rfl rfl (by
    rw [par_30_34]
    simp [colf_30_34])
theorem exacto_30_35 : pairOK_exacto t30 t35 = true :=
  pairOK_exacto_of_edges t30 t35 (bbox t30.verts) (bbox t35.verts) rfl rfl (by
    rw [par_30_35]
    simp [colf_30_35])
theorem exacto_30_36 : pairOK_exacto t30 t36 = true :=
  pairOK_exacto_of_box t30 t36 (bbox t30.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_30_37 : pairOK_exacto t30 t37 = true :=
  pairOK_exacto_of_box t30 t37 (bbox t30.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_30_38 : pairOK_exacto t30 t38 = true :=
  pairOK_exacto_of_box t30 t38 (bbox t30.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_30_39 : pairOK_exacto t30 t39 = true :=
  pairOK_exacto_of_box t30 t39 (bbox t30.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_30_40 : pairOK_exacto t30 t40 = true :=
  pairOK_exacto_of_box t30 t40 (bbox t30.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_30_41 : pairOK_exacto t30 t41 = true :=
  pairOK_exacto_of_box t30 t41 (bbox t30.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_30_42 : pairOK_exacto t30 t42 = true :=
  pairOK_exacto_of_box t30 t42 (bbox t30.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_30_43 : pairOK_exacto t30 t43 = true :=
  pairOK_exacto_of_edges t30 t43 (bbox t30.verts) (bbox t43.verts) rfl rfl (by
    rw [par_30_43]
    simp [colf_30_43])
theorem exacto_30_44 : pairOK_exacto t30 t44 = true :=
  pairOK_exacto_of_box t30 t44 (bbox t30.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_30_45 : pairOK_exacto t30 t45 = true :=
  pairOK_exacto_of_box t30 t45 (bbox t30.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_30_46 : pairOK_exacto t30 t46 = true :=
  pairOK_exacto_of_edges t30 t46 (bbox t30.verts) (bbox t46.verts) rfl rfl (by
    rw [par_30_46]
    simp [colf_30_46])
theorem exacto_30_47 : pairOK_exacto t30 t47 = true :=
  pairOK_exacto_of_box t30 t47 (bbox t30.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_30_48 : pairOK_exacto t30 t48 = true :=
  pairOK_exacto_of_box t30 t48 (bbox t30.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_30_49 : pairOK_exacto t30 t49 = true :=
  pairOK_exacto_of_box t30 t49 (bbox t30.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_30_50 : pairOK_exacto t30 t50 = true :=
  pairOK_exacto_of_box t30 t50 (bbox t30.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_30_51 : pairOK_exacto t30 t51 = true :=
  pairOK_exacto_of_box t30 t51 (bbox t30.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_30_52 : pairOK_exacto t30 t52 = true :=
  pairOK_exacto_of_box t30 t52 (bbox t30.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_30_53 : pairOK_exacto t30 t53 = true :=
  pairOK_exacto_of_box t30 t53 (bbox t30.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_30_54 : pairOK_exacto t30 t54 = true :=
  pairOK_exacto_of_box t30 t54 (bbox t30.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_30_55 : pairOK_exacto t30 t55 = true :=
  pairOK_exacto_of_box t30 t55 (bbox t30.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_30_56 : pairOK_exacto t30 t56 = true :=
  pairOK_exacto_of_box t30 t56 (bbox t30.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_30_57 : pairOK_exacto t30 t57 = true :=
  pairOK_exacto_of_box t30 t57 (bbox t30.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_30_58 : pairOK_exacto t30 t58 = true :=
  pairOK_exacto_of_box t30 t58 (bbox t30.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_30_59 : pairOK_exacto t30 t59 = true :=
  pairOK_exacto_of_box t30 t59 (bbox t30.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_30_60 : pairOK_exacto t30 t60 = true :=
  pairOK_exacto_of_box t30 t60 (bbox t30.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_30_61 : pairOK_exacto t30 t61 = true :=
  pairOK_exacto_of_box t30 t61 (bbox t30.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_30_62 : pairOK_exacto t30 t62 = true :=
  pairOK_exacto_of_box t30 t62 (bbox t30.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_30_63 : pairOK_exacto t30 t63 = true :=
  pairOK_exacto_of_box t30 t63 (bbox t30.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_30_64 : pairOK_exacto t30 t64 = true :=
  pairOK_exacto_of_box t30 t64 (bbox t30.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_30_65 : pairOK_exacto t30 t65 = true :=
  pairOK_exacto_of_box t30 t65 (bbox t30.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_30_66 : pairOK_exacto t30 t66 = true :=
  pairOK_exacto_of_box t30 t66 (bbox t30.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_30_67 : pairOK_exacto t30 t67 = true :=
  pairOK_exacto_of_box t30 t67 (bbox t30.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_30_68 : pairOK_exacto t30 t68 = true :=
  pairOK_exacto_of_box t30 t68 (bbox t30.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_30_69 : pairOK_exacto t30 t69 = true :=
  pairOK_exacto_of_box t30 t69 (bbox t30.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_30_70 : pairOK_exacto t30 t70 = true :=
  pairOK_exacto_of_box t30 t70 (bbox t30.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_30_71 : pairOK_exacto t30 t71 = true :=
  pairOK_exacto_of_box t30 t71 (bbox t30.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_30_72 : pairOK_exacto t30 t72 = true :=
  pairOK_exacto_of_box t30 t72 (bbox t30.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_30_73 : pairOK_exacto t30 t73 = true :=
  pairOK_exacto_of_box t30 t73 (bbox t30.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_30_74 : pairOK_exacto t30 t74 = true :=
  pairOK_exacto_of_box t30 t74 (bbox t30.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_30_75 : pairOK_exacto t30 t75 = true :=
  pairOK_exacto_of_box t30 t75 (bbox t30.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_30_76 : pairOK_exacto t30 t76 = true :=
  pairOK_exacto_of_box t30 t76 (bbox t30.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_31_0 : pairOK_exacto t31 t0 = true :=
  pairOK_exacto_of_box t31 t0 (bbox t31.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_31_1 : pairOK_exacto t31 t1 = true :=
  pairOK_exacto_of_box t31 t1 (bbox t31.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_31_2 : pairOK_exacto t31 t2 = true :=
  pairOK_exacto_of_box t31 t2 (bbox t31.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_31_3 : pairOK_exacto t31 t3 = true :=
  pairOK_exacto_of_box t31 t3 (bbox t31.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_31_4 : pairOK_exacto t31 t4 = true :=
  pairOK_exacto_of_box t31 t4 (bbox t31.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_31_5 : pairOK_exacto t31 t5 = true :=
  pairOK_exacto_of_box t31 t5 (bbox t31.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_31_6 : pairOK_exacto t31 t6 = true :=
  pairOK_exacto_of_box t31 t6 (bbox t31.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_31_7 : pairOK_exacto t31 t7 = true :=
  pairOK_exacto_of_box t31 t7 (bbox t31.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_31_8 : pairOK_exacto t31 t8 = true :=
  pairOK_exacto_of_box t31 t8 (bbox t31.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_31_9 : pairOK_exacto t31 t9 = true :=
  pairOK_exacto_of_box t31 t9 (bbox t31.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_31_10 : pairOK_exacto t31 t10 = true :=
  pairOK_exacto_of_box t31 t10 (bbox t31.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_31_11 : pairOK_exacto t31 t11 = true :=
  pairOK_exacto_of_box t31 t11 (bbox t31.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_31_12 : pairOK_exacto t31 t12 = true :=
  pairOK_exacto_of_box t31 t12 (bbox t31.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_31_13 : pairOK_exacto t31 t13 = true :=
  pairOK_exacto_of_box t31 t13 (bbox t31.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_31_14 : pairOK_exacto t31 t14 = true :=
  pairOK_exacto_of_box t31 t14 (bbox t31.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_31_15 : pairOK_exacto t31 t15 = true :=
  pairOK_exacto_of_box t31 t15 (bbox t31.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_31_16 : pairOK_exacto t31 t16 = true :=
  pairOK_exacto_of_box t31 t16 (bbox t31.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_31_17 : pairOK_exacto t31 t17 = true :=
  pairOK_exacto_of_box t31 t17 (bbox t31.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_31_18 : pairOK_exacto t31 t18 = true :=
  pairOK_exacto_of_box t31 t18 (bbox t31.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_31_19 : pairOK_exacto t31 t19 = true :=
  pairOK_exacto_of_box t31 t19 (bbox t31.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_31_20 : pairOK_exacto t31 t20 = true :=
  pairOK_exacto_of_box t31 t20 (bbox t31.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_31_21 : pairOK_exacto t31 t21 = true :=
  pairOK_exacto_of_box t31 t21 (bbox t31.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_31_22 : pairOK_exacto t31 t22 = true :=
  pairOK_exacto_of_box t31 t22 (bbox t31.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_31_23 : pairOK_exacto t31 t23 = true :=
  pairOK_exacto_of_box t31 t23 (bbox t31.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_31_24 : pairOK_exacto t31 t24 = true :=
  pairOK_exacto_of_box t31 t24 (bbox t31.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_31_25 : pairOK_exacto t31 t25 = true :=
  pairOK_exacto_of_edges t31 t25 (bbox t31.verts) (bbox t25.verts) rfl rfl (by
    rw [pairOK_comm, par_25_31]
    simp [colf_31_25])
theorem exacto_31_26 : pairOK_exacto t31 t26 = true :=
  pairOK_exacto_of_box t31 t26 (bbox t31.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_31_27 : pairOK_exacto t31 t27 = true :=
  pairOK_exacto_of_box t31 t27 (bbox t31.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_31_28 : pairOK_exacto t31 t28 = true :=
  pairOK_exacto_of_edges t31 t28 (bbox t31.verts) (bbox t28.verts) rfl rfl (by
    rw [pairOK_comm, par_28_31]
    simp [colf_31_28])
theorem exacto_31_29 : pairOK_exacto t31 t29 = true :=
  pairOK_exacto_of_edges t31 t29 (bbox t31.verts) (bbox t29.verts) rfl rfl (by
    rw [pairOK_comm, par_29_31]
    simp [colf_31_29])
theorem exacto_31_30 : pairOK_exacto t31 t30 = true :=
  pairOK_exacto_of_box t31 t30 (bbox t31.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_31_32 : pairOK_exacto t31 t32 = true :=
  pairOK_exacto_of_edges t31 t32 (bbox t31.verts) (bbox t32.verts) rfl rfl (by
    rw [par_31_32]
    simp [colf_31_32])
theorem exacto_31_33 : pairOK_exacto t31 t33 = true :=
  pairOK_exacto_of_edges t31 t33 (bbox t31.verts) (bbox t33.verts) rfl rfl (by
    rw [par_31_33]
    simp [colf_31_33])
theorem exacto_31_34 : pairOK_exacto t31 t34 = true :=
  pairOK_exacto_of_box t31 t34 (bbox t31.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_31_35 : pairOK_exacto t31 t35 = true :=
  pairOK_exacto_of_box t31 t35 (bbox t31.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_31_36 : pairOK_exacto t31 t36 = true :=
  pairOK_exacto_of_box t31 t36 (bbox t31.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_31_37 : pairOK_exacto t31 t37 = true :=
  pairOK_exacto_of_box t31 t37 (bbox t31.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_31_38 : pairOK_exacto t31 t38 = true :=
  pairOK_exacto_of_box t31 t38 (bbox t31.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_31_39 : pairOK_exacto t31 t39 = true :=
  pairOK_exacto_of_box t31 t39 (bbox t31.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_31_40 : pairOK_exacto t31 t40 = true :=
  pairOK_exacto_of_box t31 t40 (bbox t31.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_31_41 : pairOK_exacto t31 t41 = true :=
  pairOK_exacto_of_box t31 t41 (bbox t31.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_31_42 : pairOK_exacto t31 t42 = true :=
  pairOK_exacto_of_box t31 t42 (bbox t31.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_31_43 : pairOK_exacto t31 t43 = true :=
  pairOK_exacto_of_box t31 t43 (bbox t31.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_31_44 : pairOK_exacto t31 t44 = true :=
  pairOK_exacto_of_box t31 t44 (bbox t31.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_31_45 : pairOK_exacto t31 t45 = true :=
  pairOK_exacto_of_box t31 t45 (bbox t31.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_31_46 : pairOK_exacto t31 t46 = true :=
  pairOK_exacto_of_box t31 t46 (bbox t31.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_31_47 : pairOK_exacto t31 t47 = true :=
  pairOK_exacto_of_box t31 t47 (bbox t31.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_31_48 : pairOK_exacto t31 t48 = true :=
  pairOK_exacto_of_box t31 t48 (bbox t31.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_31_49 : pairOK_exacto t31 t49 = true :=
  pairOK_exacto_of_edges t31 t49 (bbox t31.verts) (bbox t49.verts) rfl rfl (by
    rw [par_31_49]
    simp [colf_31_49])
theorem exacto_31_50 : pairOK_exacto t31 t50 = true :=
  pairOK_exacto_of_edges t31 t50 (bbox t31.verts) (bbox t50.verts) rfl rfl (by
    rw [par_31_50]
    simp [colf_31_50])
theorem exacto_31_51 : pairOK_exacto t31 t51 = true :=
  pairOK_exacto_of_box t31 t51 (bbox t31.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_31_52 : pairOK_exacto t31 t52 = true :=
  pairOK_exacto_of_box t31 t52 (bbox t31.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_31_53 : pairOK_exacto t31 t53 = true :=
  pairOK_exacto_of_box t31 t53 (bbox t31.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_31_54 : pairOK_exacto t31 t54 = true :=
  pairOK_exacto_of_box t31 t54 (bbox t31.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_31_55 : pairOK_exacto t31 t55 = true :=
  pairOK_exacto_of_box t31 t55 (bbox t31.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_31_56 : pairOK_exacto t31 t56 = true :=
  pairOK_exacto_of_box t31 t56 (bbox t31.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_31_57 : pairOK_exacto t31 t57 = true :=
  pairOK_exacto_of_box t31 t57 (bbox t31.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_31_58 : pairOK_exacto t31 t58 = true :=
  pairOK_exacto_of_box t31 t58 (bbox t31.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_31_59 : pairOK_exacto t31 t59 = true :=
  pairOK_exacto_of_box t31 t59 (bbox t31.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_31_60 : pairOK_exacto t31 t60 = true :=
  pairOK_exacto_of_box t31 t60 (bbox t31.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_31_61 : pairOK_exacto t31 t61 = true :=
  pairOK_exacto_of_box t31 t61 (bbox t31.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_31_62 : pairOK_exacto t31 t62 = true :=
  pairOK_exacto_of_box t31 t62 (bbox t31.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_31_63 : pairOK_exacto t31 t63 = true :=
  pairOK_exacto_of_box t31 t63 (bbox t31.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_31_64 : pairOK_exacto t31 t64 = true :=
  pairOK_exacto_of_box t31 t64 (bbox t31.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_31_65 : pairOK_exacto t31 t65 = true :=
  pairOK_exacto_of_box t31 t65 (bbox t31.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_31_66 : pairOK_exacto t31 t66 = true :=
  pairOK_exacto_of_box t31 t66 (bbox t31.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_31_67 : pairOK_exacto t31 t67 = true :=
  pairOK_exacto_of_box t31 t67 (bbox t31.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_31_68 : pairOK_exacto t31 t68 = true :=
  pairOK_exacto_of_box t31 t68 (bbox t31.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_31_69 : pairOK_exacto t31 t69 = true :=
  pairOK_exacto_of_box t31 t69 (bbox t31.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_31_70 : pairOK_exacto t31 t70 = true :=
  pairOK_exacto_of_box t31 t70 (bbox t31.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_31_71 : pairOK_exacto t31 t71 = true :=
  pairOK_exacto_of_box t31 t71 (bbox t31.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_31_72 : pairOK_exacto t31 t72 = true :=
  pairOK_exacto_of_box t31 t72 (bbox t31.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_31_73 : pairOK_exacto t31 t73 = true :=
  pairOK_exacto_of_box t31 t73 (bbox t31.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_31_74 : pairOK_exacto t31 t74 = true :=
  pairOK_exacto_of_box t31 t74 (bbox t31.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_31_75 : pairOK_exacto t31 t75 = true :=
  pairOK_exacto_of_box t31 t75 (bbox t31.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_31_76 : pairOK_exacto t31 t76 = true :=
  pairOK_exacto_of_box t31 t76 (bbox t31.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_32_0 : pairOK_exacto t32 t0 = true :=
  pairOK_exacto_of_box t32 t0 (bbox t32.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_32_1 : pairOK_exacto t32 t1 = true :=
  pairOK_exacto_of_box t32 t1 (bbox t32.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_32_2 : pairOK_exacto t32 t2 = true :=
  pairOK_exacto_of_box t32 t2 (bbox t32.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_32_3 : pairOK_exacto t32 t3 = true :=
  pairOK_exacto_of_box t32 t3 (bbox t32.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_32_4 : pairOK_exacto t32 t4 = true :=
  pairOK_exacto_of_box t32 t4 (bbox t32.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_32_5 : pairOK_exacto t32 t5 = true :=
  pairOK_exacto_of_box t32 t5 (bbox t32.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_32_6 : pairOK_exacto t32 t6 = true :=
  pairOK_exacto_of_box t32 t6 (bbox t32.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_32_7 : pairOK_exacto t32 t7 = true :=
  pairOK_exacto_of_box t32 t7 (bbox t32.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_32_8 : pairOK_exacto t32 t8 = true :=
  pairOK_exacto_of_box t32 t8 (bbox t32.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_32_9 : pairOK_exacto t32 t9 = true :=
  pairOK_exacto_of_box t32 t9 (bbox t32.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_32_10 : pairOK_exacto t32 t10 = true :=
  pairOK_exacto_of_box t32 t10 (bbox t32.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_32_11 : pairOK_exacto t32 t11 = true :=
  pairOK_exacto_of_box t32 t11 (bbox t32.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_32_12 : pairOK_exacto t32 t12 = true :=
  pairOK_exacto_of_box t32 t12 (bbox t32.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_32_13 : pairOK_exacto t32 t13 = true :=
  pairOK_exacto_of_box t32 t13 (bbox t32.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_32_14 : pairOK_exacto t32 t14 = true :=
  pairOK_exacto_of_box t32 t14 (bbox t32.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_32_15 : pairOK_exacto t32 t15 = true :=
  pairOK_exacto_of_box t32 t15 (bbox t32.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_32_16 : pairOK_exacto t32 t16 = true :=
  pairOK_exacto_of_box t32 t16 (bbox t32.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_32_17 : pairOK_exacto t32 t17 = true :=
  pairOK_exacto_of_box t32 t17 (bbox t32.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_32_18 : pairOK_exacto t32 t18 = true :=
  pairOK_exacto_of_box t32 t18 (bbox t32.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_32_19 : pairOK_exacto t32 t19 = true :=
  pairOK_exacto_of_box t32 t19 (bbox t32.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_32_20 : pairOK_exacto t32 t20 = true :=
  pairOK_exacto_of_box t32 t20 (bbox t32.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_32_21 : pairOK_exacto t32 t21 = true :=
  pairOK_exacto_of_box t32 t21 (bbox t32.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_32_22 : pairOK_exacto t32 t22 = true :=
  pairOK_exacto_of_box t32 t22 (bbox t32.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_32_23 : pairOK_exacto t32 t23 = true :=
  pairOK_exacto_of_box t32 t23 (bbox t32.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_32_24 : pairOK_exacto t32 t24 = true :=
  pairOK_exacto_of_box t32 t24 (bbox t32.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_32_25 : pairOK_exacto t32 t25 = true :=
  pairOK_exacto_of_box t32 t25 (bbox t32.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_32_26 : pairOK_exacto t32 t26 = true :=
  pairOK_exacto_of_box t32 t26 (bbox t32.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_32_27 : pairOK_exacto t32 t27 = true :=
  pairOK_exacto_of_box t32 t27 (bbox t32.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_32_28 : pairOK_exacto t32 t28 = true :=
  pairOK_exacto_of_box t32 t28 (bbox t32.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_32_29 : pairOK_exacto t32 t29 = true :=
  pairOK_exacto_of_box t32 t29 (bbox t32.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_32_30 : pairOK_exacto t32 t30 = true :=
  pairOK_exacto_of_edges t32 t30 (bbox t32.verts) (bbox t30.verts) rfl rfl (by
    rw [pairOK_comm, par_30_32]
    simp [colf_32_30])
theorem exacto_32_31 : pairOK_exacto t32 t31 = true :=
  pairOK_exacto_of_edges t32 t31 (bbox t32.verts) (bbox t31.verts) rfl rfl (by
    rw [pairOK_comm, par_31_32]
    simp [colf_32_31])
theorem exacto_32_33 : pairOK_exacto t32 t33 = true :=
  pairOK_exacto_of_edges t32 t33 (bbox t32.verts) (bbox t33.verts) rfl rfl (by
    rw [par_32_33]
    simp [colf_32_33])
theorem exacto_32_34 : pairOK_exacto t32 t34 = true :=
  pairOK_exacto_of_edges t32 t34 (bbox t32.verts) (bbox t34.verts) rfl rfl (by
    rw [par_32_34]
    simp [colf_32_34])
theorem exacto_32_35 : pairOK_exacto t32 t35 = true :=
  pairOK_exacto_of_edges t32 t35 (bbox t32.verts) (bbox t35.verts) rfl rfl (by
    rw [par_32_35]
    simp [colf_32_35])
theorem exacto_32_36 : pairOK_exacto t32 t36 = true :=
  pairOK_exacto_of_box t32 t36 (bbox t32.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_32_37 : pairOK_exacto t32 t37 = true :=
  pairOK_exacto_of_box t32 t37 (bbox t32.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_32_38 : pairOK_exacto t32 t38 = true :=
  pairOK_exacto_of_box t32 t38 (bbox t32.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_32_39 : pairOK_exacto t32 t39 = true :=
  pairOK_exacto_of_box t32 t39 (bbox t32.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_32_40 : pairOK_exacto t32 t40 = true :=
  pairOK_exacto_of_box t32 t40 (bbox t32.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_32_41 : pairOK_exacto t32 t41 = true :=
  pairOK_exacto_of_box t32 t41 (bbox t32.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_32_42 : pairOK_exacto t32 t42 = true :=
  pairOK_exacto_of_box t32 t42 (bbox t32.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_32_43 : pairOK_exacto t32 t43 = true :=
  pairOK_exacto_of_box t32 t43 (bbox t32.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_32_44 : pairOK_exacto t32 t44 = true :=
  pairOK_exacto_of_box t32 t44 (bbox t32.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_32_45 : pairOK_exacto t32 t45 = true :=
  pairOK_exacto_of_box t32 t45 (bbox t32.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_32_46 : pairOK_exacto t32 t46 = true :=
  pairOK_exacto_of_box t32 t46 (bbox t32.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_32_47 : pairOK_exacto t32 t47 = true :=
  pairOK_exacto_of_box t32 t47 (bbox t32.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_32_48 : pairOK_exacto t32 t48 = true :=
  pairOK_exacto_of_box t32 t48 (bbox t32.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_32_49 : pairOK_exacto t32 t49 = true :=
  pairOK_exacto_of_box t32 t49 (bbox t32.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_32_50 : pairOK_exacto t32 t50 = true :=
  pairOK_exacto_of_box t32 t50 (bbox t32.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_32_51 : pairOK_exacto t32 t51 = true :=
  pairOK_exacto_of_box t32 t51 (bbox t32.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_32_52 : pairOK_exacto t32 t52 = true :=
  pairOK_exacto_of_box t32 t52 (bbox t32.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_32_53 : pairOK_exacto t32 t53 = true :=
  pairOK_exacto_of_box t32 t53 (bbox t32.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_32_54 : pairOK_exacto t32 t54 = true :=
  pairOK_exacto_of_box t32 t54 (bbox t32.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_32_55 : pairOK_exacto t32 t55 = true :=
  pairOK_exacto_of_box t32 t55 (bbox t32.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_32_56 : pairOK_exacto t32 t56 = true :=
  pairOK_exacto_of_box t32 t56 (bbox t32.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_32_57 : pairOK_exacto t32 t57 = true :=
  pairOK_exacto_of_box t32 t57 (bbox t32.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_32_58 : pairOK_exacto t32 t58 = true :=
  pairOK_exacto_of_box t32 t58 (bbox t32.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_32_59 : pairOK_exacto t32 t59 = true :=
  pairOK_exacto_of_box t32 t59 (bbox t32.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_32_60 : pairOK_exacto t32 t60 = true :=
  pairOK_exacto_of_box t32 t60 (bbox t32.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_32_61 : pairOK_exacto t32 t61 = true :=
  pairOK_exacto_of_box t32 t61 (bbox t32.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_32_62 : pairOK_exacto t32 t62 = true :=
  pairOK_exacto_of_box t32 t62 (bbox t32.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_32_63 : pairOK_exacto t32 t63 = true :=
  pairOK_exacto_of_box t32 t63 (bbox t32.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_32_64 : pairOK_exacto t32 t64 = true :=
  pairOK_exacto_of_box t32 t64 (bbox t32.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_32_65 : pairOK_exacto t32 t65 = true :=
  pairOK_exacto_of_box t32 t65 (bbox t32.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_32_66 : pairOK_exacto t32 t66 = true :=
  pairOK_exacto_of_box t32 t66 (bbox t32.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_32_67 : pairOK_exacto t32 t67 = true :=
  pairOK_exacto_of_box t32 t67 (bbox t32.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_32_68 : pairOK_exacto t32 t68 = true :=
  pairOK_exacto_of_box t32 t68 (bbox t32.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_32_69 : pairOK_exacto t32 t69 = true :=
  pairOK_exacto_of_box t32 t69 (bbox t32.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_32_70 : pairOK_exacto t32 t70 = true :=
  pairOK_exacto_of_box t32 t70 (bbox t32.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_32_71 : pairOK_exacto t32 t71 = true :=
  pairOK_exacto_of_box t32 t71 (bbox t32.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_32_72 : pairOK_exacto t32 t72 = true :=
  pairOK_exacto_of_box t32 t72 (bbox t32.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_32_73 : pairOK_exacto t32 t73 = true :=
  pairOK_exacto_of_box t32 t73 (bbox t32.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_32_74 : pairOK_exacto t32 t74 = true :=
  pairOK_exacto_of_box t32 t74 (bbox t32.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_32_75 : pairOK_exacto t32 t75 = true :=
  pairOK_exacto_of_box t32 t75 (bbox t32.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_32_76 : pairOK_exacto t32 t76 = true :=
  pairOK_exacto_of_box t32 t76 (bbox t32.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_33_0 : pairOK_exacto t33 t0 = true :=
  pairOK_exacto_of_box t33 t0 (bbox t33.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_33_1 : pairOK_exacto t33 t1 = true :=
  pairOK_exacto_of_box t33 t1 (bbox t33.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_33_2 : pairOK_exacto t33 t2 = true :=
  pairOK_exacto_of_box t33 t2 (bbox t33.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_33_3 : pairOK_exacto t33 t3 = true :=
  pairOK_exacto_of_box t33 t3 (bbox t33.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_33_4 : pairOK_exacto t33 t4 = true :=
  pairOK_exacto_of_box t33 t4 (bbox t33.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_33_5 : pairOK_exacto t33 t5 = true :=
  pairOK_exacto_of_box t33 t5 (bbox t33.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_33_6 : pairOK_exacto t33 t6 = true :=
  pairOK_exacto_of_box t33 t6 (bbox t33.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_33_7 : pairOK_exacto t33 t7 = true :=
  pairOK_exacto_of_box t33 t7 (bbox t33.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_33_8 : pairOK_exacto t33 t8 = true :=
  pairOK_exacto_of_box t33 t8 (bbox t33.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_33_9 : pairOK_exacto t33 t9 = true :=
  pairOK_exacto_of_box t33 t9 (bbox t33.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_33_10 : pairOK_exacto t33 t10 = true :=
  pairOK_exacto_of_box t33 t10 (bbox t33.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_33_11 : pairOK_exacto t33 t11 = true :=
  pairOK_exacto_of_box t33 t11 (bbox t33.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_33_12 : pairOK_exacto t33 t12 = true :=
  pairOK_exacto_of_box t33 t12 (bbox t33.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_33_13 : pairOK_exacto t33 t13 = true :=
  pairOK_exacto_of_box t33 t13 (bbox t33.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_33_14 : pairOK_exacto t33 t14 = true :=
  pairOK_exacto_of_box t33 t14 (bbox t33.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_33_15 : pairOK_exacto t33 t15 = true :=
  pairOK_exacto_of_box t33 t15 (bbox t33.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_33_16 : pairOK_exacto t33 t16 = true :=
  pairOK_exacto_of_box t33 t16 (bbox t33.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_33_17 : pairOK_exacto t33 t17 = true :=
  pairOK_exacto_of_box t33 t17 (bbox t33.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_33_18 : pairOK_exacto t33 t18 = true :=
  pairOK_exacto_of_box t33 t18 (bbox t33.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_33_19 : pairOK_exacto t33 t19 = true :=
  pairOK_exacto_of_box t33 t19 (bbox t33.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_33_20 : pairOK_exacto t33 t20 = true :=
  pairOK_exacto_of_box t33 t20 (bbox t33.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_33_21 : pairOK_exacto t33 t21 = true :=
  pairOK_exacto_of_box t33 t21 (bbox t33.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_33_22 : pairOK_exacto t33 t22 = true :=
  pairOK_exacto_of_box t33 t22 (bbox t33.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_33_23 : pairOK_exacto t33 t23 = true :=
  pairOK_exacto_of_box t33 t23 (bbox t33.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_33_24 : pairOK_exacto t33 t24 = true :=
  pairOK_exacto_of_box t33 t24 (bbox t33.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_33_25 : pairOK_exacto t33 t25 = true :=
  pairOK_exacto_of_box t33 t25 (bbox t33.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_33_26 : pairOK_exacto t33 t26 = true :=
  pairOK_exacto_of_box t33 t26 (bbox t33.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_33_27 : pairOK_exacto t33 t27 = true :=
  pairOK_exacto_of_box t33 t27 (bbox t33.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_33_28 : pairOK_exacto t33 t28 = true :=
  pairOK_exacto_of_edges t33 t28 (bbox t33.verts) (bbox t28.verts) rfl rfl (by
    rw [pairOK_comm, par_28_33]
    simp [colf_33_28])
theorem exacto_33_29 : pairOK_exacto t33 t29 = true :=
  pairOK_exacto_of_edges t33 t29 (bbox t33.verts) (bbox t29.verts) rfl rfl (by
    rw [pairOK_comm, par_29_33]
    simp [colf_33_29])
theorem exacto_33_30 : pairOK_exacto t33 t30 = true :=
  pairOK_exacto_of_edges t33 t30 (bbox t33.verts) (bbox t30.verts) rfl rfl (by
    rw [pairOK_comm, par_30_33]
    simp [colf_33_30])
theorem exacto_33_31 : pairOK_exacto t33 t31 = true :=
  pairOK_exacto_of_edges t33 t31 (bbox t33.verts) (bbox t31.verts) rfl rfl (by
    rw [pairOK_comm, par_31_33]
    simp [colf_33_31])
theorem exacto_33_32 : pairOK_exacto t33 t32 = true :=
  pairOK_exacto_of_edges t33 t32 (bbox t33.verts) (bbox t32.verts) rfl rfl (by
    rw [pairOK_comm, par_32_33]
    simp [colf_33_32])
theorem exacto_33_34 : pairOK_exacto t33 t34 = true :=
  pairOK_exacto_of_edges t33 t34 (bbox t33.verts) (bbox t34.verts) rfl rfl (by
    rw [par_33_34]
    simp [colf_33_34])
theorem exacto_33_35 : pairOK_exacto t33 t35 = true :=
  pairOK_exacto_of_edges t33 t35 (bbox t33.verts) (bbox t35.verts) rfl rfl (by
    rw [par_33_35]
    simp [colf_33_35])
theorem exacto_33_36 : pairOK_exacto t33 t36 = true :=
  pairOK_exacto_of_box t33 t36 (bbox t33.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_33_37 : pairOK_exacto t33 t37 = true :=
  pairOK_exacto_of_box t33 t37 (bbox t33.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_33_38 : pairOK_exacto t33 t38 = true :=
  pairOK_exacto_of_box t33 t38 (bbox t33.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_33_39 : pairOK_exacto t33 t39 = true :=
  pairOK_exacto_of_box t33 t39 (bbox t33.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_33_40 : pairOK_exacto t33 t40 = true :=
  pairOK_exacto_of_box t33 t40 (bbox t33.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_33_41 : pairOK_exacto t33 t41 = true :=
  pairOK_exacto_of_box t33 t41 (bbox t33.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_33_42 : pairOK_exacto t33 t42 = true :=
  pairOK_exacto_of_box t33 t42 (bbox t33.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_33_43 : pairOK_exacto t33 t43 = true :=
  pairOK_exacto_of_box t33 t43 (bbox t33.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_33_44 : pairOK_exacto t33 t44 = true :=
  pairOK_exacto_of_box t33 t44 (bbox t33.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_33_45 : pairOK_exacto t33 t45 = true :=
  pairOK_exacto_of_box t33 t45 (bbox t33.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_33_46 : pairOK_exacto t33 t46 = true :=
  pairOK_exacto_of_box t33 t46 (bbox t33.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_33_47 : pairOK_exacto t33 t47 = true :=
  pairOK_exacto_of_box t33 t47 (bbox t33.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_33_48 : pairOK_exacto t33 t48 = true :=
  pairOK_exacto_of_box t33 t48 (bbox t33.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_33_49 : pairOK_exacto t33 t49 = true :=
  pairOK_exacto_of_box t33 t49 (bbox t33.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_33_50 : pairOK_exacto t33 t50 = true :=
  pairOK_exacto_of_box t33 t50 (bbox t33.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_33_51 : pairOK_exacto t33 t51 = true :=
  pairOK_exacto_of_box t33 t51 (bbox t33.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_33_52 : pairOK_exacto t33 t52 = true :=
  pairOK_exacto_of_box t33 t52 (bbox t33.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_33_53 : pairOK_exacto t33 t53 = true :=
  pairOK_exacto_of_box t33 t53 (bbox t33.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_33_54 : pairOK_exacto t33 t54 = true :=
  pairOK_exacto_of_box t33 t54 (bbox t33.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_33_55 : pairOK_exacto t33 t55 = true :=
  pairOK_exacto_of_box t33 t55 (bbox t33.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_33_56 : pairOK_exacto t33 t56 = true :=
  pairOK_exacto_of_box t33 t56 (bbox t33.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_33_57 : pairOK_exacto t33 t57 = true :=
  pairOK_exacto_of_box t33 t57 (bbox t33.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_33_58 : pairOK_exacto t33 t58 = true :=
  pairOK_exacto_of_box t33 t58 (bbox t33.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_33_59 : pairOK_exacto t33 t59 = true :=
  pairOK_exacto_of_box t33 t59 (bbox t33.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_33_60 : pairOK_exacto t33 t60 = true :=
  pairOK_exacto_of_box t33 t60 (bbox t33.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_33_61 : pairOK_exacto t33 t61 = true :=
  pairOK_exacto_of_box t33 t61 (bbox t33.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_33_62 : pairOK_exacto t33 t62 = true :=
  pairOK_exacto_of_box t33 t62 (bbox t33.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_33_63 : pairOK_exacto t33 t63 = true :=
  pairOK_exacto_of_box t33 t63 (bbox t33.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_33_64 : pairOK_exacto t33 t64 = true :=
  pairOK_exacto_of_box t33 t64 (bbox t33.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_33_65 : pairOK_exacto t33 t65 = true :=
  pairOK_exacto_of_box t33 t65 (bbox t33.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_33_66 : pairOK_exacto t33 t66 = true :=
  pairOK_exacto_of_box t33 t66 (bbox t33.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_33_67 : pairOK_exacto t33 t67 = true :=
  pairOK_exacto_of_box t33 t67 (bbox t33.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_33_68 : pairOK_exacto t33 t68 = true :=
  pairOK_exacto_of_box t33 t68 (bbox t33.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_33_69 : pairOK_exacto t33 t69 = true :=
  pairOK_exacto_of_box t33 t69 (bbox t33.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_33_70 : pairOK_exacto t33 t70 = true :=
  pairOK_exacto_of_box t33 t70 (bbox t33.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_33_71 : pairOK_exacto t33 t71 = true :=
  pairOK_exacto_of_box t33 t71 (bbox t33.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_33_72 : pairOK_exacto t33 t72 = true :=
  pairOK_exacto_of_box t33 t72 (bbox t33.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_33_73 : pairOK_exacto t33 t73 = true :=
  pairOK_exacto_of_box t33 t73 (bbox t33.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_33_74 : pairOK_exacto t33 t74 = true :=
  pairOK_exacto_of_box t33 t74 (bbox t33.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_33_75 : pairOK_exacto t33 t75 = true :=
  pairOK_exacto_of_box t33 t75 (bbox t33.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_33_76 : pairOK_exacto t33 t76 = true :=
  pairOK_exacto_of_box t33 t76 (bbox t33.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_34_0 : pairOK_exacto t34 t0 = true :=
  pairOK_exacto_of_box t34 t0 (bbox t34.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_34_1 : pairOK_exacto t34 t1 = true :=
  pairOK_exacto_of_box t34 t1 (bbox t34.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_34_2 : pairOK_exacto t34 t2 = true :=
  pairOK_exacto_of_box t34 t2 (bbox t34.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_34_3 : pairOK_exacto t34 t3 = true :=
  pairOK_exacto_of_box t34 t3 (bbox t34.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_34_4 : pairOK_exacto t34 t4 = true :=
  pairOK_exacto_of_box t34 t4 (bbox t34.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_34_5 : pairOK_exacto t34 t5 = true :=
  pairOK_exacto_of_box t34 t5 (bbox t34.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_34_6 : pairOK_exacto t34 t6 = true :=
  pairOK_exacto_of_box t34 t6 (bbox t34.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_34_7 : pairOK_exacto t34 t7 = true :=
  pairOK_exacto_of_box t34 t7 (bbox t34.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_34_8 : pairOK_exacto t34 t8 = true :=
  pairOK_exacto_of_box t34 t8 (bbox t34.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_34_9 : pairOK_exacto t34 t9 = true :=
  pairOK_exacto_of_box t34 t9 (bbox t34.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_34_10 : pairOK_exacto t34 t10 = true :=
  pairOK_exacto_of_box t34 t10 (bbox t34.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_34_11 : pairOK_exacto t34 t11 = true :=
  pairOK_exacto_of_box t34 t11 (bbox t34.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_34_12 : pairOK_exacto t34 t12 = true :=
  pairOK_exacto_of_box t34 t12 (bbox t34.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_34_13 : pairOK_exacto t34 t13 = true :=
  pairOK_exacto_of_box t34 t13 (bbox t34.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_34_14 : pairOK_exacto t34 t14 = true :=
  pairOK_exacto_of_box t34 t14 (bbox t34.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_34_15 : pairOK_exacto t34 t15 = true :=
  pairOK_exacto_of_box t34 t15 (bbox t34.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_34_16 : pairOK_exacto t34 t16 = true :=
  pairOK_exacto_of_box t34 t16 (bbox t34.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_34_17 : pairOK_exacto t34 t17 = true :=
  pairOK_exacto_of_box t34 t17 (bbox t34.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_34_18 : pairOK_exacto t34 t18 = true :=
  pairOK_exacto_of_box t34 t18 (bbox t34.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_34_19 : pairOK_exacto t34 t19 = true :=
  pairOK_exacto_of_box t34 t19 (bbox t34.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_34_20 : pairOK_exacto t34 t20 = true :=
  pairOK_exacto_of_box t34 t20 (bbox t34.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_34_21 : pairOK_exacto t34 t21 = true :=
  pairOK_exacto_of_box t34 t21 (bbox t34.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_34_22 : pairOK_exacto t34 t22 = true :=
  pairOK_exacto_of_box t34 t22 (bbox t34.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_34_23 : pairOK_exacto t34 t23 = true :=
  pairOK_exacto_of_box t34 t23 (bbox t34.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_34_24 : pairOK_exacto t34 t24 = true :=
  pairOK_exacto_of_box t34 t24 (bbox t34.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_34_25 : pairOK_exacto t34 t25 = true :=
  pairOK_exacto_of_box t34 t25 (bbox t34.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_34_26 : pairOK_exacto t34 t26 = true :=
  pairOK_exacto_of_box t34 t26 (bbox t34.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_34_27 : pairOK_exacto t34 t27 = true :=
  pairOK_exacto_of_box t34 t27 (bbox t34.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_34_28 : pairOK_exacto t34 t28 = true :=
  pairOK_exacto_of_box t34 t28 (bbox t34.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_34_29 : pairOK_exacto t34 t29 = true :=
  pairOK_exacto_of_box t34 t29 (bbox t34.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_34_30 : pairOK_exacto t34 t30 = true :=
  pairOK_exacto_of_edges t34 t30 (bbox t34.verts) (bbox t30.verts) rfl rfl (by
    rw [pairOK_comm, par_30_34]
    simp [colf_34_30])
theorem exacto_34_31 : pairOK_exacto t34 t31 = true :=
  pairOK_exacto_of_box t34 t31 (bbox t34.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_34_32 : pairOK_exacto t34 t32 = true :=
  pairOK_exacto_of_edges t34 t32 (bbox t34.verts) (bbox t32.verts) rfl rfl (by
    rw [pairOK_comm, par_32_34]
    simp [colf_34_32])
theorem exacto_34_33 : pairOK_exacto t34 t33 = true :=
  pairOK_exacto_of_edges t34 t33 (bbox t34.verts) (bbox t33.verts) rfl rfl (by
    rw [pairOK_comm, par_33_34]
    simp [colf_34_33])
theorem exacto_34_35 : pairOK_exacto t34 t35 = true :=
  pairOK_exacto_of_edges t34 t35 (bbox t34.verts) (bbox t35.verts) rfl rfl (by
    rw [par_34_35]
    simp [colf_34_35])
theorem exacto_34_36 : pairOK_exacto t34 t36 = true :=
  pairOK_exacto_of_box t34 t36 (bbox t34.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_34_37 : pairOK_exacto t34 t37 = true :=
  pairOK_exacto_of_edges t34 t37 (bbox t34.verts) (bbox t37.verts) rfl rfl (by
    rw [par_34_37]
    simp [colf_34_37])
theorem exacto_34_38 : pairOK_exacto t34 t38 = true :=
  pairOK_exacto_of_edges t34 t38 (bbox t34.verts) (bbox t38.verts) rfl rfl (by
    rw [par_34_38]
    simp [colf_34_38])
theorem exacto_34_39 : pairOK_exacto t34 t39 = true :=
  pairOK_exacto_of_box t34 t39 (bbox t34.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_34_40 : pairOK_exacto t34 t40 = true :=
  pairOK_exacto_of_box t34 t40 (bbox t34.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_34_41 : pairOK_exacto t34 t41 = true :=
  pairOK_exacto_of_box t34 t41 (bbox t34.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_34_42 : pairOK_exacto t34 t42 = true :=
  pairOK_exacto_of_edges t34 t42 (bbox t34.verts) (bbox t42.verts) rfl rfl (by
    rw [par_34_42]
    simp [colf_34_42])
theorem exacto_34_43 : pairOK_exacto t34 t43 = true :=
  pairOK_exacto_of_edges t34 t43 (bbox t34.verts) (bbox t43.verts) rfl rfl (by
    rw [par_34_43]
    simp [colf_34_43])
theorem exacto_34_44 : pairOK_exacto t34 t44 = true :=
  pairOK_exacto_of_box t34 t44 (bbox t34.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_34_45 : pairOK_exacto t34 t45 = true :=
  pairOK_exacto_of_box t34 t45 (bbox t34.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_34_46 : pairOK_exacto t34 t46 = true :=
  pairOK_exacto_of_edges t34 t46 (bbox t34.verts) (bbox t46.verts) rfl rfl (by
    rw [par_34_46]
    simp [colf_34_46])
theorem exacto_34_47 : pairOK_exacto t34 t47 = true :=
  pairOK_exacto_of_box t34 t47 (bbox t34.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_34_48 : pairOK_exacto t34 t48 = true :=
  pairOK_exacto_of_box t34 t48 (bbox t34.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_34_49 : pairOK_exacto t34 t49 = true :=
  pairOK_exacto_of_box t34 t49 (bbox t34.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_34_50 : pairOK_exacto t34 t50 = true :=
  pairOK_exacto_of_box t34 t50 (bbox t34.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_34_51 : pairOK_exacto t34 t51 = true :=
  pairOK_exacto_of_box t34 t51 (bbox t34.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_34_52 : pairOK_exacto t34 t52 = true :=
  pairOK_exacto_of_box t34 t52 (bbox t34.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_34_53 : pairOK_exacto t34 t53 = true :=
  pairOK_exacto_of_box t34 t53 (bbox t34.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_34_54 : pairOK_exacto t34 t54 = true :=
  pairOK_exacto_of_box t34 t54 (bbox t34.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_34_55 : pairOK_exacto t34 t55 = true :=
  pairOK_exacto_of_box t34 t55 (bbox t34.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_34_56 : pairOK_exacto t34 t56 = true :=
  pairOK_exacto_of_box t34 t56 (bbox t34.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_34_57 : pairOK_exacto t34 t57 = true :=
  pairOK_exacto_of_box t34 t57 (bbox t34.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_34_58 : pairOK_exacto t34 t58 = true :=
  pairOK_exacto_of_box t34 t58 (bbox t34.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_34_59 : pairOK_exacto t34 t59 = true :=
  pairOK_exacto_of_box t34 t59 (bbox t34.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_34_60 : pairOK_exacto t34 t60 = true :=
  pairOK_exacto_of_box t34 t60 (bbox t34.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_34_61 : pairOK_exacto t34 t61 = true :=
  pairOK_exacto_of_box t34 t61 (bbox t34.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_34_62 : pairOK_exacto t34 t62 = true :=
  pairOK_exacto_of_box t34 t62 (bbox t34.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_34_63 : pairOK_exacto t34 t63 = true :=
  pairOK_exacto_of_box t34 t63 (bbox t34.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_34_64 : pairOK_exacto t34 t64 = true :=
  pairOK_exacto_of_box t34 t64 (bbox t34.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_34_65 : pairOK_exacto t34 t65 = true :=
  pairOK_exacto_of_box t34 t65 (bbox t34.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_34_66 : pairOK_exacto t34 t66 = true :=
  pairOK_exacto_of_box t34 t66 (bbox t34.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_34_67 : pairOK_exacto t34 t67 = true :=
  pairOK_exacto_of_box t34 t67 (bbox t34.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_34_68 : pairOK_exacto t34 t68 = true :=
  pairOK_exacto_of_box t34 t68 (bbox t34.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_34_69 : pairOK_exacto t34 t69 = true :=
  pairOK_exacto_of_box t34 t69 (bbox t34.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_34_70 : pairOK_exacto t34 t70 = true :=
  pairOK_exacto_of_box t34 t70 (bbox t34.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_34_71 : pairOK_exacto t34 t71 = true :=
  pairOK_exacto_of_box t34 t71 (bbox t34.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_34_72 : pairOK_exacto t34 t72 = true :=
  pairOK_exacto_of_box t34 t72 (bbox t34.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_34_73 : pairOK_exacto t34 t73 = true :=
  pairOK_exacto_of_box t34 t73 (bbox t34.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_34_74 : pairOK_exacto t34 t74 = true :=
  pairOK_exacto_of_box t34 t74 (bbox t34.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_34_75 : pairOK_exacto t34 t75 = true :=
  pairOK_exacto_of_box t34 t75 (bbox t34.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_34_76 : pairOK_exacto t34 t76 = true :=
  pairOK_exacto_of_box t34 t76 (bbox t34.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_35_0 : pairOK_exacto t35 t0 = true :=
  pairOK_exacto_of_box t35 t0 (bbox t35.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_35_1 : pairOK_exacto t35 t1 = true :=
  pairOK_exacto_of_box t35 t1 (bbox t35.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_35_2 : pairOK_exacto t35 t2 = true :=
  pairOK_exacto_of_box t35 t2 (bbox t35.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_35_3 : pairOK_exacto t35 t3 = true :=
  pairOK_exacto_of_box t35 t3 (bbox t35.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_35_4 : pairOK_exacto t35 t4 = true :=
  pairOK_exacto_of_box t35 t4 (bbox t35.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_35_5 : pairOK_exacto t35 t5 = true :=
  pairOK_exacto_of_box t35 t5 (bbox t35.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_35_6 : pairOK_exacto t35 t6 = true :=
  pairOK_exacto_of_box t35 t6 (bbox t35.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_35_7 : pairOK_exacto t35 t7 = true :=
  pairOK_exacto_of_box t35 t7 (bbox t35.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_35_8 : pairOK_exacto t35 t8 = true :=
  pairOK_exacto_of_box t35 t8 (bbox t35.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_35_9 : pairOK_exacto t35 t9 = true :=
  pairOK_exacto_of_box t35 t9 (bbox t35.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_35_10 : pairOK_exacto t35 t10 = true :=
  pairOK_exacto_of_box t35 t10 (bbox t35.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_35_11 : pairOK_exacto t35 t11 = true :=
  pairOK_exacto_of_box t35 t11 (bbox t35.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_35_12 : pairOK_exacto t35 t12 = true :=
  pairOK_exacto_of_box t35 t12 (bbox t35.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_35_13 : pairOK_exacto t35 t13 = true :=
  pairOK_exacto_of_box t35 t13 (bbox t35.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_35_14 : pairOK_exacto t35 t14 = true :=
  pairOK_exacto_of_box t35 t14 (bbox t35.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_35_15 : pairOK_exacto t35 t15 = true :=
  pairOK_exacto_of_box t35 t15 (bbox t35.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_35_16 : pairOK_exacto t35 t16 = true :=
  pairOK_exacto_of_box t35 t16 (bbox t35.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_35_17 : pairOK_exacto t35 t17 = true :=
  pairOK_exacto_of_box t35 t17 (bbox t35.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_35_18 : pairOK_exacto t35 t18 = true :=
  pairOK_exacto_of_box t35 t18 (bbox t35.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_35_19 : pairOK_exacto t35 t19 = true :=
  pairOK_exacto_of_box t35 t19 (bbox t35.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_35_20 : pairOK_exacto t35 t20 = true :=
  pairOK_exacto_of_box t35 t20 (bbox t35.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_35_21 : pairOK_exacto t35 t21 = true :=
  pairOK_exacto_of_box t35 t21 (bbox t35.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_35_22 : pairOK_exacto t35 t22 = true :=
  pairOK_exacto_of_box t35 t22 (bbox t35.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_35_23 : pairOK_exacto t35 t23 = true :=
  pairOK_exacto_of_box t35 t23 (bbox t35.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_35_24 : pairOK_exacto t35 t24 = true :=
  pairOK_exacto_of_box t35 t24 (bbox t35.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_35_25 : pairOK_exacto t35 t25 = true :=
  pairOK_exacto_of_box t35 t25 (bbox t35.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_35_26 : pairOK_exacto t35 t26 = true :=
  pairOK_exacto_of_box t35 t26 (bbox t35.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_35_27 : pairOK_exacto t35 t27 = true :=
  pairOK_exacto_of_box t35 t27 (bbox t35.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_35_28 : pairOK_exacto t35 t28 = true :=
  pairOK_exacto_of_box t35 t28 (bbox t35.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_35_29 : pairOK_exacto t35 t29 = true :=
  pairOK_exacto_of_box t35 t29 (bbox t35.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_35_30 : pairOK_exacto t35 t30 = true :=
  pairOK_exacto_of_edges t35 t30 (bbox t35.verts) (bbox t30.verts) rfl rfl (by
    rw [pairOK_comm, par_30_35]
    simp [colf_35_30])
theorem exacto_35_31 : pairOK_exacto t35 t31 = true :=
  pairOK_exacto_of_box t35 t31 (bbox t35.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_35_32 : pairOK_exacto t35 t32 = true :=
  pairOK_exacto_of_edges t35 t32 (bbox t35.verts) (bbox t32.verts) rfl rfl (by
    rw [pairOK_comm, par_32_35]
    simp [colf_35_32])
theorem exacto_35_33 : pairOK_exacto t35 t33 = true :=
  pairOK_exacto_of_edges t35 t33 (bbox t35.verts) (bbox t33.verts) rfl rfl (by
    rw [pairOK_comm, par_33_35]
    simp [colf_35_33])
theorem exacto_35_34 : pairOK_exacto t35 t34 = true :=
  pairOK_exacto_of_edges t35 t34 (bbox t35.verts) (bbox t34.verts) rfl rfl (by
    rw [pairOK_comm, par_34_35]
    simp [colf_35_34])
theorem exacto_35_36 : pairOK_exacto t35 t36 = true :=
  pairOK_exacto_of_box t35 t36 (bbox t35.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_35_37 : pairOK_exacto t35 t37 = true :=
  pairOK_exacto_of_box t35 t37 (bbox t35.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_35_38 : pairOK_exacto t35 t38 = true :=
  pairOK_exacto_of_edges t35 t38 (bbox t35.verts) (bbox t38.verts) rfl rfl (by
    rw [par_35_38]
    simp [colf_35_38])
theorem exacto_35_39 : pairOK_exacto t35 t39 = true :=
  pairOK_exacto_of_edges t35 t39 (bbox t35.verts) (bbox t39.verts) rfl rfl (by
    rw [par_35_39]
    simp [colf_35_39])
theorem exacto_35_40 : pairOK_exacto t35 t40 = true :=
  pairOK_exacto_of_box t35 t40 (bbox t35.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_35_41 : pairOK_exacto t35 t41 = true :=
  pairOK_exacto_of_box t35 t41 (bbox t35.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_35_42 : pairOK_exacto t35 t42 = true :=
  pairOK_exacto_of_box t35 t42 (bbox t35.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_35_43 : pairOK_exacto t35 t43 = true :=
  pairOK_exacto_of_box t35 t43 (bbox t35.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_35_44 : pairOK_exacto t35 t44 = true :=
  pairOK_exacto_of_box t35 t44 (bbox t35.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_35_45 : pairOK_exacto t35 t45 = true :=
  pairOK_exacto_of_box t35 t45 (bbox t35.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_35_46 : pairOK_exacto t35 t46 = true :=
  pairOK_exacto_of_box t35 t46 (bbox t35.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_35_47 : pairOK_exacto t35 t47 = true :=
  pairOK_exacto_of_box t35 t47 (bbox t35.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_35_48 : pairOK_exacto t35 t48 = true :=
  pairOK_exacto_of_box t35 t48 (bbox t35.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_35_49 : pairOK_exacto t35 t49 = true :=
  pairOK_exacto_of_box t35 t49 (bbox t35.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_35_50 : pairOK_exacto t35 t50 = true :=
  pairOK_exacto_of_box t35 t50 (bbox t35.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_35_51 : pairOK_exacto t35 t51 = true :=
  pairOK_exacto_of_box t35 t51 (bbox t35.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_35_52 : pairOK_exacto t35 t52 = true :=
  pairOK_exacto_of_box t35 t52 (bbox t35.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_35_53 : pairOK_exacto t35 t53 = true :=
  pairOK_exacto_of_box t35 t53 (bbox t35.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_35_54 : pairOK_exacto t35 t54 = true :=
  pairOK_exacto_of_box t35 t54 (bbox t35.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_35_55 : pairOK_exacto t35 t55 = true :=
  pairOK_exacto_of_box t35 t55 (bbox t35.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_35_56 : pairOK_exacto t35 t56 = true :=
  pairOK_exacto_of_box t35 t56 (bbox t35.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_35_57 : pairOK_exacto t35 t57 = true :=
  pairOK_exacto_of_box t35 t57 (bbox t35.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_35_58 : pairOK_exacto t35 t58 = true :=
  pairOK_exacto_of_box t35 t58 (bbox t35.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_35_59 : pairOK_exacto t35 t59 = true :=
  pairOK_exacto_of_box t35 t59 (bbox t35.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_35_60 : pairOK_exacto t35 t60 = true :=
  pairOK_exacto_of_box t35 t60 (bbox t35.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_35_61 : pairOK_exacto t35 t61 = true :=
  pairOK_exacto_of_box t35 t61 (bbox t35.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_35_62 : pairOK_exacto t35 t62 = true :=
  pairOK_exacto_of_box t35 t62 (bbox t35.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_35_63 : pairOK_exacto t35 t63 = true :=
  pairOK_exacto_of_box t35 t63 (bbox t35.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_35_64 : pairOK_exacto t35 t64 = true :=
  pairOK_exacto_of_box t35 t64 (bbox t35.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_35_65 : pairOK_exacto t35 t65 = true :=
  pairOK_exacto_of_box t35 t65 (bbox t35.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_35_66 : pairOK_exacto t35 t66 = true :=
  pairOK_exacto_of_box t35 t66 (bbox t35.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_35_67 : pairOK_exacto t35 t67 = true :=
  pairOK_exacto_of_box t35 t67 (bbox t35.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_35_68 : pairOK_exacto t35 t68 = true :=
  pairOK_exacto_of_box t35 t68 (bbox t35.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_35_69 : pairOK_exacto t35 t69 = true :=
  pairOK_exacto_of_box t35 t69 (bbox t35.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_35_70 : pairOK_exacto t35 t70 = true :=
  pairOK_exacto_of_box t35 t70 (bbox t35.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_35_71 : pairOK_exacto t35 t71 = true :=
  pairOK_exacto_of_box t35 t71 (bbox t35.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_35_72 : pairOK_exacto t35 t72 = true :=
  pairOK_exacto_of_box t35 t72 (bbox t35.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_35_73 : pairOK_exacto t35 t73 = true :=
  pairOK_exacto_of_box t35 t73 (bbox t35.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_35_74 : pairOK_exacto t35 t74 = true :=
  pairOK_exacto_of_box t35 t74 (bbox t35.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_35_75 : pairOK_exacto t35 t75 = true :=
  pairOK_exacto_of_box t35 t75 (bbox t35.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_35_76 : pairOK_exacto t35 t76 = true :=
  pairOK_exacto_of_box t35 t76 (bbox t35.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_36_0 : pairOK_exacto t36 t0 = true :=
  pairOK_exacto_of_box t36 t0 (bbox t36.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_36_1 : pairOK_exacto t36 t1 = true :=
  pairOK_exacto_of_box t36 t1 (bbox t36.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_36_2 : pairOK_exacto t36 t2 = true :=
  pairOK_exacto_of_box t36 t2 (bbox t36.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_36_3 : pairOK_exacto t36 t3 = true :=
  pairOK_exacto_of_box t36 t3 (bbox t36.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_36_4 : pairOK_exacto t36 t4 = true :=
  pairOK_exacto_of_box t36 t4 (bbox t36.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_36_5 : pairOK_exacto t36 t5 = true :=
  pairOK_exacto_of_box t36 t5 (bbox t36.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_36_6 : pairOK_exacto t36 t6 = true :=
  pairOK_exacto_of_box t36 t6 (bbox t36.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_36_7 : pairOK_exacto t36 t7 = true :=
  pairOK_exacto_of_box t36 t7 (bbox t36.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_36_8 : pairOK_exacto t36 t8 = true :=
  pairOK_exacto_of_box t36 t8 (bbox t36.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_36_9 : pairOK_exacto t36 t9 = true :=
  pairOK_exacto_of_box t36 t9 (bbox t36.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_36_10 : pairOK_exacto t36 t10 = true :=
  pairOK_exacto_of_box t36 t10 (bbox t36.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_36_11 : pairOK_exacto t36 t11 = true :=
  pairOK_exacto_of_box t36 t11 (bbox t36.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_36_12 : pairOK_exacto t36 t12 = true :=
  pairOK_exacto_of_box t36 t12 (bbox t36.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_36_13 : pairOK_exacto t36 t13 = true :=
  pairOK_exacto_of_box t36 t13 (bbox t36.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_36_14 : pairOK_exacto t36 t14 = true :=
  pairOK_exacto_of_box t36 t14 (bbox t36.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_36_15 : pairOK_exacto t36 t15 = true :=
  pairOK_exacto_of_box t36 t15 (bbox t36.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_36_16 : pairOK_exacto t36 t16 = true :=
  pairOK_exacto_of_box t36 t16 (bbox t36.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_36_17 : pairOK_exacto t36 t17 = true :=
  pairOK_exacto_of_box t36 t17 (bbox t36.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_36_18 : pairOK_exacto t36 t18 = true :=
  pairOK_exacto_of_box t36 t18 (bbox t36.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_36_19 : pairOK_exacto t36 t19 = true :=
  pairOK_exacto_of_box t36 t19 (bbox t36.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_36_20 : pairOK_exacto t36 t20 = true :=
  pairOK_exacto_of_box t36 t20 (bbox t36.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_36_21 : pairOK_exacto t36 t21 = true :=
  pairOK_exacto_of_box t36 t21 (bbox t36.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_36_22 : pairOK_exacto t36 t22 = true :=
  pairOK_exacto_of_box t36 t22 (bbox t36.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_36_23 : pairOK_exacto t36 t23 = true :=
  pairOK_exacto_of_box t36 t23 (bbox t36.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_36_24 : pairOK_exacto t36 t24 = true :=
  pairOK_exacto_of_box t36 t24 (bbox t36.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_36_25 : pairOK_exacto t36 t25 = true :=
  pairOK_exacto_of_box t36 t25 (bbox t36.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_36_26 : pairOK_exacto t36 t26 = true :=
  pairOK_exacto_of_box t36 t26 (bbox t36.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_36_27 : pairOK_exacto t36 t27 = true :=
  pairOK_exacto_of_box t36 t27 (bbox t36.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_36_28 : pairOK_exacto t36 t28 = true :=
  pairOK_exacto_of_box t36 t28 (bbox t36.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_36_29 : pairOK_exacto t36 t29 = true :=
  pairOK_exacto_of_box t36 t29 (bbox t36.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_36_30 : pairOK_exacto t36 t30 = true :=
  pairOK_exacto_of_box t36 t30 (bbox t36.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_36_31 : pairOK_exacto t36 t31 = true :=
  pairOK_exacto_of_box t36 t31 (bbox t36.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_36_32 : pairOK_exacto t36 t32 = true :=
  pairOK_exacto_of_box t36 t32 (bbox t36.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_36_33 : pairOK_exacto t36 t33 = true :=
  pairOK_exacto_of_box t36 t33 (bbox t36.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_36_34 : pairOK_exacto t36 t34 = true :=
  pairOK_exacto_of_box t36 t34 (bbox t36.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_36_35 : pairOK_exacto t36 t35 = true :=
  pairOK_exacto_of_box t36 t35 (bbox t36.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_36_37 : pairOK_exacto t36 t37 = true :=
  pairOK_exacto_of_edges t36 t37 (bbox t36.verts) (bbox t37.verts) rfl rfl (by
    rw [par_36_37]
    simp [colf_36_37])
theorem exacto_36_38 : pairOK_exacto t36 t38 = true :=
  pairOK_exacto_of_edges t36 t38 (bbox t36.verts) (bbox t38.verts) rfl rfl (by
    rw [par_36_38]
    simp [colf_36_38])
theorem exacto_36_39 : pairOK_exacto t36 t39 = true :=
  pairOK_exacto_of_edges t36 t39 (bbox t36.verts) (bbox t39.verts) rfl rfl (by
    rw [par_36_39]
    simp [colf_36_39])
theorem exacto_36_40 : pairOK_exacto t36 t40 = true :=
  pairOK_exacto_of_box t36 t40 (bbox t36.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_36_41 : pairOK_exacto t36 t41 = true :=
  pairOK_exacto_of_edges t36 t41 (bbox t36.verts) (bbox t41.verts) rfl rfl (by
    rw [par_36_41]
    simp [colf_36_41])
theorem exacto_36_42 : pairOK_exacto t36 t42 = true :=
  pairOK_exacto_of_box t36 t42 (bbox t36.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_36_43 : pairOK_exacto t36 t43 = true :=
  pairOK_exacto_of_box t36 t43 (bbox t36.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_36_44 : pairOK_exacto t36 t44 = true :=
  pairOK_exacto_of_box t36 t44 (bbox t36.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_36_45 : pairOK_exacto t36 t45 = true :=
  pairOK_exacto_of_box t36 t45 (bbox t36.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_36_46 : pairOK_exacto t36 t46 = true :=
  pairOK_exacto_of_box t36 t46 (bbox t36.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_36_47 : pairOK_exacto t36 t47 = true :=
  pairOK_exacto_of_box t36 t47 (bbox t36.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_36_48 : pairOK_exacto t36 t48 = true :=
  pairOK_exacto_of_box t36 t48 (bbox t36.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_36_49 : pairOK_exacto t36 t49 = true :=
  pairOK_exacto_of_box t36 t49 (bbox t36.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_36_50 : pairOK_exacto t36 t50 = true :=
  pairOK_exacto_of_box t36 t50 (bbox t36.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_36_51 : pairOK_exacto t36 t51 = true :=
  pairOK_exacto_of_box t36 t51 (bbox t36.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_36_52 : pairOK_exacto t36 t52 = true :=
  pairOK_exacto_of_box t36 t52 (bbox t36.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_36_53 : pairOK_exacto t36 t53 = true :=
  pairOK_exacto_of_box t36 t53 (bbox t36.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_36_54 : pairOK_exacto t36 t54 = true :=
  pairOK_exacto_of_box t36 t54 (bbox t36.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_36_55 : pairOK_exacto t36 t55 = true :=
  pairOK_exacto_of_box t36 t55 (bbox t36.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_36_56 : pairOK_exacto t36 t56 = true :=
  pairOK_exacto_of_box t36 t56 (bbox t36.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_36_57 : pairOK_exacto t36 t57 = true :=
  pairOK_exacto_of_box t36 t57 (bbox t36.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_36_58 : pairOK_exacto t36 t58 = true :=
  pairOK_exacto_of_box t36 t58 (bbox t36.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_36_59 : pairOK_exacto t36 t59 = true :=
  pairOK_exacto_of_box t36 t59 (bbox t36.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_36_60 : pairOK_exacto t36 t60 = true :=
  pairOK_exacto_of_box t36 t60 (bbox t36.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_36_61 : pairOK_exacto t36 t61 = true :=
  pairOK_exacto_of_box t36 t61 (bbox t36.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_36_62 : pairOK_exacto t36 t62 = true :=
  pairOK_exacto_of_box t36 t62 (bbox t36.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_36_63 : pairOK_exacto t36 t63 = true :=
  pairOK_exacto_of_box t36 t63 (bbox t36.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_36_64 : pairOK_exacto t36 t64 = true :=
  pairOK_exacto_of_box t36 t64 (bbox t36.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_36_65 : pairOK_exacto t36 t65 = true :=
  pairOK_exacto_of_box t36 t65 (bbox t36.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_36_66 : pairOK_exacto t36 t66 = true :=
  pairOK_exacto_of_box t36 t66 (bbox t36.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_36_67 : pairOK_exacto t36 t67 = true :=
  pairOK_exacto_of_box t36 t67 (bbox t36.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_36_68 : pairOK_exacto t36 t68 = true :=
  pairOK_exacto_of_box t36 t68 (bbox t36.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_36_69 : pairOK_exacto t36 t69 = true :=
  pairOK_exacto_of_box t36 t69 (bbox t36.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_36_70 : pairOK_exacto t36 t70 = true :=
  pairOK_exacto_of_box t36 t70 (bbox t36.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_36_71 : pairOK_exacto t36 t71 = true :=
  pairOK_exacto_of_box t36 t71 (bbox t36.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_36_72 : pairOK_exacto t36 t72 = true :=
  pairOK_exacto_of_box t36 t72 (bbox t36.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_36_73 : pairOK_exacto t36 t73 = true :=
  pairOK_exacto_of_box t36 t73 (bbox t36.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_36_74 : pairOK_exacto t36 t74 = true :=
  pairOK_exacto_of_box t36 t74 (bbox t36.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_36_75 : pairOK_exacto t36 t75 = true :=
  pairOK_exacto_of_box t36 t75 (bbox t36.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_36_76 : pairOK_exacto t36 t76 = true :=
  pairOK_exacto_of_box t36 t76 (bbox t36.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_37_0 : pairOK_exacto t37 t0 = true :=
  pairOK_exacto_of_box t37 t0 (bbox t37.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_37_1 : pairOK_exacto t37 t1 = true :=
  pairOK_exacto_of_box t37 t1 (bbox t37.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_37_2 : pairOK_exacto t37 t2 = true :=
  pairOK_exacto_of_box t37 t2 (bbox t37.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_37_3 : pairOK_exacto t37 t3 = true :=
  pairOK_exacto_of_box t37 t3 (bbox t37.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_37_4 : pairOK_exacto t37 t4 = true :=
  pairOK_exacto_of_box t37 t4 (bbox t37.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_37_5 : pairOK_exacto t37 t5 = true :=
  pairOK_exacto_of_box t37 t5 (bbox t37.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_37_6 : pairOK_exacto t37 t6 = true :=
  pairOK_exacto_of_box t37 t6 (bbox t37.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_37_7 : pairOK_exacto t37 t7 = true :=
  pairOK_exacto_of_box t37 t7 (bbox t37.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_37_8 : pairOK_exacto t37 t8 = true :=
  pairOK_exacto_of_box t37 t8 (bbox t37.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_37_9 : pairOK_exacto t37 t9 = true :=
  pairOK_exacto_of_box t37 t9 (bbox t37.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_37_10 : pairOK_exacto t37 t10 = true :=
  pairOK_exacto_of_box t37 t10 (bbox t37.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_37_11 : pairOK_exacto t37 t11 = true :=
  pairOK_exacto_of_box t37 t11 (bbox t37.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_37_12 : pairOK_exacto t37 t12 = true :=
  pairOK_exacto_of_box t37 t12 (bbox t37.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_37_13 : pairOK_exacto t37 t13 = true :=
  pairOK_exacto_of_box t37 t13 (bbox t37.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_37_14 : pairOK_exacto t37 t14 = true :=
  pairOK_exacto_of_box t37 t14 (bbox t37.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_37_15 : pairOK_exacto t37 t15 = true :=
  pairOK_exacto_of_box t37 t15 (bbox t37.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_37_16 : pairOK_exacto t37 t16 = true :=
  pairOK_exacto_of_box t37 t16 (bbox t37.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_37_17 : pairOK_exacto t37 t17 = true :=
  pairOK_exacto_of_box t37 t17 (bbox t37.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_37_18 : pairOK_exacto t37 t18 = true :=
  pairOK_exacto_of_box t37 t18 (bbox t37.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_37_19 : pairOK_exacto t37 t19 = true :=
  pairOK_exacto_of_box t37 t19 (bbox t37.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_37_20 : pairOK_exacto t37 t20 = true :=
  pairOK_exacto_of_box t37 t20 (bbox t37.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_37_21 : pairOK_exacto t37 t21 = true :=
  pairOK_exacto_of_box t37 t21 (bbox t37.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_37_22 : pairOK_exacto t37 t22 = true :=
  pairOK_exacto_of_box t37 t22 (bbox t37.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_37_23 : pairOK_exacto t37 t23 = true :=
  pairOK_exacto_of_box t37 t23 (bbox t37.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_37_24 : pairOK_exacto t37 t24 = true :=
  pairOK_exacto_of_box t37 t24 (bbox t37.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_37_25 : pairOK_exacto t37 t25 = true :=
  pairOK_exacto_of_box t37 t25 (bbox t37.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_37_26 : pairOK_exacto t37 t26 = true :=
  pairOK_exacto_of_box t37 t26 (bbox t37.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_37_27 : pairOK_exacto t37 t27 = true :=
  pairOK_exacto_of_box t37 t27 (bbox t37.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_37_28 : pairOK_exacto t37 t28 = true :=
  pairOK_exacto_of_box t37 t28 (bbox t37.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_37_29 : pairOK_exacto t37 t29 = true :=
  pairOK_exacto_of_box t37 t29 (bbox t37.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_37_30 : pairOK_exacto t37 t30 = true :=
  pairOK_exacto_of_box t37 t30 (bbox t37.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_37_31 : pairOK_exacto t37 t31 = true :=
  pairOK_exacto_of_box t37 t31 (bbox t37.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_37_32 : pairOK_exacto t37 t32 = true :=
  pairOK_exacto_of_box t37 t32 (bbox t37.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_37_33 : pairOK_exacto t37 t33 = true :=
  pairOK_exacto_of_box t37 t33 (bbox t37.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_37_34 : pairOK_exacto t37 t34 = true :=
  pairOK_exacto_of_edges t37 t34 (bbox t37.verts) (bbox t34.verts) rfl rfl (by
    rw [pairOK_comm, par_34_37]
    simp [colf_37_34])
theorem exacto_37_35 : pairOK_exacto t37 t35 = true :=
  pairOK_exacto_of_box t37 t35 (bbox t37.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_37_36 : pairOK_exacto t37 t36 = true :=
  pairOK_exacto_of_edges t37 t36 (bbox t37.verts) (bbox t36.verts) rfl rfl (by
    rw [pairOK_comm, par_36_37]
    simp [colf_37_36])
theorem exacto_37_38 : pairOK_exacto t37 t38 = true :=
  pairOK_exacto_of_edges t37 t38 (bbox t37.verts) (bbox t38.verts) rfl rfl (by
    rw [par_37_38]
    simp [colf_37_38])
theorem exacto_37_39 : pairOK_exacto t37 t39 = true :=
  pairOK_exacto_of_edges t37 t39 (bbox t37.verts) (bbox t39.verts) rfl rfl (by
    rw [par_37_39]
    simp [colf_37_39])
theorem exacto_37_40 : pairOK_exacto t37 t40 = true :=
  pairOK_exacto_of_edges t37 t40 (bbox t37.verts) (bbox t40.verts) rfl rfl (by
    rw [par_37_40]
    simp [colf_37_40])
theorem exacto_37_41 : pairOK_exacto t37 t41 = true :=
  pairOK_exacto_of_edges t37 t41 (bbox t37.verts) (bbox t41.verts) rfl rfl (by
    rw [par_37_41]
    simp [colf_37_41])
theorem exacto_37_42 : pairOK_exacto t37 t42 = true :=
  pairOK_exacto_of_edges t37 t42 (bbox t37.verts) (bbox t42.verts) rfl rfl (by
    rw [par_37_42]
    simp [colf_37_42])
theorem exacto_37_43 : pairOK_exacto t37 t43 = true :=
  pairOK_exacto_of_box t37 t43 (bbox t37.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_37_44 : pairOK_exacto t37 t44 = true :=
  pairOK_exacto_of_box t37 t44 (bbox t37.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_37_45 : pairOK_exacto t37 t45 = true :=
  pairOK_exacto_of_box t37 t45 (bbox t37.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_37_46 : pairOK_exacto t37 t46 = true :=
  pairOK_exacto_of_box t37 t46 (bbox t37.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_37_47 : pairOK_exacto t37 t47 = true :=
  pairOK_exacto_of_box t37 t47 (bbox t37.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_37_48 : pairOK_exacto t37 t48 = true :=
  pairOK_exacto_of_box t37 t48 (bbox t37.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_37_49 : pairOK_exacto t37 t49 = true :=
  pairOK_exacto_of_box t37 t49 (bbox t37.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_37_50 : pairOK_exacto t37 t50 = true :=
  pairOK_exacto_of_box t37 t50 (bbox t37.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_37_51 : pairOK_exacto t37 t51 = true :=
  pairOK_exacto_of_box t37 t51 (bbox t37.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_37_52 : pairOK_exacto t37 t52 = true :=
  pairOK_exacto_of_box t37 t52 (bbox t37.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_37_53 : pairOK_exacto t37 t53 = true :=
  pairOK_exacto_of_box t37 t53 (bbox t37.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_37_54 : pairOK_exacto t37 t54 = true :=
  pairOK_exacto_of_box t37 t54 (bbox t37.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_37_55 : pairOK_exacto t37 t55 = true :=
  pairOK_exacto_of_box t37 t55 (bbox t37.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_37_56 : pairOK_exacto t37 t56 = true :=
  pairOK_exacto_of_box t37 t56 (bbox t37.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_37_57 : pairOK_exacto t37 t57 = true :=
  pairOK_exacto_of_box t37 t57 (bbox t37.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_37_58 : pairOK_exacto t37 t58 = true :=
  pairOK_exacto_of_box t37 t58 (bbox t37.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_37_59 : pairOK_exacto t37 t59 = true :=
  pairOK_exacto_of_box t37 t59 (bbox t37.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_37_60 : pairOK_exacto t37 t60 = true :=
  pairOK_exacto_of_box t37 t60 (bbox t37.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_37_61 : pairOK_exacto t37 t61 = true :=
  pairOK_exacto_of_box t37 t61 (bbox t37.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_37_62 : pairOK_exacto t37 t62 = true :=
  pairOK_exacto_of_box t37 t62 (bbox t37.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_37_63 : pairOK_exacto t37 t63 = true :=
  pairOK_exacto_of_box t37 t63 (bbox t37.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_37_64 : pairOK_exacto t37 t64 = true :=
  pairOK_exacto_of_box t37 t64 (bbox t37.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_37_65 : pairOK_exacto t37 t65 = true :=
  pairOK_exacto_of_box t37 t65 (bbox t37.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_37_66 : pairOK_exacto t37 t66 = true :=
  pairOK_exacto_of_box t37 t66 (bbox t37.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_37_67 : pairOK_exacto t37 t67 = true :=
  pairOK_exacto_of_box t37 t67 (bbox t37.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_37_68 : pairOK_exacto t37 t68 = true :=
  pairOK_exacto_of_box t37 t68 (bbox t37.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_37_69 : pairOK_exacto t37 t69 = true :=
  pairOK_exacto_of_box t37 t69 (bbox t37.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_37_70 : pairOK_exacto t37 t70 = true :=
  pairOK_exacto_of_box t37 t70 (bbox t37.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_37_71 : pairOK_exacto t37 t71 = true :=
  pairOK_exacto_of_box t37 t71 (bbox t37.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_37_72 : pairOK_exacto t37 t72 = true :=
  pairOK_exacto_of_box t37 t72 (bbox t37.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_37_73 : pairOK_exacto t37 t73 = true :=
  pairOK_exacto_of_box t37 t73 (bbox t37.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_37_74 : pairOK_exacto t37 t74 = true :=
  pairOK_exacto_of_box t37 t74 (bbox t37.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_37_75 : pairOK_exacto t37 t75 = true :=
  pairOK_exacto_of_box t37 t75 (bbox t37.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_37_76 : pairOK_exacto t37 t76 = true :=
  pairOK_exacto_of_box t37 t76 (bbox t37.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_38_0 : pairOK_exacto t38 t0 = true :=
  pairOK_exacto_of_box t38 t0 (bbox t38.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_38_1 : pairOK_exacto t38 t1 = true :=
  pairOK_exacto_of_box t38 t1 (bbox t38.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_38_2 : pairOK_exacto t38 t2 = true :=
  pairOK_exacto_of_box t38 t2 (bbox t38.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_38_3 : pairOK_exacto t38 t3 = true :=
  pairOK_exacto_of_box t38 t3 (bbox t38.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_38_4 : pairOK_exacto t38 t4 = true :=
  pairOK_exacto_of_box t38 t4 (bbox t38.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_38_5 : pairOK_exacto t38 t5 = true :=
  pairOK_exacto_of_box t38 t5 (bbox t38.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_38_6 : pairOK_exacto t38 t6 = true :=
  pairOK_exacto_of_box t38 t6 (bbox t38.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_38_7 : pairOK_exacto t38 t7 = true :=
  pairOK_exacto_of_box t38 t7 (bbox t38.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_38_8 : pairOK_exacto t38 t8 = true :=
  pairOK_exacto_of_box t38 t8 (bbox t38.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_38_9 : pairOK_exacto t38 t9 = true :=
  pairOK_exacto_of_box t38 t9 (bbox t38.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_38_10 : pairOK_exacto t38 t10 = true :=
  pairOK_exacto_of_box t38 t10 (bbox t38.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_38_11 : pairOK_exacto t38 t11 = true :=
  pairOK_exacto_of_box t38 t11 (bbox t38.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_38_12 : pairOK_exacto t38 t12 = true :=
  pairOK_exacto_of_box t38 t12 (bbox t38.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_38_13 : pairOK_exacto t38 t13 = true :=
  pairOK_exacto_of_box t38 t13 (bbox t38.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_38_14 : pairOK_exacto t38 t14 = true :=
  pairOK_exacto_of_box t38 t14 (bbox t38.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_38_15 : pairOK_exacto t38 t15 = true :=
  pairOK_exacto_of_box t38 t15 (bbox t38.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_38_16 : pairOK_exacto t38 t16 = true :=
  pairOK_exacto_of_box t38 t16 (bbox t38.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_38_17 : pairOK_exacto t38 t17 = true :=
  pairOK_exacto_of_box t38 t17 (bbox t38.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_38_18 : pairOK_exacto t38 t18 = true :=
  pairOK_exacto_of_box t38 t18 (bbox t38.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_38_19 : pairOK_exacto t38 t19 = true :=
  pairOK_exacto_of_box t38 t19 (bbox t38.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_38_20 : pairOK_exacto t38 t20 = true :=
  pairOK_exacto_of_box t38 t20 (bbox t38.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_38_21 : pairOK_exacto t38 t21 = true :=
  pairOK_exacto_of_box t38 t21 (bbox t38.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_38_22 : pairOK_exacto t38 t22 = true :=
  pairOK_exacto_of_box t38 t22 (bbox t38.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_38_23 : pairOK_exacto t38 t23 = true :=
  pairOK_exacto_of_box t38 t23 (bbox t38.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_38_24 : pairOK_exacto t38 t24 = true :=
  pairOK_exacto_of_box t38 t24 (bbox t38.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_38_25 : pairOK_exacto t38 t25 = true :=
  pairOK_exacto_of_box t38 t25 (bbox t38.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_38_26 : pairOK_exacto t38 t26 = true :=
  pairOK_exacto_of_box t38 t26 (bbox t38.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_38_27 : pairOK_exacto t38 t27 = true :=
  pairOK_exacto_of_box t38 t27 (bbox t38.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_38_28 : pairOK_exacto t38 t28 = true :=
  pairOK_exacto_of_box t38 t28 (bbox t38.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_38_29 : pairOK_exacto t38 t29 = true :=
  pairOK_exacto_of_box t38 t29 (bbox t38.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_38_30 : pairOK_exacto t38 t30 = true :=
  pairOK_exacto_of_box t38 t30 (bbox t38.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_38_31 : pairOK_exacto t38 t31 = true :=
  pairOK_exacto_of_box t38 t31 (bbox t38.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_38_32 : pairOK_exacto t38 t32 = true :=
  pairOK_exacto_of_box t38 t32 (bbox t38.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_38_33 : pairOK_exacto t38 t33 = true :=
  pairOK_exacto_of_box t38 t33 (bbox t38.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_38_34 : pairOK_exacto t38 t34 = true :=
  pairOK_exacto_of_edges t38 t34 (bbox t38.verts) (bbox t34.verts) rfl rfl (by
    rw [pairOK_comm, par_34_38]
    simp [colf_38_34])
theorem exacto_38_35 : pairOK_exacto t38 t35 = true :=
  pairOK_exacto_of_edges t38 t35 (bbox t38.verts) (bbox t35.verts) rfl rfl (by
    rw [pairOK_comm, par_35_38]
    simp [colf_38_35])
theorem exacto_38_36 : pairOK_exacto t38 t36 = true :=
  pairOK_exacto_of_edges t38 t36 (bbox t38.verts) (bbox t36.verts) rfl rfl (by
    rw [pairOK_comm, par_36_38]
    simp [colf_38_36])
theorem exacto_38_37 : pairOK_exacto t38 t37 = true :=
  pairOK_exacto_of_edges t38 t37 (bbox t38.verts) (bbox t37.verts) rfl rfl (by
    rw [pairOK_comm, par_37_38]
    simp [colf_38_37])
theorem exacto_38_39 : pairOK_exacto t38 t39 = true :=
  pairOK_exacto_of_edges t38 t39 (bbox t38.verts) (bbox t39.verts) rfl rfl (by
    rw [par_38_39]
    simp [colf_38_39])
theorem exacto_38_40 : pairOK_exacto t38 t40 = true :=
  pairOK_exacto_of_box t38 t40 (bbox t38.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_38_41 : pairOK_exacto t38 t41 = true :=
  pairOK_exacto_of_edges t38 t41 (bbox t38.verts) (bbox t41.verts) rfl rfl (by
    rw [par_38_41]
    simp [colf_38_41])
theorem exacto_38_42 : pairOK_exacto t38 t42 = true :=
  pairOK_exacto_of_box t38 t42 (bbox t38.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_38_43 : pairOK_exacto t38 t43 = true :=
  pairOK_exacto_of_box t38 t43 (bbox t38.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_38_44 : pairOK_exacto t38 t44 = true :=
  pairOK_exacto_of_box t38 t44 (bbox t38.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_38_45 : pairOK_exacto t38 t45 = true :=
  pairOK_exacto_of_box t38 t45 (bbox t38.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_38_46 : pairOK_exacto t38 t46 = true :=
  pairOK_exacto_of_box t38 t46 (bbox t38.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_38_47 : pairOK_exacto t38 t47 = true :=
  pairOK_exacto_of_box t38 t47 (bbox t38.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_38_48 : pairOK_exacto t38 t48 = true :=
  pairOK_exacto_of_box t38 t48 (bbox t38.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_38_49 : pairOK_exacto t38 t49 = true :=
  pairOK_exacto_of_box t38 t49 (bbox t38.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_38_50 : pairOK_exacto t38 t50 = true :=
  pairOK_exacto_of_box t38 t50 (bbox t38.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_38_51 : pairOK_exacto t38 t51 = true :=
  pairOK_exacto_of_box t38 t51 (bbox t38.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_38_52 : pairOK_exacto t38 t52 = true :=
  pairOK_exacto_of_box t38 t52 (bbox t38.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_38_53 : pairOK_exacto t38 t53 = true :=
  pairOK_exacto_of_box t38 t53 (bbox t38.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_38_54 : pairOK_exacto t38 t54 = true :=
  pairOK_exacto_of_box t38 t54 (bbox t38.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_38_55 : pairOK_exacto t38 t55 = true :=
  pairOK_exacto_of_box t38 t55 (bbox t38.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_38_56 : pairOK_exacto t38 t56 = true :=
  pairOK_exacto_of_box t38 t56 (bbox t38.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_38_57 : pairOK_exacto t38 t57 = true :=
  pairOK_exacto_of_box t38 t57 (bbox t38.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_38_58 : pairOK_exacto t38 t58 = true :=
  pairOK_exacto_of_box t38 t58 (bbox t38.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_38_59 : pairOK_exacto t38 t59 = true :=
  pairOK_exacto_of_box t38 t59 (bbox t38.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_38_60 : pairOK_exacto t38 t60 = true :=
  pairOK_exacto_of_box t38 t60 (bbox t38.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_38_61 : pairOK_exacto t38 t61 = true :=
  pairOK_exacto_of_box t38 t61 (bbox t38.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_38_62 : pairOK_exacto t38 t62 = true :=
  pairOK_exacto_of_box t38 t62 (bbox t38.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_38_63 : pairOK_exacto t38 t63 = true :=
  pairOK_exacto_of_box t38 t63 (bbox t38.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_38_64 : pairOK_exacto t38 t64 = true :=
  pairOK_exacto_of_box t38 t64 (bbox t38.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_38_65 : pairOK_exacto t38 t65 = true :=
  pairOK_exacto_of_box t38 t65 (bbox t38.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_38_66 : pairOK_exacto t38 t66 = true :=
  pairOK_exacto_of_box t38 t66 (bbox t38.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_38_67 : pairOK_exacto t38 t67 = true :=
  pairOK_exacto_of_box t38 t67 (bbox t38.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_38_68 : pairOK_exacto t38 t68 = true :=
  pairOK_exacto_of_box t38 t68 (bbox t38.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_38_69 : pairOK_exacto t38 t69 = true :=
  pairOK_exacto_of_box t38 t69 (bbox t38.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_38_70 : pairOK_exacto t38 t70 = true :=
  pairOK_exacto_of_box t38 t70 (bbox t38.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_38_71 : pairOK_exacto t38 t71 = true :=
  pairOK_exacto_of_box t38 t71 (bbox t38.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_38_72 : pairOK_exacto t38 t72 = true :=
  pairOK_exacto_of_box t38 t72 (bbox t38.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_38_73 : pairOK_exacto t38 t73 = true :=
  pairOK_exacto_of_box t38 t73 (bbox t38.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_38_74 : pairOK_exacto t38 t74 = true :=
  pairOK_exacto_of_box t38 t74 (bbox t38.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_38_75 : pairOK_exacto t38 t75 = true :=
  pairOK_exacto_of_box t38 t75 (bbox t38.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_38_76 : pairOK_exacto t38 t76 = true :=
  pairOK_exacto_of_box t38 t76 (bbox t38.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_39_0 : pairOK_exacto t39 t0 = true :=
  pairOK_exacto_of_box t39 t0 (bbox t39.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_39_1 : pairOK_exacto t39 t1 = true :=
  pairOK_exacto_of_box t39 t1 (bbox t39.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_39_2 : pairOK_exacto t39 t2 = true :=
  pairOK_exacto_of_box t39 t2 (bbox t39.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_39_3 : pairOK_exacto t39 t3 = true :=
  pairOK_exacto_of_box t39 t3 (bbox t39.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_39_4 : pairOK_exacto t39 t4 = true :=
  pairOK_exacto_of_box t39 t4 (bbox t39.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_39_5 : pairOK_exacto t39 t5 = true :=
  pairOK_exacto_of_box t39 t5 (bbox t39.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_39_6 : pairOK_exacto t39 t6 = true :=
  pairOK_exacto_of_box t39 t6 (bbox t39.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_39_7 : pairOK_exacto t39 t7 = true :=
  pairOK_exacto_of_box t39 t7 (bbox t39.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_39_8 : pairOK_exacto t39 t8 = true :=
  pairOK_exacto_of_box t39 t8 (bbox t39.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_39_9 : pairOK_exacto t39 t9 = true :=
  pairOK_exacto_of_box t39 t9 (bbox t39.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_39_10 : pairOK_exacto t39 t10 = true :=
  pairOK_exacto_of_box t39 t10 (bbox t39.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_39_11 : pairOK_exacto t39 t11 = true :=
  pairOK_exacto_of_box t39 t11 (bbox t39.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_39_12 : pairOK_exacto t39 t12 = true :=
  pairOK_exacto_of_box t39 t12 (bbox t39.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_39_13 : pairOK_exacto t39 t13 = true :=
  pairOK_exacto_of_box t39 t13 (bbox t39.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_39_14 : pairOK_exacto t39 t14 = true :=
  pairOK_exacto_of_box t39 t14 (bbox t39.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_39_15 : pairOK_exacto t39 t15 = true :=
  pairOK_exacto_of_box t39 t15 (bbox t39.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_39_16 : pairOK_exacto t39 t16 = true :=
  pairOK_exacto_of_box t39 t16 (bbox t39.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_39_17 : pairOK_exacto t39 t17 = true :=
  pairOK_exacto_of_box t39 t17 (bbox t39.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_39_18 : pairOK_exacto t39 t18 = true :=
  pairOK_exacto_of_box t39 t18 (bbox t39.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_39_19 : pairOK_exacto t39 t19 = true :=
  pairOK_exacto_of_box t39 t19 (bbox t39.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_39_20 : pairOK_exacto t39 t20 = true :=
  pairOK_exacto_of_box t39 t20 (bbox t39.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_39_21 : pairOK_exacto t39 t21 = true :=
  pairOK_exacto_of_box t39 t21 (bbox t39.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_39_22 : pairOK_exacto t39 t22 = true :=
  pairOK_exacto_of_box t39 t22 (bbox t39.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_39_23 : pairOK_exacto t39 t23 = true :=
  pairOK_exacto_of_box t39 t23 (bbox t39.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_39_24 : pairOK_exacto t39 t24 = true :=
  pairOK_exacto_of_box t39 t24 (bbox t39.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_39_25 : pairOK_exacto t39 t25 = true :=
  pairOK_exacto_of_box t39 t25 (bbox t39.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_39_26 : pairOK_exacto t39 t26 = true :=
  pairOK_exacto_of_box t39 t26 (bbox t39.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_39_27 : pairOK_exacto t39 t27 = true :=
  pairOK_exacto_of_box t39 t27 (bbox t39.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_39_28 : pairOK_exacto t39 t28 = true :=
  pairOK_exacto_of_box t39 t28 (bbox t39.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_39_29 : pairOK_exacto t39 t29 = true :=
  pairOK_exacto_of_box t39 t29 (bbox t39.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_39_30 : pairOK_exacto t39 t30 = true :=
  pairOK_exacto_of_box t39 t30 (bbox t39.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_39_31 : pairOK_exacto t39 t31 = true :=
  pairOK_exacto_of_box t39 t31 (bbox t39.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_39_32 : pairOK_exacto t39 t32 = true :=
  pairOK_exacto_of_box t39 t32 (bbox t39.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_39_33 : pairOK_exacto t39 t33 = true :=
  pairOK_exacto_of_box t39 t33 (bbox t39.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_39_34 : pairOK_exacto t39 t34 = true :=
  pairOK_exacto_of_box t39 t34 (bbox t39.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_39_35 : pairOK_exacto t39 t35 = true :=
  pairOK_exacto_of_edges t39 t35 (bbox t39.verts) (bbox t35.verts) rfl rfl (by
    rw [pairOK_comm, par_35_39]
    simp [colf_39_35])
theorem exacto_39_36 : pairOK_exacto t39 t36 = true :=
  pairOK_exacto_of_edges t39 t36 (bbox t39.verts) (bbox t36.verts) rfl rfl (by
    rw [pairOK_comm, par_36_39]
    simp [colf_39_36])
theorem exacto_39_37 : pairOK_exacto t39 t37 = true :=
  pairOK_exacto_of_edges t39 t37 (bbox t39.verts) (bbox t37.verts) rfl rfl (by
    rw [pairOK_comm, par_37_39]
    simp [colf_39_37])
theorem exacto_39_38 : pairOK_exacto t39 t38 = true :=
  pairOK_exacto_of_edges t39 t38 (bbox t39.verts) (bbox t38.verts) rfl rfl (by
    rw [pairOK_comm, par_38_39]
    simp [colf_39_38])
theorem exacto_39_40 : pairOK_exacto t39 t40 = true :=
  pairOK_exacto_of_edges t39 t40 (bbox t39.verts) (bbox t40.verts) rfl rfl (by
    rw [par_39_40]
    simp [colf_39_40])
theorem exacto_39_41 : pairOK_exacto t39 t41 = true :=
  pairOK_exacto_of_edges t39 t41 (bbox t39.verts) (bbox t41.verts) rfl rfl (by
    rw [par_39_41]
    simp [colf_39_41])
theorem exacto_39_42 : pairOK_exacto t39 t42 = true :=
  pairOK_exacto_of_edges t39 t42 (bbox t39.verts) (bbox t42.verts) rfl rfl (by
    rw [par_39_42]
    simp [colf_39_42])
theorem exacto_39_43 : pairOK_exacto t39 t43 = true :=
  pairOK_exacto_of_box t39 t43 (bbox t39.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_39_44 : pairOK_exacto t39 t44 = true :=
  pairOK_exacto_of_box t39 t44 (bbox t39.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_39_45 : pairOK_exacto t39 t45 = true :=
  pairOK_exacto_of_box t39 t45 (bbox t39.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_39_46 : pairOK_exacto t39 t46 = true :=
  pairOK_exacto_of_box t39 t46 (bbox t39.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_39_47 : pairOK_exacto t39 t47 = true :=
  pairOK_exacto_of_box t39 t47 (bbox t39.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_39_48 : pairOK_exacto t39 t48 = true :=
  pairOK_exacto_of_box t39 t48 (bbox t39.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_39_49 : pairOK_exacto t39 t49 = true :=
  pairOK_exacto_of_box t39 t49 (bbox t39.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_39_50 : pairOK_exacto t39 t50 = true :=
  pairOK_exacto_of_box t39 t50 (bbox t39.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_39_51 : pairOK_exacto t39 t51 = true :=
  pairOK_exacto_of_box t39 t51 (bbox t39.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_39_52 : pairOK_exacto t39 t52 = true :=
  pairOK_exacto_of_box t39 t52 (bbox t39.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_39_53 : pairOK_exacto t39 t53 = true :=
  pairOK_exacto_of_box t39 t53 (bbox t39.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_39_54 : pairOK_exacto t39 t54 = true :=
  pairOK_exacto_of_box t39 t54 (bbox t39.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_39_55 : pairOK_exacto t39 t55 = true :=
  pairOK_exacto_of_box t39 t55 (bbox t39.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_39_56 : pairOK_exacto t39 t56 = true :=
  pairOK_exacto_of_box t39 t56 (bbox t39.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_39_57 : pairOK_exacto t39 t57 = true :=
  pairOK_exacto_of_box t39 t57 (bbox t39.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_39_58 : pairOK_exacto t39 t58 = true :=
  pairOK_exacto_of_box t39 t58 (bbox t39.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_39_59 : pairOK_exacto t39 t59 = true :=
  pairOK_exacto_of_box t39 t59 (bbox t39.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_39_60 : pairOK_exacto t39 t60 = true :=
  pairOK_exacto_of_box t39 t60 (bbox t39.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_39_61 : pairOK_exacto t39 t61 = true :=
  pairOK_exacto_of_box t39 t61 (bbox t39.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_39_62 : pairOK_exacto t39 t62 = true :=
  pairOK_exacto_of_box t39 t62 (bbox t39.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_39_63 : pairOK_exacto t39 t63 = true :=
  pairOK_exacto_of_box t39 t63 (bbox t39.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_39_64 : pairOK_exacto t39 t64 = true :=
  pairOK_exacto_of_box t39 t64 (bbox t39.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_39_65 : pairOK_exacto t39 t65 = true :=
  pairOK_exacto_of_box t39 t65 (bbox t39.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_39_66 : pairOK_exacto t39 t66 = true :=
  pairOK_exacto_of_box t39 t66 (bbox t39.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_39_67 : pairOK_exacto t39 t67 = true :=
  pairOK_exacto_of_box t39 t67 (bbox t39.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_39_68 : pairOK_exacto t39 t68 = true :=
  pairOK_exacto_of_box t39 t68 (bbox t39.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_39_69 : pairOK_exacto t39 t69 = true :=
  pairOK_exacto_of_box t39 t69 (bbox t39.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_39_70 : pairOK_exacto t39 t70 = true :=
  pairOK_exacto_of_box t39 t70 (bbox t39.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_39_71 : pairOK_exacto t39 t71 = true :=
  pairOK_exacto_of_box t39 t71 (bbox t39.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_39_72 : pairOK_exacto t39 t72 = true :=
  pairOK_exacto_of_box t39 t72 (bbox t39.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_39_73 : pairOK_exacto t39 t73 = true :=
  pairOK_exacto_of_box t39 t73 (bbox t39.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_39_74 : pairOK_exacto t39 t74 = true :=
  pairOK_exacto_of_box t39 t74 (bbox t39.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_39_75 : pairOK_exacto t39 t75 = true :=
  pairOK_exacto_of_box t39 t75 (bbox t39.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_39_76 : pairOK_exacto t39 t76 = true :=
  pairOK_exacto_of_box t39 t76 (bbox t39.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_40_0 : pairOK_exacto t40 t0 = true :=
  pairOK_exacto_of_box t40 t0 (bbox t40.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_40_1 : pairOK_exacto t40 t1 = true :=
  pairOK_exacto_of_box t40 t1 (bbox t40.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_40_2 : pairOK_exacto t40 t2 = true :=
  pairOK_exacto_of_box t40 t2 (bbox t40.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_40_3 : pairOK_exacto t40 t3 = true :=
  pairOK_exacto_of_box t40 t3 (bbox t40.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_40_4 : pairOK_exacto t40 t4 = true :=
  pairOK_exacto_of_box t40 t4 (bbox t40.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_40_5 : pairOK_exacto t40 t5 = true :=
  pairOK_exacto_of_box t40 t5 (bbox t40.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_40_6 : pairOK_exacto t40 t6 = true :=
  pairOK_exacto_of_box t40 t6 (bbox t40.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_40_7 : pairOK_exacto t40 t7 = true :=
  pairOK_exacto_of_box t40 t7 (bbox t40.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_40_8 : pairOK_exacto t40 t8 = true :=
  pairOK_exacto_of_box t40 t8 (bbox t40.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_40_9 : pairOK_exacto t40 t9 = true :=
  pairOK_exacto_of_box t40 t9 (bbox t40.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_40_10 : pairOK_exacto t40 t10 = true :=
  pairOK_exacto_of_box t40 t10 (bbox t40.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_40_11 : pairOK_exacto t40 t11 = true :=
  pairOK_exacto_of_box t40 t11 (bbox t40.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_40_12 : pairOK_exacto t40 t12 = true :=
  pairOK_exacto_of_box t40 t12 (bbox t40.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_40_13 : pairOK_exacto t40 t13 = true :=
  pairOK_exacto_of_box t40 t13 (bbox t40.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_40_14 : pairOK_exacto t40 t14 = true :=
  pairOK_exacto_of_box t40 t14 (bbox t40.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_40_15 : pairOK_exacto t40 t15 = true :=
  pairOK_exacto_of_box t40 t15 (bbox t40.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_40_16 : pairOK_exacto t40 t16 = true :=
  pairOK_exacto_of_box t40 t16 (bbox t40.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_40_17 : pairOK_exacto t40 t17 = true :=
  pairOK_exacto_of_box t40 t17 (bbox t40.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_40_18 : pairOK_exacto t40 t18 = true :=
  pairOK_exacto_of_box t40 t18 (bbox t40.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_40_19 : pairOK_exacto t40 t19 = true :=
  pairOK_exacto_of_box t40 t19 (bbox t40.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_40_20 : pairOK_exacto t40 t20 = true :=
  pairOK_exacto_of_box t40 t20 (bbox t40.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_40_21 : pairOK_exacto t40 t21 = true :=
  pairOK_exacto_of_box t40 t21 (bbox t40.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_40_22 : pairOK_exacto t40 t22 = true :=
  pairOK_exacto_of_box t40 t22 (bbox t40.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_40_23 : pairOK_exacto t40 t23 = true :=
  pairOK_exacto_of_box t40 t23 (bbox t40.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_40_24 : pairOK_exacto t40 t24 = true :=
  pairOK_exacto_of_box t40 t24 (bbox t40.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_40_25 : pairOK_exacto t40 t25 = true :=
  pairOK_exacto_of_box t40 t25 (bbox t40.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_40_26 : pairOK_exacto t40 t26 = true :=
  pairOK_exacto_of_box t40 t26 (bbox t40.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_40_27 : pairOK_exacto t40 t27 = true :=
  pairOK_exacto_of_box t40 t27 (bbox t40.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_40_28 : pairOK_exacto t40 t28 = true :=
  pairOK_exacto_of_box t40 t28 (bbox t40.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_40_29 : pairOK_exacto t40 t29 = true :=
  pairOK_exacto_of_box t40 t29 (bbox t40.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_40_30 : pairOK_exacto t40 t30 = true :=
  pairOK_exacto_of_box t40 t30 (bbox t40.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_40_31 : pairOK_exacto t40 t31 = true :=
  pairOK_exacto_of_box t40 t31 (bbox t40.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_40_32 : pairOK_exacto t40 t32 = true :=
  pairOK_exacto_of_box t40 t32 (bbox t40.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_40_33 : pairOK_exacto t40 t33 = true :=
  pairOK_exacto_of_box t40 t33 (bbox t40.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_40_34 : pairOK_exacto t40 t34 = true :=
  pairOK_exacto_of_box t40 t34 (bbox t40.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_40_35 : pairOK_exacto t40 t35 = true :=
  pairOK_exacto_of_box t40 t35 (bbox t40.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_40_36 : pairOK_exacto t40 t36 = true :=
  pairOK_exacto_of_box t40 t36 (bbox t40.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_40_37 : pairOK_exacto t40 t37 = true :=
  pairOK_exacto_of_edges t40 t37 (bbox t40.verts) (bbox t37.verts) rfl rfl (by
    rw [pairOK_comm, par_37_40]
    simp [colf_40_37])
theorem exacto_40_38 : pairOK_exacto t40 t38 = true :=
  pairOK_exacto_of_box t40 t38 (bbox t40.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_40_39 : pairOK_exacto t40 t39 = true :=
  pairOK_exacto_of_edges t40 t39 (bbox t40.verts) (bbox t39.verts) rfl rfl (by
    rw [pairOK_comm, par_39_40]
    simp [colf_40_39])
theorem exacto_40_41 : pairOK_exacto t40 t41 = true :=
  pairOK_exacto_of_edges t40 t41 (bbox t40.verts) (bbox t41.verts) rfl rfl (by
    rw [par_40_41]
    simp [colf_40_41])
theorem exacto_40_42 : pairOK_exacto t40 t42 = true :=
  pairOK_exacto_of_edges t40 t42 (bbox t40.verts) (bbox t42.verts) rfl rfl (by
    rw [par_40_42]
    simp [colf_40_42])
theorem exacto_40_43 : pairOK_exacto t40 t43 = true :=
  pairOK_exacto_of_box t40 t43 (bbox t40.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_40_44 : pairOK_exacto t40 t44 = true :=
  pairOK_exacto_of_box t40 t44 (bbox t40.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_40_45 : pairOK_exacto t40 t45 = true :=
  pairOK_exacto_of_box t40 t45 (bbox t40.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_40_46 : pairOK_exacto t40 t46 = true :=
  pairOK_exacto_of_box t40 t46 (bbox t40.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_40_47 : pairOK_exacto t40 t47 = true :=
  pairOK_exacto_of_box t40 t47 (bbox t40.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_40_48 : pairOK_exacto t40 t48 = true :=
  pairOK_exacto_of_box t40 t48 (bbox t40.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_40_49 : pairOK_exacto t40 t49 = true :=
  pairOK_exacto_of_box t40 t49 (bbox t40.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_40_50 : pairOK_exacto t40 t50 = true :=
  pairOK_exacto_of_box t40 t50 (bbox t40.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_40_51 : pairOK_exacto t40 t51 = true :=
  pairOK_exacto_of_box t40 t51 (bbox t40.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_40_52 : pairOK_exacto t40 t52 = true :=
  pairOK_exacto_of_box t40 t52 (bbox t40.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_40_53 : pairOK_exacto t40 t53 = true :=
  pairOK_exacto_of_box t40 t53 (bbox t40.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_40_54 : pairOK_exacto t40 t54 = true :=
  pairOK_exacto_of_box t40 t54 (bbox t40.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_40_55 : pairOK_exacto t40 t55 = true :=
  pairOK_exacto_of_box t40 t55 (bbox t40.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_40_56 : pairOK_exacto t40 t56 = true :=
  pairOK_exacto_of_box t40 t56 (bbox t40.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_40_57 : pairOK_exacto t40 t57 = true :=
  pairOK_exacto_of_box t40 t57 (bbox t40.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_40_58 : pairOK_exacto t40 t58 = true :=
  pairOK_exacto_of_box t40 t58 (bbox t40.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_40_59 : pairOK_exacto t40 t59 = true :=
  pairOK_exacto_of_box t40 t59 (bbox t40.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_40_60 : pairOK_exacto t40 t60 = true :=
  pairOK_exacto_of_box t40 t60 (bbox t40.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_40_61 : pairOK_exacto t40 t61 = true :=
  pairOK_exacto_of_box t40 t61 (bbox t40.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_40_62 : pairOK_exacto t40 t62 = true :=
  pairOK_exacto_of_box t40 t62 (bbox t40.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_40_63 : pairOK_exacto t40 t63 = true :=
  pairOK_exacto_of_box t40 t63 (bbox t40.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_40_64 : pairOK_exacto t40 t64 = true :=
  pairOK_exacto_of_box t40 t64 (bbox t40.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_40_65 : pairOK_exacto t40 t65 = true :=
  pairOK_exacto_of_box t40 t65 (bbox t40.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_40_66 : pairOK_exacto t40 t66 = true :=
  pairOK_exacto_of_box t40 t66 (bbox t40.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_40_67 : pairOK_exacto t40 t67 = true :=
  pairOK_exacto_of_box t40 t67 (bbox t40.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_40_68 : pairOK_exacto t40 t68 = true :=
  pairOK_exacto_of_box t40 t68 (bbox t40.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_40_69 : pairOK_exacto t40 t69 = true :=
  pairOK_exacto_of_box t40 t69 (bbox t40.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_40_70 : pairOK_exacto t40 t70 = true :=
  pairOK_exacto_of_box t40 t70 (bbox t40.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_40_71 : pairOK_exacto t40 t71 = true :=
  pairOK_exacto_of_box t40 t71 (bbox t40.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_40_72 : pairOK_exacto t40 t72 = true :=
  pairOK_exacto_of_box t40 t72 (bbox t40.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_40_73 : pairOK_exacto t40 t73 = true :=
  pairOK_exacto_of_box t40 t73 (bbox t40.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_40_74 : pairOK_exacto t40 t74 = true :=
  pairOK_exacto_of_box t40 t74 (bbox t40.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_40_75 : pairOK_exacto t40 t75 = true :=
  pairOK_exacto_of_box t40 t75 (bbox t40.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_40_76 : pairOK_exacto t40 t76 = true :=
  pairOK_exacto_of_box t40 t76 (bbox t40.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_41_0 : pairOK_exacto t41 t0 = true :=
  pairOK_exacto_of_box t41 t0 (bbox t41.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_41_1 : pairOK_exacto t41 t1 = true :=
  pairOK_exacto_of_box t41 t1 (bbox t41.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_41_2 : pairOK_exacto t41 t2 = true :=
  pairOK_exacto_of_box t41 t2 (bbox t41.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_41_3 : pairOK_exacto t41 t3 = true :=
  pairOK_exacto_of_box t41 t3 (bbox t41.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_41_4 : pairOK_exacto t41 t4 = true :=
  pairOK_exacto_of_box t41 t4 (bbox t41.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_41_5 : pairOK_exacto t41 t5 = true :=
  pairOK_exacto_of_box t41 t5 (bbox t41.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_41_6 : pairOK_exacto t41 t6 = true :=
  pairOK_exacto_of_box t41 t6 (bbox t41.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_41_7 : pairOK_exacto t41 t7 = true :=
  pairOK_exacto_of_box t41 t7 (bbox t41.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_41_8 : pairOK_exacto t41 t8 = true :=
  pairOK_exacto_of_box t41 t8 (bbox t41.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_41_9 : pairOK_exacto t41 t9 = true :=
  pairOK_exacto_of_box t41 t9 (bbox t41.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_41_10 : pairOK_exacto t41 t10 = true :=
  pairOK_exacto_of_box t41 t10 (bbox t41.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_41_11 : pairOK_exacto t41 t11 = true :=
  pairOK_exacto_of_box t41 t11 (bbox t41.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_41_12 : pairOK_exacto t41 t12 = true :=
  pairOK_exacto_of_box t41 t12 (bbox t41.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_41_13 : pairOK_exacto t41 t13 = true :=
  pairOK_exacto_of_box t41 t13 (bbox t41.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_41_14 : pairOK_exacto t41 t14 = true :=
  pairOK_exacto_of_box t41 t14 (bbox t41.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_41_15 : pairOK_exacto t41 t15 = true :=
  pairOK_exacto_of_box t41 t15 (bbox t41.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_41_16 : pairOK_exacto t41 t16 = true :=
  pairOK_exacto_of_box t41 t16 (bbox t41.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_41_17 : pairOK_exacto t41 t17 = true :=
  pairOK_exacto_of_box t41 t17 (bbox t41.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_41_18 : pairOK_exacto t41 t18 = true :=
  pairOK_exacto_of_box t41 t18 (bbox t41.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_41_19 : pairOK_exacto t41 t19 = true :=
  pairOK_exacto_of_box t41 t19 (bbox t41.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_41_20 : pairOK_exacto t41 t20 = true :=
  pairOK_exacto_of_box t41 t20 (bbox t41.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_41_21 : pairOK_exacto t41 t21 = true :=
  pairOK_exacto_of_box t41 t21 (bbox t41.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_41_22 : pairOK_exacto t41 t22 = true :=
  pairOK_exacto_of_box t41 t22 (bbox t41.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_41_23 : pairOK_exacto t41 t23 = true :=
  pairOK_exacto_of_box t41 t23 (bbox t41.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_41_24 : pairOK_exacto t41 t24 = true :=
  pairOK_exacto_of_box t41 t24 (bbox t41.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_41_25 : pairOK_exacto t41 t25 = true :=
  pairOK_exacto_of_box t41 t25 (bbox t41.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_41_26 : pairOK_exacto t41 t26 = true :=
  pairOK_exacto_of_box t41 t26 (bbox t41.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_41_27 : pairOK_exacto t41 t27 = true :=
  pairOK_exacto_of_box t41 t27 (bbox t41.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_41_28 : pairOK_exacto t41 t28 = true :=
  pairOK_exacto_of_box t41 t28 (bbox t41.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_41_29 : pairOK_exacto t41 t29 = true :=
  pairOK_exacto_of_box t41 t29 (bbox t41.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_41_30 : pairOK_exacto t41 t30 = true :=
  pairOK_exacto_of_box t41 t30 (bbox t41.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_41_31 : pairOK_exacto t41 t31 = true :=
  pairOK_exacto_of_box t41 t31 (bbox t41.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_41_32 : pairOK_exacto t41 t32 = true :=
  pairOK_exacto_of_box t41 t32 (bbox t41.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_41_33 : pairOK_exacto t41 t33 = true :=
  pairOK_exacto_of_box t41 t33 (bbox t41.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_41_34 : pairOK_exacto t41 t34 = true :=
  pairOK_exacto_of_box t41 t34 (bbox t41.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_41_35 : pairOK_exacto t41 t35 = true :=
  pairOK_exacto_of_box t41 t35 (bbox t41.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_41_36 : pairOK_exacto t41 t36 = true :=
  pairOK_exacto_of_edges t41 t36 (bbox t41.verts) (bbox t36.verts) rfl rfl (by
    rw [pairOK_comm, par_36_41]
    simp [colf_41_36])
theorem exacto_41_37 : pairOK_exacto t41 t37 = true :=
  pairOK_exacto_of_edges t41 t37 (bbox t41.verts) (bbox t37.verts) rfl rfl (by
    rw [pairOK_comm, par_37_41]
    simp [colf_41_37])
theorem exacto_41_38 : pairOK_exacto t41 t38 = true :=
  pairOK_exacto_of_edges t41 t38 (bbox t41.verts) (bbox t38.verts) rfl rfl (by
    rw [pairOK_comm, par_38_41]
    simp [colf_41_38])
theorem exacto_41_39 : pairOK_exacto t41 t39 = true :=
  pairOK_exacto_of_edges t41 t39 (bbox t41.verts) (bbox t39.verts) rfl rfl (by
    rw [pairOK_comm, par_39_41]
    simp [colf_41_39])
theorem exacto_41_40 : pairOK_exacto t41 t40 = true :=
  pairOK_exacto_of_edges t41 t40 (bbox t41.verts) (bbox t40.verts) rfl rfl (by
    rw [pairOK_comm, par_40_41]
    simp [colf_41_40])
theorem exacto_41_42 : pairOK_exacto t41 t42 = true :=
  pairOK_exacto_of_box t41 t42 (bbox t41.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_41_43 : pairOK_exacto t41 t43 = true :=
  pairOK_exacto_of_box t41 t43 (bbox t41.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_41_44 : pairOK_exacto t41 t44 = true :=
  pairOK_exacto_of_box t41 t44 (bbox t41.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_41_45 : pairOK_exacto t41 t45 = true :=
  pairOK_exacto_of_box t41 t45 (bbox t41.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_41_46 : pairOK_exacto t41 t46 = true :=
  pairOK_exacto_of_box t41 t46 (bbox t41.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_41_47 : pairOK_exacto t41 t47 = true :=
  pairOK_exacto_of_box t41 t47 (bbox t41.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_41_48 : pairOK_exacto t41 t48 = true :=
  pairOK_exacto_of_box t41 t48 (bbox t41.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_41_49 : pairOK_exacto t41 t49 = true :=
  pairOK_exacto_of_box t41 t49 (bbox t41.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_41_50 : pairOK_exacto t41 t50 = true :=
  pairOK_exacto_of_box t41 t50 (bbox t41.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_41_51 : pairOK_exacto t41 t51 = true :=
  pairOK_exacto_of_box t41 t51 (bbox t41.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_41_52 : pairOK_exacto t41 t52 = true :=
  pairOK_exacto_of_box t41 t52 (bbox t41.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_41_53 : pairOK_exacto t41 t53 = true :=
  pairOK_exacto_of_box t41 t53 (bbox t41.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_41_54 : pairOK_exacto t41 t54 = true :=
  pairOK_exacto_of_box t41 t54 (bbox t41.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_41_55 : pairOK_exacto t41 t55 = true :=
  pairOK_exacto_of_box t41 t55 (bbox t41.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_41_56 : pairOK_exacto t41 t56 = true :=
  pairOK_exacto_of_box t41 t56 (bbox t41.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_41_57 : pairOK_exacto t41 t57 = true :=
  pairOK_exacto_of_box t41 t57 (bbox t41.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_41_58 : pairOK_exacto t41 t58 = true :=
  pairOK_exacto_of_box t41 t58 (bbox t41.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_41_59 : pairOK_exacto t41 t59 = true :=
  pairOK_exacto_of_box t41 t59 (bbox t41.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_41_60 : pairOK_exacto t41 t60 = true :=
  pairOK_exacto_of_box t41 t60 (bbox t41.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_41_61 : pairOK_exacto t41 t61 = true :=
  pairOK_exacto_of_box t41 t61 (bbox t41.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_41_62 : pairOK_exacto t41 t62 = true :=
  pairOK_exacto_of_box t41 t62 (bbox t41.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_41_63 : pairOK_exacto t41 t63 = true :=
  pairOK_exacto_of_box t41 t63 (bbox t41.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_41_64 : pairOK_exacto t41 t64 = true :=
  pairOK_exacto_of_box t41 t64 (bbox t41.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_41_65 : pairOK_exacto t41 t65 = true :=
  pairOK_exacto_of_box t41 t65 (bbox t41.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_41_66 : pairOK_exacto t41 t66 = true :=
  pairOK_exacto_of_box t41 t66 (bbox t41.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_41_67 : pairOK_exacto t41 t67 = true :=
  pairOK_exacto_of_box t41 t67 (bbox t41.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_41_68 : pairOK_exacto t41 t68 = true :=
  pairOK_exacto_of_box t41 t68 (bbox t41.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_41_69 : pairOK_exacto t41 t69 = true :=
  pairOK_exacto_of_box t41 t69 (bbox t41.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_41_70 : pairOK_exacto t41 t70 = true :=
  pairOK_exacto_of_box t41 t70 (bbox t41.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_41_71 : pairOK_exacto t41 t71 = true :=
  pairOK_exacto_of_box t41 t71 (bbox t41.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_41_72 : pairOK_exacto t41 t72 = true :=
  pairOK_exacto_of_box t41 t72 (bbox t41.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_41_73 : pairOK_exacto t41 t73 = true :=
  pairOK_exacto_of_box t41 t73 (bbox t41.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_41_74 : pairOK_exacto t41 t74 = true :=
  pairOK_exacto_of_box t41 t74 (bbox t41.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_41_75 : pairOK_exacto t41 t75 = true :=
  pairOK_exacto_of_box t41 t75 (bbox t41.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_41_76 : pairOK_exacto t41 t76 = true :=
  pairOK_exacto_of_box t41 t76 (bbox t41.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_42_0 : pairOK_exacto t42 t0 = true :=
  pairOK_exacto_of_box t42 t0 (bbox t42.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_42_1 : pairOK_exacto t42 t1 = true :=
  pairOK_exacto_of_box t42 t1 (bbox t42.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_42_2 : pairOK_exacto t42 t2 = true :=
  pairOK_exacto_of_box t42 t2 (bbox t42.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_42_3 : pairOK_exacto t42 t3 = true :=
  pairOK_exacto_of_box t42 t3 (bbox t42.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_42_4 : pairOK_exacto t42 t4 = true :=
  pairOK_exacto_of_box t42 t4 (bbox t42.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_42_5 : pairOK_exacto t42 t5 = true :=
  pairOK_exacto_of_box t42 t5 (bbox t42.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_42_6 : pairOK_exacto t42 t6 = true :=
  pairOK_exacto_of_box t42 t6 (bbox t42.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_42_7 : pairOK_exacto t42 t7 = true :=
  pairOK_exacto_of_box t42 t7 (bbox t42.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_42_8 : pairOK_exacto t42 t8 = true :=
  pairOK_exacto_of_box t42 t8 (bbox t42.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_42_9 : pairOK_exacto t42 t9 = true :=
  pairOK_exacto_of_box t42 t9 (bbox t42.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_42_10 : pairOK_exacto t42 t10 = true :=
  pairOK_exacto_of_box t42 t10 (bbox t42.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_42_11 : pairOK_exacto t42 t11 = true :=
  pairOK_exacto_of_box t42 t11 (bbox t42.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_42_12 : pairOK_exacto t42 t12 = true :=
  pairOK_exacto_of_box t42 t12 (bbox t42.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_42_13 : pairOK_exacto t42 t13 = true :=
  pairOK_exacto_of_box t42 t13 (bbox t42.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_42_14 : pairOK_exacto t42 t14 = true :=
  pairOK_exacto_of_box t42 t14 (bbox t42.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_42_15 : pairOK_exacto t42 t15 = true :=
  pairOK_exacto_of_box t42 t15 (bbox t42.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_42_16 : pairOK_exacto t42 t16 = true :=
  pairOK_exacto_of_box t42 t16 (bbox t42.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_42_17 : pairOK_exacto t42 t17 = true :=
  pairOK_exacto_of_box t42 t17 (bbox t42.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_42_18 : pairOK_exacto t42 t18 = true :=
  pairOK_exacto_of_box t42 t18 (bbox t42.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_42_19 : pairOK_exacto t42 t19 = true :=
  pairOK_exacto_of_box t42 t19 (bbox t42.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_42_20 : pairOK_exacto t42 t20 = true :=
  pairOK_exacto_of_box t42 t20 (bbox t42.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_42_21 : pairOK_exacto t42 t21 = true :=
  pairOK_exacto_of_box t42 t21 (bbox t42.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_42_22 : pairOK_exacto t42 t22 = true :=
  pairOK_exacto_of_box t42 t22 (bbox t42.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_42_23 : pairOK_exacto t42 t23 = true :=
  pairOK_exacto_of_box t42 t23 (bbox t42.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_42_24 : pairOK_exacto t42 t24 = true :=
  pairOK_exacto_of_box t42 t24 (bbox t42.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_42_25 : pairOK_exacto t42 t25 = true :=
  pairOK_exacto_of_box t42 t25 (bbox t42.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_42_26 : pairOK_exacto t42 t26 = true :=
  pairOK_exacto_of_box t42 t26 (bbox t42.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_42_27 : pairOK_exacto t42 t27 = true :=
  pairOK_exacto_of_box t42 t27 (bbox t42.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_42_28 : pairOK_exacto t42 t28 = true :=
  pairOK_exacto_of_box t42 t28 (bbox t42.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_42_29 : pairOK_exacto t42 t29 = true :=
  pairOK_exacto_of_box t42 t29 (bbox t42.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_42_30 : pairOK_exacto t42 t30 = true :=
  pairOK_exacto_of_box t42 t30 (bbox t42.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_42_31 : pairOK_exacto t42 t31 = true :=
  pairOK_exacto_of_box t42 t31 (bbox t42.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_42_32 : pairOK_exacto t42 t32 = true :=
  pairOK_exacto_of_box t42 t32 (bbox t42.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_42_33 : pairOK_exacto t42 t33 = true :=
  pairOK_exacto_of_box t42 t33 (bbox t42.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_42_34 : pairOK_exacto t42 t34 = true :=
  pairOK_exacto_of_edges t42 t34 (bbox t42.verts) (bbox t34.verts) rfl rfl (by
    rw [pairOK_comm, par_34_42]
    simp [colf_42_34])
theorem exacto_42_35 : pairOK_exacto t42 t35 = true :=
  pairOK_exacto_of_box t42 t35 (bbox t42.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_42_36 : pairOK_exacto t42 t36 = true :=
  pairOK_exacto_of_box t42 t36 (bbox t42.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_42_37 : pairOK_exacto t42 t37 = true :=
  pairOK_exacto_of_edges t42 t37 (bbox t42.verts) (bbox t37.verts) rfl rfl (by
    rw [pairOK_comm, par_37_42]
    simp [colf_42_37])
theorem exacto_42_38 : pairOK_exacto t42 t38 = true :=
  pairOK_exacto_of_box t42 t38 (bbox t42.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_42_39 : pairOK_exacto t42 t39 = true :=
  pairOK_exacto_of_edges t42 t39 (bbox t42.verts) (bbox t39.verts) rfl rfl (by
    rw [pairOK_comm, par_39_42]
    simp [colf_42_39])
theorem exacto_42_40 : pairOK_exacto t42 t40 = true :=
  pairOK_exacto_of_edges t42 t40 (bbox t42.verts) (bbox t40.verts) rfl rfl (by
    rw [pairOK_comm, par_40_42]
    simp [colf_42_40])
theorem exacto_42_41 : pairOK_exacto t42 t41 = true :=
  pairOK_exacto_of_box t42 t41 (bbox t42.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_42_43 : pairOK_exacto t42 t43 = true :=
  pairOK_exacto_of_edges t42 t43 (bbox t42.verts) (bbox t43.verts) rfl rfl (by
    rw [par_42_43]
    simp [colf_42_43])
theorem exacto_42_44 : pairOK_exacto t42 t44 = true :=
  pairOK_exacto_of_edges t42 t44 (bbox t42.verts) (bbox t44.verts) rfl rfl (by
    rw [par_42_44]
    simp [colf_42_44])
theorem exacto_42_45 : pairOK_exacto t42 t45 = true :=
  pairOK_exacto_of_box t42 t45 (bbox t42.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_42_46 : pairOK_exacto t42 t46 = true :=
  pairOK_exacto_of_box t42 t46 (bbox t42.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_42_47 : pairOK_exacto t42 t47 = true :=
  pairOK_exacto_of_box t42 t47 (bbox t42.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_42_48 : pairOK_exacto t42 t48 = true :=
  pairOK_exacto_of_box t42 t48 (bbox t42.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_42_49 : pairOK_exacto t42 t49 = true :=
  pairOK_exacto_of_box t42 t49 (bbox t42.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_42_50 : pairOK_exacto t42 t50 = true :=
  pairOK_exacto_of_box t42 t50 (bbox t42.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_42_51 : pairOK_exacto t42 t51 = true :=
  pairOK_exacto_of_box t42 t51 (bbox t42.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_42_52 : pairOK_exacto t42 t52 = true :=
  pairOK_exacto_of_box t42 t52 (bbox t42.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_42_53 : pairOK_exacto t42 t53 = true :=
  pairOK_exacto_of_box t42 t53 (bbox t42.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_42_54 : pairOK_exacto t42 t54 = true :=
  pairOK_exacto_of_box t42 t54 (bbox t42.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_42_55 : pairOK_exacto t42 t55 = true :=
  pairOK_exacto_of_box t42 t55 (bbox t42.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_42_56 : pairOK_exacto t42 t56 = true :=
  pairOK_exacto_of_box t42 t56 (bbox t42.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_42_57 : pairOK_exacto t42 t57 = true :=
  pairOK_exacto_of_box t42 t57 (bbox t42.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_42_58 : pairOK_exacto t42 t58 = true :=
  pairOK_exacto_of_box t42 t58 (bbox t42.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_42_59 : pairOK_exacto t42 t59 = true :=
  pairOK_exacto_of_box t42 t59 (bbox t42.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_42_60 : pairOK_exacto t42 t60 = true :=
  pairOK_exacto_of_box t42 t60 (bbox t42.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_42_61 : pairOK_exacto t42 t61 = true :=
  pairOK_exacto_of_box t42 t61 (bbox t42.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_42_62 : pairOK_exacto t42 t62 = true :=
  pairOK_exacto_of_box t42 t62 (bbox t42.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_42_63 : pairOK_exacto t42 t63 = true :=
  pairOK_exacto_of_box t42 t63 (bbox t42.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_42_64 : pairOK_exacto t42 t64 = true :=
  pairOK_exacto_of_box t42 t64 (bbox t42.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_42_65 : pairOK_exacto t42 t65 = true :=
  pairOK_exacto_of_box t42 t65 (bbox t42.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_42_66 : pairOK_exacto t42 t66 = true :=
  pairOK_exacto_of_box t42 t66 (bbox t42.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_42_67 : pairOK_exacto t42 t67 = true :=
  pairOK_exacto_of_box t42 t67 (bbox t42.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_42_68 : pairOK_exacto t42 t68 = true :=
  pairOK_exacto_of_box t42 t68 (bbox t42.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_42_69 : pairOK_exacto t42 t69 = true :=
  pairOK_exacto_of_box t42 t69 (bbox t42.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_42_70 : pairOK_exacto t42 t70 = true :=
  pairOK_exacto_of_box t42 t70 (bbox t42.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_42_71 : pairOK_exacto t42 t71 = true :=
  pairOK_exacto_of_box t42 t71 (bbox t42.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_42_72 : pairOK_exacto t42 t72 = true :=
  pairOK_exacto_of_box t42 t72 (bbox t42.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_42_73 : pairOK_exacto t42 t73 = true :=
  pairOK_exacto_of_box t42 t73 (bbox t42.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_42_74 : pairOK_exacto t42 t74 = true :=
  pairOK_exacto_of_box t42 t74 (bbox t42.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_42_75 : pairOK_exacto t42 t75 = true :=
  pairOK_exacto_of_box t42 t75 (bbox t42.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_42_76 : pairOK_exacto t42 t76 = true :=
  pairOK_exacto_of_box t42 t76 (bbox t42.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_43_0 : pairOK_exacto t43 t0 = true :=
  pairOK_exacto_of_box t43 t0 (bbox t43.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_43_1 : pairOK_exacto t43 t1 = true :=
  pairOK_exacto_of_box t43 t1 (bbox t43.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_43_2 : pairOK_exacto t43 t2 = true :=
  pairOK_exacto_of_box t43 t2 (bbox t43.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_43_3 : pairOK_exacto t43 t3 = true :=
  pairOK_exacto_of_box t43 t3 (bbox t43.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_43_4 : pairOK_exacto t43 t4 = true :=
  pairOK_exacto_of_box t43 t4 (bbox t43.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_43_5 : pairOK_exacto t43 t5 = true :=
  pairOK_exacto_of_box t43 t5 (bbox t43.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_43_6 : pairOK_exacto t43 t6 = true :=
  pairOK_exacto_of_box t43 t6 (bbox t43.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_43_7 : pairOK_exacto t43 t7 = true :=
  pairOK_exacto_of_box t43 t7 (bbox t43.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_43_8 : pairOK_exacto t43 t8 = true :=
  pairOK_exacto_of_box t43 t8 (bbox t43.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_43_9 : pairOK_exacto t43 t9 = true :=
  pairOK_exacto_of_box t43 t9 (bbox t43.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_43_10 : pairOK_exacto t43 t10 = true :=
  pairOK_exacto_of_box t43 t10 (bbox t43.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_43_11 : pairOK_exacto t43 t11 = true :=
  pairOK_exacto_of_box t43 t11 (bbox t43.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_43_12 : pairOK_exacto t43 t12 = true :=
  pairOK_exacto_of_box t43 t12 (bbox t43.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_43_13 : pairOK_exacto t43 t13 = true :=
  pairOK_exacto_of_box t43 t13 (bbox t43.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_43_14 : pairOK_exacto t43 t14 = true :=
  pairOK_exacto_of_box t43 t14 (bbox t43.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_43_15 : pairOK_exacto t43 t15 = true :=
  pairOK_exacto_of_box t43 t15 (bbox t43.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_43_16 : pairOK_exacto t43 t16 = true :=
  pairOK_exacto_of_box t43 t16 (bbox t43.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_43_17 : pairOK_exacto t43 t17 = true :=
  pairOK_exacto_of_box t43 t17 (bbox t43.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_43_18 : pairOK_exacto t43 t18 = true :=
  pairOK_exacto_of_box t43 t18 (bbox t43.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_43_19 : pairOK_exacto t43 t19 = true :=
  pairOK_exacto_of_box t43 t19 (bbox t43.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_43_20 : pairOK_exacto t43 t20 = true :=
  pairOK_exacto_of_box t43 t20 (bbox t43.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_43_21 : pairOK_exacto t43 t21 = true :=
  pairOK_exacto_of_box t43 t21 (bbox t43.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_43_22 : pairOK_exacto t43 t22 = true :=
  pairOK_exacto_of_box t43 t22 (bbox t43.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_43_23 : pairOK_exacto t43 t23 = true :=
  pairOK_exacto_of_box t43 t23 (bbox t43.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_43_24 : pairOK_exacto t43 t24 = true :=
  pairOK_exacto_of_box t43 t24 (bbox t43.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_43_25 : pairOK_exacto t43 t25 = true :=
  pairOK_exacto_of_box t43 t25 (bbox t43.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_43_26 : pairOK_exacto t43 t26 = true :=
  pairOK_exacto_of_box t43 t26 (bbox t43.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_43_27 : pairOK_exacto t43 t27 = true :=
  pairOK_exacto_of_box t43 t27 (bbox t43.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_43_28 : pairOK_exacto t43 t28 = true :=
  pairOK_exacto_of_box t43 t28 (bbox t43.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_43_29 : pairOK_exacto t43 t29 = true :=
  pairOK_exacto_of_edges t43 t29 (bbox t43.verts) (bbox t29.verts) rfl rfl (by
    rw [pairOK_comm, par_29_43]
    simp [colf_43_29])
theorem exacto_43_30 : pairOK_exacto t43 t30 = true :=
  pairOK_exacto_of_edges t43 t30 (bbox t43.verts) (bbox t30.verts) rfl rfl (by
    rw [pairOK_comm, par_30_43]
    simp [colf_43_30])
theorem exacto_43_31 : pairOK_exacto t43 t31 = true :=
  pairOK_exacto_of_box t43 t31 (bbox t43.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_43_32 : pairOK_exacto t43 t32 = true :=
  pairOK_exacto_of_box t43 t32 (bbox t43.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_43_33 : pairOK_exacto t43 t33 = true :=
  pairOK_exacto_of_box t43 t33 (bbox t43.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_43_34 : pairOK_exacto t43 t34 = true :=
  pairOK_exacto_of_edges t43 t34 (bbox t43.verts) (bbox t34.verts) rfl rfl (by
    rw [pairOK_comm, par_34_43]
    simp [colf_43_34])
theorem exacto_43_35 : pairOK_exacto t43 t35 = true :=
  pairOK_exacto_of_box t43 t35 (bbox t43.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_43_36 : pairOK_exacto t43 t36 = true :=
  pairOK_exacto_of_box t43 t36 (bbox t43.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_43_37 : pairOK_exacto t43 t37 = true :=
  pairOK_exacto_of_box t43 t37 (bbox t43.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_43_38 : pairOK_exacto t43 t38 = true :=
  pairOK_exacto_of_box t43 t38 (bbox t43.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_43_39 : pairOK_exacto t43 t39 = true :=
  pairOK_exacto_of_box t43 t39 (bbox t43.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_43_40 : pairOK_exacto t43 t40 = true :=
  pairOK_exacto_of_box t43 t40 (bbox t43.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_43_41 : pairOK_exacto t43 t41 = true :=
  pairOK_exacto_of_box t43 t41 (bbox t43.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_43_42 : pairOK_exacto t43 t42 = true :=
  pairOK_exacto_of_edges t43 t42 (bbox t43.verts) (bbox t42.verts) rfl rfl (by
    rw [pairOK_comm, par_42_43]
    simp [colf_43_42])
theorem exacto_43_44 : pairOK_exacto t43 t44 = true :=
  pairOK_exacto_of_edges t43 t44 (bbox t43.verts) (bbox t44.verts) rfl rfl (by
    rw [par_43_44]
    simp [colf_43_44])
theorem exacto_43_45 : pairOK_exacto t43 t45 = true :=
  pairOK_exacto_of_box t43 t45 (bbox t43.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_43_46 : pairOK_exacto t43 t46 = true :=
  pairOK_exacto_of_edges t43 t46 (bbox t43.verts) (bbox t46.verts) rfl rfl (by
    rw [par_43_46]
    simp [colf_43_46])
theorem exacto_43_47 : pairOK_exacto t43 t47 = true :=
  pairOK_exacto_of_edges t43 t47 (bbox t43.verts) (bbox t47.verts) rfl rfl (by
    rw [par_43_47]
    simp [colf_43_47])
theorem exacto_43_48 : pairOK_exacto t43 t48 = true :=
  pairOK_exacto_of_box t43 t48 (bbox t43.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_43_49 : pairOK_exacto t43 t49 = true :=
  pairOK_exacto_of_box t43 t49 (bbox t43.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_43_50 : pairOK_exacto t43 t50 = true :=
  pairOK_exacto_of_box t43 t50 (bbox t43.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_43_51 : pairOK_exacto t43 t51 = true :=
  pairOK_exacto_of_box t43 t51 (bbox t43.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_43_52 : pairOK_exacto t43 t52 = true :=
  pairOK_exacto_of_box t43 t52 (bbox t43.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_43_53 : pairOK_exacto t43 t53 = true :=
  pairOK_exacto_of_box t43 t53 (bbox t43.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_43_54 : pairOK_exacto t43 t54 = true :=
  pairOK_exacto_of_box t43 t54 (bbox t43.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_43_55 : pairOK_exacto t43 t55 = true :=
  pairOK_exacto_of_box t43 t55 (bbox t43.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_43_56 : pairOK_exacto t43 t56 = true :=
  pairOK_exacto_of_box t43 t56 (bbox t43.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_43_57 : pairOK_exacto t43 t57 = true :=
  pairOK_exacto_of_box t43 t57 (bbox t43.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_43_58 : pairOK_exacto t43 t58 = true :=
  pairOK_exacto_of_box t43 t58 (bbox t43.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_43_59 : pairOK_exacto t43 t59 = true :=
  pairOK_exacto_of_box t43 t59 (bbox t43.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_43_60 : pairOK_exacto t43 t60 = true :=
  pairOK_exacto_of_box t43 t60 (bbox t43.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_43_61 : pairOK_exacto t43 t61 = true :=
  pairOK_exacto_of_box t43 t61 (bbox t43.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_43_62 : pairOK_exacto t43 t62 = true :=
  pairOK_exacto_of_box t43 t62 (bbox t43.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_43_63 : pairOK_exacto t43 t63 = true :=
  pairOK_exacto_of_box t43 t63 (bbox t43.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_43_64 : pairOK_exacto t43 t64 = true :=
  pairOK_exacto_of_box t43 t64 (bbox t43.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_43_65 : pairOK_exacto t43 t65 = true :=
  pairOK_exacto_of_box t43 t65 (bbox t43.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_43_66 : pairOK_exacto t43 t66 = true :=
  pairOK_exacto_of_box t43 t66 (bbox t43.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_43_67 : pairOK_exacto t43 t67 = true :=
  pairOK_exacto_of_box t43 t67 (bbox t43.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_43_68 : pairOK_exacto t43 t68 = true :=
  pairOK_exacto_of_box t43 t68 (bbox t43.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_43_69 : pairOK_exacto t43 t69 = true :=
  pairOK_exacto_of_box t43 t69 (bbox t43.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_43_70 : pairOK_exacto t43 t70 = true :=
  pairOK_exacto_of_box t43 t70 (bbox t43.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_43_71 : pairOK_exacto t43 t71 = true :=
  pairOK_exacto_of_box t43 t71 (bbox t43.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_43_72 : pairOK_exacto t43 t72 = true :=
  pairOK_exacto_of_box t43 t72 (bbox t43.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_43_73 : pairOK_exacto t43 t73 = true :=
  pairOK_exacto_of_box t43 t73 (bbox t43.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_43_74 : pairOK_exacto t43 t74 = true :=
  pairOK_exacto_of_box t43 t74 (bbox t43.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_43_75 : pairOK_exacto t43 t75 = true :=
  pairOK_exacto_of_box t43 t75 (bbox t43.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_43_76 : pairOK_exacto t43 t76 = true :=
  pairOK_exacto_of_box t43 t76 (bbox t43.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_44_0 : pairOK_exacto t44 t0 = true :=
  pairOK_exacto_of_box t44 t0 (bbox t44.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_44_1 : pairOK_exacto t44 t1 = true :=
  pairOK_exacto_of_box t44 t1 (bbox t44.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_44_2 : pairOK_exacto t44 t2 = true :=
  pairOK_exacto_of_box t44 t2 (bbox t44.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_44_3 : pairOK_exacto t44 t3 = true :=
  pairOK_exacto_of_box t44 t3 (bbox t44.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_44_4 : pairOK_exacto t44 t4 = true :=
  pairOK_exacto_of_box t44 t4 (bbox t44.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_44_5 : pairOK_exacto t44 t5 = true :=
  pairOK_exacto_of_box t44 t5 (bbox t44.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_44_6 : pairOK_exacto t44 t6 = true :=
  pairOK_exacto_of_box t44 t6 (bbox t44.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_44_7 : pairOK_exacto t44 t7 = true :=
  pairOK_exacto_of_box t44 t7 (bbox t44.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_44_8 : pairOK_exacto t44 t8 = true :=
  pairOK_exacto_of_box t44 t8 (bbox t44.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_44_9 : pairOK_exacto t44 t9 = true :=
  pairOK_exacto_of_box t44 t9 (bbox t44.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_44_10 : pairOK_exacto t44 t10 = true :=
  pairOK_exacto_of_box t44 t10 (bbox t44.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_44_11 : pairOK_exacto t44 t11 = true :=
  pairOK_exacto_of_box t44 t11 (bbox t44.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_44_12 : pairOK_exacto t44 t12 = true :=
  pairOK_exacto_of_box t44 t12 (bbox t44.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_44_13 : pairOK_exacto t44 t13 = true :=
  pairOK_exacto_of_box t44 t13 (bbox t44.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_44_14 : pairOK_exacto t44 t14 = true :=
  pairOK_exacto_of_box t44 t14 (bbox t44.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_44_15 : pairOK_exacto t44 t15 = true :=
  pairOK_exacto_of_box t44 t15 (bbox t44.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_44_16 : pairOK_exacto t44 t16 = true :=
  pairOK_exacto_of_box t44 t16 (bbox t44.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_44_17 : pairOK_exacto t44 t17 = true :=
  pairOK_exacto_of_box t44 t17 (bbox t44.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_44_18 : pairOK_exacto t44 t18 = true :=
  pairOK_exacto_of_box t44 t18 (bbox t44.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_44_19 : pairOK_exacto t44 t19 = true :=
  pairOK_exacto_of_box t44 t19 (bbox t44.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_44_20 : pairOK_exacto t44 t20 = true :=
  pairOK_exacto_of_box t44 t20 (bbox t44.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_44_21 : pairOK_exacto t44 t21 = true :=
  pairOK_exacto_of_box t44 t21 (bbox t44.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_44_22 : pairOK_exacto t44 t22 = true :=
  pairOK_exacto_of_box t44 t22 (bbox t44.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_44_23 : pairOK_exacto t44 t23 = true :=
  pairOK_exacto_of_box t44 t23 (bbox t44.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_44_24 : pairOK_exacto t44 t24 = true :=
  pairOK_exacto_of_box t44 t24 (bbox t44.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_44_25 : pairOK_exacto t44 t25 = true :=
  pairOK_exacto_of_box t44 t25 (bbox t44.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_44_26 : pairOK_exacto t44 t26 = true :=
  pairOK_exacto_of_box t44 t26 (bbox t44.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_44_27 : pairOK_exacto t44 t27 = true :=
  pairOK_exacto_of_box t44 t27 (bbox t44.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_44_28 : pairOK_exacto t44 t28 = true :=
  pairOK_exacto_of_box t44 t28 (bbox t44.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_44_29 : pairOK_exacto t44 t29 = true :=
  pairOK_exacto_of_box t44 t29 (bbox t44.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_44_30 : pairOK_exacto t44 t30 = true :=
  pairOK_exacto_of_box t44 t30 (bbox t44.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_44_31 : pairOK_exacto t44 t31 = true :=
  pairOK_exacto_of_box t44 t31 (bbox t44.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_44_32 : pairOK_exacto t44 t32 = true :=
  pairOK_exacto_of_box t44 t32 (bbox t44.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_44_33 : pairOK_exacto t44 t33 = true :=
  pairOK_exacto_of_box t44 t33 (bbox t44.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_44_34 : pairOK_exacto t44 t34 = true :=
  pairOK_exacto_of_box t44 t34 (bbox t44.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_44_35 : pairOK_exacto t44 t35 = true :=
  pairOK_exacto_of_box t44 t35 (bbox t44.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_44_36 : pairOK_exacto t44 t36 = true :=
  pairOK_exacto_of_box t44 t36 (bbox t44.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_44_37 : pairOK_exacto t44 t37 = true :=
  pairOK_exacto_of_box t44 t37 (bbox t44.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_44_38 : pairOK_exacto t44 t38 = true :=
  pairOK_exacto_of_box t44 t38 (bbox t44.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_44_39 : pairOK_exacto t44 t39 = true :=
  pairOK_exacto_of_box t44 t39 (bbox t44.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_44_40 : pairOK_exacto t44 t40 = true :=
  pairOK_exacto_of_box t44 t40 (bbox t44.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_44_41 : pairOK_exacto t44 t41 = true :=
  pairOK_exacto_of_box t44 t41 (bbox t44.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_44_42 : pairOK_exacto t44 t42 = true :=
  pairOK_exacto_of_edges t44 t42 (bbox t44.verts) (bbox t42.verts) rfl rfl (by
    rw [pairOK_comm, par_42_44]
    simp [colf_44_42])
theorem exacto_44_43 : pairOK_exacto t44 t43 = true :=
  pairOK_exacto_of_edges t44 t43 (bbox t44.verts) (bbox t43.verts) rfl rfl (by
    rw [pairOK_comm, par_43_44]
    simp [colf_44_43])
theorem exacto_44_45 : pairOK_exacto t44 t45 = true :=
  pairOK_exacto_of_edges t44 t45 (bbox t44.verts) (bbox t45.verts) rfl rfl (by
    rw [par_44_45]
    simp [colf_44_45])
theorem exacto_44_46 : pairOK_exacto t44 t46 = true :=
  pairOK_exacto_of_edges t44 t46 (bbox t44.verts) (bbox t46.verts) rfl rfl (by
    rw [par_44_46]
    simp [colf_44_46])
theorem exacto_44_47 : pairOK_exacto t44 t47 = true :=
  pairOK_exacto_of_edges t44 t47 (bbox t44.verts) (bbox t47.verts) rfl rfl (by
    rw [par_44_47]
    simp [colf_44_47])
theorem exacto_44_48 : pairOK_exacto t44 t48 = true :=
  pairOK_exacto_of_box t44 t48 (bbox t44.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_44_49 : pairOK_exacto t44 t49 = true :=
  pairOK_exacto_of_box t44 t49 (bbox t44.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_44_50 : pairOK_exacto t44 t50 = true :=
  pairOK_exacto_of_box t44 t50 (bbox t44.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_44_51 : pairOK_exacto t44 t51 = true :=
  pairOK_exacto_of_box t44 t51 (bbox t44.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_44_52 : pairOK_exacto t44 t52 = true :=
  pairOK_exacto_of_box t44 t52 (bbox t44.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_44_53 : pairOK_exacto t44 t53 = true :=
  pairOK_exacto_of_box t44 t53 (bbox t44.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_44_54 : pairOK_exacto t44 t54 = true :=
  pairOK_exacto_of_box t44 t54 (bbox t44.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_44_55 : pairOK_exacto t44 t55 = true :=
  pairOK_exacto_of_box t44 t55 (bbox t44.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_44_56 : pairOK_exacto t44 t56 = true :=
  pairOK_exacto_of_box t44 t56 (bbox t44.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_44_57 : pairOK_exacto t44 t57 = true :=
  pairOK_exacto_of_box t44 t57 (bbox t44.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_44_58 : pairOK_exacto t44 t58 = true :=
  pairOK_exacto_of_box t44 t58 (bbox t44.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_44_59 : pairOK_exacto t44 t59 = true :=
  pairOK_exacto_of_box t44 t59 (bbox t44.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_44_60 : pairOK_exacto t44 t60 = true :=
  pairOK_exacto_of_box t44 t60 (bbox t44.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_44_61 : pairOK_exacto t44 t61 = true :=
  pairOK_exacto_of_box t44 t61 (bbox t44.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_44_62 : pairOK_exacto t44 t62 = true :=
  pairOK_exacto_of_box t44 t62 (bbox t44.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_44_63 : pairOK_exacto t44 t63 = true :=
  pairOK_exacto_of_box t44 t63 (bbox t44.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_44_64 : pairOK_exacto t44 t64 = true :=
  pairOK_exacto_of_box t44 t64 (bbox t44.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_44_65 : pairOK_exacto t44 t65 = true :=
  pairOK_exacto_of_box t44 t65 (bbox t44.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_44_66 : pairOK_exacto t44 t66 = true :=
  pairOK_exacto_of_box t44 t66 (bbox t44.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_44_67 : pairOK_exacto t44 t67 = true :=
  pairOK_exacto_of_box t44 t67 (bbox t44.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_44_68 : pairOK_exacto t44 t68 = true :=
  pairOK_exacto_of_box t44 t68 (bbox t44.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_44_69 : pairOK_exacto t44 t69 = true :=
  pairOK_exacto_of_box t44 t69 (bbox t44.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_44_70 : pairOK_exacto t44 t70 = true :=
  pairOK_exacto_of_box t44 t70 (bbox t44.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_44_71 : pairOK_exacto t44 t71 = true :=
  pairOK_exacto_of_box t44 t71 (bbox t44.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_44_72 : pairOK_exacto t44 t72 = true :=
  pairOK_exacto_of_box t44 t72 (bbox t44.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_44_73 : pairOK_exacto t44 t73 = true :=
  pairOK_exacto_of_edges t44 t73 (bbox t44.verts) (bbox t73.verts) rfl rfl (by
    rw [par_44_73]
    simp [colf_44_73])
theorem exacto_44_74 : pairOK_exacto t44 t74 = true :=
  pairOK_exacto_of_box t44 t74 (bbox t44.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_44_75 : pairOK_exacto t44 t75 = true :=
  pairOK_exacto_of_box t44 t75 (bbox t44.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_44_76 : pairOK_exacto t44 t76 = true :=
  pairOK_exacto_of_box t44 t76 (bbox t44.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_45_0 : pairOK_exacto t45 t0 = true :=
  pairOK_exacto_of_box t45 t0 (bbox t45.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_45_1 : pairOK_exacto t45 t1 = true :=
  pairOK_exacto_of_box t45 t1 (bbox t45.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_45_2 : pairOK_exacto t45 t2 = true :=
  pairOK_exacto_of_edges t45 t2 (bbox t45.verts) (bbox t2.verts) rfl rfl (by
    rw [pairOK_comm, par_2_45]
    simp [colf_45_2])
theorem exacto_45_3 : pairOK_exacto t45 t3 = true :=
  pairOK_exacto_of_box t45 t3 (bbox t45.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_45_4 : pairOK_exacto t45 t4 = true :=
  pairOK_exacto_of_box t45 t4 (bbox t45.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_45_5 : pairOK_exacto t45 t5 = true :=
  pairOK_exacto_of_box t45 t5 (bbox t45.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_45_6 : pairOK_exacto t45 t6 = true :=
  pairOK_exacto_of_box t45 t6 (bbox t45.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_45_7 : pairOK_exacto t45 t7 = true :=
  pairOK_exacto_of_box t45 t7 (bbox t45.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_45_8 : pairOK_exacto t45 t8 = true :=
  pairOK_exacto_of_box t45 t8 (bbox t45.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_45_9 : pairOK_exacto t45 t9 = true :=
  pairOK_exacto_of_box t45 t9 (bbox t45.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_45_10 : pairOK_exacto t45 t10 = true :=
  pairOK_exacto_of_box t45 t10 (bbox t45.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_45_11 : pairOK_exacto t45 t11 = true :=
  pairOK_exacto_of_box t45 t11 (bbox t45.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_45_12 : pairOK_exacto t45 t12 = true :=
  pairOK_exacto_of_box t45 t12 (bbox t45.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_45_13 : pairOK_exacto t45 t13 = true :=
  pairOK_exacto_of_box t45 t13 (bbox t45.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_45_14 : pairOK_exacto t45 t14 = true :=
  pairOK_exacto_of_box t45 t14 (bbox t45.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_45_15 : pairOK_exacto t45 t15 = true :=
  pairOK_exacto_of_box t45 t15 (bbox t45.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_45_16 : pairOK_exacto t45 t16 = true :=
  pairOK_exacto_of_box t45 t16 (bbox t45.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_45_17 : pairOK_exacto t45 t17 = true :=
  pairOK_exacto_of_box t45 t17 (bbox t45.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_45_18 : pairOK_exacto t45 t18 = true :=
  pairOK_exacto_of_box t45 t18 (bbox t45.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_45_19 : pairOK_exacto t45 t19 = true :=
  pairOK_exacto_of_box t45 t19 (bbox t45.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_45_20 : pairOK_exacto t45 t20 = true :=
  pairOK_exacto_of_box t45 t20 (bbox t45.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_45_21 : pairOK_exacto t45 t21 = true :=
  pairOK_exacto_of_box t45 t21 (bbox t45.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_45_22 : pairOK_exacto t45 t22 = true :=
  pairOK_exacto_of_box t45 t22 (bbox t45.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_45_23 : pairOK_exacto t45 t23 = true :=
  pairOK_exacto_of_box t45 t23 (bbox t45.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_45_24 : pairOK_exacto t45 t24 = true :=
  pairOK_exacto_of_box t45 t24 (bbox t45.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_45_25 : pairOK_exacto t45 t25 = true :=
  pairOK_exacto_of_box t45 t25 (bbox t45.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_45_26 : pairOK_exacto t45 t26 = true :=
  pairOK_exacto_of_box t45 t26 (bbox t45.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_45_27 : pairOK_exacto t45 t27 = true :=
  pairOK_exacto_of_box t45 t27 (bbox t45.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_45_28 : pairOK_exacto t45 t28 = true :=
  pairOK_exacto_of_box t45 t28 (bbox t45.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_45_29 : pairOK_exacto t45 t29 = true :=
  pairOK_exacto_of_box t45 t29 (bbox t45.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_45_30 : pairOK_exacto t45 t30 = true :=
  pairOK_exacto_of_box t45 t30 (bbox t45.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_45_31 : pairOK_exacto t45 t31 = true :=
  pairOK_exacto_of_box t45 t31 (bbox t45.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_45_32 : pairOK_exacto t45 t32 = true :=
  pairOK_exacto_of_box t45 t32 (bbox t45.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_45_33 : pairOK_exacto t45 t33 = true :=
  pairOK_exacto_of_box t45 t33 (bbox t45.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_45_34 : pairOK_exacto t45 t34 = true :=
  pairOK_exacto_of_box t45 t34 (bbox t45.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_45_35 : pairOK_exacto t45 t35 = true :=
  pairOK_exacto_of_box t45 t35 (bbox t45.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_45_36 : pairOK_exacto t45 t36 = true :=
  pairOK_exacto_of_box t45 t36 (bbox t45.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_45_37 : pairOK_exacto t45 t37 = true :=
  pairOK_exacto_of_box t45 t37 (bbox t45.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_45_38 : pairOK_exacto t45 t38 = true :=
  pairOK_exacto_of_box t45 t38 (bbox t45.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_45_39 : pairOK_exacto t45 t39 = true :=
  pairOK_exacto_of_box t45 t39 (bbox t45.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_45_40 : pairOK_exacto t45 t40 = true :=
  pairOK_exacto_of_box t45 t40 (bbox t45.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_45_41 : pairOK_exacto t45 t41 = true :=
  pairOK_exacto_of_box t45 t41 (bbox t45.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_45_42 : pairOK_exacto t45 t42 = true :=
  pairOK_exacto_of_box t45 t42 (bbox t45.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_45_43 : pairOK_exacto t45 t43 = true :=
  pairOK_exacto_of_box t45 t43 (bbox t45.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_45_44 : pairOK_exacto t45 t44 = true :=
  pairOK_exacto_of_edges t45 t44 (bbox t45.verts) (bbox t44.verts) rfl rfl (by
    rw [pairOK_comm, par_44_45]
    simp [colf_45_44])
theorem exacto_45_46 : pairOK_exacto t45 t46 = true :=
  pairOK_exacto_of_edges t45 t46 (bbox t45.verts) (bbox t46.verts) rfl rfl (by
    rw [par_45_46]
    simp [colf_45_46])
theorem exacto_45_47 : pairOK_exacto t45 t47 = true :=
  pairOK_exacto_of_edges t45 t47 (bbox t45.verts) (bbox t47.verts) rfl rfl (by
    rw [par_45_47]
    simp [colf_45_47])
theorem exacto_45_48 : pairOK_exacto t45 t48 = true :=
  pairOK_exacto_of_box t45 t48 (bbox t45.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_45_49 : pairOK_exacto t45 t49 = true :=
  pairOK_exacto_of_box t45 t49 (bbox t45.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_45_50 : pairOK_exacto t45 t50 = true :=
  pairOK_exacto_of_box t45 t50 (bbox t45.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_45_51 : pairOK_exacto t45 t51 = true :=
  pairOK_exacto_of_box t45 t51 (bbox t45.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_45_52 : pairOK_exacto t45 t52 = true :=
  pairOK_exacto_of_box t45 t52 (bbox t45.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_45_53 : pairOK_exacto t45 t53 = true :=
  pairOK_exacto_of_box t45 t53 (bbox t45.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_45_54 : pairOK_exacto t45 t54 = true :=
  pairOK_exacto_of_box t45 t54 (bbox t45.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_45_55 : pairOK_exacto t45 t55 = true :=
  pairOK_exacto_of_box t45 t55 (bbox t45.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_45_56 : pairOK_exacto t45 t56 = true :=
  pairOK_exacto_of_box t45 t56 (bbox t45.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_45_57 : pairOK_exacto t45 t57 = true :=
  pairOK_exacto_of_box t45 t57 (bbox t45.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_45_58 : pairOK_exacto t45 t58 = true :=
  pairOK_exacto_of_box t45 t58 (bbox t45.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_45_59 : pairOK_exacto t45 t59 = true :=
  pairOK_exacto_of_box t45 t59 (bbox t45.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_45_60 : pairOK_exacto t45 t60 = true :=
  pairOK_exacto_of_box t45 t60 (bbox t45.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_45_61 : pairOK_exacto t45 t61 = true :=
  pairOK_exacto_of_box t45 t61 (bbox t45.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_45_62 : pairOK_exacto t45 t62 = true :=
  pairOK_exacto_of_box t45 t62 (bbox t45.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_45_63 : pairOK_exacto t45 t63 = true :=
  pairOK_exacto_of_box t45 t63 (bbox t45.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_45_64 : pairOK_exacto t45 t64 = true :=
  pairOK_exacto_of_box t45 t64 (bbox t45.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_45_65 : pairOK_exacto t45 t65 = true :=
  pairOK_exacto_of_box t45 t65 (bbox t45.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_45_66 : pairOK_exacto t45 t66 = true :=
  pairOK_exacto_of_box t45 t66 (bbox t45.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_45_67 : pairOK_exacto t45 t67 = true :=
  pairOK_exacto_of_box t45 t67 (bbox t45.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_45_68 : pairOK_exacto t45 t68 = true :=
  pairOK_exacto_of_box t45 t68 (bbox t45.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_45_69 : pairOK_exacto t45 t69 = true :=
  pairOK_exacto_of_box t45 t69 (bbox t45.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_45_70 : pairOK_exacto t45 t70 = true :=
  pairOK_exacto_of_box t45 t70 (bbox t45.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_45_71 : pairOK_exacto t45 t71 = true :=
  pairOK_exacto_of_box t45 t71 (bbox t45.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_45_72 : pairOK_exacto t45 t72 = true :=
  pairOK_exacto_of_edges t45 t72 (bbox t45.verts) (bbox t72.verts) rfl rfl (by
    rw [par_45_72]
    simp [colf_45_72])
theorem exacto_45_73 : pairOK_exacto t45 t73 = true :=
  pairOK_exacto_of_edges t45 t73 (bbox t45.verts) (bbox t73.verts) rfl rfl (by
    rw [par_45_73]
    simp [colf_45_73])
theorem exacto_45_74 : pairOK_exacto t45 t74 = true :=
  pairOK_exacto_of_edges t45 t74 (bbox t45.verts) (bbox t74.verts) rfl rfl (by
    rw [par_45_74]
    simp [colf_45_74])
theorem exacto_45_75 : pairOK_exacto t45 t75 = true :=
  pairOK_exacto_of_box t45 t75 (bbox t45.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_45_76 : pairOK_exacto t45 t76 = true :=
  pairOK_exacto_of_box t45 t76 (bbox t45.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_46_0 : pairOK_exacto t46 t0 = true :=
  pairOK_exacto_of_box t46 t0 (bbox t46.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_46_1 : pairOK_exacto t46 t1 = true :=
  pairOK_exacto_of_box t46 t1 (bbox t46.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_46_2 : pairOK_exacto t46 t2 = true :=
  pairOK_exacto_of_box t46 t2 (bbox t46.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_46_3 : pairOK_exacto t46 t3 = true :=
  pairOK_exacto_of_box t46 t3 (bbox t46.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_46_4 : pairOK_exacto t46 t4 = true :=
  pairOK_exacto_of_box t46 t4 (bbox t46.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_46_5 : pairOK_exacto t46 t5 = true :=
  pairOK_exacto_of_box t46 t5 (bbox t46.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_46_6 : pairOK_exacto t46 t6 = true :=
  pairOK_exacto_of_box t46 t6 (bbox t46.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_46_7 : pairOK_exacto t46 t7 = true :=
  pairOK_exacto_of_box t46 t7 (bbox t46.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_46_8 : pairOK_exacto t46 t8 = true :=
  pairOK_exacto_of_box t46 t8 (bbox t46.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_46_9 : pairOK_exacto t46 t9 = true :=
  pairOK_exacto_of_box t46 t9 (bbox t46.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_46_10 : pairOK_exacto t46 t10 = true :=
  pairOK_exacto_of_box t46 t10 (bbox t46.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_46_11 : pairOK_exacto t46 t11 = true :=
  pairOK_exacto_of_box t46 t11 (bbox t46.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_46_12 : pairOK_exacto t46 t12 = true :=
  pairOK_exacto_of_box t46 t12 (bbox t46.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_46_13 : pairOK_exacto t46 t13 = true :=
  pairOK_exacto_of_box t46 t13 (bbox t46.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_46_14 : pairOK_exacto t46 t14 = true :=
  pairOK_exacto_of_box t46 t14 (bbox t46.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_46_15 : pairOK_exacto t46 t15 = true :=
  pairOK_exacto_of_box t46 t15 (bbox t46.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_46_16 : pairOK_exacto t46 t16 = true :=
  pairOK_exacto_of_box t46 t16 (bbox t46.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_46_17 : pairOK_exacto t46 t17 = true :=
  pairOK_exacto_of_box t46 t17 (bbox t46.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_46_18 : pairOK_exacto t46 t18 = true :=
  pairOK_exacto_of_box t46 t18 (bbox t46.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_46_19 : pairOK_exacto t46 t19 = true :=
  pairOK_exacto_of_box t46 t19 (bbox t46.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_46_20 : pairOK_exacto t46 t20 = true :=
  pairOK_exacto_of_box t46 t20 (bbox t46.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_46_21 : pairOK_exacto t46 t21 = true :=
  pairOK_exacto_of_box t46 t21 (bbox t46.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_46_22 : pairOK_exacto t46 t22 = true :=
  pairOK_exacto_of_box t46 t22 (bbox t46.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_46_23 : pairOK_exacto t46 t23 = true :=
  pairOK_exacto_of_box t46 t23 (bbox t46.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_46_24 : pairOK_exacto t46 t24 = true :=
  pairOK_exacto_of_box t46 t24 (bbox t46.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_46_25 : pairOK_exacto t46 t25 = true :=
  pairOK_exacto_of_box t46 t25 (bbox t46.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_46_26 : pairOK_exacto t46 t26 = true :=
  pairOK_exacto_of_edges t46 t26 (bbox t46.verts) (bbox t26.verts) rfl rfl (by
    rw [pairOK_comm, par_26_46]
    simp [colf_46_26])
theorem exacto_46_27 : pairOK_exacto t46 t27 = true :=
  pairOK_exacto_of_box t46 t27 (bbox t46.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_46_28 : pairOK_exacto t46 t28 = true :=
  pairOK_exacto_of_box t46 t28 (bbox t46.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_46_29 : pairOK_exacto t46 t29 = true :=
  pairOK_exacto_of_edges t46 t29 (bbox t46.verts) (bbox t29.verts) rfl rfl (by
    rw [pairOK_comm, par_29_46]
    simp [colf_46_29])
theorem exacto_46_30 : pairOK_exacto t46 t30 = true :=
  pairOK_exacto_of_edges t46 t30 (bbox t46.verts) (bbox t30.verts) rfl rfl (by
    rw [pairOK_comm, par_30_46]
    simp [colf_46_30])
theorem exacto_46_31 : pairOK_exacto t46 t31 = true :=
  pairOK_exacto_of_box t46 t31 (bbox t46.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_46_32 : pairOK_exacto t46 t32 = true :=
  pairOK_exacto_of_box t46 t32 (bbox t46.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_46_33 : pairOK_exacto t46 t33 = true :=
  pairOK_exacto_of_box t46 t33 (bbox t46.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_46_34 : pairOK_exacto t46 t34 = true :=
  pairOK_exacto_of_edges t46 t34 (bbox t46.verts) (bbox t34.verts) rfl rfl (by
    rw [pairOK_comm, par_34_46]
    simp [colf_46_34])
theorem exacto_46_35 : pairOK_exacto t46 t35 = true :=
  pairOK_exacto_of_box t46 t35 (bbox t46.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_46_36 : pairOK_exacto t46 t36 = true :=
  pairOK_exacto_of_box t46 t36 (bbox t46.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_46_37 : pairOK_exacto t46 t37 = true :=
  pairOK_exacto_of_box t46 t37 (bbox t46.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_46_38 : pairOK_exacto t46 t38 = true :=
  pairOK_exacto_of_box t46 t38 (bbox t46.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_46_39 : pairOK_exacto t46 t39 = true :=
  pairOK_exacto_of_box t46 t39 (bbox t46.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_46_40 : pairOK_exacto t46 t40 = true :=
  pairOK_exacto_of_box t46 t40 (bbox t46.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_46_41 : pairOK_exacto t46 t41 = true :=
  pairOK_exacto_of_box t46 t41 (bbox t46.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_46_42 : pairOK_exacto t46 t42 = true :=
  pairOK_exacto_of_box t46 t42 (bbox t46.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_46_43 : pairOK_exacto t46 t43 = true :=
  pairOK_exacto_of_edges t46 t43 (bbox t46.verts) (bbox t43.verts) rfl rfl (by
    rw [pairOK_comm, par_43_46]
    simp [colf_46_43])
theorem exacto_46_44 : pairOK_exacto t46 t44 = true :=
  pairOK_exacto_of_edges t46 t44 (bbox t46.verts) (bbox t44.verts) rfl rfl (by
    rw [pairOK_comm, par_44_46]
    simp [colf_46_44])
theorem exacto_46_45 : pairOK_exacto t46 t45 = true :=
  pairOK_exacto_of_edges t46 t45 (bbox t46.verts) (bbox t45.verts) rfl rfl (by
    rw [pairOK_comm, par_45_46]
    simp [colf_46_45])
theorem exacto_46_47 : pairOK_exacto t46 t47 = true :=
  pairOK_exacto_of_edges t46 t47 (bbox t46.verts) (bbox t47.verts) rfl rfl (by
    rw [par_46_47]
    simp [colf_46_47])
theorem exacto_46_48 : pairOK_exacto t46 t48 = true :=
  pairOK_exacto_of_box t46 t48 (bbox t46.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_46_49 : pairOK_exacto t46 t49 = true :=
  pairOK_exacto_of_box t46 t49 (bbox t46.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_46_50 : pairOK_exacto t46 t50 = true :=
  pairOK_exacto_of_box t46 t50 (bbox t46.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_46_51 : pairOK_exacto t46 t51 = true :=
  pairOK_exacto_of_box t46 t51 (bbox t46.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_46_52 : pairOK_exacto t46 t52 = true :=
  pairOK_exacto_of_box t46 t52 (bbox t46.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_46_53 : pairOK_exacto t46 t53 = true :=
  pairOK_exacto_of_box t46 t53 (bbox t46.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_46_54 : pairOK_exacto t46 t54 = true :=
  pairOK_exacto_of_box t46 t54 (bbox t46.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_46_55 : pairOK_exacto t46 t55 = true :=
  pairOK_exacto_of_box t46 t55 (bbox t46.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_46_56 : pairOK_exacto t46 t56 = true :=
  pairOK_exacto_of_box t46 t56 (bbox t46.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_46_57 : pairOK_exacto t46 t57 = true :=
  pairOK_exacto_of_box t46 t57 (bbox t46.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_46_58 : pairOK_exacto t46 t58 = true :=
  pairOK_exacto_of_box t46 t58 (bbox t46.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_46_59 : pairOK_exacto t46 t59 = true :=
  pairOK_exacto_of_box t46 t59 (bbox t46.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_46_60 : pairOK_exacto t46 t60 = true :=
  pairOK_exacto_of_box t46 t60 (bbox t46.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_46_61 : pairOK_exacto t46 t61 = true :=
  pairOK_exacto_of_box t46 t61 (bbox t46.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_46_62 : pairOK_exacto t46 t62 = true :=
  pairOK_exacto_of_box t46 t62 (bbox t46.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_46_63 : pairOK_exacto t46 t63 = true :=
  pairOK_exacto_of_box t46 t63 (bbox t46.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_46_64 : pairOK_exacto t46 t64 = true :=
  pairOK_exacto_of_box t46 t64 (bbox t46.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_46_65 : pairOK_exacto t46 t65 = true :=
  pairOK_exacto_of_box t46 t65 (bbox t46.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_46_66 : pairOK_exacto t46 t66 = true :=
  pairOK_exacto_of_box t46 t66 (bbox t46.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_46_67 : pairOK_exacto t46 t67 = true :=
  pairOK_exacto_of_box t46 t67 (bbox t46.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_46_68 : pairOK_exacto t46 t68 = true :=
  pairOK_exacto_of_box t46 t68 (bbox t46.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_46_69 : pairOK_exacto t46 t69 = true :=
  pairOK_exacto_of_box t46 t69 (bbox t46.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_46_70 : pairOK_exacto t46 t70 = true :=
  pairOK_exacto_of_box t46 t70 (bbox t46.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_46_71 : pairOK_exacto t46 t71 = true :=
  pairOK_exacto_of_box t46 t71 (bbox t46.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_46_72 : pairOK_exacto t46 t72 = true :=
  pairOK_exacto_of_box t46 t72 (bbox t46.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_46_73 : pairOK_exacto t46 t73 = true :=
  pairOK_exacto_of_edges t46 t73 (bbox t46.verts) (bbox t73.verts) rfl rfl (by
    rw [par_46_73]
    simp [colf_46_73])
theorem exacto_46_74 : pairOK_exacto t46 t74 = true :=
  pairOK_exacto_of_edges t46 t74 (bbox t46.verts) (bbox t74.verts) rfl rfl (by
    rw [par_46_74]
    simp [colf_46_74])
theorem exacto_46_75 : pairOK_exacto t46 t75 = true :=
  pairOK_exacto_of_box t46 t75 (bbox t46.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_46_76 : pairOK_exacto t46 t76 = true :=
  pairOK_exacto_of_box t46 t76 (bbox t46.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_47_0 : pairOK_exacto t47 t0 = true :=
  pairOK_exacto_of_box t47 t0 (bbox t47.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_47_1 : pairOK_exacto t47 t1 = true :=
  pairOK_exacto_of_box t47 t1 (bbox t47.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_47_2 : pairOK_exacto t47 t2 = true :=
  pairOK_exacto_of_edges t47 t2 (bbox t47.verts) (bbox t2.verts) rfl rfl (by
    rw [pairOK_comm, par_2_47]
    simp [colf_47_2])
theorem exacto_47_3 : pairOK_exacto t47 t3 = true :=
  pairOK_exacto_of_box t47 t3 (bbox t47.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_47_4 : pairOK_exacto t47 t4 = true :=
  pairOK_exacto_of_box t47 t4 (bbox t47.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_47_5 : pairOK_exacto t47 t5 = true :=
  pairOK_exacto_of_box t47 t5 (bbox t47.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_47_6 : pairOK_exacto t47 t6 = true :=
  pairOK_exacto_of_box t47 t6 (bbox t47.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_47_7 : pairOK_exacto t47 t7 = true :=
  pairOK_exacto_of_box t47 t7 (bbox t47.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_47_8 : pairOK_exacto t47 t8 = true :=
  pairOK_exacto_of_box t47 t8 (bbox t47.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_47_9 : pairOK_exacto t47 t9 = true :=
  pairOK_exacto_of_box t47 t9 (bbox t47.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_47_10 : pairOK_exacto t47 t10 = true :=
  pairOK_exacto_of_box t47 t10 (bbox t47.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_47_11 : pairOK_exacto t47 t11 = true :=
  pairOK_exacto_of_box t47 t11 (bbox t47.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_47_12 : pairOK_exacto t47 t12 = true :=
  pairOK_exacto_of_box t47 t12 (bbox t47.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_47_13 : pairOK_exacto t47 t13 = true :=
  pairOK_exacto_of_box t47 t13 (bbox t47.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_47_14 : pairOK_exacto t47 t14 = true :=
  pairOK_exacto_of_box t47 t14 (bbox t47.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_47_15 : pairOK_exacto t47 t15 = true :=
  pairOK_exacto_of_box t47 t15 (bbox t47.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_47_16 : pairOK_exacto t47 t16 = true :=
  pairOK_exacto_of_box t47 t16 (bbox t47.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_47_17 : pairOK_exacto t47 t17 = true :=
  pairOK_exacto_of_box t47 t17 (bbox t47.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_47_18 : pairOK_exacto t47 t18 = true :=
  pairOK_exacto_of_box t47 t18 (bbox t47.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_47_19 : pairOK_exacto t47 t19 = true :=
  pairOK_exacto_of_box t47 t19 (bbox t47.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_47_20 : pairOK_exacto t47 t20 = true :=
  pairOK_exacto_of_box t47 t20 (bbox t47.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_47_21 : pairOK_exacto t47 t21 = true :=
  pairOK_exacto_of_box t47 t21 (bbox t47.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_47_22 : pairOK_exacto t47 t22 = true :=
  pairOK_exacto_of_box t47 t22 (bbox t47.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_47_23 : pairOK_exacto t47 t23 = true :=
  pairOK_exacto_of_box t47 t23 (bbox t47.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_47_24 : pairOK_exacto t47 t24 = true :=
  pairOK_exacto_of_box t47 t24 (bbox t47.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_47_25 : pairOK_exacto t47 t25 = true :=
  pairOK_exacto_of_box t47 t25 (bbox t47.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_47_26 : pairOK_exacto t47 t26 = true :=
  pairOK_exacto_of_edges t47 t26 (bbox t47.verts) (bbox t26.verts) rfl rfl (by
    rw [pairOK_comm, par_26_47]
    simp [colf_47_26])
theorem exacto_47_27 : pairOK_exacto t47 t27 = true :=
  pairOK_exacto_of_box t47 t27 (bbox t47.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_47_28 : pairOK_exacto t47 t28 = true :=
  pairOK_exacto_of_box t47 t28 (bbox t47.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_47_29 : pairOK_exacto t47 t29 = true :=
  pairOK_exacto_of_box t47 t29 (bbox t47.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_47_30 : pairOK_exacto t47 t30 = true :=
  pairOK_exacto_of_box t47 t30 (bbox t47.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_47_31 : pairOK_exacto t47 t31 = true :=
  pairOK_exacto_of_box t47 t31 (bbox t47.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_47_32 : pairOK_exacto t47 t32 = true :=
  pairOK_exacto_of_box t47 t32 (bbox t47.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_47_33 : pairOK_exacto t47 t33 = true :=
  pairOK_exacto_of_box t47 t33 (bbox t47.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_47_34 : pairOK_exacto t47 t34 = true :=
  pairOK_exacto_of_box t47 t34 (bbox t47.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_47_35 : pairOK_exacto t47 t35 = true :=
  pairOK_exacto_of_box t47 t35 (bbox t47.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_47_36 : pairOK_exacto t47 t36 = true :=
  pairOK_exacto_of_box t47 t36 (bbox t47.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_47_37 : pairOK_exacto t47 t37 = true :=
  pairOK_exacto_of_box t47 t37 (bbox t47.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_47_38 : pairOK_exacto t47 t38 = true :=
  pairOK_exacto_of_box t47 t38 (bbox t47.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_47_39 : pairOK_exacto t47 t39 = true :=
  pairOK_exacto_of_box t47 t39 (bbox t47.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_47_40 : pairOK_exacto t47 t40 = true :=
  pairOK_exacto_of_box t47 t40 (bbox t47.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_47_41 : pairOK_exacto t47 t41 = true :=
  pairOK_exacto_of_box t47 t41 (bbox t47.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_47_42 : pairOK_exacto t47 t42 = true :=
  pairOK_exacto_of_box t47 t42 (bbox t47.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_47_43 : pairOK_exacto t47 t43 = true :=
  pairOK_exacto_of_edges t47 t43 (bbox t47.verts) (bbox t43.verts) rfl rfl (by
    rw [pairOK_comm, par_43_47]
    simp [colf_47_43])
theorem exacto_47_44 : pairOK_exacto t47 t44 = true :=
  pairOK_exacto_of_edges t47 t44 (bbox t47.verts) (bbox t44.verts) rfl rfl (by
    rw [pairOK_comm, par_44_47]
    simp [colf_47_44])
theorem exacto_47_45 : pairOK_exacto t47 t45 = true :=
  pairOK_exacto_of_edges t47 t45 (bbox t47.verts) (bbox t45.verts) rfl rfl (by
    rw [pairOK_comm, par_45_47]
    simp [colf_47_45])
theorem exacto_47_46 : pairOK_exacto t47 t46 = true :=
  pairOK_exacto_of_edges t47 t46 (bbox t47.verts) (bbox t46.verts) rfl rfl (by
    rw [pairOK_comm, par_46_47]
    simp [colf_47_46])
theorem exacto_47_48 : pairOK_exacto t47 t48 = true :=
  pairOK_exacto_of_box t47 t48 (bbox t47.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_47_49 : pairOK_exacto t47 t49 = true :=
  pairOK_exacto_of_box t47 t49 (bbox t47.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_47_50 : pairOK_exacto t47 t50 = true :=
  pairOK_exacto_of_box t47 t50 (bbox t47.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_47_51 : pairOK_exacto t47 t51 = true :=
  pairOK_exacto_of_box t47 t51 (bbox t47.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_47_52 : pairOK_exacto t47 t52 = true :=
  pairOK_exacto_of_box t47 t52 (bbox t47.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_47_53 : pairOK_exacto t47 t53 = true :=
  pairOK_exacto_of_box t47 t53 (bbox t47.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_47_54 : pairOK_exacto t47 t54 = true :=
  pairOK_exacto_of_box t47 t54 (bbox t47.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_47_55 : pairOK_exacto t47 t55 = true :=
  pairOK_exacto_of_box t47 t55 (bbox t47.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_47_56 : pairOK_exacto t47 t56 = true :=
  pairOK_exacto_of_box t47 t56 (bbox t47.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_47_57 : pairOK_exacto t47 t57 = true :=
  pairOK_exacto_of_box t47 t57 (bbox t47.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_47_58 : pairOK_exacto t47 t58 = true :=
  pairOK_exacto_of_box t47 t58 (bbox t47.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_47_59 : pairOK_exacto t47 t59 = true :=
  pairOK_exacto_of_box t47 t59 (bbox t47.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_47_60 : pairOK_exacto t47 t60 = true :=
  pairOK_exacto_of_box t47 t60 (bbox t47.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_47_61 : pairOK_exacto t47 t61 = true :=
  pairOK_exacto_of_box t47 t61 (bbox t47.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_47_62 : pairOK_exacto t47 t62 = true :=
  pairOK_exacto_of_box t47 t62 (bbox t47.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_47_63 : pairOK_exacto t47 t63 = true :=
  pairOK_exacto_of_box t47 t63 (bbox t47.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_47_64 : pairOK_exacto t47 t64 = true :=
  pairOK_exacto_of_box t47 t64 (bbox t47.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_47_65 : pairOK_exacto t47 t65 = true :=
  pairOK_exacto_of_box t47 t65 (bbox t47.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_47_66 : pairOK_exacto t47 t66 = true :=
  pairOK_exacto_of_box t47 t66 (bbox t47.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_47_67 : pairOK_exacto t47 t67 = true :=
  pairOK_exacto_of_box t47 t67 (bbox t47.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_47_68 : pairOK_exacto t47 t68 = true :=
  pairOK_exacto_of_box t47 t68 (bbox t47.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_47_69 : pairOK_exacto t47 t69 = true :=
  pairOK_exacto_of_box t47 t69 (bbox t47.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_47_70 : pairOK_exacto t47 t70 = true :=
  pairOK_exacto_of_box t47 t70 (bbox t47.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_47_71 : pairOK_exacto t47 t71 = true :=
  pairOK_exacto_of_box t47 t71 (bbox t47.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_47_72 : pairOK_exacto t47 t72 = true :=
  pairOK_exacto_of_edges t47 t72 (bbox t47.verts) (bbox t72.verts) rfl rfl (by
    rw [par_47_72]
    simp [colf_47_72])
theorem exacto_47_73 : pairOK_exacto t47 t73 = true :=
  pairOK_exacto_of_edges t47 t73 (bbox t47.verts) (bbox t73.verts) rfl rfl (by
    rw [par_47_73]
    simp [colf_47_73])
theorem exacto_47_74 : pairOK_exacto t47 t74 = true :=
  pairOK_exacto_of_box t47 t74 (bbox t47.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_47_75 : pairOK_exacto t47 t75 = true :=
  pairOK_exacto_of_box t47 t75 (bbox t47.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_47_76 : pairOK_exacto t47 t76 = true :=
  pairOK_exacto_of_box t47 t76 (bbox t47.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_48_0 : pairOK_exacto t48 t0 = true :=
  pairOK_exacto_of_box t48 t0 (bbox t48.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_48_1 : pairOK_exacto t48 t1 = true :=
  pairOK_exacto_of_box t48 t1 (bbox t48.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_48_2 : pairOK_exacto t48 t2 = true :=
  pairOK_exacto_of_box t48 t2 (bbox t48.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_48_3 : pairOK_exacto t48 t3 = true :=
  pairOK_exacto_of_box t48 t3 (bbox t48.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_48_4 : pairOK_exacto t48 t4 = true :=
  pairOK_exacto_of_box t48 t4 (bbox t48.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_48_5 : pairOK_exacto t48 t5 = true :=
  pairOK_exacto_of_box t48 t5 (bbox t48.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_48_6 : pairOK_exacto t48 t6 = true :=
  pairOK_exacto_of_box t48 t6 (bbox t48.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_48_7 : pairOK_exacto t48 t7 = true :=
  pairOK_exacto_of_box t48 t7 (bbox t48.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_48_8 : pairOK_exacto t48 t8 = true :=
  pairOK_exacto_of_box t48 t8 (bbox t48.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_48_9 : pairOK_exacto t48 t9 = true :=
  pairOK_exacto_of_box t48 t9 (bbox t48.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_48_10 : pairOK_exacto t48 t10 = true :=
  pairOK_exacto_of_box t48 t10 (bbox t48.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_48_11 : pairOK_exacto t48 t11 = true :=
  pairOK_exacto_of_box t48 t11 (bbox t48.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_48_12 : pairOK_exacto t48 t12 = true :=
  pairOK_exacto_of_box t48 t12 (bbox t48.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_48_13 : pairOK_exacto t48 t13 = true :=
  pairOK_exacto_of_box t48 t13 (bbox t48.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_48_14 : pairOK_exacto t48 t14 = true :=
  pairOK_exacto_of_box t48 t14 (bbox t48.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_48_15 : pairOK_exacto t48 t15 = true :=
  pairOK_exacto_of_box t48 t15 (bbox t48.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_48_16 : pairOK_exacto t48 t16 = true :=
  pairOK_exacto_of_box t48 t16 (bbox t48.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_48_17 : pairOK_exacto t48 t17 = true :=
  pairOK_exacto_of_box t48 t17 (bbox t48.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_48_18 : pairOK_exacto t48 t18 = true :=
  pairOK_exacto_of_box t48 t18 (bbox t48.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_48_19 : pairOK_exacto t48 t19 = true :=
  pairOK_exacto_of_box t48 t19 (bbox t48.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_48_20 : pairOK_exacto t48 t20 = true :=
  pairOK_exacto_of_box t48 t20 (bbox t48.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_48_21 : pairOK_exacto t48 t21 = true :=
  pairOK_exacto_of_box t48 t21 (bbox t48.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_48_22 : pairOK_exacto t48 t22 = true :=
  pairOK_exacto_of_edges t48 t22 (bbox t48.verts) (bbox t22.verts) rfl rfl (by
    rw [pairOK_comm, par_22_48]
    simp [colf_48_22])
theorem exacto_48_23 : pairOK_exacto t48 t23 = true :=
  pairOK_exacto_of_box t48 t23 (bbox t48.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_48_24 : pairOK_exacto t48 t24 = true :=
  pairOK_exacto_of_box t48 t24 (bbox t48.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_48_25 : pairOK_exacto t48 t25 = true :=
  pairOK_exacto_of_edges t48 t25 (bbox t48.verts) (bbox t25.verts) rfl rfl (by
    rw [pairOK_comm, par_25_48]
    simp [colf_48_25])
theorem exacto_48_26 : pairOK_exacto t48 t26 = true :=
  pairOK_exacto_of_box t48 t26 (bbox t48.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_48_27 : pairOK_exacto t48 t27 = true :=
  pairOK_exacto_of_box t48 t27 (bbox t48.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_48_28 : pairOK_exacto t48 t28 = true :=
  pairOK_exacto_of_edges t48 t28 (bbox t48.verts) (bbox t28.verts) rfl rfl (by
    rw [pairOK_comm, par_28_48]
    simp [colf_48_28])
theorem exacto_48_29 : pairOK_exacto t48 t29 = true :=
  pairOK_exacto_of_box t48 t29 (bbox t48.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_48_30 : pairOK_exacto t48 t30 = true :=
  pairOK_exacto_of_box t48 t30 (bbox t48.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_48_31 : pairOK_exacto t48 t31 = true :=
  pairOK_exacto_of_box t48 t31 (bbox t48.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_48_32 : pairOK_exacto t48 t32 = true :=
  pairOK_exacto_of_box t48 t32 (bbox t48.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_48_33 : pairOK_exacto t48 t33 = true :=
  pairOK_exacto_of_box t48 t33 (bbox t48.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_48_34 : pairOK_exacto t48 t34 = true :=
  pairOK_exacto_of_box t48 t34 (bbox t48.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_48_35 : pairOK_exacto t48 t35 = true :=
  pairOK_exacto_of_box t48 t35 (bbox t48.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_48_36 : pairOK_exacto t48 t36 = true :=
  pairOK_exacto_of_box t48 t36 (bbox t48.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_48_37 : pairOK_exacto t48 t37 = true :=
  pairOK_exacto_of_box t48 t37 (bbox t48.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_48_38 : pairOK_exacto t48 t38 = true :=
  pairOK_exacto_of_box t48 t38 (bbox t48.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_48_39 : pairOK_exacto t48 t39 = true :=
  pairOK_exacto_of_box t48 t39 (bbox t48.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_48_40 : pairOK_exacto t48 t40 = true :=
  pairOK_exacto_of_box t48 t40 (bbox t48.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_48_41 : pairOK_exacto t48 t41 = true :=
  pairOK_exacto_of_box t48 t41 (bbox t48.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_48_42 : pairOK_exacto t48 t42 = true :=
  pairOK_exacto_of_box t48 t42 (bbox t48.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_48_43 : pairOK_exacto t48 t43 = true :=
  pairOK_exacto_of_box t48 t43 (bbox t48.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_48_44 : pairOK_exacto t48 t44 = true :=
  pairOK_exacto_of_box t48 t44 (bbox t48.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_48_45 : pairOK_exacto t48 t45 = true :=
  pairOK_exacto_of_box t48 t45 (bbox t48.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_48_46 : pairOK_exacto t48 t46 = true :=
  pairOK_exacto_of_box t48 t46 (bbox t48.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_48_47 : pairOK_exacto t48 t47 = true :=
  pairOK_exacto_of_box t48 t47 (bbox t48.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_48_49 : pairOK_exacto t48 t49 = true :=
  pairOK_exacto_of_edges t48 t49 (bbox t48.verts) (bbox t49.verts) rfl rfl (by
    rw [par_48_49]
    simp [colf_48_49])
theorem exacto_48_50 : pairOK_exacto t48 t50 = true :=
  pairOK_exacto_of_box t48 t50 (bbox t48.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_48_51 : pairOK_exacto t48 t51 = true :=
  pairOK_exacto_of_edges t48 t51 (bbox t48.verts) (bbox t51.verts) rfl rfl (by
    rw [par_48_51]
    simp [colf_48_51])
theorem exacto_48_52 : pairOK_exacto t48 t52 = true :=
  pairOK_exacto_of_box t48 t52 (bbox t48.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_48_53 : pairOK_exacto t48 t53 = true :=
  pairOK_exacto_of_edges t48 t53 (bbox t48.verts) (bbox t53.verts) rfl rfl (by
    rw [par_48_53]
    simp [colf_48_53])
theorem exacto_48_54 : pairOK_exacto t48 t54 = true :=
  pairOK_exacto_of_box t48 t54 (bbox t48.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_48_55 : pairOK_exacto t48 t55 = true :=
  pairOK_exacto_of_box t48 t55 (bbox t48.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_48_56 : pairOK_exacto t48 t56 = true :=
  pairOK_exacto_of_box t48 t56 (bbox t48.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_48_57 : pairOK_exacto t48 t57 = true :=
  pairOK_exacto_of_box t48 t57 (bbox t48.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_48_58 : pairOK_exacto t48 t58 = true :=
  pairOK_exacto_of_box t48 t58 (bbox t48.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_48_59 : pairOK_exacto t48 t59 = true :=
  pairOK_exacto_of_box t48 t59 (bbox t48.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_48_60 : pairOK_exacto t48 t60 = true :=
  pairOK_exacto_of_box t48 t60 (bbox t48.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_48_61 : pairOK_exacto t48 t61 = true :=
  pairOK_exacto_of_box t48 t61 (bbox t48.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_48_62 : pairOK_exacto t48 t62 = true :=
  pairOK_exacto_of_box t48 t62 (bbox t48.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_48_63 : pairOK_exacto t48 t63 = true :=
  pairOK_exacto_of_box t48 t63 (bbox t48.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_48_64 : pairOK_exacto t48 t64 = true :=
  pairOK_exacto_of_box t48 t64 (bbox t48.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_48_65 : pairOK_exacto t48 t65 = true :=
  pairOK_exacto_of_box t48 t65 (bbox t48.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_48_66 : pairOK_exacto t48 t66 = true :=
  pairOK_exacto_of_box t48 t66 (bbox t48.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_48_67 : pairOK_exacto t48 t67 = true :=
  pairOK_exacto_of_box t48 t67 (bbox t48.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_48_68 : pairOK_exacto t48 t68 = true :=
  pairOK_exacto_of_box t48 t68 (bbox t48.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_48_69 : pairOK_exacto t48 t69 = true :=
  pairOK_exacto_of_box t48 t69 (bbox t48.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_48_70 : pairOK_exacto t48 t70 = true :=
  pairOK_exacto_of_box t48 t70 (bbox t48.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_48_71 : pairOK_exacto t48 t71 = true :=
  pairOK_exacto_of_box t48 t71 (bbox t48.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_48_72 : pairOK_exacto t48 t72 = true :=
  pairOK_exacto_of_box t48 t72 (bbox t48.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_48_73 : pairOK_exacto t48 t73 = true :=
  pairOK_exacto_of_box t48 t73 (bbox t48.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_48_74 : pairOK_exacto t48 t74 = true :=
  pairOK_exacto_of_box t48 t74 (bbox t48.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_48_75 : pairOK_exacto t48 t75 = true :=
  pairOK_exacto_of_edges t48 t75 (bbox t48.verts) (bbox t75.verts) rfl rfl (by
    rw [par_48_75]
    simp [colf_48_75])
theorem exacto_48_76 : pairOK_exacto t48 t76 = true :=
  pairOK_exacto_of_box t48 t76 (bbox t48.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_49_0 : pairOK_exacto t49 t0 = true :=
  pairOK_exacto_of_box t49 t0 (bbox t49.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_49_1 : pairOK_exacto t49 t1 = true :=
  pairOK_exacto_of_box t49 t1 (bbox t49.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_49_2 : pairOK_exacto t49 t2 = true :=
  pairOK_exacto_of_box t49 t2 (bbox t49.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_49_3 : pairOK_exacto t49 t3 = true :=
  pairOK_exacto_of_box t49 t3 (bbox t49.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_49_4 : pairOK_exacto t49 t4 = true :=
  pairOK_exacto_of_box t49 t4 (bbox t49.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_49_5 : pairOK_exacto t49 t5 = true :=
  pairOK_exacto_of_box t49 t5 (bbox t49.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_49_6 : pairOK_exacto t49 t6 = true :=
  pairOK_exacto_of_box t49 t6 (bbox t49.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_49_7 : pairOK_exacto t49 t7 = true :=
  pairOK_exacto_of_box t49 t7 (bbox t49.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_49_8 : pairOK_exacto t49 t8 = true :=
  pairOK_exacto_of_box t49 t8 (bbox t49.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_49_9 : pairOK_exacto t49 t9 = true :=
  pairOK_exacto_of_box t49 t9 (bbox t49.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_49_10 : pairOK_exacto t49 t10 = true :=
  pairOK_exacto_of_box t49 t10 (bbox t49.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_49_11 : pairOK_exacto t49 t11 = true :=
  pairOK_exacto_of_box t49 t11 (bbox t49.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_49_12 : pairOK_exacto t49 t12 = true :=
  pairOK_exacto_of_box t49 t12 (bbox t49.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_49_13 : pairOK_exacto t49 t13 = true :=
  pairOK_exacto_of_box t49 t13 (bbox t49.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_49_14 : pairOK_exacto t49 t14 = true :=
  pairOK_exacto_of_box t49 t14 (bbox t49.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_49_15 : pairOK_exacto t49 t15 = true :=
  pairOK_exacto_of_box t49 t15 (bbox t49.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_49_16 : pairOK_exacto t49 t16 = true :=
  pairOK_exacto_of_box t49 t16 (bbox t49.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_49_17 : pairOK_exacto t49 t17 = true :=
  pairOK_exacto_of_box t49 t17 (bbox t49.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_49_18 : pairOK_exacto t49 t18 = true :=
  pairOK_exacto_of_box t49 t18 (bbox t49.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_49_19 : pairOK_exacto t49 t19 = true :=
  pairOK_exacto_of_box t49 t19 (bbox t49.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_49_20 : pairOK_exacto t49 t20 = true :=
  pairOK_exacto_of_box t49 t20 (bbox t49.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_49_21 : pairOK_exacto t49 t21 = true :=
  pairOK_exacto_of_box t49 t21 (bbox t49.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_49_22 : pairOK_exacto t49 t22 = true :=
  pairOK_exacto_of_edges t49 t22 (bbox t49.verts) (bbox t22.verts) rfl rfl (by
    rw [pairOK_comm, par_22_49]
    simp [colf_49_22])
theorem exacto_49_23 : pairOK_exacto t49 t23 = true :=
  pairOK_exacto_of_box t49 t23 (bbox t49.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_49_24 : pairOK_exacto t49 t24 = true :=
  pairOK_exacto_of_box t49 t24 (bbox t49.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_49_25 : pairOK_exacto t49 t25 = true :=
  pairOK_exacto_of_edges t49 t25 (bbox t49.verts) (bbox t25.verts) rfl rfl (by
    rw [pairOK_comm, par_25_49]
    simp [colf_49_25])
theorem exacto_49_26 : pairOK_exacto t49 t26 = true :=
  pairOK_exacto_of_box t49 t26 (bbox t49.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_49_27 : pairOK_exacto t49 t27 = true :=
  pairOK_exacto_of_box t49 t27 (bbox t49.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_49_28 : pairOK_exacto t49 t28 = true :=
  pairOK_exacto_of_edges t49 t28 (bbox t49.verts) (bbox t28.verts) rfl rfl (by
    rw [pairOK_comm, par_28_49]
    simp [colf_49_28])
theorem exacto_49_29 : pairOK_exacto t49 t29 = true :=
  pairOK_exacto_of_box t49 t29 (bbox t49.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_49_30 : pairOK_exacto t49 t30 = true :=
  pairOK_exacto_of_box t49 t30 (bbox t49.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_49_31 : pairOK_exacto t49 t31 = true :=
  pairOK_exacto_of_edges t49 t31 (bbox t49.verts) (bbox t31.verts) rfl rfl (by
    rw [pairOK_comm, par_31_49]
    simp [colf_49_31])
theorem exacto_49_32 : pairOK_exacto t49 t32 = true :=
  pairOK_exacto_of_box t49 t32 (bbox t49.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_49_33 : pairOK_exacto t49 t33 = true :=
  pairOK_exacto_of_box t49 t33 (bbox t49.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_49_34 : pairOK_exacto t49 t34 = true :=
  pairOK_exacto_of_box t49 t34 (bbox t49.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_49_35 : pairOK_exacto t49 t35 = true :=
  pairOK_exacto_of_box t49 t35 (bbox t49.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_49_36 : pairOK_exacto t49 t36 = true :=
  pairOK_exacto_of_box t49 t36 (bbox t49.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_49_37 : pairOK_exacto t49 t37 = true :=
  pairOK_exacto_of_box t49 t37 (bbox t49.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_49_38 : pairOK_exacto t49 t38 = true :=
  pairOK_exacto_of_box t49 t38 (bbox t49.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_49_39 : pairOK_exacto t49 t39 = true :=
  pairOK_exacto_of_box t49 t39 (bbox t49.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_49_40 : pairOK_exacto t49 t40 = true :=
  pairOK_exacto_of_box t49 t40 (bbox t49.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_49_41 : pairOK_exacto t49 t41 = true :=
  pairOK_exacto_of_box t49 t41 (bbox t49.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_49_42 : pairOK_exacto t49 t42 = true :=
  pairOK_exacto_of_box t49 t42 (bbox t49.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_49_43 : pairOK_exacto t49 t43 = true :=
  pairOK_exacto_of_box t49 t43 (bbox t49.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_49_44 : pairOK_exacto t49 t44 = true :=
  pairOK_exacto_of_box t49 t44 (bbox t49.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_49_45 : pairOK_exacto t49 t45 = true :=
  pairOK_exacto_of_box t49 t45 (bbox t49.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_49_46 : pairOK_exacto t49 t46 = true :=
  pairOK_exacto_of_box t49 t46 (bbox t49.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_49_47 : pairOK_exacto t49 t47 = true :=
  pairOK_exacto_of_box t49 t47 (bbox t49.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_49_48 : pairOK_exacto t49 t48 = true :=
  pairOK_exacto_of_edges t49 t48 (bbox t49.verts) (bbox t48.verts) rfl rfl (by
    rw [pairOK_comm, par_48_49]
    simp [colf_49_48])
theorem exacto_49_50 : pairOK_exacto t49 t50 = true :=
  pairOK_exacto_of_edges t49 t50 (bbox t49.verts) (bbox t50.verts) rfl rfl (by
    rw [par_49_50]
    simp [colf_49_50])
theorem exacto_49_51 : pairOK_exacto t49 t51 = true :=
  pairOK_exacto_of_edges t49 t51 (bbox t49.verts) (bbox t51.verts) rfl rfl (by
    rw [par_49_51]
    simp [colf_49_51])
theorem exacto_49_52 : pairOK_exacto t49 t52 = true :=
  pairOK_exacto_of_edges t49 t52 (bbox t49.verts) (bbox t52.verts) rfl rfl (by
    rw [par_49_52]
    simp [colf_49_52])
theorem exacto_49_53 : pairOK_exacto t49 t53 = true :=
  pairOK_exacto_of_edges t49 t53 (bbox t49.verts) (bbox t53.verts) rfl rfl (by
    rw [par_49_53]
    simp [colf_49_53])
theorem exacto_49_54 : pairOK_exacto t49 t54 = true :=
  pairOK_exacto_of_box t49 t54 (bbox t49.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_49_55 : pairOK_exacto t49 t55 = true :=
  pairOK_exacto_of_box t49 t55 (bbox t49.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_49_56 : pairOK_exacto t49 t56 = true :=
  pairOK_exacto_of_box t49 t56 (bbox t49.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_49_57 : pairOK_exacto t49 t57 = true :=
  pairOK_exacto_of_box t49 t57 (bbox t49.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_49_58 : pairOK_exacto t49 t58 = true :=
  pairOK_exacto_of_box t49 t58 (bbox t49.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_49_59 : pairOK_exacto t49 t59 = true :=
  pairOK_exacto_of_box t49 t59 (bbox t49.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_49_60 : pairOK_exacto t49 t60 = true :=
  pairOK_exacto_of_box t49 t60 (bbox t49.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_49_61 : pairOK_exacto t49 t61 = true :=
  pairOK_exacto_of_box t49 t61 (bbox t49.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_49_62 : pairOK_exacto t49 t62 = true :=
  pairOK_exacto_of_box t49 t62 (bbox t49.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_49_63 : pairOK_exacto t49 t63 = true :=
  pairOK_exacto_of_box t49 t63 (bbox t49.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_49_64 : pairOK_exacto t49 t64 = true :=
  pairOK_exacto_of_box t49 t64 (bbox t49.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_49_65 : pairOK_exacto t49 t65 = true :=
  pairOK_exacto_of_box t49 t65 (bbox t49.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_49_66 : pairOK_exacto t49 t66 = true :=
  pairOK_exacto_of_box t49 t66 (bbox t49.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_49_67 : pairOK_exacto t49 t67 = true :=
  pairOK_exacto_of_box t49 t67 (bbox t49.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_49_68 : pairOK_exacto t49 t68 = true :=
  pairOK_exacto_of_box t49 t68 (bbox t49.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_49_69 : pairOK_exacto t49 t69 = true :=
  pairOK_exacto_of_box t49 t69 (bbox t49.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_49_70 : pairOK_exacto t49 t70 = true :=
  pairOK_exacto_of_box t49 t70 (bbox t49.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_49_71 : pairOK_exacto t49 t71 = true :=
  pairOK_exacto_of_box t49 t71 (bbox t49.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_49_72 : pairOK_exacto t49 t72 = true :=
  pairOK_exacto_of_box t49 t72 (bbox t49.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_49_73 : pairOK_exacto t49 t73 = true :=
  pairOK_exacto_of_box t49 t73 (bbox t49.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_49_74 : pairOK_exacto t49 t74 = true :=
  pairOK_exacto_of_box t49 t74 (bbox t49.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_49_75 : pairOK_exacto t49 t75 = true :=
  pairOK_exacto_of_box t49 t75 (bbox t49.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_49_76 : pairOK_exacto t49 t76 = true :=
  pairOK_exacto_of_box t49 t76 (bbox t49.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_50_0 : pairOK_exacto t50 t0 = true :=
  pairOK_exacto_of_box t50 t0 (bbox t50.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_50_1 : pairOK_exacto t50 t1 = true :=
  pairOK_exacto_of_box t50 t1 (bbox t50.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_50_2 : pairOK_exacto t50 t2 = true :=
  pairOK_exacto_of_box t50 t2 (bbox t50.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_50_3 : pairOK_exacto t50 t3 = true :=
  pairOK_exacto_of_box t50 t3 (bbox t50.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_50_4 : pairOK_exacto t50 t4 = true :=
  pairOK_exacto_of_box t50 t4 (bbox t50.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_50_5 : pairOK_exacto t50 t5 = true :=
  pairOK_exacto_of_box t50 t5 (bbox t50.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_50_6 : pairOK_exacto t50 t6 = true :=
  pairOK_exacto_of_box t50 t6 (bbox t50.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_50_7 : pairOK_exacto t50 t7 = true :=
  pairOK_exacto_of_box t50 t7 (bbox t50.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_50_8 : pairOK_exacto t50 t8 = true :=
  pairOK_exacto_of_box t50 t8 (bbox t50.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_50_9 : pairOK_exacto t50 t9 = true :=
  pairOK_exacto_of_box t50 t9 (bbox t50.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_50_10 : pairOK_exacto t50 t10 = true :=
  pairOK_exacto_of_box t50 t10 (bbox t50.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_50_11 : pairOK_exacto t50 t11 = true :=
  pairOK_exacto_of_box t50 t11 (bbox t50.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_50_12 : pairOK_exacto t50 t12 = true :=
  pairOK_exacto_of_box t50 t12 (bbox t50.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_50_13 : pairOK_exacto t50 t13 = true :=
  pairOK_exacto_of_box t50 t13 (bbox t50.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_50_14 : pairOK_exacto t50 t14 = true :=
  pairOK_exacto_of_box t50 t14 (bbox t50.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_50_15 : pairOK_exacto t50 t15 = true :=
  pairOK_exacto_of_box t50 t15 (bbox t50.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_50_16 : pairOK_exacto t50 t16 = true :=
  pairOK_exacto_of_box t50 t16 (bbox t50.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_50_17 : pairOK_exacto t50 t17 = true :=
  pairOK_exacto_of_box t50 t17 (bbox t50.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_50_18 : pairOK_exacto t50 t18 = true :=
  pairOK_exacto_of_box t50 t18 (bbox t50.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_50_19 : pairOK_exacto t50 t19 = true :=
  pairOK_exacto_of_box t50 t19 (bbox t50.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_50_20 : pairOK_exacto t50 t20 = true :=
  pairOK_exacto_of_box t50 t20 (bbox t50.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_50_21 : pairOK_exacto t50 t21 = true :=
  pairOK_exacto_of_box t50 t21 (bbox t50.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_50_22 : pairOK_exacto t50 t22 = true :=
  pairOK_exacto_of_box t50 t22 (bbox t50.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_50_23 : pairOK_exacto t50 t23 = true :=
  pairOK_exacto_of_box t50 t23 (bbox t50.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_50_24 : pairOK_exacto t50 t24 = true :=
  pairOK_exacto_of_box t50 t24 (bbox t50.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_50_25 : pairOK_exacto t50 t25 = true :=
  pairOK_exacto_of_box t50 t25 (bbox t50.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_50_26 : pairOK_exacto t50 t26 = true :=
  pairOK_exacto_of_box t50 t26 (bbox t50.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_50_27 : pairOK_exacto t50 t27 = true :=
  pairOK_exacto_of_box t50 t27 (bbox t50.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_50_28 : pairOK_exacto t50 t28 = true :=
  pairOK_exacto_of_box t50 t28 (bbox t50.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_50_29 : pairOK_exacto t50 t29 = true :=
  pairOK_exacto_of_box t50 t29 (bbox t50.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_50_30 : pairOK_exacto t50 t30 = true :=
  pairOK_exacto_of_box t50 t30 (bbox t50.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_50_31 : pairOK_exacto t50 t31 = true :=
  pairOK_exacto_of_edges t50 t31 (bbox t50.verts) (bbox t31.verts) rfl rfl (by
    rw [pairOK_comm, par_31_50]
    simp [colf_50_31])
theorem exacto_50_32 : pairOK_exacto t50 t32 = true :=
  pairOK_exacto_of_box t50 t32 (bbox t50.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_50_33 : pairOK_exacto t50 t33 = true :=
  pairOK_exacto_of_box t50 t33 (bbox t50.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_50_34 : pairOK_exacto t50 t34 = true :=
  pairOK_exacto_of_box t50 t34 (bbox t50.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_50_35 : pairOK_exacto t50 t35 = true :=
  pairOK_exacto_of_box t50 t35 (bbox t50.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_50_36 : pairOK_exacto t50 t36 = true :=
  pairOK_exacto_of_box t50 t36 (bbox t50.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_50_37 : pairOK_exacto t50 t37 = true :=
  pairOK_exacto_of_box t50 t37 (bbox t50.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_50_38 : pairOK_exacto t50 t38 = true :=
  pairOK_exacto_of_box t50 t38 (bbox t50.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_50_39 : pairOK_exacto t50 t39 = true :=
  pairOK_exacto_of_box t50 t39 (bbox t50.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_50_40 : pairOK_exacto t50 t40 = true :=
  pairOK_exacto_of_box t50 t40 (bbox t50.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_50_41 : pairOK_exacto t50 t41 = true :=
  pairOK_exacto_of_box t50 t41 (bbox t50.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_50_42 : pairOK_exacto t50 t42 = true :=
  pairOK_exacto_of_box t50 t42 (bbox t50.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_50_43 : pairOK_exacto t50 t43 = true :=
  pairOK_exacto_of_box t50 t43 (bbox t50.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_50_44 : pairOK_exacto t50 t44 = true :=
  pairOK_exacto_of_box t50 t44 (bbox t50.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_50_45 : pairOK_exacto t50 t45 = true :=
  pairOK_exacto_of_box t50 t45 (bbox t50.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_50_46 : pairOK_exacto t50 t46 = true :=
  pairOK_exacto_of_box t50 t46 (bbox t50.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_50_47 : pairOK_exacto t50 t47 = true :=
  pairOK_exacto_of_box t50 t47 (bbox t50.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_50_48 : pairOK_exacto t50 t48 = true :=
  pairOK_exacto_of_box t50 t48 (bbox t50.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_50_49 : pairOK_exacto t50 t49 = true :=
  pairOK_exacto_of_edges t50 t49 (bbox t50.verts) (bbox t49.verts) rfl rfl (by
    rw [pairOK_comm, par_49_50]
    simp [colf_50_49])
theorem exacto_50_51 : pairOK_exacto t50 t51 = true :=
  pairOK_exacto_of_edges t50 t51 (bbox t50.verts) (bbox t51.verts) rfl rfl (by
    rw [par_50_51]
    simp [colf_50_51])
theorem exacto_50_52 : pairOK_exacto t50 t52 = true :=
  pairOK_exacto_of_edges t50 t52 (bbox t50.verts) (bbox t52.verts) rfl rfl (by
    rw [par_50_52]
    simp [colf_50_52])
theorem exacto_50_53 : pairOK_exacto t50 t53 = true :=
  pairOK_exacto_of_edges t50 t53 (bbox t50.verts) (bbox t53.verts) rfl rfl (by
    rw [par_50_53]
    simp [colf_50_53])
theorem exacto_50_54 : pairOK_exacto t50 t54 = true :=
  pairOK_exacto_of_box t50 t54 (bbox t50.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_50_55 : pairOK_exacto t50 t55 = true :=
  pairOK_exacto_of_box t50 t55 (bbox t50.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_50_56 : pairOK_exacto t50 t56 = true :=
  pairOK_exacto_of_box t50 t56 (bbox t50.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_50_57 : pairOK_exacto t50 t57 = true :=
  pairOK_exacto_of_box t50 t57 (bbox t50.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_50_58 : pairOK_exacto t50 t58 = true :=
  pairOK_exacto_of_box t50 t58 (bbox t50.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_50_59 : pairOK_exacto t50 t59 = true :=
  pairOK_exacto_of_box t50 t59 (bbox t50.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_50_60 : pairOK_exacto t50 t60 = true :=
  pairOK_exacto_of_box t50 t60 (bbox t50.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_50_61 : pairOK_exacto t50 t61 = true :=
  pairOK_exacto_of_box t50 t61 (bbox t50.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_50_62 : pairOK_exacto t50 t62 = true :=
  pairOK_exacto_of_box t50 t62 (bbox t50.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_50_63 : pairOK_exacto t50 t63 = true :=
  pairOK_exacto_of_box t50 t63 (bbox t50.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_50_64 : pairOK_exacto t50 t64 = true :=
  pairOK_exacto_of_box t50 t64 (bbox t50.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_50_65 : pairOK_exacto t50 t65 = true :=
  pairOK_exacto_of_box t50 t65 (bbox t50.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_50_66 : pairOK_exacto t50 t66 = true :=
  pairOK_exacto_of_box t50 t66 (bbox t50.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_50_67 : pairOK_exacto t50 t67 = true :=
  pairOK_exacto_of_box t50 t67 (bbox t50.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_50_68 : pairOK_exacto t50 t68 = true :=
  pairOK_exacto_of_box t50 t68 (bbox t50.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_50_69 : pairOK_exacto t50 t69 = true :=
  pairOK_exacto_of_box t50 t69 (bbox t50.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_50_70 : pairOK_exacto t50 t70 = true :=
  pairOK_exacto_of_box t50 t70 (bbox t50.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_50_71 : pairOK_exacto t50 t71 = true :=
  pairOK_exacto_of_box t50 t71 (bbox t50.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_50_72 : pairOK_exacto t50 t72 = true :=
  pairOK_exacto_of_box t50 t72 (bbox t50.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_50_73 : pairOK_exacto t50 t73 = true :=
  pairOK_exacto_of_box t50 t73 (bbox t50.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_50_74 : pairOK_exacto t50 t74 = true :=
  pairOK_exacto_of_box t50 t74 (bbox t50.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_50_75 : pairOK_exacto t50 t75 = true :=
  pairOK_exacto_of_box t50 t75 (bbox t50.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_50_76 : pairOK_exacto t50 t76 = true :=
  pairOK_exacto_of_box t50 t76 (bbox t50.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_51_0 : pairOK_exacto t51 t0 = true :=
  pairOK_exacto_of_box t51 t0 (bbox t51.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_51_1 : pairOK_exacto t51 t1 = true :=
  pairOK_exacto_of_box t51 t1 (bbox t51.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_51_2 : pairOK_exacto t51 t2 = true :=
  pairOK_exacto_of_box t51 t2 (bbox t51.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_51_3 : pairOK_exacto t51 t3 = true :=
  pairOK_exacto_of_box t51 t3 (bbox t51.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_51_4 : pairOK_exacto t51 t4 = true :=
  pairOK_exacto_of_box t51 t4 (bbox t51.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_51_5 : pairOK_exacto t51 t5 = true :=
  pairOK_exacto_of_box t51 t5 (bbox t51.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_51_6 : pairOK_exacto t51 t6 = true :=
  pairOK_exacto_of_box t51 t6 (bbox t51.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_51_7 : pairOK_exacto t51 t7 = true :=
  pairOK_exacto_of_box t51 t7 (bbox t51.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_51_8 : pairOK_exacto t51 t8 = true :=
  pairOK_exacto_of_box t51 t8 (bbox t51.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_51_9 : pairOK_exacto t51 t9 = true :=
  pairOK_exacto_of_box t51 t9 (bbox t51.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_51_10 : pairOK_exacto t51 t10 = true :=
  pairOK_exacto_of_box t51 t10 (bbox t51.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_51_11 : pairOK_exacto t51 t11 = true :=
  pairOK_exacto_of_box t51 t11 (bbox t51.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_51_12 : pairOK_exacto t51 t12 = true :=
  pairOK_exacto_of_box t51 t12 (bbox t51.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_51_13 : pairOK_exacto t51 t13 = true :=
  pairOK_exacto_of_box t51 t13 (bbox t51.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_51_14 : pairOK_exacto t51 t14 = true :=
  pairOK_exacto_of_box t51 t14 (bbox t51.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_51_15 : pairOK_exacto t51 t15 = true :=
  pairOK_exacto_of_box t51 t15 (bbox t51.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_51_16 : pairOK_exacto t51 t16 = true :=
  pairOK_exacto_of_box t51 t16 (bbox t51.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_51_17 : pairOK_exacto t51 t17 = true :=
  pairOK_exacto_of_box t51 t17 (bbox t51.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_51_18 : pairOK_exacto t51 t18 = true :=
  pairOK_exacto_of_box t51 t18 (bbox t51.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_51_19 : pairOK_exacto t51 t19 = true :=
  pairOK_exacto_of_box t51 t19 (bbox t51.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_51_20 : pairOK_exacto t51 t20 = true :=
  pairOK_exacto_of_box t51 t20 (bbox t51.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_51_21 : pairOK_exacto t51 t21 = true :=
  pairOK_exacto_of_box t51 t21 (bbox t51.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_51_22 : pairOK_exacto t51 t22 = true :=
  pairOK_exacto_of_box t51 t22 (bbox t51.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_51_23 : pairOK_exacto t51 t23 = true :=
  pairOK_exacto_of_box t51 t23 (bbox t51.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_51_24 : pairOK_exacto t51 t24 = true :=
  pairOK_exacto_of_box t51 t24 (bbox t51.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_51_25 : pairOK_exacto t51 t25 = true :=
  pairOK_exacto_of_box t51 t25 (bbox t51.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_51_26 : pairOK_exacto t51 t26 = true :=
  pairOK_exacto_of_box t51 t26 (bbox t51.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_51_27 : pairOK_exacto t51 t27 = true :=
  pairOK_exacto_of_box t51 t27 (bbox t51.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_51_28 : pairOK_exacto t51 t28 = true :=
  pairOK_exacto_of_box t51 t28 (bbox t51.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_51_29 : pairOK_exacto t51 t29 = true :=
  pairOK_exacto_of_box t51 t29 (bbox t51.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_51_30 : pairOK_exacto t51 t30 = true :=
  pairOK_exacto_of_box t51 t30 (bbox t51.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_51_31 : pairOK_exacto t51 t31 = true :=
  pairOK_exacto_of_box t51 t31 (bbox t51.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_51_32 : pairOK_exacto t51 t32 = true :=
  pairOK_exacto_of_box t51 t32 (bbox t51.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_51_33 : pairOK_exacto t51 t33 = true :=
  pairOK_exacto_of_box t51 t33 (bbox t51.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_51_34 : pairOK_exacto t51 t34 = true :=
  pairOK_exacto_of_box t51 t34 (bbox t51.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_51_35 : pairOK_exacto t51 t35 = true :=
  pairOK_exacto_of_box t51 t35 (bbox t51.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_51_36 : pairOK_exacto t51 t36 = true :=
  pairOK_exacto_of_box t51 t36 (bbox t51.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_51_37 : pairOK_exacto t51 t37 = true :=
  pairOK_exacto_of_box t51 t37 (bbox t51.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_51_38 : pairOK_exacto t51 t38 = true :=
  pairOK_exacto_of_box t51 t38 (bbox t51.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_51_39 : pairOK_exacto t51 t39 = true :=
  pairOK_exacto_of_box t51 t39 (bbox t51.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_51_40 : pairOK_exacto t51 t40 = true :=
  pairOK_exacto_of_box t51 t40 (bbox t51.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_51_41 : pairOK_exacto t51 t41 = true :=
  pairOK_exacto_of_box t51 t41 (bbox t51.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_51_42 : pairOK_exacto t51 t42 = true :=
  pairOK_exacto_of_box t51 t42 (bbox t51.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_51_43 : pairOK_exacto t51 t43 = true :=
  pairOK_exacto_of_box t51 t43 (bbox t51.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_51_44 : pairOK_exacto t51 t44 = true :=
  pairOK_exacto_of_box t51 t44 (bbox t51.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_51_45 : pairOK_exacto t51 t45 = true :=
  pairOK_exacto_of_box t51 t45 (bbox t51.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_51_46 : pairOK_exacto t51 t46 = true :=
  pairOK_exacto_of_box t51 t46 (bbox t51.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_51_47 : pairOK_exacto t51 t47 = true :=
  pairOK_exacto_of_box t51 t47 (bbox t51.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_51_48 : pairOK_exacto t51 t48 = true :=
  pairOK_exacto_of_edges t51 t48 (bbox t51.verts) (bbox t48.verts) rfl rfl (by
    rw [pairOK_comm, par_48_51]
    simp [colf_51_48])
theorem exacto_51_49 : pairOK_exacto t51 t49 = true :=
  pairOK_exacto_of_edges t51 t49 (bbox t51.verts) (bbox t49.verts) rfl rfl (by
    rw [pairOK_comm, par_49_51]
    simp [colf_51_49])
theorem exacto_51_50 : pairOK_exacto t51 t50 = true :=
  pairOK_exacto_of_edges t51 t50 (bbox t51.verts) (bbox t50.verts) rfl rfl (by
    rw [pairOK_comm, par_50_51]
    simp [colf_51_50])
theorem exacto_51_52 : pairOK_exacto t51 t52 = true :=
  pairOK_exacto_of_edges t51 t52 (bbox t51.verts) (bbox t52.verts) rfl rfl (by
    rw [par_51_52]
    simp [colf_51_52])
theorem exacto_51_53 : pairOK_exacto t51 t53 = true :=
  pairOK_exacto_of_edges t51 t53 (bbox t51.verts) (bbox t53.verts) rfl rfl (by
    rw [par_51_53]
    simp [colf_51_53])
theorem exacto_51_54 : pairOK_exacto t51 t54 = true :=
  pairOK_exacto_of_edges t51 t54 (bbox t51.verts) (bbox t54.verts) rfl rfl (by
    rw [par_51_54]
    simp [colf_51_54])
theorem exacto_51_55 : pairOK_exacto t51 t55 = true :=
  pairOK_exacto_of_box t51 t55 (bbox t51.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_51_56 : pairOK_exacto t51 t56 = true :=
  pairOK_exacto_of_box t51 t56 (bbox t51.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_51_57 : pairOK_exacto t51 t57 = true :=
  pairOK_exacto_of_box t51 t57 (bbox t51.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_51_58 : pairOK_exacto t51 t58 = true :=
  pairOK_exacto_of_box t51 t58 (bbox t51.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_51_59 : pairOK_exacto t51 t59 = true :=
  pairOK_exacto_of_box t51 t59 (bbox t51.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_51_60 : pairOK_exacto t51 t60 = true :=
  pairOK_exacto_of_box t51 t60 (bbox t51.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_51_61 : pairOK_exacto t51 t61 = true :=
  pairOK_exacto_of_box t51 t61 (bbox t51.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_51_62 : pairOK_exacto t51 t62 = true :=
  pairOK_exacto_of_box t51 t62 (bbox t51.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_51_63 : pairOK_exacto t51 t63 = true :=
  pairOK_exacto_of_box t51 t63 (bbox t51.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_51_64 : pairOK_exacto t51 t64 = true :=
  pairOK_exacto_of_box t51 t64 (bbox t51.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_51_65 : pairOK_exacto t51 t65 = true :=
  pairOK_exacto_of_box t51 t65 (bbox t51.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_51_66 : pairOK_exacto t51 t66 = true :=
  pairOK_exacto_of_box t51 t66 (bbox t51.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_51_67 : pairOK_exacto t51 t67 = true :=
  pairOK_exacto_of_box t51 t67 (bbox t51.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_51_68 : pairOK_exacto t51 t68 = true :=
  pairOK_exacto_of_box t51 t68 (bbox t51.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_51_69 : pairOK_exacto t51 t69 = true :=
  pairOK_exacto_of_box t51 t69 (bbox t51.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_51_70 : pairOK_exacto t51 t70 = true :=
  pairOK_exacto_of_box t51 t70 (bbox t51.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_51_71 : pairOK_exacto t51 t71 = true :=
  pairOK_exacto_of_box t51 t71 (bbox t51.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_51_72 : pairOK_exacto t51 t72 = true :=
  pairOK_exacto_of_box t51 t72 (bbox t51.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_51_73 : pairOK_exacto t51 t73 = true :=
  pairOK_exacto_of_box t51 t73 (bbox t51.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_51_74 : pairOK_exacto t51 t74 = true :=
  pairOK_exacto_of_box t51 t74 (bbox t51.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_51_75 : pairOK_exacto t51 t75 = true :=
  pairOK_exacto_of_edges t51 t75 (bbox t51.verts) (bbox t75.verts) rfl rfl (by
    rw [par_51_75]
    simp [colf_51_75])
theorem exacto_51_76 : pairOK_exacto t51 t76 = true :=
  pairOK_exacto_of_box t51 t76 (bbox t51.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_52_0 : pairOK_exacto t52 t0 = true :=
  pairOK_exacto_of_box t52 t0 (bbox t52.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_52_1 : pairOK_exacto t52 t1 = true :=
  pairOK_exacto_of_box t52 t1 (bbox t52.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_52_2 : pairOK_exacto t52 t2 = true :=
  pairOK_exacto_of_box t52 t2 (bbox t52.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_52_3 : pairOK_exacto t52 t3 = true :=
  pairOK_exacto_of_box t52 t3 (bbox t52.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_52_4 : pairOK_exacto t52 t4 = true :=
  pairOK_exacto_of_box t52 t4 (bbox t52.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_52_5 : pairOK_exacto t52 t5 = true :=
  pairOK_exacto_of_box t52 t5 (bbox t52.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_52_6 : pairOK_exacto t52 t6 = true :=
  pairOK_exacto_of_box t52 t6 (bbox t52.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_52_7 : pairOK_exacto t52 t7 = true :=
  pairOK_exacto_of_box t52 t7 (bbox t52.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_52_8 : pairOK_exacto t52 t8 = true :=
  pairOK_exacto_of_box t52 t8 (bbox t52.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_52_9 : pairOK_exacto t52 t9 = true :=
  pairOK_exacto_of_box t52 t9 (bbox t52.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_52_10 : pairOK_exacto t52 t10 = true :=
  pairOK_exacto_of_box t52 t10 (bbox t52.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_52_11 : pairOK_exacto t52 t11 = true :=
  pairOK_exacto_of_box t52 t11 (bbox t52.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_52_12 : pairOK_exacto t52 t12 = true :=
  pairOK_exacto_of_box t52 t12 (bbox t52.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_52_13 : pairOK_exacto t52 t13 = true :=
  pairOK_exacto_of_box t52 t13 (bbox t52.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_52_14 : pairOK_exacto t52 t14 = true :=
  pairOK_exacto_of_box t52 t14 (bbox t52.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_52_15 : pairOK_exacto t52 t15 = true :=
  pairOK_exacto_of_box t52 t15 (bbox t52.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_52_16 : pairOK_exacto t52 t16 = true :=
  pairOK_exacto_of_box t52 t16 (bbox t52.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_52_17 : pairOK_exacto t52 t17 = true :=
  pairOK_exacto_of_box t52 t17 (bbox t52.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_52_18 : pairOK_exacto t52 t18 = true :=
  pairOK_exacto_of_box t52 t18 (bbox t52.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_52_19 : pairOK_exacto t52 t19 = true :=
  pairOK_exacto_of_box t52 t19 (bbox t52.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_52_20 : pairOK_exacto t52 t20 = true :=
  pairOK_exacto_of_box t52 t20 (bbox t52.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_52_21 : pairOK_exacto t52 t21 = true :=
  pairOK_exacto_of_box t52 t21 (bbox t52.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_52_22 : pairOK_exacto t52 t22 = true :=
  pairOK_exacto_of_box t52 t22 (bbox t52.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_52_23 : pairOK_exacto t52 t23 = true :=
  pairOK_exacto_of_box t52 t23 (bbox t52.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_52_24 : pairOK_exacto t52 t24 = true :=
  pairOK_exacto_of_box t52 t24 (bbox t52.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_52_25 : pairOK_exacto t52 t25 = true :=
  pairOK_exacto_of_box t52 t25 (bbox t52.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_52_26 : pairOK_exacto t52 t26 = true :=
  pairOK_exacto_of_box t52 t26 (bbox t52.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_52_27 : pairOK_exacto t52 t27 = true :=
  pairOK_exacto_of_box t52 t27 (bbox t52.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_52_28 : pairOK_exacto t52 t28 = true :=
  pairOK_exacto_of_box t52 t28 (bbox t52.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_52_29 : pairOK_exacto t52 t29 = true :=
  pairOK_exacto_of_box t52 t29 (bbox t52.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_52_30 : pairOK_exacto t52 t30 = true :=
  pairOK_exacto_of_box t52 t30 (bbox t52.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_52_31 : pairOK_exacto t52 t31 = true :=
  pairOK_exacto_of_box t52 t31 (bbox t52.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_52_32 : pairOK_exacto t52 t32 = true :=
  pairOK_exacto_of_box t52 t32 (bbox t52.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_52_33 : pairOK_exacto t52 t33 = true :=
  pairOK_exacto_of_box t52 t33 (bbox t52.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_52_34 : pairOK_exacto t52 t34 = true :=
  pairOK_exacto_of_box t52 t34 (bbox t52.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_52_35 : pairOK_exacto t52 t35 = true :=
  pairOK_exacto_of_box t52 t35 (bbox t52.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_52_36 : pairOK_exacto t52 t36 = true :=
  pairOK_exacto_of_box t52 t36 (bbox t52.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_52_37 : pairOK_exacto t52 t37 = true :=
  pairOK_exacto_of_box t52 t37 (bbox t52.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_52_38 : pairOK_exacto t52 t38 = true :=
  pairOK_exacto_of_box t52 t38 (bbox t52.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_52_39 : pairOK_exacto t52 t39 = true :=
  pairOK_exacto_of_box t52 t39 (bbox t52.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_52_40 : pairOK_exacto t52 t40 = true :=
  pairOK_exacto_of_box t52 t40 (bbox t52.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_52_41 : pairOK_exacto t52 t41 = true :=
  pairOK_exacto_of_box t52 t41 (bbox t52.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_52_42 : pairOK_exacto t52 t42 = true :=
  pairOK_exacto_of_box t52 t42 (bbox t52.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_52_43 : pairOK_exacto t52 t43 = true :=
  pairOK_exacto_of_box t52 t43 (bbox t52.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_52_44 : pairOK_exacto t52 t44 = true :=
  pairOK_exacto_of_box t52 t44 (bbox t52.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_52_45 : pairOK_exacto t52 t45 = true :=
  pairOK_exacto_of_box t52 t45 (bbox t52.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_52_46 : pairOK_exacto t52 t46 = true :=
  pairOK_exacto_of_box t52 t46 (bbox t52.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_52_47 : pairOK_exacto t52 t47 = true :=
  pairOK_exacto_of_box t52 t47 (bbox t52.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_52_48 : pairOK_exacto t52 t48 = true :=
  pairOK_exacto_of_box t52 t48 (bbox t52.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_52_49 : pairOK_exacto t52 t49 = true :=
  pairOK_exacto_of_edges t52 t49 (bbox t52.verts) (bbox t49.verts) rfl rfl (by
    rw [pairOK_comm, par_49_52]
    simp [colf_52_49])
theorem exacto_52_50 : pairOK_exacto t52 t50 = true :=
  pairOK_exacto_of_edges t52 t50 (bbox t52.verts) (bbox t50.verts) rfl rfl (by
    rw [pairOK_comm, par_50_52]
    simp [colf_52_50])
theorem exacto_52_51 : pairOK_exacto t52 t51 = true :=
  pairOK_exacto_of_edges t52 t51 (bbox t52.verts) (bbox t51.verts) rfl rfl (by
    rw [pairOK_comm, par_51_52]
    simp [colf_52_51])
theorem exacto_52_53 : pairOK_exacto t52 t53 = true :=
  pairOK_exacto_of_edges t52 t53 (bbox t52.verts) (bbox t53.verts) rfl rfl (by
    rw [par_52_53]
    simp [colf_52_53])
theorem exacto_52_54 : pairOK_exacto t52 t54 = true :=
  pairOK_exacto_of_edges t52 t54 (bbox t52.verts) (bbox t54.verts) rfl rfl (by
    rw [par_52_54]
    simp [colf_52_54])
theorem exacto_52_55 : pairOK_exacto t52 t55 = true :=
  pairOK_exacto_of_edges t52 t55 (bbox t52.verts) (bbox t55.verts) rfl rfl (by
    rw [par_52_55]
    simp [colf_52_55])
theorem exacto_52_56 : pairOK_exacto t52 t56 = true :=
  pairOK_exacto_of_box t52 t56 (bbox t52.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_52_57 : pairOK_exacto t52 t57 = true :=
  pairOK_exacto_of_box t52 t57 (bbox t52.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_52_58 : pairOK_exacto t52 t58 = true :=
  pairOK_exacto_of_box t52 t58 (bbox t52.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_52_59 : pairOK_exacto t52 t59 = true :=
  pairOK_exacto_of_box t52 t59 (bbox t52.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_52_60 : pairOK_exacto t52 t60 = true :=
  pairOK_exacto_of_box t52 t60 (bbox t52.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_52_61 : pairOK_exacto t52 t61 = true :=
  pairOK_exacto_of_box t52 t61 (bbox t52.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_52_62 : pairOK_exacto t52 t62 = true :=
  pairOK_exacto_of_box t52 t62 (bbox t52.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_52_63 : pairOK_exacto t52 t63 = true :=
  pairOK_exacto_of_box t52 t63 (bbox t52.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_52_64 : pairOK_exacto t52 t64 = true :=
  pairOK_exacto_of_box t52 t64 (bbox t52.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_52_65 : pairOK_exacto t52 t65 = true :=
  pairOK_exacto_of_box t52 t65 (bbox t52.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_52_66 : pairOK_exacto t52 t66 = true :=
  pairOK_exacto_of_box t52 t66 (bbox t52.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_52_67 : pairOK_exacto t52 t67 = true :=
  pairOK_exacto_of_box t52 t67 (bbox t52.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_52_68 : pairOK_exacto t52 t68 = true :=
  pairOK_exacto_of_box t52 t68 (bbox t52.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_52_69 : pairOK_exacto t52 t69 = true :=
  pairOK_exacto_of_box t52 t69 (bbox t52.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_52_70 : pairOK_exacto t52 t70 = true :=
  pairOK_exacto_of_box t52 t70 (bbox t52.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_52_71 : pairOK_exacto t52 t71 = true :=
  pairOK_exacto_of_box t52 t71 (bbox t52.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_52_72 : pairOK_exacto t52 t72 = true :=
  pairOK_exacto_of_box t52 t72 (bbox t52.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_52_73 : pairOK_exacto t52 t73 = true :=
  pairOK_exacto_of_box t52 t73 (bbox t52.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_52_74 : pairOK_exacto t52 t74 = true :=
  pairOK_exacto_of_box t52 t74 (bbox t52.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_52_75 : pairOK_exacto t52 t75 = true :=
  pairOK_exacto_of_box t52 t75 (bbox t52.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_52_76 : pairOK_exacto t52 t76 = true :=
  pairOK_exacto_of_box t52 t76 (bbox t52.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_53_0 : pairOK_exacto t53 t0 = true :=
  pairOK_exacto_of_box t53 t0 (bbox t53.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_53_1 : pairOK_exacto t53 t1 = true :=
  pairOK_exacto_of_box t53 t1 (bbox t53.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_53_2 : pairOK_exacto t53 t2 = true :=
  pairOK_exacto_of_box t53 t2 (bbox t53.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_53_3 : pairOK_exacto t53 t3 = true :=
  pairOK_exacto_of_box t53 t3 (bbox t53.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_53_4 : pairOK_exacto t53 t4 = true :=
  pairOK_exacto_of_box t53 t4 (bbox t53.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_53_5 : pairOK_exacto t53 t5 = true :=
  pairOK_exacto_of_box t53 t5 (bbox t53.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_53_6 : pairOK_exacto t53 t6 = true :=
  pairOK_exacto_of_box t53 t6 (bbox t53.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_53_7 : pairOK_exacto t53 t7 = true :=
  pairOK_exacto_of_box t53 t7 (bbox t53.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_53_8 : pairOK_exacto t53 t8 = true :=
  pairOK_exacto_of_box t53 t8 (bbox t53.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_53_9 : pairOK_exacto t53 t9 = true :=
  pairOK_exacto_of_box t53 t9 (bbox t53.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_53_10 : pairOK_exacto t53 t10 = true :=
  pairOK_exacto_of_box t53 t10 (bbox t53.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_53_11 : pairOK_exacto t53 t11 = true :=
  pairOK_exacto_of_box t53 t11 (bbox t53.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_53_12 : pairOK_exacto t53 t12 = true :=
  pairOK_exacto_of_box t53 t12 (bbox t53.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_53_13 : pairOK_exacto t53 t13 = true :=
  pairOK_exacto_of_box t53 t13 (bbox t53.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_53_14 : pairOK_exacto t53 t14 = true :=
  pairOK_exacto_of_box t53 t14 (bbox t53.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_53_15 : pairOK_exacto t53 t15 = true :=
  pairOK_exacto_of_box t53 t15 (bbox t53.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_53_16 : pairOK_exacto t53 t16 = true :=
  pairOK_exacto_of_box t53 t16 (bbox t53.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_53_17 : pairOK_exacto t53 t17 = true :=
  pairOK_exacto_of_box t53 t17 (bbox t53.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_53_18 : pairOK_exacto t53 t18 = true :=
  pairOK_exacto_of_box t53 t18 (bbox t53.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_53_19 : pairOK_exacto t53 t19 = true :=
  pairOK_exacto_of_box t53 t19 (bbox t53.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_53_20 : pairOK_exacto t53 t20 = true :=
  pairOK_exacto_of_box t53 t20 (bbox t53.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_53_21 : pairOK_exacto t53 t21 = true :=
  pairOK_exacto_of_box t53 t21 (bbox t53.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_53_22 : pairOK_exacto t53 t22 = true :=
  pairOK_exacto_of_box t53 t22 (bbox t53.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_53_23 : pairOK_exacto t53 t23 = true :=
  pairOK_exacto_of_box t53 t23 (bbox t53.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_53_24 : pairOK_exacto t53 t24 = true :=
  pairOK_exacto_of_box t53 t24 (bbox t53.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_53_25 : pairOK_exacto t53 t25 = true :=
  pairOK_exacto_of_box t53 t25 (bbox t53.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_53_26 : pairOK_exacto t53 t26 = true :=
  pairOK_exacto_of_box t53 t26 (bbox t53.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_53_27 : pairOK_exacto t53 t27 = true :=
  pairOK_exacto_of_box t53 t27 (bbox t53.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_53_28 : pairOK_exacto t53 t28 = true :=
  pairOK_exacto_of_box t53 t28 (bbox t53.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_53_29 : pairOK_exacto t53 t29 = true :=
  pairOK_exacto_of_box t53 t29 (bbox t53.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_53_30 : pairOK_exacto t53 t30 = true :=
  pairOK_exacto_of_box t53 t30 (bbox t53.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_53_31 : pairOK_exacto t53 t31 = true :=
  pairOK_exacto_of_box t53 t31 (bbox t53.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_53_32 : pairOK_exacto t53 t32 = true :=
  pairOK_exacto_of_box t53 t32 (bbox t53.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_53_33 : pairOK_exacto t53 t33 = true :=
  pairOK_exacto_of_box t53 t33 (bbox t53.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_53_34 : pairOK_exacto t53 t34 = true :=
  pairOK_exacto_of_box t53 t34 (bbox t53.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_53_35 : pairOK_exacto t53 t35 = true :=
  pairOK_exacto_of_box t53 t35 (bbox t53.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_53_36 : pairOK_exacto t53 t36 = true :=
  pairOK_exacto_of_box t53 t36 (bbox t53.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_53_37 : pairOK_exacto t53 t37 = true :=
  pairOK_exacto_of_box t53 t37 (bbox t53.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_53_38 : pairOK_exacto t53 t38 = true :=
  pairOK_exacto_of_box t53 t38 (bbox t53.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_53_39 : pairOK_exacto t53 t39 = true :=
  pairOK_exacto_of_box t53 t39 (bbox t53.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_53_40 : pairOK_exacto t53 t40 = true :=
  pairOK_exacto_of_box t53 t40 (bbox t53.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_53_41 : pairOK_exacto t53 t41 = true :=
  pairOK_exacto_of_box t53 t41 (bbox t53.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_53_42 : pairOK_exacto t53 t42 = true :=
  pairOK_exacto_of_box t53 t42 (bbox t53.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_53_43 : pairOK_exacto t53 t43 = true :=
  pairOK_exacto_of_box t53 t43 (bbox t53.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_53_44 : pairOK_exacto t53 t44 = true :=
  pairOK_exacto_of_box t53 t44 (bbox t53.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_53_45 : pairOK_exacto t53 t45 = true :=
  pairOK_exacto_of_box t53 t45 (bbox t53.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_53_46 : pairOK_exacto t53 t46 = true :=
  pairOK_exacto_of_box t53 t46 (bbox t53.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_53_47 : pairOK_exacto t53 t47 = true :=
  pairOK_exacto_of_box t53 t47 (bbox t53.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_53_48 : pairOK_exacto t53 t48 = true :=
  pairOK_exacto_of_edges t53 t48 (bbox t53.verts) (bbox t48.verts) rfl rfl (by
    rw [pairOK_comm, par_48_53]
    simp [colf_53_48])
theorem exacto_53_49 : pairOK_exacto t53 t49 = true :=
  pairOK_exacto_of_edges t53 t49 (bbox t53.verts) (bbox t49.verts) rfl rfl (by
    rw [pairOK_comm, par_49_53]
    simp [colf_53_49])
theorem exacto_53_50 : pairOK_exacto t53 t50 = true :=
  pairOK_exacto_of_edges t53 t50 (bbox t53.verts) (bbox t50.verts) rfl rfl (by
    rw [pairOK_comm, par_50_53]
    simp [colf_53_50])
theorem exacto_53_51 : pairOK_exacto t53 t51 = true :=
  pairOK_exacto_of_edges t53 t51 (bbox t53.verts) (bbox t51.verts) rfl rfl (by
    rw [pairOK_comm, par_51_53]
    simp [colf_53_51])
theorem exacto_53_52 : pairOK_exacto t53 t52 = true :=
  pairOK_exacto_of_edges t53 t52 (bbox t53.verts) (bbox t52.verts) rfl rfl (by
    rw [pairOK_comm, par_52_53]
    simp [colf_53_52])
theorem exacto_53_54 : pairOK_exacto t53 t54 = true :=
  pairOK_exacto_of_box t53 t54 (bbox t53.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_53_55 : pairOK_exacto t53 t55 = true :=
  pairOK_exacto_of_edges t53 t55 (bbox t53.verts) (bbox t55.verts) rfl rfl (by
    rw [par_53_55]
    simp [colf_53_55])
theorem exacto_53_56 : pairOK_exacto t53 t56 = true :=
  pairOK_exacto_of_box t53 t56 (bbox t53.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_53_57 : pairOK_exacto t53 t57 = true :=
  pairOK_exacto_of_box t53 t57 (bbox t53.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_53_58 : pairOK_exacto t53 t58 = true :=
  pairOK_exacto_of_box t53 t58 (bbox t53.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_53_59 : pairOK_exacto t53 t59 = true :=
  pairOK_exacto_of_box t53 t59 (bbox t53.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_53_60 : pairOK_exacto t53 t60 = true :=
  pairOK_exacto_of_box t53 t60 (bbox t53.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_53_61 : pairOK_exacto t53 t61 = true :=
  pairOK_exacto_of_box t53 t61 (bbox t53.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_53_62 : pairOK_exacto t53 t62 = true :=
  pairOK_exacto_of_box t53 t62 (bbox t53.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_53_63 : pairOK_exacto t53 t63 = true :=
  pairOK_exacto_of_box t53 t63 (bbox t53.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_53_64 : pairOK_exacto t53 t64 = true :=
  pairOK_exacto_of_box t53 t64 (bbox t53.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_53_65 : pairOK_exacto t53 t65 = true :=
  pairOK_exacto_of_box t53 t65 (bbox t53.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_53_66 : pairOK_exacto t53 t66 = true :=
  pairOK_exacto_of_box t53 t66 (bbox t53.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_53_67 : pairOK_exacto t53 t67 = true :=
  pairOK_exacto_of_box t53 t67 (bbox t53.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_53_68 : pairOK_exacto t53 t68 = true :=
  pairOK_exacto_of_box t53 t68 (bbox t53.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_53_69 : pairOK_exacto t53 t69 = true :=
  pairOK_exacto_of_box t53 t69 (bbox t53.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_53_70 : pairOK_exacto t53 t70 = true :=
  pairOK_exacto_of_box t53 t70 (bbox t53.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_53_71 : pairOK_exacto t53 t71 = true :=
  pairOK_exacto_of_box t53 t71 (bbox t53.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_53_72 : pairOK_exacto t53 t72 = true :=
  pairOK_exacto_of_box t53 t72 (bbox t53.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_53_73 : pairOK_exacto t53 t73 = true :=
  pairOK_exacto_of_box t53 t73 (bbox t53.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_53_74 : pairOK_exacto t53 t74 = true :=
  pairOK_exacto_of_box t53 t74 (bbox t53.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_53_75 : pairOK_exacto t53 t75 = true :=
  pairOK_exacto_of_edges t53 t75 (bbox t53.verts) (bbox t75.verts) rfl rfl (by
    rw [par_53_75]
    simp [colf_53_75])
theorem exacto_53_76 : pairOK_exacto t53 t76 = true :=
  pairOK_exacto_of_box t53 t76 (bbox t53.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_54_0 : pairOK_exacto t54 t0 = true :=
  pairOK_exacto_of_box t54 t0 (bbox t54.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_54_1 : pairOK_exacto t54 t1 = true :=
  pairOK_exacto_of_box t54 t1 (bbox t54.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_54_2 : pairOK_exacto t54 t2 = true :=
  pairOK_exacto_of_box t54 t2 (bbox t54.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_54_3 : pairOK_exacto t54 t3 = true :=
  pairOK_exacto_of_box t54 t3 (bbox t54.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_54_4 : pairOK_exacto t54 t4 = true :=
  pairOK_exacto_of_box t54 t4 (bbox t54.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_54_5 : pairOK_exacto t54 t5 = true :=
  pairOK_exacto_of_box t54 t5 (bbox t54.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_54_6 : pairOK_exacto t54 t6 = true :=
  pairOK_exacto_of_box t54 t6 (bbox t54.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_54_7 : pairOK_exacto t54 t7 = true :=
  pairOK_exacto_of_box t54 t7 (bbox t54.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_54_8 : pairOK_exacto t54 t8 = true :=
  pairOK_exacto_of_box t54 t8 (bbox t54.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_54_9 : pairOK_exacto t54 t9 = true :=
  pairOK_exacto_of_box t54 t9 (bbox t54.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_54_10 : pairOK_exacto t54 t10 = true :=
  pairOK_exacto_of_box t54 t10 (bbox t54.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_54_11 : pairOK_exacto t54 t11 = true :=
  pairOK_exacto_of_box t54 t11 (bbox t54.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_54_12 : pairOK_exacto t54 t12 = true :=
  pairOK_exacto_of_edges t54 t12 (bbox t54.verts) (bbox t12.verts) rfl rfl (by
    rw [pairOK_comm, par_12_54]
    simp [colf_54_12])
theorem exacto_54_13 : pairOK_exacto t54 t13 = true :=
  pairOK_exacto_of_box t54 t13 (bbox t54.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_54_14 : pairOK_exacto t54 t14 = true :=
  pairOK_exacto_of_box t54 t14 (bbox t54.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_54_15 : pairOK_exacto t54 t15 = true :=
  pairOK_exacto_of_box t54 t15 (bbox t54.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_54_16 : pairOK_exacto t54 t16 = true :=
  pairOK_exacto_of_box t54 t16 (bbox t54.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_54_17 : pairOK_exacto t54 t17 = true :=
  pairOK_exacto_of_box t54 t17 (bbox t54.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_54_18 : pairOK_exacto t54 t18 = true :=
  pairOK_exacto_of_box t54 t18 (bbox t54.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_54_19 : pairOK_exacto t54 t19 = true :=
  pairOK_exacto_of_box t54 t19 (bbox t54.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_54_20 : pairOK_exacto t54 t20 = true :=
  pairOK_exacto_of_box t54 t20 (bbox t54.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_54_21 : pairOK_exacto t54 t21 = true :=
  pairOK_exacto_of_box t54 t21 (bbox t54.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_54_22 : pairOK_exacto t54 t22 = true :=
  pairOK_exacto_of_box t54 t22 (bbox t54.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_54_23 : pairOK_exacto t54 t23 = true :=
  pairOK_exacto_of_box t54 t23 (bbox t54.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_54_24 : pairOK_exacto t54 t24 = true :=
  pairOK_exacto_of_box t54 t24 (bbox t54.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_54_25 : pairOK_exacto t54 t25 = true :=
  pairOK_exacto_of_box t54 t25 (bbox t54.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_54_26 : pairOK_exacto t54 t26 = true :=
  pairOK_exacto_of_box t54 t26 (bbox t54.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_54_27 : pairOK_exacto t54 t27 = true :=
  pairOK_exacto_of_box t54 t27 (bbox t54.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_54_28 : pairOK_exacto t54 t28 = true :=
  pairOK_exacto_of_box t54 t28 (bbox t54.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_54_29 : pairOK_exacto t54 t29 = true :=
  pairOK_exacto_of_box t54 t29 (bbox t54.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_54_30 : pairOK_exacto t54 t30 = true :=
  pairOK_exacto_of_box t54 t30 (bbox t54.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_54_31 : pairOK_exacto t54 t31 = true :=
  pairOK_exacto_of_box t54 t31 (bbox t54.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_54_32 : pairOK_exacto t54 t32 = true :=
  pairOK_exacto_of_box t54 t32 (bbox t54.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_54_33 : pairOK_exacto t54 t33 = true :=
  pairOK_exacto_of_box t54 t33 (bbox t54.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_54_34 : pairOK_exacto t54 t34 = true :=
  pairOK_exacto_of_box t54 t34 (bbox t54.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_54_35 : pairOK_exacto t54 t35 = true :=
  pairOK_exacto_of_box t54 t35 (bbox t54.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_54_36 : pairOK_exacto t54 t36 = true :=
  pairOK_exacto_of_box t54 t36 (bbox t54.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_54_37 : pairOK_exacto t54 t37 = true :=
  pairOK_exacto_of_box t54 t37 (bbox t54.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_54_38 : pairOK_exacto t54 t38 = true :=
  pairOK_exacto_of_box t54 t38 (bbox t54.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_54_39 : pairOK_exacto t54 t39 = true :=
  pairOK_exacto_of_box t54 t39 (bbox t54.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_54_40 : pairOK_exacto t54 t40 = true :=
  pairOK_exacto_of_box t54 t40 (bbox t54.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_54_41 : pairOK_exacto t54 t41 = true :=
  pairOK_exacto_of_box t54 t41 (bbox t54.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_54_42 : pairOK_exacto t54 t42 = true :=
  pairOK_exacto_of_box t54 t42 (bbox t54.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_54_43 : pairOK_exacto t54 t43 = true :=
  pairOK_exacto_of_box t54 t43 (bbox t54.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_54_44 : pairOK_exacto t54 t44 = true :=
  pairOK_exacto_of_box t54 t44 (bbox t54.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_54_45 : pairOK_exacto t54 t45 = true :=
  pairOK_exacto_of_box t54 t45 (bbox t54.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_54_46 : pairOK_exacto t54 t46 = true :=
  pairOK_exacto_of_box t54 t46 (bbox t54.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_54_47 : pairOK_exacto t54 t47 = true :=
  pairOK_exacto_of_box t54 t47 (bbox t54.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_54_48 : pairOK_exacto t54 t48 = true :=
  pairOK_exacto_of_box t54 t48 (bbox t54.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_54_49 : pairOK_exacto t54 t49 = true :=
  pairOK_exacto_of_box t54 t49 (bbox t54.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_54_50 : pairOK_exacto t54 t50 = true :=
  pairOK_exacto_of_box t54 t50 (bbox t54.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_54_51 : pairOK_exacto t54 t51 = true :=
  pairOK_exacto_of_edges t54 t51 (bbox t54.verts) (bbox t51.verts) rfl rfl (by
    rw [pairOK_comm, par_51_54]
    simp [colf_54_51])
theorem exacto_54_52 : pairOK_exacto t54 t52 = true :=
  pairOK_exacto_of_edges t54 t52 (bbox t54.verts) (bbox t52.verts) rfl rfl (by
    rw [pairOK_comm, par_52_54]
    simp [colf_54_52])
theorem exacto_54_53 : pairOK_exacto t54 t53 = true :=
  pairOK_exacto_of_box t54 t53 (bbox t54.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_54_55 : pairOK_exacto t54 t55 = true :=
  pairOK_exacto_of_edges t54 t55 (bbox t54.verts) (bbox t55.verts) rfl rfl (by
    rw [par_54_55]
    simp [colf_54_55])
theorem exacto_54_56 : pairOK_exacto t54 t56 = true :=
  pairOK_exacto_of_box t54 t56 (bbox t54.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_54_57 : pairOK_exacto t54 t57 = true :=
  pairOK_exacto_of_edges t54 t57 (bbox t54.verts) (bbox t57.verts) rfl rfl (by
    rw [par_54_57]
    simp [colf_54_57])
theorem exacto_54_58 : pairOK_exacto t54 t58 = true :=
  pairOK_exacto_of_edges t54 t58 (bbox t54.verts) (bbox t58.verts) rfl rfl (by
    rw [par_54_58]
    simp [colf_54_58])
theorem exacto_54_59 : pairOK_exacto t54 t59 = true :=
  pairOK_exacto_of_edges t54 t59 (bbox t54.verts) (bbox t59.verts) rfl rfl (by
    rw [par_54_59]
    simp [colf_54_59])
theorem exacto_54_60 : pairOK_exacto t54 t60 = true :=
  pairOK_exacto_of_box t54 t60 (bbox t54.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_54_61 : pairOK_exacto t54 t61 = true :=
  pairOK_exacto_of_box t54 t61 (bbox t54.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_54_62 : pairOK_exacto t54 t62 = true :=
  pairOK_exacto_of_box t54 t62 (bbox t54.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_54_63 : pairOK_exacto t54 t63 = true :=
  pairOK_exacto_of_box t54 t63 (bbox t54.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_54_64 : pairOK_exacto t54 t64 = true :=
  pairOK_exacto_of_box t54 t64 (bbox t54.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_54_65 : pairOK_exacto t54 t65 = true :=
  pairOK_exacto_of_box t54 t65 (bbox t54.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_54_66 : pairOK_exacto t54 t66 = true :=
  pairOK_exacto_of_box t54 t66 (bbox t54.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_54_67 : pairOK_exacto t54 t67 = true :=
  pairOK_exacto_of_box t54 t67 (bbox t54.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_54_68 : pairOK_exacto t54 t68 = true :=
  pairOK_exacto_of_box t54 t68 (bbox t54.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_54_69 : pairOK_exacto t54 t69 = true :=
  pairOK_exacto_of_box t54 t69 (bbox t54.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_54_70 : pairOK_exacto t54 t70 = true :=
  pairOK_exacto_of_box t54 t70 (bbox t54.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_54_71 : pairOK_exacto t54 t71 = true :=
  pairOK_exacto_of_box t54 t71 (bbox t54.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_54_72 : pairOK_exacto t54 t72 = true :=
  pairOK_exacto_of_box t54 t72 (bbox t54.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_54_73 : pairOK_exacto t54 t73 = true :=
  pairOK_exacto_of_box t54 t73 (bbox t54.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_54_74 : pairOK_exacto t54 t74 = true :=
  pairOK_exacto_of_box t54 t74 (bbox t54.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_54_75 : pairOK_exacto t54 t75 = true :=
  pairOK_exacto_of_edges t54 t75 (bbox t54.verts) (bbox t75.verts) rfl rfl (by
    rw [par_54_75]
    simp [colf_54_75])
theorem exacto_54_76 : pairOK_exacto t54 t76 = true :=
  pairOK_exacto_of_edges t54 t76 (bbox t54.verts) (bbox t76.verts) rfl rfl (by
    rw [par_54_76]
    simp [colf_54_76])
theorem exacto_55_0 : pairOK_exacto t55 t0 = true :=
  pairOK_exacto_of_box t55 t0 (bbox t55.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_55_1 : pairOK_exacto t55 t1 = true :=
  pairOK_exacto_of_box t55 t1 (bbox t55.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_55_2 : pairOK_exacto t55 t2 = true :=
  pairOK_exacto_of_box t55 t2 (bbox t55.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_55_3 : pairOK_exacto t55 t3 = true :=
  pairOK_exacto_of_box t55 t3 (bbox t55.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_55_4 : pairOK_exacto t55 t4 = true :=
  pairOK_exacto_of_box t55 t4 (bbox t55.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_55_5 : pairOK_exacto t55 t5 = true :=
  pairOK_exacto_of_box t55 t5 (bbox t55.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_55_6 : pairOK_exacto t55 t6 = true :=
  pairOK_exacto_of_box t55 t6 (bbox t55.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_55_7 : pairOK_exacto t55 t7 = true :=
  pairOK_exacto_of_box t55 t7 (bbox t55.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_55_8 : pairOK_exacto t55 t8 = true :=
  pairOK_exacto_of_box t55 t8 (bbox t55.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_55_9 : pairOK_exacto t55 t9 = true :=
  pairOK_exacto_of_box t55 t9 (bbox t55.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_55_10 : pairOK_exacto t55 t10 = true :=
  pairOK_exacto_of_box t55 t10 (bbox t55.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_55_11 : pairOK_exacto t55 t11 = true :=
  pairOK_exacto_of_box t55 t11 (bbox t55.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_55_12 : pairOK_exacto t55 t12 = true :=
  pairOK_exacto_of_box t55 t12 (bbox t55.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_55_13 : pairOK_exacto t55 t13 = true :=
  pairOK_exacto_of_box t55 t13 (bbox t55.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_55_14 : pairOK_exacto t55 t14 = true :=
  pairOK_exacto_of_box t55 t14 (bbox t55.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_55_15 : pairOK_exacto t55 t15 = true :=
  pairOK_exacto_of_box t55 t15 (bbox t55.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_55_16 : pairOK_exacto t55 t16 = true :=
  pairOK_exacto_of_box t55 t16 (bbox t55.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_55_17 : pairOK_exacto t55 t17 = true :=
  pairOK_exacto_of_box t55 t17 (bbox t55.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_55_18 : pairOK_exacto t55 t18 = true :=
  pairOK_exacto_of_box t55 t18 (bbox t55.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_55_19 : pairOK_exacto t55 t19 = true :=
  pairOK_exacto_of_box t55 t19 (bbox t55.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_55_20 : pairOK_exacto t55 t20 = true :=
  pairOK_exacto_of_box t55 t20 (bbox t55.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_55_21 : pairOK_exacto t55 t21 = true :=
  pairOK_exacto_of_box t55 t21 (bbox t55.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_55_22 : pairOK_exacto t55 t22 = true :=
  pairOK_exacto_of_box t55 t22 (bbox t55.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_55_23 : pairOK_exacto t55 t23 = true :=
  pairOK_exacto_of_box t55 t23 (bbox t55.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_55_24 : pairOK_exacto t55 t24 = true :=
  pairOK_exacto_of_box t55 t24 (bbox t55.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_55_25 : pairOK_exacto t55 t25 = true :=
  pairOK_exacto_of_box t55 t25 (bbox t55.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_55_26 : pairOK_exacto t55 t26 = true :=
  pairOK_exacto_of_box t55 t26 (bbox t55.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_55_27 : pairOK_exacto t55 t27 = true :=
  pairOK_exacto_of_box t55 t27 (bbox t55.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_55_28 : pairOK_exacto t55 t28 = true :=
  pairOK_exacto_of_box t55 t28 (bbox t55.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_55_29 : pairOK_exacto t55 t29 = true :=
  pairOK_exacto_of_box t55 t29 (bbox t55.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_55_30 : pairOK_exacto t55 t30 = true :=
  pairOK_exacto_of_box t55 t30 (bbox t55.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_55_31 : pairOK_exacto t55 t31 = true :=
  pairOK_exacto_of_box t55 t31 (bbox t55.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_55_32 : pairOK_exacto t55 t32 = true :=
  pairOK_exacto_of_box t55 t32 (bbox t55.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_55_33 : pairOK_exacto t55 t33 = true :=
  pairOK_exacto_of_box t55 t33 (bbox t55.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_55_34 : pairOK_exacto t55 t34 = true :=
  pairOK_exacto_of_box t55 t34 (bbox t55.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_55_35 : pairOK_exacto t55 t35 = true :=
  pairOK_exacto_of_box t55 t35 (bbox t55.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_55_36 : pairOK_exacto t55 t36 = true :=
  pairOK_exacto_of_box t55 t36 (bbox t55.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_55_37 : pairOK_exacto t55 t37 = true :=
  pairOK_exacto_of_box t55 t37 (bbox t55.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_55_38 : pairOK_exacto t55 t38 = true :=
  pairOK_exacto_of_box t55 t38 (bbox t55.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_55_39 : pairOK_exacto t55 t39 = true :=
  pairOK_exacto_of_box t55 t39 (bbox t55.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_55_40 : pairOK_exacto t55 t40 = true :=
  pairOK_exacto_of_box t55 t40 (bbox t55.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_55_41 : pairOK_exacto t55 t41 = true :=
  pairOK_exacto_of_box t55 t41 (bbox t55.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_55_42 : pairOK_exacto t55 t42 = true :=
  pairOK_exacto_of_box t55 t42 (bbox t55.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_55_43 : pairOK_exacto t55 t43 = true :=
  pairOK_exacto_of_box t55 t43 (bbox t55.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_55_44 : pairOK_exacto t55 t44 = true :=
  pairOK_exacto_of_box t55 t44 (bbox t55.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_55_45 : pairOK_exacto t55 t45 = true :=
  pairOK_exacto_of_box t55 t45 (bbox t55.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_55_46 : pairOK_exacto t55 t46 = true :=
  pairOK_exacto_of_box t55 t46 (bbox t55.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_55_47 : pairOK_exacto t55 t47 = true :=
  pairOK_exacto_of_box t55 t47 (bbox t55.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_55_48 : pairOK_exacto t55 t48 = true :=
  pairOK_exacto_of_box t55 t48 (bbox t55.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_55_49 : pairOK_exacto t55 t49 = true :=
  pairOK_exacto_of_box t55 t49 (bbox t55.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_55_50 : pairOK_exacto t55 t50 = true :=
  pairOK_exacto_of_box t55 t50 (bbox t55.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_55_51 : pairOK_exacto t55 t51 = true :=
  pairOK_exacto_of_box t55 t51 (bbox t55.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_55_52 : pairOK_exacto t55 t52 = true :=
  pairOK_exacto_of_edges t55 t52 (bbox t55.verts) (bbox t52.verts) rfl rfl (by
    rw [pairOK_comm, par_52_55]
    simp [colf_55_52])
theorem exacto_55_53 : pairOK_exacto t55 t53 = true :=
  pairOK_exacto_of_edges t55 t53 (bbox t55.verts) (bbox t53.verts) rfl rfl (by
    rw [pairOK_comm, par_53_55]
    simp [colf_55_53])
theorem exacto_55_54 : pairOK_exacto t55 t54 = true :=
  pairOK_exacto_of_edges t55 t54 (bbox t55.verts) (bbox t54.verts) rfl rfl (by
    rw [pairOK_comm, par_54_55]
    simp [colf_55_54])
theorem exacto_55_56 : pairOK_exacto t55 t56 = true :=
  pairOK_exacto_of_box t55 t56 (bbox t55.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_55_58 : pairOK_exacto t55 t58 = true :=
  pairOK_exacto_of_edges t55 t58 (bbox t55.verts) (bbox t58.verts) rfl rfl (by
    rw [par_55_58]
    simp [colf_55_58])
theorem exacto_55_59 : pairOK_exacto t55 t59 = true :=
  pairOK_exacto_of_edges t55 t59 (bbox t55.verts) (bbox t59.verts) rfl rfl (by
    rw [par_55_59]
    simp [colf_55_59])
theorem exacto_55_60 : pairOK_exacto t55 t60 = true :=
  pairOK_exacto_of_box t55 t60 (bbox t55.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_55_61 : pairOK_exacto t55 t61 = true :=
  pairOK_exacto_of_box t55 t61 (bbox t55.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_55_62 : pairOK_exacto t55 t62 = true :=
  pairOK_exacto_of_box t55 t62 (bbox t55.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_55_63 : pairOK_exacto t55 t63 = true :=
  pairOK_exacto_of_box t55 t63 (bbox t55.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_55_64 : pairOK_exacto t55 t64 = true :=
  pairOK_exacto_of_box t55 t64 (bbox t55.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_55_65 : pairOK_exacto t55 t65 = true :=
  pairOK_exacto_of_box t55 t65 (bbox t55.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_55_66 : pairOK_exacto t55 t66 = true :=
  pairOK_exacto_of_box t55 t66 (bbox t55.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_55_67 : pairOK_exacto t55 t67 = true :=
  pairOK_exacto_of_box t55 t67 (bbox t55.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_55_68 : pairOK_exacto t55 t68 = true :=
  pairOK_exacto_of_box t55 t68 (bbox t55.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_55_69 : pairOK_exacto t55 t69 = true :=
  pairOK_exacto_of_box t55 t69 (bbox t55.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_55_70 : pairOK_exacto t55 t70 = true :=
  pairOK_exacto_of_box t55 t70 (bbox t55.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_55_71 : pairOK_exacto t55 t71 = true :=
  pairOK_exacto_of_box t55 t71 (bbox t55.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_55_72 : pairOK_exacto t55 t72 = true :=
  pairOK_exacto_of_box t55 t72 (bbox t55.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_55_73 : pairOK_exacto t55 t73 = true :=
  pairOK_exacto_of_box t55 t73 (bbox t55.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_55_74 : pairOK_exacto t55 t74 = true :=
  pairOK_exacto_of_box t55 t74 (bbox t55.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_55_75 : pairOK_exacto t55 t75 = true :=
  pairOK_exacto_of_box t55 t75 (bbox t55.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_55_76 : pairOK_exacto t55 t76 = true :=
  pairOK_exacto_of_box t55 t76 (bbox t55.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_56_0 : pairOK_exacto t56 t0 = true :=
  pairOK_exacto_of_box t56 t0 (bbox t56.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_56_1 : pairOK_exacto t56 t1 = true :=
  pairOK_exacto_of_box t56 t1 (bbox t56.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_56_2 : pairOK_exacto t56 t2 = true :=
  pairOK_exacto_of_box t56 t2 (bbox t56.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_56_3 : pairOK_exacto t56 t3 = true :=
  pairOK_exacto_of_box t56 t3 (bbox t56.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_56_4 : pairOK_exacto t56 t4 = true :=
  pairOK_exacto_of_box t56 t4 (bbox t56.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_56_5 : pairOK_exacto t56 t5 = true :=
  pairOK_exacto_of_box t56 t5 (bbox t56.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_56_6 : pairOK_exacto t56 t6 = true :=
  pairOK_exacto_of_box t56 t6 (bbox t56.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_56_7 : pairOK_exacto t56 t7 = true :=
  pairOK_exacto_of_box t56 t7 (bbox t56.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_56_8 : pairOK_exacto t56 t8 = true :=
  pairOK_exacto_of_box t56 t8 (bbox t56.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_56_9 : pairOK_exacto t56 t9 = true :=
  pairOK_exacto_of_box t56 t9 (bbox t56.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_56_10 : pairOK_exacto t56 t10 = true :=
  pairOK_exacto_of_box t56 t10 (bbox t56.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_56_11 : pairOK_exacto t56 t11 = true :=
  pairOK_exacto_of_box t56 t11 (bbox t56.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_56_12 : pairOK_exacto t56 t12 = true :=
  pairOK_exacto_of_box t56 t12 (bbox t56.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_56_13 : pairOK_exacto t56 t13 = true :=
  pairOK_exacto_of_box t56 t13 (bbox t56.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_56_14 : pairOK_exacto t56 t14 = true :=
  pairOK_exacto_of_box t56 t14 (bbox t56.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_56_15 : pairOK_exacto t56 t15 = true :=
  pairOK_exacto_of_box t56 t15 (bbox t56.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_56_16 : pairOK_exacto t56 t16 = true :=
  pairOK_exacto_of_box t56 t16 (bbox t56.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_56_17 : pairOK_exacto t56 t17 = true :=
  pairOK_exacto_of_box t56 t17 (bbox t56.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_56_18 : pairOK_exacto t56 t18 = true :=
  pairOK_exacto_of_box t56 t18 (bbox t56.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_56_19 : pairOK_exacto t56 t19 = true :=
  pairOK_exacto_of_box t56 t19 (bbox t56.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_56_20 : pairOK_exacto t56 t20 = true :=
  pairOK_exacto_of_box t56 t20 (bbox t56.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_56_21 : pairOK_exacto t56 t21 = true :=
  pairOK_exacto_of_box t56 t21 (bbox t56.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_56_22 : pairOK_exacto t56 t22 = true :=
  pairOK_exacto_of_box t56 t22 (bbox t56.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_56_23 : pairOK_exacto t56 t23 = true :=
  pairOK_exacto_of_box t56 t23 (bbox t56.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_56_24 : pairOK_exacto t56 t24 = true :=
  pairOK_exacto_of_box t56 t24 (bbox t56.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_56_25 : pairOK_exacto t56 t25 = true :=
  pairOK_exacto_of_box t56 t25 (bbox t56.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_56_26 : pairOK_exacto t56 t26 = true :=
  pairOK_exacto_of_box t56 t26 (bbox t56.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_56_27 : pairOK_exacto t56 t27 = true :=
  pairOK_exacto_of_box t56 t27 (bbox t56.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_56_28 : pairOK_exacto t56 t28 = true :=
  pairOK_exacto_of_box t56 t28 (bbox t56.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_56_29 : pairOK_exacto t56 t29 = true :=
  pairOK_exacto_of_box t56 t29 (bbox t56.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_56_30 : pairOK_exacto t56 t30 = true :=
  pairOK_exacto_of_box t56 t30 (bbox t56.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_56_31 : pairOK_exacto t56 t31 = true :=
  pairOK_exacto_of_box t56 t31 (bbox t56.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_56_32 : pairOK_exacto t56 t32 = true :=
  pairOK_exacto_of_box t56 t32 (bbox t56.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_56_33 : pairOK_exacto t56 t33 = true :=
  pairOK_exacto_of_box t56 t33 (bbox t56.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_56_34 : pairOK_exacto t56 t34 = true :=
  pairOK_exacto_of_box t56 t34 (bbox t56.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_56_35 : pairOK_exacto t56 t35 = true :=
  pairOK_exacto_of_box t56 t35 (bbox t56.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_56_36 : pairOK_exacto t56 t36 = true :=
  pairOK_exacto_of_box t56 t36 (bbox t56.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_56_37 : pairOK_exacto t56 t37 = true :=
  pairOK_exacto_of_box t56 t37 (bbox t56.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_56_38 : pairOK_exacto t56 t38 = true :=
  pairOK_exacto_of_box t56 t38 (bbox t56.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_56_39 : pairOK_exacto t56 t39 = true :=
  pairOK_exacto_of_box t56 t39 (bbox t56.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_56_40 : pairOK_exacto t56 t40 = true :=
  pairOK_exacto_of_box t56 t40 (bbox t56.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_56_41 : pairOK_exacto t56 t41 = true :=
  pairOK_exacto_of_box t56 t41 (bbox t56.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_56_42 : pairOK_exacto t56 t42 = true :=
  pairOK_exacto_of_box t56 t42 (bbox t56.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_56_43 : pairOK_exacto t56 t43 = true :=
  pairOK_exacto_of_box t56 t43 (bbox t56.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_56_44 : pairOK_exacto t56 t44 = true :=
  pairOK_exacto_of_box t56 t44 (bbox t56.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_56_45 : pairOK_exacto t56 t45 = true :=
  pairOK_exacto_of_box t56 t45 (bbox t56.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_56_46 : pairOK_exacto t56 t46 = true :=
  pairOK_exacto_of_box t56 t46 (bbox t56.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_56_47 : pairOK_exacto t56 t47 = true :=
  pairOK_exacto_of_box t56 t47 (bbox t56.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_56_48 : pairOK_exacto t56 t48 = true :=
  pairOK_exacto_of_box t56 t48 (bbox t56.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_56_49 : pairOK_exacto t56 t49 = true :=
  pairOK_exacto_of_box t56 t49 (bbox t56.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_56_50 : pairOK_exacto t56 t50 = true :=
  pairOK_exacto_of_box t56 t50 (bbox t56.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_56_51 : pairOK_exacto t56 t51 = true :=
  pairOK_exacto_of_box t56 t51 (bbox t56.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_56_52 : pairOK_exacto t56 t52 = true :=
  pairOK_exacto_of_box t56 t52 (bbox t56.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_56_53 : pairOK_exacto t56 t53 = true :=
  pairOK_exacto_of_box t56 t53 (bbox t56.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_56_54 : pairOK_exacto t56 t54 = true :=
  pairOK_exacto_of_box t56 t54 (bbox t56.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_56_55 : pairOK_exacto t56 t55 = true :=
  pairOK_exacto_of_box t56 t55 (bbox t56.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_56_57 : pairOK_exacto t56 t57 = true :=
  pairOK_exacto_of_edges t56 t57 (bbox t56.verts) (bbox t57.verts) rfl rfl (by
    rw [par_56_57]
    simp [colf_56_57])
theorem exacto_56_58 : pairOK_exacto t56 t58 = true :=
  pairOK_exacto_of_edges t56 t58 (bbox t56.verts) (bbox t58.verts) rfl rfl (by
    rw [par_56_58]
    simp [colf_56_58])
theorem exacto_56_59 : pairOK_exacto t56 t59 = true :=
  pairOK_exacto_of_edges t56 t59 (bbox t56.verts) (bbox t59.verts) rfl rfl (by
    rw [par_56_59]
    simp [colf_56_59])
theorem exacto_56_60 : pairOK_exacto t56 t60 = true :=
  pairOK_exacto_of_edges t56 t60 (bbox t56.verts) (bbox t60.verts) rfl rfl (by
    rw [par_56_60]
    simp [colf_56_60])
theorem exacto_56_61 : pairOK_exacto t56 t61 = true :=
  pairOK_exacto_of_edges t56 t61 (bbox t56.verts) (bbox t61.verts) rfl rfl (by
    rw [par_56_61]
    simp [colf_56_61])
theorem exacto_56_62 : pairOK_exacto t56 t62 = true :=
  pairOK_exacto_of_box t56 t62 (bbox t56.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_56_63 : pairOK_exacto t56 t63 = true :=
  pairOK_exacto_of_edges t56 t63 (bbox t56.verts) (bbox t63.verts) rfl rfl (by
    rw [par_56_63]
    simp [colf_56_63])
theorem exacto_56_64 : pairOK_exacto t56 t64 = true :=
  pairOK_exacto_of_box t56 t64 (bbox t56.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_56_65 : pairOK_exacto t56 t65 = true :=
  pairOK_exacto_of_box t56 t65 (bbox t56.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_56_66 : pairOK_exacto t56 t66 = true :=
  pairOK_exacto_of_box t56 t66 (bbox t56.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_56_67 : pairOK_exacto t56 t67 = true :=
  pairOK_exacto_of_box t56 t67 (bbox t56.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_56_68 : pairOK_exacto t56 t68 = true :=
  pairOK_exacto_of_box t56 t68 (bbox t56.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_56_69 : pairOK_exacto t56 t69 = true :=
  pairOK_exacto_of_box t56 t69 (bbox t56.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_56_70 : pairOK_exacto t56 t70 = true :=
  pairOK_exacto_of_box t56 t70 (bbox t56.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_56_71 : pairOK_exacto t56 t71 = true :=
  pairOK_exacto_of_box t56 t71 (bbox t56.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_56_72 : pairOK_exacto t56 t72 = true :=
  pairOK_exacto_of_box t56 t72 (bbox t56.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_56_73 : pairOK_exacto t56 t73 = true :=
  pairOK_exacto_of_box t56 t73 (bbox t56.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_56_74 : pairOK_exacto t56 t74 = true :=
  pairOK_exacto_of_box t56 t74 (bbox t56.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_56_75 : pairOK_exacto t56 t75 = true :=
  pairOK_exacto_of_box t56 t75 (bbox t56.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_56_76 : pairOK_exacto t56 t76 = true :=
  pairOK_exacto_of_box t56 t76 (bbox t56.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_57_0 : pairOK_exacto t57 t0 = true :=
  pairOK_exacto_of_box t57 t0 (bbox t57.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_57_1 : pairOK_exacto t57 t1 = true :=
  pairOK_exacto_of_box t57 t1 (bbox t57.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_57_2 : pairOK_exacto t57 t2 = true :=
  pairOK_exacto_of_box t57 t2 (bbox t57.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_57_3 : pairOK_exacto t57 t3 = true :=
  pairOK_exacto_of_box t57 t3 (bbox t57.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_57_4 : pairOK_exacto t57 t4 = true :=
  pairOK_exacto_of_box t57 t4 (bbox t57.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_57_5 : pairOK_exacto t57 t5 = true :=
  pairOK_exacto_of_box t57 t5 (bbox t57.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_57_6 : pairOK_exacto t57 t6 = true :=
  pairOK_exacto_of_box t57 t6 (bbox t57.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_57_7 : pairOK_exacto t57 t7 = true :=
  pairOK_exacto_of_box t57 t7 (bbox t57.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_57_8 : pairOK_exacto t57 t8 = true :=
  pairOK_exacto_of_box t57 t8 (bbox t57.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_57_9 : pairOK_exacto t57 t9 = true :=
  pairOK_exacto_of_box t57 t9 (bbox t57.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_57_10 : pairOK_exacto t57 t10 = true :=
  pairOK_exacto_of_box t57 t10 (bbox t57.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_57_11 : pairOK_exacto t57 t11 = true :=
  pairOK_exacto_of_box t57 t11 (bbox t57.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_57_12 : pairOK_exacto t57 t12 = true :=
  pairOK_exacto_of_box t57 t12 (bbox t57.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_57_13 : pairOK_exacto t57 t13 = true :=
  pairOK_exacto_of_box t57 t13 (bbox t57.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_57_14 : pairOK_exacto t57 t14 = true :=
  pairOK_exacto_of_box t57 t14 (bbox t57.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_57_15 : pairOK_exacto t57 t15 = true :=
  pairOK_exacto_of_box t57 t15 (bbox t57.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_57_16 : pairOK_exacto t57 t16 = true :=
  pairOK_exacto_of_box t57 t16 (bbox t57.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_57_17 : pairOK_exacto t57 t17 = true :=
  pairOK_exacto_of_box t57 t17 (bbox t57.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_57_18 : pairOK_exacto t57 t18 = true :=
  pairOK_exacto_of_box t57 t18 (bbox t57.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_57_19 : pairOK_exacto t57 t19 = true :=
  pairOK_exacto_of_box t57 t19 (bbox t57.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_57_20 : pairOK_exacto t57 t20 = true :=
  pairOK_exacto_of_box t57 t20 (bbox t57.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_57_21 : pairOK_exacto t57 t21 = true :=
  pairOK_exacto_of_box t57 t21 (bbox t57.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_57_22 : pairOK_exacto t57 t22 = true :=
  pairOK_exacto_of_box t57 t22 (bbox t57.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_57_23 : pairOK_exacto t57 t23 = true :=
  pairOK_exacto_of_box t57 t23 (bbox t57.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_57_24 : pairOK_exacto t57 t24 = true :=
  pairOK_exacto_of_box t57 t24 (bbox t57.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_57_25 : pairOK_exacto t57 t25 = true :=
  pairOK_exacto_of_box t57 t25 (bbox t57.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_57_26 : pairOK_exacto t57 t26 = true :=
  pairOK_exacto_of_box t57 t26 (bbox t57.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_57_27 : pairOK_exacto t57 t27 = true :=
  pairOK_exacto_of_box t57 t27 (bbox t57.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_57_28 : pairOK_exacto t57 t28 = true :=
  pairOK_exacto_of_box t57 t28 (bbox t57.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_57_29 : pairOK_exacto t57 t29 = true :=
  pairOK_exacto_of_box t57 t29 (bbox t57.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_57_30 : pairOK_exacto t57 t30 = true :=
  pairOK_exacto_of_box t57 t30 (bbox t57.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_57_31 : pairOK_exacto t57 t31 = true :=
  pairOK_exacto_of_box t57 t31 (bbox t57.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_57_32 : pairOK_exacto t57 t32 = true :=
  pairOK_exacto_of_box t57 t32 (bbox t57.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_57_33 : pairOK_exacto t57 t33 = true :=
  pairOK_exacto_of_box t57 t33 (bbox t57.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_57_34 : pairOK_exacto t57 t34 = true :=
  pairOK_exacto_of_box t57 t34 (bbox t57.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_57_35 : pairOK_exacto t57 t35 = true :=
  pairOK_exacto_of_box t57 t35 (bbox t57.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_57_36 : pairOK_exacto t57 t36 = true :=
  pairOK_exacto_of_box t57 t36 (bbox t57.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_57_37 : pairOK_exacto t57 t37 = true :=
  pairOK_exacto_of_box t57 t37 (bbox t57.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_57_38 : pairOK_exacto t57 t38 = true :=
  pairOK_exacto_of_box t57 t38 (bbox t57.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_57_39 : pairOK_exacto t57 t39 = true :=
  pairOK_exacto_of_box t57 t39 (bbox t57.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_57_40 : pairOK_exacto t57 t40 = true :=
  pairOK_exacto_of_box t57 t40 (bbox t57.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_57_41 : pairOK_exacto t57 t41 = true :=
  pairOK_exacto_of_box t57 t41 (bbox t57.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_57_42 : pairOK_exacto t57 t42 = true :=
  pairOK_exacto_of_box t57 t42 (bbox t57.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_57_43 : pairOK_exacto t57 t43 = true :=
  pairOK_exacto_of_box t57 t43 (bbox t57.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_57_44 : pairOK_exacto t57 t44 = true :=
  pairOK_exacto_of_box t57 t44 (bbox t57.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_57_45 : pairOK_exacto t57 t45 = true :=
  pairOK_exacto_of_box t57 t45 (bbox t57.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_57_46 : pairOK_exacto t57 t46 = true :=
  pairOK_exacto_of_box t57 t46 (bbox t57.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_57_47 : pairOK_exacto t57 t47 = true :=
  pairOK_exacto_of_box t57 t47 (bbox t57.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_57_48 : pairOK_exacto t57 t48 = true :=
  pairOK_exacto_of_box t57 t48 (bbox t57.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_57_49 : pairOK_exacto t57 t49 = true :=
  pairOK_exacto_of_box t57 t49 (bbox t57.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_57_50 : pairOK_exacto t57 t50 = true :=
  pairOK_exacto_of_box t57 t50 (bbox t57.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_57_51 : pairOK_exacto t57 t51 = true :=
  pairOK_exacto_of_box t57 t51 (bbox t57.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_57_52 : pairOK_exacto t57 t52 = true :=
  pairOK_exacto_of_box t57 t52 (bbox t57.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_57_53 : pairOK_exacto t57 t53 = true :=
  pairOK_exacto_of_box t57 t53 (bbox t57.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_57_54 : pairOK_exacto t57 t54 = true :=
  pairOK_exacto_of_edges t57 t54 (bbox t57.verts) (bbox t54.verts) rfl rfl (by
    rw [pairOK_comm, par_54_57]
    simp [colf_57_54])
theorem exacto_57_56 : pairOK_exacto t57 t56 = true :=
  pairOK_exacto_of_edges t57 t56 (bbox t57.verts) (bbox t56.verts) rfl rfl (by
    rw [pairOK_comm, par_56_57]
    simp [colf_57_56])
theorem exacto_57_58 : pairOK_exacto t57 t58 = true :=
  pairOK_exacto_of_edges t57 t58 (bbox t57.verts) (bbox t58.verts) rfl rfl (by
    rw [par_57_58]
    simp [colf_57_58])
theorem exacto_57_59 : pairOK_exacto t57 t59 = true :=
  pairOK_exacto_of_edges t57 t59 (bbox t57.verts) (bbox t59.verts) rfl rfl (by
    rw [par_57_59]
    simp [colf_57_59])
theorem exacto_57_60 : pairOK_exacto t57 t60 = true :=
  pairOK_exacto_of_box t57 t60 (bbox t57.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_57_61 : pairOK_exacto t57 t61 = true :=
  pairOK_exacto_of_box t57 t61 (bbox t57.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_57_62 : pairOK_exacto t57 t62 = true :=
  pairOK_exacto_of_edges t57 t62 (bbox t57.verts) (bbox t62.verts) rfl rfl (by
    rw [par_57_62]
    simp [colf_57_62])
theorem exacto_57_63 : pairOK_exacto t57 t63 = true :=
  pairOK_exacto_of_edges t57 t63 (bbox t57.verts) (bbox t63.verts) rfl rfl (by
    rw [par_57_63]
    simp [colf_57_63])
theorem exacto_57_64 : pairOK_exacto t57 t64 = true :=
  pairOK_exacto_of_box t57 t64 (bbox t57.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_57_65 : pairOK_exacto t57 t65 = true :=
  pairOK_exacto_of_box t57 t65 (bbox t57.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_57_66 : pairOK_exacto t57 t66 = true :=
  pairOK_exacto_of_box t57 t66 (bbox t57.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_57_67 : pairOK_exacto t57 t67 = true :=
  pairOK_exacto_of_box t57 t67 (bbox t57.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_57_68 : pairOK_exacto t57 t68 = true :=
  pairOK_exacto_of_box t57 t68 (bbox t57.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_57_69 : pairOK_exacto t57 t69 = true :=
  pairOK_exacto_of_box t57 t69 (bbox t57.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_57_70 : pairOK_exacto t57 t70 = true :=
  pairOK_exacto_of_box t57 t70 (bbox t57.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_57_71 : pairOK_exacto t57 t71 = true :=
  pairOK_exacto_of_box t57 t71 (bbox t57.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_57_72 : pairOK_exacto t57 t72 = true :=
  pairOK_exacto_of_box t57 t72 (bbox t57.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_57_73 : pairOK_exacto t57 t73 = true :=
  pairOK_exacto_of_box t57 t73 (bbox t57.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_57_74 : pairOK_exacto t57 t74 = true :=
  pairOK_exacto_of_box t57 t74 (bbox t57.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_57_75 : pairOK_exacto t57 t75 = true :=
  pairOK_exacto_of_box t57 t75 (bbox t57.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_57_76 : pairOK_exacto t57 t76 = true :=
  pairOK_exacto_of_box t57 t76 (bbox t57.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_58_0 : pairOK_exacto t58 t0 = true :=
  pairOK_exacto_of_box t58 t0 (bbox t58.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_58_1 : pairOK_exacto t58 t1 = true :=
  pairOK_exacto_of_box t58 t1 (bbox t58.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_58_2 : pairOK_exacto t58 t2 = true :=
  pairOK_exacto_of_box t58 t2 (bbox t58.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_58_3 : pairOK_exacto t58 t3 = true :=
  pairOK_exacto_of_box t58 t3 (bbox t58.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_58_4 : pairOK_exacto t58 t4 = true :=
  pairOK_exacto_of_box t58 t4 (bbox t58.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_58_5 : pairOK_exacto t58 t5 = true :=
  pairOK_exacto_of_box t58 t5 (bbox t58.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_58_6 : pairOK_exacto t58 t6 = true :=
  pairOK_exacto_of_box t58 t6 (bbox t58.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_58_7 : pairOK_exacto t58 t7 = true :=
  pairOK_exacto_of_box t58 t7 (bbox t58.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_58_8 : pairOK_exacto t58 t8 = true :=
  pairOK_exacto_of_box t58 t8 (bbox t58.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_58_9 : pairOK_exacto t58 t9 = true :=
  pairOK_exacto_of_box t58 t9 (bbox t58.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_58_10 : pairOK_exacto t58 t10 = true :=
  pairOK_exacto_of_box t58 t10 (bbox t58.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_58_11 : pairOK_exacto t58 t11 = true :=
  pairOK_exacto_of_box t58 t11 (bbox t58.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_58_12 : pairOK_exacto t58 t12 = true :=
  pairOK_exacto_of_edges t58 t12 (bbox t58.verts) (bbox t12.verts) rfl rfl (by
    rw [pairOK_comm, par_12_58]
    simp [colf_58_12])
theorem exacto_58_13 : pairOK_exacto t58 t13 = true :=
  pairOK_exacto_of_box t58 t13 (bbox t58.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_58_14 : pairOK_exacto t58 t14 = true :=
  pairOK_exacto_of_box t58 t14 (bbox t58.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_58_15 : pairOK_exacto t58 t15 = true :=
  pairOK_exacto_of_box t58 t15 (bbox t58.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_58_16 : pairOK_exacto t58 t16 = true :=
  pairOK_exacto_of_edges t58 t16 (bbox t58.verts) (bbox t16.verts) rfl rfl (by
    rw [pairOK_comm, par_16_58]
    simp [colf_58_16])
theorem exacto_58_17 : pairOK_exacto t58 t17 = true :=
  pairOK_exacto_of_box t58 t17 (bbox t58.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_58_18 : pairOK_exacto t58 t18 = true :=
  pairOK_exacto_of_box t58 t18 (bbox t58.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_58_19 : pairOK_exacto t58 t19 = true :=
  pairOK_exacto_of_box t58 t19 (bbox t58.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_58_20 : pairOK_exacto t58 t20 = true :=
  pairOK_exacto_of_box t58 t20 (bbox t58.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_58_21 : pairOK_exacto t58 t21 = true :=
  pairOK_exacto_of_box t58 t21 (bbox t58.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_58_22 : pairOK_exacto t58 t22 = true :=
  pairOK_exacto_of_box t58 t22 (bbox t58.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_58_23 : pairOK_exacto t58 t23 = true :=
  pairOK_exacto_of_box t58 t23 (bbox t58.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_58_24 : pairOK_exacto t58 t24 = true :=
  pairOK_exacto_of_box t58 t24 (bbox t58.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_58_25 : pairOK_exacto t58 t25 = true :=
  pairOK_exacto_of_box t58 t25 (bbox t58.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_58_26 : pairOK_exacto t58 t26 = true :=
  pairOK_exacto_of_box t58 t26 (bbox t58.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_58_27 : pairOK_exacto t58 t27 = true :=
  pairOK_exacto_of_box t58 t27 (bbox t58.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_58_28 : pairOK_exacto t58 t28 = true :=
  pairOK_exacto_of_box t58 t28 (bbox t58.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_58_29 : pairOK_exacto t58 t29 = true :=
  pairOK_exacto_of_box t58 t29 (bbox t58.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_58_30 : pairOK_exacto t58 t30 = true :=
  pairOK_exacto_of_box t58 t30 (bbox t58.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_58_31 : pairOK_exacto t58 t31 = true :=
  pairOK_exacto_of_box t58 t31 (bbox t58.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_58_32 : pairOK_exacto t58 t32 = true :=
  pairOK_exacto_of_box t58 t32 (bbox t58.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_58_33 : pairOK_exacto t58 t33 = true :=
  pairOK_exacto_of_box t58 t33 (bbox t58.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_58_34 : pairOK_exacto t58 t34 = true :=
  pairOK_exacto_of_box t58 t34 (bbox t58.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_58_35 : pairOK_exacto t58 t35 = true :=
  pairOK_exacto_of_box t58 t35 (bbox t58.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_58_36 : pairOK_exacto t58 t36 = true :=
  pairOK_exacto_of_box t58 t36 (bbox t58.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_58_37 : pairOK_exacto t58 t37 = true :=
  pairOK_exacto_of_box t58 t37 (bbox t58.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_58_38 : pairOK_exacto t58 t38 = true :=
  pairOK_exacto_of_box t58 t38 (bbox t58.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_58_39 : pairOK_exacto t58 t39 = true :=
  pairOK_exacto_of_box t58 t39 (bbox t58.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_58_40 : pairOK_exacto t58 t40 = true :=
  pairOK_exacto_of_box t58 t40 (bbox t58.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_58_41 : pairOK_exacto t58 t41 = true :=
  pairOK_exacto_of_box t58 t41 (bbox t58.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_58_42 : pairOK_exacto t58 t42 = true :=
  pairOK_exacto_of_box t58 t42 (bbox t58.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_58_43 : pairOK_exacto t58 t43 = true :=
  pairOK_exacto_of_box t58 t43 (bbox t58.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_58_44 : pairOK_exacto t58 t44 = true :=
  pairOK_exacto_of_box t58 t44 (bbox t58.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_58_45 : pairOK_exacto t58 t45 = true :=
  pairOK_exacto_of_box t58 t45 (bbox t58.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_58_46 : pairOK_exacto t58 t46 = true :=
  pairOK_exacto_of_box t58 t46 (bbox t58.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_58_47 : pairOK_exacto t58 t47 = true :=
  pairOK_exacto_of_box t58 t47 (bbox t58.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_58_48 : pairOK_exacto t58 t48 = true :=
  pairOK_exacto_of_box t58 t48 (bbox t58.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_58_49 : pairOK_exacto t58 t49 = true :=
  pairOK_exacto_of_box t58 t49 (bbox t58.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_58_50 : pairOK_exacto t58 t50 = true :=
  pairOK_exacto_of_box t58 t50 (bbox t58.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_58_51 : pairOK_exacto t58 t51 = true :=
  pairOK_exacto_of_box t58 t51 (bbox t58.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_58_52 : pairOK_exacto t58 t52 = true :=
  pairOK_exacto_of_box t58 t52 (bbox t58.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_58_53 : pairOK_exacto t58 t53 = true :=
  pairOK_exacto_of_box t58 t53 (bbox t58.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_58_54 : pairOK_exacto t58 t54 = true :=
  pairOK_exacto_of_edges t58 t54 (bbox t58.verts) (bbox t54.verts) rfl rfl (by
    rw [pairOK_comm, par_54_58]
    simp [colf_58_54])
theorem exacto_58_55 : pairOK_exacto t58 t55 = true :=
  pairOK_exacto_of_edges t58 t55 (bbox t58.verts) (bbox t55.verts) rfl rfl (by
    rw [pairOK_comm, par_55_58]
    simp [colf_58_55])
theorem exacto_58_56 : pairOK_exacto t58 t56 = true :=
  pairOK_exacto_of_edges t58 t56 (bbox t58.verts) (bbox t56.verts) rfl rfl (by
    rw [pairOK_comm, par_56_58]
    simp [colf_58_56])
theorem exacto_58_57 : pairOK_exacto t58 t57 = true :=
  pairOK_exacto_of_edges t58 t57 (bbox t58.verts) (bbox t57.verts) rfl rfl (by
    rw [pairOK_comm, par_57_58]
    simp [colf_58_57])
theorem exacto_58_59 : pairOK_exacto t58 t59 = true :=
  pairOK_exacto_of_edges t58 t59 (bbox t58.verts) (bbox t59.verts) rfl rfl (by
    rw [par_58_59]
    simp [colf_58_59])
theorem exacto_58_60 : pairOK_exacto t58 t60 = true :=
  pairOK_exacto_of_box t58 t60 (bbox t58.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_58_61 : pairOK_exacto t58 t61 = true :=
  pairOK_exacto_of_edges t58 t61 (bbox t58.verts) (bbox t61.verts) rfl rfl (by
    rw [par_58_61]
    simp [colf_58_61])
theorem exacto_58_62 : pairOK_exacto t58 t62 = true :=
  pairOK_exacto_of_box t58 t62 (bbox t58.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_58_63 : pairOK_exacto t58 t63 = true :=
  pairOK_exacto_of_edges t58 t63 (bbox t58.verts) (bbox t63.verts) rfl rfl (by
    rw [par_58_63]
    simp [colf_58_63])
theorem exacto_58_64 : pairOK_exacto t58 t64 = true :=
  pairOK_exacto_of_box t58 t64 (bbox t58.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_58_65 : pairOK_exacto t58 t65 = true :=
  pairOK_exacto_of_box t58 t65 (bbox t58.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_58_66 : pairOK_exacto t58 t66 = true :=
  pairOK_exacto_of_box t58 t66 (bbox t58.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_58_67 : pairOK_exacto t58 t67 = true :=
  pairOK_exacto_of_box t58 t67 (bbox t58.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_58_68 : pairOK_exacto t58 t68 = true :=
  pairOK_exacto_of_box t58 t68 (bbox t58.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_58_69 : pairOK_exacto t58 t69 = true :=
  pairOK_exacto_of_box t58 t69 (bbox t58.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_58_70 : pairOK_exacto t58 t70 = true :=
  pairOK_exacto_of_box t58 t70 (bbox t58.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_58_71 : pairOK_exacto t58 t71 = true :=
  pairOK_exacto_of_box t58 t71 (bbox t58.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_58_72 : pairOK_exacto t58 t72 = true :=
  pairOK_exacto_of_box t58 t72 (bbox t58.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_58_73 : pairOK_exacto t58 t73 = true :=
  pairOK_exacto_of_box t58 t73 (bbox t58.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_58_74 : pairOK_exacto t58 t74 = true :=
  pairOK_exacto_of_box t58 t74 (bbox t58.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_58_75 : pairOK_exacto t58 t75 = true :=
  pairOK_exacto_of_box t58 t75 (bbox t58.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_58_76 : pairOK_exacto t58 t76 = true :=
  pairOK_exacto_of_edges t58 t76 (bbox t58.verts) (bbox t76.verts) rfl rfl (by
    rw [par_58_76]
    simp [colf_58_76])
theorem exacto_59_0 : pairOK_exacto t59 t0 = true :=
  pairOK_exacto_of_box t59 t0 (bbox t59.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_59_1 : pairOK_exacto t59 t1 = true :=
  pairOK_exacto_of_box t59 t1 (bbox t59.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_59_2 : pairOK_exacto t59 t2 = true :=
  pairOK_exacto_of_box t59 t2 (bbox t59.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_59_3 : pairOK_exacto t59 t3 = true :=
  pairOK_exacto_of_box t59 t3 (bbox t59.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_59_4 : pairOK_exacto t59 t4 = true :=
  pairOK_exacto_of_box t59 t4 (bbox t59.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_59_5 : pairOK_exacto t59 t5 = true :=
  pairOK_exacto_of_box t59 t5 (bbox t59.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_59_6 : pairOK_exacto t59 t6 = true :=
  pairOK_exacto_of_box t59 t6 (bbox t59.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_59_7 : pairOK_exacto t59 t7 = true :=
  pairOK_exacto_of_box t59 t7 (bbox t59.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_59_8 : pairOK_exacto t59 t8 = true :=
  pairOK_exacto_of_box t59 t8 (bbox t59.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_59_9 : pairOK_exacto t59 t9 = true :=
  pairOK_exacto_of_box t59 t9 (bbox t59.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_59_10 : pairOK_exacto t59 t10 = true :=
  pairOK_exacto_of_box t59 t10 (bbox t59.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_59_11 : pairOK_exacto t59 t11 = true :=
  pairOK_exacto_of_box t59 t11 (bbox t59.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_59_12 : pairOK_exacto t59 t12 = true :=
  pairOK_exacto_of_box t59 t12 (bbox t59.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_59_13 : pairOK_exacto t59 t13 = true :=
  pairOK_exacto_of_box t59 t13 (bbox t59.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_59_14 : pairOK_exacto t59 t14 = true :=
  pairOK_exacto_of_box t59 t14 (bbox t59.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_59_15 : pairOK_exacto t59 t15 = true :=
  pairOK_exacto_of_box t59 t15 (bbox t59.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_59_16 : pairOK_exacto t59 t16 = true :=
  pairOK_exacto_of_box t59 t16 (bbox t59.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_59_17 : pairOK_exacto t59 t17 = true :=
  pairOK_exacto_of_box t59 t17 (bbox t59.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_59_18 : pairOK_exacto t59 t18 = true :=
  pairOK_exacto_of_box t59 t18 (bbox t59.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_59_19 : pairOK_exacto t59 t19 = true :=
  pairOK_exacto_of_box t59 t19 (bbox t59.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_59_20 : pairOK_exacto t59 t20 = true :=
  pairOK_exacto_of_box t59 t20 (bbox t59.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_59_21 : pairOK_exacto t59 t21 = true :=
  pairOK_exacto_of_box t59 t21 (bbox t59.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_59_22 : pairOK_exacto t59 t22 = true :=
  pairOK_exacto_of_box t59 t22 (bbox t59.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_59_23 : pairOK_exacto t59 t23 = true :=
  pairOK_exacto_of_box t59 t23 (bbox t59.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_59_24 : pairOK_exacto t59 t24 = true :=
  pairOK_exacto_of_box t59 t24 (bbox t59.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_59_25 : pairOK_exacto t59 t25 = true :=
  pairOK_exacto_of_box t59 t25 (bbox t59.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_59_26 : pairOK_exacto t59 t26 = true :=
  pairOK_exacto_of_box t59 t26 (bbox t59.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_59_27 : pairOK_exacto t59 t27 = true :=
  pairOK_exacto_of_box t59 t27 (bbox t59.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_59_28 : pairOK_exacto t59 t28 = true :=
  pairOK_exacto_of_box t59 t28 (bbox t59.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_59_29 : pairOK_exacto t59 t29 = true :=
  pairOK_exacto_of_box t59 t29 (bbox t59.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_59_30 : pairOK_exacto t59 t30 = true :=
  pairOK_exacto_of_box t59 t30 (bbox t59.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_59_31 : pairOK_exacto t59 t31 = true :=
  pairOK_exacto_of_box t59 t31 (bbox t59.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_59_32 : pairOK_exacto t59 t32 = true :=
  pairOK_exacto_of_box t59 t32 (bbox t59.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_59_33 : pairOK_exacto t59 t33 = true :=
  pairOK_exacto_of_box t59 t33 (bbox t59.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_59_34 : pairOK_exacto t59 t34 = true :=
  pairOK_exacto_of_box t59 t34 (bbox t59.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_59_35 : pairOK_exacto t59 t35 = true :=
  pairOK_exacto_of_box t59 t35 (bbox t59.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_59_36 : pairOK_exacto t59 t36 = true :=
  pairOK_exacto_of_box t59 t36 (bbox t59.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_59_37 : pairOK_exacto t59 t37 = true :=
  pairOK_exacto_of_box t59 t37 (bbox t59.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_59_38 : pairOK_exacto t59 t38 = true :=
  pairOK_exacto_of_box t59 t38 (bbox t59.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_59_39 : pairOK_exacto t59 t39 = true :=
  pairOK_exacto_of_box t59 t39 (bbox t59.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_59_40 : pairOK_exacto t59 t40 = true :=
  pairOK_exacto_of_box t59 t40 (bbox t59.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_59_41 : pairOK_exacto t59 t41 = true :=
  pairOK_exacto_of_box t59 t41 (bbox t59.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_59_42 : pairOK_exacto t59 t42 = true :=
  pairOK_exacto_of_box t59 t42 (bbox t59.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_59_43 : pairOK_exacto t59 t43 = true :=
  pairOK_exacto_of_box t59 t43 (bbox t59.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_59_44 : pairOK_exacto t59 t44 = true :=
  pairOK_exacto_of_box t59 t44 (bbox t59.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_59_45 : pairOK_exacto t59 t45 = true :=
  pairOK_exacto_of_box t59 t45 (bbox t59.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_59_46 : pairOK_exacto t59 t46 = true :=
  pairOK_exacto_of_box t59 t46 (bbox t59.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_59_47 : pairOK_exacto t59 t47 = true :=
  pairOK_exacto_of_box t59 t47 (bbox t59.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_59_48 : pairOK_exacto t59 t48 = true :=
  pairOK_exacto_of_box t59 t48 (bbox t59.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_59_49 : pairOK_exacto t59 t49 = true :=
  pairOK_exacto_of_box t59 t49 (bbox t59.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_59_50 : pairOK_exacto t59 t50 = true :=
  pairOK_exacto_of_box t59 t50 (bbox t59.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_59_51 : pairOK_exacto t59 t51 = true :=
  pairOK_exacto_of_box t59 t51 (bbox t59.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_59_52 : pairOK_exacto t59 t52 = true :=
  pairOK_exacto_of_box t59 t52 (bbox t59.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_59_53 : pairOK_exacto t59 t53 = true :=
  pairOK_exacto_of_box t59 t53 (bbox t59.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_59_54 : pairOK_exacto t59 t54 = true :=
  pairOK_exacto_of_edges t59 t54 (bbox t59.verts) (bbox t54.verts) rfl rfl (by
    rw [pairOK_comm, par_54_59]
    simp [colf_59_54])
theorem exacto_59_55 : pairOK_exacto t59 t55 = true :=
  pairOK_exacto_of_edges t59 t55 (bbox t59.verts) (bbox t55.verts) rfl rfl (by
    rw [pairOK_comm, par_55_59]
    simp [colf_59_55])
theorem exacto_59_56 : pairOK_exacto t59 t56 = true :=
  pairOK_exacto_of_edges t59 t56 (bbox t59.verts) (bbox t56.verts) rfl rfl (by
    rw [pairOK_comm, par_56_59]
    simp [colf_59_56])
theorem exacto_59_57 : pairOK_exacto t59 t57 = true :=
  pairOK_exacto_of_edges t59 t57 (bbox t59.verts) (bbox t57.verts) rfl rfl (by
    rw [pairOK_comm, par_57_59]
    simp [colf_59_57])
theorem exacto_59_58 : pairOK_exacto t59 t58 = true :=
  pairOK_exacto_of_edges t59 t58 (bbox t59.verts) (bbox t58.verts) rfl rfl (by
    rw [pairOK_comm, par_58_59]
    simp [colf_59_58])
theorem exacto_59_60 : pairOK_exacto t59 t60 = true :=
  pairOK_exacto_of_box t59 t60 (bbox t59.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_59_61 : pairOK_exacto t59 t61 = true :=
  pairOK_exacto_of_edges t59 t61 (bbox t59.verts) (bbox t61.verts) rfl rfl (by
    rw [par_59_61]
    simp [colf_59_61])
theorem exacto_59_62 : pairOK_exacto t59 t62 = true :=
  pairOK_exacto_of_edges t59 t62 (bbox t59.verts) (bbox t62.verts) rfl rfl (by
    rw [par_59_62]
    simp [colf_59_62])
theorem exacto_59_63 : pairOK_exacto t59 t63 = true :=
  pairOK_exacto_of_edges t59 t63 (bbox t59.verts) (bbox t63.verts) rfl rfl (by
    rw [par_59_63]
    simp [colf_59_63])
theorem exacto_59_64 : pairOK_exacto t59 t64 = true :=
  pairOK_exacto_of_box t59 t64 (bbox t59.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_59_65 : pairOK_exacto t59 t65 = true :=
  pairOK_exacto_of_box t59 t65 (bbox t59.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_59_66 : pairOK_exacto t59 t66 = true :=
  pairOK_exacto_of_box t59 t66 (bbox t59.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_59_67 : pairOK_exacto t59 t67 = true :=
  pairOK_exacto_of_box t59 t67 (bbox t59.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_59_68 : pairOK_exacto t59 t68 = true :=
  pairOK_exacto_of_box t59 t68 (bbox t59.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_59_69 : pairOK_exacto t59 t69 = true :=
  pairOK_exacto_of_box t59 t69 (bbox t59.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_59_70 : pairOK_exacto t59 t70 = true :=
  pairOK_exacto_of_box t59 t70 (bbox t59.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_59_71 : pairOK_exacto t59 t71 = true :=
  pairOK_exacto_of_box t59 t71 (bbox t59.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_59_72 : pairOK_exacto t59 t72 = true :=
  pairOK_exacto_of_box t59 t72 (bbox t59.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_59_73 : pairOK_exacto t59 t73 = true :=
  pairOK_exacto_of_box t59 t73 (bbox t59.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_59_74 : pairOK_exacto t59 t74 = true :=
  pairOK_exacto_of_box t59 t74 (bbox t59.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_59_75 : pairOK_exacto t59 t75 = true :=
  pairOK_exacto_of_box t59 t75 (bbox t59.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_59_76 : pairOK_exacto t59 t76 = true :=
  pairOK_exacto_of_box t59 t76 (bbox t59.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_60_0 : pairOK_exacto t60 t0 = true :=
  pairOK_exacto_of_box t60 t0 (bbox t60.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_60_1 : pairOK_exacto t60 t1 = true :=
  pairOK_exacto_of_box t60 t1 (bbox t60.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_60_2 : pairOK_exacto t60 t2 = true :=
  pairOK_exacto_of_box t60 t2 (bbox t60.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_60_3 : pairOK_exacto t60 t3 = true :=
  pairOK_exacto_of_box t60 t3 (bbox t60.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_60_4 : pairOK_exacto t60 t4 = true :=
  pairOK_exacto_of_box t60 t4 (bbox t60.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_60_5 : pairOK_exacto t60 t5 = true :=
  pairOK_exacto_of_box t60 t5 (bbox t60.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_60_6 : pairOK_exacto t60 t6 = true :=
  pairOK_exacto_of_box t60 t6 (bbox t60.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_60_7 : pairOK_exacto t60 t7 = true :=
  pairOK_exacto_of_box t60 t7 (bbox t60.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_60_8 : pairOK_exacto t60 t8 = true :=
  pairOK_exacto_of_box t60 t8 (bbox t60.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_60_9 : pairOK_exacto t60 t9 = true :=
  pairOK_exacto_of_box t60 t9 (bbox t60.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_60_10 : pairOK_exacto t60 t10 = true :=
  pairOK_exacto_of_box t60 t10 (bbox t60.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_60_11 : pairOK_exacto t60 t11 = true :=
  pairOK_exacto_of_box t60 t11 (bbox t60.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_60_12 : pairOK_exacto t60 t12 = true :=
  pairOK_exacto_of_box t60 t12 (bbox t60.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_60_13 : pairOK_exacto t60 t13 = true :=
  pairOK_exacto_of_box t60 t13 (bbox t60.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_60_14 : pairOK_exacto t60 t14 = true :=
  pairOK_exacto_of_box t60 t14 (bbox t60.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_60_15 : pairOK_exacto t60 t15 = true :=
  pairOK_exacto_of_box t60 t15 (bbox t60.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_60_16 : pairOK_exacto t60 t16 = true :=
  pairOK_exacto_of_edges t60 t16 (bbox t60.verts) (bbox t16.verts) rfl rfl (by
    rw [pairOK_comm, par_16_60]
    simp [colf_60_16])
theorem exacto_60_17 : pairOK_exacto t60 t17 = true :=
  pairOK_exacto_of_box t60 t17 (bbox t60.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_60_18 : pairOK_exacto t60 t18 = true :=
  pairOK_exacto_of_box t60 t18 (bbox t60.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_60_19 : pairOK_exacto t60 t19 = true :=
  pairOK_exacto_of_box t60 t19 (bbox t60.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_60_20 : pairOK_exacto t60 t20 = true :=
  pairOK_exacto_of_box t60 t20 (bbox t60.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_60_21 : pairOK_exacto t60 t21 = true :=
  pairOK_exacto_of_box t60 t21 (bbox t60.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_60_22 : pairOK_exacto t60 t22 = true :=
  pairOK_exacto_of_box t60 t22 (bbox t60.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_60_23 : pairOK_exacto t60 t23 = true :=
  pairOK_exacto_of_box t60 t23 (bbox t60.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_60_24 : pairOK_exacto t60 t24 = true :=
  pairOK_exacto_of_box t60 t24 (bbox t60.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_60_25 : pairOK_exacto t60 t25 = true :=
  pairOK_exacto_of_box t60 t25 (bbox t60.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_60_26 : pairOK_exacto t60 t26 = true :=
  pairOK_exacto_of_box t60 t26 (bbox t60.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_60_27 : pairOK_exacto t60 t27 = true :=
  pairOK_exacto_of_box t60 t27 (bbox t60.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_60_28 : pairOK_exacto t60 t28 = true :=
  pairOK_exacto_of_box t60 t28 (bbox t60.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_60_29 : pairOK_exacto t60 t29 = true :=
  pairOK_exacto_of_box t60 t29 (bbox t60.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_60_30 : pairOK_exacto t60 t30 = true :=
  pairOK_exacto_of_box t60 t30 (bbox t60.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_60_31 : pairOK_exacto t60 t31 = true :=
  pairOK_exacto_of_box t60 t31 (bbox t60.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_60_32 : pairOK_exacto t60 t32 = true :=
  pairOK_exacto_of_box t60 t32 (bbox t60.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_60_33 : pairOK_exacto t60 t33 = true :=
  pairOK_exacto_of_box t60 t33 (bbox t60.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_60_34 : pairOK_exacto t60 t34 = true :=
  pairOK_exacto_of_box t60 t34 (bbox t60.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_60_35 : pairOK_exacto t60 t35 = true :=
  pairOK_exacto_of_box t60 t35 (bbox t60.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_60_36 : pairOK_exacto t60 t36 = true :=
  pairOK_exacto_of_box t60 t36 (bbox t60.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_60_37 : pairOK_exacto t60 t37 = true :=
  pairOK_exacto_of_box t60 t37 (bbox t60.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_60_38 : pairOK_exacto t60 t38 = true :=
  pairOK_exacto_of_box t60 t38 (bbox t60.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_60_39 : pairOK_exacto t60 t39 = true :=
  pairOK_exacto_of_box t60 t39 (bbox t60.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_60_40 : pairOK_exacto t60 t40 = true :=
  pairOK_exacto_of_box t60 t40 (bbox t60.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_60_41 : pairOK_exacto t60 t41 = true :=
  pairOK_exacto_of_box t60 t41 (bbox t60.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_60_42 : pairOK_exacto t60 t42 = true :=
  pairOK_exacto_of_box t60 t42 (bbox t60.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_60_43 : pairOK_exacto t60 t43 = true :=
  pairOK_exacto_of_box t60 t43 (bbox t60.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_60_44 : pairOK_exacto t60 t44 = true :=
  pairOK_exacto_of_box t60 t44 (bbox t60.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_60_45 : pairOK_exacto t60 t45 = true :=
  pairOK_exacto_of_box t60 t45 (bbox t60.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_60_46 : pairOK_exacto t60 t46 = true :=
  pairOK_exacto_of_box t60 t46 (bbox t60.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_60_47 : pairOK_exacto t60 t47 = true :=
  pairOK_exacto_of_box t60 t47 (bbox t60.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_60_48 : pairOK_exacto t60 t48 = true :=
  pairOK_exacto_of_box t60 t48 (bbox t60.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_60_49 : pairOK_exacto t60 t49 = true :=
  pairOK_exacto_of_box t60 t49 (bbox t60.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_60_50 : pairOK_exacto t60 t50 = true :=
  pairOK_exacto_of_box t60 t50 (bbox t60.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_60_51 : pairOK_exacto t60 t51 = true :=
  pairOK_exacto_of_box t60 t51 (bbox t60.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_60_52 : pairOK_exacto t60 t52 = true :=
  pairOK_exacto_of_box t60 t52 (bbox t60.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_60_53 : pairOK_exacto t60 t53 = true :=
  pairOK_exacto_of_box t60 t53 (bbox t60.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_60_54 : pairOK_exacto t60 t54 = true :=
  pairOK_exacto_of_box t60 t54 (bbox t60.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_60_55 : pairOK_exacto t60 t55 = true :=
  pairOK_exacto_of_box t60 t55 (bbox t60.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_60_56 : pairOK_exacto t60 t56 = true :=
  pairOK_exacto_of_edges t60 t56 (bbox t60.verts) (bbox t56.verts) rfl rfl (by
    rw [pairOK_comm, par_56_60]
    simp [colf_60_56])
theorem exacto_60_57 : pairOK_exacto t60 t57 = true :=
  pairOK_exacto_of_box t60 t57 (bbox t60.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_60_58 : pairOK_exacto t60 t58 = true :=
  pairOK_exacto_of_box t60 t58 (bbox t60.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_60_59 : pairOK_exacto t60 t59 = true :=
  pairOK_exacto_of_box t60 t59 (bbox t60.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_60_61 : pairOK_exacto t60 t61 = true :=
  pairOK_exacto_of_edges t60 t61 (bbox t60.verts) (bbox t61.verts) rfl rfl (by
    rw [par_60_61]
    simp [colf_60_61])
theorem exacto_60_62 : pairOK_exacto t60 t62 = true :=
  pairOK_exacto_of_box t60 t62 (bbox t60.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_60_63 : pairOK_exacto t60 t63 = true :=
  pairOK_exacto_of_box t60 t63 (bbox t60.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_60_64 : pairOK_exacto t60 t64 = true :=
  pairOK_exacto_of_box t60 t64 (bbox t60.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_60_65 : pairOK_exacto t60 t65 = true :=
  pairOK_exacto_of_box t60 t65 (bbox t60.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_60_66 : pairOK_exacto t60 t66 = true :=
  pairOK_exacto_of_box t60 t66 (bbox t60.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_60_67 : pairOK_exacto t60 t67 = true :=
  pairOK_exacto_of_box t60 t67 (bbox t60.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_60_68 : pairOK_exacto t60 t68 = true :=
  pairOK_exacto_of_box t60 t68 (bbox t60.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_60_69 : pairOK_exacto t60 t69 = true :=
  pairOK_exacto_of_box t60 t69 (bbox t60.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_60_70 : pairOK_exacto t60 t70 = true :=
  pairOK_exacto_of_box t60 t70 (bbox t60.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_60_71 : pairOK_exacto t60 t71 = true :=
  pairOK_exacto_of_box t60 t71 (bbox t60.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_60_72 : pairOK_exacto t60 t72 = true :=
  pairOK_exacto_of_box t60 t72 (bbox t60.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_60_73 : pairOK_exacto t60 t73 = true :=
  pairOK_exacto_of_box t60 t73 (bbox t60.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_60_74 : pairOK_exacto t60 t74 = true :=
  pairOK_exacto_of_box t60 t74 (bbox t60.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_60_75 : pairOK_exacto t60 t75 = true :=
  pairOK_exacto_of_box t60 t75 (bbox t60.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_60_76 : pairOK_exacto t60 t76 = true :=
  pairOK_exacto_of_box t60 t76 (bbox t60.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_61_0 : pairOK_exacto t61 t0 = true :=
  pairOK_exacto_of_box t61 t0 (bbox t61.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_61_1 : pairOK_exacto t61 t1 = true :=
  pairOK_exacto_of_box t61 t1 (bbox t61.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_61_2 : pairOK_exacto t61 t2 = true :=
  pairOK_exacto_of_box t61 t2 (bbox t61.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_61_3 : pairOK_exacto t61 t3 = true :=
  pairOK_exacto_of_box t61 t3 (bbox t61.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_61_4 : pairOK_exacto t61 t4 = true :=
  pairOK_exacto_of_box t61 t4 (bbox t61.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_61_5 : pairOK_exacto t61 t5 = true :=
  pairOK_exacto_of_box t61 t5 (bbox t61.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_61_6 : pairOK_exacto t61 t6 = true :=
  pairOK_exacto_of_box t61 t6 (bbox t61.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_61_7 : pairOK_exacto t61 t7 = true :=
  pairOK_exacto_of_box t61 t7 (bbox t61.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_61_8 : pairOK_exacto t61 t8 = true :=
  pairOK_exacto_of_box t61 t8 (bbox t61.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_61_9 : pairOK_exacto t61 t9 = true :=
  pairOK_exacto_of_box t61 t9 (bbox t61.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_61_10 : pairOK_exacto t61 t10 = true :=
  pairOK_exacto_of_box t61 t10 (bbox t61.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_61_11 : pairOK_exacto t61 t11 = true :=
  pairOK_exacto_of_box t61 t11 (bbox t61.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_61_12 : pairOK_exacto t61 t12 = true :=
  pairOK_exacto_of_edges t61 t12 (bbox t61.verts) (bbox t12.verts) rfl rfl (by
    rw [pairOK_comm, par_12_61]
    simp [colf_61_12])
theorem exacto_61_13 : pairOK_exacto t61 t13 = true :=
  pairOK_exacto_of_box t61 t13 (bbox t61.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_61_14 : pairOK_exacto t61 t14 = true :=
  pairOK_exacto_of_box t61 t14 (bbox t61.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_61_15 : pairOK_exacto t61 t15 = true :=
  pairOK_exacto_of_box t61 t15 (bbox t61.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_61_16 : pairOK_exacto t61 t16 = true :=
  pairOK_exacto_of_edges t61 t16 (bbox t61.verts) (bbox t16.verts) rfl rfl (by
    rw [pairOK_comm, par_16_61]
    simp [colf_61_16])
theorem exacto_61_17 : pairOK_exacto t61 t17 = true :=
  pairOK_exacto_of_box t61 t17 (bbox t61.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_61_18 : pairOK_exacto t61 t18 = true :=
  pairOK_exacto_of_box t61 t18 (bbox t61.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_61_19 : pairOK_exacto t61 t19 = true :=
  pairOK_exacto_of_box t61 t19 (bbox t61.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_61_20 : pairOK_exacto t61 t20 = true :=
  pairOK_exacto_of_box t61 t20 (bbox t61.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_61_21 : pairOK_exacto t61 t21 = true :=
  pairOK_exacto_of_box t61 t21 (bbox t61.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_61_22 : pairOK_exacto t61 t22 = true :=
  pairOK_exacto_of_box t61 t22 (bbox t61.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_61_23 : pairOK_exacto t61 t23 = true :=
  pairOK_exacto_of_box t61 t23 (bbox t61.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_61_24 : pairOK_exacto t61 t24 = true :=
  pairOK_exacto_of_box t61 t24 (bbox t61.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_61_25 : pairOK_exacto t61 t25 = true :=
  pairOK_exacto_of_box t61 t25 (bbox t61.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_61_26 : pairOK_exacto t61 t26 = true :=
  pairOK_exacto_of_box t61 t26 (bbox t61.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_61_27 : pairOK_exacto t61 t27 = true :=
  pairOK_exacto_of_box t61 t27 (bbox t61.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_61_28 : pairOK_exacto t61 t28 = true :=
  pairOK_exacto_of_box t61 t28 (bbox t61.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_61_29 : pairOK_exacto t61 t29 = true :=
  pairOK_exacto_of_box t61 t29 (bbox t61.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_61_30 : pairOK_exacto t61 t30 = true :=
  pairOK_exacto_of_box t61 t30 (bbox t61.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_61_31 : pairOK_exacto t61 t31 = true :=
  pairOK_exacto_of_box t61 t31 (bbox t61.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_61_32 : pairOK_exacto t61 t32 = true :=
  pairOK_exacto_of_box t61 t32 (bbox t61.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_61_33 : pairOK_exacto t61 t33 = true :=
  pairOK_exacto_of_box t61 t33 (bbox t61.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_61_34 : pairOK_exacto t61 t34 = true :=
  pairOK_exacto_of_box t61 t34 (bbox t61.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_61_35 : pairOK_exacto t61 t35 = true :=
  pairOK_exacto_of_box t61 t35 (bbox t61.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_61_36 : pairOK_exacto t61 t36 = true :=
  pairOK_exacto_of_box t61 t36 (bbox t61.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_61_37 : pairOK_exacto t61 t37 = true :=
  pairOK_exacto_of_box t61 t37 (bbox t61.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_61_38 : pairOK_exacto t61 t38 = true :=
  pairOK_exacto_of_box t61 t38 (bbox t61.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_61_39 : pairOK_exacto t61 t39 = true :=
  pairOK_exacto_of_box t61 t39 (bbox t61.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_61_40 : pairOK_exacto t61 t40 = true :=
  pairOK_exacto_of_box t61 t40 (bbox t61.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_61_41 : pairOK_exacto t61 t41 = true :=
  pairOK_exacto_of_box t61 t41 (bbox t61.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_61_42 : pairOK_exacto t61 t42 = true :=
  pairOK_exacto_of_box t61 t42 (bbox t61.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_61_43 : pairOK_exacto t61 t43 = true :=
  pairOK_exacto_of_box t61 t43 (bbox t61.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_61_44 : pairOK_exacto t61 t44 = true :=
  pairOK_exacto_of_box t61 t44 (bbox t61.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_61_45 : pairOK_exacto t61 t45 = true :=
  pairOK_exacto_of_box t61 t45 (bbox t61.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_61_46 : pairOK_exacto t61 t46 = true :=
  pairOK_exacto_of_box t61 t46 (bbox t61.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_61_47 : pairOK_exacto t61 t47 = true :=
  pairOK_exacto_of_box t61 t47 (bbox t61.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_61_48 : pairOK_exacto t61 t48 = true :=
  pairOK_exacto_of_box t61 t48 (bbox t61.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_61_49 : pairOK_exacto t61 t49 = true :=
  pairOK_exacto_of_box t61 t49 (bbox t61.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_61_50 : pairOK_exacto t61 t50 = true :=
  pairOK_exacto_of_box t61 t50 (bbox t61.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_61_51 : pairOK_exacto t61 t51 = true :=
  pairOK_exacto_of_box t61 t51 (bbox t61.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_61_52 : pairOK_exacto t61 t52 = true :=
  pairOK_exacto_of_box t61 t52 (bbox t61.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_61_53 : pairOK_exacto t61 t53 = true :=
  pairOK_exacto_of_box t61 t53 (bbox t61.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_61_54 : pairOK_exacto t61 t54 = true :=
  pairOK_exacto_of_box t61 t54 (bbox t61.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_61_55 : pairOK_exacto t61 t55 = true :=
  pairOK_exacto_of_box t61 t55 (bbox t61.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_61_56 : pairOK_exacto t61 t56 = true :=
  pairOK_exacto_of_edges t61 t56 (bbox t61.verts) (bbox t56.verts) rfl rfl (by
    rw [pairOK_comm, par_56_61]
    simp [colf_61_56])
theorem exacto_61_57 : pairOK_exacto t61 t57 = true :=
  pairOK_exacto_of_box t61 t57 (bbox t61.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_61_58 : pairOK_exacto t61 t58 = true :=
  pairOK_exacto_of_edges t61 t58 (bbox t61.verts) (bbox t58.verts) rfl rfl (by
    rw [pairOK_comm, par_58_61]
    simp [colf_61_58])
theorem exacto_61_59 : pairOK_exacto t61 t59 = true :=
  pairOK_exacto_of_edges t61 t59 (bbox t61.verts) (bbox t59.verts) rfl rfl (by
    rw [pairOK_comm, par_59_61]
    simp [colf_61_59])
theorem exacto_61_60 : pairOK_exacto t61 t60 = true :=
  pairOK_exacto_of_edges t61 t60 (bbox t61.verts) (bbox t60.verts) rfl rfl (by
    rw [pairOK_comm, par_60_61]
    simp [colf_61_60])
theorem exacto_61_62 : pairOK_exacto t61 t62 = true :=
  pairOK_exacto_of_box t61 t62 (bbox t61.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_61_63 : pairOK_exacto t61 t63 = true :=
  pairOK_exacto_of_box t61 t63 (bbox t61.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_61_64 : pairOK_exacto t61 t64 = true :=
  pairOK_exacto_of_box t61 t64 (bbox t61.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_61_65 : pairOK_exacto t61 t65 = true :=
  pairOK_exacto_of_box t61 t65 (bbox t61.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_61_66 : pairOK_exacto t61 t66 = true :=
  pairOK_exacto_of_box t61 t66 (bbox t61.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_61_67 : pairOK_exacto t61 t67 = true :=
  pairOK_exacto_of_box t61 t67 (bbox t61.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_61_68 : pairOK_exacto t61 t68 = true :=
  pairOK_exacto_of_box t61 t68 (bbox t61.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_61_69 : pairOK_exacto t61 t69 = true :=
  pairOK_exacto_of_box t61 t69 (bbox t61.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_61_70 : pairOK_exacto t61 t70 = true :=
  pairOK_exacto_of_box t61 t70 (bbox t61.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_61_71 : pairOK_exacto t61 t71 = true :=
  pairOK_exacto_of_box t61 t71 (bbox t61.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_61_72 : pairOK_exacto t61 t72 = true :=
  pairOK_exacto_of_box t61 t72 (bbox t61.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_61_73 : pairOK_exacto t61 t73 = true :=
  pairOK_exacto_of_box t61 t73 (bbox t61.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_61_74 : pairOK_exacto t61 t74 = true :=
  pairOK_exacto_of_box t61 t74 (bbox t61.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_61_75 : pairOK_exacto t61 t75 = true :=
  pairOK_exacto_of_box t61 t75 (bbox t61.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_61_76 : pairOK_exacto t61 t76 = true :=
  pairOK_exacto_of_edges t61 t76 (bbox t61.verts) (bbox t76.verts) rfl rfl (by
    rw [par_61_76]
    simp [colf_61_76])
theorem exacto_62_0 : pairOK_exacto t62 t0 = true :=
  pairOK_exacto_of_box t62 t0 (bbox t62.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_62_1 : pairOK_exacto t62 t1 = true :=
  pairOK_exacto_of_box t62 t1 (bbox t62.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_62_2 : pairOK_exacto t62 t2 = true :=
  pairOK_exacto_of_box t62 t2 (bbox t62.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_62_3 : pairOK_exacto t62 t3 = true :=
  pairOK_exacto_of_box t62 t3 (bbox t62.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_62_4 : pairOK_exacto t62 t4 = true :=
  pairOK_exacto_of_box t62 t4 (bbox t62.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_62_5 : pairOK_exacto t62 t5 = true :=
  pairOK_exacto_of_box t62 t5 (bbox t62.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_62_6 : pairOK_exacto t62 t6 = true :=
  pairOK_exacto_of_box t62 t6 (bbox t62.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_62_7 : pairOK_exacto t62 t7 = true :=
  pairOK_exacto_of_box t62 t7 (bbox t62.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_62_8 : pairOK_exacto t62 t8 = true :=
  pairOK_exacto_of_box t62 t8 (bbox t62.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_62_9 : pairOK_exacto t62 t9 = true :=
  pairOK_exacto_of_box t62 t9 (bbox t62.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_62_10 : pairOK_exacto t62 t10 = true :=
  pairOK_exacto_of_box t62 t10 (bbox t62.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_62_11 : pairOK_exacto t62 t11 = true :=
  pairOK_exacto_of_box t62 t11 (bbox t62.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_62_12 : pairOK_exacto t62 t12 = true :=
  pairOK_exacto_of_box t62 t12 (bbox t62.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_62_13 : pairOK_exacto t62 t13 = true :=
  pairOK_exacto_of_box t62 t13 (bbox t62.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_62_14 : pairOK_exacto t62 t14 = true :=
  pairOK_exacto_of_box t62 t14 (bbox t62.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_62_15 : pairOK_exacto t62 t15 = true :=
  pairOK_exacto_of_box t62 t15 (bbox t62.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_62_16 : pairOK_exacto t62 t16 = true :=
  pairOK_exacto_of_box t62 t16 (bbox t62.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_62_17 : pairOK_exacto t62 t17 = true :=
  pairOK_exacto_of_box t62 t17 (bbox t62.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_62_18 : pairOK_exacto t62 t18 = true :=
  pairOK_exacto_of_box t62 t18 (bbox t62.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_62_19 : pairOK_exacto t62 t19 = true :=
  pairOK_exacto_of_box t62 t19 (bbox t62.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_62_20 : pairOK_exacto t62 t20 = true :=
  pairOK_exacto_of_box t62 t20 (bbox t62.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_62_21 : pairOK_exacto t62 t21 = true :=
  pairOK_exacto_of_box t62 t21 (bbox t62.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_62_22 : pairOK_exacto t62 t22 = true :=
  pairOK_exacto_of_box t62 t22 (bbox t62.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_62_23 : pairOK_exacto t62 t23 = true :=
  pairOK_exacto_of_box t62 t23 (bbox t62.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_62_24 : pairOK_exacto t62 t24 = true :=
  pairOK_exacto_of_box t62 t24 (bbox t62.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_62_25 : pairOK_exacto t62 t25 = true :=
  pairOK_exacto_of_box t62 t25 (bbox t62.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_62_26 : pairOK_exacto t62 t26 = true :=
  pairOK_exacto_of_box t62 t26 (bbox t62.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_62_27 : pairOK_exacto t62 t27 = true :=
  pairOK_exacto_of_box t62 t27 (bbox t62.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_62_28 : pairOK_exacto t62 t28 = true :=
  pairOK_exacto_of_box t62 t28 (bbox t62.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_62_29 : pairOK_exacto t62 t29 = true :=
  pairOK_exacto_of_box t62 t29 (bbox t62.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_62_30 : pairOK_exacto t62 t30 = true :=
  pairOK_exacto_of_box t62 t30 (bbox t62.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_62_31 : pairOK_exacto t62 t31 = true :=
  pairOK_exacto_of_box t62 t31 (bbox t62.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_62_32 : pairOK_exacto t62 t32 = true :=
  pairOK_exacto_of_box t62 t32 (bbox t62.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_62_33 : pairOK_exacto t62 t33 = true :=
  pairOK_exacto_of_box t62 t33 (bbox t62.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_62_34 : pairOK_exacto t62 t34 = true :=
  pairOK_exacto_of_box t62 t34 (bbox t62.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_62_35 : pairOK_exacto t62 t35 = true :=
  pairOK_exacto_of_box t62 t35 (bbox t62.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_62_36 : pairOK_exacto t62 t36 = true :=
  pairOK_exacto_of_box t62 t36 (bbox t62.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_62_37 : pairOK_exacto t62 t37 = true :=
  pairOK_exacto_of_box t62 t37 (bbox t62.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_62_38 : pairOK_exacto t62 t38 = true :=
  pairOK_exacto_of_box t62 t38 (bbox t62.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_62_39 : pairOK_exacto t62 t39 = true :=
  pairOK_exacto_of_box t62 t39 (bbox t62.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_62_40 : pairOK_exacto t62 t40 = true :=
  pairOK_exacto_of_box t62 t40 (bbox t62.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_62_41 : pairOK_exacto t62 t41 = true :=
  pairOK_exacto_of_box t62 t41 (bbox t62.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_62_42 : pairOK_exacto t62 t42 = true :=
  pairOK_exacto_of_box t62 t42 (bbox t62.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_62_43 : pairOK_exacto t62 t43 = true :=
  pairOK_exacto_of_box t62 t43 (bbox t62.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_62_44 : pairOK_exacto t62 t44 = true :=
  pairOK_exacto_of_box t62 t44 (bbox t62.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_62_45 : pairOK_exacto t62 t45 = true :=
  pairOK_exacto_of_box t62 t45 (bbox t62.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_62_46 : pairOK_exacto t62 t46 = true :=
  pairOK_exacto_of_box t62 t46 (bbox t62.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_62_47 : pairOK_exacto t62 t47 = true :=
  pairOK_exacto_of_box t62 t47 (bbox t62.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_62_48 : pairOK_exacto t62 t48 = true :=
  pairOK_exacto_of_box t62 t48 (bbox t62.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_62_49 : pairOK_exacto t62 t49 = true :=
  pairOK_exacto_of_box t62 t49 (bbox t62.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_62_50 : pairOK_exacto t62 t50 = true :=
  pairOK_exacto_of_box t62 t50 (bbox t62.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_62_51 : pairOK_exacto t62 t51 = true :=
  pairOK_exacto_of_box t62 t51 (bbox t62.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_62_52 : pairOK_exacto t62 t52 = true :=
  pairOK_exacto_of_box t62 t52 (bbox t62.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_62_53 : pairOK_exacto t62 t53 = true :=
  pairOK_exacto_of_box t62 t53 (bbox t62.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_62_54 : pairOK_exacto t62 t54 = true :=
  pairOK_exacto_of_box t62 t54 (bbox t62.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_62_55 : pairOK_exacto t62 t55 = true :=
  pairOK_exacto_of_box t62 t55 (bbox t62.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_62_56 : pairOK_exacto t62 t56 = true :=
  pairOK_exacto_of_box t62 t56 (bbox t62.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_62_57 : pairOK_exacto t62 t57 = true :=
  pairOK_exacto_of_edges t62 t57 (bbox t62.verts) (bbox t57.verts) rfl rfl (by
    rw [pairOK_comm, par_57_62]
    simp [colf_62_57])
theorem exacto_62_58 : pairOK_exacto t62 t58 = true :=
  pairOK_exacto_of_box t62 t58 (bbox t62.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_62_59 : pairOK_exacto t62 t59 = true :=
  pairOK_exacto_of_edges t62 t59 (bbox t62.verts) (bbox t59.verts) rfl rfl (by
    rw [pairOK_comm, par_59_62]
    simp [colf_62_59])
theorem exacto_62_60 : pairOK_exacto t62 t60 = true :=
  pairOK_exacto_of_box t62 t60 (bbox t62.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_62_61 : pairOK_exacto t62 t61 = true :=
  pairOK_exacto_of_box t62 t61 (bbox t62.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_62_63 : pairOK_exacto t62 t63 = true :=
  pairOK_exacto_of_edges t62 t63 (bbox t62.verts) (bbox t63.verts) rfl rfl (by
    rw [par_62_63]
    simp [colf_62_63])
theorem exacto_62_64 : pairOK_exacto t62 t64 = true :=
  pairOK_exacto_of_box t62 t64 (bbox t62.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_62_65 : pairOK_exacto t62 t65 = true :=
  pairOK_exacto_of_edges t62 t65 (bbox t62.verts) (bbox t65.verts) rfl rfl (by
    rw [par_62_65]
    simp [colf_62_65])
theorem exacto_62_66 : pairOK_exacto t62 t66 = true :=
  pairOK_exacto_of_edges t62 t66 (bbox t62.verts) (bbox t66.verts) rfl rfl (by
    rw [par_62_66]
    simp [colf_62_66])
theorem exacto_62_67 : pairOK_exacto t62 t67 = true :=
  pairOK_exacto_of_edges t62 t67 (bbox t62.verts) (bbox t67.verts) rfl rfl (by
    rw [par_62_67]
    simp [colf_62_67])
theorem exacto_62_68 : pairOK_exacto t62 t68 = true :=
  pairOK_exacto_of_box t62 t68 (bbox t62.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_62_69 : pairOK_exacto t62 t69 = true :=
  pairOK_exacto_of_box t62 t69 (bbox t62.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_62_70 : pairOK_exacto t62 t70 = true :=
  pairOK_exacto_of_box t62 t70 (bbox t62.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_62_71 : pairOK_exacto t62 t71 = true :=
  pairOK_exacto_of_box t62 t71 (bbox t62.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_62_72 : pairOK_exacto t62 t72 = true :=
  pairOK_exacto_of_box t62 t72 (bbox t62.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_62_73 : pairOK_exacto t62 t73 = true :=
  pairOK_exacto_of_box t62 t73 (bbox t62.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_62_74 : pairOK_exacto t62 t74 = true :=
  pairOK_exacto_of_box t62 t74 (bbox t62.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_62_75 : pairOK_exacto t62 t75 = true :=
  pairOK_exacto_of_box t62 t75 (bbox t62.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_62_76 : pairOK_exacto t62 t76 = true :=
  pairOK_exacto_of_box t62 t76 (bbox t62.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_63_0 : pairOK_exacto t63 t0 = true :=
  pairOK_exacto_of_box t63 t0 (bbox t63.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_63_1 : pairOK_exacto t63 t1 = true :=
  pairOK_exacto_of_box t63 t1 (bbox t63.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_63_2 : pairOK_exacto t63 t2 = true :=
  pairOK_exacto_of_box t63 t2 (bbox t63.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_63_3 : pairOK_exacto t63 t3 = true :=
  pairOK_exacto_of_box t63 t3 (bbox t63.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_63_4 : pairOK_exacto t63 t4 = true :=
  pairOK_exacto_of_box t63 t4 (bbox t63.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_63_5 : pairOK_exacto t63 t5 = true :=
  pairOK_exacto_of_box t63 t5 (bbox t63.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_63_6 : pairOK_exacto t63 t6 = true :=
  pairOK_exacto_of_box t63 t6 (bbox t63.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_63_7 : pairOK_exacto t63 t7 = true :=
  pairOK_exacto_of_box t63 t7 (bbox t63.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_63_8 : pairOK_exacto t63 t8 = true :=
  pairOK_exacto_of_box t63 t8 (bbox t63.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_63_9 : pairOK_exacto t63 t9 = true :=
  pairOK_exacto_of_box t63 t9 (bbox t63.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_63_10 : pairOK_exacto t63 t10 = true :=
  pairOK_exacto_of_box t63 t10 (bbox t63.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_63_11 : pairOK_exacto t63 t11 = true :=
  pairOK_exacto_of_box t63 t11 (bbox t63.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_63_12 : pairOK_exacto t63 t12 = true :=
  pairOK_exacto_of_box t63 t12 (bbox t63.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_63_13 : pairOK_exacto t63 t13 = true :=
  pairOK_exacto_of_box t63 t13 (bbox t63.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_63_14 : pairOK_exacto t63 t14 = true :=
  pairOK_exacto_of_box t63 t14 (bbox t63.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_63_15 : pairOK_exacto t63 t15 = true :=
  pairOK_exacto_of_box t63 t15 (bbox t63.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_63_16 : pairOK_exacto t63 t16 = true :=
  pairOK_exacto_of_box t63 t16 (bbox t63.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_63_17 : pairOK_exacto t63 t17 = true :=
  pairOK_exacto_of_box t63 t17 (bbox t63.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_63_18 : pairOK_exacto t63 t18 = true :=
  pairOK_exacto_of_box t63 t18 (bbox t63.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_63_19 : pairOK_exacto t63 t19 = true :=
  pairOK_exacto_of_box t63 t19 (bbox t63.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_63_20 : pairOK_exacto t63 t20 = true :=
  pairOK_exacto_of_box t63 t20 (bbox t63.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_63_21 : pairOK_exacto t63 t21 = true :=
  pairOK_exacto_of_box t63 t21 (bbox t63.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_63_22 : pairOK_exacto t63 t22 = true :=
  pairOK_exacto_of_box t63 t22 (bbox t63.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_63_23 : pairOK_exacto t63 t23 = true :=
  pairOK_exacto_of_box t63 t23 (bbox t63.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_63_24 : pairOK_exacto t63 t24 = true :=
  pairOK_exacto_of_box t63 t24 (bbox t63.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_63_25 : pairOK_exacto t63 t25 = true :=
  pairOK_exacto_of_box t63 t25 (bbox t63.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_63_26 : pairOK_exacto t63 t26 = true :=
  pairOK_exacto_of_box t63 t26 (bbox t63.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_63_27 : pairOK_exacto t63 t27 = true :=
  pairOK_exacto_of_box t63 t27 (bbox t63.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_63_28 : pairOK_exacto t63 t28 = true :=
  pairOK_exacto_of_box t63 t28 (bbox t63.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_63_29 : pairOK_exacto t63 t29 = true :=
  pairOK_exacto_of_box t63 t29 (bbox t63.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_63_30 : pairOK_exacto t63 t30 = true :=
  pairOK_exacto_of_box t63 t30 (bbox t63.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_63_31 : pairOK_exacto t63 t31 = true :=
  pairOK_exacto_of_box t63 t31 (bbox t63.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_63_32 : pairOK_exacto t63 t32 = true :=
  pairOK_exacto_of_box t63 t32 (bbox t63.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_63_33 : pairOK_exacto t63 t33 = true :=
  pairOK_exacto_of_box t63 t33 (bbox t63.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_63_34 : pairOK_exacto t63 t34 = true :=
  pairOK_exacto_of_box t63 t34 (bbox t63.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_63_35 : pairOK_exacto t63 t35 = true :=
  pairOK_exacto_of_box t63 t35 (bbox t63.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_63_36 : pairOK_exacto t63 t36 = true :=
  pairOK_exacto_of_box t63 t36 (bbox t63.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_63_37 : pairOK_exacto t63 t37 = true :=
  pairOK_exacto_of_box t63 t37 (bbox t63.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_63_38 : pairOK_exacto t63 t38 = true :=
  pairOK_exacto_of_box t63 t38 (bbox t63.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_63_39 : pairOK_exacto t63 t39 = true :=
  pairOK_exacto_of_box t63 t39 (bbox t63.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_63_40 : pairOK_exacto t63 t40 = true :=
  pairOK_exacto_of_box t63 t40 (bbox t63.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_63_41 : pairOK_exacto t63 t41 = true :=
  pairOK_exacto_of_box t63 t41 (bbox t63.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_63_42 : pairOK_exacto t63 t42 = true :=
  pairOK_exacto_of_box t63 t42 (bbox t63.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_63_43 : pairOK_exacto t63 t43 = true :=
  pairOK_exacto_of_box t63 t43 (bbox t63.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_63_44 : pairOK_exacto t63 t44 = true :=
  pairOK_exacto_of_box t63 t44 (bbox t63.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_63_45 : pairOK_exacto t63 t45 = true :=
  pairOK_exacto_of_box t63 t45 (bbox t63.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_63_46 : pairOK_exacto t63 t46 = true :=
  pairOK_exacto_of_box t63 t46 (bbox t63.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_63_47 : pairOK_exacto t63 t47 = true :=
  pairOK_exacto_of_box t63 t47 (bbox t63.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_63_48 : pairOK_exacto t63 t48 = true :=
  pairOK_exacto_of_box t63 t48 (bbox t63.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_63_49 : pairOK_exacto t63 t49 = true :=
  pairOK_exacto_of_box t63 t49 (bbox t63.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_63_50 : pairOK_exacto t63 t50 = true :=
  pairOK_exacto_of_box t63 t50 (bbox t63.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_63_51 : pairOK_exacto t63 t51 = true :=
  pairOK_exacto_of_box t63 t51 (bbox t63.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_63_52 : pairOK_exacto t63 t52 = true :=
  pairOK_exacto_of_box t63 t52 (bbox t63.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_63_53 : pairOK_exacto t63 t53 = true :=
  pairOK_exacto_of_box t63 t53 (bbox t63.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_63_54 : pairOK_exacto t63 t54 = true :=
  pairOK_exacto_of_box t63 t54 (bbox t63.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_63_55 : pairOK_exacto t63 t55 = true :=
  pairOK_exacto_of_box t63 t55 (bbox t63.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_63_56 : pairOK_exacto t63 t56 = true :=
  pairOK_exacto_of_edges t63 t56 (bbox t63.verts) (bbox t56.verts) rfl rfl (by
    rw [pairOK_comm, par_56_63]
    simp [colf_63_56])
theorem exacto_63_57 : pairOK_exacto t63 t57 = true :=
  pairOK_exacto_of_edges t63 t57 (bbox t63.verts) (bbox t57.verts) rfl rfl (by
    rw [pairOK_comm, par_57_63]
    simp [colf_63_57])
theorem exacto_63_58 : pairOK_exacto t63 t58 = true :=
  pairOK_exacto_of_edges t63 t58 (bbox t63.verts) (bbox t58.verts) rfl rfl (by
    rw [pairOK_comm, par_58_63]
    simp [colf_63_58])
theorem exacto_63_59 : pairOK_exacto t63 t59 = true :=
  pairOK_exacto_of_edges t63 t59 (bbox t63.verts) (bbox t59.verts) rfl rfl (by
    rw [pairOK_comm, par_59_63]
    simp [colf_63_59])
theorem exacto_63_60 : pairOK_exacto t63 t60 = true :=
  pairOK_exacto_of_box t63 t60 (bbox t63.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_63_61 : pairOK_exacto t63 t61 = true :=
  pairOK_exacto_of_box t63 t61 (bbox t63.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_63_62 : pairOK_exacto t63 t62 = true :=
  pairOK_exacto_of_edges t63 t62 (bbox t63.verts) (bbox t62.verts) rfl rfl (by
    rw [pairOK_comm, par_62_63]
    simp [colf_63_62])
theorem exacto_63_64 : pairOK_exacto t63 t64 = true :=
  pairOK_exacto_of_box t63 t64 (bbox t63.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_63_65 : pairOK_exacto t63 t65 = true :=
  pairOK_exacto_of_edges t63 t65 (bbox t63.verts) (bbox t65.verts) rfl rfl (by
    rw [par_63_65]
    simp [colf_63_65])
theorem exacto_63_66 : pairOK_exacto t63 t66 = true :=
  pairOK_exacto_of_edges t63 t66 (bbox t63.verts) (bbox t66.verts) rfl rfl (by
    rw [par_63_66]
    simp [colf_63_66])
theorem exacto_63_67 : pairOK_exacto t63 t67 = true :=
  pairOK_exacto_of_box t63 t67 (bbox t63.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_63_68 : pairOK_exacto t63 t68 = true :=
  pairOK_exacto_of_box t63 t68 (bbox t63.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_63_69 : pairOK_exacto t63 t69 = true :=
  pairOK_exacto_of_box t63 t69 (bbox t63.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_63_70 : pairOK_exacto t63 t70 = true :=
  pairOK_exacto_of_box t63 t70 (bbox t63.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_63_71 : pairOK_exacto t63 t71 = true :=
  pairOK_exacto_of_box t63 t71 (bbox t63.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_63_72 : pairOK_exacto t63 t72 = true :=
  pairOK_exacto_of_box t63 t72 (bbox t63.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_63_73 : pairOK_exacto t63 t73 = true :=
  pairOK_exacto_of_box t63 t73 (bbox t63.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_63_74 : pairOK_exacto t63 t74 = true :=
  pairOK_exacto_of_box t63 t74 (bbox t63.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_63_75 : pairOK_exacto t63 t75 = true :=
  pairOK_exacto_of_box t63 t75 (bbox t63.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_63_76 : pairOK_exacto t63 t76 = true :=
  pairOK_exacto_of_box t63 t76 (bbox t63.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_64_0 : pairOK_exacto t64 t0 = true :=
  pairOK_exacto_of_box t64 t0 (bbox t64.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_64_1 : pairOK_exacto t64 t1 = true :=
  pairOK_exacto_of_box t64 t1 (bbox t64.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_64_2 : pairOK_exacto t64 t2 = true :=
  pairOK_exacto_of_box t64 t2 (bbox t64.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_64_3 : pairOK_exacto t64 t3 = true :=
  pairOK_exacto_of_box t64 t3 (bbox t64.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_64_4 : pairOK_exacto t64 t4 = true :=
  pairOK_exacto_of_box t64 t4 (bbox t64.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_64_5 : pairOK_exacto t64 t5 = true :=
  pairOK_exacto_of_box t64 t5 (bbox t64.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_64_6 : pairOK_exacto t64 t6 = true :=
  pairOK_exacto_of_box t64 t6 (bbox t64.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_64_7 : pairOK_exacto t64 t7 = true :=
  pairOK_exacto_of_box t64 t7 (bbox t64.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_64_8 : pairOK_exacto t64 t8 = true :=
  pairOK_exacto_of_box t64 t8 (bbox t64.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_64_9 : pairOK_exacto t64 t9 = true :=
  pairOK_exacto_of_box t64 t9 (bbox t64.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_64_10 : pairOK_exacto t64 t10 = true :=
  pairOK_exacto_of_box t64 t10 (bbox t64.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_64_11 : pairOK_exacto t64 t11 = true :=
  pairOK_exacto_of_box t64 t11 (bbox t64.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_64_12 : pairOK_exacto t64 t12 = true :=
  pairOK_exacto_of_box t64 t12 (bbox t64.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_64_13 : pairOK_exacto t64 t13 = true :=
  pairOK_exacto_of_box t64 t13 (bbox t64.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_64_14 : pairOK_exacto t64 t14 = true :=
  pairOK_exacto_of_box t64 t14 (bbox t64.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_64_15 : pairOK_exacto t64 t15 = true :=
  pairOK_exacto_of_box t64 t15 (bbox t64.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_64_16 : pairOK_exacto t64 t16 = true :=
  pairOK_exacto_of_box t64 t16 (bbox t64.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_64_17 : pairOK_exacto t64 t17 = true :=
  pairOK_exacto_of_box t64 t17 (bbox t64.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_64_18 : pairOK_exacto t64 t18 = true :=
  pairOK_exacto_of_box t64 t18 (bbox t64.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_64_19 : pairOK_exacto t64 t19 = true :=
  pairOK_exacto_of_box t64 t19 (bbox t64.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_64_20 : pairOK_exacto t64 t20 = true :=
  pairOK_exacto_of_box t64 t20 (bbox t64.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_64_21 : pairOK_exacto t64 t21 = true :=
  pairOK_exacto_of_box t64 t21 (bbox t64.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_64_22 : pairOK_exacto t64 t22 = true :=
  pairOK_exacto_of_box t64 t22 (bbox t64.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_64_23 : pairOK_exacto t64 t23 = true :=
  pairOK_exacto_of_box t64 t23 (bbox t64.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_64_24 : pairOK_exacto t64 t24 = true :=
  pairOK_exacto_of_box t64 t24 (bbox t64.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_64_25 : pairOK_exacto t64 t25 = true :=
  pairOK_exacto_of_box t64 t25 (bbox t64.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_64_26 : pairOK_exacto t64 t26 = true :=
  pairOK_exacto_of_box t64 t26 (bbox t64.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_64_27 : pairOK_exacto t64 t27 = true :=
  pairOK_exacto_of_box t64 t27 (bbox t64.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_64_28 : pairOK_exacto t64 t28 = true :=
  pairOK_exacto_of_box t64 t28 (bbox t64.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_64_29 : pairOK_exacto t64 t29 = true :=
  pairOK_exacto_of_box t64 t29 (bbox t64.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_64_30 : pairOK_exacto t64 t30 = true :=
  pairOK_exacto_of_box t64 t30 (bbox t64.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_64_31 : pairOK_exacto t64 t31 = true :=
  pairOK_exacto_of_box t64 t31 (bbox t64.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_64_32 : pairOK_exacto t64 t32 = true :=
  pairOK_exacto_of_box t64 t32 (bbox t64.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_64_33 : pairOK_exacto t64 t33 = true :=
  pairOK_exacto_of_box t64 t33 (bbox t64.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_64_34 : pairOK_exacto t64 t34 = true :=
  pairOK_exacto_of_box t64 t34 (bbox t64.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_64_35 : pairOK_exacto t64 t35 = true :=
  pairOK_exacto_of_box t64 t35 (bbox t64.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_64_36 : pairOK_exacto t64 t36 = true :=
  pairOK_exacto_of_box t64 t36 (bbox t64.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_64_37 : pairOK_exacto t64 t37 = true :=
  pairOK_exacto_of_box t64 t37 (bbox t64.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_64_38 : pairOK_exacto t64 t38 = true :=
  pairOK_exacto_of_box t64 t38 (bbox t64.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_64_39 : pairOK_exacto t64 t39 = true :=
  pairOK_exacto_of_box t64 t39 (bbox t64.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_64_40 : pairOK_exacto t64 t40 = true :=
  pairOK_exacto_of_box t64 t40 (bbox t64.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_64_41 : pairOK_exacto t64 t41 = true :=
  pairOK_exacto_of_box t64 t41 (bbox t64.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_64_42 : pairOK_exacto t64 t42 = true :=
  pairOK_exacto_of_box t64 t42 (bbox t64.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_64_43 : pairOK_exacto t64 t43 = true :=
  pairOK_exacto_of_box t64 t43 (bbox t64.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_64_44 : pairOK_exacto t64 t44 = true :=
  pairOK_exacto_of_box t64 t44 (bbox t64.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_64_45 : pairOK_exacto t64 t45 = true :=
  pairOK_exacto_of_box t64 t45 (bbox t64.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_64_46 : pairOK_exacto t64 t46 = true :=
  pairOK_exacto_of_box t64 t46 (bbox t64.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_64_47 : pairOK_exacto t64 t47 = true :=
  pairOK_exacto_of_box t64 t47 (bbox t64.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_64_48 : pairOK_exacto t64 t48 = true :=
  pairOK_exacto_of_box t64 t48 (bbox t64.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_64_49 : pairOK_exacto t64 t49 = true :=
  pairOK_exacto_of_box t64 t49 (bbox t64.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_64_50 : pairOK_exacto t64 t50 = true :=
  pairOK_exacto_of_box t64 t50 (bbox t64.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_64_51 : pairOK_exacto t64 t51 = true :=
  pairOK_exacto_of_box t64 t51 (bbox t64.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_64_52 : pairOK_exacto t64 t52 = true :=
  pairOK_exacto_of_box t64 t52 (bbox t64.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_64_53 : pairOK_exacto t64 t53 = true :=
  pairOK_exacto_of_box t64 t53 (bbox t64.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_64_54 : pairOK_exacto t64 t54 = true :=
  pairOK_exacto_of_box t64 t54 (bbox t64.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_64_55 : pairOK_exacto t64 t55 = true :=
  pairOK_exacto_of_box t64 t55 (bbox t64.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_64_56 : pairOK_exacto t64 t56 = true :=
  pairOK_exacto_of_box t64 t56 (bbox t64.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_64_57 : pairOK_exacto t64 t57 = true :=
  pairOK_exacto_of_box t64 t57 (bbox t64.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_64_58 : pairOK_exacto t64 t58 = true :=
  pairOK_exacto_of_box t64 t58 (bbox t64.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_64_59 : pairOK_exacto t64 t59 = true :=
  pairOK_exacto_of_box t64 t59 (bbox t64.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_64_60 : pairOK_exacto t64 t60 = true :=
  pairOK_exacto_of_box t64 t60 (bbox t64.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_64_61 : pairOK_exacto t64 t61 = true :=
  pairOK_exacto_of_box t64 t61 (bbox t64.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_64_62 : pairOK_exacto t64 t62 = true :=
  pairOK_exacto_of_box t64 t62 (bbox t64.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_64_63 : pairOK_exacto t64 t63 = true :=
  pairOK_exacto_of_box t64 t63 (bbox t64.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_64_65 : pairOK_exacto t64 t65 = true :=
  pairOK_exacto_of_box t64 t65 (bbox t64.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_64_66 : pairOK_exacto t64 t66 = true :=
  pairOK_exacto_of_edges t64 t66 (bbox t64.verts) (bbox t66.verts) rfl rfl (by
    rw [par_64_66]
    simp [colf_64_66])
theorem exacto_64_67 : pairOK_exacto t64 t67 = true :=
  pairOK_exacto_of_edges t64 t67 (bbox t64.verts) (bbox t67.verts) rfl rfl (by
    rw [par_64_67]
    simp [colf_64_67])
theorem exacto_64_68 : pairOK_exacto t64 t68 = true :=
  pairOK_exacto_of_edges t64 t68 (bbox t64.verts) (bbox t68.verts) rfl rfl (by
    rw [par_64_68]
    simp [colf_64_68])
theorem exacto_64_69 : pairOK_exacto t64 t69 = true :=
  pairOK_exacto_of_edges t64 t69 (bbox t64.verts) (bbox t69.verts) rfl rfl (by
    rw [par_64_69]
    simp [colf_64_69])
theorem exacto_64_70 : pairOK_exacto t64 t70 = true :=
  pairOK_exacto_of_box t64 t70 (bbox t64.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_64_71 : pairOK_exacto t64 t71 = true :=
  pairOK_exacto_of_edges t64 t71 (bbox t64.verts) (bbox t71.verts) rfl rfl (by
    rw [par_64_71]
    simp [colf_64_71])
theorem exacto_64_72 : pairOK_exacto t64 t72 = true :=
  pairOK_exacto_of_box t64 t72 (bbox t64.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_64_73 : pairOK_exacto t64 t73 = true :=
  pairOK_exacto_of_box t64 t73 (bbox t64.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_64_74 : pairOK_exacto t64 t74 = true :=
  pairOK_exacto_of_box t64 t74 (bbox t64.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_64_75 : pairOK_exacto t64 t75 = true :=
  pairOK_exacto_of_box t64 t75 (bbox t64.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_64_76 : pairOK_exacto t64 t76 = true :=
  pairOK_exacto_of_box t64 t76 (bbox t64.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_65_0 : pairOK_exacto t65 t0 = true :=
  pairOK_exacto_of_box t65 t0 (bbox t65.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_65_1 : pairOK_exacto t65 t1 = true :=
  pairOK_exacto_of_box t65 t1 (bbox t65.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_65_2 : pairOK_exacto t65 t2 = true :=
  pairOK_exacto_of_box t65 t2 (bbox t65.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_65_3 : pairOK_exacto t65 t3 = true :=
  pairOK_exacto_of_box t65 t3 (bbox t65.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_65_4 : pairOK_exacto t65 t4 = true :=
  pairOK_exacto_of_box t65 t4 (bbox t65.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_65_5 : pairOK_exacto t65 t5 = true :=
  pairOK_exacto_of_box t65 t5 (bbox t65.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_65_6 : pairOK_exacto t65 t6 = true :=
  pairOK_exacto_of_box t65 t6 (bbox t65.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_65_7 : pairOK_exacto t65 t7 = true :=
  pairOK_exacto_of_box t65 t7 (bbox t65.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_65_8 : pairOK_exacto t65 t8 = true :=
  pairOK_exacto_of_box t65 t8 (bbox t65.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_65_9 : pairOK_exacto t65 t9 = true :=
  pairOK_exacto_of_box t65 t9 (bbox t65.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_65_10 : pairOK_exacto t65 t10 = true :=
  pairOK_exacto_of_box t65 t10 (bbox t65.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_65_11 : pairOK_exacto t65 t11 = true :=
  pairOK_exacto_of_box t65 t11 (bbox t65.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_65_12 : pairOK_exacto t65 t12 = true :=
  pairOK_exacto_of_box t65 t12 (bbox t65.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_65_13 : pairOK_exacto t65 t13 = true :=
  pairOK_exacto_of_box t65 t13 (bbox t65.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_65_14 : pairOK_exacto t65 t14 = true :=
  pairOK_exacto_of_box t65 t14 (bbox t65.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_65_15 : pairOK_exacto t65 t15 = true :=
  pairOK_exacto_of_box t65 t15 (bbox t65.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_65_16 : pairOK_exacto t65 t16 = true :=
  pairOK_exacto_of_box t65 t16 (bbox t65.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_65_17 : pairOK_exacto t65 t17 = true :=
  pairOK_exacto_of_box t65 t17 (bbox t65.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_65_18 : pairOK_exacto t65 t18 = true :=
  pairOK_exacto_of_box t65 t18 (bbox t65.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_65_19 : pairOK_exacto t65 t19 = true :=
  pairOK_exacto_of_box t65 t19 (bbox t65.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_65_20 : pairOK_exacto t65 t20 = true :=
  pairOK_exacto_of_box t65 t20 (bbox t65.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_65_21 : pairOK_exacto t65 t21 = true :=
  pairOK_exacto_of_box t65 t21 (bbox t65.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_65_22 : pairOK_exacto t65 t22 = true :=
  pairOK_exacto_of_box t65 t22 (bbox t65.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_65_23 : pairOK_exacto t65 t23 = true :=
  pairOK_exacto_of_box t65 t23 (bbox t65.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_65_24 : pairOK_exacto t65 t24 = true :=
  pairOK_exacto_of_box t65 t24 (bbox t65.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_65_25 : pairOK_exacto t65 t25 = true :=
  pairOK_exacto_of_box t65 t25 (bbox t65.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_65_26 : pairOK_exacto t65 t26 = true :=
  pairOK_exacto_of_box t65 t26 (bbox t65.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_65_27 : pairOK_exacto t65 t27 = true :=
  pairOK_exacto_of_box t65 t27 (bbox t65.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_65_28 : pairOK_exacto t65 t28 = true :=
  pairOK_exacto_of_box t65 t28 (bbox t65.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_65_29 : pairOK_exacto t65 t29 = true :=
  pairOK_exacto_of_box t65 t29 (bbox t65.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_65_30 : pairOK_exacto t65 t30 = true :=
  pairOK_exacto_of_box t65 t30 (bbox t65.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_65_31 : pairOK_exacto t65 t31 = true :=
  pairOK_exacto_of_box t65 t31 (bbox t65.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_65_32 : pairOK_exacto t65 t32 = true :=
  pairOK_exacto_of_box t65 t32 (bbox t65.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_65_33 : pairOK_exacto t65 t33 = true :=
  pairOK_exacto_of_box t65 t33 (bbox t65.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_65_34 : pairOK_exacto t65 t34 = true :=
  pairOK_exacto_of_box t65 t34 (bbox t65.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_65_35 : pairOK_exacto t65 t35 = true :=
  pairOK_exacto_of_box t65 t35 (bbox t65.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_65_36 : pairOK_exacto t65 t36 = true :=
  pairOK_exacto_of_box t65 t36 (bbox t65.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_65_37 : pairOK_exacto t65 t37 = true :=
  pairOK_exacto_of_box t65 t37 (bbox t65.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_65_38 : pairOK_exacto t65 t38 = true :=
  pairOK_exacto_of_box t65 t38 (bbox t65.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_65_39 : pairOK_exacto t65 t39 = true :=
  pairOK_exacto_of_box t65 t39 (bbox t65.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_65_40 : pairOK_exacto t65 t40 = true :=
  pairOK_exacto_of_box t65 t40 (bbox t65.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_65_41 : pairOK_exacto t65 t41 = true :=
  pairOK_exacto_of_box t65 t41 (bbox t65.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_65_42 : pairOK_exacto t65 t42 = true :=
  pairOK_exacto_of_box t65 t42 (bbox t65.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_65_43 : pairOK_exacto t65 t43 = true :=
  pairOK_exacto_of_box t65 t43 (bbox t65.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_65_44 : pairOK_exacto t65 t44 = true :=
  pairOK_exacto_of_box t65 t44 (bbox t65.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_65_45 : pairOK_exacto t65 t45 = true :=
  pairOK_exacto_of_box t65 t45 (bbox t65.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_65_46 : pairOK_exacto t65 t46 = true :=
  pairOK_exacto_of_box t65 t46 (bbox t65.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_65_47 : pairOK_exacto t65 t47 = true :=
  pairOK_exacto_of_box t65 t47 (bbox t65.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_65_48 : pairOK_exacto t65 t48 = true :=
  pairOK_exacto_of_box t65 t48 (bbox t65.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_65_49 : pairOK_exacto t65 t49 = true :=
  pairOK_exacto_of_box t65 t49 (bbox t65.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_65_50 : pairOK_exacto t65 t50 = true :=
  pairOK_exacto_of_box t65 t50 (bbox t65.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_65_51 : pairOK_exacto t65 t51 = true :=
  pairOK_exacto_of_box t65 t51 (bbox t65.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_65_52 : pairOK_exacto t65 t52 = true :=
  pairOK_exacto_of_box t65 t52 (bbox t65.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_65_53 : pairOK_exacto t65 t53 = true :=
  pairOK_exacto_of_box t65 t53 (bbox t65.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_65_54 : pairOK_exacto t65 t54 = true :=
  pairOK_exacto_of_box t65 t54 (bbox t65.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_65_55 : pairOK_exacto t65 t55 = true :=
  pairOK_exacto_of_box t65 t55 (bbox t65.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_65_56 : pairOK_exacto t65 t56 = true :=
  pairOK_exacto_of_box t65 t56 (bbox t65.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_65_57 : pairOK_exacto t65 t57 = true :=
  pairOK_exacto_of_box t65 t57 (bbox t65.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_65_58 : pairOK_exacto t65 t58 = true :=
  pairOK_exacto_of_box t65 t58 (bbox t65.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_65_59 : pairOK_exacto t65 t59 = true :=
  pairOK_exacto_of_box t65 t59 (bbox t65.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_65_60 : pairOK_exacto t65 t60 = true :=
  pairOK_exacto_of_box t65 t60 (bbox t65.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_65_61 : pairOK_exacto t65 t61 = true :=
  pairOK_exacto_of_box t65 t61 (bbox t65.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_65_62 : pairOK_exacto t65 t62 = true :=
  pairOK_exacto_of_edges t65 t62 (bbox t65.verts) (bbox t62.verts) rfl rfl (by
    rw [pairOK_comm, par_62_65]
    simp [colf_65_62])
theorem exacto_65_63 : pairOK_exacto t65 t63 = true :=
  pairOK_exacto_of_edges t65 t63 (bbox t65.verts) (bbox t63.verts) rfl rfl (by
    rw [pairOK_comm, par_63_65]
    simp [colf_65_63])
theorem exacto_65_64 : pairOK_exacto t65 t64 = true :=
  pairOK_exacto_of_box t65 t64 (bbox t65.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_65_66 : pairOK_exacto t65 t66 = true :=
  pairOK_exacto_of_edges t65 t66 (bbox t65.verts) (bbox t66.verts) rfl rfl (by
    rw [par_65_66]
    simp [colf_65_66])
theorem exacto_65_67 : pairOK_exacto t65 t67 = true :=
  pairOK_exacto_of_edges t65 t67 (bbox t65.verts) (bbox t67.verts) rfl rfl (by
    rw [par_65_67]
    simp [colf_65_67])
theorem exacto_65_68 : pairOK_exacto t65 t68 = true :=
  pairOK_exacto_of_box t65 t68 (bbox t65.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_65_69 : pairOK_exacto t65 t69 = true :=
  pairOK_exacto_of_box t65 t69 (bbox t65.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_65_70 : pairOK_exacto t65 t70 = true :=
  pairOK_exacto_of_edges t65 t70 (bbox t65.verts) (bbox t70.verts) rfl rfl (by
    rw [par_65_70]
    simp [colf_65_70])
theorem exacto_65_71 : pairOK_exacto t65 t71 = true :=
  pairOK_exacto_of_edges t65 t71 (bbox t65.verts) (bbox t71.verts) rfl rfl (by
    rw [par_65_71]
    simp [colf_65_71])
theorem exacto_65_72 : pairOK_exacto t65 t72 = true :=
  pairOK_exacto_of_box t65 t72 (bbox t65.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_65_73 : pairOK_exacto t65 t73 = true :=
  pairOK_exacto_of_box t65 t73 (bbox t65.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_65_74 : pairOK_exacto t65 t74 = true :=
  pairOK_exacto_of_box t65 t74 (bbox t65.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_65_75 : pairOK_exacto t65 t75 = true :=
  pairOK_exacto_of_box t65 t75 (bbox t65.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_65_76 : pairOK_exacto t65 t76 = true :=
  pairOK_exacto_of_box t65 t76 (bbox t65.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_66_0 : pairOK_exacto t66 t0 = true :=
  pairOK_exacto_of_box t66 t0 (bbox t66.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_66_1 : pairOK_exacto t66 t1 = true :=
  pairOK_exacto_of_box t66 t1 (bbox t66.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_66_2 : pairOK_exacto t66 t2 = true :=
  pairOK_exacto_of_box t66 t2 (bbox t66.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_66_3 : pairOK_exacto t66 t3 = true :=
  pairOK_exacto_of_box t66 t3 (bbox t66.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_66_4 : pairOK_exacto t66 t4 = true :=
  pairOK_exacto_of_box t66 t4 (bbox t66.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_66_5 : pairOK_exacto t66 t5 = true :=
  pairOK_exacto_of_box t66 t5 (bbox t66.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_66_6 : pairOK_exacto t66 t6 = true :=
  pairOK_exacto_of_box t66 t6 (bbox t66.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_66_7 : pairOK_exacto t66 t7 = true :=
  pairOK_exacto_of_box t66 t7 (bbox t66.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_66_8 : pairOK_exacto t66 t8 = true :=
  pairOK_exacto_of_box t66 t8 (bbox t66.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_66_9 : pairOK_exacto t66 t9 = true :=
  pairOK_exacto_of_box t66 t9 (bbox t66.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_66_10 : pairOK_exacto t66 t10 = true :=
  pairOK_exacto_of_box t66 t10 (bbox t66.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_66_11 : pairOK_exacto t66 t11 = true :=
  pairOK_exacto_of_box t66 t11 (bbox t66.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_66_12 : pairOK_exacto t66 t12 = true :=
  pairOK_exacto_of_box t66 t12 (bbox t66.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_66_13 : pairOK_exacto t66 t13 = true :=
  pairOK_exacto_of_box t66 t13 (bbox t66.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_66_14 : pairOK_exacto t66 t14 = true :=
  pairOK_exacto_of_box t66 t14 (bbox t66.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_66_15 : pairOK_exacto t66 t15 = true :=
  pairOK_exacto_of_box t66 t15 (bbox t66.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_66_16 : pairOK_exacto t66 t16 = true :=
  pairOK_exacto_of_box t66 t16 (bbox t66.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_66_17 : pairOK_exacto t66 t17 = true :=
  pairOK_exacto_of_box t66 t17 (bbox t66.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_66_18 : pairOK_exacto t66 t18 = true :=
  pairOK_exacto_of_box t66 t18 (bbox t66.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_66_19 : pairOK_exacto t66 t19 = true :=
  pairOK_exacto_of_box t66 t19 (bbox t66.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_66_20 : pairOK_exacto t66 t20 = true :=
  pairOK_exacto_of_box t66 t20 (bbox t66.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_66_21 : pairOK_exacto t66 t21 = true :=
  pairOK_exacto_of_box t66 t21 (bbox t66.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_66_22 : pairOK_exacto t66 t22 = true :=
  pairOK_exacto_of_box t66 t22 (bbox t66.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_66_23 : pairOK_exacto t66 t23 = true :=
  pairOK_exacto_of_box t66 t23 (bbox t66.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_66_24 : pairOK_exacto t66 t24 = true :=
  pairOK_exacto_of_box t66 t24 (bbox t66.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_66_25 : pairOK_exacto t66 t25 = true :=
  pairOK_exacto_of_box t66 t25 (bbox t66.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_66_26 : pairOK_exacto t66 t26 = true :=
  pairOK_exacto_of_box t66 t26 (bbox t66.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_66_27 : pairOK_exacto t66 t27 = true :=
  pairOK_exacto_of_box t66 t27 (bbox t66.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_66_28 : pairOK_exacto t66 t28 = true :=
  pairOK_exacto_of_box t66 t28 (bbox t66.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_66_29 : pairOK_exacto t66 t29 = true :=
  pairOK_exacto_of_box t66 t29 (bbox t66.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_66_30 : pairOK_exacto t66 t30 = true :=
  pairOK_exacto_of_box t66 t30 (bbox t66.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_66_31 : pairOK_exacto t66 t31 = true :=
  pairOK_exacto_of_box t66 t31 (bbox t66.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_66_32 : pairOK_exacto t66 t32 = true :=
  pairOK_exacto_of_box t66 t32 (bbox t66.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_66_33 : pairOK_exacto t66 t33 = true :=
  pairOK_exacto_of_box t66 t33 (bbox t66.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_66_34 : pairOK_exacto t66 t34 = true :=
  pairOK_exacto_of_box t66 t34 (bbox t66.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_66_35 : pairOK_exacto t66 t35 = true :=
  pairOK_exacto_of_box t66 t35 (bbox t66.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_66_36 : pairOK_exacto t66 t36 = true :=
  pairOK_exacto_of_box t66 t36 (bbox t66.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_66_37 : pairOK_exacto t66 t37 = true :=
  pairOK_exacto_of_box t66 t37 (bbox t66.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_66_38 : pairOK_exacto t66 t38 = true :=
  pairOK_exacto_of_box t66 t38 (bbox t66.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_66_39 : pairOK_exacto t66 t39 = true :=
  pairOK_exacto_of_box t66 t39 (bbox t66.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_66_40 : pairOK_exacto t66 t40 = true :=
  pairOK_exacto_of_box t66 t40 (bbox t66.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_66_41 : pairOK_exacto t66 t41 = true :=
  pairOK_exacto_of_box t66 t41 (bbox t66.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_66_42 : pairOK_exacto t66 t42 = true :=
  pairOK_exacto_of_box t66 t42 (bbox t66.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_66_43 : pairOK_exacto t66 t43 = true :=
  pairOK_exacto_of_box t66 t43 (bbox t66.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_66_44 : pairOK_exacto t66 t44 = true :=
  pairOK_exacto_of_box t66 t44 (bbox t66.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_66_45 : pairOK_exacto t66 t45 = true :=
  pairOK_exacto_of_box t66 t45 (bbox t66.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_66_46 : pairOK_exacto t66 t46 = true :=
  pairOK_exacto_of_box t66 t46 (bbox t66.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_66_47 : pairOK_exacto t66 t47 = true :=
  pairOK_exacto_of_box t66 t47 (bbox t66.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_66_48 : pairOK_exacto t66 t48 = true :=
  pairOK_exacto_of_box t66 t48 (bbox t66.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_66_49 : pairOK_exacto t66 t49 = true :=
  pairOK_exacto_of_box t66 t49 (bbox t66.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_66_50 : pairOK_exacto t66 t50 = true :=
  pairOK_exacto_of_box t66 t50 (bbox t66.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_66_51 : pairOK_exacto t66 t51 = true :=
  pairOK_exacto_of_box t66 t51 (bbox t66.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_66_52 : pairOK_exacto t66 t52 = true :=
  pairOK_exacto_of_box t66 t52 (bbox t66.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_66_53 : pairOK_exacto t66 t53 = true :=
  pairOK_exacto_of_box t66 t53 (bbox t66.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_66_54 : pairOK_exacto t66 t54 = true :=
  pairOK_exacto_of_box t66 t54 (bbox t66.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_66_55 : pairOK_exacto t66 t55 = true :=
  pairOK_exacto_of_box t66 t55 (bbox t66.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_66_56 : pairOK_exacto t66 t56 = true :=
  pairOK_exacto_of_box t66 t56 (bbox t66.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_66_57 : pairOK_exacto t66 t57 = true :=
  pairOK_exacto_of_box t66 t57 (bbox t66.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_66_58 : pairOK_exacto t66 t58 = true :=
  pairOK_exacto_of_box t66 t58 (bbox t66.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_66_59 : pairOK_exacto t66 t59 = true :=
  pairOK_exacto_of_box t66 t59 (bbox t66.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_66_60 : pairOK_exacto t66 t60 = true :=
  pairOK_exacto_of_box t66 t60 (bbox t66.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_66_61 : pairOK_exacto t66 t61 = true :=
  pairOK_exacto_of_box t66 t61 (bbox t66.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_66_62 : pairOK_exacto t66 t62 = true :=
  pairOK_exacto_of_edges t66 t62 (bbox t66.verts) (bbox t62.verts) rfl rfl (by
    rw [pairOK_comm, par_62_66]
    simp [colf_66_62])
theorem exacto_66_63 : pairOK_exacto t66 t63 = true :=
  pairOK_exacto_of_edges t66 t63 (bbox t66.verts) (bbox t63.verts) rfl rfl (by
    rw [pairOK_comm, par_63_66]
    simp [colf_66_63])
theorem exacto_66_64 : pairOK_exacto t66 t64 = true :=
  pairOK_exacto_of_edges t66 t64 (bbox t66.verts) (bbox t64.verts) rfl rfl (by
    rw [pairOK_comm, par_64_66]
    simp [colf_66_64])
theorem exacto_66_65 : pairOK_exacto t66 t65 = true :=
  pairOK_exacto_of_edges t66 t65 (bbox t66.verts) (bbox t65.verts) rfl rfl (by
    rw [pairOK_comm, par_65_66]
    simp [colf_66_65])
theorem exacto_66_67 : pairOK_exacto t66 t67 = true :=
  pairOK_exacto_of_edges t66 t67 (bbox t66.verts) (bbox t67.verts) rfl rfl (by
    rw [par_66_67]
    simp [colf_66_67])
theorem exacto_66_68 : pairOK_exacto t66 t68 = true :=
  pairOK_exacto_of_edges t66 t68 (bbox t66.verts) (bbox t68.verts) rfl rfl (by
    rw [par_66_68]
    simp [colf_66_68])
theorem exacto_66_69 : pairOK_exacto t66 t69 = true :=
  pairOK_exacto_of_edges t66 t69 (bbox t66.verts) (bbox t69.verts) rfl rfl (by
    rw [par_66_69]
    simp [colf_66_69])
theorem exacto_66_70 : pairOK_exacto t66 t70 = true :=
  pairOK_exacto_of_box t66 t70 (bbox t66.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_66_71 : pairOK_exacto t66 t71 = true :=
  pairOK_exacto_of_box t66 t71 (bbox t66.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_66_72 : pairOK_exacto t66 t72 = true :=
  pairOK_exacto_of_box t66 t72 (bbox t66.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_66_73 : pairOK_exacto t66 t73 = true :=
  pairOK_exacto_of_box t66 t73 (bbox t66.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_66_74 : pairOK_exacto t66 t74 = true :=
  pairOK_exacto_of_box t66 t74 (bbox t66.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_66_75 : pairOK_exacto t66 t75 = true :=
  pairOK_exacto_of_box t66 t75 (bbox t66.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_66_76 : pairOK_exacto t66 t76 = true :=
  pairOK_exacto_of_box t66 t76 (bbox t66.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_67_0 : pairOK_exacto t67 t0 = true :=
  pairOK_exacto_of_box t67 t0 (bbox t67.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_67_1 : pairOK_exacto t67 t1 = true :=
  pairOK_exacto_of_box t67 t1 (bbox t67.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_67_2 : pairOK_exacto t67 t2 = true :=
  pairOK_exacto_of_box t67 t2 (bbox t67.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_67_3 : pairOK_exacto t67 t3 = true :=
  pairOK_exacto_of_box t67 t3 (bbox t67.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_67_4 : pairOK_exacto t67 t4 = true :=
  pairOK_exacto_of_box t67 t4 (bbox t67.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_67_5 : pairOK_exacto t67 t5 = true :=
  pairOK_exacto_of_box t67 t5 (bbox t67.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_67_6 : pairOK_exacto t67 t6 = true :=
  pairOK_exacto_of_box t67 t6 (bbox t67.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_67_7 : pairOK_exacto t67 t7 = true :=
  pairOK_exacto_of_box t67 t7 (bbox t67.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_67_8 : pairOK_exacto t67 t8 = true :=
  pairOK_exacto_of_box t67 t8 (bbox t67.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_67_9 : pairOK_exacto t67 t9 = true :=
  pairOK_exacto_of_box t67 t9 (bbox t67.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_67_10 : pairOK_exacto t67 t10 = true :=
  pairOK_exacto_of_box t67 t10 (bbox t67.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_67_11 : pairOK_exacto t67 t11 = true :=
  pairOK_exacto_of_box t67 t11 (bbox t67.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_67_12 : pairOK_exacto t67 t12 = true :=
  pairOK_exacto_of_box t67 t12 (bbox t67.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_67_13 : pairOK_exacto t67 t13 = true :=
  pairOK_exacto_of_box t67 t13 (bbox t67.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_67_14 : pairOK_exacto t67 t14 = true :=
  pairOK_exacto_of_box t67 t14 (bbox t67.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_67_15 : pairOK_exacto t67 t15 = true :=
  pairOK_exacto_of_box t67 t15 (bbox t67.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_67_16 : pairOK_exacto t67 t16 = true :=
  pairOK_exacto_of_box t67 t16 (bbox t67.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_67_17 : pairOK_exacto t67 t17 = true :=
  pairOK_exacto_of_box t67 t17 (bbox t67.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_67_18 : pairOK_exacto t67 t18 = true :=
  pairOK_exacto_of_box t67 t18 (bbox t67.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_67_19 : pairOK_exacto t67 t19 = true :=
  pairOK_exacto_of_box t67 t19 (bbox t67.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_67_20 : pairOK_exacto t67 t20 = true :=
  pairOK_exacto_of_box t67 t20 (bbox t67.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_67_21 : pairOK_exacto t67 t21 = true :=
  pairOK_exacto_of_box t67 t21 (bbox t67.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_67_22 : pairOK_exacto t67 t22 = true :=
  pairOK_exacto_of_box t67 t22 (bbox t67.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_67_23 : pairOK_exacto t67 t23 = true :=
  pairOK_exacto_of_box t67 t23 (bbox t67.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_67_24 : pairOK_exacto t67 t24 = true :=
  pairOK_exacto_of_box t67 t24 (bbox t67.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_67_25 : pairOK_exacto t67 t25 = true :=
  pairOK_exacto_of_box t67 t25 (bbox t67.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_67_26 : pairOK_exacto t67 t26 = true :=
  pairOK_exacto_of_box t67 t26 (bbox t67.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_67_27 : pairOK_exacto t67 t27 = true :=
  pairOK_exacto_of_box t67 t27 (bbox t67.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_67_28 : pairOK_exacto t67 t28 = true :=
  pairOK_exacto_of_box t67 t28 (bbox t67.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_67_29 : pairOK_exacto t67 t29 = true :=
  pairOK_exacto_of_box t67 t29 (bbox t67.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_67_30 : pairOK_exacto t67 t30 = true :=
  pairOK_exacto_of_box t67 t30 (bbox t67.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_67_31 : pairOK_exacto t67 t31 = true :=
  pairOK_exacto_of_box t67 t31 (bbox t67.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_67_32 : pairOK_exacto t67 t32 = true :=
  pairOK_exacto_of_box t67 t32 (bbox t67.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_67_33 : pairOK_exacto t67 t33 = true :=
  pairOK_exacto_of_box t67 t33 (bbox t67.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_67_34 : pairOK_exacto t67 t34 = true :=
  pairOK_exacto_of_box t67 t34 (bbox t67.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_67_35 : pairOK_exacto t67 t35 = true :=
  pairOK_exacto_of_box t67 t35 (bbox t67.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_67_36 : pairOK_exacto t67 t36 = true :=
  pairOK_exacto_of_box t67 t36 (bbox t67.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_67_37 : pairOK_exacto t67 t37 = true :=
  pairOK_exacto_of_box t67 t37 (bbox t67.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_67_38 : pairOK_exacto t67 t38 = true :=
  pairOK_exacto_of_box t67 t38 (bbox t67.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_67_39 : pairOK_exacto t67 t39 = true :=
  pairOK_exacto_of_box t67 t39 (bbox t67.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_67_40 : pairOK_exacto t67 t40 = true :=
  pairOK_exacto_of_box t67 t40 (bbox t67.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_67_41 : pairOK_exacto t67 t41 = true :=
  pairOK_exacto_of_box t67 t41 (bbox t67.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_67_42 : pairOK_exacto t67 t42 = true :=
  pairOK_exacto_of_box t67 t42 (bbox t67.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_67_43 : pairOK_exacto t67 t43 = true :=
  pairOK_exacto_of_box t67 t43 (bbox t67.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_67_44 : pairOK_exacto t67 t44 = true :=
  pairOK_exacto_of_box t67 t44 (bbox t67.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_67_45 : pairOK_exacto t67 t45 = true :=
  pairOK_exacto_of_box t67 t45 (bbox t67.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_67_46 : pairOK_exacto t67 t46 = true :=
  pairOK_exacto_of_box t67 t46 (bbox t67.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_67_47 : pairOK_exacto t67 t47 = true :=
  pairOK_exacto_of_box t67 t47 (bbox t67.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_67_48 : pairOK_exacto t67 t48 = true :=
  pairOK_exacto_of_box t67 t48 (bbox t67.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_67_49 : pairOK_exacto t67 t49 = true :=
  pairOK_exacto_of_box t67 t49 (bbox t67.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_67_50 : pairOK_exacto t67 t50 = true :=
  pairOK_exacto_of_box t67 t50 (bbox t67.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_67_51 : pairOK_exacto t67 t51 = true :=
  pairOK_exacto_of_box t67 t51 (bbox t67.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_67_52 : pairOK_exacto t67 t52 = true :=
  pairOK_exacto_of_box t67 t52 (bbox t67.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_67_53 : pairOK_exacto t67 t53 = true :=
  pairOK_exacto_of_box t67 t53 (bbox t67.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_67_54 : pairOK_exacto t67 t54 = true :=
  pairOK_exacto_of_box t67 t54 (bbox t67.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_67_55 : pairOK_exacto t67 t55 = true :=
  pairOK_exacto_of_box t67 t55 (bbox t67.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_67_56 : pairOK_exacto t67 t56 = true :=
  pairOK_exacto_of_box t67 t56 (bbox t67.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_67_57 : pairOK_exacto t67 t57 = true :=
  pairOK_exacto_of_box t67 t57 (bbox t67.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_67_58 : pairOK_exacto t67 t58 = true :=
  pairOK_exacto_of_box t67 t58 (bbox t67.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_67_59 : pairOK_exacto t67 t59 = true :=
  pairOK_exacto_of_box t67 t59 (bbox t67.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_67_60 : pairOK_exacto t67 t60 = true :=
  pairOK_exacto_of_box t67 t60 (bbox t67.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_67_61 : pairOK_exacto t67 t61 = true :=
  pairOK_exacto_of_box t67 t61 (bbox t67.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_67_62 : pairOK_exacto t67 t62 = true :=
  pairOK_exacto_of_edges t67 t62 (bbox t67.verts) (bbox t62.verts) rfl rfl (by
    rw [pairOK_comm, par_62_67]
    simp [colf_67_62])
theorem exacto_67_63 : pairOK_exacto t67 t63 = true :=
  pairOK_exacto_of_box t67 t63 (bbox t67.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_67_64 : pairOK_exacto t67 t64 = true :=
  pairOK_exacto_of_edges t67 t64 (bbox t67.verts) (bbox t64.verts) rfl rfl (by
    rw [pairOK_comm, par_64_67]
    simp [colf_67_64])
theorem exacto_67_65 : pairOK_exacto t67 t65 = true :=
  pairOK_exacto_of_edges t67 t65 (bbox t67.verts) (bbox t65.verts) rfl rfl (by
    rw [pairOK_comm, par_65_67]
    simp [colf_67_65])
theorem exacto_67_66 : pairOK_exacto t67 t66 = true :=
  pairOK_exacto_of_edges t67 t66 (bbox t67.verts) (bbox t66.verts) rfl rfl (by
    rw [pairOK_comm, par_66_67]
    simp [colf_67_66])
theorem exacto_67_68 : pairOK_exacto t67 t68 = true :=
  pairOK_exacto_of_edges t67 t68 (bbox t67.verts) (bbox t68.verts) rfl rfl (by
    rw [par_67_68]
    simp [colf_67_68])
theorem exacto_67_69 : pairOK_exacto t67 t69 = true :=
  pairOK_exacto_of_edges t67 t69 (bbox t67.verts) (bbox t69.verts) rfl rfl (by
    rw [par_67_69]
    simp [colf_67_69])
theorem exacto_67_70 : pairOK_exacto t67 t70 = true :=
  pairOK_exacto_of_edges t67 t70 (bbox t67.verts) (bbox t70.verts) rfl rfl (by
    rw [par_67_70]
    simp [colf_67_70])
theorem exacto_67_71 : pairOK_exacto t67 t71 = true :=
  pairOK_exacto_of_edges t67 t71 (bbox t67.verts) (bbox t71.verts) rfl rfl (by
    rw [par_67_71]
    simp [colf_67_71])
theorem exacto_67_72 : pairOK_exacto t67 t72 = true :=
  pairOK_exacto_of_box t67 t72 (bbox t67.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_67_73 : pairOK_exacto t67 t73 = true :=
  pairOK_exacto_of_box t67 t73 (bbox t67.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_67_74 : pairOK_exacto t67 t74 = true :=
  pairOK_exacto_of_box t67 t74 (bbox t67.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_67_75 : pairOK_exacto t67 t75 = true :=
  pairOK_exacto_of_box t67 t75 (bbox t67.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_67_76 : pairOK_exacto t67 t76 = true :=
  pairOK_exacto_of_box t67 t76 (bbox t67.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_68_0 : pairOK_exacto t68 t0 = true :=
  pairOK_exacto_of_box t68 t0 (bbox t68.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_68_1 : pairOK_exacto t68 t1 = true :=
  pairOK_exacto_of_box t68 t1 (bbox t68.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_68_2 : pairOK_exacto t68 t2 = true :=
  pairOK_exacto_of_box t68 t2 (bbox t68.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_68_3 : pairOK_exacto t68 t3 = true :=
  pairOK_exacto_of_box t68 t3 (bbox t68.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_68_4 : pairOK_exacto t68 t4 = true :=
  pairOK_exacto_of_box t68 t4 (bbox t68.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_68_5 : pairOK_exacto t68 t5 = true :=
  pairOK_exacto_of_box t68 t5 (bbox t68.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_68_6 : pairOK_exacto t68 t6 = true :=
  pairOK_exacto_of_box t68 t6 (bbox t68.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_68_7 : pairOK_exacto t68 t7 = true :=
  pairOK_exacto_of_box t68 t7 (bbox t68.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_68_8 : pairOK_exacto t68 t8 = true :=
  pairOK_exacto_of_box t68 t8 (bbox t68.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_68_9 : pairOK_exacto t68 t9 = true :=
  pairOK_exacto_of_box t68 t9 (bbox t68.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_68_10 : pairOK_exacto t68 t10 = true :=
  pairOK_exacto_of_box t68 t10 (bbox t68.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_68_11 : pairOK_exacto t68 t11 = true :=
  pairOK_exacto_of_box t68 t11 (bbox t68.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_68_12 : pairOK_exacto t68 t12 = true :=
  pairOK_exacto_of_box t68 t12 (bbox t68.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_68_13 : pairOK_exacto t68 t13 = true :=
  pairOK_exacto_of_box t68 t13 (bbox t68.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_68_14 : pairOK_exacto t68 t14 = true :=
  pairOK_exacto_of_box t68 t14 (bbox t68.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_68_15 : pairOK_exacto t68 t15 = true :=
  pairOK_exacto_of_box t68 t15 (bbox t68.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_68_16 : pairOK_exacto t68 t16 = true :=
  pairOK_exacto_of_box t68 t16 (bbox t68.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_68_17 : pairOK_exacto t68 t17 = true :=
  pairOK_exacto_of_box t68 t17 (bbox t68.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_68_18 : pairOK_exacto t68 t18 = true :=
  pairOK_exacto_of_box t68 t18 (bbox t68.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_68_19 : pairOK_exacto t68 t19 = true :=
  pairOK_exacto_of_box t68 t19 (bbox t68.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_68_20 : pairOK_exacto t68 t20 = true :=
  pairOK_exacto_of_box t68 t20 (bbox t68.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_68_21 : pairOK_exacto t68 t21 = true :=
  pairOK_exacto_of_box t68 t21 (bbox t68.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_68_22 : pairOK_exacto t68 t22 = true :=
  pairOK_exacto_of_box t68 t22 (bbox t68.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_68_23 : pairOK_exacto t68 t23 = true :=
  pairOK_exacto_of_box t68 t23 (bbox t68.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_68_24 : pairOK_exacto t68 t24 = true :=
  pairOK_exacto_of_box t68 t24 (bbox t68.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_68_25 : pairOK_exacto t68 t25 = true :=
  pairOK_exacto_of_box t68 t25 (bbox t68.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_68_26 : pairOK_exacto t68 t26 = true :=
  pairOK_exacto_of_box t68 t26 (bbox t68.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_68_27 : pairOK_exacto t68 t27 = true :=
  pairOK_exacto_of_box t68 t27 (bbox t68.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_68_28 : pairOK_exacto t68 t28 = true :=
  pairOK_exacto_of_box t68 t28 (bbox t68.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_68_29 : pairOK_exacto t68 t29 = true :=
  pairOK_exacto_of_box t68 t29 (bbox t68.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_68_30 : pairOK_exacto t68 t30 = true :=
  pairOK_exacto_of_box t68 t30 (bbox t68.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_68_31 : pairOK_exacto t68 t31 = true :=
  pairOK_exacto_of_box t68 t31 (bbox t68.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_68_32 : pairOK_exacto t68 t32 = true :=
  pairOK_exacto_of_box t68 t32 (bbox t68.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_68_33 : pairOK_exacto t68 t33 = true :=
  pairOK_exacto_of_box t68 t33 (bbox t68.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_68_34 : pairOK_exacto t68 t34 = true :=
  pairOK_exacto_of_box t68 t34 (bbox t68.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_68_35 : pairOK_exacto t68 t35 = true :=
  pairOK_exacto_of_box t68 t35 (bbox t68.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_68_36 : pairOK_exacto t68 t36 = true :=
  pairOK_exacto_of_box t68 t36 (bbox t68.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_68_37 : pairOK_exacto t68 t37 = true :=
  pairOK_exacto_of_box t68 t37 (bbox t68.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_68_38 : pairOK_exacto t68 t38 = true :=
  pairOK_exacto_of_box t68 t38 (bbox t68.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_68_39 : pairOK_exacto t68 t39 = true :=
  pairOK_exacto_of_box t68 t39 (bbox t68.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_68_40 : pairOK_exacto t68 t40 = true :=
  pairOK_exacto_of_box t68 t40 (bbox t68.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_68_41 : pairOK_exacto t68 t41 = true :=
  pairOK_exacto_of_box t68 t41 (bbox t68.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_68_42 : pairOK_exacto t68 t42 = true :=
  pairOK_exacto_of_box t68 t42 (bbox t68.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_68_43 : pairOK_exacto t68 t43 = true :=
  pairOK_exacto_of_box t68 t43 (bbox t68.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_68_44 : pairOK_exacto t68 t44 = true :=
  pairOK_exacto_of_box t68 t44 (bbox t68.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_68_45 : pairOK_exacto t68 t45 = true :=
  pairOK_exacto_of_box t68 t45 (bbox t68.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_68_46 : pairOK_exacto t68 t46 = true :=
  pairOK_exacto_of_box t68 t46 (bbox t68.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_68_47 : pairOK_exacto t68 t47 = true :=
  pairOK_exacto_of_box t68 t47 (bbox t68.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_68_48 : pairOK_exacto t68 t48 = true :=
  pairOK_exacto_of_box t68 t48 (bbox t68.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_68_49 : pairOK_exacto t68 t49 = true :=
  pairOK_exacto_of_box t68 t49 (bbox t68.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_68_50 : pairOK_exacto t68 t50 = true :=
  pairOK_exacto_of_box t68 t50 (bbox t68.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_68_51 : pairOK_exacto t68 t51 = true :=
  pairOK_exacto_of_box t68 t51 (bbox t68.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_68_52 : pairOK_exacto t68 t52 = true :=
  pairOK_exacto_of_box t68 t52 (bbox t68.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_68_53 : pairOK_exacto t68 t53 = true :=
  pairOK_exacto_of_box t68 t53 (bbox t68.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_68_54 : pairOK_exacto t68 t54 = true :=
  pairOK_exacto_of_box t68 t54 (bbox t68.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_68_55 : pairOK_exacto t68 t55 = true :=
  pairOK_exacto_of_box t68 t55 (bbox t68.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_68_56 : pairOK_exacto t68 t56 = true :=
  pairOK_exacto_of_box t68 t56 (bbox t68.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_68_57 : pairOK_exacto t68 t57 = true :=
  pairOK_exacto_of_box t68 t57 (bbox t68.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_68_58 : pairOK_exacto t68 t58 = true :=
  pairOK_exacto_of_box t68 t58 (bbox t68.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_68_59 : pairOK_exacto t68 t59 = true :=
  pairOK_exacto_of_box t68 t59 (bbox t68.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_68_60 : pairOK_exacto t68 t60 = true :=
  pairOK_exacto_of_box t68 t60 (bbox t68.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_68_61 : pairOK_exacto t68 t61 = true :=
  pairOK_exacto_of_box t68 t61 (bbox t68.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_68_62 : pairOK_exacto t68 t62 = true :=
  pairOK_exacto_of_box t68 t62 (bbox t68.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_68_63 : pairOK_exacto t68 t63 = true :=
  pairOK_exacto_of_box t68 t63 (bbox t68.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_68_64 : pairOK_exacto t68 t64 = true :=
  pairOK_exacto_of_edges t68 t64 (bbox t68.verts) (bbox t64.verts) rfl rfl (by
    rw [pairOK_comm, par_64_68]
    simp [colf_68_64])
theorem exacto_68_65 : pairOK_exacto t68 t65 = true :=
  pairOK_exacto_of_box t68 t65 (bbox t68.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_68_66 : pairOK_exacto t68 t66 = true :=
  pairOK_exacto_of_edges t68 t66 (bbox t68.verts) (bbox t66.verts) rfl rfl (by
    rw [pairOK_comm, par_66_68]
    simp [colf_68_66])
theorem exacto_68_67 : pairOK_exacto t68 t67 = true :=
  pairOK_exacto_of_edges t68 t67 (bbox t68.verts) (bbox t67.verts) rfl rfl (by
    rw [pairOK_comm, par_67_68]
    simp [colf_68_67])
theorem exacto_68_69 : pairOK_exacto t68 t69 = true :=
  pairOK_exacto_of_edges t68 t69 (bbox t68.verts) (bbox t69.verts) rfl rfl (by
    rw [par_68_69]
    simp [colf_68_69])
theorem exacto_68_70 : pairOK_exacto t68 t70 = true :=
  pairOK_exacto_of_box t68 t70 (bbox t68.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_68_71 : pairOK_exacto t68 t71 = true :=
  pairOK_exacto_of_box t68 t71 (bbox t68.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_68_72 : pairOK_exacto t68 t72 = true :=
  pairOK_exacto_of_box t68 t72 (bbox t68.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_68_73 : pairOK_exacto t68 t73 = true :=
  pairOK_exacto_of_box t68 t73 (bbox t68.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_68_74 : pairOK_exacto t68 t74 = true :=
  pairOK_exacto_of_box t68 t74 (bbox t68.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_68_75 : pairOK_exacto t68 t75 = true :=
  pairOK_exacto_of_box t68 t75 (bbox t68.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_68_76 : pairOK_exacto t68 t76 = true :=
  pairOK_exacto_of_box t68 t76 (bbox t68.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_69_0 : pairOK_exacto t69 t0 = true :=
  pairOK_exacto_of_box t69 t0 (bbox t69.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_69_1 : pairOK_exacto t69 t1 = true :=
  pairOK_exacto_of_box t69 t1 (bbox t69.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_69_2 : pairOK_exacto t69 t2 = true :=
  pairOK_exacto_of_box t69 t2 (bbox t69.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_69_3 : pairOK_exacto t69 t3 = true :=
  pairOK_exacto_of_box t69 t3 (bbox t69.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_69_4 : pairOK_exacto t69 t4 = true :=
  pairOK_exacto_of_box t69 t4 (bbox t69.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_69_5 : pairOK_exacto t69 t5 = true :=
  pairOK_exacto_of_box t69 t5 (bbox t69.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_69_6 : pairOK_exacto t69 t6 = true :=
  pairOK_exacto_of_box t69 t6 (bbox t69.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_69_7 : pairOK_exacto t69 t7 = true :=
  pairOK_exacto_of_box t69 t7 (bbox t69.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_69_8 : pairOK_exacto t69 t8 = true :=
  pairOK_exacto_of_box t69 t8 (bbox t69.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_69_9 : pairOK_exacto t69 t9 = true :=
  pairOK_exacto_of_box t69 t9 (bbox t69.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_69_10 : pairOK_exacto t69 t10 = true :=
  pairOK_exacto_of_box t69 t10 (bbox t69.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_69_11 : pairOK_exacto t69 t11 = true :=
  pairOK_exacto_of_box t69 t11 (bbox t69.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_69_12 : pairOK_exacto t69 t12 = true :=
  pairOK_exacto_of_box t69 t12 (bbox t69.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_69_13 : pairOK_exacto t69 t13 = true :=
  pairOK_exacto_of_box t69 t13 (bbox t69.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_69_14 : pairOK_exacto t69 t14 = true :=
  pairOK_exacto_of_box t69 t14 (bbox t69.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_69_15 : pairOK_exacto t69 t15 = true :=
  pairOK_exacto_of_box t69 t15 (bbox t69.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_69_16 : pairOK_exacto t69 t16 = true :=
  pairOK_exacto_of_box t69 t16 (bbox t69.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_69_17 : pairOK_exacto t69 t17 = true :=
  pairOK_exacto_of_box t69 t17 (bbox t69.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_69_18 : pairOK_exacto t69 t18 = true :=
  pairOK_exacto_of_box t69 t18 (bbox t69.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_69_19 : pairOK_exacto t69 t19 = true :=
  pairOK_exacto_of_box t69 t19 (bbox t69.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_69_20 : pairOK_exacto t69 t20 = true :=
  pairOK_exacto_of_box t69 t20 (bbox t69.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_69_21 : pairOK_exacto t69 t21 = true :=
  pairOK_exacto_of_box t69 t21 (bbox t69.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_69_22 : pairOK_exacto t69 t22 = true :=
  pairOK_exacto_of_box t69 t22 (bbox t69.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_69_23 : pairOK_exacto t69 t23 = true :=
  pairOK_exacto_of_box t69 t23 (bbox t69.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_69_24 : pairOK_exacto t69 t24 = true :=
  pairOK_exacto_of_box t69 t24 (bbox t69.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_69_25 : pairOK_exacto t69 t25 = true :=
  pairOK_exacto_of_box t69 t25 (bbox t69.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_69_26 : pairOK_exacto t69 t26 = true :=
  pairOK_exacto_of_box t69 t26 (bbox t69.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_69_27 : pairOK_exacto t69 t27 = true :=
  pairOK_exacto_of_box t69 t27 (bbox t69.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_69_28 : pairOK_exacto t69 t28 = true :=
  pairOK_exacto_of_box t69 t28 (bbox t69.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_69_29 : pairOK_exacto t69 t29 = true :=
  pairOK_exacto_of_box t69 t29 (bbox t69.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_69_30 : pairOK_exacto t69 t30 = true :=
  pairOK_exacto_of_box t69 t30 (bbox t69.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_69_31 : pairOK_exacto t69 t31 = true :=
  pairOK_exacto_of_box t69 t31 (bbox t69.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_69_32 : pairOK_exacto t69 t32 = true :=
  pairOK_exacto_of_box t69 t32 (bbox t69.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_69_33 : pairOK_exacto t69 t33 = true :=
  pairOK_exacto_of_box t69 t33 (bbox t69.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_69_34 : pairOK_exacto t69 t34 = true :=
  pairOK_exacto_of_box t69 t34 (bbox t69.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_69_35 : pairOK_exacto t69 t35 = true :=
  pairOK_exacto_of_box t69 t35 (bbox t69.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_69_36 : pairOK_exacto t69 t36 = true :=
  pairOK_exacto_of_box t69 t36 (bbox t69.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_69_37 : pairOK_exacto t69 t37 = true :=
  pairOK_exacto_of_box t69 t37 (bbox t69.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_69_38 : pairOK_exacto t69 t38 = true :=
  pairOK_exacto_of_box t69 t38 (bbox t69.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_69_39 : pairOK_exacto t69 t39 = true :=
  pairOK_exacto_of_box t69 t39 (bbox t69.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_69_40 : pairOK_exacto t69 t40 = true :=
  pairOK_exacto_of_box t69 t40 (bbox t69.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_69_41 : pairOK_exacto t69 t41 = true :=
  pairOK_exacto_of_box t69 t41 (bbox t69.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_69_42 : pairOK_exacto t69 t42 = true :=
  pairOK_exacto_of_box t69 t42 (bbox t69.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_69_43 : pairOK_exacto t69 t43 = true :=
  pairOK_exacto_of_box t69 t43 (bbox t69.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_69_44 : pairOK_exacto t69 t44 = true :=
  pairOK_exacto_of_box t69 t44 (bbox t69.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_69_45 : pairOK_exacto t69 t45 = true :=
  pairOK_exacto_of_box t69 t45 (bbox t69.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_69_46 : pairOK_exacto t69 t46 = true :=
  pairOK_exacto_of_box t69 t46 (bbox t69.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_69_47 : pairOK_exacto t69 t47 = true :=
  pairOK_exacto_of_box t69 t47 (bbox t69.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_69_48 : pairOK_exacto t69 t48 = true :=
  pairOK_exacto_of_box t69 t48 (bbox t69.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_69_49 : pairOK_exacto t69 t49 = true :=
  pairOK_exacto_of_box t69 t49 (bbox t69.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_69_50 : pairOK_exacto t69 t50 = true :=
  pairOK_exacto_of_box t69 t50 (bbox t69.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_69_51 : pairOK_exacto t69 t51 = true :=
  pairOK_exacto_of_box t69 t51 (bbox t69.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_69_52 : pairOK_exacto t69 t52 = true :=
  pairOK_exacto_of_box t69 t52 (bbox t69.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_69_53 : pairOK_exacto t69 t53 = true :=
  pairOK_exacto_of_box t69 t53 (bbox t69.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_69_54 : pairOK_exacto t69 t54 = true :=
  pairOK_exacto_of_box t69 t54 (bbox t69.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_69_55 : pairOK_exacto t69 t55 = true :=
  pairOK_exacto_of_box t69 t55 (bbox t69.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_69_56 : pairOK_exacto t69 t56 = true :=
  pairOK_exacto_of_box t69 t56 (bbox t69.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_69_57 : pairOK_exacto t69 t57 = true :=
  pairOK_exacto_of_box t69 t57 (bbox t69.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_69_58 : pairOK_exacto t69 t58 = true :=
  pairOK_exacto_of_box t69 t58 (bbox t69.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_69_59 : pairOK_exacto t69 t59 = true :=
  pairOK_exacto_of_box t69 t59 (bbox t69.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_69_60 : pairOK_exacto t69 t60 = true :=
  pairOK_exacto_of_box t69 t60 (bbox t69.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_69_61 : pairOK_exacto t69 t61 = true :=
  pairOK_exacto_of_box t69 t61 (bbox t69.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_69_62 : pairOK_exacto t69 t62 = true :=
  pairOK_exacto_of_box t69 t62 (bbox t69.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_69_63 : pairOK_exacto t69 t63 = true :=
  pairOK_exacto_of_box t69 t63 (bbox t69.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_69_64 : pairOK_exacto t69 t64 = true :=
  pairOK_exacto_of_edges t69 t64 (bbox t69.verts) (bbox t64.verts) rfl rfl (by
    rw [pairOK_comm, par_64_69]
    simp [colf_69_64])
theorem exacto_69_65 : pairOK_exacto t69 t65 = true :=
  pairOK_exacto_of_box t69 t65 (bbox t69.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_69_66 : pairOK_exacto t69 t66 = true :=
  pairOK_exacto_of_edges t69 t66 (bbox t69.verts) (bbox t66.verts) rfl rfl (by
    rw [pairOK_comm, par_66_69]
    simp [colf_69_66])
theorem exacto_69_67 : pairOK_exacto t69 t67 = true :=
  pairOK_exacto_of_edges t69 t67 (bbox t69.verts) (bbox t67.verts) rfl rfl (by
    rw [pairOK_comm, par_67_69]
    simp [colf_69_67])
theorem exacto_69_68 : pairOK_exacto t69 t68 = true :=
  pairOK_exacto_of_edges t69 t68 (bbox t69.verts) (bbox t68.verts) rfl rfl (by
    rw [pairOK_comm, par_68_69]
    simp [colf_69_68])
theorem exacto_69_70 : pairOK_exacto t69 t70 = true :=
  pairOK_exacto_of_box t69 t70 (bbox t69.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_69_71 : pairOK_exacto t69 t71 = true :=
  pairOK_exacto_of_box t69 t71 (bbox t69.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_69_72 : pairOK_exacto t69 t72 = true :=
  pairOK_exacto_of_box t69 t72 (bbox t69.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_69_73 : pairOK_exacto t69 t73 = true :=
  pairOK_exacto_of_box t69 t73 (bbox t69.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_69_74 : pairOK_exacto t69 t74 = true :=
  pairOK_exacto_of_box t69 t74 (bbox t69.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_69_75 : pairOK_exacto t69 t75 = true :=
  pairOK_exacto_of_box t69 t75 (bbox t69.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_69_76 : pairOK_exacto t69 t76 = true :=
  pairOK_exacto_of_box t69 t76 (bbox t69.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_70_0 : pairOK_exacto t70 t0 = true :=
  pairOK_exacto_of_box t70 t0 (bbox t70.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_70_1 : pairOK_exacto t70 t1 = true :=
  pairOK_exacto_of_box t70 t1 (bbox t70.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_70_2 : pairOK_exacto t70 t2 = true :=
  pairOK_exacto_of_box t70 t2 (bbox t70.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_70_3 : pairOK_exacto t70 t3 = true :=
  pairOK_exacto_of_box t70 t3 (bbox t70.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_70_4 : pairOK_exacto t70 t4 = true :=
  pairOK_exacto_of_box t70 t4 (bbox t70.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_70_5 : pairOK_exacto t70 t5 = true :=
  pairOK_exacto_of_box t70 t5 (bbox t70.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_70_6 : pairOK_exacto t70 t6 = true :=
  pairOK_exacto_of_box t70 t6 (bbox t70.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_70_7 : pairOK_exacto t70 t7 = true :=
  pairOK_exacto_of_box t70 t7 (bbox t70.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_70_8 : pairOK_exacto t70 t8 = true :=
  pairOK_exacto_of_box t70 t8 (bbox t70.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_70_9 : pairOK_exacto t70 t9 = true :=
  pairOK_exacto_of_box t70 t9 (bbox t70.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_70_10 : pairOK_exacto t70 t10 = true :=
  pairOK_exacto_of_box t70 t10 (bbox t70.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_70_11 : pairOK_exacto t70 t11 = true :=
  pairOK_exacto_of_box t70 t11 (bbox t70.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_70_12 : pairOK_exacto t70 t12 = true :=
  pairOK_exacto_of_box t70 t12 (bbox t70.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_70_13 : pairOK_exacto t70 t13 = true :=
  pairOK_exacto_of_box t70 t13 (bbox t70.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_70_14 : pairOK_exacto t70 t14 = true :=
  pairOK_exacto_of_box t70 t14 (bbox t70.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_70_15 : pairOK_exacto t70 t15 = true :=
  pairOK_exacto_of_box t70 t15 (bbox t70.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_70_16 : pairOK_exacto t70 t16 = true :=
  pairOK_exacto_of_box t70 t16 (bbox t70.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_70_17 : pairOK_exacto t70 t17 = true :=
  pairOK_exacto_of_box t70 t17 (bbox t70.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_70_18 : pairOK_exacto t70 t18 = true :=
  pairOK_exacto_of_box t70 t18 (bbox t70.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_70_19 : pairOK_exacto t70 t19 = true :=
  pairOK_exacto_of_box t70 t19 (bbox t70.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_70_20 : pairOK_exacto t70 t20 = true :=
  pairOK_exacto_of_box t70 t20 (bbox t70.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_70_21 : pairOK_exacto t70 t21 = true :=
  pairOK_exacto_of_box t70 t21 (bbox t70.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_70_22 : pairOK_exacto t70 t22 = true :=
  pairOK_exacto_of_box t70 t22 (bbox t70.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_70_23 : pairOK_exacto t70 t23 = true :=
  pairOK_exacto_of_box t70 t23 (bbox t70.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_70_24 : pairOK_exacto t70 t24 = true :=
  pairOK_exacto_of_box t70 t24 (bbox t70.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_70_25 : pairOK_exacto t70 t25 = true :=
  pairOK_exacto_of_box t70 t25 (bbox t70.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_70_26 : pairOK_exacto t70 t26 = true :=
  pairOK_exacto_of_box t70 t26 (bbox t70.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_70_27 : pairOK_exacto t70 t27 = true :=
  pairOK_exacto_of_box t70 t27 (bbox t70.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_70_28 : pairOK_exacto t70 t28 = true :=
  pairOK_exacto_of_box t70 t28 (bbox t70.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_70_29 : pairOK_exacto t70 t29 = true :=
  pairOK_exacto_of_box t70 t29 (bbox t70.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_70_30 : pairOK_exacto t70 t30 = true :=
  pairOK_exacto_of_box t70 t30 (bbox t70.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_70_31 : pairOK_exacto t70 t31 = true :=
  pairOK_exacto_of_box t70 t31 (bbox t70.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_70_32 : pairOK_exacto t70 t32 = true :=
  pairOK_exacto_of_box t70 t32 (bbox t70.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_70_33 : pairOK_exacto t70 t33 = true :=
  pairOK_exacto_of_box t70 t33 (bbox t70.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_70_34 : pairOK_exacto t70 t34 = true :=
  pairOK_exacto_of_box t70 t34 (bbox t70.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_70_35 : pairOK_exacto t70 t35 = true :=
  pairOK_exacto_of_box t70 t35 (bbox t70.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_70_36 : pairOK_exacto t70 t36 = true :=
  pairOK_exacto_of_box t70 t36 (bbox t70.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_70_37 : pairOK_exacto t70 t37 = true :=
  pairOK_exacto_of_box t70 t37 (bbox t70.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_70_38 : pairOK_exacto t70 t38 = true :=
  pairOK_exacto_of_box t70 t38 (bbox t70.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_70_39 : pairOK_exacto t70 t39 = true :=
  pairOK_exacto_of_box t70 t39 (bbox t70.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_70_40 : pairOK_exacto t70 t40 = true :=
  pairOK_exacto_of_box t70 t40 (bbox t70.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_70_41 : pairOK_exacto t70 t41 = true :=
  pairOK_exacto_of_box t70 t41 (bbox t70.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_70_42 : pairOK_exacto t70 t42 = true :=
  pairOK_exacto_of_box t70 t42 (bbox t70.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_70_43 : pairOK_exacto t70 t43 = true :=
  pairOK_exacto_of_box t70 t43 (bbox t70.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_70_44 : pairOK_exacto t70 t44 = true :=
  pairOK_exacto_of_box t70 t44 (bbox t70.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_70_45 : pairOK_exacto t70 t45 = true :=
  pairOK_exacto_of_box t70 t45 (bbox t70.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_70_46 : pairOK_exacto t70 t46 = true :=
  pairOK_exacto_of_box t70 t46 (bbox t70.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_70_47 : pairOK_exacto t70 t47 = true :=
  pairOK_exacto_of_box t70 t47 (bbox t70.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_70_48 : pairOK_exacto t70 t48 = true :=
  pairOK_exacto_of_box t70 t48 (bbox t70.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_70_49 : pairOK_exacto t70 t49 = true :=
  pairOK_exacto_of_box t70 t49 (bbox t70.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_70_50 : pairOK_exacto t70 t50 = true :=
  pairOK_exacto_of_box t70 t50 (bbox t70.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_70_51 : pairOK_exacto t70 t51 = true :=
  pairOK_exacto_of_box t70 t51 (bbox t70.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_70_52 : pairOK_exacto t70 t52 = true :=
  pairOK_exacto_of_box t70 t52 (bbox t70.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_70_53 : pairOK_exacto t70 t53 = true :=
  pairOK_exacto_of_box t70 t53 (bbox t70.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_70_54 : pairOK_exacto t70 t54 = true :=
  pairOK_exacto_of_box t70 t54 (bbox t70.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_70_55 : pairOK_exacto t70 t55 = true :=
  pairOK_exacto_of_box t70 t55 (bbox t70.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_70_56 : pairOK_exacto t70 t56 = true :=
  pairOK_exacto_of_box t70 t56 (bbox t70.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_70_57 : pairOK_exacto t70 t57 = true :=
  pairOK_exacto_of_box t70 t57 (bbox t70.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_70_58 : pairOK_exacto t70 t58 = true :=
  pairOK_exacto_of_box t70 t58 (bbox t70.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_70_59 : pairOK_exacto t70 t59 = true :=
  pairOK_exacto_of_box t70 t59 (bbox t70.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_70_60 : pairOK_exacto t70 t60 = true :=
  pairOK_exacto_of_box t70 t60 (bbox t70.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_70_61 : pairOK_exacto t70 t61 = true :=
  pairOK_exacto_of_box t70 t61 (bbox t70.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_70_62 : pairOK_exacto t70 t62 = true :=
  pairOK_exacto_of_box t70 t62 (bbox t70.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_70_63 : pairOK_exacto t70 t63 = true :=
  pairOK_exacto_of_box t70 t63 (bbox t70.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_70_64 : pairOK_exacto t70 t64 = true :=
  pairOK_exacto_of_box t70 t64 (bbox t70.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_70_65 : pairOK_exacto t70 t65 = true :=
  pairOK_exacto_of_edges t70 t65 (bbox t70.verts) (bbox t65.verts) rfl rfl (by
    rw [pairOK_comm, par_65_70]
    simp [colf_70_65])
theorem exacto_70_66 : pairOK_exacto t70 t66 = true :=
  pairOK_exacto_of_box t70 t66 (bbox t70.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_70_67 : pairOK_exacto t70 t67 = true :=
  pairOK_exacto_of_edges t70 t67 (bbox t70.verts) (bbox t67.verts) rfl rfl (by
    rw [pairOK_comm, par_67_70]
    simp [colf_70_67])
theorem exacto_70_68 : pairOK_exacto t70 t68 = true :=
  pairOK_exacto_of_box t70 t68 (bbox t70.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_70_69 : pairOK_exacto t70 t69 = true :=
  pairOK_exacto_of_box t70 t69 (bbox t70.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_70_71 : pairOK_exacto t70 t71 = true :=
  pairOK_exacto_of_edges t70 t71 (bbox t70.verts) (bbox t71.verts) rfl rfl (by
    rw [par_70_71]
    simp [colf_70_71])
theorem exacto_70_72 : pairOK_exacto t70 t72 = true :=
  pairOK_exacto_of_box t70 t72 (bbox t70.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_70_73 : pairOK_exacto t70 t73 = true :=
  pairOK_exacto_of_box t70 t73 (bbox t70.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_70_74 : pairOK_exacto t70 t74 = true :=
  pairOK_exacto_of_box t70 t74 (bbox t70.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_70_75 : pairOK_exacto t70 t75 = true :=
  pairOK_exacto_of_box t70 t75 (bbox t70.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_70_76 : pairOK_exacto t70 t76 = true :=
  pairOK_exacto_of_box t70 t76 (bbox t70.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_71_0 : pairOK_exacto t71 t0 = true :=
  pairOK_exacto_of_box t71 t0 (bbox t71.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_71_1 : pairOK_exacto t71 t1 = true :=
  pairOK_exacto_of_box t71 t1 (bbox t71.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_71_2 : pairOK_exacto t71 t2 = true :=
  pairOK_exacto_of_box t71 t2 (bbox t71.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_71_3 : pairOK_exacto t71 t3 = true :=
  pairOK_exacto_of_box t71 t3 (bbox t71.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_71_4 : pairOK_exacto t71 t4 = true :=
  pairOK_exacto_of_box t71 t4 (bbox t71.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_71_5 : pairOK_exacto t71 t5 = true :=
  pairOK_exacto_of_box t71 t5 (bbox t71.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_71_6 : pairOK_exacto t71 t6 = true :=
  pairOK_exacto_of_box t71 t6 (bbox t71.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_71_7 : pairOK_exacto t71 t7 = true :=
  pairOK_exacto_of_box t71 t7 (bbox t71.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_71_8 : pairOK_exacto t71 t8 = true :=
  pairOK_exacto_of_box t71 t8 (bbox t71.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_71_9 : pairOK_exacto t71 t9 = true :=
  pairOK_exacto_of_box t71 t9 (bbox t71.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_71_10 : pairOK_exacto t71 t10 = true :=
  pairOK_exacto_of_box t71 t10 (bbox t71.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_71_11 : pairOK_exacto t71 t11 = true :=
  pairOK_exacto_of_box t71 t11 (bbox t71.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_71_12 : pairOK_exacto t71 t12 = true :=
  pairOK_exacto_of_box t71 t12 (bbox t71.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_71_13 : pairOK_exacto t71 t13 = true :=
  pairOK_exacto_of_box t71 t13 (bbox t71.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_71_14 : pairOK_exacto t71 t14 = true :=
  pairOK_exacto_of_box t71 t14 (bbox t71.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_71_15 : pairOK_exacto t71 t15 = true :=
  pairOK_exacto_of_box t71 t15 (bbox t71.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_71_16 : pairOK_exacto t71 t16 = true :=
  pairOK_exacto_of_box t71 t16 (bbox t71.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_71_17 : pairOK_exacto t71 t17 = true :=
  pairOK_exacto_of_box t71 t17 (bbox t71.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_71_18 : pairOK_exacto t71 t18 = true :=
  pairOK_exacto_of_box t71 t18 (bbox t71.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_71_19 : pairOK_exacto t71 t19 = true :=
  pairOK_exacto_of_box t71 t19 (bbox t71.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_71_20 : pairOK_exacto t71 t20 = true :=
  pairOK_exacto_of_box t71 t20 (bbox t71.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_71_21 : pairOK_exacto t71 t21 = true :=
  pairOK_exacto_of_box t71 t21 (bbox t71.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_71_22 : pairOK_exacto t71 t22 = true :=
  pairOK_exacto_of_box t71 t22 (bbox t71.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_71_23 : pairOK_exacto t71 t23 = true :=
  pairOK_exacto_of_box t71 t23 (bbox t71.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_71_24 : pairOK_exacto t71 t24 = true :=
  pairOK_exacto_of_box t71 t24 (bbox t71.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_71_25 : pairOK_exacto t71 t25 = true :=
  pairOK_exacto_of_box t71 t25 (bbox t71.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_71_26 : pairOK_exacto t71 t26 = true :=
  pairOK_exacto_of_box t71 t26 (bbox t71.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_71_27 : pairOK_exacto t71 t27 = true :=
  pairOK_exacto_of_box t71 t27 (bbox t71.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_71_28 : pairOK_exacto t71 t28 = true :=
  pairOK_exacto_of_box t71 t28 (bbox t71.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_71_29 : pairOK_exacto t71 t29 = true :=
  pairOK_exacto_of_box t71 t29 (bbox t71.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_71_30 : pairOK_exacto t71 t30 = true :=
  pairOK_exacto_of_box t71 t30 (bbox t71.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_71_31 : pairOK_exacto t71 t31 = true :=
  pairOK_exacto_of_box t71 t31 (bbox t71.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_71_32 : pairOK_exacto t71 t32 = true :=
  pairOK_exacto_of_box t71 t32 (bbox t71.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_71_33 : pairOK_exacto t71 t33 = true :=
  pairOK_exacto_of_box t71 t33 (bbox t71.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_71_34 : pairOK_exacto t71 t34 = true :=
  pairOK_exacto_of_box t71 t34 (bbox t71.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_71_35 : pairOK_exacto t71 t35 = true :=
  pairOK_exacto_of_box t71 t35 (bbox t71.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_71_36 : pairOK_exacto t71 t36 = true :=
  pairOK_exacto_of_box t71 t36 (bbox t71.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_71_37 : pairOK_exacto t71 t37 = true :=
  pairOK_exacto_of_box t71 t37 (bbox t71.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_71_38 : pairOK_exacto t71 t38 = true :=
  pairOK_exacto_of_box t71 t38 (bbox t71.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_71_39 : pairOK_exacto t71 t39 = true :=
  pairOK_exacto_of_box t71 t39 (bbox t71.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_71_40 : pairOK_exacto t71 t40 = true :=
  pairOK_exacto_of_box t71 t40 (bbox t71.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_71_41 : pairOK_exacto t71 t41 = true :=
  pairOK_exacto_of_box t71 t41 (bbox t71.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_71_42 : pairOK_exacto t71 t42 = true :=
  pairOK_exacto_of_box t71 t42 (bbox t71.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_71_43 : pairOK_exacto t71 t43 = true :=
  pairOK_exacto_of_box t71 t43 (bbox t71.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_71_44 : pairOK_exacto t71 t44 = true :=
  pairOK_exacto_of_box t71 t44 (bbox t71.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_71_45 : pairOK_exacto t71 t45 = true :=
  pairOK_exacto_of_box t71 t45 (bbox t71.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_71_46 : pairOK_exacto t71 t46 = true :=
  pairOK_exacto_of_box t71 t46 (bbox t71.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_71_47 : pairOK_exacto t71 t47 = true :=
  pairOK_exacto_of_box t71 t47 (bbox t71.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_71_48 : pairOK_exacto t71 t48 = true :=
  pairOK_exacto_of_box t71 t48 (bbox t71.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_71_49 : pairOK_exacto t71 t49 = true :=
  pairOK_exacto_of_box t71 t49 (bbox t71.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_71_50 : pairOK_exacto t71 t50 = true :=
  pairOK_exacto_of_box t71 t50 (bbox t71.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_71_51 : pairOK_exacto t71 t51 = true :=
  pairOK_exacto_of_box t71 t51 (bbox t71.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_71_52 : pairOK_exacto t71 t52 = true :=
  pairOK_exacto_of_box t71 t52 (bbox t71.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_71_53 : pairOK_exacto t71 t53 = true :=
  pairOK_exacto_of_box t71 t53 (bbox t71.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_71_54 : pairOK_exacto t71 t54 = true :=
  pairOK_exacto_of_box t71 t54 (bbox t71.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_71_55 : pairOK_exacto t71 t55 = true :=
  pairOK_exacto_of_box t71 t55 (bbox t71.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_71_56 : pairOK_exacto t71 t56 = true :=
  pairOK_exacto_of_box t71 t56 (bbox t71.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_71_57 : pairOK_exacto t71 t57 = true :=
  pairOK_exacto_of_box t71 t57 (bbox t71.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_71_58 : pairOK_exacto t71 t58 = true :=
  pairOK_exacto_of_box t71 t58 (bbox t71.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_71_59 : pairOK_exacto t71 t59 = true :=
  pairOK_exacto_of_box t71 t59 (bbox t71.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_71_60 : pairOK_exacto t71 t60 = true :=
  pairOK_exacto_of_box t71 t60 (bbox t71.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_71_61 : pairOK_exacto t71 t61 = true :=
  pairOK_exacto_of_box t71 t61 (bbox t71.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_71_62 : pairOK_exacto t71 t62 = true :=
  pairOK_exacto_of_box t71 t62 (bbox t71.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_71_63 : pairOK_exacto t71 t63 = true :=
  pairOK_exacto_of_box t71 t63 (bbox t71.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_71_64 : pairOK_exacto t71 t64 = true :=
  pairOK_exacto_of_edges t71 t64 (bbox t71.verts) (bbox t64.verts) rfl rfl (by
    rw [pairOK_comm, par_64_71]
    simp [colf_71_64])
theorem exacto_71_65 : pairOK_exacto t71 t65 = true :=
  pairOK_exacto_of_edges t71 t65 (bbox t71.verts) (bbox t65.verts) rfl rfl (by
    rw [pairOK_comm, par_65_71]
    simp [colf_71_65])
theorem exacto_71_66 : pairOK_exacto t71 t66 = true :=
  pairOK_exacto_of_box t71 t66 (bbox t71.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_71_67 : pairOK_exacto t71 t67 = true :=
  pairOK_exacto_of_edges t71 t67 (bbox t71.verts) (bbox t67.verts) rfl rfl (by
    rw [pairOK_comm, par_67_71]
    simp [colf_71_67])
theorem exacto_71_68 : pairOK_exacto t71 t68 = true :=
  pairOK_exacto_of_box t71 t68 (bbox t71.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_71_69 : pairOK_exacto t71 t69 = true :=
  pairOK_exacto_of_box t71 t69 (bbox t71.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_71_70 : pairOK_exacto t71 t70 = true :=
  pairOK_exacto_of_edges t71 t70 (bbox t71.verts) (bbox t70.verts) rfl rfl (by
    rw [pairOK_comm, par_70_71]
    simp [colf_71_70])
theorem exacto_71_72 : pairOK_exacto t71 t72 = true :=
  pairOK_exacto_of_box t71 t72 (bbox t71.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_71_73 : pairOK_exacto t71 t73 = true :=
  pairOK_exacto_of_box t71 t73 (bbox t71.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_71_74 : pairOK_exacto t71 t74 = true :=
  pairOK_exacto_of_box t71 t74 (bbox t71.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_71_75 : pairOK_exacto t71 t75 = true :=
  pairOK_exacto_of_box t71 t75 (bbox t71.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_71_76 : pairOK_exacto t71 t76 = true :=
  pairOK_exacto_of_box t71 t76 (bbox t71.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_72_0 : pairOK_exacto t72 t0 = true :=
  pairOK_exacto_of_box t72 t0 (bbox t72.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_72_1 : pairOK_exacto t72 t1 = true :=
  pairOK_exacto_of_box t72 t1 (bbox t72.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_72_2 : pairOK_exacto t72 t2 = true :=
  pairOK_exacto_of_edges t72 t2 (bbox t72.verts) (bbox t2.verts) rfl rfl (by
    rw [pairOK_comm, par_2_72]
    simp [colf_72_2])
theorem exacto_72_3 : pairOK_exacto t72 t3 = true :=
  pairOK_exacto_of_box t72 t3 (bbox t72.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_72_4 : pairOK_exacto t72 t4 = true :=
  pairOK_exacto_of_box t72 t4 (bbox t72.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_72_5 : pairOK_exacto t72 t5 = true :=
  pairOK_exacto_of_box t72 t5 (bbox t72.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_72_6 : pairOK_exacto t72 t6 = true :=
  pairOK_exacto_of_box t72 t6 (bbox t72.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_72_7 : pairOK_exacto t72 t7 = true :=
  pairOK_exacto_of_box t72 t7 (bbox t72.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_72_8 : pairOK_exacto t72 t8 = true :=
  pairOK_exacto_of_box t72 t8 (bbox t72.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_72_9 : pairOK_exacto t72 t9 = true :=
  pairOK_exacto_of_box t72 t9 (bbox t72.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_72_10 : pairOK_exacto t72 t10 = true :=
  pairOK_exacto_of_box t72 t10 (bbox t72.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_72_11 : pairOK_exacto t72 t11 = true :=
  pairOK_exacto_of_box t72 t11 (bbox t72.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_72_12 : pairOK_exacto t72 t12 = true :=
  pairOK_exacto_of_box t72 t12 (bbox t72.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_72_13 : pairOK_exacto t72 t13 = true :=
  pairOK_exacto_of_box t72 t13 (bbox t72.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_72_14 : pairOK_exacto t72 t14 = true :=
  pairOK_exacto_of_box t72 t14 (bbox t72.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_72_15 : pairOK_exacto t72 t15 = true :=
  pairOK_exacto_of_box t72 t15 (bbox t72.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_72_16 : pairOK_exacto t72 t16 = true :=
  pairOK_exacto_of_box t72 t16 (bbox t72.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_72_17 : pairOK_exacto t72 t17 = true :=
  pairOK_exacto_of_box t72 t17 (bbox t72.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_72_18 : pairOK_exacto t72 t18 = true :=
  pairOK_exacto_of_box t72 t18 (bbox t72.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_72_19 : pairOK_exacto t72 t19 = true :=
  pairOK_exacto_of_edges t72 t19 (bbox t72.verts) (bbox t19.verts) rfl rfl (by
    rw [pairOK_comm, par_19_72]
    simp [colf_72_19])
theorem exacto_72_20 : pairOK_exacto t72 t20 = true :=
  pairOK_exacto_of_box t72 t20 (bbox t72.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_72_21 : pairOK_exacto t72 t21 = true :=
  pairOK_exacto_of_box t72 t21 (bbox t72.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_72_22 : pairOK_exacto t72 t22 = true :=
  pairOK_exacto_of_box t72 t22 (bbox t72.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_72_23 : pairOK_exacto t72 t23 = true :=
  pairOK_exacto_of_box t72 t23 (bbox t72.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_72_24 : pairOK_exacto t72 t24 = true :=
  pairOK_exacto_of_box t72 t24 (bbox t72.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_72_25 : pairOK_exacto t72 t25 = true :=
  pairOK_exacto_of_box t72 t25 (bbox t72.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_72_26 : pairOK_exacto t72 t26 = true :=
  pairOK_exacto_of_box t72 t26 (bbox t72.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_72_27 : pairOK_exacto t72 t27 = true :=
  pairOK_exacto_of_box t72 t27 (bbox t72.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_72_28 : pairOK_exacto t72 t28 = true :=
  pairOK_exacto_of_box t72 t28 (bbox t72.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_72_29 : pairOK_exacto t72 t29 = true :=
  pairOK_exacto_of_box t72 t29 (bbox t72.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_72_30 : pairOK_exacto t72 t30 = true :=
  pairOK_exacto_of_box t72 t30 (bbox t72.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_72_31 : pairOK_exacto t72 t31 = true :=
  pairOK_exacto_of_box t72 t31 (bbox t72.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_72_32 : pairOK_exacto t72 t32 = true :=
  pairOK_exacto_of_box t72 t32 (bbox t72.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_72_33 : pairOK_exacto t72 t33 = true :=
  pairOK_exacto_of_box t72 t33 (bbox t72.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_72_34 : pairOK_exacto t72 t34 = true :=
  pairOK_exacto_of_box t72 t34 (bbox t72.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_72_35 : pairOK_exacto t72 t35 = true :=
  pairOK_exacto_of_box t72 t35 (bbox t72.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_72_36 : pairOK_exacto t72 t36 = true :=
  pairOK_exacto_of_box t72 t36 (bbox t72.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_72_37 : pairOK_exacto t72 t37 = true :=
  pairOK_exacto_of_box t72 t37 (bbox t72.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_72_38 : pairOK_exacto t72 t38 = true :=
  pairOK_exacto_of_box t72 t38 (bbox t72.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_72_39 : pairOK_exacto t72 t39 = true :=
  pairOK_exacto_of_box t72 t39 (bbox t72.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_72_40 : pairOK_exacto t72 t40 = true :=
  pairOK_exacto_of_box t72 t40 (bbox t72.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_72_41 : pairOK_exacto t72 t41 = true :=
  pairOK_exacto_of_box t72 t41 (bbox t72.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_72_42 : pairOK_exacto t72 t42 = true :=
  pairOK_exacto_of_box t72 t42 (bbox t72.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_72_43 : pairOK_exacto t72 t43 = true :=
  pairOK_exacto_of_box t72 t43 (bbox t72.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_72_44 : pairOK_exacto t72 t44 = true :=
  pairOK_exacto_of_box t72 t44 (bbox t72.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_72_45 : pairOK_exacto t72 t45 = true :=
  pairOK_exacto_of_edges t72 t45 (bbox t72.verts) (bbox t45.verts) rfl rfl (by
    rw [pairOK_comm, par_45_72]
    simp [colf_72_45])
theorem exacto_72_46 : pairOK_exacto t72 t46 = true :=
  pairOK_exacto_of_box t72 t46 (bbox t72.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_72_47 : pairOK_exacto t72 t47 = true :=
  pairOK_exacto_of_edges t72 t47 (bbox t72.verts) (bbox t47.verts) rfl rfl (by
    rw [pairOK_comm, par_47_72]
    simp [colf_72_47])
theorem exacto_72_48 : pairOK_exacto t72 t48 = true :=
  pairOK_exacto_of_box t72 t48 (bbox t72.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_72_49 : pairOK_exacto t72 t49 = true :=
  pairOK_exacto_of_box t72 t49 (bbox t72.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_72_50 : pairOK_exacto t72 t50 = true :=
  pairOK_exacto_of_box t72 t50 (bbox t72.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_72_51 : pairOK_exacto t72 t51 = true :=
  pairOK_exacto_of_box t72 t51 (bbox t72.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_72_52 : pairOK_exacto t72 t52 = true :=
  pairOK_exacto_of_box t72 t52 (bbox t72.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_72_53 : pairOK_exacto t72 t53 = true :=
  pairOK_exacto_of_box t72 t53 (bbox t72.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_72_54 : pairOK_exacto t72 t54 = true :=
  pairOK_exacto_of_box t72 t54 (bbox t72.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_72_55 : pairOK_exacto t72 t55 = true :=
  pairOK_exacto_of_box t72 t55 (bbox t72.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_72_56 : pairOK_exacto t72 t56 = true :=
  pairOK_exacto_of_box t72 t56 (bbox t72.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_72_57 : pairOK_exacto t72 t57 = true :=
  pairOK_exacto_of_box t72 t57 (bbox t72.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_72_58 : pairOK_exacto t72 t58 = true :=
  pairOK_exacto_of_box t72 t58 (bbox t72.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_72_59 : pairOK_exacto t72 t59 = true :=
  pairOK_exacto_of_box t72 t59 (bbox t72.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_72_60 : pairOK_exacto t72 t60 = true :=
  pairOK_exacto_of_box t72 t60 (bbox t72.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_72_61 : pairOK_exacto t72 t61 = true :=
  pairOK_exacto_of_box t72 t61 (bbox t72.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_72_62 : pairOK_exacto t72 t62 = true :=
  pairOK_exacto_of_box t72 t62 (bbox t72.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_72_63 : pairOK_exacto t72 t63 = true :=
  pairOK_exacto_of_box t72 t63 (bbox t72.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_72_64 : pairOK_exacto t72 t64 = true :=
  pairOK_exacto_of_box t72 t64 (bbox t72.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_72_65 : pairOK_exacto t72 t65 = true :=
  pairOK_exacto_of_box t72 t65 (bbox t72.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_72_66 : pairOK_exacto t72 t66 = true :=
  pairOK_exacto_of_box t72 t66 (bbox t72.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_72_67 : pairOK_exacto t72 t67 = true :=
  pairOK_exacto_of_box t72 t67 (bbox t72.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_72_68 : pairOK_exacto t72 t68 = true :=
  pairOK_exacto_of_box t72 t68 (bbox t72.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_72_69 : pairOK_exacto t72 t69 = true :=
  pairOK_exacto_of_box t72 t69 (bbox t72.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_72_70 : pairOK_exacto t72 t70 = true :=
  pairOK_exacto_of_box t72 t70 (bbox t72.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_72_71 : pairOK_exacto t72 t71 = true :=
  pairOK_exacto_of_box t72 t71 (bbox t72.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_72_73 : pairOK_exacto t72 t73 = true :=
  pairOK_exacto_of_edges t72 t73 (bbox t72.verts) (bbox t73.verts) rfl rfl (by
    rw [par_72_73]
    simp [colf_72_73])
theorem exacto_72_74 : pairOK_exacto t72 t74 = true :=
  pairOK_exacto_of_box t72 t74 (bbox t72.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_72_75 : pairOK_exacto t72 t75 = true :=
  pairOK_exacto_of_box t72 t75 (bbox t72.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_72_76 : pairOK_exacto t72 t76 = true :=
  pairOK_exacto_of_box t72 t76 (bbox t72.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_73_0 : pairOK_exacto t73 t0 = true :=
  pairOK_exacto_of_box t73 t0 (bbox t73.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_73_1 : pairOK_exacto t73 t1 = true :=
  pairOK_exacto_of_box t73 t1 (bbox t73.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_73_2 : pairOK_exacto t73 t2 = true :=
  pairOK_exacto_of_box t73 t2 (bbox t73.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_73_3 : pairOK_exacto t73 t3 = true :=
  pairOK_exacto_of_box t73 t3 (bbox t73.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_73_4 : pairOK_exacto t73 t4 = true :=
  pairOK_exacto_of_box t73 t4 (bbox t73.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_73_5 : pairOK_exacto t73 t5 = true :=
  pairOK_exacto_of_box t73 t5 (bbox t73.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_73_6 : pairOK_exacto t73 t6 = true :=
  pairOK_exacto_of_box t73 t6 (bbox t73.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_73_7 : pairOK_exacto t73 t7 = true :=
  pairOK_exacto_of_box t73 t7 (bbox t73.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_73_8 : pairOK_exacto t73 t8 = true :=
  pairOK_exacto_of_box t73 t8 (bbox t73.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_73_9 : pairOK_exacto t73 t9 = true :=
  pairOK_exacto_of_box t73 t9 (bbox t73.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_73_10 : pairOK_exacto t73 t10 = true :=
  pairOK_exacto_of_box t73 t10 (bbox t73.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_73_11 : pairOK_exacto t73 t11 = true :=
  pairOK_exacto_of_box t73 t11 (bbox t73.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_73_12 : pairOK_exacto t73 t12 = true :=
  pairOK_exacto_of_box t73 t12 (bbox t73.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_73_13 : pairOK_exacto t73 t13 = true :=
  pairOK_exacto_of_box t73 t13 (bbox t73.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_73_14 : pairOK_exacto t73 t14 = true :=
  pairOK_exacto_of_box t73 t14 (bbox t73.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_73_15 : pairOK_exacto t73 t15 = true :=
  pairOK_exacto_of_box t73 t15 (bbox t73.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_73_16 : pairOK_exacto t73 t16 = true :=
  pairOK_exacto_of_box t73 t16 (bbox t73.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_73_17 : pairOK_exacto t73 t17 = true :=
  pairOK_exacto_of_box t73 t17 (bbox t73.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_73_18 : pairOK_exacto t73 t18 = true :=
  pairOK_exacto_of_box t73 t18 (bbox t73.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_73_19 : pairOK_exacto t73 t19 = true :=
  pairOK_exacto_of_box t73 t19 (bbox t73.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_73_20 : pairOK_exacto t73 t20 = true :=
  pairOK_exacto_of_box t73 t20 (bbox t73.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_73_21 : pairOK_exacto t73 t21 = true :=
  pairOK_exacto_of_box t73 t21 (bbox t73.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_73_22 : pairOK_exacto t73 t22 = true :=
  pairOK_exacto_of_box t73 t22 (bbox t73.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_73_23 : pairOK_exacto t73 t23 = true :=
  pairOK_exacto_of_box t73 t23 (bbox t73.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_73_24 : pairOK_exacto t73 t24 = true :=
  pairOK_exacto_of_box t73 t24 (bbox t73.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_73_25 : pairOK_exacto t73 t25 = true :=
  pairOK_exacto_of_box t73 t25 (bbox t73.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_73_26 : pairOK_exacto t73 t26 = true :=
  pairOK_exacto_of_box t73 t26 (bbox t73.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_73_27 : pairOK_exacto t73 t27 = true :=
  pairOK_exacto_of_box t73 t27 (bbox t73.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_73_28 : pairOK_exacto t73 t28 = true :=
  pairOK_exacto_of_box t73 t28 (bbox t73.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_73_29 : pairOK_exacto t73 t29 = true :=
  pairOK_exacto_of_box t73 t29 (bbox t73.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_73_30 : pairOK_exacto t73 t30 = true :=
  pairOK_exacto_of_box t73 t30 (bbox t73.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_73_31 : pairOK_exacto t73 t31 = true :=
  pairOK_exacto_of_box t73 t31 (bbox t73.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_73_32 : pairOK_exacto t73 t32 = true :=
  pairOK_exacto_of_box t73 t32 (bbox t73.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_73_33 : pairOK_exacto t73 t33 = true :=
  pairOK_exacto_of_box t73 t33 (bbox t73.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_73_34 : pairOK_exacto t73 t34 = true :=
  pairOK_exacto_of_box t73 t34 (bbox t73.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_73_35 : pairOK_exacto t73 t35 = true :=
  pairOK_exacto_of_box t73 t35 (bbox t73.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_73_36 : pairOK_exacto t73 t36 = true :=
  pairOK_exacto_of_box t73 t36 (bbox t73.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_73_37 : pairOK_exacto t73 t37 = true :=
  pairOK_exacto_of_box t73 t37 (bbox t73.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_73_38 : pairOK_exacto t73 t38 = true :=
  pairOK_exacto_of_box t73 t38 (bbox t73.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_73_39 : pairOK_exacto t73 t39 = true :=
  pairOK_exacto_of_box t73 t39 (bbox t73.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_73_40 : pairOK_exacto t73 t40 = true :=
  pairOK_exacto_of_box t73 t40 (bbox t73.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_73_41 : pairOK_exacto t73 t41 = true :=
  pairOK_exacto_of_box t73 t41 (bbox t73.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_73_42 : pairOK_exacto t73 t42 = true :=
  pairOK_exacto_of_box t73 t42 (bbox t73.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_73_43 : pairOK_exacto t73 t43 = true :=
  pairOK_exacto_of_box t73 t43 (bbox t73.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_73_44 : pairOK_exacto t73 t44 = true :=
  pairOK_exacto_of_edges t73 t44 (bbox t73.verts) (bbox t44.verts) rfl rfl (by
    rw [pairOK_comm, par_44_73]
    simp [colf_73_44])
theorem exacto_73_45 : pairOK_exacto t73 t45 = true :=
  pairOK_exacto_of_edges t73 t45 (bbox t73.verts) (bbox t45.verts) rfl rfl (by
    rw [pairOK_comm, par_45_73]
    simp [colf_73_45])
theorem exacto_73_46 : pairOK_exacto t73 t46 = true :=
  pairOK_exacto_of_edges t73 t46 (bbox t73.verts) (bbox t46.verts) rfl rfl (by
    rw [pairOK_comm, par_46_73]
    simp [colf_73_46])
theorem exacto_73_47 : pairOK_exacto t73 t47 = true :=
  pairOK_exacto_of_edges t73 t47 (bbox t73.verts) (bbox t47.verts) rfl rfl (by
    rw [pairOK_comm, par_47_73]
    simp [colf_73_47])
theorem exacto_73_48 : pairOK_exacto t73 t48 = true :=
  pairOK_exacto_of_box t73 t48 (bbox t73.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_73_49 : pairOK_exacto t73 t49 = true :=
  pairOK_exacto_of_box t73 t49 (bbox t73.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_73_50 : pairOK_exacto t73 t50 = true :=
  pairOK_exacto_of_box t73 t50 (bbox t73.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_73_51 : pairOK_exacto t73 t51 = true :=
  pairOK_exacto_of_box t73 t51 (bbox t73.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_73_52 : pairOK_exacto t73 t52 = true :=
  pairOK_exacto_of_box t73 t52 (bbox t73.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_73_53 : pairOK_exacto t73 t53 = true :=
  pairOK_exacto_of_box t73 t53 (bbox t73.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_73_54 : pairOK_exacto t73 t54 = true :=
  pairOK_exacto_of_box t73 t54 (bbox t73.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_73_55 : pairOK_exacto t73 t55 = true :=
  pairOK_exacto_of_box t73 t55 (bbox t73.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_73_56 : pairOK_exacto t73 t56 = true :=
  pairOK_exacto_of_box t73 t56 (bbox t73.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_73_57 : pairOK_exacto t73 t57 = true :=
  pairOK_exacto_of_box t73 t57 (bbox t73.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_73_58 : pairOK_exacto t73 t58 = true :=
  pairOK_exacto_of_box t73 t58 (bbox t73.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_73_59 : pairOK_exacto t73 t59 = true :=
  pairOK_exacto_of_box t73 t59 (bbox t73.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_73_60 : pairOK_exacto t73 t60 = true :=
  pairOK_exacto_of_box t73 t60 (bbox t73.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_73_61 : pairOK_exacto t73 t61 = true :=
  pairOK_exacto_of_box t73 t61 (bbox t73.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_73_62 : pairOK_exacto t73 t62 = true :=
  pairOK_exacto_of_box t73 t62 (bbox t73.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_73_63 : pairOK_exacto t73 t63 = true :=
  pairOK_exacto_of_box t73 t63 (bbox t73.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_73_64 : pairOK_exacto t73 t64 = true :=
  pairOK_exacto_of_box t73 t64 (bbox t73.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_73_65 : pairOK_exacto t73 t65 = true :=
  pairOK_exacto_of_box t73 t65 (bbox t73.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_73_66 : pairOK_exacto t73 t66 = true :=
  pairOK_exacto_of_box t73 t66 (bbox t73.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_73_67 : pairOK_exacto t73 t67 = true :=
  pairOK_exacto_of_box t73 t67 (bbox t73.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_73_68 : pairOK_exacto t73 t68 = true :=
  pairOK_exacto_of_box t73 t68 (bbox t73.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_73_69 : pairOK_exacto t73 t69 = true :=
  pairOK_exacto_of_box t73 t69 (bbox t73.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_73_70 : pairOK_exacto t73 t70 = true :=
  pairOK_exacto_of_box t73 t70 (bbox t73.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_73_71 : pairOK_exacto t73 t71 = true :=
  pairOK_exacto_of_box t73 t71 (bbox t73.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_73_72 : pairOK_exacto t73 t72 = true :=
  pairOK_exacto_of_edges t73 t72 (bbox t73.verts) (bbox t72.verts) rfl rfl (by
    rw [pairOK_comm, par_72_73]
    simp [colf_73_72])
theorem exacto_73_74 : pairOK_exacto t73 t74 = true :=
  pairOK_exacto_of_box t73 t74 (bbox t73.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_73_75 : pairOK_exacto t73 t75 = true :=
  pairOK_exacto_of_box t73 t75 (bbox t73.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_73_76 : pairOK_exacto t73 t76 = true :=
  pairOK_exacto_of_box t73 t76 (bbox t73.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_74_0 : pairOK_exacto t74 t0 = true :=
  pairOK_exacto_of_box t74 t0 (bbox t74.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_74_1 : pairOK_exacto t74 t1 = true :=
  pairOK_exacto_of_edges t74 t1 (bbox t74.verts) (bbox t1.verts) rfl rfl (by
    rw [pairOK_comm, par_1_74]
    simp [colf_74_1])
theorem exacto_74_2 : pairOK_exacto t74 t2 = true :=
  pairOK_exacto_of_edges t74 t2 (bbox t74.verts) (bbox t2.verts) rfl rfl (by
    rw [pairOK_comm, par_2_74]
    simp [colf_74_2])
theorem exacto_74_3 : pairOK_exacto t74 t3 = true :=
  pairOK_exacto_of_edges t74 t3 (bbox t74.verts) (bbox t3.verts) rfl rfl (by
    rw [pairOK_comm, par_3_74]
    simp [colf_74_3])
theorem exacto_74_4 : pairOK_exacto t74 t4 = true :=
  pairOK_exacto_of_box t74 t4 (bbox t74.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_74_5 : pairOK_exacto t74 t5 = true :=
  pairOK_exacto_of_box t74 t5 (bbox t74.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_74_6 : pairOK_exacto t74 t6 = true :=
  pairOK_exacto_of_box t74 t6 (bbox t74.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_74_7 : pairOK_exacto t74 t7 = true :=
  pairOK_exacto_of_box t74 t7 (bbox t74.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_74_8 : pairOK_exacto t74 t8 = true :=
  pairOK_exacto_of_box t74 t8 (bbox t74.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_74_9 : pairOK_exacto t74 t9 = true :=
  pairOK_exacto_of_box t74 t9 (bbox t74.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_74_10 : pairOK_exacto t74 t10 = true :=
  pairOK_exacto_of_box t74 t10 (bbox t74.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_74_11 : pairOK_exacto t74 t11 = true :=
  pairOK_exacto_of_box t74 t11 (bbox t74.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_74_12 : pairOK_exacto t74 t12 = true :=
  pairOK_exacto_of_box t74 t12 (bbox t74.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_74_13 : pairOK_exacto t74 t13 = true :=
  pairOK_exacto_of_box t74 t13 (bbox t74.verts) (bbox t13.verts) rfl rfl (by decide)
theorem exacto_74_14 : pairOK_exacto t74 t14 = true :=
  pairOK_exacto_of_box t74 t14 (bbox t74.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_74_15 : pairOK_exacto t74 t15 = true :=
  pairOK_exacto_of_box t74 t15 (bbox t74.verts) (bbox t15.verts) rfl rfl (by decide)
theorem exacto_74_16 : pairOK_exacto t74 t16 = true :=
  pairOK_exacto_of_box t74 t16 (bbox t74.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_74_17 : pairOK_exacto t74 t17 = true :=
  pairOK_exacto_of_box t74 t17 (bbox t74.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_74_18 : pairOK_exacto t74 t18 = true :=
  pairOK_exacto_of_box t74 t18 (bbox t74.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_74_19 : pairOK_exacto t74 t19 = true :=
  pairOK_exacto_of_box t74 t19 (bbox t74.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_74_20 : pairOK_exacto t74 t20 = true :=
  pairOK_exacto_of_box t74 t20 (bbox t74.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_74_21 : pairOK_exacto t74 t21 = true :=
  pairOK_exacto_of_box t74 t21 (bbox t74.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_74_22 : pairOK_exacto t74 t22 = true :=
  pairOK_exacto_of_box t74 t22 (bbox t74.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_74_23 : pairOK_exacto t74 t23 = true :=
  pairOK_exacto_of_box t74 t23 (bbox t74.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_74_24 : pairOK_exacto t74 t24 = true :=
  pairOK_exacto_of_edges t74 t24 (bbox t74.verts) (bbox t24.verts) rfl rfl (by
    rw [pairOK_comm, par_24_74]
    simp [colf_74_24])
theorem exacto_74_25 : pairOK_exacto t74 t25 = true :=
  pairOK_exacto_of_box t74 t25 (bbox t74.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_74_26 : pairOK_exacto t74 t26 = true :=
  pairOK_exacto_of_edges t74 t26 (bbox t74.verts) (bbox t26.verts) rfl rfl (by
    rw [pairOK_comm, par_26_74]
    simp [colf_74_26])
theorem exacto_74_27 : pairOK_exacto t74 t27 = true :=
  pairOK_exacto_of_edges t74 t27 (bbox t74.verts) (bbox t27.verts) rfl rfl (by
    rw [pairOK_comm, par_27_74]
    simp [colf_74_27])
theorem exacto_74_28 : pairOK_exacto t74 t28 = true :=
  pairOK_exacto_of_box t74 t28 (bbox t74.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_74_29 : pairOK_exacto t74 t29 = true :=
  pairOK_exacto_of_box t74 t29 (bbox t74.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_74_30 : pairOK_exacto t74 t30 = true :=
  pairOK_exacto_of_box t74 t30 (bbox t74.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_74_31 : pairOK_exacto t74 t31 = true :=
  pairOK_exacto_of_box t74 t31 (bbox t74.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_74_32 : pairOK_exacto t74 t32 = true :=
  pairOK_exacto_of_box t74 t32 (bbox t74.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_74_33 : pairOK_exacto t74 t33 = true :=
  pairOK_exacto_of_box t74 t33 (bbox t74.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_74_34 : pairOK_exacto t74 t34 = true :=
  pairOK_exacto_of_box t74 t34 (bbox t74.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_74_35 : pairOK_exacto t74 t35 = true :=
  pairOK_exacto_of_box t74 t35 (bbox t74.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_74_36 : pairOK_exacto t74 t36 = true :=
  pairOK_exacto_of_box t74 t36 (bbox t74.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_74_37 : pairOK_exacto t74 t37 = true :=
  pairOK_exacto_of_box t74 t37 (bbox t74.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_74_38 : pairOK_exacto t74 t38 = true :=
  pairOK_exacto_of_box t74 t38 (bbox t74.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_74_39 : pairOK_exacto t74 t39 = true :=
  pairOK_exacto_of_box t74 t39 (bbox t74.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_74_40 : pairOK_exacto t74 t40 = true :=
  pairOK_exacto_of_box t74 t40 (bbox t74.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_74_41 : pairOK_exacto t74 t41 = true :=
  pairOK_exacto_of_box t74 t41 (bbox t74.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_74_42 : pairOK_exacto t74 t42 = true :=
  pairOK_exacto_of_box t74 t42 (bbox t74.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_74_43 : pairOK_exacto t74 t43 = true :=
  pairOK_exacto_of_box t74 t43 (bbox t74.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_74_44 : pairOK_exacto t74 t44 = true :=
  pairOK_exacto_of_box t74 t44 (bbox t74.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_74_45 : pairOK_exacto t74 t45 = true :=
  pairOK_exacto_of_edges t74 t45 (bbox t74.verts) (bbox t45.verts) rfl rfl (by
    rw [pairOK_comm, par_45_74]
    simp [colf_74_45])
theorem exacto_74_46 : pairOK_exacto t74 t46 = true :=
  pairOK_exacto_of_edges t74 t46 (bbox t74.verts) (bbox t46.verts) rfl rfl (by
    rw [pairOK_comm, par_46_74]
    simp [colf_74_46])
theorem exacto_74_47 : pairOK_exacto t74 t47 = true :=
  pairOK_exacto_of_box t74 t47 (bbox t74.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_74_48 : pairOK_exacto t74 t48 = true :=
  pairOK_exacto_of_box t74 t48 (bbox t74.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_74_49 : pairOK_exacto t74 t49 = true :=
  pairOK_exacto_of_box t74 t49 (bbox t74.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_74_50 : pairOK_exacto t74 t50 = true :=
  pairOK_exacto_of_box t74 t50 (bbox t74.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_74_51 : pairOK_exacto t74 t51 = true :=
  pairOK_exacto_of_box t74 t51 (bbox t74.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_74_52 : pairOK_exacto t74 t52 = true :=
  pairOK_exacto_of_box t74 t52 (bbox t74.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_74_53 : pairOK_exacto t74 t53 = true :=
  pairOK_exacto_of_box t74 t53 (bbox t74.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_74_54 : pairOK_exacto t74 t54 = true :=
  pairOK_exacto_of_box t74 t54 (bbox t74.verts) (bbox t54.verts) rfl rfl (by decide)
theorem exacto_74_55 : pairOK_exacto t74 t55 = true :=
  pairOK_exacto_of_box t74 t55 (bbox t74.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_74_56 : pairOK_exacto t74 t56 = true :=
  pairOK_exacto_of_box t74 t56 (bbox t74.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_74_57 : pairOK_exacto t74 t57 = true :=
  pairOK_exacto_of_box t74 t57 (bbox t74.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_74_58 : pairOK_exacto t74 t58 = true :=
  pairOK_exacto_of_box t74 t58 (bbox t74.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_74_59 : pairOK_exacto t74 t59 = true :=
  pairOK_exacto_of_box t74 t59 (bbox t74.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_74_60 : pairOK_exacto t74 t60 = true :=
  pairOK_exacto_of_box t74 t60 (bbox t74.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_74_61 : pairOK_exacto t74 t61 = true :=
  pairOK_exacto_of_box t74 t61 (bbox t74.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_74_62 : pairOK_exacto t74 t62 = true :=
  pairOK_exacto_of_box t74 t62 (bbox t74.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_74_63 : pairOK_exacto t74 t63 = true :=
  pairOK_exacto_of_box t74 t63 (bbox t74.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_74_64 : pairOK_exacto t74 t64 = true :=
  pairOK_exacto_of_box t74 t64 (bbox t74.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_74_65 : pairOK_exacto t74 t65 = true :=
  pairOK_exacto_of_box t74 t65 (bbox t74.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_74_66 : pairOK_exacto t74 t66 = true :=
  pairOK_exacto_of_box t74 t66 (bbox t74.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_74_67 : pairOK_exacto t74 t67 = true :=
  pairOK_exacto_of_box t74 t67 (bbox t74.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_74_68 : pairOK_exacto t74 t68 = true :=
  pairOK_exacto_of_box t74 t68 (bbox t74.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_74_69 : pairOK_exacto t74 t69 = true :=
  pairOK_exacto_of_box t74 t69 (bbox t74.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_74_70 : pairOK_exacto t74 t70 = true :=
  pairOK_exacto_of_box t74 t70 (bbox t74.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_74_71 : pairOK_exacto t74 t71 = true :=
  pairOK_exacto_of_box t74 t71 (bbox t74.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_74_72 : pairOK_exacto t74 t72 = true :=
  pairOK_exacto_of_box t74 t72 (bbox t74.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_74_73 : pairOK_exacto t74 t73 = true :=
  pairOK_exacto_of_box t74 t73 (bbox t74.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_74_75 : pairOK_exacto t74 t75 = true :=
  pairOK_exacto_of_box t74 t75 (bbox t74.verts) (bbox t75.verts) rfl rfl (by decide)
theorem exacto_74_76 : pairOK_exacto t74 t76 = true :=
  pairOK_exacto_of_box t74 t76 (bbox t74.verts) (bbox t76.verts) rfl rfl (by decide)
theorem exacto_75_0 : pairOK_exacto t75 t0 = true :=
  pairOK_exacto_of_box t75 t0 (bbox t75.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_75_1 : pairOK_exacto t75 t1 = true :=
  pairOK_exacto_of_box t75 t1 (bbox t75.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_75_2 : pairOK_exacto t75 t2 = true :=
  pairOK_exacto_of_box t75 t2 (bbox t75.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_75_3 : pairOK_exacto t75 t3 = true :=
  pairOK_exacto_of_box t75 t3 (bbox t75.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_75_4 : pairOK_exacto t75 t4 = true :=
  pairOK_exacto_of_box t75 t4 (bbox t75.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_75_5 : pairOK_exacto t75 t5 = true :=
  pairOK_exacto_of_box t75 t5 (bbox t75.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_75_6 : pairOK_exacto t75 t6 = true :=
  pairOK_exacto_of_box t75 t6 (bbox t75.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_75_7 : pairOK_exacto t75 t7 = true :=
  pairOK_exacto_of_box t75 t7 (bbox t75.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_75_8 : pairOK_exacto t75 t8 = true :=
  pairOK_exacto_of_box t75 t8 (bbox t75.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_75_9 : pairOK_exacto t75 t9 = true :=
  pairOK_exacto_of_box t75 t9 (bbox t75.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_75_10 : pairOK_exacto t75 t10 = true :=
  pairOK_exacto_of_box t75 t10 (bbox t75.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_75_11 : pairOK_exacto t75 t11 = true :=
  pairOK_exacto_of_box t75 t11 (bbox t75.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_75_12 : pairOK_exacto t75 t12 = true :=
  pairOK_exacto_of_box t75 t12 (bbox t75.verts) (bbox t12.verts) rfl rfl (by decide)
theorem exacto_75_13 : pairOK_exacto t75 t13 = true :=
  pairOK_exacto_of_edges t75 t13 (bbox t75.verts) (bbox t13.verts) rfl rfl (by
    rw [pairOK_comm, par_13_75]
    simp [colf_75_13])
theorem exacto_75_14 : pairOK_exacto t75 t14 = true :=
  pairOK_exacto_of_box t75 t14 (bbox t75.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_75_15 : pairOK_exacto t75 t15 = true :=
  pairOK_exacto_of_edges t75 t15 (bbox t75.verts) (bbox t15.verts) rfl rfl (by
    rw [pairOK_comm, par_15_75]
    simp [colf_75_15])
theorem exacto_75_16 : pairOK_exacto t75 t16 = true :=
  pairOK_exacto_of_box t75 t16 (bbox t75.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_75_17 : pairOK_exacto t75 t17 = true :=
  pairOK_exacto_of_box t75 t17 (bbox t75.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_75_18 : pairOK_exacto t75 t18 = true :=
  pairOK_exacto_of_box t75 t18 (bbox t75.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_75_19 : pairOK_exacto t75 t19 = true :=
  pairOK_exacto_of_box t75 t19 (bbox t75.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_75_20 : pairOK_exacto t75 t20 = true :=
  pairOK_exacto_of_box t75 t20 (bbox t75.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_75_21 : pairOK_exacto t75 t21 = true :=
  pairOK_exacto_of_box t75 t21 (bbox t75.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_75_22 : pairOK_exacto t75 t22 = true :=
  pairOK_exacto_of_edges t75 t22 (bbox t75.verts) (bbox t22.verts) rfl rfl (by
    rw [pairOK_comm, par_22_75]
    simp [colf_75_22])
theorem exacto_75_23 : pairOK_exacto t75 t23 = true :=
  pairOK_exacto_of_box t75 t23 (bbox t75.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_75_24 : pairOK_exacto t75 t24 = true :=
  pairOK_exacto_of_box t75 t24 (bbox t75.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_75_25 : pairOK_exacto t75 t25 = true :=
  pairOK_exacto_of_box t75 t25 (bbox t75.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_75_26 : pairOK_exacto t75 t26 = true :=
  pairOK_exacto_of_box t75 t26 (bbox t75.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_75_27 : pairOK_exacto t75 t27 = true :=
  pairOK_exacto_of_box t75 t27 (bbox t75.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_75_28 : pairOK_exacto t75 t28 = true :=
  pairOK_exacto_of_box t75 t28 (bbox t75.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_75_29 : pairOK_exacto t75 t29 = true :=
  pairOK_exacto_of_box t75 t29 (bbox t75.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_75_30 : pairOK_exacto t75 t30 = true :=
  pairOK_exacto_of_box t75 t30 (bbox t75.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_75_31 : pairOK_exacto t75 t31 = true :=
  pairOK_exacto_of_box t75 t31 (bbox t75.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_75_32 : pairOK_exacto t75 t32 = true :=
  pairOK_exacto_of_box t75 t32 (bbox t75.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_75_33 : pairOK_exacto t75 t33 = true :=
  pairOK_exacto_of_box t75 t33 (bbox t75.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_75_34 : pairOK_exacto t75 t34 = true :=
  pairOK_exacto_of_box t75 t34 (bbox t75.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_75_35 : pairOK_exacto t75 t35 = true :=
  pairOK_exacto_of_box t75 t35 (bbox t75.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_75_36 : pairOK_exacto t75 t36 = true :=
  pairOK_exacto_of_box t75 t36 (bbox t75.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_75_37 : pairOK_exacto t75 t37 = true :=
  pairOK_exacto_of_box t75 t37 (bbox t75.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_75_38 : pairOK_exacto t75 t38 = true :=
  pairOK_exacto_of_box t75 t38 (bbox t75.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_75_39 : pairOK_exacto t75 t39 = true :=
  pairOK_exacto_of_box t75 t39 (bbox t75.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_75_40 : pairOK_exacto t75 t40 = true :=
  pairOK_exacto_of_box t75 t40 (bbox t75.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_75_41 : pairOK_exacto t75 t41 = true :=
  pairOK_exacto_of_box t75 t41 (bbox t75.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_75_42 : pairOK_exacto t75 t42 = true :=
  pairOK_exacto_of_box t75 t42 (bbox t75.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_75_43 : pairOK_exacto t75 t43 = true :=
  pairOK_exacto_of_box t75 t43 (bbox t75.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_75_44 : pairOK_exacto t75 t44 = true :=
  pairOK_exacto_of_box t75 t44 (bbox t75.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_75_45 : pairOK_exacto t75 t45 = true :=
  pairOK_exacto_of_box t75 t45 (bbox t75.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_75_46 : pairOK_exacto t75 t46 = true :=
  pairOK_exacto_of_box t75 t46 (bbox t75.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_75_47 : pairOK_exacto t75 t47 = true :=
  pairOK_exacto_of_box t75 t47 (bbox t75.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_75_48 : pairOK_exacto t75 t48 = true :=
  pairOK_exacto_of_edges t75 t48 (bbox t75.verts) (bbox t48.verts) rfl rfl (by
    rw [pairOK_comm, par_48_75]
    simp [colf_75_48])
theorem exacto_75_49 : pairOK_exacto t75 t49 = true :=
  pairOK_exacto_of_box t75 t49 (bbox t75.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_75_50 : pairOK_exacto t75 t50 = true :=
  pairOK_exacto_of_box t75 t50 (bbox t75.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_75_51 : pairOK_exacto t75 t51 = true :=
  pairOK_exacto_of_edges t75 t51 (bbox t75.verts) (bbox t51.verts) rfl rfl (by
    rw [pairOK_comm, par_51_75]
    simp [colf_75_51])
theorem exacto_75_52 : pairOK_exacto t75 t52 = true :=
  pairOK_exacto_of_box t75 t52 (bbox t75.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_75_53 : pairOK_exacto t75 t53 = true :=
  pairOK_exacto_of_edges t75 t53 (bbox t75.verts) (bbox t53.verts) rfl rfl (by
    rw [pairOK_comm, par_53_75]
    simp [colf_75_53])
theorem exacto_75_54 : pairOK_exacto t75 t54 = true :=
  pairOK_exacto_of_edges t75 t54 (bbox t75.verts) (bbox t54.verts) rfl rfl (by
    rw [pairOK_comm, par_54_75]
    simp [colf_75_54])
theorem exacto_75_55 : pairOK_exacto t75 t55 = true :=
  pairOK_exacto_of_box t75 t55 (bbox t75.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_75_56 : pairOK_exacto t75 t56 = true :=
  pairOK_exacto_of_box t75 t56 (bbox t75.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_75_57 : pairOK_exacto t75 t57 = true :=
  pairOK_exacto_of_box t75 t57 (bbox t75.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_75_58 : pairOK_exacto t75 t58 = true :=
  pairOK_exacto_of_box t75 t58 (bbox t75.verts) (bbox t58.verts) rfl rfl (by decide)
theorem exacto_75_59 : pairOK_exacto t75 t59 = true :=
  pairOK_exacto_of_box t75 t59 (bbox t75.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_75_60 : pairOK_exacto t75 t60 = true :=
  pairOK_exacto_of_box t75 t60 (bbox t75.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_75_61 : pairOK_exacto t75 t61 = true :=
  pairOK_exacto_of_box t75 t61 (bbox t75.verts) (bbox t61.verts) rfl rfl (by decide)
theorem exacto_75_62 : pairOK_exacto t75 t62 = true :=
  pairOK_exacto_of_box t75 t62 (bbox t75.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_75_63 : pairOK_exacto t75 t63 = true :=
  pairOK_exacto_of_box t75 t63 (bbox t75.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_75_64 : pairOK_exacto t75 t64 = true :=
  pairOK_exacto_of_box t75 t64 (bbox t75.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_75_65 : pairOK_exacto t75 t65 = true :=
  pairOK_exacto_of_box t75 t65 (bbox t75.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_75_66 : pairOK_exacto t75 t66 = true :=
  pairOK_exacto_of_box t75 t66 (bbox t75.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_75_67 : pairOK_exacto t75 t67 = true :=
  pairOK_exacto_of_box t75 t67 (bbox t75.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_75_68 : pairOK_exacto t75 t68 = true :=
  pairOK_exacto_of_box t75 t68 (bbox t75.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_75_69 : pairOK_exacto t75 t69 = true :=
  pairOK_exacto_of_box t75 t69 (bbox t75.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_75_70 : pairOK_exacto t75 t70 = true :=
  pairOK_exacto_of_box t75 t70 (bbox t75.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_75_71 : pairOK_exacto t75 t71 = true :=
  pairOK_exacto_of_box t75 t71 (bbox t75.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_75_72 : pairOK_exacto t75 t72 = true :=
  pairOK_exacto_of_box t75 t72 (bbox t75.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_75_73 : pairOK_exacto t75 t73 = true :=
  pairOK_exacto_of_box t75 t73 (bbox t75.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_75_74 : pairOK_exacto t75 t74 = true :=
  pairOK_exacto_of_box t75 t74 (bbox t75.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_75_76 : pairOK_exacto t75 t76 = true :=
  pairOK_exacto_of_edges t75 t76 (bbox t75.verts) (bbox t76.verts) rfl rfl (by
    rw [par_75_76]
    simp [colf_75_76])
theorem exacto_76_0 : pairOK_exacto t76 t0 = true :=
  pairOK_exacto_of_box t76 t0 (bbox t76.verts) (bbox t0.verts) rfl rfl (by decide)
theorem exacto_76_1 : pairOK_exacto t76 t1 = true :=
  pairOK_exacto_of_box t76 t1 (bbox t76.verts) (bbox t1.verts) rfl rfl (by decide)
theorem exacto_76_2 : pairOK_exacto t76 t2 = true :=
  pairOK_exacto_of_box t76 t2 (bbox t76.verts) (bbox t2.verts) rfl rfl (by decide)
theorem exacto_76_3 : pairOK_exacto t76 t3 = true :=
  pairOK_exacto_of_box t76 t3 (bbox t76.verts) (bbox t3.verts) rfl rfl (by decide)
theorem exacto_76_4 : pairOK_exacto t76 t4 = true :=
  pairOK_exacto_of_box t76 t4 (bbox t76.verts) (bbox t4.verts) rfl rfl (by decide)
theorem exacto_76_5 : pairOK_exacto t76 t5 = true :=
  pairOK_exacto_of_box t76 t5 (bbox t76.verts) (bbox t5.verts) rfl rfl (by decide)
theorem exacto_76_6 : pairOK_exacto t76 t6 = true :=
  pairOK_exacto_of_box t76 t6 (bbox t76.verts) (bbox t6.verts) rfl rfl (by decide)
theorem exacto_76_7 : pairOK_exacto t76 t7 = true :=
  pairOK_exacto_of_box t76 t7 (bbox t76.verts) (bbox t7.verts) rfl rfl (by decide)
theorem exacto_76_8 : pairOK_exacto t76 t8 = true :=
  pairOK_exacto_of_box t76 t8 (bbox t76.verts) (bbox t8.verts) rfl rfl (by decide)
theorem exacto_76_9 : pairOK_exacto t76 t9 = true :=
  pairOK_exacto_of_box t76 t9 (bbox t76.verts) (bbox t9.verts) rfl rfl (by decide)
theorem exacto_76_10 : pairOK_exacto t76 t10 = true :=
  pairOK_exacto_of_box t76 t10 (bbox t76.verts) (bbox t10.verts) rfl rfl (by decide)
theorem exacto_76_11 : pairOK_exacto t76 t11 = true :=
  pairOK_exacto_of_box t76 t11 (bbox t76.verts) (bbox t11.verts) rfl rfl (by decide)
theorem exacto_76_12 : pairOK_exacto t76 t12 = true :=
  pairOK_exacto_of_edges t76 t12 (bbox t76.verts) (bbox t12.verts) rfl rfl (by
    rw [pairOK_comm, par_12_76]
    simp [colf_76_12])
theorem exacto_76_13 : pairOK_exacto t76 t13 = true :=
  pairOK_exacto_of_edges t76 t13 (bbox t76.verts) (bbox t13.verts) rfl rfl (by
    rw [pairOK_comm, par_13_76]
    simp [colf_76_13])
theorem exacto_76_14 : pairOK_exacto t76 t14 = true :=
  pairOK_exacto_of_box t76 t14 (bbox t76.verts) (bbox t14.verts) rfl rfl (by decide)
theorem exacto_76_15 : pairOK_exacto t76 t15 = true :=
  pairOK_exacto_of_edges t76 t15 (bbox t76.verts) (bbox t15.verts) rfl rfl (by
    rw [pairOK_comm, par_15_76]
    simp [colf_76_15])
theorem exacto_76_16 : pairOK_exacto t76 t16 = true :=
  pairOK_exacto_of_box t76 t16 (bbox t76.verts) (bbox t16.verts) rfl rfl (by decide)
theorem exacto_76_17 : pairOK_exacto t76 t17 = true :=
  pairOK_exacto_of_box t76 t17 (bbox t76.verts) (bbox t17.verts) rfl rfl (by decide)
theorem exacto_76_18 : pairOK_exacto t76 t18 = true :=
  pairOK_exacto_of_box t76 t18 (bbox t76.verts) (bbox t18.verts) rfl rfl (by decide)
theorem exacto_76_19 : pairOK_exacto t76 t19 = true :=
  pairOK_exacto_of_box t76 t19 (bbox t76.verts) (bbox t19.verts) rfl rfl (by decide)
theorem exacto_76_20 : pairOK_exacto t76 t20 = true :=
  pairOK_exacto_of_box t76 t20 (bbox t76.verts) (bbox t20.verts) rfl rfl (by decide)
theorem exacto_76_21 : pairOK_exacto t76 t21 = true :=
  pairOK_exacto_of_box t76 t21 (bbox t76.verts) (bbox t21.verts) rfl rfl (by decide)
theorem exacto_76_22 : pairOK_exacto t76 t22 = true :=
  pairOK_exacto_of_box t76 t22 (bbox t76.verts) (bbox t22.verts) rfl rfl (by decide)
theorem exacto_76_23 : pairOK_exacto t76 t23 = true :=
  pairOK_exacto_of_box t76 t23 (bbox t76.verts) (bbox t23.verts) rfl rfl (by decide)
theorem exacto_76_24 : pairOK_exacto t76 t24 = true :=
  pairOK_exacto_of_box t76 t24 (bbox t76.verts) (bbox t24.verts) rfl rfl (by decide)
theorem exacto_76_25 : pairOK_exacto t76 t25 = true :=
  pairOK_exacto_of_box t76 t25 (bbox t76.verts) (bbox t25.verts) rfl rfl (by decide)
theorem exacto_76_26 : pairOK_exacto t76 t26 = true :=
  pairOK_exacto_of_box t76 t26 (bbox t76.verts) (bbox t26.verts) rfl rfl (by decide)
theorem exacto_76_27 : pairOK_exacto t76 t27 = true :=
  pairOK_exacto_of_box t76 t27 (bbox t76.verts) (bbox t27.verts) rfl rfl (by decide)
theorem exacto_76_28 : pairOK_exacto t76 t28 = true :=
  pairOK_exacto_of_box t76 t28 (bbox t76.verts) (bbox t28.verts) rfl rfl (by decide)
theorem exacto_76_29 : pairOK_exacto t76 t29 = true :=
  pairOK_exacto_of_box t76 t29 (bbox t76.verts) (bbox t29.verts) rfl rfl (by decide)
theorem exacto_76_30 : pairOK_exacto t76 t30 = true :=
  pairOK_exacto_of_box t76 t30 (bbox t76.verts) (bbox t30.verts) rfl rfl (by decide)
theorem exacto_76_31 : pairOK_exacto t76 t31 = true :=
  pairOK_exacto_of_box t76 t31 (bbox t76.verts) (bbox t31.verts) rfl rfl (by decide)
theorem exacto_76_32 : pairOK_exacto t76 t32 = true :=
  pairOK_exacto_of_box t76 t32 (bbox t76.verts) (bbox t32.verts) rfl rfl (by decide)
theorem exacto_76_33 : pairOK_exacto t76 t33 = true :=
  pairOK_exacto_of_box t76 t33 (bbox t76.verts) (bbox t33.verts) rfl rfl (by decide)
theorem exacto_76_34 : pairOK_exacto t76 t34 = true :=
  pairOK_exacto_of_box t76 t34 (bbox t76.verts) (bbox t34.verts) rfl rfl (by decide)
theorem exacto_76_35 : pairOK_exacto t76 t35 = true :=
  pairOK_exacto_of_box t76 t35 (bbox t76.verts) (bbox t35.verts) rfl rfl (by decide)
theorem exacto_76_36 : pairOK_exacto t76 t36 = true :=
  pairOK_exacto_of_box t76 t36 (bbox t76.verts) (bbox t36.verts) rfl rfl (by decide)
theorem exacto_76_37 : pairOK_exacto t76 t37 = true :=
  pairOK_exacto_of_box t76 t37 (bbox t76.verts) (bbox t37.verts) rfl rfl (by decide)
theorem exacto_76_38 : pairOK_exacto t76 t38 = true :=
  pairOK_exacto_of_box t76 t38 (bbox t76.verts) (bbox t38.verts) rfl rfl (by decide)
theorem exacto_76_39 : pairOK_exacto t76 t39 = true :=
  pairOK_exacto_of_box t76 t39 (bbox t76.verts) (bbox t39.verts) rfl rfl (by decide)
theorem exacto_76_40 : pairOK_exacto t76 t40 = true :=
  pairOK_exacto_of_box t76 t40 (bbox t76.verts) (bbox t40.verts) rfl rfl (by decide)
theorem exacto_76_41 : pairOK_exacto t76 t41 = true :=
  pairOK_exacto_of_box t76 t41 (bbox t76.verts) (bbox t41.verts) rfl rfl (by decide)
theorem exacto_76_42 : pairOK_exacto t76 t42 = true :=
  pairOK_exacto_of_box t76 t42 (bbox t76.verts) (bbox t42.verts) rfl rfl (by decide)
theorem exacto_76_43 : pairOK_exacto t76 t43 = true :=
  pairOK_exacto_of_box t76 t43 (bbox t76.verts) (bbox t43.verts) rfl rfl (by decide)
theorem exacto_76_44 : pairOK_exacto t76 t44 = true :=
  pairOK_exacto_of_box t76 t44 (bbox t76.verts) (bbox t44.verts) rfl rfl (by decide)
theorem exacto_76_45 : pairOK_exacto t76 t45 = true :=
  pairOK_exacto_of_box t76 t45 (bbox t76.verts) (bbox t45.verts) rfl rfl (by decide)
theorem exacto_76_46 : pairOK_exacto t76 t46 = true :=
  pairOK_exacto_of_box t76 t46 (bbox t76.verts) (bbox t46.verts) rfl rfl (by decide)
theorem exacto_76_47 : pairOK_exacto t76 t47 = true :=
  pairOK_exacto_of_box t76 t47 (bbox t76.verts) (bbox t47.verts) rfl rfl (by decide)
theorem exacto_76_48 : pairOK_exacto t76 t48 = true :=
  pairOK_exacto_of_box t76 t48 (bbox t76.verts) (bbox t48.verts) rfl rfl (by decide)
theorem exacto_76_49 : pairOK_exacto t76 t49 = true :=
  pairOK_exacto_of_box t76 t49 (bbox t76.verts) (bbox t49.verts) rfl rfl (by decide)
theorem exacto_76_50 : pairOK_exacto t76 t50 = true :=
  pairOK_exacto_of_box t76 t50 (bbox t76.verts) (bbox t50.verts) rfl rfl (by decide)
theorem exacto_76_51 : pairOK_exacto t76 t51 = true :=
  pairOK_exacto_of_box t76 t51 (bbox t76.verts) (bbox t51.verts) rfl rfl (by decide)
theorem exacto_76_52 : pairOK_exacto t76 t52 = true :=
  pairOK_exacto_of_box t76 t52 (bbox t76.verts) (bbox t52.verts) rfl rfl (by decide)
theorem exacto_76_53 : pairOK_exacto t76 t53 = true :=
  pairOK_exacto_of_box t76 t53 (bbox t76.verts) (bbox t53.verts) rfl rfl (by decide)
theorem exacto_76_54 : pairOK_exacto t76 t54 = true :=
  pairOK_exacto_of_edges t76 t54 (bbox t76.verts) (bbox t54.verts) rfl rfl (by
    rw [pairOK_comm, par_54_76]
    simp [colf_76_54])
theorem exacto_76_55 : pairOK_exacto t76 t55 = true :=
  pairOK_exacto_of_box t76 t55 (bbox t76.verts) (bbox t55.verts) rfl rfl (by decide)
theorem exacto_76_56 : pairOK_exacto t76 t56 = true :=
  pairOK_exacto_of_box t76 t56 (bbox t76.verts) (bbox t56.verts) rfl rfl (by decide)
theorem exacto_76_57 : pairOK_exacto t76 t57 = true :=
  pairOK_exacto_of_box t76 t57 (bbox t76.verts) (bbox t57.verts) rfl rfl (by decide)
theorem exacto_76_58 : pairOK_exacto t76 t58 = true :=
  pairOK_exacto_of_edges t76 t58 (bbox t76.verts) (bbox t58.verts) rfl rfl (by
    rw [pairOK_comm, par_58_76]
    simp [colf_76_58])
theorem exacto_76_59 : pairOK_exacto t76 t59 = true :=
  pairOK_exacto_of_box t76 t59 (bbox t76.verts) (bbox t59.verts) rfl rfl (by decide)
theorem exacto_76_60 : pairOK_exacto t76 t60 = true :=
  pairOK_exacto_of_box t76 t60 (bbox t76.verts) (bbox t60.verts) rfl rfl (by decide)
theorem exacto_76_61 : pairOK_exacto t76 t61 = true :=
  pairOK_exacto_of_edges t76 t61 (bbox t76.verts) (bbox t61.verts) rfl rfl (by
    rw [pairOK_comm, par_61_76]
    simp [colf_76_61])
theorem exacto_76_62 : pairOK_exacto t76 t62 = true :=
  pairOK_exacto_of_box t76 t62 (bbox t76.verts) (bbox t62.verts) rfl rfl (by decide)
theorem exacto_76_63 : pairOK_exacto t76 t63 = true :=
  pairOK_exacto_of_box t76 t63 (bbox t76.verts) (bbox t63.verts) rfl rfl (by decide)
theorem exacto_76_64 : pairOK_exacto t76 t64 = true :=
  pairOK_exacto_of_box t76 t64 (bbox t76.verts) (bbox t64.verts) rfl rfl (by decide)
theorem exacto_76_65 : pairOK_exacto t76 t65 = true :=
  pairOK_exacto_of_box t76 t65 (bbox t76.verts) (bbox t65.verts) rfl rfl (by decide)
theorem exacto_76_66 : pairOK_exacto t76 t66 = true :=
  pairOK_exacto_of_box t76 t66 (bbox t76.verts) (bbox t66.verts) rfl rfl (by decide)
theorem exacto_76_67 : pairOK_exacto t76 t67 = true :=
  pairOK_exacto_of_box t76 t67 (bbox t76.verts) (bbox t67.verts) rfl rfl (by decide)
theorem exacto_76_68 : pairOK_exacto t76 t68 = true :=
  pairOK_exacto_of_box t76 t68 (bbox t76.verts) (bbox t68.verts) rfl rfl (by decide)
theorem exacto_76_69 : pairOK_exacto t76 t69 = true :=
  pairOK_exacto_of_box t76 t69 (bbox t76.verts) (bbox t69.verts) rfl rfl (by decide)
theorem exacto_76_70 : pairOK_exacto t76 t70 = true :=
  pairOK_exacto_of_box t76 t70 (bbox t76.verts) (bbox t70.verts) rfl rfl (by decide)
theorem exacto_76_71 : pairOK_exacto t76 t71 = true :=
  pairOK_exacto_of_box t76 t71 (bbox t76.verts) (bbox t71.verts) rfl rfl (by decide)
theorem exacto_76_72 : pairOK_exacto t76 t72 = true :=
  pairOK_exacto_of_box t76 t72 (bbox t76.verts) (bbox t72.verts) rfl rfl (by decide)
theorem exacto_76_73 : pairOK_exacto t76 t73 = true :=
  pairOK_exacto_of_box t76 t73 (bbox t76.verts) (bbox t73.verts) rfl rfl (by decide)
theorem exacto_76_74 : pairOK_exacto t76 t74 = true :=
  pairOK_exacto_of_box t76 t74 (bbox t76.verts) (bbox t74.verts) rfl rfl (by decide)
theorem exacto_76_75 : pairOK_exacto t76 t75 = true :=
  pairOK_exacto_of_edges t76 t75 (bbox t76.verts) (bbox t75.verts) rfl rfl (by
    rw [pairOK_comm, par_75_76]
    simp [colf_76_75])

-- refutacion formal del parche actual en el par (55, 57)
theorem exacto_55_57 : pairOK_exacto t55 t57 = false := by
  decide
theorem exacto_57_55 : pairOK_exacto t57 t55 = false := by
  decide

end HatP1
