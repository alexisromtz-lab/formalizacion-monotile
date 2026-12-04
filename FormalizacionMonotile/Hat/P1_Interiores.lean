import FormalizacionMonotile.Hat.P1_Kernel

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

`sha256` de `P1_Kernel.lean` al generar: `dea3ce596ebe130735ee5fe80021745cfefd46ed33a3cb4272c40b83ecd29a58`.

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

-- valores propios: 77 decisiones pequenas, una por ficha
theorem winding_t0 : winding2Z12 t0.wit t0.verts = 1 := by decide
theorem winding_t1 : winding2Z12 t1.wit t1.verts = 1 := by decide
theorem winding_t2 : winding2Z12 t2.wit t2.verts = 1 := by decide
theorem winding_t3 : winding2Z12 t3.wit t3.verts = -1 := by decide
theorem winding_t4 : winding2Z12 t4.wit t4.verts = 1 := by decide
theorem winding_t5 : winding2Z12 t5.wit t5.verts = 1 := by decide
theorem winding_t6 : winding2Z12 t6.wit t6.verts = 1 := by decide
theorem winding_t7 : winding2Z12 t7.wit t7.verts = 1 := by decide
theorem winding_t8 : winding2Z12 t8.wit t8.verts = 1 := by decide
theorem winding_t9 : winding2Z12 t9.wit t9.verts = -1 := by decide
theorem winding_t10 : winding2Z12 t10.wit t10.verts = 1 := by decide
theorem winding_t11 : winding2Z12 t11.wit t11.verts = 1 := by decide
theorem winding_t12 : winding2Z12 t12.wit t12.verts = 1 := by decide
theorem winding_t13 : winding2Z12 t13.wit t13.verts = 1 := by decide
theorem winding_t14 : winding2Z12 t14.wit t14.verts = 1 := by decide
theorem winding_t15 : winding2Z12 t15.wit t15.verts = -1 := by decide
theorem winding_t16 : winding2Z12 t16.wit t16.verts = 1 := by decide
theorem winding_t17 : winding2Z12 t17.wit t17.verts = 1 := by decide
theorem winding_t18 : winding2Z12 t18.wit t18.verts = 1 := by decide
theorem winding_t19 : winding2Z12 t19.wit t19.verts = 1 := by decide
theorem winding_t20 : winding2Z12 t20.wit t20.verts = 1 := by decide
theorem winding_t21 : winding2Z12 t21.wit t21.verts = 1 := by decide
theorem winding_t22 : winding2Z12 t22.wit t22.verts = 1 := by decide
theorem winding_t23 : winding2Z12 t23.wit t23.verts = 1 := by decide
theorem winding_t24 : winding2Z12 t24.wit t24.verts = 1 := by decide
theorem winding_t25 : winding2Z12 t25.wit t25.verts = 1 := by decide
theorem winding_t26 : winding2Z12 t26.wit t26.verts = 1 := by decide
theorem winding_t27 : winding2Z12 t27.wit t27.verts = -1 := by decide
theorem winding_t28 : winding2Z12 t28.wit t28.verts = 1 := by decide
theorem winding_t29 : winding2Z12 t29.wit t29.verts = 1 := by decide
theorem winding_t30 : winding2Z12 t30.wit t30.verts = 1 := by decide
theorem winding_t31 : winding2Z12 t31.wit t31.verts = 1 := by decide
theorem winding_t32 : winding2Z12 t32.wit t32.verts = 1 := by decide
theorem winding_t33 : winding2Z12 t33.wit t33.verts = -1 := by decide
theorem winding_t34 : winding2Z12 t34.wit t34.verts = 1 := by decide
theorem winding_t35 : winding2Z12 t35.wit t35.verts = 1 := by decide
theorem winding_t36 : winding2Z12 t36.wit t36.verts = 1 := by decide
theorem winding_t37 : winding2Z12 t37.wit t37.verts = 1 := by decide
theorem winding_t38 : winding2Z12 t38.wit t38.verts = 1 := by decide
theorem winding_t39 : winding2Z12 t39.wit t39.verts = -1 := by decide
theorem winding_t40 : winding2Z12 t40.wit t40.verts = 1 := by decide
theorem winding_t41 : winding2Z12 t41.wit t41.verts = 1 := by decide
theorem winding_t42 : winding2Z12 t42.wit t42.verts = 1 := by decide
theorem winding_t43 : winding2Z12 t43.wit t43.verts = 1 := by decide
theorem winding_t44 : winding2Z12 t44.wit t44.verts = 1 := by decide
theorem winding_t45 : winding2Z12 t45.wit t45.verts = 1 := by decide
theorem winding_t46 : winding2Z12 t46.wit t46.verts = 1 := by decide
theorem winding_t47 : winding2Z12 t47.wit t47.verts = -1 := by decide
theorem winding_t48 : winding2Z12 t48.wit t48.verts = 1 := by decide
theorem winding_t49 : winding2Z12 t49.wit t49.verts = 1 := by decide
theorem winding_t50 : winding2Z12 t50.wit t50.verts = 1 := by decide
theorem winding_t51 : winding2Z12 t51.wit t51.verts = 1 := by decide
theorem winding_t52 : winding2Z12 t52.wit t52.verts = 1 := by decide
theorem winding_t53 : winding2Z12 t53.wit t53.verts = -1 := by decide
theorem winding_t54 : winding2Z12 t54.wit t54.verts = 1 := by decide
theorem winding_t55 : winding2Z12 t55.wit t55.verts = 1 := by decide
theorem winding_t56 : winding2Z12 t56.wit t56.verts = 1 := by decide
theorem winding_t57 : winding2Z12 t57.wit t57.verts = 1 := by decide
theorem winding_t58 : winding2Z12 t58.wit t58.verts = 1 := by decide
theorem winding_t59 : winding2Z12 t59.wit t59.verts = -1 := by decide
theorem winding_t60 : winding2Z12 t60.wit t60.verts = 1 := by decide
theorem winding_t61 : winding2Z12 t61.wit t61.verts = 1 := by decide
theorem winding_t62 : winding2Z12 t62.wit t62.verts = 1 := by decide
theorem winding_t63 : winding2Z12 t63.wit t63.verts = 1 := by decide
theorem winding_t64 : winding2Z12 t64.wit t64.verts = 1 := by decide
theorem winding_t65 : winding2Z12 t65.wit t65.verts = 1 := by decide
theorem winding_t66 : winding2Z12 t66.wit t66.verts = 1 := by decide
theorem winding_t67 : winding2Z12 t67.wit t67.verts = -1 := by decide
theorem winding_t68 : winding2Z12 t68.wit t68.verts = 1 := by decide
theorem winding_t69 : winding2Z12 t69.wit t69.verts = 1 := by decide
theorem winding_t70 : winding2Z12 t70.wit t70.verts = 1 := by decide
theorem winding_t71 : winding2Z12 t71.wit t71.verts = 1 := by decide
theorem winding_t72 : winding2Z12 t72.wit t72.verts = 1 := by decide
theorem winding_t73 : winding2Z12 t73.wit t73.verts = 1 := by decide
theorem winding_t74 : winding2Z12 t74.wit t74.verts = 1 := by decide
theorem winding_t75 : winding2Z12 t75.wit t75.verts = 1 := by decide
theorem winding_t76 : winding2Z12 t76.wit t76.verts = 1 := by decide

/-- Cada fila: el testigo de `t` no enrolla alrededor de las otras 76. -/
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
theorem disjRow_t57 : disjRow t57 = true := by decide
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

/-- Las 77 filas propias, reducidas con los valores anteriores. -/
theorem selfRow_all : tilesL.all selfRow = true := by
  simp [tilesL, selfRow, winding_t0, winding_t1, winding_t2, winding_t3, winding_t4, winding_t5, winding_t6, winding_t7, winding_t8, winding_t9, winding_t10, winding_t11, winding_t12, winding_t13, winding_t14, winding_t15, winding_t16, winding_t17, winding_t18, winding_t19, winding_t20, winding_t21, winding_t22, winding_t23, winding_t24, winding_t25, winding_t26, winding_t27, winding_t28, winding_t29, winding_t30, winding_t31, winding_t32, winding_t33, winding_t34, winding_t35, winding_t36, winding_t37, winding_t38, winding_t39, winding_t40, winding_t41, winding_t42, winding_t43, winding_t44, winding_t45, winding_t46, winding_t47, winding_t48, winding_t49, winding_t50, winding_t51, winding_t52, winding_t53, winding_t54, winding_t55, winding_t56, winding_t57, winding_t58, winding_t59, winding_t60, winding_t61, winding_t62, winding_t63, winding_t64, winding_t65, winding_t66, winding_t67, winding_t68, winding_t69, winding_t70, winding_t71, winding_t72, winding_t73, winding_t74, winding_t75, winding_t76]

theorem disjRow_all : tilesL.all disjRow = true := by
  simp [tilesL, disjRow_t0, disjRow_t1, disjRow_t2, disjRow_t3, disjRow_t4, disjRow_t5, disjRow_t6, disjRow_t7, disjRow_t8, disjRow_t9, disjRow_t10, disjRow_t11, disjRow_t12, disjRow_t13, disjRow_t14, disjRow_t15, disjRow_t16, disjRow_t17, disjRow_t18, disjRow_t19, disjRow_t20, disjRow_t21, disjRow_t22, disjRow_t23, disjRow_t24, disjRow_t25, disjRow_t26, disjRow_t27, disjRow_t28, disjRow_t29, disjRow_t30, disjRow_t31, disjRow_t32, disjRow_t33, disjRow_t34, disjRow_t35, disjRow_t36, disjRow_t37, disjRow_t38, disjRow_t39, disjRow_t40, disjRow_t41, disjRow_t42, disjRow_t43, disjRow_t44, disjRow_t45, disjRow_t46, disjRow_t47, disjRow_t48, disjRow_t49, disjRow_t50, disjRow_t51, disjRow_t52, disjRow_t53, disjRow_t54, disjRow_t55, disjRow_t56, disjRow_t57, disjRow_t58, disjRow_t59, disjRow_t60, disjRow_t61, disjRow_t62, disjRow_t63, disjRow_t64, disjRow_t65, disjRow_t66, disjRow_t67, disjRow_t68, disjRow_t69, disjRow_t70, disjRow_t71, disjRow_t72, disjRow_t73, disjRow_t74, disjRow_t75, disjRow_t76]

/-- **Enrollamiento propio**: el testigo de cada ficha enrolle `+1` o
`-1` alrededor de su propia frontera; nunca `0` ni un entero mayor. -/
theorem winding_self :
    ∀ t ∈ tilesL, winding2Z12 t.wit t.verts = 1 ∨ winding2Z12 t.wit t.verts = -1 := by
  intro t ht
  have h : selfRow t = true := (List.all_eq_true.mp selfRow_all) t ht
  simpa [selfRow, Bool.or_eq_true, beq_iff_eq] using h

/-- **Enrollamiento ajeno nulo**: para las 5 852 parejas ordenadas de
fichas distintas, el testigo de una no enrolla alrededor de la otra.

Ojo: `0` es el valor del entero, no una prueba de que el punto este
fuera. La no-contencion se certifica con `pairOK`; la disjuncion estricta
de interiores necesita Jordan y no se afirma aqui. -/
theorem winding_disjoint :
    ∀ t ∈ tilesL, ∀ s ∈ tilesL, t ≠ s → winding2Z12 t.wit s.verts = 0 := by
  intro t ht s hs hne
  have h1 : disjRow t = true := (List.all_eq_true.mp disjRow_all) t ht
  have h2 : ((s == t) || (winding2Z12 t.wit s.verts == 0)) = true :=
    (List.all_eq_true.mp h1) s hs
  rcases (Bool.or_eq_true _ _).mp h2 with hst | h0
  · exact absurd (beq_iff_eq.mp hst).symm hne
  · exact beq_iff_eq.mp h0

/-- El recuento que cubre `winding_disjoint`. -/
theorem paresOrdenados_eq : paresOrdenados = 5852 := by decide

#print axioms HatP1I.winding_self
#print axioms HatP1I.winding_disjoint
#print axioms HatP1I.paresOrdenados_eq

end HatP1I
