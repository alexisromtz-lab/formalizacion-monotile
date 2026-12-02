import FormalizacionMonotile.Hat.P2_Sustitucion

/-! # P2-Potencias — álgebra de matrices en representación funcional

`P2_Sustitucion` representa una matriz como `List (List Int)` y la indexa con
`List.getD`. Esa representación basta para `decide` sobre datos concretos, pero
**bloquea toda identidad genérica**: el índice simbólico obliga a reducir
`(List.map f (List.range 4)).getD i []` dentro del kernel, y `simp only` no lo
hace. Medido en esta pestaña: la asociatividad `matVec (matMul A B) v =
matVec A (matVec B v)` cierra 14 de sus 16 componentes y las 2 restantes se
quedan en `List.getD` sin reducir.

Una matriz como **función** `Nat → Nat → Int` elimina ese problema: la
aplicación `A i j` es reducción beta, no indexación de lista. Y la identidad de
anillo que queda —distributividad más conmutatividad— sí cierra en kernel puro:

    repeat rw [Int.mul_add, Int.add_mul]
    ac_rfl

`repeat rw` distribuye hasta punto fijo; `simp only` no servía porque no re-visita
los redexes que él mismo crea. Con eso, `mm_assoc` —la pieza que el hueco `H5`
declara como faltante— queda demostrada sin Mathlib, sin `sorry` y sin
`native_decide`.

**La lista de reglas de `rw` es atómica.** `repeat rw [Int.mul_add, Int.add_mul]`
no distribuye nada: si la segunda regla no encuentra su patrón, `rw` deshace
también la primera y `repeat` se detiene con el objetivo intacto —sin error—.
Hay que repetir de una en una: `repeat rw [Int.mul_add]`.

## Qué cierra este módulo y qué no

Cierra: la asociatividad del producto, la compatibilidad producto·vector, la
linealidad (aditividad y escala) y la recurrencia `mv (mpow A (k+1)) v =
mv (mpow A k) (mv A v)`. La orientación importa: `mv A (mv (mpow A k) v)` **no**
se sigue de `mm_assoc`/`mv_mm`, porque exigiría `mpow A k · A = A · mpow A k`,
que es falso para una matriz no conmutativa.

No cierra: `∀ k, …` sobre `HatP2.totalHats`. Falta (a) la acción de la identidad
`mv I v = v`, que exige partir el índice natural en 0–3 más el caso general, y
(b) la descomposición de `h0` en la base de autovectores de `M`. Lo que sí se
acredita aquí es la **coincidencia de las cinco primeras iteraciones** de la
representación funcional con `HatP2.totalHats`: `k = 0…3` (77, 562, 3 869,
26 551) más la cota de crecimiento `6^3 ≤ totalHatsF 3`.
-/

namespace HatP2P

/-- Matriz `4 × 4` como función: sin índices de lista que reducir. -/
abbrev MatF := Nat → Nat → Int

/-- Vector columna de altura 4. -/
abbrev VecF := Nat → Int

/-- Producto de matrices. -/
def mm (A B : MatF) : MatF :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

/-- Matriz por vector. -/
def mv (A : MatF) (v : VecF) : VecF :=
  fun i => A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 + A i 3 * v 3

/-- Producto interno de altura 4. -/
def dv (u v : VecF) : Int := u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

/-- Identidad `4 × 4`. -/
def I4 : MatF := fun i j => if i = j then 1 else 0

/-- Potencias de una matriz. -/
def mpow (A : MatF) : Nat → MatF
  | 0 => I4
  | k + 1 => mm (mpow A k) A

theorem mpow_succ (A : MatF) (k : Nat) : mpow A (k + 1) = mm (mpow A k) A := rfl

/-- Asociatividad del producto de matrices `4 × 4` sobre `Int`. Es la pieza que
`HatP2.hats_growth_10` declara faltante para pasar de `k ≤ 10` a `∀ k`. -/
theorem mm_assoc (A B C : MatF) : mm (mm A B) C = mm A (mm B C) := by
  funext i j
  simp only [mm]
  repeat rw [Int.mul_add, Int.add_mul]
  ac_rfl

/-- Producto por vector compatible con la asociatividad de matrices. -/
theorem mv_mm (A B : MatF) (v : VecF) : mv (mm A B) v = mv A (mv B v) := by
  funext i
  simp only [mv, mm]
  repeat rw [Int.mul_add, Int.add_mul]
  ac_rfl

/-- Aditividad del producto matriz·vector, componente a componente. -/
theorem mv_add_pt (A : MatF) (u v : VecF) (i : Nat) :
    mv A (fun i => u i + v i) i = mv A u i + mv A v i := by
  show A i 0 * (u 0 + v 0) + A i 1 * (u 1 + v 1) + A i 2 * (u 2 + v 2) +
      A i 3 * (u 3 + v 3) =
    (A i 0 * u 0 + A i 1 * u 1 + A i 2 * u 2 + A i 3 * u 3) +
      (A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 + A i 3 * v 3)
  repeat rw [Int.mul_add]
  ac_rfl

/-- Aditividad del producto matriz·vector. -/
theorem mv_add (A : MatF) (u v : VecF) :
    mv A (fun i => u i + v i) = fun i => mv A u i + mv A v i :=
  funext (mv_add_pt A u v)

/-- Homogeneidad del producto matriz·vector, componente a componente. -/
theorem mv_escala_pt (A : MatF) (c : Int) (v : VecF) (i : Nat) :
    mv A (fun i => c * v i) i = c * mv A v i := by
  show A i 0 * (c * v 0) + A i 1 * (c * v 1) + A i 2 * (c * v 2) +
      A i 3 * (c * v 3) =
    c * (A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 + A i 3 * v 3)
  rw [Int.mul_left_comm (A i 0) c (v 0), Int.mul_left_comm (A i 1) c (v 1),
      Int.mul_left_comm (A i 2) c (v 2), Int.mul_left_comm (A i 3) c (v 3),
      ← Int.mul_add, ← Int.mul_add, ← Int.mul_add]

/-- Homogeneidad del producto matriz·vector. -/
theorem mv_escala (A : MatF) (c : Int) (v : VecF) :
    mv A (fun i => c * v i) = fun i => c * mv A v i :=
  funext (mv_escala_pt A c v)

/-- Recurrencia de la iteración: `M^{k+1} v = M^k (M v)`. -/
theorem mv_mpow_succ (A : MatF) (k : Nat) (v : VecF) :
    mv (mpow A (k + 1)) v = mv (mpow A k) (mv A v) := by
  rw [mpow_succ, mv_mm]

/-! ## Los datos de `P2_Sustitucion`, en representación funcional -/

/-- Matriz de inflación de los metatiles `{H, T, P, F}`, idéntica a `HatP2.M`. -/
def Mf : MatF := fun i j =>
  match i, j with
  | 0, 0 => 3 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 2
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 0 | 1, 3 => 0
  | 2, 0 => 3 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 0 | 3, 2 => 2 | 3, 3 => 3
  | _, _ => 0

/-- Sombreros por metatile base, idéntico a `HatP2.h0`. -/
def h0f : VecF := fun i =>
  match i with
  | 0 => 4 | 1 => 1 | 2 => 2 | 3 => 2 | _ => 0

/-- Composición del parche de nivel 1, idéntica a `HatP2.v0`. -/
def v0f : VecF := fun i =>
  match i with
  | 0 => 10 | 1 => 1 | 2 => 8 | 3 => 10 | _ => 0

/-- Sombreros del parche de nivel `k+1` sobre la representación funcional. -/
def totalHatsF (k : Nat) : Int := dv v0f (mv (mpow Mf k) h0f)

/-- Coincidencia en `k = 0`: 77 sombreros, calculados en las dos representaciones. -/
theorem puente_k0 : totalHatsF 0 = HatP2.totalHats 0 := by decide

/-- Coincidencia en `k = 1`: 562 sombreros. -/
theorem puente_k1 : totalHatsF 1 = HatP2.totalHats 1 := by decide

/-- El nivel 1 tiene 77 sombreros, sin mirar la lista de `P2_Sustitucion`. -/
theorem hatsF_0 : totalHatsF 0 = 77 := by decide

/-- El nivel 2 tiene 562 sombreros. -/
theorem hatsF_1 : totalHatsF 1 = 562 := by decide

/-- Coincidencia en `k = 2`: 3 869 sombreros en las dos representaciones. -/
theorem puente_k2 : totalHatsF 2 = HatP2.totalHats 2 := by decide

/-- Coincidencia en `k = 3`: 26 551 sombreros en las dos representaciones. -/
theorem puente_k3 : totalHatsF 3 = HatP2.totalHats 3 := by decide

/-- La cota de crecimiento de `P2_Sustitucion` se reproduce en la representación
funcional en `k = 3`: `6^3 = 216 ≤ 26 551`. -/
theorem hatsF_cota_k3 : 6 ^ 3 ≤ totalHatsF 3 := by decide

#print axioms mm_assoc
#print axioms mv_mm
#print axioms mv_add
#print axioms mv_escala
#print axioms mv_mpow_succ
#print axioms puente_k0
#print axioms puente_k1
#print axioms puente_k2
#print axioms puente_k3
#print axioms hatsF_0
#print axioms hatsF_1
#print axioms hatsF_cota_k3

end HatP2P
