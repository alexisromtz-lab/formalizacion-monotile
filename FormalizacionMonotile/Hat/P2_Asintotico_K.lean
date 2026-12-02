import FormalizacionMonotile.Hat.P2_Sustitucion
import FormalizacionMonotile.Hat.P2_Potencias

/-! # P2-Asintótico-K — la cota de crecimiento para **todo** `k : Nat`

`P2_Potencias` cierra la maquinaria de matrices (`mm_assoc`, `mv_mm`, `mv_mpow_succ`)
y verifica las cinco primeras iteraciones contra `HatP2.totalHats`, pero deja el
hueco `H5` abierto: `6 ^ k ≤ totalHatsF k` sólo estaba demostrado para `k ≤ 3`
(`hatsF_cota_k3`). Este módulo lo cierra para **todo** `k : Nat`, sin Mathlib, sin
`sorry` y sin `native_decide`.

## Cómo se cierra, y por qué no hace falta conmutar potencias

La tentación es demostrar `M ^ k · M = M · M ^ k` y luego inducir sobre la
recurrencia directa. No es necesario y además está prohibido por la orientación
correcta de `mv_mpow_succ`:

    mv (mpow A (k+1)) v = mv (mpow A k) (mv A v)

Todo lo que hace falta es un **funcional lineal de crecimiento** `u = (6, 1, 2, 4)`
que sea un subautovector izquierdo de `M` con holgura no negativa componente a
componente:

    uᵀ M = (37, 6, 22, 26)  ≥  6 · (6, 1, 2, 4) = 6 uᵀ      (holgura 1, 0, 10, 2)

de modo que `u · (M v) − 6 (u · v) = v 0 + 10 v 2 + 2 v 3 ≥ 0` sobre vectores no
negativos. Y el vector de composición `v0 = (10, 1, 8, 10)` domina a `u`
componente a componente, con `u · h0 = 37`, de donde

    37 · 6 ^ k  ≤  u · (M ^ k h0)  ≤  v0 · (M ^ k h0) = totalHatsF k.

## Por qué la inducción va sobre cuatro componentes y no sobre `∀ i`

`VecF` es total (`Nat → Int`), así que una afirmación como `0 ≤ mv Mf v i` para
`i` **simbólico** deja dentro del objetivo los `match` de `Mf` sobre índices
literales sin reducir, y `omega` no los ve. La afirmación correcta es la de las
cuatro componentes que el parche usa:

    Nonneg4 v  :=  0 ≤ v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2 ∧ 0 ≤ v 3

Con eso todos los índices del desarrollo son **literales**, `simp only` reduce los
`match` de `Mf` a sus valores y `omega` cierra la aritmética lineal entera.
-/

open HatP2P

namespace HatP2K

/-- Funcional lineal de crecimiento: `u = (6, 1, 2, 4)`. -/
def u : VecF := fun i =>
  match i with
  | 0 => 6 | 1 => 1 | 2 => 2 | 3 => 4 | _ => 0

/-- No negatividad de las cuatro componentes que el parche usa. -/
def Nonneg4 (v : VecF) : Prop := 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2 ∧ 0 ≤ v 3

/-- El vector de composición del parche es no negativo en sus cuatro componentes. -/
theorem h0f_nonneg : Nonneg4 h0f := by
  simp only [Nonneg4, h0f]
  omega

/-- Un paso de inflación preserva la no negatividad (todos los coeficientes de
`Mf` son no negativos). -/
theorem step_nonneg (v : VecF) (hv : Nonneg4 v) : Nonneg4 (mv Mf v) := by
  simp only [Nonneg4, mv, Mf] at *
  omega

/-- **Paso clave**: sobre vectores no negativos, un paso de inflación multiplica
por al menos `6` la forma lineal `u · ·`. La holgura es `v 0 + 10 v 2 + 2 v 3`. -/
theorem step_dot (v : VecF) (hv : Nonneg4 v) : 6 * dv u v ≤ dv u (mv Mf v) := by
  simp only [dv, mv, Mf, u, Nonneg4] at *
  omega

/-- El parche base tiene `u · h0 = 37`. -/
theorem dot_u_h0 : dv u h0f = 37 := by decide

/-- `v0` domina a `u` componente a componente, así que el funcional de crecimiento
acota por debajo el conteo real de sombreros. -/
theorem dot_le_total (x : VecF) (hx : Nonneg4 x) : dv u x ≤ dv v0f x := by
  simp only [dv, v0f, u, Nonneg4] at *
  omega

/-- `6 ^ k > 0` sobre los enteros. -/
theorem pow6_pos (k : Nat) : 0 < (6 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; exact Int.mul_pos ih (by decide)

/-- `6 ^ k ≥ 0` sobre los enteros. -/
theorem pow6_nonneg (k : Nat) : 0 ≤ (6 : Int) ^ k := Int.le_of_lt (pow6_pos k)

/-- **Invariante inductivo.** Para todo `k` y todo vector no negativo `v`:

* la forma lineal `u · ·` se multiplica por al menos `6 ^ k`, y
* el iterado `M ^ k v` sigue siendo no negativo. -/
theorem dot_mpow (k : Nat) : ∀ v : VecF, Nonneg4 v →
    (6 : Int) ^ k * dv u v ≤ dv u (mv (mpow Mf k) v) ∧
      Nonneg4 (mv (mpow Mf k) v) := by
  induction k with
  | zero =>
      intro v hv
      constructor
      · simp [mpow, I4, mv, dv, u, Nonneg4] at *
      · simpa [mpow, I4, mv, Nonneg4] using hv
  | succ n ih =>
      intro v hv
      have hs : 6 * dv u v ≤ dv u (mv Mf v) := step_dot v hv
      have hn : Nonneg4 (mv Mf v) := step_nonneg v hv
      have hI := ih (mv Mf v) hn
      rw [mv_mpow_succ]
      refine ⟨?_, hI.2⟩
      rw [Int.pow_succ, Int.mul_assoc]
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hs (pow6_nonneg n)) hI.1

/-- **`H5` cerrado para todo `k : Nat`**: el parche de nivel `k` tiene al menos
`6 ^ k` sombreros. La tasa `φ⁴ ≈ 6.854` queda así acotada por debajo con un
entero, que es lo que la aperiodicidad necesita: el crecimiento no es el de
ningún período entero. -/
theorem totalHats_all_k (k : Nat) : (6 : Int) ^ k ≤ totalHatsF k := by
  have h := dot_mpow k h0f h0f_nonneg
  have hc : dv u (mv (mpow Mf k) h0f) ≤ totalHatsF k := by
    have hn := h.2
    simp only [Nonneg4] at hn
    simp only [totalHatsF, dv, v0f, u]
    omega
  calc (6 : Int) ^ k = (6 : Int) ^ k * 1 := by rw [Int.mul_one]
    _ ≤ (6 : Int) ^ k * 37 :=
        Int.mul_le_mul_of_nonneg_left (by decide) (pow6_nonneg k)
    _ = (6 : Int) ^ k * dv u h0f := by rw [dot_u_h0]
    _ ≤ dv u (mv (mpow Mf k) h0f) := h.1
    _ ≤ totalHatsF k := hc

/-- La cota universal reproduce la de `P2_Sustitucion` en `k = 3` (`6 ^ 3 = 216 ≤
26 551`), sin `decide` sobre el exponente. -/
theorem cota_k3_desde_all_k : (6 : Int) ^ 3 ≤ totalHatsF 3 := totalHats_all_k 3

#print axioms h0f_nonneg
#print axioms step_nonneg
#print axioms step_dot
#print axioms dot_u_h0
#print axioms dot_le_total
#print axioms pow6_pos
#print axioms dot_mpow
#print axioms totalHats_all_k

end HatP2K
