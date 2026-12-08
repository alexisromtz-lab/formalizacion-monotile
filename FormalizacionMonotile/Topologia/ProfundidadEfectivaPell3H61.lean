/-
  H61: teoria efectiva de la profundidad de Pell-3.

  H60 dejo la profundidad descrita por una caja y una ley extremal, pero con
  dos cotas lineales (`n <= -K` y `n <= H`) que no son la escala correcta, y
  con la ley condicionada a `n > 0`.  Este modulo cierra la teoria efectiva:

  * **A (efectividad).**  El signo de la evaluacion tiene un solo cruce: si ya
    es no negativo en `k`, lo es en todo indice posterior.  De ahi sale la ley
    local `EsProfundidad H K (m+1) <-> 0 <= eval (m+1) y eval m < 0`, que
    decide la profundidad con dos evaluaciones, la ley de paso por `mu`, y el
    caso `n = 0`: la ley extremal se vuelve una dicotomia total.
  * **B (escala y constante).**  El numerador de Pell crece al menos como `2^n`,
    de modo que la profundidad es `O(log H)` y no `O(H)`: la cota lineal de
    H60 era exponencialmente holgada.  El factor `3` que H60 usaba no es
    decorativo: `3 (2|K| - H) <= |K|` se sigue solo de `H > 0` y `H^2 > 3K^2`,
    y ninguna constante entera `c >= 4` es universal (la raya `(26, -15)` las
    refuta todas).  H59 habia probado el caso `H + 2K < 0` con margen uno;
    aqui se elimina esa hipotesis y se anade la optimalidad.
  * **C (totalidad y saturacion).**  `umbral_pell` (H55) hace que la busqueda
    de la profundidad termine: existe siempre, y se acota por induccion fuerte
    sobre el umbral.  La rejilla es monotona en `k`, asi que saturar hasta `N`
    equivale a saturar en `N`: la clasificacion es el cuadrante
    `a_N <= H`, `b_N <= -K`.  Saturar no es tener profundidad `>= N`: el
    funcional `(8, -4)` tiene profundidad `1` y satura hasta `2`.

  Sin `sorry`, sin `admit`, sin `native_decide` y sin axiomas propios.
-/

import FormalizacionMonotile.Topologia.FraccionContinuaPell3WickEisensteinH60

set_option maxHeartbeats 1000000

namespace ProfundidadEfectivaPell3H61

open FraccionContinuaPell3WickEisensteinH60
open RapidezPell3TorsionMediaCierreNilpotenteH59
open VentanaPell3ClasificacionOrbitaUnidadH56
open InflacionSpectreZ12EulerHodgeH35
open BiseccionProfundidadPell3ContraccionComplejo4H58
open DeterminanteBloquesRango8Complejo4TerminosSeparacionH55
open GiroEstabilidadH21

/-! ## Tramo A: efectividad de la profundidad -/

/-- **Profundidad cero.**  El caso `n = 0` que H60 dejaba fuera no exige
ningun indice anterior: solo que la evaluacion en el origen no sea negativa. -/
theorem profundidad_cero (H K : Int) :
    EsProfundidad H K 0 ↔ 0 ≤ K := by
  simp [EsProfundidad, eval_cero]

/-- **Cruce unico.**  Si `eval` ya es no negativa en `k < m`, no puede ser
negativa en `m`: el cociente `a_n / b_n` de convergentes es estrictamente
decreciente (`det_raza`) y `-K > 0` conserva la desigualdad. -/
theorem eval_neg_de_menores (H K : Int) (hK : K < 0) (m k : Nat)
    (hk : k < m) (hprev : eval H K m < 0) (hge : 0 ≤ eval H K k) : False := by
  have hc : 0 < -K := by omega
  have hm : 0 < m := by omega
  have hbm : 0 < (parMu m).2 :=
    VentanaPell3ClasificacionOrbitaUnidadH56.parMu_b_pos m hm
  have hcK : (-K) * (parMu k).1 ≤ H * (parMu k).2 := by
    have h1 : K * (parMu k).1 = - ((-K) * (parMu k).1) := by grind
    simp only [eval, h1] at hge
    omega
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : eval H K 0 = K := eval_cero H K
    omega
  · have hbk : 0 < (parMu k).2 :=
      VentanaPell3ClasificacionOrbitaUnidadH56.parMu_b_pos k (by omega)
    have hdet := det_raza k m (by omega)
    have hbpos : 0 < (parMu (m - k)).2 :=
      VentanaPell3ClasificacionOrbitaUnidadH56.parMu_b_pos (m - k) (by omega)
    have hratio : (parMu m).1 * (parMu k).2 < (parMu k).1 * (parMu m).2 := by
      omega
    have h2 : (-K) * ((parMu m).1 * (parMu k).2) <
        (-K) * ((parMu k).1 * (parMu m).2) :=
      Int.mul_lt_mul_of_pos_left hratio hc
    have hmul := Int.mul_le_mul_of_nonneg_right hcK (Int.le_of_lt hbm)
    have h1 : (-K) * ((parMu k).1 * (parMu m).2) ≤
        H * ((parMu k).2 * (parMu m).2) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]
      exact hmul
    have hchain : (-K) * ((parMu m).1 * (parMu k).2) <
        H * ((parMu k).2 * (parMu m).2) :=
      Int.lt_of_lt_of_le h2 h1
    have hchain2 : (-K) * ((parMu m).1 * (parMu k).2) <
        H * ((parMu m).2 * (parMu k).2) := by
      rw [Int.mul_comm (parMu k).2 (parMu m).2] at hchain
      exact hchain
    have hchain3 : ((-K) * (parMu m).1) * (parMu k).2 <
        (H * (parMu m).2) * (parMu k).2 := by
      rw [Int.mul_assoc, Int.mul_assoc]
      exact hchain2
    have hcancel : (-K) * (parMu m).1 < H * (parMu m).2 :=
      Int.lt_of_mul_lt_mul_right hchain3 (Int.le_of_lt hbk)
    have h1' : K * (parMu m).1 = - ((-K) * (parMu m).1) := by grind
    simp only [eval, h1'] at hprev
    omega

/-- **El signo no vuelve atras.**  Si la evaluacion es no negativa en `k`,
lo es en todo indice posterior. -/
theorem eval_nonneg_de_menores (H K : Int) (hK : K < 0) (m k : Nat)
    (hk : k < m) (h : 0 ≤ eval H K k) : 0 ≤ eval H K m := by
  by_cases hm : 0 ≤ eval H K m
  · exact hm
  · exfalso
    exact eval_neg_de_menores H K hK m k hk (Int.not_le.mp hm) h

/-- **Ley local de la profundidad.**  Para `K < 0` basta comprobar el indice
`n` y su antecesor: el cruce unico propaga el signo hacia atras. -/
theorem profundidad_local_succ (H K : Int) (hK : K < 0) (m : Nat) :
    EsProfundidad H K (m + 1) ↔ 0 ≤ eval H K (m + 1) ∧ eval H K m < 0 := by
  constructor
  · intro h
    exact ⟨h.1, h.2 m (by omega)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro k hk
    by_cases hkm : k = m
    · subst hkm; exact h2
    · have hlt : k < m := by omega
      by_cases hneg : eval H K k < 0
      · exact hneg
      · exfalso
        exact eval_neg_de_menores H K hK m k hlt h2 (by omega)

/-- **Ley de paso.**  Bajo `K < 0`, restar uno a la profundidad es aplicar
`mu`: la accion de `2 + sqrt 3` desplaza el indice. -/
theorem profundidad_paso (H K : Int) (hK : K < 0) (n : Nat) :
    EsProfundidad H K (n + 1) ↔
      EsProfundidad (muH H K) (muK H K) n := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [eval_desplazamiento]; exact h.1
    · intro k hk
      rw [eval_desplazamiento]
      exact h.2 (k + 1) (by omega)
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← eval_desplazamiento]; exact h.1
    · intro k hk
      cases k with
      | zero => rw [eval_cero]; exact hK
      | succ k =>
          rw [← eval_desplazamiento]
          exact h.2 k (by omega)

/-- **Ley extremal total (dicotomia).**  La ley de H60 se probaba para
`n > 0`; el caso `n = 0` no es un hueco: equivale exactamente a `0 <= K`. -/
theorem profundidad_dicotomia (H K : Int) (n : Nat) (h : EsProfundidad H K n) :
    (n = 0 ∧ 0 ≤ K) ∨
      (0 < n ∧ (parMu n).1 ≤ H ∧ (parMu n).2 ≤ -K) := by
  cases n with
  | zero => exact Or.inl ⟨rfl, by simpa [EsProfundidad, eval_cero] using h.1⟩
  | succ m =>
      obtain ⟨ha, hb⟩ := profundidad_extrema H K (m + 1) (by omega) h
      exact Or.inr ⟨by omega, ha, hb⟩

/-! ## Tramo B: escala logaritmica y constante optima -/

/-- El numerador de Pell crece al menos como `2^n`. -/
theorem parMu_a_ge_dos_pow (n : Nat) : (2 : Int) ^ n ≤ (parMu n).1 := by
  induction n with
  | zero => decide
  | succ k ih =>
      rw [parMu_succ, Int.pow_succ]
      have hb : 0 ≤ (parMu k).2 :=
        (CotizacionPell3ConoMatricialH52.parMu_pos k).2
      have h2 : (2 : Int) ^ k * 2 ≤ (parMu k).1 * 2 :=
        Int.mul_le_mul_of_nonneg_right ih (by decide)
      omega

/-- **Cota logaritmica.**  `2^n <= H`: la profundidad de un funcional del
cono es a lo sumo el tamano binario de `H`, no una fraccion lineal de el. -/
theorem profundidad_dos_pow_le (H K : Int) (hH : 0 < H) (n : Nat)
    (h : EsProfundidad H K n) : (2 : Int) ^ n ≤ H := by
  cases n with
  | zero => omega
  | succ m =>
      have hbox := caja_extrema_a H K (m + 1) (by omega) h
      exact Int.le_trans (parMu_a_ge_dos_pow (m + 1)) hbox

/-- **El factor `3` es universal.**  `3 (2|K| - H) <= |K|` se sigue solo de
`H > 0` y `H^2 > 3K^2`; el signo de `K` y la hipotesis `H + 2K < 0` de H59
son innecesarios. -/
theorem factor_tres_universal (H K : Int) (hH : 0 < H)
    (hn : 0 < H * H - 3 * (K * K)) :
    3 * (-(H + 2 * K)) ≤ -K := by
  have hk2 : 0 ≤ K * K := GiroEstabilidadH21.cuadrado_nonneg K
  by_cases hle : 3 * H + 5 * K < 0
  · have h3 : 0 ≤ 3 * H := by omega
    have h5 : 3 * H < 5 * (-K) := by omega
    have hsq : (3 * H) * (3 * H) ≤ (5 * (-K)) * (5 * (-K)) :=
      Int.mul_self_le_mul_self h3 (Int.le_of_lt h5)
    have h9 : 9 * (H * H) ≤ 25 * (K * K) := by grind
    have h27 : 27 * (K * K) < 9 * (H * H) := by grind
    omega
  · omega

/-- **Ninguna constante entera mayor que `3` es universal.**  La raya
`(26, -15)` refuta todo `c >= 4` de golpe: `c * 4 >= 16 > 15`. -/
theorem factor_grande_no_universal (c : Int) (hc : 4 ≤ c) :
    ¬ (∀ H K : Int, 0 < H → 0 < H * H - 3 * (K * K) →
        c * (-(H + 2 * K)) ≤ -K) := by
  intro h
  have := h 26 (-15) (by decide) (by decide)
  omega

/-! ## Tramo C: totalidad y saturacion de la rejilla -/

/-- **Existencia acotada.**  Si hay un indice no negativo debajo de `m`, hay
una profundidad debajo de `m`: induccion fuerte sobre el umbral. -/
theorem existe_profundidad_acotada (H K : Int) :
    ∀ m : Nat, (∃ j : Nat, j ≤ m ∧ 0 ≤ eval H K j) →
      ∃ n : Nat, n ≤ m ∧ EsProfundidad H K n := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro hw
      obtain ⟨j, hj, hge⟩ := hw
      by_cases hm : 0 ≤ eval H K m
      · by_cases hmenor : ∃ j' : Nat, j' < m ∧ 0 ≤ eval H K j'
        · obtain ⟨j', hj'lt, hge'⟩ := hmenor
          obtain ⟨n, hnle, hd⟩ := ih j' hj'lt ⟨j', Nat.le_refl j', hge'⟩
          exact ⟨n, by omega, hd⟩
        · refine ⟨m, Nat.le_refl m, hm, ?_⟩
          intro k hk
          by_cases hk0 : 0 ≤ eval H K k
          · exact absurd ⟨k, hk, hk0⟩ hmenor
          · exact Int.not_le.mp hk0
      · have hmneg : eval H K m < 0 := Int.not_le.mp hm
        have hjne : j ≠ m := by
          intro hjm
          rw [hjm] at hge
          omega
        have hjlt : j < m := by omega
        obtain ⟨n, hnle, hd⟩ := ih j hjlt ⟨j, Nat.le_refl j, hge⟩
        exact ⟨n, by omega, hd⟩

/-- **La profundidad existe siempre.**  El umbral de Pell de H55
(`eval > 0` a partir de `-K + 1`) hace que la busqueda termine. -/
theorem existe_profundidad (H K : Int) (hH : 0 < H)
    (hn : 0 < H * H - 3 * (K * K)) :
    ∃ n : Nat, EsProfundidad H K n := by
  by_cases hK : K < 0
  · let N : Nat := (-K + 1).toNat
    have hNcast : (N : Int) = -K + 1 :=
      Int.toNat_of_nonneg (by omega)
    have hpos : 0 < eval H K N := by
      have h := umbral_pell H K hH hn hK N (by omega)
      simpa [eval] using h
    obtain ⟨n, _hn, hd⟩ :=
      existe_profundidad_acotada H K N ⟨N, Nat.le_refl N, Int.le_of_lt hpos⟩
    exact ⟨n, hd⟩
  · have hK0 : 0 ≤ K := by omega
    exact ⟨0, (profundidad_cero H K).mpr hK0⟩

/-- **Saturar la rejilla es saturar en el ultimo indice.**  La rejilla es
monotona en `k`, de modo que la clasificacion de los funcionales que saturan
hasta `N` es el cuadrante `a_N <= H`, `b_N <= -K`. -/
theorem saturacion_iff_extremo (H K : Int) (N : Nat) :
    (∀ k : Nat, k ≤ N → EnRejilla H K k) ↔ EnRejilla H K N := by
  constructor
  · intro h
    exact h N (Nat.le_refl N)
  · rintro ⟨h1, h2⟩ k hk
    exact ⟨Int.le_trans (parMu_a_le k N hk) h1,
           Int.le_trans (parMu_b_le k N hk) h2⟩

/-- Testigo de evaluacion: en `(8, -4)` el indice `1` da exactamente cero. -/
theorem eval_testigo_uno : eval 8 (-4) 1 = 0 := by decide

/-- **La profundidad del testigo `(8, -4)` es `1`.** -/
theorem profundidad_testigo : EsProfundidad 8 (-4) 1 := by
  refine ⟨?_, ?_⟩
  · rw [eval_testigo_uno]; decide
  · intro k hk
    have hk0 : k = 0 := by omega
    rw [hk0]
    decide

/-- El testigo `(8, -4)` satura la rejilla en el indice `2`. -/
theorem rejilla_testigo : EnRejilla 8 (-4) 2 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **Saturar no es tener profundidad.**  `(8, -4)` tiene profundidad `1` y
satura la rejilla hasta `k = 2`: la saturacion es estrictamente mas debil que
la ley extremal, que es la que fija la profundidad. -/
theorem saturacion_no_implica_profundidad :
    EnRejilla 8 (-4) 2 ∧ ¬ EsProfundidad 8 (-4) 2 := by
  refine ⟨rejilla_testigo, ?_⟩
  intro h
  have h1 : eval 8 (-4) 1 < 0 := h.2 1 (by omega)
  rw [eval_testigo_uno] at h1
  omega

#print axioms profundidad_cero
#print axioms eval_neg_de_menores
#print axioms eval_nonneg_de_menores
#print axioms profundidad_local_succ
#print axioms profundidad_paso
#print axioms profundidad_dicotomia
#print axioms parMu_a_ge_dos_pow
#print axioms profundidad_dos_pow_le
#print axioms factor_tres_universal
#print axioms factor_grande_no_universal
#print axioms existe_profundidad_acotada
#print axioms existe_profundidad
#print axioms saturacion_iff_extremo
#print axioms eval_testigo_uno
#print axioms profundidad_testigo
#print axioms rejilla_testigo
#print axioms saturacion_no_implica_profundidad

end ProfundidadEfectivaPell3H61
