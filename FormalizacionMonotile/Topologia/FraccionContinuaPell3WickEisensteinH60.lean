/-
  H60: giro de Wick, norma de Eisenstein y ley extremal de la fraccion
  continua de Pell-3.

  Tres tramos, todos con aritmetica entera exacta:

  * **A (Wick - Eisenstein).**  El giro de Wick `(a, c) = (u + v, v - u)`
    transporta la forma de Eisenstein `Q a c = a^2 + a c + c^2` a la norma
    `u^2 + 3 v^2` de `Z[sqrt(-3)]`.  Con ello la contraccion de H58 queda
    expresada por `Q` sobre la rotacion de Wick; se anaden la clasificacion
    de las unidades de norma `1` (dos) y `4` (seis) y la exclusion del
    residuo `2 mod 4`.
  * **B (ley de razon).**  La profundidad de un funcional `(H, K)` es el
    primer indice en que la evaluacion deja de ser negativa; se prueba que
    equivale a la desigualdad de razones `(-K) a_n <= H b_n` y que es
    invariante bajo homotecias positivas.  La caja `H >= a_n` de H59 es
    suficiente pero no necesaria: la holgura no esta acotada.
  * **C (ley extremal).**  Si la profundidad es `n > 0` entonces
    `a_n <= H` y `b_n <= -K`: la caja exacta es la de los convergentes.  La
    raya de unidades `(a_N, -b_N)` satura la rejilla `a_k <= H`,
    `b_k <= -K` exactamente hasta `k = N`.

  Sin `sorry`, sin `admit`, sin `native_decide` y sin axiomas propios.
-/

import FormalizacionMonotile.Topologia.RapidezPell3TorsionMediaCierreNilpotenteH59
import FormalizacionMonotile.Topologia.GiroEstabilidadH21

set_option maxHeartbeats 1000000

namespace FraccionContinuaPell3WickEisensteinH60

open GiroEstabilidadH21
open RapidezPell3TorsionMediaCierreNilpotenteH59
open VentanaPell3ClasificacionOrbitaUnidadH56
open InflacionSpectreZ12EulerHodgeH35
open BiseccionProfundidadPell3ContraccionComplejo4H58
open DeterminanteBloquesRango8Complejo4TerminosSeparacionH55
open EndomorfismosD12Rango8AproximacionConoHomotopicoH53
open Pell3CartanKillingSpectreH36

/-! ## Tramo A: el giro de Wick y la norma de Eisenstein -/

/-- **Identidad de Wick.**  La rotacion `(a, c) = (u + v, v - u)` lleva la
forma de Eisenstein `Q` a la norma `u^2 + 3 v^2`. -/
theorem Q_wick (u v : Int) :
    Q (u + v) (v - u) = u * u + 3 * (v * v) := by
  simp only [Q]; grind

/-- La norma `u^2 + 3 v^2` es no negativa: es `Q` de la rotacion de Wick. -/
theorem norma_wick_no_negativa (u v : Int) :
    0 ≤ u * u + 3 * (v * v) := by
  rw [← Q_wick u v]
  exact Q_nonneg _ _

/-- La norma `u^2 + 3 v^2` solo se anula en el origen. -/
theorem norma_wick_cero (u v : Int) :
    u * u + 3 * (v * v) = 0 ↔ u = 0 ∧ v = 0 := by
  rw [← Q_wick u v]
  constructor
  · intro h
    have h' := (Q_eq_zero (u + v) (v - u)).mp h
    omega
  · rintro ⟨rfl, rfl⟩
    simp only [Q]
    decide

/-- **La contraccion de H58 vista por el giro de Wick.**  El escalar de la
contraccion `[D, S]` es la forma de Eisenstein `Q` evaluada en la rotacion de
Wick de `(u, v)`. -/
theorem contraccion_D_S_wick (u v : Int) :
    sumaM8 (mulM8 (familiaNilpotente u v) SContraccion)
        (mulM8 SContraccion (familiaNilpotente u v)) =
      escalaM8 (Q (u + v) (v - u)) idM8 := by
  rw [contraccion_D_S_suma, Q_wick]

/-- **Residuos cuadraticos modulo cuatro.**  Un cuadrado entero es `0` o `1`
modulo `4`. -/
theorem residuo_cuadrado_mod_cuatro (x : Int) :
    x * x % 4 = 0 ∨ x * x % 4 = 1 := by
  have hm : x * x % 4 = (x % 4) * (x % 4) % 4 := by rw [Int.mul_emod]
  rw [hm]
  have hr : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by
    have h0 : 0 ≤ x % 4 := Int.emod_nonneg x (by decide)
    have h1 : x % 4 < 4 := Int.emod_lt_of_pos x (by decide)
    omega
  rcases hr with h | h | h | h <;> rw [h] <;> decide

/-- **La norma `u^2 + 3 v^2` nunca es `2 mod 4`.**  Consecuencia de que los
cuadrados solo valen `0` o `1 mod 4`. -/
theorem c_no_es_dos_mod_cuatro (u v : Int) :
    (u * u + 3 * (v * v)) % 4 ≠ 2 := by
  have hu := residuo_cuadrado_mod_cuatro u
  have hv := residuo_cuadrado_mod_cuatro v
  have hsum : (u * u + 3 * (v * v)) % 4 =
      ((u * u) % 4 + (3 * (v * v)) % 4) % 4 := by rw [Int.add_emod]
  have h3 : (3 * (v * v)) % 4 = (3 * ((v * v) % 4)) % 4 := by
    have h34 : (3 : Int) % 4 = 3 := by decide
    rw [Int.mul_emod, h34]
  rw [hsum, h3]
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] <;> decide

/-- **Raiz entera de `x^2 = 4`.**  Solo `x = 2` o `x = -2`, via
`(2 - x)(2 + x) = 4 - x^2 = 0`. -/
theorem cuadrado_cuatro (x : Int) (h : x * x = 4) : x = 2 ∨ x = -2 := by
  have hp : (2 - x) * (2 + x) = 0 := by
    have he : (2 - x) * (2 + x) = 4 - x * x := by grind
    rw [he, h]
    omega
  rcases Int.mul_eq_zero.mp hp with h1 | h1 <;> omega

/-- **Unidades de norma uno.**  `u^2 + 3 v^2 = 1` tiene exactamente dos
soluciones enteras: `(+1, 0)` y `(-1, 0)`. -/
theorem unidades_norma_uno (u v : Int) :
    u * u + 3 * (v * v) = 1 ↔
      (u = 1 ∧ v = 0) ∨ (u = -1 ∧ v = 0) := by
  have cu := cuadrado_no_neg u
  have cv := cuadrado_no_neg v
  constructor
  · intro h
    have hv0 : v = 0 := by
      by_cases hv : v = 0
      · exact hv
      · exfalso
        have hpos := cuadrado_pos_de_ne v hv
        omega
    subst hv0
    have hu : u * u = 1 := by simpa using h
    have hp : (1 - u) * (1 + u) = 0 := by
      have he : (1 - u) * (1 + u) = 1 - u * u := by grind
      rw [he, hu]
      omega
    rcases Int.mul_eq_zero.mp hp with h1 | h1
    · exact Or.inl ⟨by omega, rfl⟩
    · exact Or.inr ⟨by omega, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- **Unidades de norma cuatro.**  `u^2 + 3 v^2 = 4` tiene exactamente seis
soluciones enteras: `(±2, 0)` y las cuatro `(±1, ±1)`. -/
theorem unidades_norma_cuatro (u v : Int) :
    u * u + 3 * (v * v) = 4 ↔
      (u = 2 ∧ v = 0) ∨ (u = -2 ∧ v = 0) ∨
      (u = 1 ∧ v = 1) ∨ (u = -1 ∧ v = 1) ∨
      (u = 1 ∧ v = -1) ∨ (u = -1 ∧ v = -1) := by
  have cu := cuadrado_no_neg u
  have cv := cuadrado_no_neg v
  constructor
  · intro h
    by_cases hv : v = 0
    · subst hv
      have hu : u * u = 4 := by simpa using h
      rcases cuadrado_cuatro u hu with h1 | h1
      · exact Or.inl ⟨h1, rfl⟩
      · exact Or.inr (Or.inl ⟨h1, rfl⟩)
    · have hvpos := cuadrado_pos_de_ne v hv
      have hvv : v * v = 1 := by omega
      have hu : u * u = 1 := by omega
      have hp : (1 - u) * (1 + u) = 0 := by
        have he : (1 - u) * (1 + u) = 1 - u * u := by grind
        rw [he, hu]
        omega
      have hq : (1 - v) * (1 + v) = 0 := by
        have he : (1 - v) * (1 + v) = 1 - v * v := by grind
        rw [he, hvv]
        omega
      have hu' : u = 1 ∨ u = -1 := by
        rcases Int.mul_eq_zero.mp hp with h1 | h1 <;> omega
      have hv' : v = 1 ∨ v = -1 := by
        rcases Int.mul_eq_zero.mp hq with h1 | h1 <;> omega
      rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
      · exact Or.inr (Or.inr (Or.inl ⟨hu', hv'⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu', hv'⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu', hv'⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hu', hv'⟩))))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-! ## Tramo B: la ley de razon de la profundidad -/

/-- **La profundidad de un funcional.**  `n` es la profundidad de `(H, K)`
cuando `eval H K n` ya no es negativa y todos los indices anteriores si lo
son.  Es el primer indice de la ventana de convergencia. -/
def EsProfundidad (H K : Int) (n : Nat) : Prop :=
  0 ≤ eval H K n ∧ ∀ k : Nat, k < n → eval H K k < 0

/-- **Reformulacion por razones.**  `eval H K n >= 0` equivale a la
desigualdad `(-K) a_n <= H b_n`, valida para todo signo de `K`. -/
theorem eval_nonneg_iff_ratio_general (H K : Int) (n : Nat) :
    0 ≤ eval H K n ↔ (-K) * (parMu n).1 ≤ H * (parMu n).2 := by
  have h1 : K * (parMu n).1 = - ((-K) * (parMu n).1) := by grind
  simp only [eval, h1]
  omega

/-- La profundidad leida como una ventana de cocientes. -/
theorem profundidad_es_ratio (H K : Int) (n : Nat) :
    EsProfundidad H K n ↔
      ((-K) * (parMu n).1 ≤ H * (parMu n).2 ∧
        ∀ k : Nat, k < n → H * (parMu k).2 + K * (parMu k).1 < 0) := by
  constructor
  · intro h
    exact ⟨(eval_nonneg_iff_ratio_general H K n).mp h.1, h.2⟩
  · intro h
    exact ⟨(eval_nonneg_iff_ratio_general H K n).mpr h.1, h.2⟩

/-- La evaluacion es homogenea de grado uno. -/
theorem eval_escala (t H K : Int) (n : Nat) :
    eval (t * H) (t * K) n = t * eval H K n := by
  simp only [eval]; grind

/-- Si `t > 0`, `t x >= 0` equivale a `x >= 0`. -/
theorem mul_nonneg_sign (t x : Int) (ht : 0 < t) :
    0 ≤ t * x ↔ 0 ≤ x := by
  constructor
  · intro h
    by_cases hx : 0 ≤ x
    · exact hx
    · exfalso
      have hneg : x < 0 := by omega
      have hmul : t * x < 0 := Int.mul_neg_of_pos_of_neg ht hneg
      omega
  · intro hx
    exact Int.mul_nonneg (by omega) hx

/-- Si `t > 0`, `t x < 0` equivale a `x < 0`. -/
theorem mul_neg_sign (t x : Int) (ht : 0 < t) :
    t * x < 0 ↔ x < 0 := by
  constructor
  · intro h
    by_cases hx : x < 0
    · exact hx
    · exfalso
      have hx' : 0 ≤ x := by omega
      have hmul : 0 ≤ t * x := Int.mul_nonneg (by omega) hx'
      omega
  · intro hx
    exact Int.mul_neg_of_pos_of_neg ht hx

/-- **Invariancia de escala.**  Una homotecia positiva no altera la
profundidad: la ley de razon depende solo del cociente `H / (-K)`. -/
theorem profundidad_invariante_escala (t H K : Int) (ht : 0 < t) (n : Nat) :
    EsProfundidad (t * H) (t * K) n ↔ EsProfundidad H K n := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 := h.1
      rw [eval_escala] at h1
      exact (mul_nonneg_sign t (eval H K n) ht).mp h1
    · intro k hk
      have h1 := h.2 k hk
      rw [eval_escala] at h1
      exact (mul_neg_sign t (eval H K k) ht).mp h1
  · intro h
    refine ⟨?_, ?_⟩
    · rw [eval_escala]
      exact Int.mul_nonneg (by omega) h.1
    · intro k hk
      rw [eval_escala]
      exact Int.mul_neg_of_pos_of_neg ht (h.2 k hk)

/-- **Crecimiento lineal del numerador de Pell.**  `n <= a_n`. -/
theorem parMu_a_ge (n : Nat) : (n : Int) ≤ (parMu n).1 := by
  have hb := parMu_b_ge n
  have hp := pell3_invariante_inflacion n
  have ha := (CotizacionPell3ConoMatricialH52.parMu_pos n).1
  have hn : (0 : Int) ≤ (n : Int) := by exact_mod_cast Nat.zero_le n
  have hbn : (n : Int) * (n : Int) ≤ (parMu n).2 * (parMu n).2 :=
    Int.mul_self_le_mul_self hn hb
  have hb2 : 0 ≤ (parMu n).2 * (parMu n).2 := cuadrado_no_neg (parMu n).2
  have h3 : (n : Int) * (n : Int) ≤
      3 * ((parMu n).2 * (parMu n).2) := by omega
  have hsq : (n : Int) * (n : Int) ≤ (parMu n).1 * (parMu n).1 := by omega
  exact (sq_le_sq_iff_nonneg (n : Int) (parMu n).1 hn (by omega)).mp hsq

/-- **La caja `H >= a_n` no es necesaria.**  Para `K = -1` y `H = a_2 = 7`
la profundidad es `1` aunque `H` supera ampliamente `a_1 = 2`. -/
theorem profundidad_uno_desplazada (m : Nat) :
    EsProfundidad (parMu (m + 2)).1 (-1) 1 := by
  constructor
  · simp only [eval, parMu_uno]
    have h := parMu_a_ge (m + 2)
    have hcast : ((m + 2 : Nat) : Int) ≤ (parMu (m + 2)).1 := h
    omega
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [eval, parMu_cero]
    omega

/-- **Holgura no acotada.**  La diferencia entre `H` y la caja `a_1` crece sin
cota dentro del regimen de profundidad `1`. -/
theorem holgura_no_acotada (m : Nat) :
    EsProfundidad (parMu (m + 3)).1 (-1) 1 ∧
      (parMu 1).1 + (m : Int) < (parMu (m + 3)).1 := by
  refine ⟨profundidad_uno_desplazada (m + 1), ?_⟩
  have h := parMu_a_ge (m + 3)
  have hcast : ((m + 3 : Nat) : Int) ≤ (parMu (m + 3)).1 := h
  have h1 : (parMu 1).1 = 2 := by decide
  omega

/-! ## Tramo C: la ley extremal de la fraccion continua -/

/-- La recurrencia ascendente de `parMu` invertida. -/
theorem parMu_a_anterior (m : Nat) :
    (parMu m).1 = 2 * (parMu (m + 1)).1 - 3 * (parMu (m + 1)).2 := by
  rw [parMu_succ]; grind

/-- La recurrencia ascendente de `parMu` invertida, segunda coordenada. -/
theorem parMu_b_anterior (m : Nat) :
    (parMu m).2 = 2 * (parMu (m + 1)).2 - (parMu (m + 1)).1 := by
  rw [parMu_succ]; grind

/-- **Ley de composicion de `mu`.**  Para `k <= n`, el cociente de los
convergentes verifica las dos identidades de multiplicacion en `Z[sqrt 3]`. -/
theorem identidades : ∀ k : Nat, ∀ n : Nat, k ≤ n →
    ((parMu n).1 * (parMu k).1 - 3 * ((parMu n).2 * (parMu k).2) =
        (parMu (n - k)).1 ∧
     (parMu k).1 * (parMu n).2 - (parMu n).1 * (parMu k).2 =
        (parMu (n - k)).2) := by
  intro k
  induction k with
  | zero =>
      intro n _hn
      constructor <;> simp [parMu_cero]
  | succ k ih =>
      intro n hkn
      have hk : k ≤ n := by omega
      obtain ⟨hreal, himag⟩ := ih n hk
      have e : n - (k + 1) = n - k - 1 := by omega
      have hae := parMu_a_anterior (n - k - 1)
      have hbe := parMu_b_anterior (n - k - 1)
      constructor
      · rw [e]
        simp only [parMu_succ] at hreal himag ⊢
        rw [hae]
        grind
      · rw [e]
        simp only [parMu_succ] at hreal himag ⊢
        rw [hbe]
        grind

/-- **Determinante de dos convergentes.**  Para `k <= n`,
`a_k b_n - a_n b_k = b_{n-k}`. -/
theorem det_raza (k n : Nat) (hkn : k ≤ n) :
    (parMu k).1 * (parMu n).2 - (parMu n).1 * (parMu k).2 =
      (parMu (n - k)).2 :=
  (identidades k n hkn).2

/-- **Defecto de la raya.**  La discrepancia `b_N a_k - a_N b_k` es el
denominador del convergente de indice `N - k`. -/
theorem raya_defecto (N k : Nat) (hk : k ≤ N) :
    (parMu N).2 * (parMu k).1 - (parMu N).1 * (parMu k).2 =
      (parMu (N - k)).2 := by
  have h := det_raza k N hk
  have hc : (parMu k).1 * (parMu N).2 = (parMu N).2 * (parMu k).1 :=
    Int.mul_comm _ _
  omega

/-- **La raya es negativa antes de su indice.**  Para `k < N` la evaluacion
`eval a_N (-b_N) k` es estrictamente negativa. -/
theorem raya_negativa (N k : Nat) (hk : k < N) :
    eval (parMu N).1 (-(parMu N).2) k < 0 := by
  have hd := raya_defecto N k (by omega)
  have hbpos : 0 < (parMu (N - k)).2 :=
    VentanaPell3ClasificacionOrbitaUnidadH56.parMu_b_pos (N - k) (by omega)
  have hEq : eval (parMu N).1 (-(parMu N).2) k =
      -((parMu N).2 * (parMu k).1 - (parMu N).1 * (parMu k).2) := by
    simp only [eval]; grind
  rw [hEq, hd]
  omega

/-- **La raya de unidades alcanza la profundidad `N`.** -/
theorem raya_profundidad (N : Nat) :
    EsProfundidad (parMu N).1 (-(parMu N).2) N :=
  ⟨by rw [raya_unidades_cero N]; decide, fun k hk => raya_negativa N k hk⟩

/-- **Unicidad de la profundidad.**  Dos indices con la misma profundidad
coinciden. -/
theorem profundidad_unica (H K : Int) (m n : Nat)
    (hm : EsProfundidad H K m) (hn : EsProfundidad H K n) : m = n := by
  by_cases h : m < n
  · exfalso
    have h1 := hm.1
    have h2 := hn.2 m h
    omega
  · by_cases h2 : n < m
    · exfalso
      have h1 := hn.1
      have h2' := hm.2 n h2
      omega
    · omega

/-- **Cotas de la caja extremal.**  Si `n > 0` es la profundidad de `(H, K)`
entonces `a_n <= H` y `b_n <= -K`.  Se prueba por la ley de composicion: las
identidades de determinante dan
`K = b_n X_{n-1} - b_{n-1} X_n` y `H = a_{n-1} X_n - a_n X_{n-1}` con
`X_n >= 0` y `X_{n-1} <= -1`. -/
theorem caja_extrema_b (H K : Int) (n : Nat) (hn : 0 < n)
    (h : EsProfundidad H K n) : (parMu n).2 ≤ -K := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hX : 0 ≤ eval H K (m + 1) := h.1
  have hY : eval H K m ≤ -1 := by
    have hlt := h.2 m (by omega)
    omega
  have hb0 : 0 ≤ (parMu m).2 :=
    (CotizacionPell3ConoMatricialH52.parMu_pos m).2
  have hb1 : 0 ≤ (parMu (m + 1)).2 :=
    (CotizacionPell3ConoMatricialH52.parMu_pos (m + 1)).2
  have hid : (parMu (m + 1)).2 * eval H K m -
      (parMu m).2 * eval H K (m + 1) = K := by
    have hd := ratio_diferencia m
    simp only [eval]
    grind
  have hle : (parMu (m + 1)).2 * eval H K m ≤ (parMu (m + 1)).2 * (-1) :=
    Int.mul_le_mul_of_nonneg_left hY hb1
  have hprod : 0 ≤ (parMu m).2 * eval H K (m + 1) :=
    Int.mul_nonneg hb0 hX
  omega

/-- **Cota del numerador.**  Bajo las mismas hipotesis, `a_n <= H`. -/
theorem caja_extrema_a (H K : Int) (n : Nat) (hn : 0 < n)
    (h : EsProfundidad H K n) : (parMu n).1 ≤ H := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hX : 0 ≤ eval H K (m + 1) := h.1
  have hY : eval H K m ≤ -1 := by
    have hlt := h.2 m (by omega)
    omega
  have ha0 : 0 ≤ (parMu m).1 :=
    Int.le_of_lt (CotizacionPell3ConoMatricialH52.parMu_pos m).1
  have ha1 : 0 ≤ (parMu (m + 1)).1 :=
    Int.le_of_lt (CotizacionPell3ConoMatricialH52.parMu_pos (m + 1)).1
  have hid : (parMu m).1 * eval H K (m + 1) -
      (parMu (m + 1)).1 * eval H K m = H := by
    have hd := ratio_diferencia m
    simp only [eval]
    grind
  have hle : (parMu (m + 1)).1 * eval H K m ≤ (parMu (m + 1)).1 * (-1) :=
    Int.mul_le_mul_of_nonneg_left hY ha1
  have hprod : 0 ≤ (parMu m).1 * eval H K (m + 1) :=
    Int.mul_nonneg ha0 hX
  omega

/-- **Ley extremal de la fraccion continua.**  La profundidad positiva `n`
queda dentro de la caja de su convergente: `a_n <= H` y `b_n <= -K`. -/
theorem profundidad_extrema (H K : Int) (n : Nat) (hn : 0 < n)
    (h : EsProfundidad H K n) :
    (parMu n).1 ≤ H ∧ (parMu n).2 ≤ -K :=
  ⟨caja_extrema_a H K n hn h, caja_extrema_b H K n hn h⟩

/-! ### La rejilla de la raya -/

/-- La rejilla `a_k <= H` y `b_k <= -K`. -/
def EnRejilla (H K : Int) (n : Nat) : Prop :=
  (parMu n).1 ≤ H ∧ (parMu n).2 ≤ -K

theorem parMu_a_succ_lt (n : Nat) :
    (parMu n).1 < (parMu (n + 1)).1 := by
  rw [parMu_succ]
  have hb := (CotizacionPell3ConoMatricialH52.parMu_pos n).2
  have ha := (CotizacionPell3ConoMatricialH52.parMu_pos n).1
  omega

theorem parMu_b_succ_lt (n : Nat) :
    (parMu n).2 < (parMu (n + 1)).2 := by
  rw [parMu_succ]
  have ha := (CotizacionPell3ConoMatricialH52.parMu_pos n).1
  have hb := (CotizacionPell3ConoMatricialH52.parMu_pos n).2
  omega

theorem parMu_a_shift (N d : Nat) :
    (parMu N).1 < (parMu (N + 1 + d)).1 := by
  induction d with
  | zero => simpa using parMu_a_succ_lt N
  | succ d ih =>
      have h1 : (parMu (N + 1 + d)).1 < (parMu (N + 1 + d + 1)).1 :=
        parMu_a_succ_lt (N + 1 + d)
      have he : N + 1 + (d + 1) = N + 1 + d + 1 := by omega
      rw [he]
      exact Int.lt_trans ih h1

theorem parMu_b_shift (N d : Nat) :
    (parMu N).2 < (parMu (N + 1 + d)).2 := by
  induction d with
  | zero => simpa using parMu_b_succ_lt N
  | succ d ih =>
      have h1 : (parMu (N + 1 + d)).2 < (parMu (N + 1 + d + 1)).2 :=
        parMu_b_succ_lt (N + 1 + d)
      have he : N + 1 + (d + 1) = N + 1 + d + 1 := by omega
      rw [he]
      exact Int.lt_trans ih h1

theorem parMu_a_lt (N n : Nat) (h : N < n) :
    (parMu N).1 < (parMu n).1 := by
  obtain ⟨d, hd⟩ : ∃ d, n = N + 1 + d := ⟨n - N - 1, by omega⟩
  rw [hd]
  exact parMu_a_shift N d

theorem parMu_b_lt (N n : Nat) (h : N < n) :
    (parMu N).2 < (parMu n).2 := by
  obtain ⟨d, hd⟩ : ∃ d, n = N + 1 + d := ⟨n - N - 1, by omega⟩
  rw [hd]
  exact parMu_b_shift N d

theorem parMu_a_le (N n : Nat) (h : N ≤ n) :
    (parMu N).1 ≤ (parMu n).1 := by
  by_cases hlt : N < n
  · exact Int.le_of_lt (parMu_a_lt N n hlt)
  · have hNn : N = n := by omega
    rw [hNn]
    exact Int.le_refl _

theorem parMu_b_le (N n : Nat) (h : N ≤ n) :
    (parMu N).2 ≤ (parMu n).2 := by
  by_cases hlt : N < n
  · exact Int.le_of_lt (parMu_b_lt N n hlt)
  · have hNn : N = n := by omega
    rw [hNn]
    exact Int.le_refl _

/-- **Saturacion de la rejilla por la raya.**  En la raya `(a_N, -b_N)` la
rejilla se cumple exactamente hasta `k = N`. -/
theorem raya_satura_rejilla (N n : Nat) :
    EnRejilla (parMu N).1 (-(parMu N).2) n ↔ n ≤ N := by
  constructor
  · rintro ⟨h1, _h2⟩
    by_cases hn : n ≤ N
    · exact hn
    · exfalso
      have hlt : N < n := by omega
      have hlt' := parMu_a_lt N n hlt
      omega
  · intro hn
    refine ⟨parMu_a_le n N hn, ?_⟩
    have hb := parMu_b_le n N hn
    have hneg : - -(parMu N).2 = (parMu N).2 := Int.neg_neg _
    rw [hneg]
    exact hb

end FraccionContinuaPell3WickEisensteinH60
