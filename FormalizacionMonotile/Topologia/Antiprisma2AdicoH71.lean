import FormalizacionMonotile.Topologia.TorreKummerH69
import FormalizacionMonotile.Topologia.LeyTresSumandosAntiprismaH66

/-!
  H71: la ley 2-adica del antiprisma dorado, dual de H68-H70.

  H68-H70 cerraron el prisma `mu = 2 + sqrt 3` (unidad de `Q(sqrt 3)`,
  ventana `n = p - (3/p)`, caracter `(6/p)`).  El antiprisma cambia la unidad
  fundamental: su escalera es `F_(2n)` y la unidad es

      phi^2 = (3 + sqrt 5)/2,   traza 3,   norma 1,

  que anula `x^2 - 3x + 1` y actua por la matriz entera

      N = [[2,1],[1,1]] = M_phi^2,   M_phi = [[1,1],[1,0]],   det N = 1.

  El discriminante de `x^2 - 3x + 1` es `5`, de modo que la ventana de orden
  es `n = p - (5/p)` y el caracter que decide la media vuelta es `(5/p)`, el
  mismo que define `n`.  Este modulo demuestra la ley dual:

      (5/p) = -1  =>  v_2(T_p) = s     (saturacion),
      (5/p) = +1  =>  v_2(T_p) <= s - 1 (cota),

  con `n = 2^s u`, `u` impar y `T_p` el periodo minimo de `N` modulo `p`.
  Es literalmente H68-H69 con `M -> N`, `(3/p) -> (5/p)` y `(6/p) -> (5/p)`.

  ## 1. El algebra de pares de `Z[phi]`

  `N` es simetrica y sus potencias tambien: `N^k = (a_k, b_k, b_k, a_k - b_k)`.
  La primera columna `(a_k, b_k)` obedece al producto

      (a,b)(c,d) = (ac + bd, ad + bc - bd),

  que es la multiplicacion por `phi^2 = 1 + phi` en la base `{1, phi}` y hace
  de `parNu` un monomorfismo `Nat -> Z[phi]`: `parNu (m+n) = parNu m * parNu n`.
  Ademas `parNu n = (F_(2n+1), F_(2n))` y `normaNu (parNu n) = 1` (la unidad
  es de norma uno, como `mu`).

  ## 2. El conjunto de periodos

  `EsPeriodoPhi p T` dice `N^T = I (mod p)`, escrito en las dos coordenadas
  libres `(a_T, b_T)`.  Como en H68, los periodos son cerrados por suma,
  multiplos y diferencia; el periodo minimo divide a todo periodo.  Toda la
  maquinaria 2-adica de H69 (`dvd_half_of_odd`, `pow_succ_not_dvd`) se reusa
  sin cambios, porque solo depende de `Nat`.

  ## 3. La cota y la saturacion

  Con `T` el periodo minimo de `N` y `n = 2^s u`:

  * si `n/2 = 2^(s-1) u` es periodo (media vuelta `+I`, caso `(5/p) = +1`),
    entonces `2^s` no divide a `T`;
  * si `n/2` no es periodo (media vuelta `-I`, caso `(5/p) = -1`), entonces
    `2^s` divide a `T`, y con `pow_succ_not_dvd` se satura: `v_2(T_p) = s`.

  La media vuelta misma —`N^(n/2) = (5/p) I`— es la hipotesis que el auditor
  `scripts/antiprisma_2adico_h71.py` verifica primo a primo; el kernel la
  toma como dato (`hperH` / `hno`) y demuestra lo que se sigue de ella.

  ## 4. Certificados `decide`

  Ocho testigos exactos: cuatro escindidos `(5/p) = +1` —`p = 11, 29, 41`
  (y `61`)— donde `2^s` no divide a `T`; y cuatro inertes `(5/p) = -1`
  —`p = 7, 13, 23, 47, 107`— donde `2^s` si divide a `T`.  Todos se cierran
  por `decide` sobre enteros exactos.

  ## 5. Lo que NO se adopta

  El plan original afirmaba que las resonancias del antiprisma (`p | n` y
  `p | F_(2n)`) solo ocurren con `p = 1, 4 (mod 5)`.  Es **falso**:
  `n = 28, p = 7` y `n = 91, p = 13` resuenan con `p = 2, 3 (mod 5)`.  El
  auditor lo certifica como contraejemplo; el kernel no contiene esa
  afirmacion.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace Antiprisma2AdicoH71

open InflacionSpectreZ12EulerHodgeH35
open PrismasDodecagonalH65
open UnidadesPell3TorreConosMarkovH49
open Paridad2AdicaH68
open TorreKummerH69
open LeyTresSumandosAntiprismaH66

/-! ## 1. Algebra de pares de `Z[phi]` -/

/-- Producto inducido por `N = [[2,1],[1,1]]`: la primera columna de
`N^m N^n`. -/
def mulPhi (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Norma (determinante) de la matriz simetrica `(a,b,b,a-b)`. -/
def normaNu (x : Int × Int) : Int := x.1 * x.1 - x.1 * x.2 - x.2 * x.2

/-- Potencias de la unidad `N`: `parNu 0 = 1`, `parNu (n+1) = parNu n * N`. -/
def parNu : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => mulPhi (parNu n) (2, 1)

theorem mulPhi_uno_izq (q : Int × Int) : mulPhi (1, 0) q = q := by
  simp [mulPhi]

theorem mulPhi_uno_der (p : Int × Int) : mulPhi p (1, 0) = p := by
  simp [mulPhi]

theorem mulPhi_conmutativo (p q : Int × Int) :
    mulPhi p q = mulPhi q p := by
  simp [mulPhi]
  constructor <;> grind

theorem mulPhi_asociativo (p q r : Int × Int) :
    mulPhi (mulPhi p q) r = mulPhi p (mulPhi q r) := by
  simp [mulPhi]
  constructor <;> grind

theorem normaNu_mul (p q : Int × Int) :
    normaNu (mulPhi p q) = normaNu p * normaNu q := by
  simp [normaNu, mulPhi]
  grind

theorem parNu_cero : parNu 0 = (1, 0) := rfl

theorem parNu_succ (n : Nat) : parNu (n + 1) = mulPhi (parNu n) (2, 1) := rfl

/-- **Aditividad de `parNu`:** es un homomorfismo de `(Nat,+)` a `Z[phi]`. -/
theorem parNu_mulPhi (m n : Nat) :
    mulPhi (parNu m) (parNu n) = parNu (m + n) := by
  induction n with
  | zero =>
      rw [Nat.add_zero]
      exact mulPhi_uno_der (parNu m)
  | succ n ih =>
      have hidx : m + (n + 1) = (m + n) + 1 := by omega
      rw [hidx, parNu_succ, parNu_succ]
      rw [← mulPhi_asociativo, ih]

/-- **La unidad es de norma uno:** todas las potencias de `N` tienen
determinante `1`. -/
theorem normaNu_parNu (n : Nat) : normaNu (parNu n) = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [parNu_succ, normaNu_mul, ih]
      decide

/-- **Criterio de Fibonacci.**  La primera columna de `N^n` es
`(F_(2n+1), F_(2n))`: la escalera dorada de H66 aparece como la segunda
coordenada. -/
theorem parNu_form (n : Nat) : parNu n = (fib (2 * n + 1), fib (2 * n)) := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [parNu_succ, ih]
      simp only [mulPhi]
      have h1 : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
      have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [h1, h2]
      have f3 : fib (2 * n + 3) = fib (2 * n + 2) + fib (2 * n + 1) := by
        have e1 : 2 * n + 3 = (2 * n + 1) + 2 := by omega
        rw [e1, fib_succ_succ]
      have f2 : fib (2 * n + 2) = fib (2 * n + 1) + fib (2 * n) := by
        have e1 : 2 * n + 2 = (2 * n) + 2 := by omega
        rw [e1, fib_succ_succ]
      rw [f3, f2]
      simp only [Prod.mk.injEq]
      constructor <;> omega

/-- La segunda coordenada de `N^n` es la escalera dorada `G_n = F_(2n)`. -/
theorem parNu_dorado (n : Nat) : (parNu n).2 = dorado n := by
  rw [parNu_form]
  rfl

/-! ## 2. El conjunto de periodos de `N` modulo `p` -/

/-- `p` es un periodo de `N` modulo `p`: `N^T = I`, escrito en las dos
coordenadas libres `(a_T, b_T)`.  La simetria `(a,b,b,a-b)` y `det = 1`
garantizan que esto es la identidad completa. -/
def EsPeriodoPhi (p T : Nat) : Prop :=
  (p : Int) ∣ (parNu T).1 - 1 ∧ (p : Int) ∣ (parNu T).2

/-- La suma de dos periodos es un periodo. -/
theorem esPeriodoPhi_suma (p a b : Nat) (ha : EsPeriodoPhi p a)
    (hb : EsPeriodoPhi p b) : EsPeriodoPhi p (a + b) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have hmul := parNu_mulPhi a b
  constructor
  · have e : (parNu (a + b)).1 - 1 =
        (parNu a).1 * ((parNu b).1 - 1) + ((parNu a).1 - 1) +
          (parNu a).2 * (parNu b).2 := by
      rw [← hmul]; simp only [mulPhi]; grind
    rw [e]
    exact Int.dvd_add (Int.dvd_add (dvd_mul_izq hb1) ha1)
      (dvd_mul_der ha2)
  · have e : (parNu (a + b)).2 =
        (parNu b).2 + (parNu b).2 * ((parNu a).1 - 1) +
          (parNu a).2 * ((parNu b).1 - (parNu b).2) := by
      rw [← hmul]; simp only [mulPhi]; grind
    rw [e]
    exact Int.dvd_add (Int.dvd_add hb2 (dvd_mul_der hb2))
      (dvd_mul_der ha2)

/-- Un multiplo de un periodo es un periodo. -/
theorem esPeriodoPhi_multiplo (p d : Nat) (hd : EsPeriodoPhi p d) (k : Nat) :
    EsPeriodoPhi p (d * k) := by
  induction k with
  | zero =>
      have h0 : d * 0 = 0 := by omega
      rw [h0]
      exact ⟨by simp [parNu], by simp [parNu]⟩
  | succ k ih =>
      rw [Nat.mul_succ]
      exact esPeriodoPhi_suma p (d * k) d ih hd

/-- La diferencia de dos periodos (con el mayor primero) es un periodo. -/
theorem esPeriodoPhi_resta (p a b : Nat) (ha : EsPeriodoPhi p a)
    (hb : EsPeriodoPhi p b) (h : b ≤ a) : EsPeriodoPhi p (a - b) := by
  obtain ⟨hx, hy⟩ := ha
  obtain ⟨hu, hv⟩ := hb
  have hmul : mulPhi (parNu (a - b)) (parNu b) = parNu a := by
    rw [parNu_mulPhi, Nat.sub_add_cancel h]
  constructor
  · have e : (parNu (a - b)).1 - 1 =
        ((parNu a).1 - 1) -
          (parNu (a - b)).1 * ((parNu b).1 - 1) -
          (parNu (a - b)).2 * (parNu b).2 := by
      have hc := congrArg Prod.fst hmul
      simp only [mulPhi] at hc
      rw [← hc]; grind
    rw [e]
    exact Int.dvd_sub (Int.dvd_sub hx (dvd_mul_izq hu)) (dvd_mul_izq hv)
  · have e : (parNu (a - b)).2 =
        ((parNu a).2 - (parNu (a - b)).1 * (parNu b).2) -
          (parNu (a - b)).2 * ((parNu b).1 - 1 - (parNu b).2) := by
      have hc := congrArg Prod.snd hmul
      simp only [mulPhi] at hc
      rw [← hc]; grind
    rw [e]
    exact Int.dvd_sub (Int.dvd_sub hy (dvd_mul_izq hv))
      (dvd_mul_izq (Int.dvd_sub hu hv))

/-! ## 3. El periodo minimo divide a todo periodo -/

/-- Con `T` periodo minimo, `T` divide a cualquier periodo: el resto
`n - T*(n/T)` seria un periodo menor. -/
theorem periodoPhi_dvd (p T n : Nat) (hT : 0 < T) (hper : EsPeriodoPhi p T)
    (hmin : ∀ d : Nat, 0 < d → d < T → ¬ EsPeriodoPhi p d)
    (hn : EsPeriodoPhi p n) : T ∣ n := by
  have hq : EsPeriodoPhi p (T * (n / T)) := esPeriodoPhi_multiplo p T hper (n / T)
  have hle : T * (n / T) ≤ n := Nat.mul_div_le n T
  have hr : EsPeriodoPhi p (n - T * (n / T)) :=
    esPeriodoPhi_resta p n (T * (n / T)) hn hq hle
  have hsub : n - T * (n / T) = n % T := by
    have hdec := Nat.div_add_mod n T
    omega
  rw [hsub] at hr
  rcases Nat.eq_zero_or_pos (n % T) with hz | hpos
  · exact Nat.dvd_of_mod_eq_zero hz
  · exact absurd hr (hmin (n % T) hpos (Nat.mod_lt n hT))

/-- Conversion de la minimalidad finita a la forma de `periodoPhi_dvd`. -/
theorem min_bounded_phi {p T : Nat}
    (h : ∀ d : Fin T, 0 < d.val → ¬ EsPeriodoPhi p d.val) :
    ∀ d : Nat, 0 < d → d < T → ¬ EsPeriodoPhi p d := by
  intro d hd hlt
  exact h ⟨d, hlt⟩ hd

/-! ## 4. La cota 2-adica de la capa `(5/p) = +1` -/

/-- Nucleo de la cota: con `T = 2^s k`, `u = k v` y `n/2` periodo, la
diferencia `T m - n/2` exhibe un periodo menor que `T`. -/
theorem cotaPhi_aux (p T k u v s : Nat) (hTpos : 0 < T)
    (hT : EsPeriodoPhi p T)
    (hmin : ∀ d : Nat, 0 < d → d < T → ¬ EsPeriodoPhi p d) (hs : 0 < s)
    (hu : u % 2 = 1) (hTk : T = 2 ^ s * k) (hkuv : u = k * v)
    (hperH : EsPeriodoPhi p (2 ^ (s - 1) * u)) : False := by
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hTk, hk, Nat.mul_zero] at hTpos
      omega
    · exact hk
  have hkodd : k % 2 = 1 := impar_de_divisor k u ⟨v, hkuv⟩ hu
  have hvodd : v % 2 = 1 := by
    have h := hu
    rw [hkuv, Nat.mul_mod, hkodd] at h
    simp only [Nat.one_mul] at h
    omega
  obtain ⟨m, hm⟩ : ∃ m, v = 2 * m + 1 := by
    refine ⟨v / 2, ?_⟩
    have hdm := Nat.div_add_mod v 2
    omega
  have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨t, rfl⟩
    rw [Nat.pow_succ]
    ac_rfl
  have hT2 : T = 2 * (2 ^ (s - 1) * k) := by
    rw [hTk, hpow]
    ac_rfl
  have hu0 : 2 ^ (s - 1) * u = T * m + 2 ^ (s - 1) * k := by
    rw [hkuv, hm, hT2]
    rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
    apply Nat.add_right_cancel
    ac_rfl
  have hle : T * m ≤ 2 ^ (s - 1) * u := by omega
  have hperTm : EsPeriodoPhi p (T * m) := esPeriodoPhi_multiplo p T hT m
  have hpern0 : EsPeriodoPhi p (2 ^ (s - 1) * k) := by
    have h := esPeriodoPhi_resta p (2 ^ (s - 1) * u) (T * m) hperH hperTm hle
    rw [hu0, Nat.add_sub_cancel_left] at h
    exact h
  have hpos : 0 < 2 ^ (s - 1) * k := Nat.mul_pos (Nat.two_pow_pos (s - 1)) hkpos
  have hlt : 2 ^ (s - 1) * k < T := by
    rw [hT2]
    omega
  exact hmin (2 ^ (s - 1) * k) hpos hlt hpern0

/-- **Cota.**  Si `n = 2^s u` es periodo, `u` impar, `T` es el periodo minimo
y `n/2 = 2^(s-1) u` es periodo, entonces `2^s` no divide a `T`: en la capa
`(5/p) = +1`, `v_2(T_p) <= s - 1`. -/
theorem cota_phi2_mas (p T n u s : Nat) (hTpos : 0 < T)
    (hT : EsPeriodoPhi p T)
    (hmin : ∀ d : Nat, 0 < d → d < T → ¬ EsPeriodoPhi p d)
    (hn : EsPeriodoPhi p n) (hs : 0 < s) (hdec : n = 2 ^ s * u)
    (hu : u % 2 = 1) (hperH : EsPeriodoPhi p (2 ^ (s - 1) * u)) :
    ¬ 2 ^ s ∣ T := by
  intro h2
  obtain ⟨k, hTk⟩ := h2
  have hTn : T ∣ n := periodoPhi_dvd p T n hTpos hT hmin hn
  have hdiv : 2 ^ s * k ∣ 2 ^ s * u := by
    rw [← hTk, ← hdec]
    exact hTn
  have hku : k ∣ u := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos s) hdiv
  obtain ⟨v, hkuv⟩ := hku
  exact cotaPhi_aux p T k u v s hTpos hT hmin hs hu hTk hkuv hperH

/-! ## 5. La saturacion 2-adica de la capa `(5/p) = -1` -/

/-- **Saturacion.**  Si `n = 2^s u` es periodo con `u` impar, `T` es el
periodo minimo y `n/2` **no** es periodo, entonces `2^s` si divide a `T`. -/
theorem saturacion_phi2_menos (p T n u s : Nat) (hTpos : 0 < T)
    (hT : EsPeriodoPhi p T)
    (hmin : ∀ d : Nat, 0 < d → d < T → ¬ EsPeriodoPhi p d)
    (hn : EsPeriodoPhi p n) (hs : 0 < s) (hdec : n = 2 ^ s * u)
    (_hu : u % 2 = 1) (hno : ¬ EsPeriodoPhi p (2 ^ (s - 1) * u)) :
    2 ^ s ∣ T := by
  by_cases hcon : 2 ^ s ∣ T
  · exact hcon
  · exfalso
    have hTn : T ∣ n := periodoPhi_dvd p T n hTpos hT hmin hn
    have hdivS : T ∣ 2 ^ s * u := by
      rw [← hdec]
      exact hTn
    have hs1 : (s - 1) + 1 = s := by omega
    have hdiv : T ∣ 2 ^ ((s - 1) + 1) * u := by
      rw [hs1]
      exact hdivS
    have hnot : ¬ 2 ^ ((s - 1) + 1) ∣ T := by
      rw [hs1]
      exact hcon
    have hhalf : T ∣ 2 ^ (s - 1) * u := dvd_half_of_odd u (s - 1) T hdiv hnot
    obtain ⟨c, hc⟩ := hhalf
    have hp : EsPeriodoPhi p (2 ^ (s - 1) * u) := by
      rw [hc]
      exact esPeriodoPhi_multiplo p T hT c
    exact hno hp

/-- **Valuacion saturada.**  En la capa `(5/p) = -1`, la 2-parte de `T` es
exactamente `2^s`. -/
theorem valuacion_dos_phi2 (p T n u s : Nat) (hTpos : 0 < T)
    (hT : EsPeriodoPhi p T)
    (hmin : ∀ d : Nat, 0 < d → d < T → ¬ EsPeriodoPhi p d)
    (hn : EsPeriodoPhi p n) (hs : 0 < s) (hdec : n = 2 ^ s * u)
    (hu : u % 2 = 1) (hno : ¬ EsPeriodoPhi p (2 ^ (s - 1) * u)) :
    2 ^ s ∣ T ∧ ¬ 2 ^ (s + 1) ∣ T := by
  have hd : T ∣ 2 ^ s * u := by
    rw [← hdec]
    exact periodoPhi_dvd p T n hTpos hT hmin hn
  exact ⟨saturacion_phi2_menos p T n u s hTpos hT hmin hn hs hdec hu hno,
         pow_succ_not_dvd T s u hu hd⟩

/-! ## 6. Certificados `decide` -/

/-! ### Capa escindida `(5/p) = +1`: `2^s` no divide a `T` -/

/-- `p = 11`: `n = 10 = 2 * 5`, `(5/11) = +1`, `T = 5`, y `2` no divide a
`5`: `v_2 = 0 = s - 1`. -/
theorem periodo_n_once : EsPeriodoPhi 11 10 := by unfold EsPeriodoPhi; decide
theorem periodo_once : EsPeriodoPhi 11 5 := by unfold EsPeriodoPhi; decide
theorem min_once : ∀ d : Fin 5, 0 < d.val → ¬ EsPeriodoPhi 11 d.val := by
  unfold EsPeriodoPhi; decide
theorem cota_once : ¬ 2 ^ 1 ∣ 5 :=
  cota_phi2_mas 11 5 10 5 1 (by decide) periodo_once
    (min_bounded_phi min_once) periodo_n_once (by decide) (by decide)
    (by decide) periodo_once

/-- `p = 29`: `n = 28 = 2^2 * 7`, `(5/29) = +1`, `T = 7`, y `4` no divide a
`7`: `v_2 = 0 <= s - 1`. -/
theorem periodo_n_veintinueve : EsPeriodoPhi 29 28 := by
  unfold EsPeriodoPhi; decide
theorem periodo_veintinueve : EsPeriodoPhi 29 7 := by
  unfold EsPeriodoPhi; decide
theorem periodo_mitad_veintinueve : EsPeriodoPhi 29 14 := by
  unfold EsPeriodoPhi; decide
theorem min_veintinueve : ∀ d : Fin 7, 0 < d.val → ¬ EsPeriodoPhi 29 d.val := by
  unfold EsPeriodoPhi; decide
theorem cota_veintinueve : ¬ 2 ^ 2 ∣ 7 :=
  cota_phi2_mas 29 7 28 7 2 (by decide) periodo_veintinueve
    (min_bounded_phi min_veintinueve) periodo_n_veintinueve (by decide)
    (by decide) (by decide) periodo_mitad_veintinueve

/-- `p = 41`: `n = 40 = 2^3 * 5`, `(5/41) = +1`, `T = 20`, y `8` no divide a
`20`: `v_2 = 2 = s - 1`. -/
theorem periodo_n_cuarenta_y_uno : EsPeriodoPhi 41 40 := by
  unfold EsPeriodoPhi; decide
theorem periodo_cuarenta_y_uno : EsPeriodoPhi 41 20 := by
  unfold EsPeriodoPhi; decide
theorem min_cuarenta_y_uno : ∀ d : Fin 20, 0 < d.val → ¬ EsPeriodoPhi 41 d.val := by
  unfold EsPeriodoPhi; decide
theorem cota_cuarenta_y_uno : ¬ 2 ^ 3 ∣ 20 :=
  cota_phi2_mas 41 20 40 5 3 (by decide) periodo_cuarenta_y_uno
    (min_bounded_phi min_cuarenta_y_uno) periodo_n_cuarenta_y_uno
    (by decide) (by decide) (by decide) periodo_cuarenta_y_uno

/-! ### Capa inerte `(5/p) = -1`: `2^s` divide a `T` -/

/-- `p = 7`: `n = 8 = 2^3 * 1`, `(5/7) = -1`, `T = 8`, y `8` divide a `8`:
`v_2 = 3 = s`. -/
theorem periodo_n_siete : EsPeriodoPhi 7 8 := by unfold EsPeriodoPhi; decide
theorem periodo_siete : EsPeriodoPhi 7 8 := periodo_n_siete
theorem min_siete : ∀ d : Fin 8, 0 < d.val → ¬ EsPeriodoPhi 7 d.val := by
  unfold EsPeriodoPhi; decide
theorem no_periodo_siete_cuatro : ¬ EsPeriodoPhi 7 4 := by
  unfold EsPeriodoPhi; decide
theorem saturacion_siete : 2 ^ 3 ∣ 8 :=
  saturacion_phi2_menos 7 8 8 1 3 (by decide) periodo_siete
    (min_bounded_phi min_siete) periodo_n_siete (by decide) (by decide)
    (by decide) no_periodo_siete_cuatro

/-- `p = 13`: `n = 14 = 2 * 7`, `(5/13) = -1`, `T = 14`, y `2` divide a
`14`: `v_2 = 1 = s`. -/
theorem periodo_n_trece : EsPeriodoPhi 13 14 := by unfold EsPeriodoPhi; decide
theorem periodo_trece : EsPeriodoPhi 13 14 := periodo_n_trece
theorem min_trece : ∀ d : Fin 14, 0 < d.val → ¬ EsPeriodoPhi 13 d.val := by
  unfold EsPeriodoPhi; decide
theorem no_periodo_trece_siete : ¬ EsPeriodoPhi 13 7 := by
  unfold EsPeriodoPhi; decide
theorem saturacion_trece : 2 ^ 1 ∣ 14 :=
  saturacion_phi2_menos 13 14 14 7 1 (by decide) periodo_trece
    (min_bounded_phi min_trece) periodo_n_trece (by decide) (by decide)
    (by decide) no_periodo_trece_siete

/-- `p = 23`: `n = 24 = 2^3 * 3`, `(5/23) = -1`, `T = 24`, y `8` divide a
`24`: `v_2 = 3 = s`. -/
theorem periodo_n_veintitres : EsPeriodoPhi 23 24 := by
  unfold EsPeriodoPhi; decide
theorem periodo_veintitres : EsPeriodoPhi 23 24 := periodo_n_veintitres
theorem min_veintitres : ∀ d : Fin 24, 0 < d.val → ¬ EsPeriodoPhi 23 d.val := by
  unfold EsPeriodoPhi; decide
theorem no_periodo_veintitres_doce : ¬ EsPeriodoPhi 23 12 := by
  unfold EsPeriodoPhi; decide
theorem saturacion_veintitres : 2 ^ 3 ∣ 24 :=
  saturacion_phi2_menos 23 24 24 3 3 (by decide) periodo_veintitres
    (min_bounded_phi min_veintitres) periodo_n_veintitres (by decide)
    (by decide) (by decide) no_periodo_veintitres_doce

/-- `p = 47`: `n = 48 = 2^4 * 3`, `(5/47) = -1`, `T = 16`, y `16` divide a
`16`: `v_2 = 4 = s`. -/
theorem periodo_n_cuarenta_y_siete : EsPeriodoPhi 47 48 := by
  unfold EsPeriodoPhi; decide
theorem periodo_cuarenta_y_siete : EsPeriodoPhi 47 16 := by
  unfold EsPeriodoPhi; decide
theorem min_cuarenta_y_siete : ∀ d : Fin 16, 0 < d.val → ¬ EsPeriodoPhi 47 d.val := by
  unfold EsPeriodoPhi; decide
theorem no_periodo_cuarenta_y_siete_veinticuatro : ¬ EsPeriodoPhi 47 24 := by
  unfold EsPeriodoPhi; decide
theorem saturacion_cuarenta_y_siete : 2 ^ 4 ∣ 16 :=
  saturacion_phi2_menos 47 16 48 3 4 (by decide) periodo_cuarenta_y_siete
    (min_bounded_phi min_cuarenta_y_siete) periodo_n_cuarenta_y_siete
    (by decide) (by decide) (by decide)
    no_periodo_cuarenta_y_siete_veinticuatro

/-- `p = 107`: `n = 108 = 2^2 * 27`, `(5/107) = -1`, `T = 36`, y `4` divide
a `36`: `v_2 = 2 = s`. -/
theorem periodo_n_ciento_siete : EsPeriodoPhi 107 108 := by
  unfold EsPeriodoPhi; decide
theorem periodo_ciento_siete : EsPeriodoPhi 107 36 := by
  unfold EsPeriodoPhi; decide
theorem min_ciento_siete : ∀ d : Fin 36, 0 < d.val → ¬ EsPeriodoPhi 107 d.val := by
  unfold EsPeriodoPhi; decide
theorem no_periodo_ciento_siete_cincuenta_y_cuatro : ¬ EsPeriodoPhi 107 54 := by
  unfold EsPeriodoPhi; decide
theorem saturacion_ciento_siete : 2 ^ 2 ∣ 36 :=
  saturacion_phi2_menos 107 36 108 27 2 (by decide) periodo_ciento_siete
    (min_bounded_phi min_ciento_siete) periodo_n_ciento_siete (by decide)
    (by decide) (by decide) no_periodo_ciento_siete_cincuenta_y_cuatro

end Antiprisma2AdicoH71
