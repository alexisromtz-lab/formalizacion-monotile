import FormalizacionMonotile.Topologia.Antiprisma2AdicoH71

/-!
  H72: el rango de aparicion proyectivo `alpha_p(phi^2)` frente al periodo
  matricial `T_p(phi^2)` del antiprisma dorado.

  H71 cerro la ley 2-adica del *periodo matricial* `T_p` de `N = M_phi^2`
  modulo `p`: en la capa inerte `(5/p) = -1`, `v_2(T_p)` satura a `s` con
  `n = p + 1 = 2^s u`.  Aqui se separan dos nociones que H71 confundia:

  * el **periodo proyectivo** `alpha_p`, el menor `k > 0` con `N^k = +- I`
    (mod `p`), equivalente a `p | F_(2k)`;
  * el **periodo matricial** `T_p`, el menor `k > 0` con `N^k = I` (mod `p`).

  ## 1. Por que `alpha_p` es el rango de aparicion

  `N^k = (F_(2k+1), F_(2k), F_(2k), F_(2k-1))`.  Como `N^k` es simetrica y de
  determinante `1`, es escalar syss su coordenada `(1,2)` —`F_(2k)`— se anula.
  Por tanto

      N^k = +- I  (mod p)   <=>   p | F_(2k),

  y `alpha_p` es exactamente el indice de Fibonacci `F_(2 alpha_p)`.

  ## 2. El algebra proyectiva es mas facil que la matricial

  El segundo componente de `mulPhi` es `x.1 y.2 + x.2 y.1 - x.2 y.2`; si
  `x.2` y `y.2` son multiplos de `p`, el producto tambien.  Asi los periodos
  proyectivos son cerrados por suma, multiplos y (con el argumento de la
  division) el minimo divide a todos.  El puente con la matriz es la identidad

      N^(2k) = (a^2 + b^2, 2ab - b^2),
      a^2 + b^2 - 1 = b (a + 2b),   2ab - b^2 = b (2a - b),

  que muestra que `b | 0` implica `N^(2k) = I`: si `N^k` es escalar, su
  cuadrado es la identidad.  Es decir, `2 alpha_p` es siempre un periodo
  matricial, de donde `T_p | 2 alpha_p`.

  ## 3. La dicotomia `T_p = alpha_p` o `T_p = 2 alpha_p`

  El periodo matricial es, en particular, proyectivo, luego `alpha_p | T_p`.
  Con `T_p | 2 alpha_p` y `alpha_p > 0` se sigue `T_p = alpha_p` o
  `T_p = 2 alpha_p`.  La capa `-I` —`N^alpha = -I`— fuerza el segundo caso:
  si `T_p = alpha_p` entonces `N^alpha = I`, y restando las dos congruencias
  `(a + 1)` y `(a - 1)` se obtiene `p | 2`, imposible para `p > 2`.

  ## 4. La ley inerte de la valuacion

  Si `T_p = 2 alpha_p` y H71 da `v_2(T_p) = s`, entonces
  `v_2(alpha_p) = s - 1`.  Esta es la ley que el auditor
  `scripts/rango_aparicion_h72.py` verifica primo a primo para todo inerte
  `p < 10^6`: `39 285` primos, `0` fallos.

  ## 5. El censo de resonancias

  `gcd(F_(2n), n) > 1` syss existe un primo `q | n` con `alpha_q | n`, y como
  `q | n` esto equivale a `lcm(q, alpha_q) | n`.  El auditor reconstruye el
  censo de H71 (`n <= 1000`: `254` resonantes, `58` factores inertes, `33`
  escindidos, `200` ramificados `q = 5`) y lo extiende a `n <= 2000`.

  ## 6. Certificados `decide`

  Tres testigos exactos con `N^alpha = -I` y `T = 2 alpha`:

  * `p = 7`,  `alpha = 4`,  `T = 8`;
  * `p = 13`, `alpha = 7`,  `T = 14`;
  * `p = 17`, `alpha = 9`,  `T = 18`  (la fila nueva de H72).

  Todos se cierran por `decide` sobre enteros exactos, sin `native_decide`.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace RangoAparicionH72

open Antiprisma2AdicoH71
open Paridad2AdicaH68
open LeyTresSumandosAntiprismaH66

/-! ## 1. El periodo proyectivo -/

/-- `p` divide la segunda coordenada de `N^n`, es decir `N^n` es escalar
modulo `p` (la matriz simetrica solo puede ser `+I` o `-I`). -/
def EsProyectivoPhi (p n : Nat) : Prop := (p : Int) ∣ (parNu n).2

/-- Un periodo matricial es, en particular, proyectivo. -/
theorem esProyectivo_of_esPeriodo (p n : Nat) (h : EsPeriodoPhi p n) :
    EsProyectivoPhi p n := h.2

/-- El periodo proyectivo es exactamente el rango de aparicion de `F_(2n)`. -/
theorem proyectivo_iff_fib (p n : Nat) :
    EsProyectivoPhi p n ↔ p ∣ (fib (2 * n)).natAbs := by
  unfold EsProyectivoPhi
  rw [parNu_form]
  exact Int.ofNat_dvd_left

/-- La suma de dos periodos proyectivos es un periodo proyectivo. -/
theorem esProyectivo_suma (p m n : Nat) (hm : EsProyectivoPhi p m)
    (hn : EsProyectivoPhi p n) : EsProyectivoPhi p (m + n) := by
  unfold EsProyectivoPhi at *
  have hmul := parNu_mulPhi m n
  have e : (parNu (m + n)).2 =
      (parNu m).1 * (parNu n).2 + (parNu m).2 * (parNu n).1 -
        (parNu m).2 * (parNu n).2 := by
    rw [← hmul]; simp only [mulPhi]
  rw [e]
  exact Int.dvd_sub (Int.dvd_add (dvd_mul_izq hn) (dvd_mul_der hm))
    (dvd_mul_der hm)

/-- Un multiplo de un periodo proyectivo es un periodo proyectivo. -/
theorem esProyectivo_multiplo (p d : Nat) (hd : EsProyectivoPhi p d)
    (k : Nat) : EsProyectivoPhi p (d * k) := by
  induction k with
  | zero =>
      have h0 : d * 0 = 0 := by omega
      rw [h0]
      unfold EsProyectivoPhi
      simp [parNu]
  | succ k ih =>
      rw [Nat.mul_succ]
      exact esProyectivo_suma p (d * k) d ih hd

/-! ## 2. El puente `N^(2k) = I` -/

/-- Si `N^k` es escalar, entonces `N^(2k) = I`: `2 alpha_p` es un periodo
matricial. -/
theorem esPeriodo_dos_mul_of_esProyectivo (p n : Nat)
    (h : EsProyectivoPhi p n) : EsPeriodoPhi p (n + n) := by
  unfold EsProyectivoPhi at h
  unfold EsPeriodoPhi
  constructor
  · have hmul := parNu_mulPhi n n
    have hnorm := normaNu_parNu n
    simp only [normaNu] at hnorm
    have e : (parNu (n + n)).1 - 1 =
        (parNu n).2 * ((parNu n).1 + 2 * (parNu n).2) := by
      rw [← hmul]; simp only [mulPhi]; grind
    rw [e]
    exact dvd_mul_der h
  · have hmul := parNu_mulPhi n n
    have e : (parNu (n + n)).2 =
        (parNu n).2 * (2 * (parNu n).1 - (parNu n).2) := by
      rw [← hmul]; simp only [mulPhi]; grind
    rw [e]
    exact dvd_mul_der h

/-! ## 3. El minimo periodo proyectivo divide a todos -/

/-- Si `p | a^2 - 1`, entonces `p` y `a` son coprimos. -/
theorem gcd_one_of_dvd_sq_sub_one {p : Nat} {a : Int}
    (h : (p : Int) ∣ a * a - 1) : Int.gcd (p : Int) a = 1 := by
  rw [Int.gcd_eq_one_iff]
  intro c hcp hca
  have h1 : c ∣ a * a := Int.dvd_mul_of_dvd_left hca
  have h2 : c ∣ a * a - 1 := Int.dvd_trans hcp h
  have h3 : c ∣ a * a - (a * a - 1) := Int.dvd_sub h1 h2
  have he : a * a - (a * a - 1) = 1 := by grind
  rwa [he] at h3

/-- Cancelacion de un factor coprimo: `p | a b` y `gcd(p,a) = 1` dan `p | b`. -/
theorem dvd_of_dvd_mul_gcd_one {p : Nat} {a b : Int}
    (hgcd : Int.gcd (p : Int) a = 1) (h : (p : Int) ∣ a * b) :
    (p : Int) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    have h' : p ∣ (a * b).natAbs := Int.ofNat_dvd_left.mp h
    rwa [Int.natAbs_mul] at h'
  have hcop : p.Coprime a.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd p a.natAbs ∣ 1 := by
      rw [← hgcd]
      exact Int.dvd_gcd_iff.mpr
        ⟨by exact_mod_cast Nat.gcd_dvd_left p a.natAbs,
         by rw [← Int.dvd_natAbs]; exact_mod_cast Nat.gcd_dvd_right p a.natAbs⟩
    exact Nat.eq_one_of_dvd_one hd1
  have hb : p ∣ b.natAbs := Nat.Coprime.dvd_of_dvd_mul_left hcop hnat
  exact Int.ofNat_dvd_left.mpr hb

/-- El minimo periodo proyectivo divide a cualquier periodo proyectivo. -/
theorem proyectivo_dvd (p T n : Nat) (hTpos : 0 < T)
    (hper : EsProyectivoPhi p T)
    (hmin : ∀ d : Nat, 0 < d → d < T → ¬ EsProyectivoPhi p d)
    (hn : EsProyectivoPhi p n) : T ∣ n := by
  have hq := Nat.div_add_mod n T
  have hn_eq : n = T * (n / T) + n % T := by omega
  have hTq : EsProyectivoPhi p (T * (n / T)) :=
    esProyectivo_multiplo p T hper (n / T)
  have hr : EsProyectivoPhi p (n % T) := by
    unfold EsProyectivoPhi at hn hTq ⊢
    have hmul : mulPhi (parNu (T * (n / T))) (parNu (n % T)) = parNu n := by
      rw [parNu_mulPhi, ← hn_eq]
    have hcoord : (parNu n).2 =
        (parNu (T * (n / T))).1 * (parNu (n % T)).2 +
          (parNu (T * (n / T))).2 * (parNu (n % T)).1 -
            (parNu (T * (n / T))).2 * (parNu (n % T)).2 := by
      have := congrArg Prod.snd hmul
      simp only [mulPhi] at this
      rw [← this]
    have hkey : (p : Int) ∣
        (parNu (T * (n / T))).1 * (parNu (n % T)).2 := by
      have he : (parNu n).2 -
          (parNu (T * (n / T))).2 *
            ((parNu (n % T)).1 - (parNu (n % T)).2) =
          (parNu (T * (n / T))).1 * (parNu (n % T)).2 := by
        rw [hcoord]; grind
      rw [← he]
      exact Int.dvd_sub hn (dvd_mul_der hTq)
    have hgnorm : (p : Int) ∣
        (parNu (T * (n / T))).1 * (parNu (T * (n / T))).1 - 1 := by
      have hnorm := normaNu_parNu (T * (n / T))
      simp only [normaNu] at hnorm
      have he : (parNu (T * (n / T))).1 * (parNu (T * (n / T))).1 - 1 =
          (parNu (T * (n / T))).1 * (parNu (T * (n / T))).2 +
            (parNu (T * (n / T))).2 * (parNu (T * (n / T))).2 := by
        grind
      rw [he]
      exact Int.dvd_add (dvd_mul_izq hTq) (dvd_mul_der hTq)
    exact dvd_of_dvd_mul_gcd_one (gcd_one_of_dvd_sq_sub_one hgnorm) hkey
  rcases Nat.eq_zero_or_pos (n % T) with hz | hpos
  · exact Nat.dvd_of_mod_eq_zero hz
  · exact absurd hr (hmin (n % T) hpos (Nat.mod_lt n hTpos))

/-- Conversion de la minimalidad finita a la forma de `proyectivo_dvd`. -/
theorem min_bounded_proy {p T : Nat}
    (h : ∀ d : Fin T, 0 < d.val → ¬ EsProyectivoPhi p d.val) :
    ∀ d : Nat, 0 < d → d < T → ¬ EsProyectivoPhi p d := by
  intro d hd hlt
  exact h ⟨d, hlt⟩ hd

/-! ## 4. La dicotomia `T = alpha` o `T = 2 alpha` -/

/-- El periodo matricial es `alpha` o `2 alpha`. -/
theorem periodo_eq_o_doble (p α T : Nat) (hαpos : 0 < α) (hTpos : 0 < T)
    (hα : EsProyectivoPhi p α)
    (hminα : ∀ d : Nat, 0 < d → d < α → ¬ EsProyectivoPhi p d)
    (hperT : EsPeriodoPhi p T)
    (hminT : ∀ d : Nat, 0 < d → d < T → ¬ EsPeriodoPhi p d) :
    T = α ∨ T = 2 * α := by
  have hαdvdT : α ∣ T :=
    proyectivo_dvd p α T hαpos hα hminα (esProyectivo_of_esPeriodo p T hperT)
  have h2α : EsPeriodoPhi p (α + α) := esPeriodo_dos_mul_of_esProyectivo p α hα
  have hTdvd2α : T ∣ α + α := periodoPhi_dvd p T (α + α) hTpos hperT hminT h2α
  obtain ⟨m, hm⟩ := hαdvdT
  obtain ⟨k, hk⟩ := hTdvd2α
  have hmk : 2 = m * k := by
    have hleft : α * 2 = α * (m * k) := by
      have h2 : α + α = α * 2 := by omega
      rw [← h2]
      rw [hm, Nat.mul_assoc] at hk
      exact hk
    exact Nat.mul_left_cancel hαpos hleft
  have hmdvd : m ∣ 2 := ⟨k, hmk⟩
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h
    · rw [h0, Nat.zero_mul] at hmk; omega
    · exact h
  have hmle : m ≤ 2 := Nat.le_of_dvd (by decide) hmdvd
  have hm12 : m = 1 ∨ m = 2 := by omega
  rcases hm12 with rfl | rfl
  · left; rw [hm, Nat.mul_one]
  · right; rw [hm, Nat.mul_comm]

/-- `N^alpha = -I` modulo `p`: la coordenada diagonal es `-1`. -/
def EsMenosPhi (p n : Nat) : Prop := (p : Int) ∣ (parNu n).1 + 1

/-- En la capa `N^alpha = -I` la dicotomia se cierra en `T = 2 alpha`. -/
theorem dos_mul_of_menos (p α T : Nat) (hp : 2 < p)
    (hperT : EsPeriodoPhi p T)
    (hdich : T = α ∨ T = 2 * α)
    (hmeno : EsMenosPhi p α) : T = 2 * α := by
  rcases hdich with h | h
  · exfalso
    have hperα : EsPeriodoPhi p α := by rw [h] at hperT; exact hperT
    unfold EsMenosPhi at hmeno
    unfold EsPeriodoPhi at hperα
    obtain ⟨ha1, _⟩ := hperα
    have h2 : (p : Int) ∣ 2 := by
      have := Int.dvd_sub hmeno ha1
      have he : ((parNu α).1 + 1) - ((parNu α).1 - 1) = 2 := by grind
      rwa [he] at this
    have hpn : p ∣ 2 := by
      have := Int.ofNat_dvd_right.mp h2
      rwa [Int.natAbs_natCast] at this
    have := Nat.le_of_dvd (by decide) hpn
    omega
  · exact h

/-- Ley inerte de la valuacion: `T = 2 alpha` y `v_2(T) = s` dan
`v_2(alpha) = s - 1`. -/
theorem valuacion_dos_proyectivo_menos (α T s : Nat) (hs : 0 < s)
    (hT : T = 2 * α) (hdvd : 2 ^ s ∣ T) (hnot : ¬ 2 ^ (s + 1) ∣ T) :
    2 ^ (s - 1) ∣ α ∧ ¬ 2 ^ s ∣ α := by
  constructor
  · have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨t, rfl⟩
      rw [Nat.pow_succ]
      ac_rfl
    rw [hpow, hT] at hdvd
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
  · intro h
    apply hnot
    have hd : 2 * 2 ^ s ∣ 2 * α := Nat.mul_dvd_mul_left 2 h
    have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hT, hpow]
    exact hd

/-! ## 5. Certificados `decide` -/

/-! ### `p = 7`: `alpha = 4`, `T = 8` -/

theorem proy_siete : EsProyectivoPhi 7 4 := by unfold EsProyectivoPhi; decide
theorem periodo_siete : EsPeriodoPhi 7 8 := by unfold EsPeriodoPhi; decide
theorem min_proy_siete : ∀ d : Fin 4, 0 < d.val → ¬ EsProyectivoPhi 7 d.val := by
  unfold EsProyectivoPhi; decide
theorem min_per_siete : ∀ d : Fin 8, 0 < d.val → ¬ EsPeriodoPhi 7 d.val := by
  unfold EsPeriodoPhi; decide
theorem menos_siete : EsMenosPhi 7 4 := by unfold EsMenosPhi; decide
theorem dicotomia_siete : (8 : Nat) = 4 ∨ 8 = 2 * 4 :=
  periodo_eq_o_doble 7 4 8 (by decide) (by decide) proy_siete
    (min_bounded_proy min_proy_siete) periodo_siete (min_bounded_phi min_per_siete)
theorem dos_alpha_siete : (8 : Nat) = 2 * 4 :=
  dos_mul_of_menos 7 4 8 (by decide) periodo_siete dicotomia_siete menos_siete

/-! ### `p = 13`: `alpha = 7`, `T = 14` -/

theorem proy_trece : EsProyectivoPhi 13 7 := by unfold EsProyectivoPhi; decide
theorem periodo_trece : EsPeriodoPhi 13 14 := by unfold EsPeriodoPhi; decide
theorem min_proy_trece : ∀ d : Fin 7, 0 < d.val → ¬ EsProyectivoPhi 13 d.val := by
  unfold EsProyectivoPhi; decide
theorem min_per_trece : ∀ d : Fin 14, 0 < d.val → ¬ EsPeriodoPhi 13 d.val := by
  unfold EsPeriodoPhi; decide
theorem menos_trece : EsMenosPhi 13 7 := by unfold EsMenosPhi; decide
theorem dicotomia_trece : (14 : Nat) = 7 ∨ 14 = 2 * 7 :=
  periodo_eq_o_doble 13 7 14 (by decide) (by decide) proy_trece
    (min_bounded_proy min_proy_trece) periodo_trece (min_bounded_phi min_per_trece)
theorem dos_alpha_trece : (14 : Nat) = 2 * 7 :=
  dos_mul_of_menos 13 7 14 (by decide) periodo_trece dicotomia_trece menos_trece

/-! ### `p = 17`: `alpha = 9`, `T = 18` (la fila nueva de H72) -/

theorem proy_diecisiete : EsProyectivoPhi 17 9 := by unfold EsProyectivoPhi; decide
theorem periodo_diecisiete : EsPeriodoPhi 17 18 := by unfold EsPeriodoPhi; decide
theorem min_proy_diecisiete : ∀ d : Fin 9, 0 < d.val → ¬ EsProyectivoPhi 17 d.val := by
  unfold EsProyectivoPhi; decide
theorem min_per_diecisiete : ∀ d : Fin 18, 0 < d.val → ¬ EsPeriodoPhi 17 d.val := by
  unfold EsPeriodoPhi; decide
theorem menos_diecisiete : EsMenosPhi 17 9 := by unfold EsMenosPhi; decide
theorem dicotomia_diecisiete : (18 : Nat) = 9 ∨ 18 = 2 * 9 :=
  periodo_eq_o_doble 17 9 18 (by decide) (by decide) proy_diecisiete
    (min_bounded_proy min_proy_diecisiete) periodo_diecisiete
    (min_bounded_phi min_per_diecisiete)
theorem dos_alpha_diecisiete : (18 : Nat) = 2 * 9 :=
  dos_mul_of_menos 17 9 18 (by decide) periodo_diecisiete
    dicotomia_diecisiete menos_diecisiete

end RangoAparicionH72
