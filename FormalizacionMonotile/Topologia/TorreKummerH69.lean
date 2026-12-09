import FormalizacionMonotile.Topologia.Paridad2AdicaH68

/-!
  H69: la torre de Kummer 2-adica y la transparencia impar.

  H68 cerro la *paridad* de la escalera del prisma: escribiendo la ventana
  `n = p - (3/p) = 2^s u` con `u` impar, el periodo minimo `T_p` de
  `M = [[2,3],[1,2]]` modulo `p` es impar syss `u` es periodo.  El caracter
  `(6/p)` decidia la media vuelta `M^(n/2) = (6/p) I`.  Aqui se sube un piso:
  se determina la *valuacion* `v_2(T_p)` entera y se desacopla la parte
  impar.

  ## 1. La cota y la saturacion 2-adicas

  El signo de la media vuelta se lee en `EsPeriodo`: `(6/p) = +1` equivale a
  que `2^(s-1) u = n/2` sea periodo (`M^(n/2) = I`).  Los dos teoremas
  centrales son:

  * **Cota** (`cota_chi6_mas`).  Si `n/2` es periodo y `2^s` divide a `T`,
    entonces `T = 2^s k` con `k | u`, y `k` es impar.  Escribiendo
    `u = k v` con `v` impar, la identidad

        n/2 = 2^(s-1) u = T * m + 2^(s-1) k,   v = 2 m + 1,

    exhibe `2^(s-1) k` como *diferencia de periodos*: es un periodo positivo
    estrictamente menor que `T = 2^(s-1) k * 2`.  Eso viola la minimalidad.
    Luego `2^s` **no** divide a `T`: en la capa `(6/p) = +1` la valuacion
    cae, `v_2(T_p) <= s - 1`.

  * **Saturacion** (`saturacion_chi6_menos`).  Reciprocamente, si `n/2` no es
    periodo (media vuelta `-I`) entonces `2^s` si divide a `T`.  La clave es
    `dvd_half_of_odd`: si `T` divide a `2^(s+1) u` con `u` impar y `2^(s+1)`
    no divide a `T`, entonces `T` ya divide a `2^s u`.  Iterando, la parte
    2-adica de `T` queda *saturada*: `v_2(T_p) = s`.

  Juntas dan `valuacion_dos_saturada`:

      (6/p) = -1  =>  T = 2^s * w  con  w  impar  (v_2(T_p) = s),

  el lado determinista del espectro.  El lado `(6/p) = +1` es el tramo
  estadistico de la ley del elemento uniforme, contrastado —no demostrado—
  por el auditor `scripts/torre_kummer_h69.py` (tipo Artin-Hooley).

  ## 2. Coprimalidad y la parte impar

  `coprime_mul_dvd_iff` descompone la divisibilidad por un producto de
  coprimos, herramienta natural para separar la parte 2-adica de la impar:
  `a b | T  <=>  a | T  y  b | T`.  Con ella, la dicotomia 2-adica se
  transporta a cualquier factorizacion coprima de `n`.

  ## 3. Ley del elemento uniforme (tramo estadistico)

  Dentro de una capa `s` con `(6/p) = +1` el grupo tiene orden `2^(s-1) u`.
  Si `mu` se comporta como *elemento uniforme* de su 2-grupo de Sylow, su
  2-parte es geometrica:

      P(v_2(T_p) = 0)       = 2^(-(s-1)),
      P(v_2(T_p) = j)       = 2^(j-s),   1 <= j <= s-1,

  que suma exactamente `1` en cada capa (la cola de masa `1/2` siempre cae
  en el nivel maximo `j = s-1`).  El auditor la contrasta celda a celda.

  ## 4. Transparencia impar (tramo estadistico)

  Para `l` impar la 2-torre no ve a `l`: la ley marginal es

      P(l | T_p) = l / (l^2 - 1),   P(v_l(T_p) = r) = l^(1-r) / (l+1),

  y condicionando a `l | n`:

      P(l | T_p | l | n) = l / (l+1),
      P(v_l(T_p) = r | l | n) = (l-1) l^(1-r) / (l+1).

  La ley de niveles `(l-1)/l^(2r)` de los borradores **no** normaliza: su
  suma es `1/(l+1)`, no `l/(l^2-1)`.  El certificado lo deja escrito.

  ## 5. La celda no es una clase mod 24

  El refinamiento fino: para `s >= 2` la celda `(s, (6/p))` fija `p mod 24`
  (una clase) y con ello `p mod 3`; para `s = 1` deja **dos** clases mod 24.
  Si `m` de las `k` clases de la celda cumplen `3 | n`, el modelo exacto es

      P(3 | T_p | s, (6/p)) = (3/4) * (m / k),

  porque en las clases con `3 | n` vale `P(3 | T | 3 | n) = 3/4` y en las
  otras `3` no divide a `T` (pues `T | n`).  La supuesta dependencia de
  `l = 3` con la coordenada 2-adica era solo la clase mod 3.

  ## 6. Certificados `decide`

  `cota_73` y `cota_97` instancian la cota con `p = 73, 97` (ambos
  `(6/p) = +1`, con `v_2(T_p) = s - 1`); `saturacion_17`, `saturacion_7` y
  `saturacion_11` instancian la saturacion con `p = 17, 7, 11` (los tres
  `(6/p) = -1`, con `v_2(T_p) = s`).  Todos se cierran por `decide` sobre
  enteros exactos.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace TorreKummerH69

open ReciprocidadResonanciasH67
open Paridad2AdicaH68
open UnidadesPell3TorreConosMarkovH49
open InflacionSpectreZ12EulerHodgeH35

/-! ## 1. Coprimalidad: un producto de coprimos divide syss cada factor -/

/-- **Descomposicion coprima de la divisibilidad.**  Si `a` y `b` son
coprimos, `a * b` divide a `T` syss cada uno divide a `T`. -/
theorem coprime_mul_dvd_iff {a b T : Nat} (h : Nat.Coprime a b) :
    a * b ∣ T ↔ a ∣ T ∧ b ∣ T := by
  constructor
  · intro hd
    exact ⟨Nat.dvd_trans (Nat.dvd_mul_right a b) hd,
           Nat.dvd_trans (Nat.dvd_mul_left b a) hd⟩
  · intro ⟨ha, hb⟩
    exact h.mul_dvd_of_dvd_of_dvd ha hb

/-! ## 2. La parte 2-adica de un divisor de `2^(s+1) u` -/

/-- **Bajar un piso 2-adico.**  Si `u` es impar y `T` divide a `2^(s+1) u`
pero `2^(s+1)` no divide a `T`, entonces `T` ya divide a `2^s u`: la
valuacion de `T` es a lo sumo `s`.  Induccion sobre `s`, partiendo `T` en
par o impar. -/
theorem dvd_half_of_odd (u : Nat) :
    ∀ (s T : Nat), T ∣ 2 ^ (s + 1) * u → ¬ 2 ^ (s + 1) ∣ T → T ∣ 2 ^ s * u := by
  intro s
  induction s with
  | zero =>
      intro T hdiv hnot
      have hTodd : T % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one T with h0 | h1
        · exfalso
          apply hnot
          have h2 : 2 ^ (0 + 1) = 2 := by decide
          rw [h2]
          refine ⟨T / 2, ?_⟩
          have hdm := Nat.div_add_mod T 2
          omega
        · exact h1
      have hTu : T ∣ u := impar_dvd_pot_dos T 1 u hTodd (by simpa using hdiv)
      simpa using hTu
  | succ k ih =>
      intro T hdiv hnot
      rcases Nat.mod_two_eq_zero_or_one T with hT0 | hT1
      · -- `T = 2 T'`: cancelamos un `2` y aplicamos la hipotesis inductiva.
        obtain ⟨T', hT'⟩ : ∃ T', T = 2 * T' := by
          refine ⟨T / 2, ?_⟩
          have hdm := Nat.div_add_mod T 2
          omega
        have he : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
          rw [Nat.pow_succ]
          ac_rfl
        have hdiv' : T' ∣ 2 ^ (k + 1) * u := by
          have h := hdiv
          rw [hT', he, Nat.mul_assoc] at h
          exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
        have hnot' : ¬ 2 ^ (k + 1) ∣ T' := by
          intro hc
          apply hnot
          rw [hT', he]
          exact Nat.mul_dvd_mul_left 2 hc
        have ih' : T' ∣ 2 ^ k * u := ih T' hdiv' hnot'
        rw [hT']
        have hgoal : 2 ^ (k + 1) * u = 2 * (2 ^ k * u) := by
          rw [Nat.pow_succ]
          ac_rfl
        rw [hgoal]
        exact Nat.mul_dvd_mul_left 2 ih'
      · -- `T` impar: ya divide a `u`, y `u` divide a `2^(k+1) u`.
        have hTu : T ∣ u := impar_dvd_pot_dos T (k + 2) u hT1 (by simpa using hdiv)
        exact Nat.dvd_trans hTu (Nat.dvd_mul_left u (2 ^ (k + 1)))

/-- **La 2-parte nunca se sube de `s`.**  Si `T` divide a `n = 2^s u` con
`u` impar, entonces `2^(s+1)` no divide a `T`. -/
theorem pow_succ_not_dvd (T s u : Nat) (hu : u % 2 = 1) (h : T ∣ 2 ^ s * u) :
    ¬ 2 ^ (s + 1) ∣ T := by
  intro hc
  have h1 : 2 ^ (s + 1) ∣ 2 ^ s * u := Nat.dvd_trans hc h
  have he : 2 ^ (s + 1) = 2 ^ s * 2 := Nat.pow_succ 2 s
  rw [he] at h1
  have h2 : 2 ∣ u := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos s) h1
  obtain ⟨c, hc2⟩ := h2
  omega

/-! ## 3. La cota 2-adica de la capa `(6/p) = +1` -/

/-- Nucleo de la cota: con `T = 2^s k`, `u = k v` y `n/2` periodo, la
diferencia `T m - n/2` exhibe un periodo menor que `T`. -/
theorem cota_aux (p T k u v s : Nat) (hTpos : 0 < T) (hT : EsPeriodo p T)
    (hmin : ∀ d : Nat, 0 < d → d < T → ¬ EsPeriodo p d) (hs : 0 < s)
    (hu : u % 2 = 1) (hTk : T = 2 ^ s * k) (hkuv : u = k * v)
    (hperH : EsPeriodo p (2 ^ (s - 1) * u)) : False := by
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
  have hperTm : EsPeriodo p (T * m) := esPeriodo_multiplo p T hT m
  have hpern0 : EsPeriodo p (2 ^ (s - 1) * k) := by
    have h := esPeriodo_resta p (2 ^ (s - 1) * u) (T * m) hperH hperTm hle
    rw [hu0, Nat.add_sub_cancel_left] at h
    exact h
  have hpos : 0 < 2 ^ (s - 1) * k := Nat.mul_pos (Nat.two_pow_pos (s - 1)) hkpos
  have hlt : 2 ^ (s - 1) * k < T := by
    rw [hT2]
    omega
  exact hmin (2 ^ (s - 1) * k) hpos hlt hpern0

/-- **Cota.**  Si `n = 2^s u` es periodo, `u` es impar, `T` es el periodo
minimo y `n/2 = 2^(s-1) u` es periodo, entonces `2^s` no divide a `T`; es
decir `v_2(T_p) <= s - 1`: en la capa `(6/p) = +1` la valuacion no satura. -/
theorem cota_chi6_mas (p T n u s : Nat) (hTpos : 0 < T) (hT : EsPeriodo p T)
    (hmin : ∀ d : Nat, 0 < d → d < T → ¬ EsPeriodo p d)
    (hn : EsPeriodo p n) (hs : 0 < s) (hdec : n = 2 ^ s * u) (hu : u % 2 = 1)
    (hperH : EsPeriodo p (2 ^ (s - 1) * u)) : ¬ 2 ^ s ∣ T := by
  intro h2
  obtain ⟨k, hTk⟩ := h2
  have hTn : T ∣ n := periodo_dvd p T n hTpos hT hmin hn
  have hdiv : 2 ^ s * k ∣ 2 ^ s * u := by
    rw [← hTk, ← hdec]
    exact hTn
  have hku : k ∣ u := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos s) hdiv
  obtain ⟨v, hkuv⟩ := hku
  exact cota_aux p T k u v s hTpos hT hmin hs hu hTk hkuv hperH

/-! ## 4. La saturacion 2-adica de la capa `(6/p) = -1` -/

/-- **Saturacion.**  Si `n = 2^s u` es periodo con `u` impar, `T` es el
periodo minimo y `n/2` **no** es periodo, entonces `2^s` si divide a `T`:
`v_2(T_p) = s`. -/
theorem saturacion_chi6_menos (p T n u s : Nat) (hTpos : 0 < T)
    (hT : EsPeriodo p T)
    (hmin : ∀ d : Nat, 0 < d → d < T → ¬ EsPeriodo p d)
    (hn : EsPeriodo p n) (hs : 0 < s) (hdec : n = 2 ^ s * u) (_hu : u % 2 = 1)
    (hno : ¬ EsPeriodo p (2 ^ (s - 1) * u)) : 2 ^ s ∣ T := by
  by_cases hcon : 2 ^ s ∣ T
  · exact hcon
  · exfalso
    have hTn : T ∣ n := periodo_dvd p T n hTpos hT hmin hn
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
    have hp : EsPeriodo p (2 ^ (s - 1) * u) := by
      rw [hc]
      exact esPeriodo_multiplo p T hT c
    exact hno hp

/-- **Valuacion saturada.**  En la capa `(6/p) = -1`, la 2-parte de `T` es
exactamente `2^s`: `2^s | T` y `2^(s+1) ∤ T`. -/
theorem valuacion_dos_saturada (p T n u s : Nat) (hTpos : 0 < T)
    (hT : EsPeriodo p T)
    (hmin : ∀ d : Nat, 0 < d → d < T → ¬ EsPeriodo p d)
    (hn : EsPeriodo p n) (hs : 0 < s) (hdec : n = 2 ^ s * u) (hu : u % 2 = 1)
    (hno : ¬ EsPeriodo p (2 ^ (s - 1) * u)) :
    2 ^ s ∣ T ∧ ¬ 2 ^ (s + 1) ∣ T := by
  have hd : T ∣ 2 ^ s * u := by
    rw [← hdec]
    exact periodo_dvd p T n hTpos hT hmin hn
  exact ⟨saturacion_chi6_menos p T n u s hTpos hT hmin hn hs hdec hu hno,
         pow_succ_not_dvd T s u hu hd⟩

/-! ## 5. Certificados `decide` -/

/-- `p = 73`: `n = 72 = 2^3 * 9`, `(6/73) = +1`, `T = 36`, y `8` no divide a
`36`: la cota se satura en `v_2 = 2 = s - 1`. -/
theorem cota_73 : ¬ 2 ^ 3 ∣ 36 :=
  cota_chi6_mas 73 36 72 9 3 (by decide) periodo_setenta_y_tres
    (min_bounded_of_fin min_setenta_y_tres) periodo_n_setenta_y_tres
    (by decide) (by decide) (by decide) periodo_setenta_y_tres

/-- `p = 97`: `n = 96 = 2^5 * 3`, `(6/97) = +1`, `T = 16`, y `32` no divide
a `16`: `v_2 = 4 = s - 1`. -/
theorem cota_97 : ¬ 2 ^ 5 ∣ 16 :=
  cota_chi6_mas 97 16 96 3 5 (by decide) periodo_noventa_y_siete
    (min_bounded_of_fin min_noventa_y_siete) periodo_n_noventa_y_siete
    (by decide) (by decide) (by decide)
    (by unfold EsPeriodo; decide)

/-- `p = 17`: `n = 18 = 2 * 9`, `(6/17) = -1`, `T = 18`, y `2` divide a
`18`: la saturacion con `s = 1`. -/
theorem saturacion_17 : 2 ^ 1 ∣ 18 :=
  saturacion_chi6_menos 17 18 18 9 1 (by decide) periodo_diecisiete
    (min_bounded_of_fin min_diecisiete) periodo_n_diecisiete
    (by decide) (by decide) (by decide) no_periodo_diecisiete_nueve

/-- `p = 11`: `n = 10 = 2 * 5`, `(6/11) = -1`, `T = 10`, y `2` divide a
`10`: la saturacion con `s = 1`. -/
theorem saturacion_11 : 2 ^ 1 ∣ 10 :=
  saturacion_chi6_menos 11 10 10 5 1 (by decide) Paridad2AdicaH68.periodo_once
    (min_bounded_of_fin min_once) periodo_n_once
    (by decide) (by decide) (by decide) no_periodo_once_cinco

/-- `p = 7`: `n = 8 = 2^3 * 1`, `(6/7) = -1`, `T = 8`, y `8` divide a `8`:
la saturacion con `s = 3`. -/
theorem saturacion_7 : 2 ^ 3 ∣ 8 :=
  saturacion_chi6_menos 7 8 8 1 3 (by decide) Paridad2AdicaH68.periodo_siete
    (min_bounded_of_fin min_siete) periodo_n_siete
    (by decide) (by decide) (by decide)
    (by unfold EsPeriodo; decide)

end TorreKummerH69
