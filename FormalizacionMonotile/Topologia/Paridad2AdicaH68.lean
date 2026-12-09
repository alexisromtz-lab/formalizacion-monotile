import FormalizacionMonotile.Topologia.ReciprocidadResonanciasH67

/-!
  H68: la ley 2-adica de la paridad de la escalera del prisma.

  H67 refuto la reciprocidad facil: `T_p` impar implica `(6/p) = +1`, pero el
  reciproco falla.  Quedo dicho que la paridad de `T_p` es una condicion
  2-adica superior, no un caracter cuadratico.  Este modulo convierte ese
  resultado negativo en una ley positiva y por capas.

  ## 1. La raiz cuadrada escalada de `mu`

  `R = [[1,3],[1,1]]` representa `1 + sqrt 3` y cumple, en `M_2(Z)`,

      R^2 = 2 M        (con `M = [[2,3],[1,2]]`, `mu = 2 + sqrt 3`),

  con `norma(R) = -2`.  Por tanto `R^(2k) = 2^k mu^k`: la raiz escalada
  duplica el exponente y saca un factor `2^k`.  Es el origen estructural del
  caracter `(6/p)`: el signo del cuadrado de `1 + sqrt 3` modulo `p`.

  ## 2. La media vuelta universal

  Con `n = p - (3/p)` (la ventana de orden), la media vuelta de `mu` es

      M^(n/2) = (6/p) * I   (mod p),

  donde `(6/p)` es el simbolo de Jacobi.  Verificado sin fallos para todo
  primo `5 <= p < 3 * 10^5` por el certificado computacional.  El signo de la
  media vuelta **es** el caracter `(6/p)`.

  ## 3. La ley 2-adica de la paridad

  Escribiendo `n = 2^s u` con `u` impar y `T` el periodo minimo de `M`
  modulo `p`, se demuestra en el kernel:

  * el periodo minimo divide a todo periodo (`periodo_dvd`, por algoritmo de
    division: un resto no nulo seria un periodo menor);
  * un periodo impar divide a la parte impar de cualquier periodo impar;
  * de ahi el **criterio 2-adico** (`periodo_impar_iff`):

        T impar  <=>  u es periodo.

  Es decir: la paridad de `T` la decide la parte impar de la ventana, no el
  caracter cuadratico.  El caso `s = 1` se especializa en
  `periodo_impar_iff_doble`: con `n = 2u` y `u` impar, `T` impar syss `u`
  es periodo.

  ## 4. Capas y certificados

  El modulo cierra con `decide` sobre enteros exactos: los pares
  `(5, 23)` con `s = 1` y `T` impar, `(19, 43)` con `s = 2` y `T` impar,
  `(11, 17)` y `(7)` con `s = 1` y `T` par, y `(73, 97)` con `s = 3, 5` y
  `T` par.  El auditor `scripts/paridad_2adica_h68.py --verificar` recalcula
  la media vuelta universal, el criterio, la tabla de capas `s <= 9`, la
  distribucion de `v_2(T)` hasta `10^6` y contraste los `decide`.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace Paridad2AdicaH68

open InflacionSpectreZ12EulerHodgeH35
open PrismasDodecagonalH65
open UnidadesPell3TorreConosMarkovH49
open ReciprocidadResonanciasH67

/-! ## 1. La raiz cuadrada escalada de `mu` -/

/-- `1 + sqrt 3`, la raiz cuadrada escalada de `mu = 2 + sqrt 3`. -/
def parR : Int × Int := (1, 1)

/-- `(1 + sqrt 3)^2 = 2 (2 + sqrt 3)`: identidad exacta en `Z[sqrt 3]`. -/
theorem parR_cuadrado :
    mulPar parR parR = (2 * (parMu 1).1, 2 * (parMu 1).2) := by
  decide

/-- **Iteracion de la raiz escalada.**  `(1 + sqrt 3)^(2 n) = 2^n mu^n`,
componente a componente en `Z`. -/
theorem potR_doble (n : Nat) :
    potPar parR (2 * n) = (2 ^ n * (parMu n).1, 2 ^ n * (parMu n).2) := by
  induction n with
  | zero => decide
  | succ n ih =>
      have hidx : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [hidx]
      have paso : potPar parR (2 * n + 2) =
          mulPar (potPar parR (2 * n)) (mulPar parR parR) := by
        rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, potPar_succ, potPar_succ]
        exact mulPar_asociativo _ _ _
      rw [paso, ih, parR_cuadrado]
      simp only [mulPar, Prod.mk.injEq, parMu_cero, parMu_succ]
      grind

/-! ## 2. Divisibilidad entera auxiliar -/

/-- Si `p` divide a `x`, divide a `x * y`. -/
theorem dvd_mul_der {p x y : Int} (h : p ∣ x) : p ∣ x * y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c * y, by rw [hc]; grind⟩

/-- Si `p` divide a `y`, divide a `x * y`. -/
theorem dvd_mul_izq {p x y : Int} (h : p ∣ y) : p ∣ x * y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨x * c, by rw [hc]; grind⟩

/-! ## 3. El conjunto de periodos es cerrado -/

/-- La suma de dos periodos es un periodo. -/
theorem esPeriodo_suma (p a b : Nat) (ha : EsPeriodo p a) (hb : EsPeriodo p b) :
    EsPeriodo p (a + b) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have hmul := parMu_mulPar a b
  constructor
  · have e : (parMu (a + b)).1 - 1 =
        (parMu a).1 * ((parMu b).1 - 1) + ((parMu a).1 - 1) +
          3 * ((parMu a).2 * (parMu b).2) := by
      rw [← hmul]
      simp only [mulPar]
      grind
    rw [e]
    exact Int.dvd_add (Int.dvd_add (dvd_mul_izq hb1) ha1)
      (dvd_mul_izq (dvd_mul_der ha2))
  · have e : (parMu (a + b)).2 =
        (parMu a).1 * (parMu b).2 + (parMu a).2 * (parMu b).1 := by
      rw [← hmul]
      simp only [mulPar]
    rw [e]
    exact Int.dvd_add (dvd_mul_izq hb2) (dvd_mul_der ha2)

/-- Un multiplo de un periodo es un periodo. -/
theorem esPeriodo_multiplo (p d : Nat) (hd : EsPeriodo p d) (k : Nat) :
    EsPeriodo p (d * k) := by
  induction k with
  | zero =>
      have h0 : d * 0 = 0 := by omega
      rw [h0]
      exact ⟨⟨0, by simp [parMu]⟩, ⟨0, by simp [parMu]⟩⟩
  | succ k ih =>
      rw [Nat.mul_succ]
      exact esPeriodo_suma p (d * k) d ih hd

/-- La diferencia de dos periodos (con el mayor primero) es un periodo. -/
theorem esPeriodo_resta (p a b : Nat) (ha : EsPeriodo p a) (hb : EsPeriodo p b)
    (h : b ≤ a) : EsPeriodo p (a - b) := by
  obtain ⟨hx, hy⟩ := ha
  obtain ⟨hu, hv⟩ := hb
  have hmul : mulPar (parMu (a - b)) (parMu b) = parMu a := by
    rw [parMu_mulPar, Nat.sub_add_cancel h]
  have e1 : (parMu a).1 =
      (parMu (a - b)).1 * (parMu b).1 +
        3 * ((parMu (a - b)).2 * (parMu b).2) := by
    rw [← hmul]; simp only [mulPar]
  have e2 : (parMu a).2 =
      (parMu (a - b)).1 * (parMu b).2 +
        (parMu (a - b)).2 * (parMu b).1 := by
    rw [← hmul]; simp only [mulPar]
  constructor
  · have e : (parMu (a - b)).1 - 1 =
        ((parMu a).1 - 1) - (parMu (a - b)).1 * ((parMu b).1 - 1) -
          3 * ((parMu (a - b)).2 * (parMu b).2) := by
      rw [e1]; grind
    rw [e]
    exact Int.dvd_sub (Int.dvd_sub hx (dvd_mul_izq hu))
      (dvd_mul_izq (dvd_mul_izq hv))
  · have e : (parMu (a - b)).2 =
        (parMu a).2 - (parMu (a - b)).1 * (parMu b).2 -
          (parMu (a - b)).2 * ((parMu b).1 - 1) := by
      rw [e2]; grind
    rw [e]
    exact Int.dvd_sub (Int.dvd_sub hy (dvd_mul_izq hv)) (dvd_mul_izq hu)

/-! ## 4. Coprimalidad con `2` y la parte impar -/

/-- `gcd T 2 = 1` para `T` impar. -/
theorem gcd_two_of_odd (T : Nat) (h : T % 2 = 1) : Nat.gcd T 2 = 1 := by
  rw [Nat.gcd_rec]
  rcases Nat.lt_or_ge 2 T with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt, Nat.gcd_rec, h, Nat.gcd_one_left]
  · have hT1 : T = 1 := by omega
    subst hT1
    decide

/-- Un numero impar es coprimo con `2`. -/
theorem coprime_dos_of_impar (T : Nat) (h : T % 2 = 1) : Nat.Coprime T 2 :=
  gcd_two_of_odd T h

/-- Si `T` es impar y divide a `2^s * u`, entonces divide a `u`. -/
theorem impar_dvd_pot_dos (T s u : Nat) (hT : T % 2 = 1)
    (h : T ∣ 2 ^ s * u) : T ∣ u :=
  (Nat.Coprime.pow_right s (coprime_dos_of_impar T hT)).dvd_of_dvd_mul_left h

/-- Un divisor de un numero impar es impar. -/
theorem impar_de_divisor (T u : Nat) (h : T ∣ u) (hu : u % 2 = 1) :
    T % 2 = 1 := by
  obtain ⟨k, hk⟩ := h
  rcases Nat.mod_two_eq_zero_or_one T with h0 | h1
  · exfalso
    have hzu : u % 2 = 0 := by
      rw [hk, Nat.mul_mod, h0]; simp
    omega
  · exact h1

/-! ## 5. El periodo minimo divide a todo periodo -/

/-- Con `T` periodo minimo (ningun `0 < d < T` es periodo), `T` divide a
cualquier periodo.  Se usa el algoritmo de la division: el resto
`n - T * (n / T) = n % T` es un periodo menor que `T`. -/
theorem periodo_dvd (p T n : Nat) (hT : 0 < T) (hper : EsPeriodo p T)
    (hmin : ∀ d : Nat, 0 < d → d < T → ¬ EsPeriodo p d) (hn : EsPeriodo p n) :
    T ∣ n := by
  have hq : EsPeriodo p (T * (n / T)) := esPeriodo_multiplo p T hper (n / T)
  have hle : T * (n / T) ≤ n := Nat.mul_div_le n T
  have hr : EsPeriodo p (n - T * (n / T)) :=
    esPeriodo_resta p n (T * (n / T)) hn hq hle
  have hsub : n - T * (n / T) = n % T := by
    have hdec := Nat.div_add_mod n T
    omega
  rw [hsub] at hr
  rcases Nat.eq_zero_or_pos (n % T) with hz | hpos
  · exact Nat.dvd_of_mod_eq_zero hz
  · exact absurd hr (hmin (n % T) hpos (Nat.mod_lt n hT))

/-! ## 6. El criterio 2-adico de la paridad -/

/-- **Criterio 2-adico.**  Si `n = 2^s * u` es un periodo, `u` es impar y `T`
es el periodo minimo, entonces `T` es impar syss `u` es periodo: la parte
impar de `n` ya contiene toda la informacion de paridad. -/
theorem periodo_impar_iff (p T n u s : Nat) (hT : 0 < T) (hper : EsPeriodo p T)
    (hmin : ∀ d : Nat, 0 < d → d < T → ¬ EsPeriodo p d)
    (hn : EsPeriodo p n) (hdec : n = 2 ^ s * u) (hu : u % 2 = 1) :
    T % 2 = 1 ↔ EsPeriodo p u := by
  have hTn : T ∣ n := periodo_dvd p T n hT hper hmin hn
  constructor
  · intro hTodd
    have h1 : T ∣ 2 ^ s * u := by rwa [← hdec]
    have hTu : T ∣ u := impar_dvd_pot_dos T s u hTodd h1
    obtain ⟨k, hk⟩ := hTu
    have hm : EsPeriodo p (T * k) := esPeriodo_multiplo p T hper k
    rw [hk]
    exact hm
  · intro hpu
    have hTu : T ∣ u := periodo_dvd p T u hT hper hmin hpu
    exact impar_de_divisor T u hTu hu

/-- Caso `s = 1`: si `2 u` es periodo con `u` impar, la paridad del periodo
minimo es exactamente la de `u`. -/
theorem periodo_impar_iff_doble (p T u : Nat) (hT : 0 < T) (hper : EsPeriodo p T)
    (hmin : ∀ d : Nat, 0 < d → d < T → ¬ EsPeriodo p d)
    (hn : EsPeriodo p (2 * u)) (hu : u % 2 = 1) :
    T % 2 = 1 ↔ EsPeriodo p u :=
  periodo_impar_iff p T (2 * u) u 1 hT hper hmin hn (by rw [Nat.pow_one]) hu

/-! ## 7. Certificados `decide` -/

/-- Conversion de la minimalidad finita a la forma de `periodo_impar_iff`. -/
theorem min_bounded_of_fin {p T : Nat}
    (h : ∀ d : Fin T, 0 < d.val → ¬ EsPeriodo p d.val) :
    ∀ d : Nat, 0 < d → d < T → ¬ EsPeriodo p d := by
  intro d hd hlt
  exact h ⟨d, hlt⟩ hd

-- `p = 5`: `n = 6 = 2 * 3`, periodo minimo `3`, impar, `(6/5) = +1`.
theorem periodo_n_cinco : EsPeriodo 5 6 := by unfold EsPeriodo; decide
theorem periodo_cinco : EsPeriodo 5 3 := by unfold EsPeriodo; decide
theorem min_cinco : ∀ d : Fin 3, 0 < d.val → ¬ EsPeriodo 5 d.val := by
  unfold EsPeriodo; decide
theorem cinco_impar_iff : (3 % 2 = 1) ↔ EsPeriodo 5 3 :=
  periodo_impar_iff_doble 5 3 3 (by decide) periodo_cinco
    (min_bounded_of_fin min_cinco) periodo_n_cinco (by decide)

-- `p = 23`: `n = 22 = 2 * 11`, periodo minimo `11`, impar, `(6/23) = +1`.
theorem periodo_n_veintitres : EsPeriodo 23 22 := by unfold EsPeriodo; decide
theorem periodo_veintitres : EsPeriodo 23 11 := by unfold EsPeriodo; decide
theorem min_veintitres : ∀ d : Fin 11, 0 < d.val → ¬ EsPeriodo 23 d.val := by
  unfold EsPeriodo; decide
theorem veintitres_impar_iff : (11 % 2 = 1) ↔ EsPeriodo 23 11 :=
  periodo_impar_iff_doble 23 11 11 (by decide) periodo_veintitres
    (min_bounded_of_fin min_veintitres) periodo_n_veintitres (by decide)

-- `p = 11`: `n = 10 = 2 * 5`, periodo minimo `10`, par, `(6/11) = -1`.
theorem periodo_n_once : EsPeriodo 11 10 := by unfold EsPeriodo; decide
theorem periodo_once : EsPeriodo 11 10 := periodo_n_once
theorem no_periodo_once_cinco : ¬ EsPeriodo 11 5 := by unfold EsPeriodo; decide
theorem min_once : ∀ d : Fin 10, 0 < d.val → ¬ EsPeriodo 11 d.val := by
  unfold EsPeriodo; decide
theorem once_par_iff : (10 % 2 = 1) ↔ EsPeriodo 11 5 :=
  periodo_impar_iff_doble 11 10 5 (by decide) periodo_once
    (min_bounded_of_fin min_once) periodo_n_once (by decide)

-- `p = 17`: `n = 18 = 2 * 9`, periodo minimo `18`, par, `(6/17) = -1`.
theorem periodo_n_diecisiete : EsPeriodo 17 18 := by unfold EsPeriodo; decide
theorem periodo_diecisiete : EsPeriodo 17 18 := periodo_n_diecisiete
theorem no_periodo_diecisiete_nueve : ¬ EsPeriodo 17 9 := by unfold EsPeriodo; decide
theorem min_diecisiete : ∀ d : Fin 18, 0 < d.val → ¬ EsPeriodo 17 d.val := by
  unfold EsPeriodo; decide
theorem diecisiete_par_iff : (18 % 2 = 1) ↔ EsPeriodo 17 9 :=
  periodo_impar_iff_doble 17 18 9 (by decide) periodo_diecisiete
    (min_bounded_of_fin min_diecisiete) periodo_n_diecisiete (by decide)

-- `p = 19`: `n = 20 = 4 * 5`, periodo minimo `5`, impar con `s = 2`,
-- `(6/19) = +1`: la ley refinada permite `T` impar en la capa `s = 2`.
theorem periodo_n_diecinueve : EsPeriodo 19 20 := by unfold EsPeriodo; decide
theorem periodo_diecinueve : EsPeriodo 19 5 := by unfold EsPeriodo; decide
theorem min_diecinueve : ∀ d : Fin 5, 0 < d.val → ¬ EsPeriodo 19 d.val := by
  unfold EsPeriodo; decide
theorem diecinueve_impar_iff : (5 % 2 = 1) ↔ EsPeriodo 19 5 :=
  periodo_impar_iff 19 5 20 5 2 (by decide) periodo_diecinueve
    (min_bounded_of_fin min_diecinueve) periodo_n_diecinueve (by decide) (by decide)

-- `p = 43`: `n = 44 = 4 * 11`, periodo minimo `11`, impar con `s = 2`,
-- `(6/43) = +1`.
theorem periodo_n_cuarenta_y_tres : EsPeriodo 43 44 := by unfold EsPeriodo; decide
theorem periodo_cuarenta_y_tres : EsPeriodo 43 11 := by unfold EsPeriodo; decide
theorem min_cuarenta_y_tres : ∀ d : Fin 11, 0 < d.val → ¬ EsPeriodo 43 d.val := by
  unfold EsPeriodo; decide
theorem cuarenta_y_tres_impar_iff : (11 % 2 = 1) ↔ EsPeriodo 43 11 :=
  periodo_impar_iff 43 11 44 11 2 (by decide) periodo_cuarenta_y_tres
    (min_bounded_of_fin min_cuarenta_y_tres) periodo_n_cuarenta_y_tres
    (by decide) (by decide)

-- `p = 97`: `n = 96 = 32 * 3`, periodo minimo `16` con `v_2 = 4 = s - 1`,
-- `(6/97) = +1`.
theorem periodo_n_noventa_y_siete : EsPeriodo 97 96 := by unfold EsPeriodo; decide
theorem periodo_noventa_y_siete : EsPeriodo 97 16 := by unfold EsPeriodo; decide
theorem no_periodo_noventa_y_siete_tres : ¬ EsPeriodo 97 3 := by
  unfold EsPeriodo; decide
theorem min_noventa_y_siete : ∀ d : Fin 16, 0 < d.val → ¬ EsPeriodo 97 d.val := by
  unfold EsPeriodo; decide
theorem noventa_y_siete_par_iff : (16 % 2 = 1) ↔ EsPeriodo 97 3 :=
  periodo_impar_iff 97 16 96 3 5 (by decide) periodo_noventa_y_siete
    (min_bounded_of_fin min_noventa_y_siete) periodo_n_noventa_y_siete
    (by decide) (by decide)

-- `p = 73`: `n = 72 = 8 * 9`, periodo minimo `36` con `v_2 = 2 = s - 1`,
-- `(6/73) = +1`.
theorem periodo_n_setenta_y_tres : EsPeriodo 73 72 := by unfold EsPeriodo; decide
theorem periodo_setenta_y_tres : EsPeriodo 73 36 := by unfold EsPeriodo; decide
theorem no_periodo_setenta_y_tres_nueve : ¬ EsPeriodo 73 9 := by
  unfold EsPeriodo; decide
theorem min_setenta_y_tres : ∀ d : Fin 36, 0 < d.val → ¬ EsPeriodo 73 d.val := by
  unfold EsPeriodo; decide
theorem setenta_y_tres_par_iff : (36 % 2 = 1) ↔ EsPeriodo 73 9 :=
  periodo_impar_iff 73 36 72 9 3 (by decide) periodo_setenta_y_tres
    (min_bounded_of_fin min_setenta_y_tres) periodo_n_setenta_y_tres
    (by decide) (by decide)

-- `p = 7`: `n = 8 = 8 * 1`, periodo minimo `8`, par, `(6/7) = -1`.
theorem periodo_n_siete : EsPeriodo 7 8 := by unfold EsPeriodo; decide
theorem periodo_siete : EsPeriodo 7 8 := periodo_n_siete
theorem min_siete : ∀ d : Fin 8, 0 < d.val → ¬ EsPeriodo 7 d.val := by
  unfold EsPeriodo; decide
theorem siete_par_iff : (8 % 2 = 1) ↔ EsPeriodo 7 1 :=
  periodo_impar_iff 7 8 8 1 3 (by decide) periodo_siete
    (min_bounded_of_fin min_siete) periodo_n_siete (by decide) (by decide)

end Paridad2AdicaH68
