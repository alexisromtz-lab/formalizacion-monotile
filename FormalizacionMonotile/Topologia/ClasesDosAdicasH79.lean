import FormalizacionMonotile.Topologia.LucasDescensoH78

/-!
  H79a: el desplazamiento 2-adico del periodo de `phi^2`.

  H78 dejo el descenso sobre primos apoyado en una unica entrada aritmetica,
  `z(p) | p - (5/p)`.  Aqui se afina esa entrada en el unico primo que la
  congruencia no ve: el `2`.  La fuente es la identidad maestra de la ventana
  dorada.

  ## 1. La identidad maestra (cita)

  Sea `phi` la razon dorada y `u = -phi^2`.  En `F_p[sqrt 5]`, con `z = z(p)`
  el orden multiplicativo de `u` modulo `p`, vale

      u ^ ((p - (5/p)) / 2) = (-1 / p),

  donde `(5/p)` es el simbolo de Legendre y `(-1/p) = (-1)^((p-1)/2)`.
  Escrita con `n = (p - (5/p)) / 2`, la identidad dice exactamente una de dos
  cosas:

  * signo `+1`: `u^n = 1`; como `z` es el orden, `z | n`;
  * signo `-1`: `u^n = -1`, luego `u^(2n) = 1` y `u^n != 1`, es decir
    `z | 2n` y `z` no divide a `n`.

  Este modulo NO demuestra la identidad: no hay `F_p[sqrt 5]` en el kernel
  puro.  Lo que demuestra es que esas dos alternativas, y solo ellas, fijan el
  exponente de `2` en `z`.  El contenido 2-adico de la identidad es entonces
  incondicional respecto de `p mod 5`.

  ## 2. El desplazamiento

  Si `z | 2n` pero `z` no divide a `n`, entonces `z` ha consumido exactamente
  un factor `2` mas que `n`: `v2 z = v2 n + 1`.  Vale para cualquier par
  `(z, n)`: no usa ni la primalidad ni el signo de `5`.  Es el contenido entero
  de la identidad maestra por el lado del `2`.

  ## 3. La tabla de las ocho clases

  `(5/p)` solo depende de `p mod 5`; `(-1/p)` solo de `p mod 4`.  Cruzando con
  `p mod 8` quedan ocho clases `(p mod 8, (5/p))`, y en cada una el signo esta
  fijado y `n` es un cociente explicito de `p -+ 1`:

  | `p mod 8` | `(5/p)` | signo | `n`       | consecuencia         |
  |-----------|---------|-------|-----------|----------------------|
  | 1         | -1      | +1    | `(p+1)/2` | `v2 z = 0`           |
  | 5         | -1      | +1    | `(p+1)/2` | `v2 z = 0`           |
  | 3         | +1      | -1    | `(p-1)/2` | `v2 z = 1`           |
  | 7         | +1      | -1    | `(p-1)/2` | `v2 z = 1`           |
  | 3         | -1      | -1    | `(p+1)/2` | `v2 z = 2`           |
  | 7         | -1      | -1    | `(p+1)/2` | `v2 z = v2 (p+1)`    |
  | 5         | +1      | +1    | `(p-1)/2` | `v2 z <= 1`          |
  | 1         | +1      | +1    | `(p-1)/2` | `v2 z <= v2((p-1)/2)`|

  Las seis primeras filas son teorema.  Las dos ultimas solo acotan: con signo
  `+1`, `z` es un divisor de `n` y su parte impar queda libre.  Que en la fila
  `(5, +1)` el valor medido sea `0` o `1`, y que la fila `(1, +1)` siga la
  cascada `1/6, 1/6, 1/(3*2^(j-2))`, es medicion de H79b, no teorema.

  ## 4. El carril del `5`

  La identidad maestra no dice nada del `5` mas alla de `z | p -+ 1`.  Del
  teorema de Lucas sale el carril complementario: `5 | z` obliga a `p = +-1
  mod 5`.  La medicion de H79b registra que en el rango barrido solo aparece
  `p = 1 mod 5`; el kernel solo puede afirmar `+-1`.

  ## 5. Lo que NO se demuestra aqui

  La identidad maestra, la existencia de `z` como orden en `F_p[sqrt 5]`, y la
  distribucion de la parte impar en las dos clases libres.  Lo primero entra
  como hipotesis; lo demas queda como medicion.
-/

set_option maxHeartbeats 800000

namespace ClasesDosAdicasH79

open AnatomiaColisionesH76
open Paridad2AdicaH68
open LucasDescensoH78

/-! ## 1. La descomposicion 2-adica -/

/-- **La potencia que cabe.**  Para `o` impar, `2^j` divide a `2^a * o` syss
`j <= a`: el factor impar no aporta ninguno de los `2`.  Es el unico punto donde
interviene la coprimalidad con `2`, y se apoya en `impar_dvd_pot_dos` de H68. -/
theorem pot_dvd_pot_mul_impar (j a o : Nat) (ho : o % 2 = 1) :
    2 ^ j ∣ 2 ^ a * o ↔ j ≤ a := by
  constructor
  · intro h
    have hcop : Nat.Coprime (2 ^ j) o :=
      (coprime_dos_of_impar o ho).symm.pow_left j
    have h1 : 2 ^ j ∣ 2 ^ a := by
      rw [Nat.mul_comm] at h
      exact hcop.dvd_of_dvd_mul_left h
    refine Nat.le_of_not_lt (fun hlt : a < j => ?_)
    have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
    have hle : 2 ^ j ≤ 2 ^ a := Nat.le_of_dvd hpos h1
    have hlt2 : 2 ^ a < 2 ^ j := Nat.pow_lt_pow_right (by decide) hlt
    omega
  · intro h
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 h) o

/-- **Descomposicion 2-adica.**  Todo entero no nulo se escribe `2^k * o` con
`o` impar.  Induccion fuerte: o es impar, o es par y se parte por la mitad. -/
theorem existe_descomposicion (n : Nat) (h : n ≠ 0) :
    ∃ k o, n = 2 ^ k * o ∧ o % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
    · have h2dvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
      have hn2 : 2 ≤ n := by
        have hpos : 0 < n := Nat.pos_of_ne_zero h
        have := Nat.le_of_dvd hpos h2dvd
        omega
      have hhalf : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have hhalf0 : n / 2 ≠ 0 := by omega
      obtain ⟨k, o, hk, ho⟩ := ih (n / 2) hhalf hhalf0
      refine ⟨k + 1, o, ?_, ho⟩
      have hdec : n = 2 ^ k * o * 2 := by
        rw [← hk]
        exact (Nat.div_mul_cancel h2dvd).symm
      rw [Nat.pow_succ, hdec]
      exact (by ac_rfl : 2 ^ k * o * 2 = 2 ^ k * 2 * o)
    · exact ⟨0, n, by rw [Nat.pow_zero, Nat.one_mul], hodd⟩

/-- La valoracion 2-adica `v2 n`: el exponente de `2` en `n`, y `0` en `n = 0`.
Se define por la descomposicion anterior; el testigo de `Classical.choose` es el
exponente. -/
noncomputable def v2 (n : Nat) : Nat :=
  if h : n = 0 then 0 else Classical.choose (existe_descomposicion n h)

/-- La descomposicion que define `v2`: `n = 2^(v2 n) * o` con `o` impar. -/
theorem v2_descomp (n : Nat) (h : n ≠ 0) :
    ∃ o, n = 2 ^ v2 n * o ∧ o % 2 = 1 := by
  have hc : v2 n = Classical.choose (existe_descomposicion n h) := by
    unfold v2
    rw [dite_eq_right h]
  rw [hc]
  exact Classical.choose_spec (existe_descomposicion n h)

/-- Las dos propiedades de la descomposicion, para un exponente dado: `2^k`
divide y `2^(k+1)` no.  Se separa de `v2` para no reescribir dentro de la propia
definicion. -/
theorem spec_de_descomp (n k o : Nat) (hn : n = 2 ^ k * o) (ho : o % 2 = 1) :
    2 ^ k ∣ n ∧ ¬ 2 ^ (k + 1) ∣ n := by
  constructor
  · rw [hn]
    exact Nat.dvd_mul_right (2 ^ k) o
  · intro hd
    rw [hn] at hd
    have := (pot_dvd_pot_mul_impar (k + 1) k o ho).mp hd
    omega

/-- **La potencia siguiente no divide.**  `v2 n` es exactamente el exponente
maximo. -/
theorem v2_spec (n : Nat) (h : n ≠ 0) :
    2 ^ v2 n ∣ n ∧ ¬ 2 ^ (v2 n + 1) ∣ n := by
  obtain ⟨o, hn, ho⟩ := v2_descomp n h
  exact spec_de_descomp n (v2 n) o hn ho

/-- **La potencia 2-adica divide.**  `2^j` divide a `n` (no nulo) syss `j` no
supera a `v2 n`.  Todo lo que sigue sobre `v2` es esta equivalencia. -/
theorem v2_dvd_iff (n : Nat) (h : n ≠ 0) (j : Nat) :
    2 ^ j ∣ n ↔ j ≤ v2 n := by
  constructor
  · intro hd
    refine Nat.le_of_not_lt (fun hlt : v2 n < j => ?_)
    exact (v2_spec n h).2
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hd)
  · intro hle
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hle) (v2_spec n h).1

/-- **Del divisor a la valoracion.**  Si `2^k` divide y `2^(k+1)` no, entonces
`v2 n = k`. -/
theorem v2_eq_of_dvd_not_dvd (n k : Nat) (hn : n ≠ 0)
    (h1 : 2 ^ k ∣ n) (h2 : ¬ 2 ^ (k + 1) ∣ n) : v2 n = k := by
  have hk1 : k ≤ v2 n := (v2_dvd_iff n hn k).mp h1
  have hk2 : ¬ k + 1 ≤ v2 n := fun hle => h2 ((v2_dvd_iff n hn (k + 1)).mpr hle)
  omega

/-- Un numero impar tiene valoracion `0`. -/
theorem v2_eq_zero_of_odd (n : Nat) (h : n % 2 = 1) : v2 n = 0 := by
  have hnot : ¬ 2 ∣ n := by
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  have hn : n ≠ 0 := by
    intro h0
    rw [h0] at h
    omega
  have h1 : ¬ 1 ≤ v2 n := by
    intro hle
    exact hnot (by
      have := (v2_dvd_iff n hn 1).mpr hle
      rwa [Nat.pow_one] at this)
  omega

/-- **`v2 0 = 0`**, la convencion de `v2`. -/
theorem v2_zero : v2 0 = 0 := by
  unfold v2
  exact dite_eq_left rfl

/-- **Monotonia.**  Si `z` divide a `m` no nulo, su valoracion no supera la de
`m`.  Es la mitad "signo `+1`" de la identidad maestra. -/
theorem v2_dvd_mono (z m : Nat) (hm : m ≠ 0) (h : z ∣ m) : v2 z ≤ v2 m := by
  refine Nat.le_of_not_lt (fun hlt : v2 m < v2 z => ?_)
  have hz0 : z ≠ 0 := by
    intro hz
    rw [hz] at h
    exact hm (Nat.zero_dvd.mp h)
  have hpow : 2 ^ v2 z ∣ m := Nat.dvd_trans (v2_spec z hz0).1 h
  have := (v2_dvd_iff m hm (v2 z)).mp hpow
  omega

/-! ## 2. El desplazamiento 2-adico -/

/-- **El desplazamiento, en divisibilidad.**  Si `z | 2n` y `z` no divide a `n`,
entonces `2^(k+1) | z` syss `2^k | n`: subir un escalon en `z` es bajar uno en
`n`.  Se prueba descomponiendo `z = 2^b * e` y `n = 2^a * o`; la hipotesis
`z` no divide a `n` fuerza `b = a + 1` y `e | o`. -/
theorem desplazamiento_dvd (z n k : Nat) (h1 : z ∣ 2 * n) (h2 : ¬ z ∣ n) :
    2 ^ (k + 1) ∣ z ↔ 2 ^ k ∣ n := by
  have hn0 : n ≠ 0 := by
    intro hn
    exact h2 (by rw [hn]; exact Nat.dvd_zero z)
  have hz0 : z ≠ 0 := by
    intro hz
    rw [hz] at h1
    have h2n : 2 * n = 0 := Nat.zero_dvd.mp h1
    have hn : n = 0 := by omega
    exact hn0 hn
  obtain ⟨a, o, hn, ho⟩ := existe_descomposicion n hn0
  obtain ⟨b, e, hz, he⟩ := existe_descomposicion z hz0
  -- `2 n = 2^(a+1) * o`
  have h2n : 2 ^ (a + 1) * o = 2 * n := by
    rw [hn, Nat.pow_succ]
    exact (by ac_rfl : 2 ^ a * 2 * o = 2 * (2 ^ a * o))
  have hz2n : z ∣ 2 ^ (a + 1) * o := by
    rw [h2n]
    exact h1
  -- `b <= a + 1`
  have hb_le : b ≤ a + 1 := by
    refine (pot_dvd_pot_mul_impar b (a + 1) o ho).mp ?_
    rw [hz] at hz2n
    exact Nat.dvd_trans (Nat.dvd_mul_right (2 ^ b) e) hz2n
  -- `e | o`
  have heo : e ∣ o := by
    have hze : e ∣ z := by
      rw [hz]
      exact Nat.dvd_mul_left e (2 ^ b)
    exact impar_dvd_pot_dos e (a + 1) o he (Nat.dvd_trans hze hz2n)
  -- `b = a + 1`: si no, `z` dividiria a `n`
  have hb_eq : b = a + 1 := by
    refine Nat.le_antisymm hb_le ?_
    refine Nat.le_of_not_lt (fun hlt : b < a + 1 => ?_)
    have hba : b ≤ a := by omega
    exact h2 (by
      rw [hz, hn]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 hba) heo)
  rw [hz, hb_eq, hn, pot_dvd_pot_mul_impar (k + 1) (a + 1) e he,
    pot_dvd_pot_mul_impar k a o ho]
  omega

/-- **El desplazamiento, en valoracion.**  La forma que se usa en la tabla:
`z | 2n` y `z` no divide a `n` dan `v2 z = v2 n + 1`. -/
theorem desplazamiento (z n : Nat) (h1 : z ∣ 2 * n) (h2 : ¬ z ∣ n) :
    v2 z = v2 n + 1 := by
  have hn0 : n ≠ 0 := by
    intro hn
    exact h2 (by rw [hn]; exact Nat.dvd_zero z)
  have hz0 : z ≠ 0 := by
    intro hz
    rw [hz] at h1
    have h2n : 2 * n = 0 := Nat.zero_dvd.mp h1
    have hn : n = 0 := by omega
    exact hn0 hn
  have hlower : v2 n + 1 ≤ v2 z := by
    refine (v2_dvd_iff z hz0 (v2 n + 1)).mp ?_
    exact (desplazamiento_dvd z n (v2 n) h1 h2).mpr
      ((v2_dvd_iff n hn0 (v2 n)).mpr (Nat.le_refl _))
  have hupper : ¬ 2 ^ (v2 n + 2) ∣ z := by
    intro hd
    exact (v2_spec n hn0).2 ((desplazamiento_dvd z n (v2 n + 1) h1 h2).mp hd)
  have hupper' : ¬ v2 n + 2 ≤ v2 z := fun hle =>
    hupper ((v2_dvd_iff z hz0 (v2 n + 2)).mpr hle)
  have := Nat.lt_of_not_le hupper'
  omega

/-! ## 3. Duplicar y partir por la mitad -/

/-- Doblar un numero sube su valoracion en uno. -/
theorem v2_mul_two (n : Nat) (h : n ≠ 0) : v2 (2 * n) = v2 n + 1 := by
  have hne : 2 * n ≠ 0 := by omega
  have h1 : 2 ^ (v2 n + 1) ∣ 2 * n := by
    rw [show 2 ^ (v2 n + 1) = 2 * 2 ^ v2 n by
      rw [Nat.pow_succ]
      ac_rfl]
    exact Nat.mul_dvd_mul (a := 2) (b := 2) (c := 2 ^ v2 n) (d := n)
      (Nat.dvd_refl 2) (v2_spec n h).1
  have h2 : ¬ 2 ^ (v2 n + 2) ∣ 2 * n := by
    intro hd
    have hcancel : 2 ^ (v2 n + 1) ∣ n := by
      have hsplit : 2 ^ (v2 n + 2) = 2 * 2 ^ (v2 n + 1) := by
        rw [show v2 n + 2 = (v2 n + 1) + 1 by omega, Nat.pow_succ]
        exact (by ac_rfl : 2 ^ (v2 n + 1) * 2 = 2 * 2 ^ (v2 n + 1))
      rw [hsplit] at hd
      exact Nat.dvd_of_mul_dvd_mul_left (by decide) hd
    exact (v2_spec n h).2 hcancel
  exact v2_eq_of_dvd_not_dvd (2 * n) (v2 n + 1) hne h1 h2

/-- Partir un numero par por la mitad baja su valoracion en uno. -/
theorem v2_half (n : Nat) (h2 : 2 ∣ n) (hn : n ≠ 0) :
    v2 (n / 2) = v2 n - 1 := by
  have hhalf0 : n / 2 ≠ 0 := by
    have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have := Nat.le_of_dvd hpos h2
    omega
  have hdec : 2 * (n / 2) = n := Nat.mul_div_cancel' h2
  have := v2_mul_two (n / 2) hhalf0
  rw [hdec] at this
  omega

/-! ## 4. La aritmetica de `p mod 8` -/

/-- Las clases `1, 3, 5, 7 mod 8` son impares. -/
theorem dos_dvd_sub_one_of_odd (p : Nat) (h : p % 2 = 1) : 2 ∣ p - 1 := by
  apply Nat.dvd_of_mod_eq_zero
  omega

/-- `p = 1 mod 8` deja `v2 (p+1) = 1`. -/
theorem v2_uno_menos (p : Nat) (h : p % 8 = 1) : v2 ((p + 1) / 2) = 0 := by
  have h2 : 2 ∣ p + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hn : p + 1 ≠ 0 := by omega
  have hv : v2 (p + 1) = 1 := by
    refine v2_eq_of_dvd_not_dvd (p + 1) 1 hn ?_ ?_
    · apply Nat.dvd_of_mod_eq_zero
      omega
    · intro hd
      have h0 : (p + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd hd
      omega
  rw [v2_half (p + 1) h2 hn, hv]

/-- `p = 5 mod 8` deja `v2 (p+1) = 1`. -/
theorem v2_cinco_menos (p : Nat) (h : p % 8 = 5) : v2 ((p + 1) / 2) = 0 := by
  have h2 : 2 ∣ p + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hn : p + 1 ≠ 0 := by omega
  have hv : v2 (p + 1) = 1 := by
    refine v2_eq_of_dvd_not_dvd (p + 1) 1 hn ?_ ?_
    · apply Nat.dvd_of_mod_eq_zero
      omega
    · intro hd
      have h0 : (p + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd hd
      omega
  rw [v2_half (p + 1) h2 hn, hv]

/-- `p = 3 mod 8` deja `v2 (p-1) = 1`. -/
theorem v2_tres_mas (p : Nat) (h : p % 8 = 3) : v2 ((p - 1) / 2) = 0 := by
  have h2 : 2 ∣ p - 1 := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hn : p - 1 ≠ 0 := by omega
  have hv : v2 (p - 1) = 1 := by
    refine v2_eq_of_dvd_not_dvd (p - 1) 1 hn ?_ ?_
    · apply Nat.dvd_of_mod_eq_zero
      omega
    · intro hd
      have h0 : (p - 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd hd
      omega
  rw [v2_half (p - 1) h2 hn, hv]

/-- `p = 7 mod 8` deja `v2 (p-1) = 1`. -/
theorem v2_siete_mas (p : Nat) (h : p % 8 = 7) : v2 ((p - 1) / 2) = 0 := by
  have h2 : 2 ∣ p - 1 := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hn : p - 1 ≠ 0 := by omega
  have hv : v2 (p - 1) = 1 := by
    refine v2_eq_of_dvd_not_dvd (p - 1) 1 hn ?_ ?_
    · apply Nat.dvd_of_mod_eq_zero
      omega
    · intro hd
      have h0 : (p - 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd hd
      omega
  rw [v2_half (p - 1) h2 hn, hv]

/-- `p = 3 mod 8` deja `v2 (p+1) = 2`. -/
theorem v2_tres_menos (p : Nat) (h : p % 8 = 3) : v2 ((p + 1) / 2) = 1 := by
  have h2 : 2 ∣ p + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hn : p + 1 ≠ 0 := by omega
  have hv : v2 (p + 1) = 2 := by
    refine v2_eq_of_dvd_not_dvd (p + 1) 2 hn ?_ ?_
    · apply Nat.dvd_of_mod_eq_zero
      omega
    · intro hd
      have h0 : (p + 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd hd
      omega
  rw [v2_half (p + 1) h2 hn, hv]

/-- `p = 5 mod 8` deja `v2 (p-1) = 2`. -/
theorem v2_cinco_mas (p : Nat) (h : p % 8 = 5) : v2 ((p - 1) / 2) = 1 := by
  have h2 : 2 ∣ p - 1 := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hn : p - 1 ≠ 0 := by omega
  have hv : v2 (p - 1) = 2 := by
    refine v2_eq_of_dvd_not_dvd (p - 1) 2 hn ?_ ?_
    · apply Nat.dvd_of_mod_eq_zero
      omega
    · intro hd
      have h0 : (p - 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd hd
      omega
  rw [v2_half (p - 1) h2 hn, hv]

/-- `p = 1 mod 8` deja `v2 (p-1) >= 3`, luego `v2 ((p-1)/2) >= 2`: la fila
libre `(1, +1)` empieza ya en el tercer escalon. -/
theorem v2_uno_mas (p : Nat) (h : p % 8 = 1) (hp2 : 2 ≤ p) :
    2 ≤ v2 ((p - 1) / 2) := by
  have h8 : 8 ∣ p - 1 := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hn : p - 1 ≠ 0 := by omega
  have hv : 3 ≤ v2 (p - 1) := by
    refine (v2_dvd_iff (p - 1) hn 3).mp ?_
    rw [show 2 ^ 3 = 8 from by decide]
    exact h8
  have h2 : 2 ∣ p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  rw [v2_half (p - 1) h2 hn]
  omega

/-- `p = 7 mod 8` deja `v2 (p+1) >= 3`, luego `v2 ((p+1)/2) >= 2`. -/
theorem v2_siete_menos (p : Nat) (h : p % 8 = 7) : 2 ≤ v2 ((p + 1) / 2) := by
  have h8 : 8 ∣ p + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hn : p + 1 ≠ 0 := by omega
  have hv : 3 ≤ v2 (p + 1) := (v2_dvd_iff (p + 1) hn 3).mp h8
  have h2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  rw [v2_half (p + 1) h2 hn]
  omega

/-! ## 5. La tabla de las ocho clases -/

/-- **Clase `(1, -1)`.**  Signo `+1` con `n = (p+1)/2` impar: `z | n`, luego
`v2 z = 0`. -/
theorem clase_uno_menos (p z : Nat) (hp : p % 8 = 1)
    (hz : z ∣ (p + 1) / 2) : v2 z = 0 := by
  have hn : (p + 1) / 2 ≠ 0 := by omega
  have h := v2_dvd_mono z ((p + 1) / 2) hn hz
  rw [v2_uno_menos p hp] at h
  omega

/-- **Clase `(5, -1)`.**  Signo `+1` con `n = (p+1)/2` impar. -/
theorem clase_cinco_menos (p z : Nat) (hp : p % 8 = 5)
    (hz : z ∣ (p + 1) / 2) : v2 z = 0 := by
  have hn : (p + 1) / 2 ≠ 0 := by omega
  have h := v2_dvd_mono z ((p + 1) / 2) hn hz
  rw [v2_cinco_menos p hp] at h
  omega

/-- **Clase `(3, +1)`.**  Signo `-1` con `n = (p-1)/2` impar: el desplazamiento
da `v2 z = 0 + 1 = 1`. -/
theorem clase_tres_mas (p z : Nat) (hp : p % 8 = 3)
    (h1 : z ∣ 2 * ((p - 1) / 2)) (h2 : ¬ z ∣ (p - 1) / 2) : v2 z = 1 := by
  have h := desplazamiento z ((p - 1) / 2) h1 h2
  rw [v2_tres_mas p hp] at h
  omega

/-- **Clase `(7, +1)`.**  Igual que `(3, +1)`. -/
theorem clase_siete_mas (p z : Nat) (hp : p % 8 = 7)
    (h1 : z ∣ 2 * ((p - 1) / 2)) (h2 : ¬ z ∣ (p - 1) / 2) : v2 z = 1 := by
  have h := desplazamiento z ((p - 1) / 2) h1 h2
  rw [v2_siete_mas p hp] at h
  omega

/-- **Clase `(3, -1)`.**  Signo `-1` con `n = (p+1)/2` de valoracion `1`: el
desplazamiento da `v2 z = 2`. -/
theorem clase_tres_menos (p z : Nat) (hp : p % 8 = 3)
    (h1 : z ∣ 2 * ((p + 1) / 2)) (h2 : ¬ z ∣ (p + 1) / 2) : v2 z = 2 := by
  have h := desplazamiento z ((p + 1) / 2) h1 h2
  rw [v2_tres_menos p hp] at h
  omega

/-- **Clase `(7, -1)`.**  Signo `-1` con `n = (p+1)/2`: la valoracion queda
exactamente a un escalon de la de `p+1`. -/
theorem clase_siete_menos (p z : Nat) (hp : p % 8 = 7)
    (h1 : z ∣ 2 * ((p + 1) / 2)) (h2 : ¬ z ∣ (p + 1) / 2) :
    v2 z = v2 (p + 1) := by
  have h := desplazamiento z ((p + 1) / 2) h1 h2
  have h2dvd : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hn : p + 1 ≠ 0 := by omega
  have hhalf : v2 ((p + 1) / 2) = v2 (p + 1) - 1 := v2_half (p + 1) h2dvd hn
  have hge : 1 ≤ v2 (p + 1) := by
    have h2le := v2_siete_menos p hp
    omega
  omega

/-- **Clase `(5, +1)`.**  Signo `+1` con `n = (p-1)/2` de valoracion `1`: `z`
divide a `n`, luego `v2 z <= 1`.  El valor exacto (`0` o `1`) es medicion. -/
theorem clase_cinco_mas (p z : Nat) (hp : p % 8 = 5)
    (hz : z ∣ (p - 1) / 2) : v2 z ≤ 1 := by
  have hn : (p - 1) / 2 ≠ 0 := by omega
  have h := v2_dvd_mono z ((p - 1) / 2) hn hz
  rw [v2_cinco_mas p hp] at h
  omega

/-- **Clase `(1, +1)`.**  Signo `+1` con `n = (p-1)/2`: solo se hereda la cota
`v2 z <= v2 ((p-1)/2)`, y `v2 ((p-1)/2) >= 2`.  La distribucion dentro de la
cota es medicion (cascada geometrica de H79b). -/
theorem clase_uno_mas (p z : Nat) (hp : p % 8 = 1) (hp2 : 2 ≤ p)
    (hz : z ∣ (p - 1) / 2) : v2 z ≤ v2 ((p - 1) / 2) := by
  have hn : (p - 1) / 2 ≠ 0 := by omega
  exact v2_dvd_mono z ((p - 1) / 2) hn hz

/-- La fila `(1, +1)` empieza en el escalon `2`: combinacion de la cota con la
aritmetica de `p = 1 mod 8`. -/
theorem clase_uno_mas_cota (p z : Nat) (hp : p % 8 = 1) (hp2 : 2 ≤ p)
    (hz : z ∣ (p - 1) / 2) : v2 z ≤ v2 ((p - 1) / 2) ∧ 2 ≤ v2 ((p - 1) / 2) :=
  ⟨clase_uno_mas p z hp hp2 hz, v2_uno_mas p hp hp2⟩

/-! ## 6. El carril del `5` -/

/-- **El carril del `5`.**  Del teorema de Lucas, que H78 usa como
`z p | p - 1` o `z p | p + 1`, se sigue que `5 | z` obliga a `p = +-1 mod 5`.
El kernel no puede decidir el signo; la medicion de H79b solo ve `+1`. -/
theorem cinco_dvd_de_z (z : Nat → Nat)
    (hdiv : ∀ p, Primo p → p ≠ 2 → z p ∣ p - 1 ∨ z p ∣ p + 1)
    (p : Nat) (hp : Primo p) (h2 : p ≠ 2) (h5 : 5 ∣ z p) :
    5 ∣ p - 1 ∨ 5 ∣ p + 1 := by
  rcases hdiv p hp h2 with h | h
  · exact Or.inl (Nat.dvd_trans h5 h)
  · exact Or.inr (Nat.dvd_trans h5 h)

/-- La version modular del carril del `5`: `5 | z` deja `p = +-1 mod 5`. -/
theorem cinco_dvd_de_z_mod (z : Nat → Nat)
    (hdiv : ∀ p, Primo p → p ≠ 2 → z p ∣ p - 1 ∨ z p ∣ p + 1)
    (p : Nat) (hp : Primo p) (h2 : p ≠ 2) (h5 : 5 ∣ z p) :
    p % 5 = 1 ∨ p % 5 = 4 := by
  have hp1 : 1 < p := hp.1
  rcases cinco_dvd_de_z z hdiv p hp h2 h5 with h | h
  · left
    have h0 : (p - 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd h
    omega
  · right
    have h0 : (p + 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd h
    omega

/-! ## 7. El periodo completo y el `2` -/

/-- **La paridad del rango proyectivo.**  `alfa z = z / gcd(z, 2)` es par syss
`4 | z`: dividir una sola vez por `2` quita el primer factor y deja ver si habia
un segundo. -/
theorem dos_dvd_alfa_iff (z : Nat) : 2 ∣ alfa z ↔ 4 ∣ z := by
  unfold alfa
  rcases Nat.mod_two_eq_zero_or_one z with hz | hz
  · -- `z` par: el `gcd` es `2` y `alfa z = z / 2`
    have hz2 : 2 ∣ z := Nat.dvd_of_mod_eq_zero hz
    have hg : Nat.gcd z 2 = 2 := Nat.gcd_eq_right hz2
    rw [hg]
    constructor
    · intro h
      obtain ⟨t, ht⟩ := h
      have hdec : z / 2 * 2 = z := Nat.div_mul_cancel hz2
      exact ⟨t, by rw [← hdec, ht]; ac_rfl⟩
    · intro h
      obtain ⟨t, ht⟩ := h
      refine ⟨t, ?_⟩
      have hdiv : z / 2 = 2 * t := by
        rw [ht, show 4 * t = 2 * (2 * t) by ac_rfl]
        exact Nat.mul_div_cancel_left (2 * t) (n := 2) (by decide)
      rw [hdiv]
  · -- `z` impar: el `gcd` es `1` y `alfa z = z`, impar
    have hn2 : ¬ 2 ∣ z := by
      intro hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    have hg : Nat.gcd z 2 = 1 := by
      have hdvd : Nat.gcd z 2 ∣ 2 := Nat.gcd_dvd_right z 2
      have hle : Nat.gcd z 2 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      have hpos : 0 < Nat.gcd z 2 :=
        Nat.pos_of_dvd_of_pos (m := Nat.gcd z 2) (n := 2)
          (Nat.gcd_dvd_right z 2) (by decide)
      rcases Nat.lt_or_ge (Nat.gcd z 2) 2 with hlt | hge
      · omega
      · exfalso
        have heq : Nat.gcd z 2 = 2 := by omega
        exact hn2 (heq ▸ Nat.gcd_dvd_left z 2)
    rw [hg, Nat.div_one]
    constructor
    · exact fun h => absurd h hn2
    · intro h
      exact absurd (Nat.dvd_trans (by decide : 2 ∣ 4) h) hn2

/-- **El `2` en el periodo.**  El periodo proyectivo es `lcm(p, alfa z)` con
`alfa z = z / gcd(z, 2)`.  Para `p` impar, su paridad es exactamente
`4 | z`: la condicion `v2 z >= 2` de H76. -/
theorem dos_dvd_periodo_iff (p z : Nat) (hp : p % 2 = 1) :
    2 ∣ periodo p (alfa z) ↔ 4 ∣ z := by
  constructor
  · intro h
    have h2 : 2 ∣ p * alfa z := Nat.dvd_trans h (periodo_dvd_mul p (alfa z))
    have hcop : Nat.Coprime 2 p := (coprime_dos_of_impar p hp).symm
    have ha : 2 ∣ alfa z := hcop.dvd_of_dvd_mul_left h2
    exact (dos_dvd_alfa_iff z).mp ha
  · intro h
    have ha : 2 ∣ alfa z := (dos_dvd_alfa_iff z).mpr h
    exact Nat.dvd_trans ha (Nat.dvd_lcm_right p (alfa z))

/-! ## 8. El carril del `5` cerrado: la unica clase es `1 mod 5` -/

/-- **Fila `2` de la tabla.**  Si `p = 2 mod 5`, entonces `p + 1 = 3 mod 5` y
`5` no divide a `p + 1`. -/
theorem cinco_no_dvd_de_dos (p : Nat) (h : p % 5 = 2) : ¬ 5 ∣ p + 1 := by
  intro hd
  have h0 : (p + 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
  omega

/-- **Fila `3` de la tabla.**  Si `p = 3 mod 5`, entonces `p + 1 = 4 mod 5`. -/
theorem cinco_no_dvd_de_tres (p : Nat) (h : p % 5 = 3) : ¬ 5 ∣ p + 1 := by
  intro hd
  have h0 : (p + 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
  omega

/-- **Fila `4` de la tabla.**  Si `p = 4 mod 5`, entonces `p - 1 = 3 mod 5`.
Es la fila que la version burda de Lucas (`z | p - 1` o `z | p + 1`) no
distingue: alli `5 | p + 1` es posible y el carril del `5` solo llega a
`p = +-1 mod 5`.  La reciprocidad cuadratica es justo lo que descarta `+1`
en esta fila. -/
theorem cinco_no_dvd_de_cuatro (p : Nat) (h : p % 5 = 4) : ¬ 5 ∣ p - 1 := by
  intro hd
  have h0 : (p - 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
  omega

/-- **El carril del `5`, cerrado.**  Se asume la forma refinada del teorema de
Lucas, que es la que produce la reciprocidad cuadratica para `5`:

  * en las clases `p = 1, 4 mod 5` el simbolo `(5/p) = (p/5)` vale `+1`, luego
    `z p | p - 1`;
  * en las clases `p = 2, 3 mod 5` vale `-1`, luego `z p | p + 1`.

La tabla de cuatro filas deja una sola compatible con `5 | z p`: la clase
`1 mod 5`.  Las filas `2`, `3`, `4` mueren por `cinco_no_dvd_de_*`; la fila
`0` muere por primalidad salvo `p = 5`, que hay que excluir a mano porque alli
`(5/5) = 0` y `z 5 = 5` si que es multiplo de `5` (ver
`cinco_dvd_z_excepcion`). -/
theorem cinco_dvd_z_imp_mod_cinco (z : Nat → Nat)
    (hL : ∀ p, Primo p → p ≠ 5 →
        (p % 5 = 1 ∨ p % 5 = 4 → z p ∣ p - 1) ∧
        (p % 5 = 2 ∨ p % 5 = 3 → z p ∣ p + 1))
    (p : Nat) (hp : Primo p) (h5 : p ≠ 5) (hz : 5 ∣ z p) :
    p % 5 = 1 := by
  obtain ⟨hA, hB⟩ := hL p hp h5
  have hlt : p % 5 < 5 := Nat.mod_lt _ (by decide)
  have hc : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
    omega
  rcases hc with h | h | h | h | h
  · -- fila `0`: solo `p = 5` es primo, y esta excluido
    have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.2.2 5 hd with h1 | h1
    · omega
    · exact absurd h1.symm h5
  · exact h
  · -- fila `2`: Lucas da `z | p + 1`, pero `p + 1 = 3 mod 5`
    exact absurd (Nat.dvd_trans hz (hB (Or.inl h))) (cinco_no_dvd_de_dos p h)
  · -- fila `3`: Lucas da `z | p + 1`, pero `p + 1 = 4 mod 5`
    exact absurd (Nat.dvd_trans hz (hB (Or.inr h))) (cinco_no_dvd_de_tres p h)
  · -- fila `4`: el signo es `+1`, Lucas da `z | p - 1`, pero `p - 1 = 3 mod 5`
    exact absurd (Nat.dvd_trans hz (hA (Or.inr h))) (cinco_no_dvd_de_cuatro p h)

/-- **La excepcion `p = 5` es real, no un descuido de la hipotesis.**  Con
`z 5 = 5` se tiene `5 | z 5` y sin embargo `5 % 5 = 0`, no `1`.  El unico
punto donde la identidad de Lucas y el simbolo de Legendre se separan es el
primo que ramifica en `Q(sqrt 5)`: alli `(5/5) = 0` y el desplazamiento no
aplica. -/
theorem cinco_dvd_z_excepcion (z : Nat → Nat) (h5 : z 5 = 5) :
    5 ∣ z 5 ∧ 5 % 5 = 0 := by
  constructor
  · rw [h5]
    exact Nat.dvd_refl 5
  · decide

/-- **El carril entero, en una linea.**  Bajo Lucas refinado, para todo primo
`p != 5` con `5 | z p` se tiene `p % 5 = 1`; la clase `4 mod 5` que la version
burda dejaba abierta queda descartada.  Con esto el esqueleto `(2, 5)` del
grafo de colisiones esta cerrado: el `2` por las ocho clases de H79a y el `5`
por esta unica clase. -/
theorem carril_cinco_cerrado (z : Nat → Nat)
    (hL : ∀ p, Primo p → p ≠ 5 →
        (p % 5 = 1 ∨ p % 5 = 4 → z p ∣ p - 1) ∧
        (p % 5 = 2 ∨ p % 5 = 3 → z p ∣ p + 1))
    (p : Nat) (hp : Primo p) (h5 : p ≠ 5) (hz : 5 ∣ z p) :
    p % 5 = 1 ∧ ¬ (p % 5 = 4) :=
  ⟨cinco_dvd_z_imp_mod_cinco z hL p hp h5 hz, by
    intro h4
    have := cinco_dvd_z_imp_mod_cinco z hL p hp h5 hz
    omega⟩

/-- **Lo que el carril NO dice.**  El converso `p = 1 mod 5 -> 5 | z p` no se
sigue de Lucas: `z` puede ser un divisor propio de `p - 1` sin el factor `5`.
El kernel no puede afirmarlo, y la medicion de H80 lo refuta (hay primos
`p = 1 mod 5` con `5` no divide a `z p`).  Lo que si dice la tabla es la
direccion util para el grafo: ningun conector `5` aparece fuera de `1 mod 5`. -/
theorem carril_cinco_direccion (z : Nat → Nat)
    (hL : ∀ p, Primo p → p ≠ 5 →
        (p % 5 = 1 ∨ p % 5 = 4 → z p ∣ p - 1) ∧
        (p % 5 = 2 ∨ p % 5 = 3 → z p ∣ p + 1))
    (p : Nat) (hp : Primo p) (h5 : p ≠ 5) (h4 : p % 5 = 4) :
    ¬ 5 ∣ z p := by
  intro hz
  have h1 := cinco_dvd_z_imp_mod_cinco z hL p hp h5 hz
  omega

/-- **Version en una sola condicion de la tabla.**  Las cuatro filas se pueden
empaquetar como: si `5 | z p` y `z p | p - s` con `s` el signo de Lucas
(`s = 1` en `1, 4 mod 5`, `s = -1` en `2, 3 mod 5`), entonces `p = 1 mod 5`.
Aqui `s` entra como una funcion `Nat -> Nat` con las dos alternativas
explicitas, que es exactamente el contenido de la reciprocidad para `5`. -/
theorem cinco_dvd_z_signo (z : Nat → Nat)
    (hL : ∀ p, Primo p → p ≠ 5 →
        z p ∣ (if p % 5 = 1 ∨ p % 5 = 4 then p - 1 else p + 1))
    (p : Nat) (hp : Primo p) (h5 : p ≠ 5) (hz : 5 ∣ z p) :
    p % 5 = 1 := by
  have hlt : p % 5 < 5 := Nat.mod_lt _ (by decide)
  have hc : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
    omega
  have hdiv := hL p hp h5
  rcases hc with h | h | h | h | h
  · have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.2.2 5 hd with h1 | h1
    · omega
    · exact absurd h1.symm h5
  · exact h
  · simp only [h] at hdiv
    exact absurd (Nat.dvd_trans hz hdiv) (cinco_no_dvd_de_dos p h)
  · simp only [h] at hdiv
    exact absurd (Nat.dvd_trans hz hdiv) (cinco_no_dvd_de_tres p h)
  · simp only [h] at hdiv
    exact absurd (Nat.dvd_trans hz hdiv) (cinco_no_dvd_de_cuatro p h)

/-- **El carril del `2` es la fila impar.**  Un primo distinto de `2` no es
par: `p % 2 = 1`.  Junto con las cuatro filas del `5` forma el esqueleto
`(2, 5)`. -/
theorem carril_dos_impar (p : Nat) (hp : Primo p) (h2 : p ≠ 2) : p % 2 = 1 := by
  have hlt : p % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases (by omega : p % 2 = 0 ∨ p % 2 = 1) with h | h
  · exfalso
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.2.2 2 hd with h1 | h1
    · omega
    · exact h2 h1.symm
  · exact h

/-- **El carril del `5` no tiene fila nula.**  Un primo distinto de `5` no es
multiplo de `5`.  Es la fila `0` de la tabla, eliminada por primalidad en vez
de por congruencia. -/
theorem carril_cinco_no_nulo (p : Nat) (hp : Primo p) (h5 : p ≠ 5) :
    p % 5 ≠ 0 := by
  intro h
  have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
  rcases hp.2.2 5 hd with h1 | h1
  · omega
  · exact h5 h1.symm

/-- **El esqueleto `(2, 5)`.**  Todo primo fuera de `{2, 5}` cae en `4 · 4 = 16`
clases: `p` impar (cuatro residuos `mod 8`) por `p` no multiplo de `5` (cuatro
residuos `mod 5`).  Que cada una de las `16 = phi(40)` clases reciba densidad
`1/16` es Chebotarev en `Q(zeta 40)`; aqui solo se sella el esqueleto
aritmetico, no la equidistribucion. -/
theorem esqueleto_dos_cinco (p : Nat) (hp : Primo p) (h2 : p ≠ 2)
    (h5 : p ≠ 5) :
    p % 2 = 1 ∧ (p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4) := by
  have h2' := carril_dos_impar p hp h2
  have h5' := carril_cinco_no_nulo p hp h5
  have hlt : p % 5 < 5 := Nat.mod_lt _ (by decide)
  exact ⟨h2', by omega⟩

end ClasesDosAdicasH79
