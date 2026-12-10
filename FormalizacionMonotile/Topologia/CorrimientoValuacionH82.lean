import FormalizacionMonotile.Topologia.UniversalidadH81

/-!
  H82a: el corrimiento de la valoracion es el de la potencia.

  H81 midio que al pasar de `u` a `u^3` la valoracion 3-adica del periodo baja
  exactamente una unidad, y que la 5-adica no se mueve, y lo dejo dicho sin
  teorema: el mecanismo estaba en `orden_potencia` (`a / gcd a m`), pero no
  habia una sola linea del kernel que dijera *cuanto* baja.  Este modulo lo
  cierra: la valoracion `q`-adica del periodo de `u^m` es la de `a` menos la de
  `m`, truncada en `0`.

      vq q (a / gcd a m) = vq q a - vq q m        (q primo)

  Es exactamente la lectura que H81 adelanto en prosa —«el corrimiento es de la
  potencia»— ahora como teorema, y no menciona a Fibonacci, ni a `sqrt 5`, ni a
  la ventana dorada: solo la valoracion de un cociente por el `gcd`.

  ## 1. La valoracion del `gcd`

  `q^k` divide al `gcd` syss divide a los dos factores (no hace falta
  primalidad: es `Nat.dvd_gcd`).  De ahi, preguntando a `vq_dvd_iff`, la
  valoracion del `gcd` es el minimo de las valoraciones.  Es el unico ingrediente
  que H81 no tenia.

  ## 2. El corrimiento

  `a = (a / g) * g` con `g = gcd a m`, y `vq` es aditiva en productos primos
  (`vq_mul_primo`).  Entonces `vq a = vq (a / g) + vq g`, y con la seccion 1 se
  despeja el corrimiento.  Nada mas: la prueba es una cancelacion.

  ## 3. El exponente primo

  Para `m = l` primo, `gcd a l` solo puede ser `1` o `l`, asi que el periodo de
  `u^l` es `a` si `l` no divide a `a` y `a / l` si divide.  H80/H81 lo tenian
  para `l = 3` (`orden_cubo_libre`, `orden_cubo_partido`); aqui vale para
  cualquier primo, que es el barrido `{2, 3, 5, 7, 11, 13}` que se mide.  Con la
  seccion 2 se sigue el caso afinado: si `l` divide a `a` el corrimiento es
  exactamente `1`, y si no lo divide es `0`.

  ## 4. La cascada

  Dos escalones componen: el periodo de `(u^m1)^m2` es
  `(a / gcd a m1) / gcd (a / gcd a m1) m2`, y su valoracion baja por
  `vq m1 + vq m2`.  Es la «cascada del 2» de H79 y la torre de exponentes de
  H81 vistas como una sola resta, con la suma telescopada.

  ## Lo que NO se demuestra aqui

  La existencia del orden en `F_p[sqrt 5]` (entra como hipotesis `hOrd`), que
  `u^m` sea el elemento de la otra recurrencia, la identidad maestra de la
  ventana dorada y la ley de distribucion de `vq q (z p)`: eso es medicion
  (`scripts/universalidad_h81.py`), no teorema.  Aqui solo se demuestra la
  aritmetica que convierte el exponente en el corrimiento.
-/

set_option maxHeartbeats 800000

namespace CorrimientoValuacionH82

open AnatomiaColisionesH76
open UniversalidadH81

/-! ## 1. La valoracion del `gcd` -/

/-- **`q^k` divide al `gcd` syss divide a los dos.**  No usa primalidad: solo
que el `gcd` es el mayor divisor comun. -/
theorem pot_dvd_gcd_iff (q k a m : Nat) :
    q ^ k ∣ Nat.gcd a m ↔ q ^ k ∣ a ∧ q ^ k ∣ m := by
  constructor
  · intro h
    exact ⟨Nat.dvd_trans h (Nat.gcd_dvd_left a m),
      Nat.dvd_trans h (Nat.gcd_dvd_right a m)⟩
  · intro h
    exact Nat.dvd_gcd h.1 h.2

/-- **La valoracion del `gcd` es el minimo.**  Para `q` primo y los dos factores
no nulos, `vq q (gcd a m) = min (vq q a) (vq q m)`.  Se prueba preguntando a
`vq_dvd_iff` en los dos sentidos: cada `q` del `gcd` esta en los dos factores
(cota superior) y el minimo divide a los dos, luego al `gcd` (cota inferior). -/
theorem vq_gcd (q a m : Nat) (hq : Primo q) (ha : a ≠ 0) (hm : m ≠ 0) :
    vq q (Nat.gcd a m) = Nat.min (vq q a) (vq q m) := by
  have hq2 : 2 ≤ q := by have := primo_uno_lt q hq; omega
  have hga : Nat.gcd a m ∣ a := Nat.gcd_dvd_left a m
  have hgm : Nat.gcd a m ∣ m := Nat.gcd_dvd_right a m
  have hpos : 0 < a := Nat.pos_of_ne_zero ha
  have hg0 : Nat.gcd a m ≠ 0 := by
    intro h0
    have hza : 0 ∣ a := h0 ▸ hga
    rcases hza with ⟨c, hc⟩
    rw [Nat.zero_mul] at hc
    exact ha hc
  refine Nat.le_antisymm ?_ ?_
  · refine Nat.le_min.mpr ⟨?_, ?_⟩
    · have hd : q ^ vq q (Nat.gcd a m) ∣ a :=
        Nat.dvd_trans (vq_spec q (Nat.gcd a m) hq2 hg0).1 hga
      exact (vq_dvd_iff q a (vq q (Nat.gcd a m)) hq2 ha).mp hd
    · have hd : q ^ vq q (Nat.gcd a m) ∣ m :=
        Nat.dvd_trans (vq_spec q (Nat.gcd a m) hq2 hg0).1 hgm
      exact (vq_dvd_iff q m (vq q (Nat.gcd a m)) hq2 hm).mp hd
  · have h1 : q ^ Nat.min (vq q a) (vq q m) ∣ a :=
      Nat.dvd_trans (Nat.pow_dvd_pow q (Nat.min_le_left (vq q a) (vq q m)))
        (vq_spec q a hq2 ha).1
    have h2 : q ^ Nat.min (vq q a) (vq q m) ∣ m :=
      Nat.dvd_trans (Nat.pow_dvd_pow q (Nat.min_le_right (vq q a) (vq q m)))
        (vq_spec q m hq2 hm).1
    exact (vq_dvd_iff q (Nat.gcd a m) (Nat.min (vq q a) (vq q m)) hq2 hg0).mp
      (Nat.dvd_gcd h1 h2)

/-- **Una valoracion nula no divide.**  Si `q` no divide a `n` no nulo, la
valoracion es `0`: es la vuelta de `vq_dvd_iff` en `j = 1`. -/
theorem vq_cero_of_no_dvd (q n : Nat) (hq2 : 2 ≤ q) (hn : n ≠ 0)
    (h : ¬ q ∣ n) : vq q n = 0 := by
  have h1 : ¬ (q ^ 1 ∣ n) := by rw [Nat.pow_one]; exact h
  have h2 : ¬ (1 ≤ vq q n) :=
    fun hle => h1 ((vq_dvd_iff q n 1 hq2 hn).mpr hle)
  omega

/-- **La valoracion de un primo es `1`.**  `q` divide a `q` y `q^2` no: entre
`1` y `1` no queda sitio. -/
theorem vq_self (q : Nat) (hq : Primo q) : vq q q = 1 := by
  have hq2 : 2 ≤ q := by have := primo_uno_lt q hq; omega
  have hq0 : q ≠ 0 := by omega
  have hge : 1 ≤ vq q q :=
    (vq_dvd_iff q q 1 hq2 hq0).mp (by simp)
  have hlt : ¬ (2 ≤ vq q q) := by
    intro h2
    have hd : q ^ 2 ∣ q := (vq_dvd_iff q q 2 hq2 hq0).mpr h2
    have hle : q ^ 2 ≤ q := Nat.le_of_dvd (by omega) hd
    rw [Nat.pow_two] at hle
    have h2q : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq2
    omega
  omega

/-! ## 2. El corrimiento de la valoracion -/

/-- **Despeje del cociente.**  `vq q (a / gcd a m) + vq q (gcd a m) = vq q a`:
la valoracion de `a` se reparte entre el cociente y el `gcd`. -/
theorem vq_div_gcd_add (q a m : Nat) (hq : Primo q) (ha : a ≠ 0) :
    vq q (a / Nat.gcd a m) + vq q (Nat.gcd a m) = vq q a := by
  have hga : Nat.gcd a m ∣ a := Nat.gcd_dvd_left a m
  have hpos : 0 < a := Nat.pos_of_ne_zero ha
  have hg0 : Nat.gcd a m ≠ 0 :=
    Nat.ne_of_gt (Nat.gcd_pos_of_pos_left m hpos)
  have hsplit : Nat.gcd a m * (a / Nat.gcd a m) = a := Nat.mul_div_cancel' hga
  have hquo0 : a / Nat.gcd a m ≠ 0 := by
    intro h0
    rw [h0, Nat.mul_zero] at hsplit
    exact ha hsplit.symm
  have hmul : vq q (a / Nat.gcd a m) + vq q (Nat.gcd a m) =
      vq q ((a / Nat.gcd a m) * Nat.gcd a m) :=
    (vq_mul_primo q (a / Nat.gcd a m) (Nat.gcd a m) hq hquo0 hg0).symm
  have hcomm : (a / Nat.gcd a m) * Nat.gcd a m = a := by
    rw [Nat.mul_comm]
    exact hsplit
  calc vq q (a / Nat.gcd a m) + vq q (Nat.gcd a m)
      = vq q ((a / Nat.gcd a m) * Nat.gcd a m) := hmul
    _ = vq q a := by rw [hcomm]

/-- **El corrimiento es el de la potencia.**  Para `q` primo y `a`, `m` no
nulos, la valoracion `q`-adica del periodo de `u^m` es la de `a` menos la de `m`
(resta truncada en `0`, que es lo que hace que la 5-adica «no se mueva» cuando
`m = 3`). -/
theorem corrimiento (q a m : Nat) (hq : Primo q) (ha : a ≠ 0) (hm : m ≠ 0) :
    vq q (a / Nat.gcd a m) = vq q a - vq q m := by
  have h := vq_div_gcd_add q a m hq ha
  have hγ : vq q (Nat.gcd a m) = Nat.min (vq q a) (vq q m) :=
    vq_gcd q a m hq ha hm
  have hle1 : vq q (Nat.gcd a m) ≤ vq q a := hγ ▸ Nat.min_le_left _ _
  have hle2 : vq q (Nat.gcd a m) ≤ vq q m := hγ ▸ Nat.min_le_right _ _
  by_cases hle : vq q m ≤ vq q a
  · have hge : vq q m ≤ vq q (Nat.gcd a m) := by
      have h1 : vq q m ≤ Nat.min (vq q a) (vq q m) :=
        Nat.le_min.mpr ⟨hle, Nat.le_refl (vq q m)⟩
      rwa [← hγ] at h1
    omega
  · have hge : vq q a ≤ vq q (Nat.gcd a m) := by
      have h1 : vq q a ≤ Nat.min (vq q a) (vq q m) :=
        Nat.le_min.mpr ⟨Nat.le_refl (vq q a), by omega⟩
      rwa [← hγ] at h1
    omega

/-- **La forma con el minimo**, gemela de `corrimiento`: el corrimiento es lo
que la potencia aporta por encima de lo que ya tenia el periodo. -/
theorem corrimiento_min (q a m : Nat) (hq : Primo q) (ha : a ≠ 0) (hm : m ≠ 0) :
    vq q (a / Nat.gcd a m) + Nat.min (vq q a) (vq q m) = vq q a := by
  rw [← vq_gcd q a m hq ha hm]
  exact vq_div_gcd_add q a m hq ha

/-! ## 3. El exponente primo -/

/-- **El `gcd` con un primo.**  Solo hay dos divisores: `1` y `q`. -/
theorem gcd_primo (a q : Nat) (hq : Primo q) :
    Nat.gcd a q = if q ∣ a then q else 1 := by
  have hd : Nat.gcd a q ∣ q := Nat.gcd_dvd_right a q
  by_cases h : q ∣ a
  · rw [ite_eq_left h]
    exact Nat.gcd_eq_right h
  · rw [ite_eq_right h]
    rcases primo_dvd_self q (Nat.gcd a q) hq hd with h1 | h1
    · exact h1
    · exfalso
      exact h (h1 ▸ Nat.gcd_dvd_left a q)

/-- **El periodo de `u^q` para `q` primo.**  Es `a` si `q` no divide al periodo
y `a / q` si divide.  Generaliza `orden_cubo_libre` y `orden_cubo_partido` de
H81, que eran el caso `q = 3`, a todo el barrido de primos que se mide. -/
theorem orden_potencia_primo (u p a q x : Nat) (ha : 0 < a) (hq : Primo q)
    (hOrd : ∀ y, p ∣ u ^ y - 1 ↔ a ∣ y) :
    p ∣ (u ^ q) ^ x - 1 ↔ (if q ∣ a then a / q else a) ∣ x := by
  rw [orden_potencia u p a q x ha hOrd, gcd_primo a q hq]
  by_cases h : q ∣ a
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, Nat.div_one, ite_eq_right h]

/-- **El corrimiento en el propio primo.**  Si el exponente es `q`, el
corrimiento es `1` cuando `q` divide al periodo y `0` cuando no: los dos casos que
H81 midio para `3` y `5`, con la misma formula. -/
theorem corrimiento_self (q a : Nat) (hq : Primo q) (ha : a ≠ 0) :
    vq q (a / Nat.gcd a q) = vq q a - (if q ∣ a then 1 else 0) := by
  have hq1 : 1 < q := primo_uno_lt q hq
  rw [corrimiento q a q hq ha (by omega), vq_self q hq]
  by_cases h : q ∣ a
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, vq_cero_of_no_dvd q a (by omega) ha h]

/-! ## 4. La cascada de dos escalones -/

/-- **Componer dos exponentes.**  El periodo de `(u^m1)^m2` es el de `u^m1`
partido por su propio `gcd` con `m2`.  Dos aplicaciones de `dvd_mul_gcd_iff`:
`a | m1 (m2 x)` syss `a/g1 | m2 x` syss `(a/g1)/g2 | x`. -/
theorem orden_potencia_mul (u p a m1 m2 x : Nat) (ha : 0 < a)
    (hOrd : ∀ y, p ∣ u ^ y - 1 ↔ a ∣ y) :
    p ∣ (u ^ (m1 * m2)) ^ x - 1 ↔
      (a / Nat.gcd a m1 / Nat.gcd (a / Nat.gcd a m1) m2) ∣ x := by
  rw [← Nat.pow_mul, hOrd (m1 * m2 * x), Nat.mul_assoc]
  have hga : Nat.gcd a m1 ∣ a := Nat.gcd_dvd_left a m1
  have hpos : 0 < a / Nat.gcd a m1 :=
    Nat.div_pos (Nat.le_of_dvd ha hga) (Nat.gcd_pos_of_pos_left m1 ha)
  exact (dvd_mul_gcd_iff a m1 (m2 * x) ha).trans
    (dvd_mul_gcd_iff (a / Nat.gcd a m1) m2 x hpos)

/-- **La cascada telescopa.**  Los dos escalones suman su corrimiento: la
valoracion baja por `vq m1 + vq m2`, que es la «cascada del 2» de H79 leida como
una sola resta. -/
theorem corrimiento_mul (q a m1 m2 : Nat) (hq : Primo q) (ha : a ≠ 0)
    (hm1 : m1 ≠ 0) (hm2 : m2 ≠ 0) :
    vq q (a / Nat.gcd a m1 / Nat.gcd (a / Nat.gcd a m1) m2) =
      vq q a - (vq q m1 + vq q m2) := by
  have hga : Nat.gcd a m1 ∣ a := Nat.gcd_dvd_left a m1
  have hpos : 0 < a := Nat.pos_of_ne_zero ha
  have hsplit : Nat.gcd a m1 * (a / Nat.gcd a m1) = a := Nat.mul_div_cancel' hga
  have hquo0 : a / Nat.gcd a m1 ≠ 0 := by
    intro h0
    rw [h0, Nat.mul_zero] at hsplit
    exact ha hsplit.symm
  rw [corrimiento q (a / Nat.gcd a m1) m2 hq hquo0 hm2,
    corrimiento q a m1 hq ha hm1, Nat.sub_sub]

end CorrimientoValuacionH82
