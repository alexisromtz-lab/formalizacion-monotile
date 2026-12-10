import FormalizacionMonotile.Topologia.ClasesDosAdicasH79

/-!
  H81a: la valoracion `q`-adica y el orden de una potencia.

  H80 midio la ley `l+1` para el rango de aparicion de Fibonacci.  H81 la
  contrasta con otras recurrencias y aparece un desplazamiento: en la familia
  `(4, -1)` el elemento es `u^3` y la valoracion 3-adica del periodo baja
  exactamente una unidad, mientras la 5-adica no se mueve.  Este modulo
  formaliza el mecanismo, que no menciona a Fibonacci ni a `sqrt 5`:

  1. la valoracion `vq q n` (el exponente de `q` en `n`), con su caracterizacion
     por divisibilidad y su comportamiento en productos y potencias;
  2. el orden de `u^m`: si `a` es el orden de `u`, el de `u^m` es
     `a / gcd a m`.  Es el unico lugar donde entra el grupo.

  De ahi: multiplicar el exponente por `m` solo puede bajar las valoraciones de
  los primos que dividen a `m`.  Para `m = 3` se formaliza el caso concreto: el
  periodo de `u^3` es `a` si `3` no divide a `a`, y `a / 3` si divide.

  ## Lo que NO se demuestra aqui

  La existencia del orden en `F_p[sqrt 5]`, la identidad maestra de la ventana
  dorada y la ley de distribucion de `vq q (z p)` (que es medicion, no
  teorema).  El orden entra como hipotesis `hOrd`; que `u^m` sea el elemento de
  la otra recurrencia tambien es medicion.
-/

set_option maxHeartbeats 800000

namespace UniversalidadH81

open AnatomiaColisionesH76

/-! ## 1. Existencia de la descomposicion `q`-adica -/

/-- **Descomposicion `q`-adica.**  Para `q >= 2`, todo entero no nulo se
escribe `q^k * o` con `q` no dividiendo a `o`.  Induccion fuerte sobre `n`: si
`q` divide, se parte por `q` y se sube un escalon; si no, el exponente es `0`.
Generaliza `existe_descomposicion` de H79, que era `q = 2`. -/
theorem existe_vq (q : Nat) (hq : 2 ≤ q) :
    ∀ n : Nat, n ≠ 0 → ∃ k o, n = q ^ k * o ∧ ¬ q ∣ o := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hd : q ∣ n
    · have hq1 : 1 < q := by omega
      have hn1 : 1 < n := by
        rcases hd with ⟨c, hc⟩
        have hc0 : c ≠ 0 := by
          intro hc0
          rw [hc0, Nat.mul_zero] at hc
          omega
        have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc0
        have hmul : 2 * 1 ≤ q * c := Nat.mul_le_mul hq hc1
        omega
      have hlt : n / q < n := Nat.div_lt_self (by omega) hq1
      have hnq : n / q ≠ 0 := by
        intro h
        have hcancel : n = q * (n / q) := (Nat.mul_div_cancel' hd).symm
        rw [h, Nat.mul_zero] at hcancel
        exact hn hcancel
      obtain ⟨k, o, hko, ho⟩ := ih (n / q) hlt hnq
      refine ⟨k + 1, o, ?_, ho⟩
      calc n = q * (n / q) := (Nat.mul_div_cancel' hd).symm
        _ = q * (q ^ k * o) := by rw [hko]
        _ = q ^ (k + 1) * o := by rw [Nat.pow_succ]; ac_rfl
    · exact ⟨0, n, by rw [Nat.pow_zero, Nat.one_mul], hd⟩

/-- **La valoracion `q`-adica.**  El exponente de `q` en `n`, y `0` en `n = 0`
o cuando `q < 2` (los unicos casos en que la descomposicion no existe). -/
noncomputable def vq (q n : Nat) : Nat :=
  if hq : 2 ≤ q then
    if h : n = 0 then 0 else Classical.choose (existe_vq q hq n h)
  else 0

/-- La descomposicion que define `vq`: `n = q^(vq q n) * o` con `q` no
dividiendo a `o`. -/
theorem vq_descomp (q n : Nat) (hq : 2 ≤ q) (hn : n ≠ 0) :
    ∃ o, n = q ^ vq q n * o ∧ ¬ q ∣ o := by
  have hcho : vq q n = Classical.choose (existe_vq q hq n hn) := by
    unfold vq
    rw [dite_eq_left hq, dite_eq_right hn]
  rw [hcho]
  exact Classical.choose_spec (existe_vq q hq n hn)

/-- **Las dos propiedades de la descomposicion** para un exponente dado:
`q^k` divide y `q^(k+1)` no.  Se separa de `vq` para no reescribir dentro de la
propia definicion, igual que `spec_de_descomp` en H79. -/
theorem spec_vq (q n k o : Nat) (hq : 2 ≤ q) (hn : n = q ^ k * o)
    (ho : ¬ q ∣ o) : q ^ k ∣ n ∧ ¬ q ^ (k + 1) ∣ n := by
  have hq0 : 0 < q := by omega
  constructor
  · rw [hn]
    exact Nat.dvd_mul_right (q ^ k) o
  · intro hd
    rw [hn, Nat.pow_succ] at hd
    have hpos : 0 < q ^ k := Nat.pow_pos hq0
    exact ho ((Nat.mul_dvd_mul_iff_left hpos).mp hd)

/-- **La especificacion de `vq`.** -/
theorem vq_spec (q n : Nat) (hq : 2 ≤ q) (hn : n ≠ 0) :
    q ^ vq q n ∣ n ∧ ¬ q ^ (vq q n + 1) ∣ n := by
  obtain ⟨o, hno, ho⟩ := vq_descomp q n hq hn
  exact spec_vq q n (vq q n) o hq hno ho

/-- **Caracterizacion por divisibilidad.**  Para `n` no nulo, `q^j` divide a
`n` syss `j` no supera su valoracion.  Es la forma en que se usa `vq` en todo lo
que sigue: nunca se calcula, se compara. -/
theorem vq_dvd_iff (q n j : Nat) (hq : 2 ≤ q) (hn : n ≠ 0) :
    q ^ j ∣ n ↔ j ≤ vq q n := by
  constructor
  · intro hd
    refine Nat.le_of_not_lt (fun hlt : vq q n < j => ?_)
    have h1 : q ^ (vq q n + 1) ∣ n :=
      Nat.dvd_trans (Nat.pow_dvd_pow q (by omega)) hd
    exact (vq_spec q n hq hn).2 h1
  · intro hle
    exact Nat.dvd_trans (Nat.pow_dvd_pow q hle) (vq_spec q n hq hn).1

/-! ## 2. Productos y potencias -/

/-- **Sacar un factor `q^k`.**  `vq q (q^k * o) = k + vq q o`.  Es la regla que
dice que un escalon en `q` es un sumando en la valoracion. -/
theorem vq_mul_pot (q k o : Nat) (hq : 2 ≤ q) (ho : o ≠ 0) :
    vq q (q ^ k * o) = k + vq q o := by
  have hq0 : 0 < q := by omega
  have hn0 : q ^ k * o ≠ 0 :=
    Nat.mul_ne_zero (Nat.ne_of_gt (Nat.pow_pos hq0)) ho
  refine Nat.le_antisymm ?_ ?_
  · -- cota superior: se cancela el factor `q^k` de la especificacion
    have hd : q ^ vq q (q ^ k * o) ∣ q ^ k * o :=
      (vq_spec q (q ^ k * o) hq hn0).1
    by_cases hle : vq q (q ^ k * o) ≤ k
    · omega
    · have hk : k ≤ vq q (q ^ k * o) := by omega
      have hsplit : q ^ k * q ^ (vq q (q ^ k * o) - k) ∣ q ^ k * o := by
        rw [← Nat.pow_add, show k + (vq q (q ^ k * o) - k) =
          vq q (q ^ k * o) by omega]
        exact hd
      have hc : q ^ (vq q (q ^ k * o) - k) ∣ o :=
        (Nat.mul_dvd_mul_iff_left (Nat.pow_pos hq0)).mp hsplit
      have := (vq_dvd_iff q o (vq q (q ^ k * o) - k) hq ho).mp hc
      omega
  · -- cota inferior: `q^(k + vq o)` divide
    have hd : q ^ (k + vq q o) ∣ q ^ k * o := by
      rw [Nat.pow_add]
      exact Nat.mul_dvd_mul_left (q ^ k) (vq_spec q o hq ho).1
    exact (vq_dvd_iff q (q ^ k * o) (k + vq q o) hq hn0).mp hd

/-- **Multiplicatividad** para `q` primo: la valoracion de un producto es la
suma.  Se apoya en Euclides (`Primo`), que es lo unico que separa a un primo de
un compuesto: con `q = 4` la regla es falsa (`vq 4 (2*2) = 1` pero
`vq 4 2 + vq 4 2 = 0`). -/
theorem vq_mul_primo (q a b : Nat) (hq : Primo q) (ha : a ≠ 0) (hb : b ≠ 0) :
    vq q (a * b) = vq q a + vq q b := by
  have hq2 : 2 ≤ q := by have := primo_uno_lt q hq; omega
  obtain ⟨a', haa, hpa⟩ := vq_descomp q a hq2 ha
  obtain ⟨b', hbb, hpb⟩ := vq_descomp q b hq2 hb
  have ha'0 : a' ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at haa
    exact ha haa
  have hb'0 : b' ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at hbb
    exact hb hbb
  have hnab : a * b = q ^ (vq q a + vq q b) * (a' * b') := by
    conv =>
      lhs
      rw [haa, hbb]
    rw [Nat.pow_add]
    ac_rfl
  have hpab : ¬ q ∣ a' * b' := by
    intro hd
    rcases primo_dvd_mul q a' b' hq hd with h | h
    · exact hpa h
    · exact hpb h
  have hab0 : a' * b' ≠ 0 := Nat.mul_ne_zero ha'0 hb'0
  have hcero : vq q (a' * b') = 0 := by
    have h1 : ¬ (q ^ 1 ∣ a' * b') := by simpa using hpab
    have h2 : ¬ (1 ≤ vq q (a' * b')) :=
      fun hle => h1 ((vq_dvd_iff q (a' * b') 1 hq2 hab0).mpr hle)
    omega
  rw [hnab, vq_mul_pot q (vq q a + vq q b) (a' * b') hq2 hab0, hcero,
    Nat.add_zero]

/-- **Potencias.**  Para `q` primo, `vq q (u^m) = m * vq q u`: multiplicar el
exponente multiplica la valoracion. -/
theorem vq_pow_primo (q u m : Nat) (hq : Primo q) (hu : u ≠ 0) :
    vq q (u ^ m) = m * vq q u := by
  induction m with
  | zero =>
    rw [Nat.pow_zero, Nat.zero_mul]
    have hq2 : 2 ≤ q := by have := primo_uno_lt q hq; omega
    have h1 : ¬ (q ^ 1 ∣ (1 : Nat)) := by
      intro hd
      have hle : q ^ 1 ≤ 1 := Nat.le_of_dvd (by decide) hd
      have h2 : 2 ≤ q ^ 1 := by simpa using hq2
      omega
    have h2 : ¬ (1 ≤ vq q 1) :=
      fun hle => h1 ((vq_dvd_iff q 1 1 hq2 (by decide)).mpr hle)
    omega
  | succ m ih =>
    have hq2 : 2 ≤ q := by have := primo_uno_lt q hq; omega
    have hum : u ^ m ≠ 0 :=
      Nat.ne_of_gt (Nat.pow_pos (Nat.pos_of_ne_zero hu))
    rw [Nat.pow_succ, vq_mul_primo q (u ^ m) u hq hum hu, ih,
      Nat.succ_mul]

/-! ## 3. El orden de una potencia -/

/-- **Cancelar el `gcd` en una divisibilidad.**  `a | m * x` syss
`a / gcd a m | x` para `a > 0`.  Es el paso aritmetico del teorema del orden:
la parte de `a` que ya aporta `m` no hay que volver a exigirla. -/
theorem dvd_mul_gcd_iff (a m x : Nat) (ha : 0 < a) :
    a ∣ m * x ↔ a / Nat.gcd a m ∣ x := by
  have hga : Nat.gcd a m ∣ a := Nat.gcd_dvd_left a m
  have hgm : Nat.gcd a m ∣ m := Nat.gcd_dvd_right a m
  have hg0 : 0 < Nat.gcd a m := Nat.gcd_pos_of_pos_left m ha
  have hcop : Nat.Coprime (a / Nat.gcd a m) (m / Nat.gcd a m) :=
    Nat.coprime_div_gcd_div_gcd hg0
  have hae : Nat.gcd a m * (a / Nat.gcd a m) = a :=
    Nat.mul_div_cancel' hga
  have hme : Nat.gcd a m * (m / Nat.gcd a m) = m :=
    Nat.mul_div_cancel' hgm
  constructor
  · intro hd
    -- `a = g*A`, `m = g*M`; cancelar `g` deja `A | M*x`, y `A` es coprimo
    -- con `M`, luego `A | x`.
    have h1 : Nat.gcd a m * (a / Nat.gcd a m) ∣
        (Nat.gcd a m * (m / Nat.gcd a m)) * x := by
      rw [hae, hme]
      exact hd
    rw [Nat.mul_assoc] at h1
    have h2 : a / Nat.gcd a m ∣ (m / Nat.gcd a m) * x :=
      (Nat.mul_dvd_mul_iff_left hg0).mp h1
    exact hcop.dvd_of_dvd_mul_left h2
  · intro hd
    have hxM : a / Nat.gcd a m ∣ x * (m / Nat.gcd a m) :=
      Nat.dvd_trans hd (Nat.dvd_mul_right x (m / Nat.gcd a m))
    have h1 : a / Nat.gcd a m ∣ (m / Nat.gcd a m) * x := by
      rw [Nat.mul_comm]
      exact hxM
    have h2 : Nat.gcd a m * (a / Nat.gcd a m) ∣
        Nat.gcd a m * ((m / Nat.gcd a m) * x) :=
      Nat.mul_dvd_mul_left (Nat.gcd a m) h1
    rw [hae, ← Nat.mul_assoc, hme] at h2
    exact h2

/-- **El orden de `u^m`.**  Si `a` es el orden de `u` (en la forma
`u^y = 1` syss `a | y`), el orden de `u^m` es `a / gcd a m`.  La prueba es una
sola linea de divisibilidad: `(u^m)^x = u^(m x)`, y `a | m x` syss
`a / gcd a m | x`. -/
theorem orden_potencia (u p a m x : Nat) (ha : 0 < a)
    (hOrd : ∀ y, p ∣ u ^ y - 1 ↔ a ∣ y) :
    p ∣ (u ^ m) ^ x - 1 ↔ a / Nat.gcd a m ∣ x := by
  rw [← Nat.pow_mul, hOrd (m * x)]
  exact dvd_mul_gcd_iff a m x ha

/-- **El `gcd` con `3`.**  Solo puede valer `1` o `3`: los divisores de `3`. -/
theorem gcd_tres (a : Nat) : Nat.gcd a 3 = if 3 ∣ a then 3 else 1 := by
  have hd : Nat.gcd a 3 ∣ 3 := Nat.gcd_dvd_right a 3
  by_cases h3 : 3 ∣ a
  · rw [ite_eq_left h3]
    exact Nat.gcd_eq_right h3
  · rw [ite_eq_right h3]
    rcases hd with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, Nat.mul_zero] at hc
      omega
    have hc_dvd : c ∣ 3 := ⟨Nat.gcd a 3, by rw [Nat.mul_comm]; exact hc⟩
    have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc0
    have hc3le : c ≤ 3 := Nat.le_of_dvd (by decide) hc_dvd
    have hcases : c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · exfalso
      have hg3 : Nat.gcd a 3 = 3 := by omega
      exact h3 (hg3 ▸ Nat.gcd_dvd_left a 3)
    · omega
    · omega

/-- **El cubo conserva el periodo cuando `3` no divide al periodo.** -/
theorem orden_cubo_libre (u p a x : Nat) (ha : 0 < a) (h3 : ¬ 3 ∣ a)
    (hOrd : ∀ y, p ∣ u ^ y - 1 ↔ a ∣ y) :
    p ∣ (u ^ 3) ^ x - 1 ↔ a ∣ x := by
  rw [orden_potencia u p a 3 x ha hOrd, gcd_tres a,
    ite_eq_right h3, Nat.div_one]

/-- **El cubo parte el periodo por `3` cuando `3` divide al periodo.** -/
theorem orden_cubo_partido (u p a x : Nat) (ha : 0 < a) (h3 : 3 ∣ a)
    (hOrd : ∀ y, p ∣ u ^ y - 1 ↔ a ∣ y) :
    p ∣ (u ^ 3) ^ x - 1 ↔ a / 3 ∣ x := by
  rw [orden_potencia u p a 3 x ha hOrd, gcd_tres a, ite_eq_left h3]

end UniversalidadH81
