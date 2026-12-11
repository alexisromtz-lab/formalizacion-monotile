import FormalizacionMonotile.Topologia.PrimosConcretosH104
import FormalizacionMonotile.Topologia.CriterioNormaProfundidadH91

/-!
  H106: la torre de `2`.  `ordTorre 2 k = 3 * 2^(k-1)` y `alfa_(2^k)`.

  H91 dejo escrito, y es cierto, que su escalera no cubre `q = 2`: esta
  indexada por `q = 2m+1`, asi que solo ve primos impares.  Pero el obstaculo
  no esta en el ascenso del orden sino en **donde** se ve el defecto:

      `phi^3 = 1 + 2 phi`   (mod `4`),

  o sea el defecto ya es visible en el primer escalon (`s = 1`), igual que en
  `5`.  Lo que cambia es el levantamiento: al elevar al cuadrado,

      `(1 + 2^k alpha)^2 = 1 + 2^(k+1) alpha + 2^(2k) alpha^2`,

  el error `2^(2k)` es divisible por `2^(k+2)` solo desde `k >= 2` (en `5` el
  termino `C(5,2) 5^(2k)` se lo come la propia base).  Por eso el unico paso
  que hay que tratar aparte es `k = 1 -> 2`, y ahi la cuenta es exacta
  (`artin_schreier_dos`, H86): `(1 + 2 phi)^2 = 1 + 4 (phi + phi^2)`.

  ## La idea

  No se vuelve a demostrar minimalidad en cada nivel.  El invariante es

      `phi^(ord k) = 1 + 2^k alpha`   (mod `2^(k+1)`),  `alpha` no nulo (mod 2),

  con `ord k = ordTorre 2 k`.  De el salen las dos mitades del paso:

  * **el orden dobla**: de la congruencia sale `phi^(2 ord k) = 1 (mod 2^(k+1))`
    (absorbiendo el testigo `g` con `esc_absorbe`, sin polinomios de grado 2),
    asi que `ord (k+1) | 2 ord k`; y como `alpha` es impar, `phi^(ord k)` no es
    `1` modulo `2^(k+1)` (`no_cong_esc_uno`), asi que `ord (k+1) != ord k`.
    Con `ord k | ord (k+1)` sale `ord (k+1) = 2 ord k` (`orden_dobla`);
  * **el defecto se conserva**: el mismo `alpha` sirve un nivel mas arriba
    (`levantamiento_dos_alto`, H86, `k >= 2`), porque el error `2^(2k)` ya es
    invisible modulo `2^(k+2)`.

  La base `k = 2` es una cuenta finita (`phi^6 = 1 + 4 (phi + phi^2)`, y
  `phi + phi^2 = 2 phi + 1` es impar), y las dos primeras filas de la torre
  (`ordTorre 2 1 = 3`, `ordTorre 2 2 = 6`) tambien: son `decide` sobre `Nat`.

  ## Lo que se cierra

  * `ordTorre_dos`: `ord` de `phi` modulo `2^k` es `3 * 2^(k-1)`;
  * `alfaTorre_dos`: el rango de aparicion es `3 * 2^(k-3)` para `k >= 3`, con
    las filas planas `alfa_2 = alfa_4 = alfa_8 = 3`;
  * `alfaTorre_dos_menor`: `alfa_(2^k) < 2^k` para todo `k >= 2`, que es la
    pieza que H105 dejo pendiente para la direccion `=>` de la clasificacion;
  * `esRango_dos_exacto`: `2^k` divide a `F_(2n)` exactamente cuando
    `3 * 2^(k-3)` divide a `n`.

  Sin `sorry`, sin `Classical.choice`: todo pasa por `decide` de `Nat`/`Int` y
  por los levantamientos de H86.
-/

set_option maxHeartbeats 1000000

namespace PotenciasDosH106

open LevantamientoBinomialH86
open BaseImparRamificacionH87
open EscaleraImparH88
open PuenteOrdenImparH89
open UnidadesNormaZPhiH90
open TorrePotenciasPrimoH99
open CotaAlphaIncondicionalH98
open CierreCompuestoH100
open PrimosConcretosH104

/-! ## 1. Las dos primeras filas de la torre -/

/-- El orden de `phi` modulo `2` es `3`: `phi^3 = 2 phi + 1`. -/
theorem ordTorre_dos_uno : ordTorre 2 1 = 3 := by
  rw [ordTorre_uno]
  unfold ordPhi techo
  decide

/-- El orden de `phi` modulo `4` es `6`: el primer escalon ya sube. -/
theorem ordTorre_dos_dos : ordTorre 2 2 = 6 := by
  unfold ordTorre techo
  decide

/-! ## 2. La absorcion del testigo y la no congruencia a `1` -/

/-- Un multiplo escalar del modulo es congruente con cero. -/
theorem esc_m_cero (m : Nat) (α : ZPhi) : CongZPhi m (esc (m : Int) α) cero :=
  ⟨⟨α.re, by simp only [esc, cero, Int.sub_zero]⟩,
   ⟨α.im, by simp only [esc, cero, Int.sub_zero]⟩⟩

/-- `1 + 2^(k+1) alpha` es `1` modulo `2^(k+1)`. -/
theorem esc_uno_cong (k : Nat) (α : ZPhi) :
    CongZPhi (2 ^ (k + 1)) (uno ⊞ esc ((2 : Int) ^ (k + 1)) α) uno := by
  rw [show (2 : Int) ^ (k + 1) = ((2 ^ (k + 1) : Nat) : Int) from
    (natCast_pot 2 (k + 1)).symm]
  have hz := esc_m_cero (2 ^ (k + 1)) α
  have hh := cong_mas (2 ^ (k + 1)) uno uno
    (esc ((2 ^ (k + 1) : Nat) : Int) α) cero (cong_refl _ _) hz
  rwa [mas_cero] at hh

/-- **La absorcion.**  Si `x = 1 + 2^k (alpha + 2 g)` modulo `2^(k+2)`,
entonces `x = 1 + 2^k alpha` modulo `2^(k+1)`: el testigo `g` se come el factor
`2` de mas.  Es lo que convierte la congruencia exacta `eq_of_cong` en el
escalon siguiente sin multiplicar polinomios. -/
theorem esc_absorbe (k : Nat) (α g : ZPhi) :
    CongZPhi (2 ^ (k + 1)) (uno ⊞ esc ((2 : Int) ^ k) (α ⊞ esc 2 g))
      (uno ⊞ esc ((2 : Int) ^ k) α) := by
  have hsplit : esc ((2 : Int) ^ k) (α ⊞ esc 2 g)
      = esc ((2 : Int) ^ k) α ⊞ esc ((2 : Int) ^ (k + 1)) g := by
    rw [esc_mas]
    congr 1
    rw [Int.pow_succ, esc_comp]
  rw [hsplit, ← mas_assoc]
  have hz : CongZPhi (2 ^ (k + 1)) (esc ((2 : Int) ^ (k + 1)) g) cero := by
    rw [show (2 : Int) ^ (k + 1) = ((2 ^ (k + 1) : Nat) : Int) from
      (natCast_pot 2 (k + 1)).symm]
    exact esc_m_cero (2 ^ (k + 1)) g
  have hh := cong_mas (2 ^ (k + 1)) (uno ⊞ esc ((2 : Int) ^ k) α)
    (uno ⊞ esc ((2 : Int) ^ k) α) (esc ((2 : Int) ^ (k + 1)) g) cero
    (cong_refl _ _) hz
  rwa [mas_cero] at hh

/-- **El defecto se ve.**  Si `alpha` no es cero modulo `2`, entonces
`1 + 2^k alpha` **no** es `1` modulo `2^(k+1)`: la parte de `alpha` que no es
par sobrevive al escalon. -/
theorem no_cong_esc_uno (k : Nat) (_hk : 1 ≤ k) (α : ZPhi)
    (h : ¬ CongZPhi 2 α cero) :
    ¬ CongZPhi (2 ^ (k + 1)) (uno ⊞ esc ((2 : Int) ^ k) α) uno := by
  intro hc
  apply h
  have h1 := hc.1
  have h2 := hc.2
  have hm : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := (natCast_pot 2 k).symm
  rw [hm] at h1 h2
  simp only [mas, esc, uno, Int.sub_zero] at h1 h2
  have h1b : ((2 ^ (k + 1) : Nat) : Int) ∣ ((2 ^ k : Nat) : Int) * α.re := by
    have he : (1 : Int) + ((2 ^ k : Nat) : Int) * α.re - 1
        = ((2 ^ k : Nat) : Int) * α.re := by omega
    simpa only [Int.zero_add, he] using h1
  have h2b : ((2 ^ (k + 1) : Nat) : Int) ∣ ((2 ^ k : Nat) : Int) * α.im := by
    simpa only [Int.zero_add] using h2
  exact
    ⟨by simpa only [cero_re, Int.sub_zero] using
        dvd_de_pot 2 k (by decide) α.re h1b,
     by simpa only [cero_im, Int.sub_zero] using
        dvd_de_pot 2 k (by decide) α.im h2b⟩

/-! ## 3. El paso del orden: doblar en lugar de multiplicar por `q` -/

/-- `phi^(2d) = (phi^d)^2`. -/
theorem pot_doble (d : Nat) : pot (2 * d) phi = cuad (pot d phi) := by
  have h : 2 * d = d + d := by omega
  rw [h, pot_add]
  rfl

/-- **El orden se dobla.**  Si `o` y `o'` son los ordenes en dos niveles
consecutivos, `o | o'`, `o' | 2 o` y `o' != o`, entonces `o' = 2 o`: el unico
divisor propio posible de `2` es `1`, y ese es justo el caso excluido. -/
theorem orden_dobla (o o' : Nat) (ho : 0 < o) (ho' : 0 < o') (h1 : o ∣ o')
    (h2 : o' ∣ 2 * o) (hne : o' ≠ o) : o' = 2 * o := by
  obtain ⟨d, hd⟩ := h1
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, Nat.mul_zero] at hd
      omega
    · exact h0
  have hdvd : d ∣ 2 := by
    obtain ⟨e, he⟩ := h2
    rw [hd] at he
    have hcancel : d * e = 2 := by
      have hh : o * (d * e) = o * 2 := by
        rw [← Nat.mul_assoc, ← he, Nat.mul_comm 2 o]
      exact Nat.mul_left_cancel ho hh
    exact ⟨e, hcancel.symm⟩
  have hd2 : d = 2 := by
    rcases hdvd with ⟨c, hc⟩
    have hle : d ≤ 2 := Nat.le_of_dvd (by decide) ⟨c, hc⟩
    have hd1 : d ≠ 1 := by
      intro h
      apply hne
      rw [hd, h, Nat.mul_one]
    omega
  rw [hd2, Nat.mul_comm o 2] at hd
  exact hd

/-! ## 4. La escalera de `2`, con el defecto a cuestas -/

/-- Lo que se prueba en cada nivel: el orden es `3 * 2^(k-1)` y `phi^(ord k)`
es `1 + 2^k alpha` modulo `2^(k+1)` con `alpha` impar. -/
def EsEscaleraDos (k : Nat) : Prop :=
  ordTorre 2 k = 3 * 2 ^ (k - 1) ∧
    ∃ α : ZPhi, ¬ CongZPhi 2 α cero ∧
      CongZPhi (2 ^ (k + 1)) (pot (ordTorre 2 k) phi)
        (uno ⊞ esc ((2 : Int) ^ k) α)

/-- La base `k = 2`: `ordTorre 2 2 = 6` y `phi^6 = 1 + 4 (phi + phi^2)`. -/
theorem esEscaleraDos_dos : EsEscaleraDos 2 := by
  have h6 : 3 * 2 ^ (2 - 1) = 6 := by decide
  refine ⟨by rw [h6]; exact ordTorre_dos_dos, ⟨⟨1, 2⟩, by decide, ?_⟩⟩
  rw [ordTorre_dos_dos]
  decide

/-- **El paso.**  Con el invariante en `k >= 2`, la congruencia exacta
`eq_of_cong` mete el testigo dentro del desplazamiento, el levantamiento de H86
sube el nivel, `esc_absorbe` lo devuelve a `alpha` y la minimalidad del orden
hace el resto. -/
theorem esEscaleraDos_succ (k : Nat) (hk : 2 ≤ k) (ih : EsEscaleraDos k) :
    EsEscaleraDos (k + 1) := by
  obtain ⟨hord, α, hα, hdef⟩ := ih
  have hk1 : 1 ≤ k := by omega
  have ho : 0 < ordTorre 2 k := orden_pos _ _ _ (esOrdenTorre 2 primo_dos k hk1)
  have h0 := esOrdenTorre 2 primo_dos k hk1
  have h1 := esOrdenTorre 2 primo_dos (k + 1) (by omega)
  have hdiv1 : ordTorre 2 k ∣ ordTorre 2 (k + 1) :=
    orden_divide 2 phi (ordTorre 2) k h0 h1
  obtain ⟨g, hg⟩ := eq_of_cong (2 ^ (k + 1)) (pot (ordTorre 2 k) phi)
    (uno ⊞ esc ((2 : Int) ^ k) α) hdef
  have hg' : pot (ordTorre 2 k) phi
      = uno ⊞ esc ((2 : Int) ^ k) (α ⊞ esc 2 g) := by
    rw [hg, mas_assoc, esc_mas, esc_comp, ← Int.pow_succ]
    congr 1
  have hnew : CongZPhi (2 ^ (k + 2)) (pot (2 * ordTorre 2 k) phi)
      (uno ⊞ esc ((2 : Int) ^ (k + 1)) α) := by
    have hlev : CongZPhi (2 ^ (k + 2))
        (cuad (uno ⊞ esc ((2 : Int) ^ k) (α ⊞ esc 2 g)))
        (uno ⊞ esc ((2 : Int) ^ (k + 1)) (α ⊞ esc 2 g)) :=
      levantamiento_dos_alto k hk (α ⊞ esc 2 g)
    have hbase : CongZPhi (2 ^ (k + 2)) (pot (2 * ordTorre 2 k) phi)
        (uno ⊞ esc ((2 : Int) ^ (k + 1)) (α ⊞ esc 2 g)) := by
      rw [pot_doble, hg']
      exact hlev
    exact cong_trans _ _ _ _ hbase (esc_absorbe (k + 1) α g)
  have hcong : CongZPhi (2 ^ (k + 1)) (pot (2 * ordTorre 2 k) phi) uno := by
    have hw := cong_mod_menor (2 ^ (k + 1)) (2 ^ (k + 2)) _ _ hnew
      (cast_pot_dvd 2 (k + 1))
    exact cong_trans _ _ _ _ hw (esc_uno_cong k α)
  have hdiv2 : ordTorre 2 (k + 1) ∣ 2 * ordTorre 2 k :=
    orden_minimo _ _ _ h1 (2 * ordTorre 2 k) (by omega) hcong
  have hne : ordTorre 2 (k + 1) ≠ ordTorre 2 k := by
    intro he
    have hc : CongZPhi (2 ^ (k + 1)) (pot (ordTorre 2 k) phi) uno := by
      rw [← he]
      exact orden_cong _ _ _ h1
    exact no_cong_esc_uno k hk1 α hα
      (cong_trans _ _ _ _ (cong_symm _ _ _ hdef) hc)
  have hstep : ordTorre 2 (k + 1) = 2 * ordTorre 2 k :=
    orden_dobla _ _ ho (orden_pos _ _ _ h1) hdiv1 hdiv2 hne
  refine ⟨?_, α, hα, ?_⟩
  · rw [hstep, hord, show k + 1 - 1 = k from by omega]
    have hkpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    rw [hkpow]
    omega
  · rw [hstep]
    exact hnew

/-- **La escalera de `2` en todo nivel `k >= 2`.** -/
theorem escalera_dos : ∀ k, 2 ≤ k → EsEscaleraDos k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 3 with hlt | hge
    · have hn2 : n = 2 := by omega
      subst hn2
      exact esEscaleraDos_dos
    · have hrec := ih (n - 1) (by omega) (by omega)
      have hstep := esEscaleraDos_succ (n - 1) (by omega) hrec
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hstep

/-- **El orden de `phi` modulo `2^k`.**  `3 * 2^(k-1)` para todo `k >= 1`. -/
theorem ordTorre_dos (k : Nat) (hk : 1 ≤ k) : ordTorre 2 k = 3 * 2 ^ (k - 1) := by
  rcases Nat.lt_or_ge k 2 with hlt | hge
  · have hk1 : k = 1 := by omega
    subst hk1
    rw [ordTorre_dos_uno]
  · exact (escalera_dos k hge).1

/-! ## 5. El rango de aparicion `alfa_(2^k)` -/

/-- `4` divide a `3 * 2^(k-1)` desde `k >= 3`. -/
theorem cuatro_dvd_dos_pot (k : Nat) (hk : 3 ≤ k) : (4 : Nat) ∣ 3 * 2 ^ (k - 1) := by
  have hp : 2 ^ (k - 1) = 4 * 2 ^ (k - 3) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
    congr 1
    omega
  rw [hp]
  exact ⟨3 * 2 ^ (k - 3), by ac_rfl⟩

/-- El `gcd` con `4` es `4` desde `k >= 3`: es el factor que hace planas las
tres primeras filas del rango. -/
theorem gcd_cuatro (k : Nat) (hk : 3 ≤ k) : Nat.gcd (3 * 2 ^ (k - 1)) 4 = 4 :=
  (Nat.dvd_antisymm (Nat.dvd_gcd (cuatro_dvd_dos_pot k hk) (Nat.dvd_refl 4))
    (Nat.gcd_dvd_right _ 4)).symm

/-- **El rango de aparicion en la torre de `2`.**  `alfa_(2^k) = 3 * 2^(k-3)`
para `k >= 3`. -/
theorem alfaTorre_dos (k : Nat) (hk : 3 ≤ k) : alfaTorre 2 k = 3 * 2 ^ (k - 3) := by
  unfold alfaTorre
  rw [ordTorre_dos k (by omega), gcd_cuatro k hk]
  have hmain : 3 * 2 ^ (k - 1) / 4 = 3 * 2 ^ (k - 3) := by
    have hp : 2 ^ (k - 1) = 4 * 2 ^ (k - 3) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
      congr 1
      omega
    have hmul : 3 * 2 ^ (k - 1) = 4 * (3 * 2 ^ (k - 3)) := by
      rw [hp]
      ac_rfl
    rw [hmul, Nat.mul_comm 4 (3 * 2 ^ (k - 3))]
    exact Nat.mul_div_left (3 * 2 ^ (k - 3)) (by decide)
  exact hmain

/-- La fila `k = 1`: `alfa_2 = 3`. -/
theorem alfaTorre_dos_uno : alfaTorre 2 1 = 3 := by
  unfold alfaTorre
  rw [ordTorre_dos_uno]
  decide

/-- La fila `k = 2`: `alfa_4 = 3`. -/
theorem alfaTorre_dos_dos : alfaTorre 2 2 = 3 := by
  unfold alfaTorre
  rw [ordTorre_dos_dos]
  decide

/-- **La desigualdad pendiente.**  `alfa_(2^k) < 2^k` para todo `k >= 2`: la
torre de `2` no es excepcional, a diferencia de la de `5`. -/
theorem alfaTorre_dos_menor (k : Nat) (hk : 2 ≤ k) : alfaTorre 2 k < 2 ^ k := by
  rcases Nat.lt_or_ge k 3 with hlt | hge
  · have hk2 : k = 2 := by omega
    subst hk2
    rw [alfaTorre_dos_dos]
    decide
  · rw [alfaTorre_dos k hge]
    have hp : 2 ^ k = 8 * 2 ^ (k - 3) := by
      have h3 : k = (k - 3) + 3 := by omega
      have harg : (k - 3) + 3 - 3 = k - 3 := by omega
      rw [h3, harg, Nat.pow_add, show (2 : Nat) ^ 3 = 8 from rfl,
        Nat.mul_comm (2 ^ (k - 3)) 8]
    rw [hp]
    have hP : 0 < 2 ^ (k - 3) := Nat.pow_pos (by decide)
    omega

/-! ## 6. El rango como divisor de Fibonacci -/

/-- `2^k` divide a `F_(2n)` exactamente cuando `alfa_(2^k)` divide a `n`. -/
theorem esRango_dos (k : Nat) (hk : 1 ≤ k) : EsRango (2 ^ k) (alfaTorre 2 k) :=
  esRangoTorre 2 primo_dos k hk

/-- La misma equivalencia con el valor explicito del rango, desde `k >= 3`. -/
theorem esRango_dos_exacto (k : Nat) (hk : 3 ≤ k) :
    EsRango (2 ^ k) (3 * 2 ^ (k - 3)) := by
  rw [← alfaTorre_dos k hk]
  exact esRango_dos k (by omega)

end PotenciasDosH106
