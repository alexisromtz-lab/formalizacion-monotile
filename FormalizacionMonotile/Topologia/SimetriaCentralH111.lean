import FormalizacionMonotile.Topologia.OrdenExactoOrbitaH110
import FormalizacionMonotile.Topologia.PotenciasDosH106

/-!
  H111: la simetria central de la orbita de `(1, 0)`, y los dos mecanismos
  distintos que doblan el periodo de `phi`.

  H110 cerro la dicotomia `o en {2a, 4a}` y dejo el bit aritmetico que la
  decide: la congruencia del escalar `c = F_(2a-1)` con `1`. Queda una lectura
  tentadora, y es falsa:

  > `o = 4a` si y solo si la orbita de `(1, 0)` pasa por su opuesto,
  > es decir `-I` esta en el grupo ciclico que genera `M_phi`.

  ## 1. La simetria central es exactamente `c = -1`

  `phi^(2a) = c` en el anillo, asi que `M^(2a) = c I`. El opuesto `-I` aparece
  en `<-M>` justo cuando `c = -1` (`neguno_retorno`):

      (existe k >= 1 con phi^k = -1 (mod m))  <=>  m | F_(2a-1) + 1.

  Ni mas ni menos: si `phi^k = -1` entonces `2a | k` (misma paridad que en
  H110, ahora con signo `-1` en Cassini) y en `k = 2a q` la congruencia obliga
  a `c^q = -1`; con `q` par eso da `m | 2` y con `q` impar da `c = -1`.

  ## 2. El doble periodo tiene DOS causas

  De ahi salen tres casos, no dos:

  * `c = 1`: `o = 2a` y **no hay antipoda** (`uno_sin_antipoda`);
  * `c = -1`: `o = 4a` y la orbita **si** tiene antipoda, en el tiempo `2a`
    (`retornos_cuatro_a_signo`, `neguno_pot_dos_a`);
  * `c^2 = 1` pero `c` no es `+1` ni `-1`: `o = 4a` tambien, y **no hay
    antipoda**. El periodo se dobla por un escalar involutivo no trivial, no
    por simetria central.

  El tercer caso no es un rebuscamiento: de los `598` modulos `3 <= m <= 600`,
  `355` tienen `o = 4a` sin antipoda.

  ## 3. Falsadores

  `-I` fuera del grupo no impide el doble periodo:

  * `m = 8`: `a = 3`, `c = 5` (`5^2 = 25 = 1 (mod 8)`, `5` no es `+-1`),
    periodo `12 = 4a`, sin antipoda (`ocho_doble_sin_antipoda`);
  * `m = 16`: `a = 6`, `c = 9`, periodo `24 = 4a`, sin antipoda
    (`dieciseis_doble_sin_antipoda`).

  Es la torre de 2: alli `c = 2^(k-1) + 1`, que para `k >= 3` es una raiz
  cuadrada de `1` distinta de `+-1`. En cambio `m = 6` tiene `c = 5 = -1` y la
  antipoda llega exactamente en `2a = 12`, no antes (`seis_si_antipoda`).

  ## 4. Frontera

  No se clasifica **cuales** `m` dan `c = -1`; solo se prueba que ese signo es
  el unico productor de simetria central, y que el doble periodo tiene una
  segunda via. La clasificacion local (por potencia de primo) queda abierta:
  numericamente, para `p^k` con `p` impar siempre `c = +-1 (mod p^k)`, y la
  ambiguedad aparece al combinar factores por `CRT` o en la torre de 2.

  Axiomas: el modulo queda en `[propext, Quot.sound]`; no entra
  `Classical.choice` ni `grind`.
-/

set_option maxHeartbeats 1000000

namespace SimetriaCentralH111

open LevantamientoBinomialH86
open PuenteAlphaTorreH92
open UnidadesNormaZPhiH90
open BaseImparRamificacionH87
open ColapsoProyectivoH108
open CassiniOrbitasH109
open FrobeniusPhiH97
open CierreCompuestoH100
open PotenciasDosH106
open PotenciasCincoH105
open LeyTresSumandosAntiprismaH66
open OrdenExactoOrbitaH110

/-! ## 1. El opuesto de la unidad en `Z[phi]` -/

/-- `-1` como elemento del anillo: `-1 + 0 phi`. -/
def neguno : ZPhi := ⟨-1, 0⟩

/-- **Un escalar congruente con `-1`.**  `esc s 1 = -1 (mod m)` es, componente
a componente, `m | s + 1`. -/
theorem cong_esc_neguno (m : Nat) (s : Int) :
    CongZPhi m (esc s uno) neguno ↔ (m : Int) ∣ s + 1 := by
  constructor
  · intro h
    have h1 := h.1
    simp only [esc, uno, neguno] at h1
    rw [show s * 1 - (-1) = s + 1 from by omega] at h1
    exact h1
  · intro h
    refine ⟨?_, ?_⟩
    · simp only [esc, uno, neguno]
      rw [show s * 1 - (-1) = s + 1 from by omega]
      exact h
    · simp only [esc, uno, neguno]
      simp

/-- **Coordenadas del opuesto.**  `phi^k = -1 (mod m)` leido en la base
`{1, phi}`: `m | F_(k-1) + 1` y `m | F_k`. -/
theorem pot_neguno_coords (m k : Nat) (hk : 1 ≤ k) :
    CongZPhi m (pot k phi) neguno ↔
      ((m : Int) ∣ fib (k - 1) + 1 ∧ (m : Int) ∣ fib k) := by
  rw [pot_phi_coords k hk]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 := h.1
      simp only [neguno] at h1
      rw [show fib (k - 1) - (-1) = fib (k - 1) + 1 from by omega] at h1
      exact h1
    · have h2 := h.2
      simp only [neguno] at h2
      simpa using h2
  · intro h
    refine ⟨?_, ?_⟩
    · simp only [neguno]
      rw [show fib (k - 1) - (-1) = fib (k - 1) + 1 from by omega]
      exact h.1
    · simp only [neguno]
      simpa using h.2

/-! ## 2. `m >= 3` no divide a `2` -/

/-- **`m >= 3` no divide a `2`.**  La conversion a `Nat` se hace con
`natAbs`, igual que en H110, para no arrastrar `Int.natCast_dvd_natCast` (que
depende de `Classical.choice`). -/
theorem no_dos (m : Nat) (hm : 3 ≤ m) (h : (m : Int) ∣ 2) : False := by
  have hm2 : m ∣ 2 := by
    obtain ⟨c, hc⟩ := h
    refine ⟨c.natAbs, ?_⟩
    have hh := congrArg Int.natAbs hc.symm
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hh
    simpa using hh.symm
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hm2
  omega

/-! ## 3. La paridad del retorno, con signo arbitrario `e` con `e^2 = 1` -/

/-- **Un retorno con signo par es par.**  Si `m | F_(k-1) - e` y `m | F_k` con
`e^2 = 1`, Cassini da `e * e = (-1)^k`, es decir `1 = (-1)^k (mod m)`; para `k`
impar eso es `m | 2`, imposible con `m >= 3`.  Generaliza `retorno_par` de
H110, que es el caso `e = 1`. -/
theorem retorno_par_signo (m k : Nat) (e : Int) (hm : 3 ≤ m) (hk : 1 ≤ k)
    (he : e * e = 1)
    (h1 : (m : Int) ∣ fib (k - 1) - e) (h2 : (m : Int) ∣ fib k) :
    ∃ t, k = 2 * t := by
  have hfib : fib (k + 1) = fib (k - 1) + fib k := by
    have e' : k + 1 = (k - 1) + 2 := by omega
    rw [e', fib_succ_succ, show k - 1 + 1 = k from by omega]
    omega
  have hd3 : (m : Int) ∣ fib (k + 1) - e := by
    have ee : fib (k + 1) - e = fib k + (fib (k - 1) - e) := by
      rw [hfib]
      omega
    rw [ee]
    exact Int.dvd_add h2 h1
  have hd4 : (m : Int) ∣ fib (k - 1) * fib (k + 1) - e * e := by
    have ee : fib (k - 1) * fib (k + 1) - e * e =
        (fib (k - 1) - e) * fib (k + 1) + (fib (k + 1) - e) * e := by
      rw [Int.sub_mul, Int.sub_mul]
      int_ring
    rw [ee]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left (c := fib (k + 1)) h1)
      (Int.dvd_mul_of_dvd_left (c := e) hd3)
  rcases Nat.mod_two_eq_zero_or_one k with hpar | himpar
  · have hmod := Nat.div_add_mod k 2
    exact ⟨k / 2, by omega⟩
  · exfalso
    have hkodd : k = 2 * (k / 2) + 1 := by
      have hmod := Nat.div_add_mod k 2
      omega
    have hc : fib (k - 1) * fib (k + 1) - fib k * fib k = -1 := by
      have hcas := cassini k hk
      rw [show (-1 : Int) ^ k = -1 from by
        rw [hkodd, neg_uno_pot_impar (k / 2)]] at hcas
      exact hcas
    have hd5 : (m : Int) ∣ fib k * fib k := Int.dvd_mul_of_dvd_left (c := fib k) h2
    have hd6 : (m : Int) ∣ (fib (k - 1) * fib (k + 1) - e * e) - fib k * fib k :=
      Int.dvd_sub hd4 hd5
    have hd7 : (fib (k - 1) * fib (k + 1) - e * e) - fib k * fib k = -2 := by
      omega
    have hd8 : (m : Int) ∣ (-2 : Int) := by
      rw [← hd7]
      exact hd6
    exact no_dos m hm (Int.dvd_neg.mp hd8)

/-- **`2a` divide a todo retorno a `-1`.**  Se reduce a la paridad anterior con
`e = -1` y a la direccion `=>` de `EsRango`. -/
theorem neguno_dos_a_divides (m a k : Nat) (hm : 3 ≤ m) (h : EsRango m a)
    (hk : 1 ≤ k) (hcon : CongZPhi m (pot k phi) neguno) : 2 * a ∣ k := by
  obtain ⟨h1, h2⟩ := (pot_neguno_coords m k hk).1 hcon
  have h1' : (m : Int) ∣ fib (k - 1) - (-1) := by
    rw [show fib (k - 1) - (-1) = fib (k - 1) + 1 from by omega]
    exact h1
  obtain ⟨t, hkt⟩ := retorno_par_signo m k (-1) hm hk (by decide) h1' h2
  subst hkt
  obtain ⟨s, hs⟩ := (h t).1 h2
  refine ⟨s, ?_⟩
  rw [hs, Nat.mul_assoc]

/-! ## 4. Potencias pares de un escalar involutivo -/

/-- **Potencia par de un escalar con `c^2 = 1`.**  `m | c^(2t) - 1`.  Es la
mitad par de lo que H110 hizo para exponente impar. -/
theorem dvd_pot_par (m : Nat) (c : Int) (h : (m : Int) ∣ c * c - 1) (t : Nat) :
    (m : Int) ∣ c ^ (2 * t) - 1 := by
  induction t with
  | zero =>
      refine ⟨0, ?_⟩
      rw [show 2 * 0 = 0 from rfl, Int.pow_zero, Int.sub_self, Int.mul_zero]
  | succ t ih =>
      have ee : c ^ (2 * (t + 1)) - 1 =
          (c * c - 1) * c ^ (2 * t) + (c ^ (2 * t) - 1) := by
        have hexp : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
        rw [hexp, Int.pow_succ, Int.pow_succ, Int.sub_mul]
        int_ring
      rw [ee]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left (c := c ^ (2 * t)) h) ih

/-! ## 5. La simetria central: `-1` esta en el grupo si y solo si `c = -1` -/

/-- **`phi^(2a) = -1` cuando `c = -1`.**  La antipoda de la orbita aparece en
el tiempo `2a`, que es la mitad del periodo doblado. -/
theorem neguno_pot_dos_a (m a : Nat) (h : EsRango m a) (ha : 1 ≤ a)
    (hc : (m : Int) ∣ fib (2 * a - 1) + 1) :
    CongZPhi m (pot (2 * a) phi) neguno := by
  refine cong_trans m _ _ _ (pot_par_escalar m a h ha) ?_
  exact (cong_esc_neguno m (fib (2 * a - 1))).2 hc

/-- **Caracterizacion de la simetria central.**  Para `m >= 3`, la orbita de
`(1, 0)` pasa por `-(1, 0)` si y solo si el escalar es `-1 (mod m)`.

Direccion `=>`: `2a | k`, se escribe `k = 2a q`, `phi^k = c^q`, y `c^q = -1`
fuerza `q` impar (si `q` fuera par, `m | 2`) y luego `c = -1`.
Direccion `<=`: el testigo es `k = 2a` (`neguno_pot_dos_a`). -/
theorem neguno_retorno (m a : Nat) (hm : 3 ≤ m) (h : EsRango m a) (ha : 1 ≤ a) :
    (∃ k, 1 ≤ k ∧ CongZPhi m (pot k phi) neguno) ↔
      (m : Int) ∣ fib (2 * a - 1) + 1 := by
  constructor
  · rintro ⟨k, hk, hcon⟩
    obtain ⟨q, hq⟩ := neguno_dos_a_divides m a k hm h hk hcon
    have hkey : pot k phi = pot q (pot (2 * a) phi) := by
      rw [hq, Nat.mul_comm]
      exact (pot_pot q (2 * a) phi).symm
    have hcong : CongZPhi m (pot k phi) (esc (fib (2 * a - 1) ^ q) uno) := by
      rw [hkey]
      have hc := cong_pot m q _ _ (pot_par_escalar m a h ha)
      rwa [pot_esc, pot_uno_uno] at hc
    have hboth : (m : Int) ∣ fib (2 * a - 1) ^ q + 1 := by
      have h3 : CongZPhi m (esc (fib (2 * a - 1) ^ q) uno) neguno :=
        cong_trans m _ _ _ (cong_symm m _ _ hcong) hcon
      exact (cong_esc_neguno m (fib (2 * a - 1) ^ q)).1 h3
    have hcinv := escalar_involucion m a h ha
    rcases Nat.mod_two_eq_zero_or_one q with hpar | himpar
    · exfalso
      have hq2 : q = 2 * (q / 2) := by
        have hmod := Nat.div_add_mod q 2
        omega
      have hminus : (m : Int) ∣ fib (2 * a - 1) ^ q - 1 := by
        rw [hq2]
        exact dvd_pot_par m (fib (2 * a - 1)) hcinv (q / 2)
      have hd2 : (m : Int) ∣ 2 := by
        have hsub := Int.dvd_sub hboth hminus
        rwa [show fib (2 * a - 1) ^ q + 1 - (fib (2 * a - 1) ^ q - 1) = 2
          from by omega] at hsub
      exact no_dos m hm hd2
    · have hqodd : q = 2 * (q / 2) + 1 := by
        have hmod := Nat.div_add_mod q 2
        omega
      have hcmod : (m : Int) ∣ fib (2 * a - 1) ^ q - fib (2 * a - 1) := by
        rw [hqodd]
        exact dvd_pot_impar m (fib (2 * a - 1)) hcinv (q / 2)
      have hsub := Int.dvd_sub hboth hcmod
      rwa [show fib (2 * a - 1) ^ q + 1 - (fib (2 * a - 1) ^ q - fib (2 * a - 1))
        = fib (2 * a - 1) + 1 from by omega] at hsub
  · intro hc
    exact ⟨2 * a, by omega, neguno_pot_dos_a m a h ha hc⟩

/-! ## 6. Los tres casos: `c = 1`, `c = -1`, y `c` involutivo no signo -/

/-- **`c = -1` excluye `c = 1`.**  Si `m` dividiera `c + 1` y `c - 1`, dividiria
a `2`. -/
theorem negativo_no_uno (m a : Nat) (hm : 3 ≤ m)
    (hc : (m : Int) ∣ fib (2 * a - 1) + 1) :
    ¬ (m : Int) ∣ fib (2 * a - 1) - 1 := by
  intro h1
  have hd := Int.dvd_sub hc h1
  rw [show fib (2 * a - 1) + 1 - (fib (2 * a - 1) - 1) = 2 from by omega] at hd
  exact no_dos m hm hd

/-- **Con `c = -1` el periodo es `4a`.**  `retornos_cuatro_a` de H110 mas el
hecho de que `c` no puede valer `1`. -/
theorem retornos_cuatro_a_signo (m a k : Nat) (hm : 3 ≤ m) (h : EsRango m a)
    (ha : 1 ≤ a) (hc : (m : Int) ∣ fib (2 * a - 1) + 1) :
    CongZPhi m (pot k phi) uno ↔ 4 * a ∣ k :=
  retornos_cuatro_a m a k hm h ha (negativo_no_uno m a hm hc)

/-- **Con `c = 1` no hay antipoda.**  Si `phi^k = -1` entonces `c = -1`, y `c`
no puede ser `1` y `-1` a la vez con `m >= 3`. -/
theorem uno_sin_antipoda (m a : Nat) (hm : 3 ≤ m) (h : EsRango m a) (ha : 1 ≤ a)
    (hc : (m : Int) ∣ fib (2 * a - 1) - 1) :
    ¬ ∃ k, 1 ≤ k ∧ CongZPhi m (pot k phi) neguno := by
  rintro ⟨k, hk, hcon⟩
  have hplus := (neguno_retorno m a hm h ha).1 ⟨k, hk, hcon⟩
  have hd := Int.dvd_sub hplus hc
  rw [show fib (2 * a - 1) + 1 - (fib (2 * a - 1) - 1) = 2 from by omega] at hd
  exact no_dos m hm hd

/-! ## 7. Falsadores: el doble periodo sin simetria central -/

/-- **`m = 8`: periodo `4a` sin antipoda.**  `a = 3`, `c = F_5 = 5`, que es
raiz cuadrada de `1` mod `8` y no es `+-1`.  El periodo es `12 = 4a` y no hay
`k` con `phi^k = -1` (`8` no divide a `F_5 + 1 = 6`). -/
theorem ocho_doble_sin_antipoda :
    EsRango 8 3 ∧
      (∀ k : Nat, CongZPhi 8 (pot k phi) uno ↔ 4 * 3 ∣ k) ∧
      ¬ ∃ k, 1 ≤ k ∧ CongZPhi 8 (pot k phi) neguno := by
  have h8 : EsRango 8 3 := by
    simpa using PotenciasDosH106.esRango_dos_exacto 3 (by decide)
  refine ⟨h8, ?_, ?_⟩
  · intro k
    exact retornos_cuatro_a 8 3 k (by decide) h8 (by decide) (by decide)
  · intro hex
    have hplus := (neguno_retorno 8 3 (by decide) h8 (by decide)).1 hex
    exact absurd hplus (by decide)

/-- **`m = 16`: periodo `4a` sin antipoda.**  `a = 6`, `c = F_11 = 89 = 9
(mod 16)`, raiz de `1` distinta de `+-1`.  Periodo `24 = 4a`, sin antipoda
(`16` no divide a `90`). -/
theorem dieciseis_doble_sin_antipoda :
    EsRango 16 6 ∧
      (∀ k : Nat, CongZPhi 16 (pot k phi) uno ↔ 4 * 6 ∣ k) ∧
      ¬ ∃ k, 1 ≤ k ∧ CongZPhi 16 (pot k phi) neguno := by
  have h16 : EsRango 16 6 := by
    simpa using PotenciasDosH106.esRango_dos_exacto 4 (by decide)
  refine ⟨h16, ?_, ?_⟩
  · intro k
    exact retornos_cuatro_a 16 6 k (by decide) h16 (by decide) (by decide)
  · intro hex
    have hplus := (neguno_retorno 16 6 (by decide) h16 (by decide)).1 hex
    exact absurd hplus (by decide)

/-- **`m = 6`: el contraste simetrico.**  `a = 6`, `c = F_11 = 89 = 5 = -1
(mod 6)`, la antipoda llega **exactamente** en `2a = 12` y no antes. -/
theorem seis_si_antipoda :
    EsRango 6 6 ∧ CongZPhi 6 (pot 12 phi) neguno ∧
      ¬ CongZPhi 6 (pot 6 phi) neguno := by
  have h6 : EsRango 6 6 := PotenciasCincoH105.esRango_seis
  have hc : (6 : Int) ∣ fib (2 * 6 - 1) + 1 := by decide
  refine ⟨h6, neguno_pot_dos_a 6 6 h6 (by decide) hc, ?_⟩
  intro hcon
  have hdiv := neguno_dos_a_divides 6 6 6 (by decide) h6 (by decide) hcon
  exact absurd hdiv (by decide)

/-! ## 8. Cierre -/

/-- **Cierre H111.**  La paridad con signo arbitrario, la caracterizacion
`-1 en <M> <=> c = -1`, el periodo `4a` en el caso negativo, la ausencia de
antipoda en el caso positivo, y los tres testigos (`6` con simetria, `8` y `16`
con doble periodo sin ella). -/
theorem cierre_h111 :
    (∀ (m k : Nat) (e : Int), 3 ≤ m → 1 ≤ k → e * e = 1 →
      (m : Int) ∣ fib (k - 1) - e → (m : Int) ∣ fib k → ∃ t, k = 2 * t) ∧
    (∀ m a : Nat, 3 ≤ m → EsRango m a → 1 ≤ a →
      ((∃ k, 1 ≤ k ∧ CongZPhi m (pot k phi) neguno) ↔
        (m : Int) ∣ fib (2 * a - 1) + 1)) ∧
    (∀ m a k : Nat, 3 ≤ m → EsRango m a → 1 ≤ a →
      (m : Int) ∣ fib (2 * a - 1) + 1 →
      (CongZPhi m (pot k phi) uno ↔ 4 * a ∣ k)) ∧
    (∀ m a : Nat, 3 ≤ m → EsRango m a → 1 ≤ a →
      (m : Int) ∣ fib (2 * a - 1) - 1 →
      ¬ ∃ k, 1 ≤ k ∧ CongZPhi m (pot k phi) neguno) ∧
    (EsRango 8 3 ∧ ¬ ∃ k, 1 ≤ k ∧ CongZPhi 8 (pot k phi) neguno) ∧
    (EsRango 16 6 ∧ ¬ ∃ k, 1 ≤ k ∧ CongZPhi 16 (pot k phi) neguno) ∧
    (EsRango 6 6 ∧ CongZPhi 6 (pot 12 phi) neguno ∧
      ¬ CongZPhi 6 (pot 6 phi) neguno) :=
  ⟨retorno_par_signo, fun m a => neguno_retorno m a, retornos_cuatro_a_signo,
    uno_sin_antipoda,
    ⟨ocho_doble_sin_antipoda.1, ocho_doble_sin_antipoda.2.2⟩,
    ⟨dieciseis_doble_sin_antipoda.1, dieciseis_doble_sin_antipoda.2.2⟩,
    seis_si_antipoda⟩

end SimetriaCentralH111
