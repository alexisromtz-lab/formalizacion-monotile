import FormalizacionMonotile.Topologia.CassiniOrbitasH109
import FormalizacionMonotile.Topologia.FrobeniusPhiH97
import FormalizacionMonotile.Topologia.PotenciasCincoH105

/-!
  H110: el exponente exacto de retorno de `phi` modulo `m`, y el cardinal
  exacto de la orbita de `(1, 0)`.

  H109 dejo el periodo `4a` como **cota del metodo**: probo `M^(4a) = I`, pero
  solo para poder decir algo de las orbitas. Aqui se cierra la pregunta buena,
  que es cual es el primer retorno y no cual es una cota.

  ## 1. La dicotomia correcta, y la premisa que hay que corregir

  El relato que circula dice: por minimalidad de `a`, ningun exponente
  `1 <= k < 2a` devuelve `phi^k` escalar, luego `2a | o`, y con `o | 4a` quedan
  `o = 2a` u `o = 4a`. La mitad es falsa: **`2a | o` no vale**, y no vale por
  un motivo concreto, `m = 2`. Alli `a = 3`, `phi^3 = 1 + 2 phi = 1 (mod 2)`,
  asi que el primer retorno es `3`, que no es multiplo de `2a = 6` ni de
  `4a = 12` (`dos_no_basta`). La dicotomia necesita `3 <= m`, y esa hipotesis
  no es cosmetica.

  ## 2. De donde sale la paridad: Cassini con signo

  H109 probo Cassini solo en indice par (`cassini_par`), que es lo que el
  escalar `F_(2a-1)` necesitaba. El unico ingrediente que falta aqui es la
  version con signo (`cassini`), tambien una lectura de `norma_pot`:

      N(phi^k) = F_(k-1)^2 + F_(k-1) F_k - F_k^2 = (-1)^k.

  Si `phi^k = 1 (mod m)` entonces, en coordenadas, `m | F_(k-1) - 1`,
  `m | F_k` y `m | F_(k+1) - 1`; Cassini dice entonces

      1 * 1 - 0 = (-1)^k   (mod m).

  Para `k` impar eso es `m | 2`, imposible con `m >= 3` (`retorno_par`). Con
  `k = 2t` par, `m | F_(2t)` es la direccion `=>` de `EsRango` y da
  `a | t`, es decir `2a | k` (`dos_a_divides`).

  ## 3. El escalar decide entre `2a` y `4a`

  Sabido `2a | k`, se escribe `k = 2a q` y `phi^k = c^q` con
  `c = F_(2a-1)`. Como `c^2 = 1`, hay dos casos:

  * `c = 1 (mod m)`: `phi^k = 1` para todo multiplo de `2a`, y el orden es
    `2a` (`retornos_dos_a`);
  * `c != 1 (mod m)`: `c^q = 1` obliga a `q` par, porque en `q = 2t + 1` la
    congruencia `c^(2t+1) = c` reduce `c^q = 1` a `c = 1`. El orden es `4a`
    (`retornos_cuatro_a`).

  ## 4. Lo que esto dice de la orbita

  `valor_pasos` identifica `M^k (1, 0)` con `phi^k`, asi que el primer retorno
  de `(1, 0)` **es** el orden de `phi`, y el cardinal de su orbita es
  exactamente ese orden: `2a` o `4a` segun el escalar, no un divisor
  arbitrario (`orbita_cero_dos_a`, `orbita_cero_cuatro_a`). H109 solo sabia
  que el cardinal dividia a `4a`; aqui esta el valor exacto y el bit
  aritmetico que lo decide, que es la congruencia de `F_(2a-1)`.

  ## 5. Frontera

  `m = 2` queda fuera a proposito y aparece como **falsador**, no como caso
  olvidado: `dos_no_basta` prueba `EsRango 2 3`, `phi^3 = 1 (mod 2)` y
  `not (6 | 3)`. Cualquier enunciado que empiece con `2a | o` sin `3 <= m` es
  falso en ese punto.

  Axiomas: el modulo queda en `[propext, Quot.sound]`; no entra
  `Classical.choice` ni `grind`.
-/

set_option maxHeartbeats 1000000

namespace OrdenExactoOrbitaH110

open LevantamientoBinomialH86
open PuenteAlphaTorreH92
open UnidadesNormaZPhiH90
open BaseImparRamificacionH87
open ColapsoProyectivoH108
open CassiniOrbitasH109
open FrobeniusPhiH97
open CierreCompuestoH100
open LeyTresSumandosAntiprismaH66

/-! ## 1. Cassini con signo, para cualquier indice -/

/-- **`(-1)^(2t+1) = -1`.**  El signo de Cassini en indice impar. -/
theorem neg_uno_pot_impar (t : Nat) : (-1 : Int) ^ (2 * t + 1) = -1 := by
  rw [Int.pow_succ, neg_uno_pot_dos]
  decide

/-- **Cassini en todo indice.**  `F_(k-1) F_(k+1) - F_k^2 = (-1)^k`.  Es
`N(phi^k) = N(phi)^k = (-1)^k` leido en la base `{1, phi}`; H109 tenia solo
el indice par, que es lo que el escalar `F_(2a-1)` usaba. -/
theorem cassini (k : Nat) (hk : 1 ≤ k) :
    fib (k - 1) * fib (k + 1) - fib k * fib k = (-1 : Int) ^ k := by
  have hsucc : k - 1 + 1 = k := Nat.succ_pred_eq_of_pos (n := k) (by omega)
  have hp : pot k phi = (⟨fib (k - 1), fib k⟩ : ZPhi) := by
    rw [← hsucc]
    exact pot_phi_succ (k - 1)
  have hphi : norma phi = -1 := by decide
  have hn : norma (pot k phi) = (-1 : Int) ^ k := by
    rw [norma_pot, hphi]
  rw [hp] at hn
  have hnorma : norma (⟨fib (k - 1), fib k⟩ : ZPhi) =
      fib (k - 1) * fib (k - 1) + fib (k - 1) * fib k - fib k * fib k := rfl
  rw [hnorma] at hn
  have hfib : fib (k + 1) = fib (k - 1) + fib k := by
    have e : k + 1 = (k - 1) + 2 := by omega
    rw [e, fib_succ_succ, show k - 1 + 1 = k from by omega]
    omega
  rw [hfib, ← hn]
  int_ring

/-- Las coordenadas de `phi^k`: `phi^k = F_(k-1) + F_k phi`, para `k >= 1`. -/
theorem pot_phi_coords (k : Nat) (hk : 1 ≤ k) :
    pot k phi = (⟨fib (k - 1), fib k⟩ : ZPhi) := by
  rw [← Nat.succ_pred_eq_of_pos (n := k) (by omega : 0 < k)]
  exact pot_phi_succ (k - 1)

/-! ## 2. Un retorno impar fuerza `m | 2` -/

/-- **No hay retorno impar para `m >= 3`.**  Si `m | F_(k-1) - 1` y `m | F_k`,
Cassini con signo da `m | (F_(k-1) F_(k+1) - F_k^2) - 1 = -2`, luego `m | 2`
y `m <= 2`, contra `3 <= m`.  Es la prueba de que la dicotomia necesita
`m >= 3`, y el punto donde `m = 2` se escapa. -/
theorem retorno_par (m k : Nat) (hm : 3 ≤ m) (hk : 1 ≤ k)
    (h1 : (m : Int) ∣ fib (k - 1) - 1) (h2 : (m : Int) ∣ fib k) :
    ∃ t, k = 2 * t := by
  have hfib : fib (k + 1) = fib (k - 1) + fib k := by
    have e : k + 1 = (k - 1) + 2 := by omega
    rw [e, fib_succ_succ, show k - 1 + 1 = k from by omega]
    omega
  have hd3 : (m : Int) ∣ fib (k + 1) - 1 := by
    have e : fib (k + 1) - 1 = fib k + (fib (k - 1) - 1) := by
      rw [hfib]
      omega
    rw [e]
    exact Int.dvd_add h2 h1
  have hd4 : (m : Int) ∣ fib (k - 1) * fib (k + 1) - 1 := by
    have e : fib (k - 1) * fib (k + 1) - 1 =
        (fib (k - 1) - 1) * fib (k + 1) + (fib (k + 1) - 1) := by
      rw [Int.sub_mul]
      int_ring
    rw [e]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left (c := fib (k + 1)) h1) hd3
  rcases Nat.mod_two_eq_zero_or_one k with hpar | himpar
  · have hmod := Nat.div_add_mod k 2
    exact ⟨k / 2, by omega⟩
  · exfalso
    have hkodd : k = 2 * (k / 2) + 1 := by
      have hmod := Nat.div_add_mod k 2
      omega
    have hc : fib (k - 1) * fib (k + 1) - fib k * fib k = -1 := by
      have hcas := cassini k hk
      rw [show (-1 : Int) ^ k = -1 from by rw [hkodd, neg_uno_pot_impar (k / 2)]] at hcas
      exact hcas
    have hd5 : (m : Int) ∣ fib k * fib k := Int.dvd_mul_of_dvd_left (c := fib k) h2
    have hd6 : (m : Int) ∣ fib (k - 1) * fib (k + 1) - 1 - fib k * fib k :=
      Int.dvd_sub hd4 hd5
    have hd7 : fib (k - 1) * fib (k + 1) - 1 - fib k * fib k = -2 := by
      omega
    have hd8 : (m : Int) ∣ (-2 : Int) := by
      rw [← hd7]
      exact hd6
    have hd9 : (m : Int) ∣ (2 : Int) := Int.dvd_neg.mp hd8
    -- Conversion a divisibilidad en `Nat` con `natAbs`: `Int.natCast_dvd_natCast`
    -- arrastra `Classical.choice` y aqui el modulo queda limpio.
    have hm2 : m ∣ 2 := by
      obtain ⟨c, hc⟩ := hd9
      refine ⟨c.natAbs, ?_⟩
      have h := congrArg Int.natAbs hc.symm
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h
      simpa using h.symm
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hm2
    omega

/-- **`2a` divide a todo retorno.**  Con `k = 2t` del lema anterior,
`m | F_(2t)` es la direccion `=>` de `EsRango` y da `a | t`. -/
theorem dos_a_divides (m a k : Nat) (hm : 3 ≤ m) (h : EsRango m a) (hk : 1 ≤ k)
    (h1 : (m : Int) ∣ fib (k - 1) - 1) (h2 : (m : Int) ∣ fib k) :
    2 * a ∣ k := by
  obtain ⟨t, hk⟩ := retorno_par m k hm hk h1 h2
  subst hk
  have hdt : (m : Int) ∣ fib (2 * t) := h2
  obtain ⟨s, hs⟩ := (h t).1 hdt
  refine ⟨s, ?_⟩
  rw [hs, Nat.mul_assoc]

/-! ## 3. El escalar decide el factor `2` -/

/-- La potencia de una potencia: `pot q (pot n x) = pot (q n) x`. -/
theorem pot_pot (q n : Nat) (x : ZPhi) : pot q (pot n x) = pot (q * n) x := by
  induction q with
  | zero =>
      rw [Nat.zero_mul]
      rfl
  | succ q ih =>
      show por (pot q (pot n x)) (pot n x) = pot ((q + 1) * n) x
      rw [ih, Nat.succ_mul]
      exact pot_mul (q * n) n x

/-- `pot t 1 = 1`: la unidad es idempotente. -/
theorem pot_uno_uno (t : Nat) : pot t (uno : ZPhi) = uno := by
  induction t with
  | zero => rfl
  | succ t ih =>
      show por (pot t uno) uno = uno
      rw [ih, por_uno]

/-- Si `m | c - 1` entonces `m | c^q - 1` para todo `q`. -/
theorem dvd_pot_sub_uno (m : Nat) (c : Int) (h : (m : Int) ∣ c - 1) (q : Nat) :
    (m : Int) ∣ c ^ q - 1 := by
  induction q with
  | zero =>
      refine ⟨0, ?_⟩
      rw [Int.pow_zero, Int.sub_self, Int.mul_zero]
  | succ q ih =>
      rw [Int.pow_succ]
      have e : c ^ q * c - 1 = (c - 1) * c ^ q + (c ^ q - 1) := by
        rw [Int.sub_mul]
        int_ring
      rw [e]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left (c := c ^ q) h) ih

/-- **La congruencia de un escalar con `1`.**  `esc s 1 = 1 (mod m)` es,
componente a componente, `m | s - 1`. -/
theorem cong_esc_uno (m : Nat) (s : Int) :
    CongZPhi m (esc s uno) uno ↔ (m : Int) ∣ s - 1 := by
  constructor
  · intro h
    simpa [esc, uno] using h.1
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [esc, uno] using h
    · show (m : Int) ∣ s * 0 - 0
      simp

/-- Contabilidad de factores: si `q = 2 r` entonces `4 a r = 2 a q`. -/
theorem cuatro_a_de_dos (a q r : Nat) (h : q = 2 * r) : 4 * a * r = 2 * a * q := by
  rw [show (4 : Nat) = 2 * 2 from rfl, h]
  simp only [Nat.mul_comm, Nat.mul_left_comm]

/-- **Un exponente impar no absorbe la involucion.**  Si `c^2 = 1 (mod m)`
entonces `c^(2t+1) = c (mod m)`.  Es lo que fuerza `q` par cuando `c != 1`. -/
theorem dvd_pot_impar (m : Nat) (c : Int) (h : (m : Int) ∣ c * c - 1) (t : Nat) :
    (m : Int) ∣ c ^ (2 * t + 1) - c := by
  induction t with
  | zero =>
      refine ⟨0, ?_⟩
      rw [show 2 * 0 + 1 = 1 from rfl, Int.pow_one, Int.sub_self, Int.mul_zero]
  | succ t ih =>
      have e : c ^ (2 * (t + 1) + 1) - c =
          (c * c - 1) * c ^ (2 * t + 1) + (c ^ (2 * t + 1) - c) := by
        have hexp : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
        have hexp2 : (2 * t + 1) + 2 = ((2 * t + 1) + 1) + 1 := by omega
        rw [hexp, hexp2, Int.pow_succ, Int.pow_succ, Int.sub_mul]
        int_ring
      rw [e]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left (c := c ^ (2 * t + 1)) h) ih

/-! ## 4. El orden exacto: `2a` si `c = 1`, `4a` si `c != 1` -/

/-- `phi^(4a) = 1 (mod m)`: el periodo de H109, ahora en el anillo y no solo
en las imagenes de `pasos`.  Sale de elevar al cuadrado `phi^(2a) = c` y
cancelar `c^2 = 1`. -/
theorem pot_cuatro_a_uno (m a : Nat) (h : EsRango m a) (ha : 1 ≤ a) :
    CongZPhi m (pot (4 * a) phi) uno := by
  have hc : (m : Int) ∣ fib (2 * a - 1) * fib (2 * a - 1) - 1 :=
    escalar_involucion m a h ha
  have hpp : CongZPhi m (pot (2 * a) phi) (esc (fib (2 * a - 1)) uno) :=
    pot_par_escalar m a h ha
  have hsq : CongZPhi m (pot (4 * a) phi)
      (esc (fib (2 * a - 1)) uno ⊠ esc (fib (2 * a - 1)) uno) := by
    have h4 : pot (4 * a) phi = pot (2 * a) phi ⊠ pot (2 * a) phi := by
      rw [show 4 * a = 2 * a + 2 * a from by omega]
      exact (pot_mul (2 * a) (2 * a) phi).symm
    rw [h4]
    exact cong_por m _ _ _ _ hpp hpp
  rw [esc_por_esc, uno_por] at hsq
  refine cong_trans m _ _ _ hsq ?_
  exact (cong_esc_uno m (fib (2 * a - 1) * fib (2 * a - 1))).2 (by simpa using hc)

/-- **Multiplos de `2a` cuando `c = 1`.**  Si `F_(2a-1) = 1 (mod m)`,
`phi^(2a) = 1` y todo multiplo de `2a` es un retorno. -/
theorem dos_a_retorna (m a k : Nat) (h : EsRango m a) (ha : 1 ≤ a)
    (hc : (m : Int) ∣ fib (2 * a - 1) - 1) (hdiv : 2 * a ∣ k) :
    CongZPhi m (pot k phi) uno := by
  obtain ⟨q, hq⟩ := hdiv
  have hkey : pot k phi = pot q (pot (2 * a) phi) := by
    rw [hq, Nat.mul_comm]
    exact (pot_pot q (2 * a) phi).symm
  rw [hkey]
  have hcong := cong_pot m q _ _ (pot_par_escalar m a h ha)
  rw [pot_esc, pot_uno_uno] at hcong
  refine cong_trans m _ _ _ hcong ?_
  have hpow := dvd_pot_sub_uno m (fib (2 * a - 1)) hc q
  exact (cong_esc_uno m (fib (2 * a - 1) ^ q)).2 hpow

/-- **Multiplos de `4a` cuando `c != 1`.**  `phi^(4a) = 1` es
`pot_cuatro_a_uno`; el resto es elevar a `q`. -/
theorem cuatro_a_retorna (m a k : Nat) (h : EsRango m a) (ha : 1 ≤ a)
    (hdiv : 4 * a ∣ k) : CongZPhi m (pot k phi) uno := by
  obtain ⟨q, hq⟩ := hdiv
  have hkey : pot k phi = pot q (pot (4 * a) phi) := by
    rw [hq, Nat.mul_comm]
    exact (pot_pot q (4 * a) phi).symm
  rw [hkey]
  have hcong := cong_pot m q _ _ (pot_cuatro_a_uno m a h ha)
  rwa [pot_uno_uno] at hcong

/-- **`c != 1` mata el factor `2`.**  Con `k = 2a q`, `phi^k = c^q`; si `q`
fuera impar, `c^q = c` y `c = 1`, contra la hipotesis. -/
theorem cuatro_a_divides (m a k : Nat) (hm : 3 ≤ m) (h : EsRango m a) (ha : 1 ≤ a)
    (hcne : ¬ (m : Int) ∣ fib (2 * a - 1) - 1)
    (hk : 1 ≤ k) (h1 : (m : Int) ∣ fib (k - 1) - 1) (h2 : (m : Int) ∣ fib k) :
    4 * a ∣ k := by
  obtain ⟨q, hq⟩ := dos_a_divides m a k hm h hk h1 h2
  have hcon1 : CongZPhi m (pot k phi) (esc (fib (2 * a - 1) ^ q) uno) := by
    have hkey : pot k phi = pot q (pot (2 * a) phi) := by
      rw [hq, Nat.mul_comm]
      exact (pot_pot q (2 * a) phi).symm
    rw [hkey]
    have hcong := cong_pot m q _ _ (pot_par_escalar m a h ha)
    rwa [pot_esc, pot_uno_uno] at hcong
  have hcon2 : CongZPhi m (pot k phi) uno := by
    rw [pot_phi_coords k hk]
    refine ⟨?_, ?_⟩
    · show (m : Int) ∣ fib (k - 1) - 1
      exact h1
    · show (m : Int) ∣ fib k - 0
      simpa using h2
  have hcon3 : CongZPhi m (esc (fib (2 * a - 1) ^ q) uno) uno :=
    cong_trans m _ _ _ (cong_symm m _ _ hcon1) hcon2
  have hpow : (m : Int) ∣ fib (2 * a - 1) ^ q - 1 := by
    have := hcon3.1
    simpa [esc, uno] using this
  rcases Nat.mod_two_eq_zero_or_one q with hpar | himpar
  · have hq2 : q = 2 * (q / 2) := by
      have hmod := Nat.div_add_mod q 2
      omega
    refine ⟨q / 2, ?_⟩
    rw [hq]
    exact (cuatro_a_de_dos a q (q / 2) hq2).symm
  · exfalso
    have hqodd : q = 2 * (q / 2) + 1 := by
      have hmod := Nat.div_add_mod q 2
      omega
    have hcinv : (m : Int) ∣ fib (2 * a - 1) * fib (2 * a - 1) - 1 :=
      escalar_involucion m a h ha
    have himpar := dvd_pot_impar m (fib (2 * a - 1)) hcinv (q / 2)
    rw [show 2 * (q / 2) + 1 = q from by omega] at himpar
    have hsub := Int.dvd_sub hpow himpar
    have e : fib (2 * a - 1) ^ q - 1 -
        (fib (2 * a - 1) ^ q - fib (2 * a - 1)) = fib (2 * a - 1) - 1 := by
      omega
    rw [e] at hsub
    exact absurd hsub hcne

/-! ## 5. Los dos ordenes exactos -/

/-- **Orden exacto `2a`.**  Para `m >= 3` y `c = 1 (mod m)`, los retornos de
`phi` son exactamente los multiplos de `2a`.  El caso `k = 0` entra sin tocar
coordenadas porque `2a | 0`. -/
theorem retornos_dos_a (m a k : Nat) (hm : 3 ≤ m) (h : EsRango m a) (ha : 1 ≤ a)
    (hc : (m : Int) ∣ fib (2 * a - 1) - 1) :
    CongZPhi m (pot k phi) uno ↔ 2 * a ∣ k := by
  constructor
  · intro hcon
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0]
      exact Nat.dvd_zero _
    · rw [pot_phi_coords k hkpos] at hcon
      exact dos_a_divides m a k hm h hkpos hcon.1 (by simpa [uno] using hcon.2)
  · intro hdiv
    exact dos_a_retorna m a k h ha hc hdiv

/-- **Orden exacto `4a`.**  Para `m >= 3` y `c != 1 (mod m)`, los retornos de
`phi` son exactamente los multiplos de `4a`. -/
theorem retornos_cuatro_a (m a k : Nat) (hm : 3 ≤ m) (h : EsRango m a) (ha : 1 ≤ a)
    (hcne : ¬ (m : Int) ∣ fib (2 * a - 1) - 1) :
    CongZPhi m (pot k phi) uno ↔ 4 * a ∣ k := by
  constructor
  · intro hcon
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0]
      exact Nat.dvd_zero _
    · rw [pot_phi_coords k hkpos] at hcon
      exact cuatro_a_divides m a k hm h ha hcne hkpos hcon.1 (by simpa [uno] using hcon.2)
  · intro hdiv
    exact cuatro_a_retorna m a k h ha hdiv

/-- **La dicotomia sobre un retorno dado.**  Todo `k >= 1` con `phi^k = 1` es
multiplo de `2a` si el escalar es `1`, y de `4a` si no lo es.  No hay una
tercera posibilidad: la cota `4a` de H109 era ya el maximo, aqui se ve que
solo se alcanza cuando `c != 1`. -/
theorem orden_exacto (m a k : Nat) (hm : 3 ≤ m) (h : EsRango m a) (ha : 1 ≤ a)
    (_hk : 1 ≤ k) (hcon : CongZPhi m (pot k phi) uno) :
    ((m : Int) ∣ fib (2 * a - 1) - 1 ∧ 2 * a ∣ k) ∨
      (¬ (m : Int) ∣ fib (2 * a - 1) - 1 ∧ 4 * a ∣ k) := by
  by_cases hc : (m : Int) ∣ fib (2 * a - 1) - 1
  · exact Or.inl ⟨hc, (retornos_dos_a m a k hm h ha hc).1 hcon⟩
  · exact Or.inr ⟨hc, (retornos_cuatro_a m a k hm h ha hc).1 hcon⟩

/-! ## 6. La orbita de `(1, 0)`: cardinal exacto, no cota -/

/-- **Cardinal `2a` de la orbita.**  El primer retorno de `(1, 0)` es el orden
de `phi` (`valor_pasos`), y con `c = 1` ese orden es exactamente `2a`. -/
theorem orbita_cero_dos_a (m a k : Nat) (hm : 3 ≤ m) (h : EsRango m a) (ha : 1 ≤ a)
    (hc : (m : Int) ∣ fib (2 * a - 1) - 1) :
    CongZPhi m (valor (pasos k ((1, 0) : Int × Int))) (valor ((1, 0) : Int × Int)) ↔
      2 * a ∣ k := by
  have hkey : valor (pasos k ((1, 0) : Int × Int)) = pot k phi := by
    rw [valor_pasos]
    rw [show valor ((1, 0) : Int × Int) = uno from rfl, uno_por]
  rw [hkey]
  show CongZPhi m (pot k phi) uno ↔ 2 * a ∣ k
  exact retornos_dos_a m a k hm h ha hc

/-- **Cardinal `4a` de la orbita.**  El mismo enunciado con el escalar no
trivial: el primer retorno de `(1, 0)` es `4a`, no un divisor suyo. -/
theorem orbita_cero_cuatro_a (m a k : Nat) (hm : 3 ≤ m) (h : EsRango m a) (ha : 1 ≤ a)
    (hcne : ¬ (m : Int) ∣ fib (2 * a - 1) - 1) :
    CongZPhi m (valor (pasos k ((1, 0) : Int × Int))) (valor ((1, 0) : Int × Int)) ↔
      4 * a ∣ k := by
  have hkey : valor (pasos k ((1, 0) : Int × Int)) = pot k phi := by
    rw [valor_pasos]
    rw [show valor ((1, 0) : Int × Int) = uno from rfl, uno_por]
  rw [hkey]
  show CongZPhi m (pot k phi) uno ↔ 4 * a ∣ k
  exact retornos_cuatro_a m a k hm h ha hcne

/-! ## 7. El falsador `m = 2` -/

/-- **`2a | o` es falso sin `3 <= m`.**  En `m = 2` el rango es `a = 3` y
`phi^3 = 1 + 2 phi = 1 (mod 2)`, asi que `k = 3` es un retorno con
`not (2a | k)` (`2a = 6`) y `not (4a | k)` (`4a = 12`).  Es el testigo de que
la dicotomia `{2a, 4a}` no vale para `m = 2` y de que la premisa `2a | o`
del relato habitual es incorrecta. -/
theorem dos_no_basta :
    EsRango 2 3 ∧ CongZPhi 2 (pot 3 phi) uno ∧ ¬ 2 * 3 ∣ 3 := by
  refine ⟨PotenciasCincoH105.esRango_dos, ?_, by decide⟩
  have hp : pot 3 phi = (⟨fib 2, fib 3⟩ : ZPhi) := pot_phi_succ 2
  rw [hp]
  refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩ <;> decide

/-! ## 8. Cierre -/

/-- **Cierre H110.**  Cassini con signo, paridad del retorno, `2a` divide a
todo retorno, los dos ordenes exactos (`2a` y `4a`), la dicotomia, los dos
cardinales de la orbita de `(1, 0)` y el falsador `m = 2`. -/
theorem cierre_h110 :
    (∀ k : Nat, 1 ≤ k →
      fib (k - 1) * fib (k + 1) - fib k * fib k = (-1 : Int) ^ k) ∧
    (∀ m k : Nat, 3 ≤ m → 1 ≤ k → (m : Int) ∣ fib (k - 1) - 1 →
      (m : Int) ∣ fib k → ∃ t, k = 2 * t) ∧
    (∀ m a k : Nat, 3 ≤ m → EsRango m a → 1 ≤ a →
      (m : Int) ∣ fib (2 * a - 1) - 1 →
      (CongZPhi m (pot k phi) uno ↔ 2 * a ∣ k)) ∧
    (∀ m a k : Nat, 3 ≤ m → EsRango m a → 1 ≤ a →
      ¬ (m : Int) ∣ fib (2 * a - 1) - 1 →
      (CongZPhi m (pot k phi) uno ↔ 4 * a ∣ k)) ∧
    EsRango 2 3 ∧ CongZPhi 2 (pot 3 phi) uno ∧ ¬ 2 * 3 ∣ 3 :=
  ⟨cassini, retorno_par, retornos_dos_a, retornos_cuatro_a, dos_no_basta⟩

end OrdenExactoOrbitaH110
