import FormalizacionMonotile.Topologia.RangoIncondicionalH120
import FormalizacionMonotile.Topologia.UnidadesNormaZPhiH90

/-!
  H121: el **rango de aparicion** clasico `alfa(m)` y el teorema de Wall.

  `H120` cerro el lado del rango `a` de `EsRango` (`m | F_(2n) <=> a | n`) pero
  dejo dicho que el parametro no es el rango de aparicion clasico.  Aqui se
  identifica: `alfa(m)` es el minimo `k >= 1` con `m | F_k`, sus multiplos son
  exactamente los ceros de Fibonacci modulo `m`, y `alfa = a` o `alfa = 2a`.
  Sustituyendo en la dicotomia de `H120` sale Wall: `pi in {alfa, 2 alfa, 4 alfa}`.

  ## 1. Adicion de Fibonacci y Cassini, sin Mathlib

  La unica herramienta nueva es la formula de adicion.  En vez de demostrarla
  por doble induccion, se lee de la multiplicatividad de las potencias de `phi`:
  `pot i phi * pot (d+1) phi = pot (i+d+1) phi`, y `pot k phi = F_(k-1) + F_k phi`
  (`pot_coords`, H118).  La componente real da

      `F_(i+d) = F_i F_(d+1) + F_(i-1) F_d`   (`1 <= i`),

  sin restas en `Nat`.  Cassini sale igual, de `x * conj x = N(x)`: en
  `x = phi^k`, `N(x) = (-1)^k` y la componente real es
  `F_(k-1) F_(k+1) - F_k^2`.

  Con las dos, los ceros de Fibonacci modulo `m` forman un conjunto cerrado
  bajo suma y bajo resta (`cero_suma`, `cero_resta`): la resta multiplica por
  `F_(i+1)` y Cassini convierte `F_(i-1) F_(i+1)` en `F_i^2 + (-1)^i`, que es
  una unidad modulo `m` porque `m` divide a `F_i`.

  ## 2. `alfa(m)`: el minimo cero

  El palomar y el minimo de `H119` se reutilizan tal cual, sobre el predicado
  `1 <= k  /\  m | F_k` (el `0` queda fuera porque `m | F_0` siempre es cierto
  y arruinaria la minimalidad).  El testigo es el periodo `pi`, que ya existe y
  esta acotado por `m*m`.  La equivalencia

      `m | F_k  <=>  alfa | k`

  es induccion fuerte con `k - alfa` (sin division euclidea): si `k >= alfa`, la
  clausura bajo resta da un cero mas pequeno y la hipotesis inductiva da
  `alfa | (k - alfa)`, luego `alfa | k`.

  ## 3. El puente con `H120` y Wall

  Con `EsRango m a` y `EsAparicion m alfa`, las dos caracterizaciones de
  `m | F_(2n)` dan

      `a | n  <=>  alfa | 2n`.

  En `n = alfa` sale `a | alfa`; en `n = a` sale `alfa | 2a`.  Escribiendo
  `alfa = a c`, la segunda es `c | 2`, y como `c >= 1` queda `c = 1` o `c = 2`:
  **`alfa = a` o `alfa = 2a`**, sin `Nat.gcd` ni divisiones.  Sustituyendo en
  `dicotomia_incondicional` (`pi = 2a` o `pi = 4a`) sale el teorema de Wall.

  Axiomas: `[propext, Quot.sound]`, sin `Classical.choice`, sin `sorry`.
-/

set_option maxHeartbeats 1000000

namespace AparicionPisanoH121

open LeyTresSumandosAntiprismaH66
open LevantamientoBinomialH86
open PuenteAlphaTorreH92
open UnidadesNormaZPhiH90
open CierreCompuestoH100
open PisanoOrdenH118
open ExistenciaPisanoH119
open RangoIncondicionalH120

/-! ## 1. Adicion de Fibonacci y Cassini -/

/-- **Formula de adicion.**  Para `i >= 1`,

    `F_(i+d) = F_i F_(d+1) + F_(i-1) F_d`.

  Es la componente real de `pot i phi * pot (d+1) phi = pot (i+d+1) phi`, sin
  induccion sobre `d` ni restas en `Nat`. -/
theorem fib_adicion (i d : Nat) (hi : 1 ≤ i) :
    fib (i + d) = fib i * fib (d + 1) + fib (i - 1) * fib d := by
  have h1 : pot i phi = (⟨fib (i - 1), fib i⟩ : ZPhi) := pot_coords i hi
  have h2 : pot (d + 1) phi = (⟨fib d, fib (d + 1)⟩ : ZPhi) := pot_phi_succ d
  have hmul := pot_mul i (d + 1) phi
  rw [h1, h2] at hmul
  have h3 : pot (i + (d + 1)) phi = (⟨fib (i + d), fib (i + d + 1)⟩ : ZPhi) := by
    rw [show i + (d + 1) = (i + d) + 1 from by omega]
    exact pot_phi_succ (i + d)
  rw [h3] at hmul
  have hre := congrArg ZPhi.re hmul
  simp [por] at hre
  omega

/-- **Cassini.**  `F_(k-1) F_(k+1) = F_k^2 + (-1)^k` para `k >= 1`.  Sale de
`x * conj x = N(x)` con `x = phi^k` y `N(phi) = -1`: no es una induccion nueva
sobre Fibonacci. -/
theorem cassini (k : Nat) (hk : 1 ≤ k) :
    fib (k - 1) * fib (k + 1) = fib k * fib k + (-1 : Int) ^ k := by
  have h1 : pot k phi = (⟨fib (k - 1), fib k⟩ : ZPhi) := pot_coords k hk
  have h2 : pot k (conj phi) = (⟨fib (k + 1), -fib k⟩ : ZPhi) := by
    have h := pot_conj_phi_succ (k - 1)
    rwa [show k - 1 + 1 = k from by omega,
      show k - 1 + 2 = k + 1 from by omega] at h
  have hphi : norma phi = -1 := by decide
  have hn : norma (pot k phi) = (-1 : Int) ^ k := by
    rw [norma_pot, hphi]
  have hconj : conj (pot k phi) = pot k (conj phi) := (pot_conj k).symm
  have h := mul_conj (pot k phi)
  rw [hconj, hn] at h
  have hre := congrArg ZPhi.re h
  rw [h1, h2] at hre
  simp [por, esc, uno, Int.mul_neg] at hre
  omega

/-- **Clausura bajo suma.**  Dos ceros de Fibonacci modulo `m` dan un cero en
la suma de indices. -/
theorem cero_suma (m i d : Nat) (hi : 1 ≤ i)
    (h1 : (m : Int) ∣ fib i) (h2 : (m : Int) ∣ fib d) :
    (m : Int) ∣ fib (i + d) := by
  rw [fib_adicion i d hi]
  exact Int.dvd_add (Int.dvd_mul_of_dvd_left h1) (Int.dvd_mul_of_dvd_right h2)

/-- `(-1)^i` es `1` o `-1`. -/
theorem neg_uno_pot (i : Nat) : (-1 : Int) ^ i = 1 ∨ (-1 : Int) ^ i = -1 := by
  induction i with
  | zero => left; rfl
  | succ i ih =>
      rw [Int.pow_succ]
      rcases ih with h | h
      · rw [h]; right; omega
      · rw [h]; left; omega

/-- De `m | (-1)^i t` se concluye `m | t`: el signo es una unidad. -/
theorem dvd_de_signo {m : Nat} {i : Nat} {t : Int} (h : (m : Int) ∣ (-1 : Int) ^ i * t) :
    (m : Int) ∣ t := by
  rcases neg_uno_pot i with hs | hs
  · rwa [hs, Int.one_mul] at h
  · rw [hs, Int.neg_one_mul] at h
    exact Int.dvd_neg.mp h

/-- **Clausura bajo resta.**  Si `m` divide a `F_i` y a `F_j` con `1 <= i <= j`,
divide a `F_(j-i)`.  Se multiplica por `F_(i+1)` y Cassini convierte
`F_(i-1) F_(i+1)` en `F_i^2 + (-1)^i`, que modulo `m` es `(-1)^i`. -/
theorem cero_resta (m i j : Nat) (hi : 1 ≤ i) (hij : i ≤ j)
    (h1 : (m : Int) ∣ fib i) (h2 : (m : Int) ∣ fib j) :
    (m : Int) ∣ fib (j - i) := by
  have hadd := fib_adicion i (j - i) hi
  have hji : i + (j - i) = j := Nat.add_sub_of_le hij
  rw [hji] at hadd
  -- `m` divide al segundo sumando de `F_j`
  have hA : (m : Int) ∣ fib (i - 1) * fib (j - i) := by
    have hsum : (m : Int) ∣ fib i * fib (j - i + 1) + fib (i - 1) * fib (j - i) := by
      rw [← hadd]; exact h2
    have h : (m : Int) ∣ fib i * fib (j - i + 1) + fib (i - 1) * fib (j - i) -
        fib i * fib (j - i + 1) := Int.dvd_sub hsum (Int.dvd_mul_of_dvd_left h1)
    rwa [show fib i * fib (j - i + 1) + fib (i - 1) * fib (j - i) -
      fib i * fib (j - i + 1) = fib (i - 1) * fib (j - i) from by omega] at h
  -- multiplicando por `F_(i+1)` y usando Cassini
  have hmul : (m : Int) ∣ (fib (i - 1) * fib (i + 1)) * fib (j - i) := by
    have h : (m : Int) ∣ (fib (i - 1) * fib (j - i)) * fib (i + 1) :=
      Int.dvd_mul_of_dvd_left hA
    have heq : (fib (i - 1) * fib (j - i)) * fib (i + 1) =
        (fib (i - 1) * fib (i + 1)) * fib (j - i) := by int_ring
    rwa [heq] at h
  have hcas := cassini i hi
  have hsplit : (m : Int) ∣ fib i * fib i * fib (j - i) + (-1 : Int) ^ i * fib (j - i) := by
    have h := hmul
    rw [hcas, Int.add_mul] at h
    exact h
  have hcuad : (m : Int) ∣ fib i * fib i * fib (j - i) := by
    have h2' : (m : Int) ∣ fib i * fib i := Int.dvd_mul_of_dvd_left h1
    exact Int.dvd_mul_of_dvd_left h2'
  have hsign : (m : Int) ∣ (-1 : Int) ^ i * fib (j - i) := by
    have h : (m : Int) ∣ fib i * fib i * fib (j - i) + (-1 : Int) ^ i * fib (j - i) -
        fib i * fib i * fib (j - i) := Int.dvd_sub hsplit hcuad
    rwa [show fib i * fib i * fib (j - i) + (-1 : Int) ^ i * fib (j - i) -
      fib i * fib i * fib (j - i) = (-1 : Int) ^ i * fib (j - i) from by omega] at h
  exact dvd_de_signo hsign

/-! ## 2. El rango de aparicion `alfa(m)` -/

/-- **El rango de aparicion clasico.**  `alfa >= 1` es un cero de Fibonacci
modulo `m` y es minimal con esa propiedad: `m | F_k <=> alfa | k` sale despues. -/
def EsAparicion (m a : Nat) : Prop :=
  1 ≤ a ∧ (m : Int) ∣ fib a ∧ ∀ k, 1 ≤ k → (m : Int) ∣ fib k → a ≤ k

local instance instDecDvdIntH121 (a b : Int) : Decidable (a ∣ b) :=
  decidable_of_iff (b % a = 0) Int.dvd_iff_emod_eq_zero.symm

local instance instDecCeroH121 (m k : Nat) : Decidable (1 ≤ k ∧ (m : Int) ∣ fib k) := by
  infer_instance

/-- **`alfa(m)` existe, y por debajo de `m*m`.**  Se reutiliza el periodo de
`H119` como testigo y el minimo constructivo `existe_minimo` (`decLt`), sin
`Nat.find` y sin `Classical.choice`. -/
theorem existe_aparicion (m : Nat) (hm : 1 ≤ m) :
    ∃ a, EsAparicion m a ∧ a ≤ m * m := by
  obtain ⟨pi, hpi, hpile⟩ := existe_periodo_pisano m hm
  obtain ⟨⟨hpi1, hcero, -⟩, -⟩ := hpi
  obtain ⟨a, ⟨ha1, hcero'⟩, hmin⟩ :=
    existe_minimo (fun k => 1 ≤ k ∧ (m : Int) ∣ fib k) pi ⟨hpi1, hcero⟩
  exact ⟨a, ⟨ha1, hcero', fun k hk hd => hmin k ⟨hk, hd⟩⟩,
    Nat.le_trans (hmin pi ⟨hpi1, hcero⟩) hpile⟩

/-- **Los ceros son los multiplos de `alfa`.**  `m | F_k <=> alfa | k`, por
induccion fuerte con `k - alfa` y la clausura bajo resta. -/
theorem aparicion_cero_iff (m a : Nat) (ha : EsAparicion m a) (k : Nat) :
    (m : Int) ∣ fib k ↔ a ∣ k := by
  obtain ⟨ha1, hcero, hmin⟩ := ha
  constructor
  · intro hk
    rcases Nat.eq_zero_or_pos k with h0 | hkpos
    · rw [h0]; exact Nat.dvd_zero a
    · exact Nat.strongRecOn
        (motive := fun k => 1 ≤ k → (m : Int) ∣ fib k → a ∣ k) k
        (fun k ih hk1 hdk => by
          rcases Nat.lt_or_ge k a with hlt | hge
          · exact absurd (hmin k hk1 hdk) (by omega)
          · rcases Nat.eq_or_lt_of_le hge with heq | hgt
            · rw [← heq]
              exact Nat.dvd_refl a
            · have hrest : (m : Int) ∣ fib (k - a) := cero_resta m a k ha1 hge hcero hdk
              obtain ⟨c, hc⟩ := ih (k - a) (by omega) (by omega) hrest
              refine ⟨c + 1, ?_⟩
              have hk' : k = (k - a) + a := by omega
              rw [hk', hc, Nat.mul_succ])
        hkpos hk
  · intro hdvd
    obtain ⟨c, rfl⟩ := hdvd
    induction c with
    | zero => exact Int.dvd_zero (m : Int)
    | succ c ih =>
        rw [Nat.mul_succ]
        rcases Nat.eq_zero_or_pos c with hc | hc
        · subst hc
          simpa using hcero
        · have hpos : 1 ≤ a * c := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
          exact cero_suma m (a * c) a hpos ih hcero

/-! ## 3. El puente con `H120` y el teorema de Wall -/

/-- **`alfa` es `a` o `2a`.**  De `a | n <=> alfa | 2n`: en `n = alfa` sale
`a | alfa`, en `n = a` sale `alfa | 2a`; con `alfa = a c` queda `c | 2`, y
`1 <= c <= 2` da `c = 1` o `c = 2`.  Sin `Nat.gcd` ni divisiones. -/
theorem aparicion_rel_rango (m a alfa : Nat) (ha1 : 1 ≤ a) (h : EsRango m a)
    (hα : EsAparicion m alfa) : alfa = a ∨ alfa = 2 * a := by
  have hcero := fun k => aparicion_cero_iff m alfa hα k
  have hdvd_a : a ∣ alfa := by
    refine (h alfa).1 ?_
    exact (hcero (2 * alfa)).2 ⟨2, by rw [Nat.mul_comm]⟩
  have hdvd_alfa : alfa ∣ 2 * a := by
    refine (hcero (2 * a)).1 ?_
    exact (h a).2 (Nat.dvd_refl a)
  obtain ⟨c, hc⟩ := hdvd_a
  have halta : 1 ≤ alfa := hα.1
  have hcpos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · rw [h0, Nat.mul_zero] at hc
      omega
    · exact hpos
  have hcdvd : c ∣ 2 := by
    obtain ⟨d, hd⟩ := hdvd_alfa
    rw [hc] at hd
    refine ⟨d, ?_⟩
    have hd2 : a * 2 = a * (c * d) := by
      rw [Nat.mul_comm a 2, hd, Nat.mul_assoc]
    exact Nat.mul_left_cancel (by omega) hd2
  have hcle : c ≤ 2 := Nat.le_of_dvd (by decide) hcdvd
  rcases Nat.lt_or_ge c 2 with hlt | hge
  · left
    have hc1 : c = 1 := by omega
    rw [hc, hc1, Nat.mul_one]
  · right
    have hc2 : c = 2 := by omega
    rw [hc, hc2, Nat.mul_comm]

/-- **El teorema de Wall.**  Para todo `m >= 3` existe el rango de aparicion
`alfa >= 1` con `m | F_k <=> alfa | k`, existe el periodo `pi <= m*m`, y

    `pi = alfa`  o  `pi = 2 alfa`  o  `pi = 4 alfa`.

  Es la dicotomia de `H120` (`pi = 2a` o `pi = 4a`) sustituyendo
  `alfa = a` o `alfa = 2a`. -/
theorem teorema_wall (m : Nat) (hm : 3 ≤ m) :
    ∃ alfa pi, EsAparicion m alfa ∧ (∀ k, (m : Int) ∣ fib k ↔ alfa ∣ k) ∧
      EsPeriodo m pi ∧ pi ≤ m * m ∧ (pi = alfa ∨ pi = 2 * alfa ∨ pi = 4 * alfa) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨a, ha, ha1⟩ := rango_incondicional m hm1
  obtain ⟨alfa, hα, -⟩ := existe_aparicion m hm1
  obtain ⟨pi, hpi, hpile⟩ := existe_periodo_pisano m hm1
  have hdic := pisano_dicotomia m a pi hm ha ha1 hpi
  have hrel := aparicion_rel_rango m a alfa ha1 ha hα
  refine ⟨alfa, pi, hα, aparicion_cero_iff m alfa hα, hpi, hpile, ?_⟩
  rcases hdic with h | h <;> rcases hrel with hr | hr <;> omega

/-! ## 4. Instancias en el kernel -/

/-- Cierra la minimalidad de `alfa` sobre un rango finito ya comprobado. -/
theorem aparicion_concreta (m a : Nat) (ha : 1 ≤ a) (hdiv : (m : Int) ∣ fib a)
    (hsmall : ∀ k, k < a → 1 ≤ k → ¬ (m : Int) ∣ fib k) : EsAparicion m a :=
  ⟨ha, hdiv, fun k hk hd => Nat.le_of_not_lt (fun hlt => hsmall k hlt hk hd)⟩

/-- `alfa(5) = 5`: `F_5 = 5` y ningun `k = 1, 2, 3, 4` da cero. -/
theorem aparicion_cinco : EsAparicion 5 5 :=
  aparicion_concreta 5 5 (by decide) (by decide) (by decide)

/-- `alfa(6) = 12`: `F_12 = 144` y ningun `k < 12` da cero modulo `6`. -/
theorem aparicion_seis : EsAparicion 6 12 :=
  aparicion_concreta 6 12 (by decide) (by decide) (by decide)

/-- `alfa(8) = 6`: `F_6 = 8` y ningun `k = 1, ..., 5` da cero modulo `8`. -/
theorem aparicion_ocho : EsAparicion 8 6 :=
  aparicion_concreta 8 6 (by decide) (by decide) (by decide)

/-- `alfa(15) = 20`: `F_20 = 6765` y ningun `k < 20` da cero modulo `15`. -/
theorem aparicion_quince : EsAparicion 15 20 :=
  aparicion_concreta 15 20 (by decide) (by decide) (by decide)

/-- `alfa(29) = 14`: `F_14 = 377` y ningun `k < 14` da cero modulo `29`. -/
theorem aparicion_veintinueve : EsAparicion 29 14 :=
  aparicion_concreta 29 14 (by decide) (by decide) (by decide)

/-- **Wall, con el periodo concreto de `H118`.**  `pi(6) = 24 = 2 * 12`,
`pi(8) = 12 = 2 * 6`, `pi(15) = 40 = 2 * 20`, `pi(29) = 14 = alfa`. -/
theorem instancias_wall :
    (EsAparicion 6 12 ∧ EsPeriodo 6 24 ∧ 24 = 2 * 12) ∧
    (EsAparicion 8 6 ∧ EsPeriodo 8 12 ∧ 12 = 2 * 6) ∧
    (EsAparicion 15 20 ∧ EsPeriodo 15 40 ∧ 40 = 2 * 20) ∧
    (EsAparicion 29 14 ∧ EsPeriodo 29 14 ∧ 14 = 14) :=
  ⟨⟨aparicion_seis, pisano_seis, by decide⟩,
    ⟨aparicion_ocho, pisano_ocho, by decide⟩,
    ⟨aparicion_quince, pisano_quince, by decide⟩,
    ⟨aparicion_veintinueve, pisano_veintinueve, by decide⟩⟩

/-- **`m = 5`, el caso en que `4 | pi`.**  `alfa(5) = 5` y el teorema de Wall
deja `pi(5) in {5, 10, 20}`. -/
theorem wall_cinco : ∃ pi, EsPeriodo 5 pi ∧ (pi = 5 ∨ pi = 2 * 5 ∨ pi = 4 * 5) := by
  obtain ⟨alfa, pi, hα, hceroiff, hpi, hpile, hdis⟩ := teorema_wall 5 (by decide)
  obtain ⟨hα1, hαcero, hmin⟩ := hα
  have halfa : alfa = 5 := by
    apply Nat.le_antisymm
    · have := hmin 5 (by decide) (by decide : (5 : Int) ∣ fib 5)
      exact this
    · exact Nat.le_of_not_lt (fun hlt =>
        absurd (aparicion_cinco.2.2 alfa (by omega) hαcero) (by omega))
  refine ⟨pi, hpi, ?_⟩
  rcases hdis with h | h | h
  · left; rw [h, halfa]
  · right; left; rw [h, halfa]
  · right; right; rw [h, halfa]

/-! ## 5. Cierre -/

/-- **Cierre H121.**  La formula de adicion, Cassini, la clausura de los ceros
bajo suma y resta, la existencia y caracterizacion de `alfa(m)`, el puente con
el rango `a` de `H120`, el teorema de Wall `pi in {alfa, 2 alfa, 4 alfa}`, y las
instancias `alfa(5) = 5`, `alfa(6) = 12`, `alfa(8) = 6`, `alfa(15) = 20`,
`alfa(29) = 14`. -/
theorem cierre_h121 :
    (∀ i d : Nat, 1 ≤ i → fib (i + d) = fib i * fib (d + 1) + fib (i - 1) * fib d) ∧
    (∀ k : Nat, 1 ≤ k → fib (k - 1) * fib (k + 1) = fib k * fib k + (-1 : Int) ^ k) ∧
    (∀ m i d : Nat, 1 ≤ i → (m : Int) ∣ fib i → (m : Int) ∣ fib d →
      (m : Int) ∣ fib (i + d)) ∧
    (∀ m i j : Nat, 1 ≤ i → i ≤ j → (m : Int) ∣ fib i → (m : Int) ∣ fib j →
      (m : Int) ∣ fib (j - i)) ∧
    (∀ m : Nat, 1 ≤ m → ∃ a, EsAparicion m a ∧ a ≤ m * m) ∧
    (∀ m a : Nat, EsAparicion m a → ∀ k : Nat, (m : Int) ∣ fib k ↔ a ∣ k) ∧
    (∀ m a alfa : Nat, 1 ≤ a → EsRango m a → EsAparicion m alfa →
      (alfa = a ∨ alfa = 2 * a)) ∧
    (∀ m : Nat, 3 ≤ m → ∃ alfa pi, EsAparicion m alfa ∧
      (∀ k, (m : Int) ∣ fib k ↔ alfa ∣ k) ∧ EsPeriodo m pi ∧ pi ≤ m * m ∧
      (pi = alfa ∨ pi = 2 * alfa ∨ pi = 4 * alfa)) ∧
    (∃ pi, EsPeriodo 5 pi ∧ (pi = 5 ∨ pi = 2 * 5 ∨ pi = 4 * 5)) ∧
    (EsAparicion 6 12 ∧ EsPeriodo 6 24 ∧ 24 = 2 * 12) ∧
    (EsAparicion 8 6 ∧ EsPeriodo 8 12 ∧ 12 = 2 * 6) ∧
    (EsAparicion 15 20 ∧ EsPeriodo 15 40 ∧ 40 = 2 * 20) ∧
    (EsAparicion 29 14 ∧ EsPeriodo 29 14 ∧ 14 = 14) :=
  ⟨fib_adicion, cassini, cero_suma, cero_resta, existe_aparicion,
    fun m a ha k => aparicion_cero_iff m a ha k, aparicion_rel_rango, teorema_wall,
    wall_cinco, instancias_wall.1, instancias_wall.2.1, instancias_wall.2.2.1,
    instancias_wall.2.2.2⟩

end AparicionPisanoH121
