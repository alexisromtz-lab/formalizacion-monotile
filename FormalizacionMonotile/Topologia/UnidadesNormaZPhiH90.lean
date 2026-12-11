import FormalizacionMonotile.Topologia.PuenteOrdenImparH89

/-!
  H90: las unidades de `Z[phi]/(q^k)` — paso de Hensel y norma aurea.

  H86--H89 midieron el **orden de un elemento** modulo `q^k`: el levantamiento
  binomial, la escalera de valoracion y el escalon exacto `ord (k+1) = q ord k`.
  Todo eso presupone que el elemento es una unidad; nunca se pregunto **que
  elementos lo son**.  Este modulo cambia de sujeto: estudia el criterio de
  unidad modulo `q^k`, sin orden, sin primalidad y sin medir nada.

  ## 1. El paso de Hensel por duplicacion de modulo

  `EsUnidadMod m u` dice que existe `v` con `u v = 1 (mod m)`.  El paso central
  es de **duplicacion**: de una unidad modulo `m` se construye una unidad
  modulo `m * m`, y el inverso se escribe a mano.  Si `u v = 1 + m g`, entonces

      u (v (1 - m g)) = (1 + m g)(1 - m g) = 1 - m^2 g^2 = 1   (mod m^2)

  (`paso_hensel_unidad`, con el producto de desplazamientos
  `producto_desplazado`: `(1 + s x)(1 + t x) = 1 + (s+t) x + st x^2`).  No hay
  teorema de Hensel abstracto ni completitud: es una cuenta de anillo con el
  inverso explicito `v (1 - m g)`.

  Al duplicar el modulo se pasa por `m, m^2, m^4, ...`; como `k <= 2^k`
  (`le_dos_pot`), en `k` pasos se alcanza `q^(2^k)`, que es multiplo de `q^k`, y
  basta debilitar (`unidad_mod_menor`).  El resultado es el criterio

      u es unidad mod q^k   <==>   u es unidad mod q        (k >= 1)

  (`unidad_nivel_iff`): la unidad no se pierde ni se gana al subir la torre.
  Es el analogo, para unidades, de lo que H89 hizo para el orden; pero aqui no
  interviene ningun primo y el enunciado vale para todo `q`.

  ## 2. La conjugacion y la norma

  `conj (a + b phi) = (a + b) - b phi` es la conjugacion de `Q(sqrt 5)`
  escrita en la base `1, phi` (el conjugado de `phi` es `1 - phi`).  La norma
  es `N(a + b phi) = a^2 + a b - b^2`, y se caracteriza por

      x * conj x = N(x) * 1                      (mul_conj)

  De ahi `N(xy) = N(x) N(y)` (`norma_mul`), que se prueba sin desarrollar la
  identidad cuartica: se aplica `mul_conj` a `x`, a `y` y a `xy`, y se compara
  en la componente racional (`esc_uno_inj`), porque `esc s uno` solo tiene
  componente `re = s`.

  ## 3. Unidades de norma invertible

  `unidad_de_norma_inv`: si `N(u) = 1` o `N(u) = -1`, entonces `u` es unidad
  **en todo modulo**, con inverso `N(u) * conj u` (porque
  `N(u) * N(u) = 1` en los dos casos).  De ahi `unidad_torre_de_norma_inv`: las
  unidades de `Z[phi]` lo siguen siendo en cada `Z[phi]/(q^k)`.

  `norma_inv_de_unidad` es la vuelta parcial: si `u` es unidad modulo `m`, la
  congruencia se conjuga y se multiplica consigo misma, y sale

      N(u) * N(v) = 1   (mod m),

  es decir, `N(u)` es invertible modulo `m` **aunque no sea `+1` ni `-1`**.  Ese
  es el criterio real: `3 + phi` tiene norma `11` y es unidad modulo `13` porque
  `11` es invertible modulo `13`, no porque su norma sea `1`.

  ## 4. La obstruccion: un primo que divide a la norma

  El reciproco de `norma_inv_de_unidad` da la obstruccion
  `no_unidad_torre_de_dvd_norma`: si `q` divide a `N(u)` (con `1 < q`), `u` no
  es unidad modulo `q^k` para ningun `k >= 1`.  Si lo fuera, `q` dividiria a
  `N(u) N(v) - 1` y a `N(u) N(v)`, luego a `1`, imposible con `q >= 2`.  No se
  usa primalidad de `q`: solo que `q` no divide a `1`.

  ## 5. Testigos concretos

  - `phi` es unidad en todo nivel (`phi_unidad_torre`), porque `N(phi) = -1`.
  - `3 + phi` es unidad modulo `13` (`tres_mas_phi_unidad_trece`), con inverso
    explicito: `(3 + phi)(24 - 6 phi) = 66 = 1 + 5 * 13`; su norma es `11`, que
    es invertible modulo `13` (`11 * 6 = 66 = 1 + 5 * 13`).
  - `3 + phi` **no** es unidad modulo `11` (`tres_mas_phi_no_unidad_once`),
    porque `11 = N(3 + phi)`.
  - `pi5 = 2 phi - 1` no es unidad modulo `5^k` para ningun `k >= 1`
    (`pi5_no_unidad_torre`), porque `N(pi5) = -5 = -pi5^2`: es la ramificacion
    de H87 leida en la norma.

  ## Lo que estos teoremas son y lo que no son

  Lo que queda probado: el criterio de unidad modulo `q^k` es el de modulo `q`
  (Hensel por duplicacion, sin primalidad), la norma multiplica, `N(u)` es
  invertible modulo `m` en cuanto `u` es unidad, y `N(u) = +-1` basta para ser
  unidad en toda la torre.  Lo que **no** queda probado, y no se insinua:

  - que el reciproco general de `norma_inv_de_unidad` valga: si `N(u)` es
    invertible modulo `m`, ¿es `u` unidad modulo `m`?  Aqui solo se prueba el
    caso `N(u) = +-1` (`unidad_de_norma_inv`); el caso `N(u) = 11` modulo `13`
    se comprueba con un testigo, no con un teorema general,
  - que el grupo de unidades de `Z[phi]/(q^k)` tenga el orden que H81 mide, ni
    que el orden de una unidad siga la escalera de H84: eso sigue siendo
    medicion,
  - que `Z[phi]/(q^k)` sea finito o que `EsUnidadMod` coincida con la
    invertibilidad en el anillo cociente: `EsUnidadMod` es una congruencia
    explicita con inverso testigo, no una teoria de ideales.
-/

set_option maxHeartbeats 1000000

namespace UnidadesNormaZPhiH90

open LevantamientoBinomialH86
open BaseImparRamificacionH87
open EscaleraImparH88
open PuenteOrdenImparH89

/-! ## 1. El criterio de unidad y el paso de Hensel -/

/-- `u` es una unidad modulo `m`: existe `v` con `u v = 1 (mod m)`.  Es una
congruencia con inverso testigo, no la invertibilidad en un anillo cociente: el
modulo es `Nat` porque `CongZPhi` lo toma asi. -/
def EsUnidadMod (m : Nat) (u : ZPhi) : Prop :=
  ∃ v : ZPhi, CongZPhi m (u ⊠ v) uno

/-- Debilitar el modulo conserva la unidad: si `d | m`, una unidad modulo `m` lo
es modulo `d`.  Es el unico paso que baja la torre. -/
theorem unidad_mod_menor (d m : Nat) (u : ZPhi) (h : EsUnidadMod m u)
    (hdiv : (d : Int) ∣ (m : Int)) : EsUnidadMod d u := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, cong_mod_menor d m _ _ hv hdiv⟩

/-- **El producto de dos desplazamientos.**  `(1 + s x)(1 + t x) = 1 + (s+t) x +
s t x^2`.  Es la identidad que convierte la correccion de Hensel en una cuenta
cerrada: con `t = -s` el termino lineal se anula y el error es `-s^2 x^2`. -/
theorem producto_desplazado (s t : Int) (x : ZPhi) :
    (uno ⊞ esc s x) ⊠ (uno ⊞ esc t x) =
      (uno ⊞ esc (s + t) x) ⊞ esc (s * t) (cuad x) := by
  zphi

/-- **El paso de Hensel, por duplicacion de modulo.**  De una unidad modulo `m`
se construye una unidad modulo `m * m`.  Si `u v = 1 + m g`, el inverso nuevo es
`v (1 - m g)`: el producto da `1 - m^2 g^2`, que es `1` modulo `m^2` porque
`m^2 | m^2 g^2`.  No se usa primalidad ni completitud. -/
theorem paso_hensel_unidad (m : Nat) (u : ZPhi) (h : EsUnidadMod m u) :
    EsUnidadMod (m * m) u := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨g, hg⟩ := eq_of_cong m (u ⊠ v) uno hv
  refine ⟨v ⊠ (uno ⊞ esc (-(m : Int)) g), ?_⟩
  rw [← por_assoc, hg, producto_desplazado]
  have h0 : esc ((m : Int) + (-(m : Int))) g = cero := by
    rw [show (m : Int) + -(m : Int) = 0 from by omega, esc_cero]
  rw [h0, mas_cero]
  have hdvd : ((m * m : Nat) : Int) ∣ ((m : Int) * (-(m : Int))) := by
    refine ⟨-1, ?_⟩
    simp only [Int.natCast_mul, Int.mul_neg, Int.mul_one]
  have hz : CongZPhi (m * m) (esc ((m : Int) * (-(m : Int))) (cuad g)) cero :=
    cong_esc_cero (m * m) _ _ hdvd
  have hone : CongZPhi (m * m) (uno ⊞ esc ((m : Int) * (-(m : Int))) (cuad g)) uno := by
    have hh := cong_mas (m * m) uno uno
      (esc ((m : Int) * (-(m : Int))) (cuad g)) cero (cong_refl _ _) hz
    rwa [mas_cero] at hh
  exact hone

/-- `q` divide a `q^k` para `k >= 1`. -/
theorem dvd_pot_self (q k : Nat) (hk : 1 ≤ k) : q ∣ q ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.pow_succ]
  exact ⟨q ^ j, Nat.mul_comm _ _⟩

/-- Si `a <= b`, entonces `q^a` divide a `q^b`. -/
theorem pot_dvd_pot_of_le (q a b : Nat) (h : a ≤ b) : q ^ a ∣ q ^ b := by
  refine ⟨q ^ (b - a), ?_⟩
  rw [Nat.mul_comm, ← Nat.pow_add, Nat.sub_add_cancel h]

/-- La division en `Nat` vista en `Int`, con el testigo escrito a mano: no se
usa `Int.natCast_dvd_natCast`, que arrastra `Classical.choice` al kernel. -/
theorem cast_dvd (a b : Nat) (h : a ∣ b) : (a : Int) ∣ (b : Int) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨(c : Int), (Int.natCast_mul a c).symm⟩

/-- **La unidad sube la torre duplicando.**  De una unidad modulo `q` se obtiene
una unidad modulo `q^(2^j)` en `j` pasos de Hensel. -/
theorem unidad_pot_dos (q : Nat) (u : ZPhi) (j : Nat) (h : EsUnidadMod q u) :
    EsUnidadMod (q ^ (2 ^ j)) u := by
  induction j with
  | zero =>
      rw [Nat.pow_zero, Nat.pow_one]
      exact h
  | succ j ih =>
      have hmod : q ^ (2 ^ (j + 1)) = q ^ (2 ^ j) * q ^ (2 ^ j) := by
        have hexp : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
          rw [Nat.pow_succ]
          omega
        rw [hexp, Nat.pow_add]
      rw [hmod]
      exact paso_hensel_unidad (q ^ (2 ^ j)) u ih

/-- `k` no supera a `2^k`: en `k` duplicaciones el modulo `q^(2^k)` ya cubre
`q^k`. -/
theorem le_dos_pot : ∀ k : Nat, k ≤ 2 ^ k
  | 0 => Nat.zero_le (2 ^ 0)
  | k + 1 => by
      have hpos : 0 < 2 ^ k := Nat.pow_pos (a := 2) (n := k) (by decide)
      have ih : k ≤ 2 ^ k := le_dos_pot k
      rw [Nat.pow_succ]
      omega

/-- **El criterio de unidad no cambia al subir la torre.**  Para `k >= 1`,

    `u` es unidad mod `q^k`  <==>  `u` es unidad mod `q`.

La ida debilita `q^k` a `q`; la vuelta duplica el modulo `k` veces hasta
`q^(2^k)`, que es multiplo de `q^k`, y debilita.  Vale para todo `q`: no se usa
primalidad ni existencia de orden. -/
theorem unidad_nivel_iff (q k : Nat) (hk : 1 ≤ k) (u : ZPhi) :
    EsUnidadMod (q ^ k) u ↔ EsUnidadMod q u := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, cong_mod_menor q (q ^ k) _ _ hv
      (cast_dvd q (q ^ k) (dvd_pot_self q k hk))⟩
  · intro h
    obtain ⟨v, hv⟩ := unidad_pot_dos q u k h
    exact ⟨v, cong_mod_menor (q ^ k) (q ^ (2 ^ k)) _ _ hv
      (cast_dvd (q ^ k) (q ^ (2 ^ k))
        (pot_dvd_pot_of_le q k (2 ^ k) (le_dos_pot k)))⟩

/-! ## 2. La conjugacion y la norma -/

/-- El conjugado de `a + b phi` es `a + b phi' = (a + b) - b phi`, porque
`phi' = 1 - phi` es la otra raiz de `X^2 = X + 1`. -/
def conj (x : ZPhi) : ZPhi := ⟨x.re + x.im, -x.im⟩

/-- La norma `N(a + b phi) = a^2 + a b - b^2 = (a + b phi)(a + b phi')`.  Es un
entero, no un elemento del anillo: por eso la unidad se lee en `Int`. -/
def norma (x : ZPhi) : Int := x.re * x.re + x.re * x.im - x.im * x.im

/-- Normalizador para igualdades de `ZPhi` que incluyen signos y la
conjugacion: despliega, distribuye, ordena productos y cierra con `omega`.
Es `zphi` mas `Int.mul_neg`, `Int.neg_mul` y las definiciones `conj`/`norma`,
que `zphi` no conoce. -/
macro "zphi_neg" : tactic =>
  `(tactic|
    (ext <;>
      simp only [por, mas, esc, cuad, conj, norma, uno, cero, Int.mul_add,
        Int.add_mul, Int.neg_mul, Int.mul_neg, Int.mul_one, Int.one_mul,
        Int.mul_zero, Int.zero_mul, Int.mul_assoc, Int.mul_comm,
        Int.mul_left_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm,
        Int.add_zero, Int.zero_add] <;>
      omega))

/-- La conjugacion fija al `1`. -/
theorem conj_uno : conj uno = uno := by
  zphi_neg

/-- La conjugacion respeta la suma. -/
theorem conj_mas (x y : ZPhi) : conj (x ⊞ y) = conj x ⊞ conj y := by
  zphi_neg

/-- La conjugacion respeta el producto: es un homomorfismo de anillo. -/
theorem conj_por (x y : ZPhi) : conj (x ⊠ y) = conj x ⊠ conj y := by
  zphi_neg

/-- La conjugacion respeta la congruencia: es un homomorfismo que conserva la
division componente a componente. -/
theorem cong_conj (m : Nat) (x y : ZPhi) (h : CongZPhi m x y) :
    CongZPhi m (conj x) (conj y) := by
  obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩ := h
  refine ⟨⟨c1 + c2, ?_⟩, ⟨-c2, ?_⟩⟩
  · show x.re + x.im - (y.re + y.im) = (m : Int) * (c1 + c2)
    rw [Int.mul_add]
    omega
  · show -x.im - -y.im = (m : Int) * (-c2)
    rw [Int.mul_neg]
    omega

/-- **`x` por su conjugado es la norma.**  `x conj x = N(x) * 1`: la parte
irracional se cancela (`phi + phi' = 1`, `phi phi' = -1`) y solo queda el
entero `N(x)`. -/
theorem mul_conj (x : ZPhi) : x ⊠ conj x = esc (norma x) uno := by
  zphi_neg

/-- `esc s uno` solo tiene componente racional: comparar esas componentes es
comparar los enteros `s`.  Es lo que evita desarrollar la identidad cuartica de
`norma_mul`. -/
theorem esc_uno_inj (s t : Int) (h : esc s uno = esc t uno) : s = t := by
  have := congrArg ZPhi.re h
  simpa only [esc, uno, Int.mul_one] using this

/-- **La norma es multiplicativa.**  Se aplica `mul_conj` a `x`, a `y` y a
`x y`, se usa `conj_por` y se compara la componente racional con `esc_uno_inj`:
no se desarrolla la identidad de grado 4. -/
theorem norma_mul (x y : ZPhi) : norma (x ⊠ y) = norma x * norma y := by
  apply esc_uno_inj
  have h : esc (norma (x ⊠ y)) uno = esc (norma x * norma y) uno := by
    rw [← mul_conj (x ⊠ y), conj_por]
    calc (x ⊠ y) ⊠ (conj x ⊠ conj y)
        = x ⊠ (y ⊠ (conj x ⊠ conj y)) := por_assoc _ _ _
      _ = x ⊠ ((y ⊠ conj x) ⊠ conj y) := by rw [por_assoc]
      _ = x ⊠ ((conj x ⊠ y) ⊠ conj y) := by rw [por_comm y (conj x)]
      _ = x ⊠ (conj x ⊠ (y ⊠ conj y)) := by rw [por_assoc]
      _ = (x ⊠ conj x) ⊠ (y ⊠ conj y) := by rw [← por_assoc]
      _ = esc (norma x * norma y) uno := by
            rw [mul_conj x, mul_conj y, esc_por_esc, por_uno]
  exact h

/-! ## 3. Unidades de norma invertible -/

/-- **Norma `+-1` da unidad en todo modulo.**  El inverso es `N(u) * conj u`:
multiplicando, `u (N(u) conj u) = N(u)(u conj u) = N(u)^2 * 1 = 1`.  Vale en
cualquier modulo porque la igualdad es exacta. -/
theorem unidad_de_norma_inv (u : ZPhi) (h : norma u = 1 ∨ norma u = -1) (m : Nat) :
    EsUnidadMod m u := by
  refine ⟨esc (norma u) (conj u), ?_⟩
  have hone : u ⊠ esc (norma u) (conj u) = uno := by
    rw [esc_uno_por (norma u) (conj u), ← por_assoc, mul_conj,
      ← esc_uno_por (norma u) (esc (norma u) uno), esc_comp]
    have hsq : norma u * norma u = 1 := by
      rcases h with h | h <;> rw [h] <;> decide
    rw [hsq, esc_uno]
  rw [hone]
  exact cong_refl m uno

/-- **Las unidades de norma `+-1` sobreviven la torre entera.**  Es
`unidad_de_norma_inv` en el modulo `q^k`: `phi` es el caso `N = -1`. -/
theorem unidad_torre_de_norma_inv (q k : Nat) (u : ZPhi)
    (h : norma u = 1 ∨ norma u = -1) : EsUnidadMod (q ^ k) u :=
  unidad_de_norma_inv u h (q ^ k)

/-- **De una unidad sale una norma invertible.**  Si `u v = 1 (mod m)`, se
conjuga la congruencia (`cong_conj`, `conj_por`) y se multiplica por la
original: `N(u) N(v) = 1 (mod m)`.  Es la direccion que no pide `N(u) = +-1`:
`N(u)` solo tiene que ser invertible modulo `m`. -/
theorem norma_inv_de_unidad (m : Nat) (u : ZPhi) (h : EsUnidadMod m u) :
    ∃ n : Int, (m : Int) ∣ norma u * n - 1 := by
  obtain ⟨v, hv⟩ := h
  have hconj : CongZPhi m (conj (u ⊠ v)) uno := by
    have hh := cong_conj m (u ⊠ v) uno hv
    rwa [conj_uno] at hh
  rw [conj_por] at hconj
  have hprod : CongZPhi m ((u ⊠ v) ⊠ (conj u ⊠ conj v)) uno := by
    have hh := cong_por m (u ⊠ v) uno (conj u ⊠ conj v) uno hv hconj
    rwa [uno_por] at hh
  have hreord : (u ⊠ v) ⊠ (conj u ⊠ conj v) = esc (norma u * norma v) uno := by
    calc (u ⊠ v) ⊠ (conj u ⊠ conj v)
        = u ⊠ (v ⊠ (conj u ⊠ conj v)) := por_assoc _ _ _
      _ = u ⊠ ((v ⊠ conj u) ⊠ conj v) := by rw [por_assoc]
      _ = u ⊠ ((conj u ⊠ v) ⊠ conj v) := by rw [por_comm v (conj u)]
      _ = u ⊠ (conj u ⊠ (v ⊠ conj v)) := by rw [por_assoc]
      _ = (u ⊠ conj u) ⊠ (v ⊠ conj v) := by rw [← por_assoc]
      _ = esc (norma u * norma v) uno := by
            rw [mul_conj u, mul_conj v, esc_por_esc, por_uno]
  rw [hreord] at hprod
  refine ⟨norma v, ?_⟩
  simpa only [esc, uno, Int.mul_one] using hprod.1

/-! ## 4. La obstruccion: un divisor de la norma -/

/-- Ningun `q >= 2` divide a `1` en `Int`.  Se baja a `Nat` con `natAbs` para
usar `Nat.dvd_one`, sin invocar `Classical.choice`. -/
theorem no_dvd_uno (q : Nat) (hq : 1 < q) : ¬ ((q : Int) ∣ (1 : Int)) := by
  rintro ⟨c, hc⟩
  have h : q ∣ 1 := by
    refine ⟨c.natAbs, ?_⟩
    have hh := congrArg Int.natAbs hc
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_one] using hh
  have hq1 : q = 1 := Nat.dvd_one.mp h
  omega

/-- **La obstruccion por la norma.**  Si `q` (con `1 < q`) divide a `N(u)`,
entonces `u` no es unidad modulo `q^k` para ningun `k >= 1`: serlo daria
`N(u) N(v) = 1 (mod q^k)`, y como `q | q^k` y `q | N(u)`, dividiria a `1`.
No hace falta que `q` sea primo, solo que no sea `1`; el caso ramificado
`pi5` es `q = 5`, `N(pi5) = -5`. -/
theorem no_unidad_torre_de_dvd_norma (q k : Nat) (hq : 1 < q) (hk : 1 ≤ k)
    (u : ZPhi) (hdvd : (q : Int) ∣ norma u) : ¬ EsUnidadMod (q ^ k) u := by
  intro hun
  obtain ⟨n, hn⟩ := norma_inv_de_unidad (q ^ k) u hun
  have hqk : (q : Int) ∣ ((q ^ k : Nat) : Int) :=
    cast_dvd q (q ^ k) (dvd_pot_self q k hk)
  have h1 : (q : Int) ∣ norma u * n - 1 := Int.dvd_trans hqk hn
  have h2 : (q : Int) ∣ norma u * n := by
    obtain ⟨c, hc⟩ := hdvd
    exact ⟨c * n, by rw [hc, Int.mul_assoc]⟩
  have h3 : (q : Int) ∣ norma u * n - (norma u * n - 1) := Int.dvd_sub h2 h1
  have h4 : (q : Int) ∣ (1 : Int) := by
    rwa [show norma u * n - (norma u * n - 1) = (1 : Int) from by omega] at h3
  exact no_dvd_uno q hq h4

/-! ## 5. Testigos concretos -/

/-- `phi` es unidad en todo nivel de toda torre: su norma es `-1`. -/
theorem phi_unidad_torre (q k : Nat) : EsUnidadMod (q ^ k) phi :=
  unidad_torre_de_norma_inv q k phi (Or.inr (by decide))

/-- **`3 + phi` es unidad modulo `13`.**  Su norma es `11`, que no es `+-1`
pero si es invertible modulo `13`: `11 * 6 = 66 = 1 + 5 * 13`.  El inverso
explicito es `6 (4 - phi) = 24 - 6 phi`, y el producto es `66 = 1 (mod 13)`.
Este testigo muestra que el criterio de unidad no es «norma `+-1`». -/
theorem tres_mas_phi_unidad_trece : EsUnidadMod 13 (⟨3, 1⟩ : ZPhi) :=
  ⟨⟨24, -6⟩, ⟨⟨5, by decide⟩, ⟨0, by decide⟩⟩⟩

/-- **`3 + phi` no es unidad modulo `11`.**  Su norma es exactamente `11`, asi
que `11` divide a la norma y `no_unidad_torre_de_dvd_norma` se aplica en
`k = 1`. -/
theorem tres_mas_phi_no_unidad_once : ¬ EsUnidadMod 11 (⟨3, 1⟩ : ZPhi) :=
  no_unidad_torre_de_dvd_norma 11 1 (by decide) (by decide) ⟨3, 1⟩ ⟨1, by decide⟩

/-- **`pi5` no es unidad en ningun nivel de la torre de `5`.**  Es la
ramificacion de H87 leida en la norma: `N(2 phi - 1) = -5`, y `5` divide a la
norma, asi que la obstruccion vale en todo `k >= 1`. -/
theorem pi5_no_unidad_torre (k : Nat) (hk : 1 ≤ k) : ¬ EsUnidadMod (5 ^ k) pi5 :=
  no_unidad_torre_de_dvd_norma 5 k (by decide) hk pi5 ⟨-1, by decide⟩

end UnidadesNormaZPhiH90
