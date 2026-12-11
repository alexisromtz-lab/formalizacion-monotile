import FormalizacionMonotile.Topologia.UnidadesNormaZPhiH90

/-!
  H91: el criterio exacto de unidad, la lectura mod 5 y la escalera desde la
  profundidad del defecto.

  H90 probo que **si** `u` es unidad modulo `m`, entonces `N(u)` es invertible
  modulo `m` (`norma_inv_de_unidad`), y dejo abierto el reciproco.  Este modulo
  cierra el criterio en las dos direcciones, lee el caso ramificado `q = 5` en
  una sola forma lineal, y sustituye el dato medido `hbase` de H89 por un
  invariante canonico: la profundidad `s` del defecto en `k = 1`.

  ## 1. El criterio exacto: la norma decide la unidad

  El reciproco de `norma_inv_de_unidad` no necesita Hensel ni primalidad: si
  `m` divide a `N(u) n - 1`, el inverso se escribe a mano,

      v = n * conj(u),

  porque `u (n conj u) = n (u conj u) = n N(u) * 1 = 1 (mod m)`.  El criterio
  queda entonces como una equivalencia

      u es unidad mod m   <==>   existe n con  m | N(u) n - 1

  (`unidad_iff_norma_inv`).  Encadenado con `unidad_nivel_iff` de H90 —la
  unidad sube la torre entera— sale la forma local

      u es unidad mod q^k   <==>   N(u) es invertible mod q,

  (`unidad_torre_iff_base_norma`, para `k >= 1`).  Aqui esta el matiz que no
  conviene perder: la equivalencia **no** viene de que `N(u)` sea invertible
  modulo `q^k` (eso seria falso con `q` compuesto), sino de que la cantidad de
  la izquierda no depende de `k` (H90) y de que el criterio en el nivel 1 solo
  pide invertibilidad modulo `q`.

  ## 2. La lectura mod 5: la ramificacion en una forma lineal

  `chi5 (a + b phi) = a + 3 b` es la reduccion modulo el ideal ramificado
  `pi5 = 2 phi - 1`: como `2 phi = 1 (mod 5)`, se tiene `phi = 3 (mod pi5)`, y
  `chi5 (pi5) = 5`.  El morfismo es multiplicativo modulo 5 (`chi5_mul`) y la
  norma es su cuadrado:

      N(u) = chi5(u)^2   (mod 5)                    (norma_cinco_cuadrado)

  con testigo explicito `N(a + b phi) - (a + 3 b)^2 = -5 b (a + 2 b)`.  De ahi
  `5 | N(u)` si y solo si `5 | chi5(u)` (`cinco_dvd_norma_iff_linea`): el lugar
  de ceros de la norma modulo 5 es **una recta** (5 de los 25 residuos), no dos
  rectas ni un punto.  Eso es exactamente `U(5) = 25 - 5 = 20` frente a
  `24 = 5^2 - 1` del caso inerte, y es la cara aritmetica de `c_5 = 1` de H87.
  Combinado con el criterio, la obstruccion en toda la torre es lineal:

      u no es unidad mod 5^k  <==>  5 | u.re + 3 u.im.

  El paso auxiliar `5 | c^2 ==> 5 | c` se prueba con `emod` y cinco casos, sin
  `Classical.choice` ni `native_decide`.

  ## 3. La escalera desde la profundidad `s`

  H89 midio el defecto en `k = 1` (`hbase`): `u^(ord 1) = 1 + q alpha` con
  `alpha` primitivo.  Pero el defecto puede ser mas profundo: si
  `u^(ord 1) = 1 + q^s alpha` con `alpha` no nulo modulo `q`, el orden **no
  sube** durante los primeros `s` niveles (`ord_constante_hasta_s`) y despues
  arranca la escalera geometrica.  Con `s` como dato (`ProfundidadDefecto`),
  una sola formula cubre la meseta y el ascenso:

      ord k = ord 1 * q^(k - s)         (k >= 1, q impar),

  donde la resta truncada de `Nat` hace `k - s = 0` en la meseta
  (`escalera_desde_profundidad`).  La prueba no mide nada nuevo: usa
  `hesc_desde_nivel`, que es `hesc_desde_base` de H89 con la base corrida a
  cualquier nivel `k0 >= 1`, y `periodo_escalera_desde` de H84.  El caso `q = 2`
  queda fuera a proposito: ahi el primer escalon puede ser plano (Artin--
  Schreier, `meseta_ocho` de H86), y el desplazamiento es `max (s, 2)`;
  incluirlo aqui exigiria volver a medir.

  ## Lo que estos teoremas son y lo que no son

  Lo que queda probado: el criterio de unidad por la norma es una equivalencia
  exacta; el caso `5` se reduce a una congruencia lineal; y la escalera de H84
  arranca en la profundidad `s` del defecto sin volver a medir en cada nivel.
  Lo que **no** queda probado, y no se insinua:

  - que el orden `ord k` exista ni que `Z[phi]/(q^k)` sea finito: sigue
    entrando como dato (`EsOrdenMod`, `hord`),
  - que `s` sea la profundidad de una `u` concreta: es un dato explicito
    (`ProfundidadDefecto`), verificable a mano pero no un teorema sobre `u`
    arbitraria,
  - el conteo `|U(q^k)| = U(q) q^(2(k-1))` con `U(q) = q^2 - 1`, `(q-1)^2` o
    `20` segun el simbolo de Legendre `(5/q)`: eso sigue siendo medicion y
    requiere cardinalidades finitas y reciprocidad cuadratica, que este
    toolchain no trae,
  - el caso `q = 2`: la meseta 2-adica de H86 no se toca.
-/

set_option maxHeartbeats 1000000

namespace CriterioNormaProfundidadH91

open LevantamientoBinomialH86
open BaseImparRamificacionH87
open EscaleraImparH88
open PuenteOrdenImparH89
open TorreAfinH84
open UnidadesNormaZPhiH90
open AnatomiaColisionesH76

/-! ## 1. El criterio exacto: la norma decide la unidad -/

/-- **De norma invertible sale unidad.**  Si `m | N(u) n - 1`, el inverso es
`n * conj u`: multiplicando, `u (n conj u) = n (u conj u) = n N(u) * 1`, que es
`1` modulo `m` por hipotesis.  Es el reciproco de `norma_inv_de_unidad` de H90 y
no usa primalidad, ni Hensel, ni que el anillo cociente sea finito. -/
theorem unidad_de_norma_coprima (m : Nat) (u : ZPhi) (n : Int)
    (h : (m : Int) ∣ norma u * n - 1) : EsUnidadMod m u := by
  obtain ⟨c, hc⟩ := h
  have hprod : u ⊠ esc n (conj u) = esc (norma u * n) uno := by
    rw [esc_uno_por n (conj u), ← por_assoc, mul_conj, esc_por_esc, uno_por]
  refine ⟨esc n (conj u), ⟨⟨c, ?_⟩, ⟨0, ?_⟩⟩⟩
  · rw [hprod]
    show (esc (norma u * n) uno).re - uno.re = (m : Int) * c
    simp only [esc, uno, Int.mul_one]
    exact hc
  · rw [hprod]
    show (esc (norma u * n) uno).im - uno.im = (m : Int) * 0
    simp only [esc, uno, Int.mul_zero, Int.sub_zero]

/-- **El criterio de unidad por la norma, en las dos direcciones.**

    `u` es unidad mod `m`  <==>  existe `n` con `m | N(u) n - 1`.

La ida es `norma_inv_de_unidad` (H90), la vuelta es
`unidad_de_norma_coprima`.  No se pide `N(u) = +-1`: `3 + phi` es unidad modulo
`13` porque `11 * 6 = 1 (mod 13)`, no porque su norma sea una unidad de `Z`. -/
theorem unidad_iff_norma_inv (m : Nat) (u : ZPhi) :
    EsUnidadMod m u ↔ ∃ n : Int, (m : Int) ∣ norma u * n - 1 :=
  ⟨norma_inv_de_unidad m u, fun ⟨n, hn⟩ => unidad_de_norma_coprima m u n hn⟩

/-- **La unidad en la torre se decide en la base.**  Para `k >= 1`,

    `u` es unidad mod `q^k`  <==>  existe `n` con `q | N(u) n - 1`.

Es `unidad_nivel_iff` de H90 (la unidad no cambia al subir la torre) compuesta
con el criterio en el nivel `k = 1`.  La equivalencia vale para todo `q`, sin
primalidad: lo que se pide es la invertibilidad de `N(u)` modulo `q`, no modulo
`q^k`. -/
theorem unidad_torre_iff_base_norma (q k : Nat) (hk : 1 ≤ k) (u : ZPhi) :
    EsUnidadMod (q ^ k) u ↔ ∃ n : Int, (q : Int) ∣ norma u * n - 1 := by
  rw [unidad_nivel_iff q k hk u]
  exact unidad_iff_norma_inv q u

/-- El criterio aplicado al testigo de H90: `3 + phi` es unidad modulo `13`
porque `11 * 6 - 1 = 65` es multiplo de `13`.  Antes habia que exhibir el
inverso `24 - 6 phi`; ahora lo construye el criterio. -/
theorem tres_mas_phi_unidad_trece_criterio : EsUnidadMod 13 (⟨3, 1⟩ : ZPhi) :=
  (unidad_iff_norma_inv 13 ⟨3, 1⟩).2 ⟨6, ⟨5, by decide⟩⟩

/-! ## 2. La lectura mod 5: la ramificacion en una forma lineal -/

/-- La reduccion modulo el ideal ramificado `pi5 = 2 phi - 1`: `chi5 (a + b phi)
= a + 3 b`, porque `phi = 3 (mod pi5)` (`2 phi = 1` y `2 * 3 = 1` modulo 5).
Es un entero, no un elemento del anillo, y solo es multiplicativa modulo 5. -/
def chi5 (x : ZPhi) : Int := x.re + 3 * x.im

/-- `chi5` fija al `1`. -/
theorem chi5_uno : chi5 uno = 1 := by decide

/-- `chi5` respeta la suma: es `Int`-lineal, sin modulo. -/
theorem chi5_mas (x y : ZPhi) : chi5 (x ⊞ y) = chi5 x + chi5 y := by
  simp only [chi5, mas]
  omega

/-- `a (3 d) = 3 (a d)`: el factor constante sale fuera del monomio.  Es el
normalizador que `omega` no hace solo en este toolchain (no hay `ring`). -/
theorem tres_sale (a d : Int) : a * (3 * d) = 3 * (a * d) := by
  rw [← Int.mul_assoc, Int.mul_comm a 3, Int.mul_assoc]

/-- `(3 b)(3 d) = 9 (b d)`: los dos factores constantes se juntan. -/
theorem tres_tres (b d : Int) : (3 * b) * (3 * d) = 9 * (b * d) := by
  rw [Int.mul_assoc, ← Int.mul_assoc b 3 d, Int.mul_comm b 3, Int.mul_assoc 3 b d,
    ← Int.mul_assoc 3 3 (b * d), show (3 : Int) * 3 = 9 from by decide]

/-- **`chi5` es multiplicativa modulo 5.**  El residuo es exactamente
`-5 b d`: al desarrollar, `chi5 (x y) - chi5 x chi5 y = -(5 x.im y.im)`.  Es la
razon de que la norma sea un cuadrado perfecto modulo 5. -/
theorem chi5_mul (x y : ZPhi) :
    (5 : Int) ∣ chi5 (x ⊠ y) - chi5 x * chi5 y := by
  have hy : chi5 (x ⊠ y)
      = x.re * y.re + x.im * y.im + 3 * (x.re * y.im)
        + 3 * (x.im * y.re) + 3 * (x.im * y.im) := by
    simp only [chi5, por]
    rw [Int.mul_add, Int.mul_add]
    omega
  have hx : chi5 x * chi5 y
      = x.re * y.re + 3 * (x.re * y.im) + 3 * (x.im * y.re)
        + 9 * (x.im * y.im) := by
    simp only [chi5]
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    rw [show (3 * x.im) * (3 * y.im) = 9 * (x.im * y.im) from tres_tres x.im y.im]
    rw [show (3 * x.im) * y.re = 3 * (x.im * y.re) from Int.mul_assoc 3 x.im y.re]
    rw [show x.re * (3 * y.im) = 3 * (x.re * y.im) from tres_sale x.re y.im]
    omega
  refine ⟨-(x.im * y.im), ?_⟩
  rw [hy, hx]
  omega

/-- `chi5` manda `phi` a `3`: es la raiz de `X^2 = X + 1` modulo 5, porque
`9 = 4 = 3 + 1`. -/
theorem chi5_phi : chi5 phi = 3 := by decide

/-- `chi5` manda `pi5` a `5`: el generador de la ramificacion es, modulo su
propio ideal, cero. -/
theorem chi5_pi5 : chi5 pi5 = 5 := by decide

/-- **La norma es el cuadrado de `chi5` modulo 5.**  El residuo es explicito:
`N(a + b phi) - (a + 3 b)^2 = -5 b (a + 2 b)`.  Es la degeneracion de la forma
cuadratica en el primo ramificado. -/
theorem norma_cinco_cuadrado (u : ZPhi) :
    (5 : Int) ∣ norma u - chi5 u * chi5 u := by
  have hn : norma u = u.re * u.re + u.re * u.im - u.im * u.im := rfl
  have hx : chi5 u * chi5 u
      = u.re * u.re + 3 * (u.re * u.im) + 3 * (u.im * u.re)
        + 9 * (u.im * u.im) := by
    simp only [chi5]
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    rw [show (3 * u.im) * (3 * u.im) = 9 * (u.im * u.im) from tres_tres u.im u.im]
    rw [show (3 * u.im) * u.re = 3 * (u.im * u.re) from Int.mul_assoc 3 u.im u.re]
    rw [show u.re * (3 * u.im) = 3 * (u.re * u.im) from tres_sale u.re u.im]
    omega
  refine ⟨-(u.re * u.im + 2 * (u.im * u.im)), ?_⟩
  rw [hn, hx, Int.mul_comm u.im u.re]
  omega

/-- Si 5 divide a un cuadrado, divide a la base.  Se prueba por `emod`: el resto
`c % 5` esta en `{0,1,2,3,4}` y solo el `0` da un cuadrado divisible por 5.  No
se invoca el simbolo de Legendre ni reciprocidad cuadratica. -/
theorem cinco_dvd_cuadrado (c : Int) (h : (5 : Int) ∣ c * c) : (5 : Int) ∣ c := by
  have hc : c * c % 5 = 0 := Int.emod_eq_zero_of_dvd h
  rw [Int.mul_emod] at hc
  have hr0 : 0 ≤ c % 5 := Int.emod_nonneg c (by decide)
  have hr5 : c % 5 < 5 := Int.emod_lt_of_pos c (by decide)
  have hcases : c % 5 = 0 ∨ c % 5 = 1 ∨ c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 := by
    omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · exact Int.dvd_of_emod_eq_zero h0
  · rw [h1] at hc; exact absurd hc (by decide)
  · rw [h2] at hc; exact absurd hc (by decide)
  · rw [h3] at hc; exact absurd hc (by decide)
  · rw [h4] at hc; exact absurd hc (by decide)

/-- **El lugar de ceros de la norma modulo 5 es la recta `chi5 = 0`:**
`5 | N(u)` si y solo si `5 | u.re + 3 u.im`.  Es la version lineal de la
ramificacion y el motivo de que `U(5) = 20`. -/
theorem cinco_dvd_norma_iff_linea (u : ZPhi) :
    (5 : Int) ∣ norma u ↔ (5 : Int) ∣ chi5 u := by
  have hsq : (5 : Int) ∣ norma u - chi5 u * chi5 u := norma_cinco_cuadrado u
  constructor
  · intro h
    have h2 : (5 : Int) ∣ chi5 u * chi5 u := by
      have hsub : (5 : Int) ∣ norma u - (norma u - chi5 u * chi5 u) :=
        Int.dvd_sub h hsq
      rwa [show norma u - (norma u - chi5 u * chi5 u) = chi5 u * chi5 u from by omega]
        at hsub
    exact cinco_dvd_cuadrado (chi5 u) h2
  · intro h
    obtain ⟨k, hk⟩ := h
    have h2 : (5 : Int) ∣ chi5 u * chi5 u := by
      refine ⟨chi5 u * k, ?_⟩
      rw [hk]
      simp only [Int.mul_left_comm, Int.mul_comm]
    have hadd : (5 : Int) ∣ chi5 u * chi5 u + (norma u - chi5 u * chi5 u) :=
      Int.dvd_add h2 hsq
    rwa [show chi5 u * chi5 u + (norma u - chi5 u * chi5 u) = norma u from by omega]
      at hadd

/-- **Existe inverso modulo 5 de todo lo que no es multiplo de 5.**  Se escribe
por casos sobre el resto `m % 5`: los inversos son `1, 3, 2, 4` para los restos
`1, 2, 3, 4`.  Es el unico paso de reciprocidad que el criterio necesita, y es
aritmetica de `Int` pura. -/
theorem existe_inv_mod_cinco (m : Int) (h : ¬ (5 : Int) ∣ m) :
    ∃ n : Int, (5 : Int) ∣ m * n - 1 := by
  have hm : m = 5 * (m / 5) + m % 5 := (Int.mul_ediv_add_emod m 5).symm
  have hr0 : 0 ≤ m % 5 := Int.emod_nonneg m (by decide)
  have hr5 : m % 5 < 5 := Int.emod_lt_of_pos m (by decide)
  have hne : m % 5 ≠ 0 := by
    intro hz
    apply h
    refine ⟨m / 5, ?_⟩
    have h0 : m = 5 * (m / 5) := by
      have hh := hm
      rw [hz, Int.add_zero] at hh
      exact hh
    exact h0
  have hcases : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  have hbase : ∀ r : Int, m % 5 = r → m = 5 * (m / 5) + r := by
    intro r hr
    have hh := hm
    rw [hr] at hh
    exact hh
  rcases hcases with h1 | h2 | h3 | h4
  · refine ⟨1, ⟨m / 5, ?_⟩⟩
    have hh := hbase 1 h1
    omega
  · refine ⟨3, ⟨3 * (m / 5) + 1, ?_⟩⟩
    have hh := hbase 2 h2
    omega
  · refine ⟨2, ⟨2 * (m / 5) + 1, ?_⟩⟩
    have hh := hbase 3 h3
    omega
  · refine ⟨4, ⟨4 * (m / 5) + 3, ?_⟩⟩
    have hh := hbase 4 h4
    omega

/-- **La obstruccion de la torre de `5` es lineal.**  Para `k >= 1`,

    `u` no es unidad mod `5^k`  <==>  `5 | u.re + 3 u.im`.

La vuelta es la obstruccion de H90 (`5 | N(u)`, y `5 | N(u)` equivale a la
recta); la ida usa el criterio: si 5 no dividiera a la recta, `N(u)` seria
invertible modulo 5 y `u` subiria la torre. -/
theorem no_unidad_cinco_iff_linea (k : Nat) (hk : 1 ≤ k) (u : ZPhi) :
    ¬ EsUnidadMod (5 ^ k) u ↔ (5 : Int) ∣ chi5 u := by
  constructor
  · intro h
    by_cases h5N : (5 : Int) ∣ norma u
    · exact (cinco_dvd_norma_iff_linea u).1 h5N
    · obtain ⟨n, hn⟩ := existe_inv_mod_cinco (norma u) h5N
      exact absurd ((unidad_torre_iff_base_norma 5 k hk u).2 ⟨n, hn⟩) h
  · intro h
    have h5N : (5 : Int) ∣ norma u := (cinco_dvd_norma_iff_linea u).2 h
    exact no_unidad_torre_de_dvd_norma 5 k (by decide) hk u h5N

/-! ## 3. La profundidad del defecto y la escalera -/

/-- **Dos ordenes del mismo elemento coinciden.**  Se divisibilidad mutua: cada
uno es multiplo del otro por la minimalidad de ambos. -/
theorem orden_unico (m : Nat) (u : ZPhi) (d d' : Nat)
    (h : EsOrdenMod m u d) (h' : EsOrdenMod m u d') : d = d' :=
  Nat.dvd_antisymm
    (orden_minimo m u d h d' h'.1 h'.2.1)
    (orden_minimo m u d' h' d h.1 h.2.1)

/-- **La profundidad del defecto.**  `u^(d1) = 1 + q^s alpha` modulo `q^(s+1)`,
con `s >= 1` y `alpha` no nulo modulo `q`: el defecto es visible un escalon por
encima de `q^s` y no se confunde con cero.  Es `DefectoPrimitivo` de H89 con el
nivel de arranque subido de `1` a `s`. -/
def ProfundidadDefecto (q : Nat) (u : ZPhi) (d1 s : Nat) (α : ZPhi) : Prop :=
  1 ≤ s ∧ ¬ CongZPhi q α cero ∧
    CongZPhi (q ^ (s + 1)) (pot d1 u) (uno ⊞ esc ((q : Int) ^ s) α)

/-- De la profundidad se sigue la congruencia a `1` ya en el nivel `s`: el
termino `q^s alpha` es invisible modulo `q^s`. -/
theorem profundidad_uno (q : Nat) (u : ZPhi) (d1 s : Nat) (α : ZPhi)
    (hprof : ProfundidadDefecto q u d1 s α) :
    CongZPhi (q ^ s) (pot d1 u) uno := by
  have hz : CongZPhi (q ^ s) (esc ((q : Int) ^ s) α) cero := by
    refine ⟨⟨α.re, ?_⟩, ⟨α.im, ?_⟩⟩
    · simp only [esc, cero, Int.sub_zero, natCast_pot]
    · simp only [esc, cero, Int.sub_zero, natCast_pot]
  have hone : CongZPhi (q ^ s) (uno ⊞ esc ((q : Int) ^ s) α) uno := by
    have hh := cong_mas (q ^ s) uno uno (esc ((q : Int) ^ s) α) cero
      (cong_refl (q ^ s) uno) hz
    rwa [mas_cero] at hh
  exact cong_trans (q ^ s) (pot d1 u) (uno ⊞ esc ((q : Int) ^ s) α) uno
    (cong_mod_menor (q ^ s) (q ^ (s + 1)) _ _ hprof.2.2 (cast_pot_dvd q s))
    hone

/-- **El orden no se mueve durante la meseta.**  Si el defecto tiene profundidad
`s` y `1 <= k <= s`, entonces `ord 1` ya es el orden modulo `q^k`: el defecto es
invisible en ese nivel y la minimalidad se hereda del nivel 1. -/
theorem ord_constante_hasta_s (q : Nat) (u : ZPhi) (d1 s : Nat) (α : ZPhi)
    (hord1 : EsOrdenMod q u d1) (hprof : ProfundidadDefecto q u d1 s α) :
    ∀ k, 1 ≤ k → k ≤ s → EsOrdenMod (q ^ k) u d1 := by
  intro k hk1 hks
  refine ⟨hord1.1, ?_, ?_⟩
  · exact cong_mod_menor (q ^ k) (q ^ s) _ _
      (profundidad_uno q u d1 s α hprof)
      (cast_dvd (q ^ k) (q ^ s) (pot_dvd_pot_of_le q k s hks))
  · intro r hr hc
    exact orden_minimo q u d1 hord1 r hr
      (cong_mod_menor q (q ^ k) _ _ hc
        (cast_dvd q (q ^ k) (dvd_pot_self q k hk1)))

/-- **El defecto profundo es un defecto primitivo en el nivel `s`.**  Es el
puente entre las dos definiciones: `DefectoPrimitivo q u ord s alpha` es
exactamente `ProfundidadDefecto q u (ord s) s alpha`. -/
theorem defecto_primitivo_en_s (q : Nat) (u : ZPhi) (ord : Nat → Nat) (s : Nat)
    (α : ZPhi) (hprof : ProfundidadDefecto q u (ord s) s α) :
    DefectoPrimitivo q u ord s α :=
  ⟨hprof.2.1, hprof.2.2⟩

/-- De la profundidad se sigue el defecto primitivo en `s` leido con `d1`
explicito. -/
theorem defecto_desde_profundidad (q : Nat) (u : ZPhi) (d1 s : Nat) (α : ZPhi)
    (ord : Nat → Nat) (hds : ord s = d1) (hprof : ProfundidadDefecto q u d1 s α) :
    DefectoPrimitivo q u ord s α := by
  refine ⟨hprof.2.1, ?_⟩
  rw [hds]
  exact hprof.2.2

/-- **La escalera de H89 desde cualquier nivel de arranque.**  Un defecto
primitivo en `k0 >= 1` se propaga con el mismo `alpha` y en cada nivel el
cociente es forzado a `q`: `ord (k+1) = q ord k` para todo `k >= k0`.  Es
`hesc_desde_base` de H89 con la base corrida de `1` a `k0`; la induccion y los
lemas (`escalon_orden`, `defecto_sube`) son los mismos. -/
theorem hesc_desde_nivel (m k0 : Nat) (hk0 : 1 ≤ k0) (hm : Primo (2 * m + 1))
    (u : ZPhi) (ord : Nat → Nat) (α : ZPhi)
    (hord : ∀ k, 1 ≤ k → EsOrdenMod ((2 * m + 1) ^ k) u (ord k))
    (hbase : DefectoPrimitivo (2 * m + 1) u ord k0 α) :
    ∀ k, k0 ≤ k → ord (k + 1) = (2 * m + 1) * ord k := by
  have hdef : ∀ n, DefectoPrimitivo (2 * m + 1) u ord (n + k0) α := by
    intro n
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
        have hk : 1 ≤ n + k0 := by omega
        have hesc : ord (n + k0 + 1) = (2 * m + 1) * ord (n + k0) :=
          escalon_orden m (n + k0) hk hm u ord α
            (hord (n + k0) hk) (hord (n + k0 + 1) (by omega)) ih
        have hstep := defecto_sube m (n + k0) hk u ord α ih hesc
        have hidx : n + k0 + 1 = n + 1 + k0 := by omega
        rwa [hidx] at hstep
  intro k hk
  have hd : DefectoPrimitivo (2 * m + 1) u ord k α := by
    have hh := hdef (k - k0)
    rwa [Nat.sub_add_cancel hk] at hh
  exact escalon_orden m k (by omega) hm u ord α
    (hord k (by omega)) (hord (k + 1) (by omega)) hd

/-- **La escalera desde la profundidad `s`.**  Con `q = 2m+1` primo, un defecto
de profundidad `s` en `k = 1` da, para todo `k >= 1`,

    `ord k = ord 1 * q^(k - s)`.

La resta truncada de `Nat` cubre las dos fases: en la meseta (`k <= s`) vale
`q^0 = 1` y el orden no cambia (`ord_constante_hasta_s`); desde `s` la escalera
es geometrica (`hesc_desde_nivel` con base `s`, y `periodo_escalera_desde` de
H84).  El caso `q = 2` no entra: alli el primer escalon puede ser plano. -/
theorem escalera_desde_profundidad (m : Nat) (hm : Primo (2 * m + 1)) (u : ZPhi)
    (ord : Nat → Nat) (s : Nat) (α : ZPhi)
    (hord : ∀ k, 1 ≤ k → EsOrdenMod ((2 * m + 1) ^ k) u (ord k))
    (hprof : ProfundidadDefecto (2 * m + 1) u (ord 1) s α) :
    ∀ k, 1 ≤ k → ord k = ord 1 * (2 * m + 1) ^ (k - s) := by
  have hk0 : 1 ≤ s := hprof.1
  have hconst : ∀ k, 1 ≤ k → k ≤ s → ord k = ord 1 := by
    intro k hk1 hks
    exact orden_unico ((2 * m + 1) ^ k) u (ord k) (ord 1) (hord k hk1)
      (ord_constante_hasta_s (2 * m + 1) u (ord 1) s α
        (by simpa using hord 1 (by omega)) hprof k hk1 hks)
  have hords : ord s = ord 1 := hconst s hk0 (Nat.le_refl s)
  have hdefs : DefectoPrimitivo (2 * m + 1) u ord s α := by
    refine ⟨hprof.2.1, ?_⟩
    rw [hords]
    exact hprof.2.2
  have hesc := hesc_desde_nivel m s hk0 hm u ord α hord hdefs
  intro k hk
  rcases Nat.lt_or_ge k s with hlt | hge
  · rw [hconst k hk (Nat.le_of_lt hlt), Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt),
      Nat.pow_zero, Nat.mul_one]
  · rw [periodo_escalera_desde (2 * m + 1) ord s hesc k hge, hords, Nat.mul_comm]

/-- **El caso `s = 1` es la escalera de H89.**  Con el defecto primitivo en
`k = 1`, la formula general se reduce a `ord k = ord 1 * q^(k-1)`, que es la
recurrencia `ord (k+1) = q ord k` telescopada. -/
theorem escalera_profundidad_uno (m : Nat) (hm : Primo (2 * m + 1)) (u : ZPhi)
    (ord : Nat → Nat) (α : ZPhi)
    (hord : ∀ k, 1 ≤ k → EsOrdenMod ((2 * m + 1) ^ k) u (ord k))
    (hbase : DefectoPrimitivo (2 * m + 1) u ord 1 α) :
    ∀ k, 1 ≤ k → ord k = ord 1 * (2 * m + 1) ^ (k - 1) := by
  have hprof : ProfundidadDefecto (2 * m + 1) u (ord 1) 1 α :=
    ⟨Nat.le_refl 1, hbase⟩
  exact escalera_desde_profundidad m hm u ord 1 α hord hprof

/-! ## 4. Lo que esto cierra -/

/-- **La meseta y el ascenso en una sola linea.**  El orden de `u` modulo
`q^k` es constante hasta la profundidad del defecto y luego crece como `q` por
nivel: `ord k` no es una medicion independiente en cada altura, es
`ord 1` por una potencia de `q` truncada en `s`. -/
theorem meseta_y_ascenso (m : Nat) (hm : Primo (2 * m + 1)) (u : ZPhi)
    (ord : Nat → Nat) (s : Nat) (α : ZPhi)
    (hord : ∀ k, 1 ≤ k → EsOrdenMod ((2 * m + 1) ^ k) u (ord k))
    (hprof : ProfundidadDefecto (2 * m + 1) u (ord 1) s α) :
    (∀ k, 1 ≤ k → k ≤ s → ord k = ord 1) ∧
      (∀ k, s ≤ k → ord (k + 1) = (2 * m + 1) * ord k) := by
  have hk0 : 1 ≤ s := hprof.1
  have hconst : ∀ k, 1 ≤ k → k ≤ s → ord k = ord 1 := by
    intro k hk1 hks
    exact orden_unico ((2 * m + 1) ^ k) u (ord k) (ord 1) (hord k hk1)
      (ord_constante_hasta_s (2 * m + 1) u (ord 1) s α
        (by simpa using hord 1 (by omega)) hprof k hk1 hks)
  have hords : ord s = ord 1 := hconst s hk0 (Nat.le_refl s)
  have hdefs : DefectoPrimitivo (2 * m + 1) u ord s α := by
    refine ⟨hprof.2.1, ?_⟩
    rw [hords]
    exact hprof.2.2
  exact ⟨hconst, hesc_desde_nivel m s hk0 hm u ord α hord hdefs⟩

end CriterioNormaProfundidadH91
