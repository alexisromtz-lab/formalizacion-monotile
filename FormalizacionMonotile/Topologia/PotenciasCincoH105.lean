import FormalizacionMonotile.Topologia.PrimosConcretosH104
import FormalizacionMonotile.Topologia.CriterioNormaProfundidadH91

/-!
  H105: `alpha_(5^k) = 5^k`, y las tres familias excepcionales del rango.

  H99 solo midio la torre ramificada en dos niveles (`alpha_5 = 5` y
  `alpha_25 = 25`, ambos por `decide`), y H104 dejo escrito que la igualdad en
  todo nivel era el pendiente.  Una induccion directa no sirve: en cada nivel
  habria que volver a demostrar la minimalidad del orden, que es precisamente
  lo que un `decide` no puede hacer para `k` simbolico.

  ## 1. La pieza que ya existia: la escalera de H91

  H91 construyo `ProfundidadDefecto` y `escalera_profundidad_uno`: si

      `q^2 | u^(ord 1) - (1 + q alpha)`   con `alpha != 0 (mod q)`,

  entonces el orden modulo `q^k` es `ord 1 * q^(k-1)` para todo `k >= 1`.  El
  defecto mide **cuanto** sube la valuacion en el primer escalon, y con eso el
  orden queda determinado en toda la torre: no hay que re-demostrar
  minimalidad, se hereda del nivel 1 y de que cada escalon multiplica por `q`.

  ## 2. El defecto de `5` es una cuenta finita

  Para `q = 5` y `u = phi`, el defecto primitivo en `k = 1` es

      `phi^20 = 1 + 5 alpha`   (mod `25`),  `5` no divide a `alpha`.

  Las dos cosas se comprueban en el kernel: `ordTorre 5 1 = 20` y
  `phi^20 != 1 (mod 25)` son `decide` sobre enteros concretos (no hace falta
  teoria de ramificacion ni `pi5`), y de ahi se despeja `alpha` con
  `cong_desplazado` de H99.  La no divisibilidad se sigue por contra: si
  `5 | alpha`, entonces `25 | 5 alpha` y `phi^20` seria `1` modulo `25`.

  Es la unica cuenta, y por eso este hito no repite el patron de dejar una
  hipotesis: `Primo 5` ya lo aporta H104 y el resto es el teorema de H91.

  ## 3. Lo que se cierra

  * `ordTorre_cinco`: el orden de `phi` modulo `5^k` es `20 * 5^(k-1)`;
  * `alfaTorre_cinco`: el rango de aparicion es `5^k`, para todo `k >= 1`;
  * las tres familias que **no bajan**: `5^k` (igualdad), `2 * 5^k` (el rango
    es `3 * 5^k`, estrictamente mayor, por `lcm 3 (5^k)`) y `6 * 5^k`
    (igualdad, por `lcm 6 (5^k)`), mas los dos casos base `2` y `6`.

  ## Lo que NO se demuestra aqui, y es la mitad que falta

  Que esas sean **todas** las excepciones.  La direccion `=>` pide dos cosas
  que este modulo no tiene: la igualdad `alpha_(2^a) = 3 * 2^(a-1)` para
  `a >= 1` (el primo `2` es el que H91 excluye de su escalera porque su primer
  escalon puede ser plano) y el pegado de las familias con `lcm` sobre una
  descomposicion en potencias de primos coprimos.  Sin ellas, la clasificacion
  completa sigue abierta; lo que aqui queda probado es que el conjunto de
  excepciones **contiene** a esas tres familias y a `2` y `6`.
-/

set_option maxHeartbeats 1000000

namespace PotenciasCincoH105

open LevantamientoBinomialH86
open AnatomiaColisionesH76
open OrdenConstructivoH94
open TorrePotenciasPrimoH99
open CotaAlphaIncondicionalH98
open CierreCompuestoH100
open CotaMitadH103
open EscaleraImparH88
open PuenteOrdenImparH89
open CriterioNormaProfundidadH91
open BaseImparRamificacionH87
open PrimosConcretosH104

/-! ## 1. La cuenta base: el orden a nivel 1 y la no congruencia a 25 -/

/-- El orden de `phi` modulo `5` es `20`, leido como `ordTorre 5 1`. -/
theorem ordTorre_cinco_uno : ordTorre 5 1 = 20 := by
  rw [ordTorre_uno]
  unfold ordPhi techo
  decide

/-- `phi^20` **no** es `1` modulo `25`: el primer escalon de la torre de `5`
si sube.  Es la cuenta finita que fija la profundidad del defecto. -/
theorem no_cong_veinte_veinticinco : ¬ CongZPhi 25 (pot 20 phi) uno := by
  decide

/-- Si `5` divide a `alpha`, entonces `25` divide a `5 alpha` como elemento de
`Z[phi]`: multiplicar por el escalar `5` sube un nivel. -/
theorem esc_veinticinco_cero (α : ZPhi) (h : CongZPhi 5 α cero) :
    CongZPhi 25 (esc (5 : Int) α) cero := by
  obtain ⟨c1, h1⟩ := h.1
  obtain ⟨c2, h2⟩ := h.2
  refine ⟨⟨c1, ?_⟩, ⟨c2, ?_⟩⟩
  · show (5 : Int) * α.re - 0 = (25 : Int) * c1
    have h1' : α.re = 5 * c1 := by
      have hh := h1
      simp only [cero] at hh
      omega
    rw [Int.sub_zero, h1']
    omega
  · show (5 : Int) * α.im - 0 = (25 : Int) * c2
    have h2' : α.im = 5 * c2 := by
      have hh := h2
      simp only [cero] at hh
      omega
    rw [Int.sub_zero, h2']
    omega

/-! ## 2. El defecto primitivo de `5` en el nivel 1 -/

/-- **El defecto de `phi` modulo `5` tiene profundidad `1`.**  Existe `alpha`
con `phi^20 = 1 + 5 alpha (mod 25)` y `alpha` no nulo modulo `5`: el unico dato
que la escalera de H91 necesita. -/
theorem defecto_cinco : ∃ α : ZPhi, DefectoPrimitivo 5 phi (ordTorre 5) 1 α := by
  have hcong : CongZPhi 5 (pot (ordTorre 5 1) phi) uno :=
    (esOrdenTorre 5 PrimosConcretosH104.primo_cinco 1 (by decide)).2.1
  obtain ⟨α, hα⟩ := cong_desplazado 5 (pot (ordTorre 5 1) phi) hcong
  refine ⟨α, ?_, ?_⟩
  · intro hz
    have hzero : CongZPhi 25 (esc (5 : Int) α) cero := esc_veinticinco_cero α hz
    have hsum : CongZPhi 25 (uno ⊞ esc (5 : Int) α) uno :=
      (cong_mas_der 25 uno (esc (5 : Int) α)).2 hzero
    have h25 : CongZPhi 25 (pot (ordTorre 5 1) phi) uno := by
      rw [hα]
      exact hsum
    rw [ordTorre_cinco_uno] at h25
    exact no_cong_veinte_veinticinco h25
  · rw [hα]
    exact cong_refl 25 (uno ⊞ esc (5 : Int) α)

/-! ## 3. La torre de `5`, exacta en todo nivel -/

/-- **El orden de `phi` modulo `5^k` es `20 * 5^(k-1)`.**  Es la escalera de
H91 instanciada en el defecto de la seccion 2: el orden del nivel 1 se
multiplica por `5` en cada escalon, sin meseta. -/
theorem ordTorre_cinco (k : Nat) (hk : 1 ≤ k) : ordTorre 5 k = 20 * 5 ^ (k - 1) := by
  obtain ⟨α, hbase⟩ := defecto_cinco
  have hesc := escalera_profundidad_uno 2 PrimosConcretosH104.primo_cinco phi
    (ordTorre 5) α
    (fun k hk => esOrdenTorre 5 PrimosConcretosH104.primo_cinco k hk) hbase
  simpa [ordTorre_cinco_uno] using hesc k hk

/-- **La torre ramificada no baja: `alpha_(5^k) = 5^k`.**  El `gcd` con `4` solo
quita el factor `4` de `20 = 4 * 5`, y el resto es la potencia exacta. -/
theorem alfaTorre_cinco (k : Nat) (hk : 1 ≤ k) : alfaTorre 5 k = 5 ^ k := by
  unfold alfaTorre
  rw [ordTorre_cinco k hk]
  have hpow : 20 * 5 ^ (k - 1) = 4 * 5 ^ k := by
    rw [pow_escalon 5 k hk]
    omega
  rw [hpow]
  have hg : Nat.gcd (4 * 5 ^ k) 4 = 4 :=
    Nat.dvd_antisymm (Nat.gcd_dvd_right (4 * 5 ^ k) 4)
      (Nat.dvd_gcd (Nat.dvd_mul_right 4 (5 ^ k)) (Nat.dvd_refl 4))
  rw [hg]
  omega

/-- La igualdad en la forma de `EsRango`: `5^k` aparece en los indices
exactamente en los multiplos de `5^k`. -/
theorem esRango_cinco_exacto (k : Nat) (hk : 1 ≤ k) : EsRango (5 ^ k) (5 ^ k) := by
  have h := esRangoTorre 5 PrimosConcretosH104.primo_cinco k hk
  rwa [alfaTorre_cinco k hk] at h

/-! ## 4. El `lcm` con las partes `2`, `3` y `6` -/

/-- El `lcm` de dos coprimos es su producto. -/
theorem lcm_eq_mul (a b : Nat) (h : Nat.Coprime a b) : Nat.lcm a b = a * b := by
  refine Nat.dvd_antisymm (Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a)) ?_
  obtain ⟨k, hk⟩ := Nat.dvd_lcm_left a b
  have hb2 : b ∣ k := by
    have hbm : b ∣ a * k := by rw [← hk]; exact Nat.dvd_lcm_right a b
    exact h.symm.dvd_of_dvd_mul_left hbm
  obtain ⟨j, hj⟩ := hb2
  exact ⟨j, by rw [hk, hj, Nat.mul_assoc]⟩

/-- `2` y `5^k` son coprimos. -/
theorem coprime_dos_cinco (k : Nat) : Nat.Coprime 2 (5 ^ k) :=
  (coprimo_de_distintos 2 5 PrimosConcretosH104.primo_dos
    PrimosConcretosH104.primo_cinco (by decide)).pow 1 k

/-- `3` y `5^k` son coprimos. -/
theorem coprime_tres_cinco (k : Nat) : Nat.Coprime 3 (5 ^ k) :=
  (coprimo_de_distintos 3 5 PrimosConcretosH104.primo_tres
    PrimosConcretosH104.primo_cinco (by decide)).pow 1 k

/-- `6` y `5^k` son coprimos: `6 = 2 * 3` y ninguno de los dos es `5`. -/
theorem coprime_seis_cinco (k : Nat) : Nat.Coprime 6 (5 ^ k) := by
  simpa using (coprime_dos_cinco k).mul_left (coprime_tres_cinco k)

/-- `lcm 3 (5^k) = 3 * 5^k`. -/
theorem lcm_tres_cinco (k : Nat) : Nat.lcm 3 (5 ^ k) = 3 * 5 ^ k :=
  lcm_eq_mul 3 (5 ^ k) (coprime_tres_cinco k)

/-- `lcm 6 (5^k) = 6 * 5^k`. -/
theorem lcm_seis_cinco (k : Nat) : Nat.lcm 6 (5 ^ k) = 6 * 5 ^ k :=
  lcm_eq_mul 6 (5 ^ k) (coprime_seis_cinco k)

/-- El rango de `6` es `6`: el compuesto `2 * 3` de H104, en `EsRango`. -/
theorem esRango_seis : EsRango 6 6 := by
  have h := esRango_dos_por_torre 3 1 PrimosConcretosH104.primo_tres
    (by decide) (by decide)
  simpa [lcm_tres_frontera] using h

/-- El rango de `2` es `3`. -/
theorem esRango_dos : EsRango 2 3 := by
  rw [← rango_dos]
  exact esRangoPrimo 2 PrimosConcretosH104.primo_dos

/-! ## 5. Las tres familias excepcionales -/

/-- **`alpha_(2 * 5^k) = 3 * 5^k`.**  La parte `2` aporta `3` y la torre `5^k`;
coprimos, `lcm` producto.  El rango **supera** al modulo: es una familia de
excepciones, no una familia que baja. -/
theorem esRango_dos_cinco (k : Nat) (hk : 1 ≤ k) : EsRango (2 * 5 ^ k) (3 * 5 ^ k) := by
  have h := esRangoMul 2 (5 ^ k) 3 (5 ^ k) (coprime_dos_cinco k)
    esRango_dos (esRango_cinco_exacto k hk)
  simpa [lcm_tres_cinco k] using h

/-- **`alpha_(6 * 5^k) = 6 * 5^k`.**  Aqui el rango **iguala** al modulo: es la
familia de excepciones con igualdad, que H104 solo tenia en `k = 0` (`m = 6`). -/
theorem esRango_seis_cinco (k : Nat) (hk : 1 ≤ k) : EsRango (6 * 5 ^ k) (6 * 5 ^ k) := by
  have h := esRangoMul 6 (5 ^ k) 6 (5 ^ k) (coprime_seis_cinco k)
    esRango_seis (esRango_cinco_exacto k hk)
  simpa [lcm_seis_cinco k] using h

/-- `2 * 5^k` es estrictamente menor que `3 * 5^k`: la familia `2 * 5^k` sube. -/
theorem dos_cinco_menor (k : Nat) : 2 * 5 ^ k < 3 * 5 ^ k := by
  have hpos : 0 < 5 ^ k := Nat.pow_pos (by decide)
  omega

/-- **Resumen de la familia `5`.**  `alpha_(5^k) = 5^k`: el rango no baja. -/
theorem familia_cinco (k : Nat) (hk : 1 ≤ k) :
    EsRango (5 ^ k) (5 ^ k) ∧ 5 ^ k ≤ 5 ^ k :=
  ⟨esRango_cinco_exacto k hk, Nat.le_refl _⟩

/-- **Resumen de la familia `2 * 5^k`.**  El rango es `3 * 5^k`, mayor que el
modulo. -/
theorem familia_dos_cinco (k : Nat) (hk : 1 ≤ k) :
    EsRango (2 * 5 ^ k) (3 * 5 ^ k) ∧ 2 * 5 ^ k < 3 * 5 ^ k :=
  ⟨esRango_dos_cinco k hk, dos_cinco_menor k⟩

/-- **Resumen de la familia `6 * 5^k`.**  El rango iguala al modulo. -/
theorem familia_seis_cinco (k : Nat) (hk : 1 ≤ k) :
    EsRango (6 * 5 ^ k) (6 * 5 ^ k) :=
  esRango_seis_cinco k hk

end PotenciasCincoH105
