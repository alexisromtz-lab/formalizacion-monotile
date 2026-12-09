import FormalizacionMonotile.Topologia.ResonanciaCompuestaH73

/-!
  H74: criterio de rango de aparicion y geometria de los indices resonantes.

  H72 identifico el periodo proyectivo `alpha_p` con el rango de aparicion
  par `p | F_(2k)`, y H73 extrajo de la ley compuesta el bloqueo de las
  potencias de primo.  Aqui se cierra el paso que quedaba como medicion: el
  criterio `p | F_(2n) <-> alpha_p | n` no es una observacion numerica, es
  un teorema.  Los dos unicos ingredientes son `proyectivo_dvd` (la
  minimalidad transfiere la divisibilidad a todo periodo) y
  `esProyectivo_multiplo` (los multiplos de un periodo son periodos).

  ## 1. El criterio de rango

  `EsProyectivoPhi p n` es, por definicion, `p | F_(2n)`.  Si `alpha` es el
  minimo periodo proyectivo de `p`, entonces `n` es periodo proyectivo syss
  `alpha | n`.  Esto convierte el censo de resonancias —que H67/H71/H72
  calculaban recorriendo `n`— en aritmetica de divisores: el indice `n`
  resuena exactamente cuando algun `alpha_p` medido lo divide.

  ## 2. La forma compuesta

  `Resuena n` significa `1 < gcd(F_(2n), n)`.  La equivalencia
  `Resuena n <-> exists d >= 2, d | n` y `d | F_(2n)` es el puente entre el
  gcd y los divisores.  Con el criterio de rango se obtiene la direccion
  estructural: si `p | n` y `alpha_p | n`, entonces `n` resuena.  El
  reciproco es inmediato tomando `d = gcd`.

  ## 3. Las seis fibras concretas

  `2 <-> 3`, `3 <-> 2`, `5 <-> 5`, `7 <-> 4`, `13 <-> 7`, `17 <-> 9`.
  El indice resonante es un multiplo de `m_p = lcm(p, alpha_p)`: `6`, `6`,
  `5`, `28`, `91`, `153`.  Todo multiplo de `6` resuena; `4`, `8` y `9` no.

  ## 4. Lo que este archivo no prueba

  Que `{n : Resuena n}` tenga densidad `1 - sum_d mu(d)/lcm(d, alpha_d)` es
  el teorema de Sanna--Tron (`arXiv:1705.01805`, Thm 1.4) aplicado a la
  sucesion de Lucas `F_(2n)`; el auditor calcula la suma parcial exacta
  hasta `d <= 5000` y la contrasta con el censo exacto del `10^6`
  (`0.372588`), con diferencia menor que `1/10000`.  El kernel certifica la
  descripcion como conjunto de multiplos, no la densidad.
-/

open Antiprisma2AdicoH71
open RangoAparicionH72
open LeyTresSumandosAntiprismaH66
open ResonanciaCompuestaH73

namespace CriterioRangoResonanciaH74

/-! ## 1. El criterio de rango -/

/-- El minimo periodo proyectivo divide a todo periodo proyectivo, y todo
multiplo suyo es periodo proyectivo: `alpha` es generador del semigrupo. -/
theorem proyectivo_iff_dvd_rango (p α n : Nat) (hαpos : 0 < α)
    (hα : EsProyectivoPhi p α)
    (hmin : ∀ d : Nat, 0 < d → d < α → ¬ EsProyectivoPhi p d) :
    EsProyectivoPhi p n ↔ α ∣ n := by
  constructor
  · intro hn
    exact proyectivo_dvd p α n hαpos hα hmin hn
  · rintro ⟨k, rfl⟩
    exact esProyectivo_multiplo p α hα k

/-- El criterio en el lenguaje del censo: `p | F_(2n) <-> alpha_p | n`. -/
theorem fib_iff_dvd_rango (p α n : Nat) (hαpos : 0 < α)
    (hα : EsProyectivoPhi p α)
    (hmin : ∀ d : Nat, 0 < d → d < α → ¬ EsProyectivoPhi p d) :
    p ∣ (fib (2 * n)).natAbs ↔ α ∣ n := by
  rw [← proyectivo_iff_fib p n]
  exact proyectivo_iff_dvd_rango p α n hαpos hα hmin

/-! ## 2. La forma compuesta -/

/-- `n >= 1` resuena cuando comparte un factor mayor que `1` con `F_(2n)`. -/
def Resuena (n : Nat) : Prop := 1 < Nat.gcd (fib (2 * n)).natAbs n

instance resuenaDecidable (n : Nat) : Decidable (Resuena n) := by
  unfold Resuena
  infer_instance

/-- Un primo que divide a `n` y cuyo periodo divide a `n` resonancia. -/
theorem resuena_of_periodo (p α n : Nat) (hp : 2 ≤ p) (hn : 0 < n)
    (hαpos : 0 < α)
    (hα : EsProyectivoPhi p α)
    (hmin : ∀ d : Nat, 0 < d → d < α → ¬ EsProyectivoPhi p d)
    (hpn : p ∣ n) (hαn : α ∣ n) : Resuena n := by
  have hfib : p ∣ (fib (2 * n)).natAbs :=
    (fib_iff_dvd_rango p α n hαpos hα hmin).mpr hαn
  have hg : p ∣ Nat.gcd (fib (2 * n)).natAbs n := Nat.dvd_gcd hfib hpn
  have hpos : 0 < Nat.gcd (fib (2 * n)).natAbs n :=
    Nat.gcd_pos_of_pos_right _ hn
  have hle : p ≤ Nat.gcd (fib (2 * n)).natAbs n := Nat.le_of_dvd hpos hg
  unfold Resuena
  omega

/-- Forma exacta: resonar es que algun divisor `d >= 2` divida a `n` y a
`F_(2n)` a la vez.  La direccion `->` toma `d = gcd`; la otra usa
`Nat.dvd_gcd`. -/
theorem resuena_iff_exists (n : Nat) (hn : 0 < n) :
    Resuena n ↔ ∃ d : Nat, 2 ≤ d ∧ d ∣ n ∧ d ∣ (fib (2 * n)).natAbs := by
  constructor
  · intro h
    exact ⟨Nat.gcd (fib (2 * n)).natAbs n, by unfold Resuena at h; omega,
      Nat.gcd_dvd_right _ _, Nat.gcd_dvd_left _ _⟩
  · rintro ⟨d, hd2, hdn, hdf⟩
    have hdg : d ∣ Nat.gcd (fib (2 * n)).natAbs n := Nat.dvd_gcd hdf hdn
    have hpos : 0 < Nat.gcd (fib (2 * n)).natAbs n :=
      Nat.gcd_pos_of_pos_right _ hn
    have hle : d ≤ Nat.gcd (fib (2 * n)).natAbs n := Nat.le_of_dvd hpos hdg
    unfold Resuena
    omega

/-! ## 3. Las seis fibras concretas -/

/-- `alpha_5 = 5`: `5 | F_10 = 55` y `5` no divide a `F_2, F_4, F_6, F_8`. -/
theorem min_proy_cinco : ∀ d : Fin 5, 0 < d.val → ¬ EsProyectivoPhi 5 d.val := by
  unfold EsProyectivoPhi
  decide

theorem dos_iff (n : Nat) : 2 ∣ (fib (2 * n)).natAbs ↔ 3 ∣ n :=
  fib_iff_dvd_rango 2 3 n (by decide) proy_dos (min_bounded_proy min_proy_dos)

theorem tres_iff (n : Nat) : 3 ∣ (fib (2 * n)).natAbs ↔ 2 ∣ n :=
  fib_iff_dvd_rango 3 2 n (by decide) proy_tres (min_bounded_proy min_proy_tres)

theorem cinco_iff (n : Nat) : 5 ∣ (fib (2 * n)).natAbs ↔ 5 ∣ n :=
  fib_iff_dvd_rango 5 5 n (by decide) proy_cinco (min_bounded_proy min_proy_cinco)

theorem siete_iff (n : Nat) : 7 ∣ (fib (2 * n)).natAbs ↔ 4 ∣ n :=
  fib_iff_dvd_rango 7 4 n (by decide) proy_siete (min_bounded_proy min_proy_siete)

theorem trece_iff (n : Nat) : 13 ∣ (fib (2 * n)).natAbs ↔ 7 ∣ n :=
  fib_iff_dvd_rango 13 7 n (by decide) proy_trece (min_bounded_proy min_proy_trece)

theorem diecisiete_iff (n : Nat) : 17 ∣ (fib (2 * n)).natAbs ↔ 9 ∣ n :=
  fib_iff_dvd_rango 17 9 n (by decide) proy_diecisiete
    (min_bounded_proy min_proy_diecisiete)

/-! ## 4. Los multiplos resonantes `m_p = lcm(p, alpha_p)` -/

/-- `m_7 = 28`: todos los multiplos de `28` resuenan. -/
theorem resuena_de_multiplo_siete (n : Nat) (hn : 0 < n) (h : 28 ∣ n) :
    Resuena n :=
  resuena_of_periodo 7 4 n (by decide) hn (by decide) proy_siete
    (min_bounded_proy min_proy_siete) (Nat.dvd_trans (by decide : 7 ∣ 28) h)
    (Nat.dvd_trans (by decide : 4 ∣ 28) h)

/-- `m_13 = 91`: todos los multiplos de `91` resuenan. -/
theorem resuena_de_multiplo_trece (n : Nat) (hn : 0 < n) (h : 91 ∣ n) :
    Resuena n :=
  resuena_of_periodo 13 7 n (by decide) hn (by decide) proy_trece
    (min_bounded_proy min_proy_trece) (Nat.dvd_trans (by decide : 13 ∣ 91) h)
    (Nat.dvd_trans (by decide : 7 ∣ 91) h)

/-- `m_17 = 153`: todos los multiplos de `153` resuenan. -/
theorem resuena_de_multiplo_diecisiete (n : Nat) (hn : 0 < n) (h : 153 ∣ n) :
    Resuena n :=
  resuena_of_periodo 17 9 n (by decide) hn (by decide) proy_diecisiete
    (min_bounded_proy min_proy_diecisiete) (Nat.dvd_trans (by decide : 17 ∣ 153) h)
    (Nat.dvd_trans (by decide : 9 ∣ 153) h)

/-- `m_5 = 5`: todos los multiplos de `5` resuenan (incluye `5^k`). -/
theorem resuena_de_multiplo_cinco (n : Nat) (hn : 0 < n) (h : 5 ∣ n) :
    Resuena n :=
  resuena_of_periodo 5 5 n (by decide) hn (by decide) proy_cinco
    (min_bounded_proy min_proy_cinco) h h

/-- `m_2 = m_3 = 6`: todos los multiplos de `6` resuenan.  Es la
interseccion no trivial que el producto de independencia no ve. -/
theorem resuena_de_seis (n : Nat) (hn : 0 < n) (h : 6 ∣ n) : Resuena n := by
  have h2 : 2 ∣ n := Nat.dvd_trans (by decide : 2 ∣ 6) h
  have h3 : 3 ∣ n := Nat.dvd_trans (by decide : 3 ∣ 6) h
  have hf2 : 2 ∣ (fib (2 * n)).natAbs := (dos_iff n).mpr h3
  have hf3 : 3 ∣ (fib (2 * n)).natAbs := (tres_iff n).mpr h2
  have h6 : 6 ∣ (fib (2 * n)).natAbs := by
    have hcop : Nat.Coprime 2 3 := by decide
    have := hcop.mul_dvd_of_dvd_of_dvd hf2 hf3
    simpa using this
  have hg : 6 ∣ Nat.gcd (fib (2 * n)).natAbs n := Nat.dvd_gcd h6 h
  have hpos : 0 < Nat.gcd (fib (2 * n)).natAbs n :=
    Nat.gcd_pos_of_pos_right _ hn
  have hle : 6 ≤ Nat.gcd (fib (2 * n)).natAbs n := Nat.le_of_dvd hpos hg
  unfold Resuena
  omega

/-! ## 5. Testigos `decide` -/

theorem resuena_veinticinco : Resuena 25 :=
  resuena_de_multiplo_cinco 25 (by decide) (by decide : 5 ∣ 25)

theorem resuena_veintiocho : Resuena 28 :=
  resuena_de_multiplo_siete 28 (by decide) (by decide : 28 ∣ 28)

theorem resuena_noventa_y_uno : Resuena 91 :=
  resuena_de_multiplo_trece 91 (by decide) (by decide : 91 ∣ 91)

theorem resuena_ciento_cincuenta_y_tres : Resuena 153 :=
  resuena_de_multiplo_diecisiete 153 (by decide) (by decide : 153 ∣ 153)

theorem resuena_seis : Resuena 6 :=
  resuena_de_seis 6 (by decide) (by decide : 6 ∣ 6)

theorem no_resuena_cuatro : ¬ Resuena 4 := by decide

theorem no_resuena_ocho : ¬ Resuena 8 := by decide

theorem no_resuena_nueve : ¬ Resuena 9 := by decide

/-- El censo de `n <= 100` coincide con el del auditor: `36` resonantes.
Es el primer término de la sucesión `36, 369, 743, 1863`. -/
theorem censo_cien :
    ((List.range 100).filter (fun k => decide (Resuena (k + 1)))).length = 36 := by
  decide

end CriterioRangoResonanciaH74
