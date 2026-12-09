import FormalizacionMonotile.Topologia.RangoAparicionH72

/-!
  H73: resonancia compuesta y el bloqueo de potencias de primo.

  H72 cerro la ley `gcd(F_(2n), n) > 1` syss existe un primo `q | n` con
  `alpha_q | n`.  Aqui se extrae la consecuencia estructural de esa ley: los
  unicos antiprismas de orden potencia de primo que resuenan son los `5^k`.

  ## 1. Por que una potencia de primo no puede resonar

  `EsProyectivoPhi p n` significa `p | F_(2n)`, y por `proyectivo_dvd` el
  minimo periodo proyectivo `alpha_p` divide a todo periodo proyectivo.  Si
  `n = p^k`, entonces `alpha_p | p^k`; si ademas `alpha_p` es coprimo con `p`
  —lo que el auditor verifica para todo primo `q < 10^6`, porque
  `alpha_q | q - (5/q)`— y `alpha_p >= 2` (pues `F_2 = 1`), la unica salida
  seria `alpha_p = 1`, imposible.  La coprimalidad no es una hipotesis
  decorativa: es el contenido aritmetico `alpha_q | q -+ 1`, que viene de la
  estructura de cuerpo y que H73 deja como hipotesis del kernel.

  ## 2. El caso ramificado `q = 5`

  `alpha_5 = 5` (`5 | F_10 = 55`, y `5 !| F_2, F_4, F_6, F_8`), y los
  multiplos de un periodo proyectivo son proyectivos: `5^k` es siempre un
  periodo proyectivo modulo `5`.  La valoracion exacta es
  `v_5(F_(2n)) = v_5(n)`, de modo que `5^k` es el unico caso de potencia
  pura y su resonancia es exactamente `v_5(F_(2 5^k)) = k`.

  ## 3. Los testigos

  `alpha_q` para `q = 2, 3, 7, 13, 17` es `3, 2, 4, 7, 9`, todos coprimos
  con `q` y `>= 2`, luego ninguna potencia `q^k` resuena.  Los cinco casos
  entran al kernel via H72 (`min_proy_*`) y `decide` sobre enteros exactos.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace ResonanciaCompuestaH73

open Antiprisma2AdicoH71
open RangoAparicionH72
open LeyTresSumandosAntiprismaH66

/-! ## 1. La obstruccion -/

/-- **Bloqueo de potencias de primo.** Si `alpha` es el minimo periodo
proyectivo de `p`, `alpha >= 2` y `alpha` es coprimo con `p`, entonces
ninguna potencia `p^k` (`k > 0`) es un periodo proyectivo de `p`.

La prueba es la transferencia de minimalidad: `alpha | p^k` por
`proyectivo_dvd`, y la coprimalidad reduce eso a `alpha | 1`. -/
theorem no_proy_potencia (p α k : Nat) (hαpos : 0 < α) (hα2 : 2 ≤ α)
    (hper : EsProyectivoPhi p α)
    (hmin : ∀ d : Nat, 0 < d → d < α → ¬ EsProyectivoPhi p d)
    (hcop : Nat.Coprime p α) :
    ¬ EsProyectivoPhi p (p ^ k) := by
  intro h
  have hdvd : α ∣ p ^ k := proyectivo_dvd p α (p ^ k) hαpos hper hmin h
  have hcopk : Nat.Coprime α (p ^ k) := (Nat.Coprime.symm hcop).pow_right k
  have hone : α ∣ 1 := by
    have hg : α ∣ Nat.gcd α (p ^ k) := Nat.dvd_gcd (Nat.dvd_refl α) hdvd
    rw [hcopk.gcd_eq_one] at hg
    exact hg
  have hα1 : α = 1 := Nat.dvd_one.mp hone
  omega

/-! ## 2. El caso ramificado `q = 5` -/

/-- `5` divide a `F_10 = 55`, luego `5` es periodo proyectivo modulo `5`. -/
theorem proy_cinco : EsProyectivoPhi 5 5 := by
  unfold EsProyectivoPhi
  decide

/-- **Los multiplos de un periodo proyectivo son proyectivos**, aplicado a
`5`: toda potencia `5^k` (`k > 0`) es un periodo proyectivo modulo `5`. -/
theorem proy_cinco_potencia (k : Nat) (hk : 0 < k) : EsProyectivoPhi 5 (5 ^ k) := by
  induction k with
  | zero => omega
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · simpa using proy_cinco
      · rw [Nat.pow_succ]
        exact esProyectivo_multiplo 5 (5 ^ k) (ih hk') 5

/-- La valoracion 5-adica exacta en los tres primeros niveles:
`v_5(F_10) = 1`, `v_5(F_50) = 2`, `v_5(F_250) = 3`.  Es el motor de que
`5^k` resuene: `5^k | F_(2 5^k)` y `5^(k+1) ∤ F_(2 5^k)`. -/
def VsCinco (n v : Nat) : Prop :=
  (5 : Int) ^ v ∣ fib (2 * n) ∧ ¬ (5 : Int) ^ (v + 1) ∣ fib (2 * n)

theorem v5_cinco : VsCinco 5 1 := by unfold VsCinco; decide

theorem v5_veinticinco : VsCinco 25 2 := by unfold VsCinco; decide

theorem v5_ciento_veinticinco : VsCinco 125 3 := by unfold VsCinco; decide

/-- La resonancia de `5^k` leida en el lenguaje del censo: `5` divide a
`F_(2 5^k)` para todo `k >= 1`. -/
theorem cinco_resuena (k : Nat) (hk : 0 < k) :
    5 ∣ (fib (2 * 5 ^ k)).natAbs :=
  (proyectivo_iff_fib 5 (5 ^ k)).mp (proy_cinco_potencia k hk)

/-! ## 3. Los testigos `q = 2, 3, 7, 13, 17` -/

/-- `alpha_2 = 3`: `2 | F_6 = 8` y no divide a `F_2 = 1` ni a `F_4 = 3`. -/
theorem proy_dos : EsProyectivoPhi 2 3 := by unfold EsProyectivoPhi; decide

theorem min_proy_dos : ∀ d : Fin 3, 0 < d.val → ¬ EsProyectivoPhi 2 d.val := by
  unfold EsProyectivoPhi; decide

/-- `alpha_3 = 2`: `3 | F_4 = 3`. -/
theorem proy_tres : EsProyectivoPhi 3 2 := by unfold EsProyectivoPhi; decide

theorem min_proy_tres : ∀ d : Fin 2, 0 < d.val → ¬ EsProyectivoPhi 3 d.val := by
  unfold EsProyectivoPhi; decide

/-- Ninguna potencia de `2` resuena. -/
theorem no_potencia_dos (k : Nat) (_hk : 0 < k) : ¬ EsProyectivoPhi 2 (2 ^ k) :=
  no_proy_potencia 2 3 k (by decide) (by decide) proy_dos
    (min_bounded_proy min_proy_dos) (by decide)

/-- Ninguna potencia de `3` resuena. -/
theorem no_potencia_tres (k : Nat) (_hk : 0 < k) : ¬ EsProyectivoPhi 3 (3 ^ k) :=
  no_proy_potencia 3 2 k (by decide) (by decide) proy_tres
    (min_bounded_proy min_proy_tres) (by decide)

/-- Ninguna potencia de `7` resuena (`alpha_7 = 4` es coprimo con `7`). -/
theorem no_potencia_siete (k : Nat) (_hk : 0 < k) : ¬ EsProyectivoPhi 7 (7 ^ k) :=
  no_proy_potencia 7 4 k (by decide) (by decide) proy_siete
    (min_bounded_proy min_proy_siete) (by decide)

/-- Ninguna potencia de `13` resuena (`alpha_13 = 7`). -/
theorem no_potencia_trece (k : Nat) (_hk : 0 < k) : ¬ EsProyectivoPhi 13 (13 ^ k) :=
  no_proy_potencia 13 7 k (by decide) (by decide) proy_trece
    (min_bounded_proy min_proy_trece) (by decide)

/-- Ninguna potencia de `17` resuena (`alpha_17 = 9`). -/
theorem no_potencia_diecisiete (k : Nat) (_hk : 0 < k) :
    ¬ EsProyectivoPhi 17 (17 ^ k) :=
  no_proy_potencia 17 9 k (by decide) (by decide) proy_diecisiete
    (min_bounded_proy min_proy_diecisiete) (by decide)

/-- Los cinco casos concretos con `k = 1`, cerrados por `decide` sobre los
enteros exactos: `q = 2, 3, 7, 13, 17` no dividen a `F_(2q)`. -/
theorem cinco_negativos :
    ¬ EsProyectivoPhi 2 2 ∧ ¬ EsProyectivoPhi 3 3 ∧ ¬ EsProyectivoPhi 7 7 ∧
      ¬ EsProyectivoPhi 13 13 ∧ ¬ EsProyectivoPhi 17 17 := by
  unfold EsProyectivoPhi
  decide

end ResonanciaCompuestaH73
