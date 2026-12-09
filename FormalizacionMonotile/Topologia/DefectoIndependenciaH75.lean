import FormalizacionMonotile.Topologia.CriterioRangoResonanciaH74

/-!
  H75: el defecto de independencia es el `gcd`; el grafo de colisiones entre
  los `m_p` no tiene grados de libertad libres.

  H74 cerro el criterio `p | F_(2n) <-> alpha_p | n` y describio el conjunto
  resonante como `M({m_p})` con `m_p = lcm(p, alpha_p)`.  La densidad de su
  complemento es `sum_d mu(d) / m_d` (Sanna--Tron), mientras que el producto
  ingenuo `prod_p (1 - 1/m_p)` supone que los sucesos `m_p | n` son
  independientes.  Aqui se demuestra de donde viene la diferencia.

  ## 1. El defecto por pares es el `gcd`

  Para dos enteros positivos, la identidad de Euler--Bezout aditiva

      gcd(a,b) * lcm(a,b) = a * b

  dice que el cociente `a*b / lcm(a,b)` —el factor que el producto
  independiente sobrecuenta— es exactamente `gcd(a,b)`.  El defecto no es
  un error de redondeo ni una cola, es la interseccion aritmetica de los dos
  conjuntos de multiplos.

  ## 2. Independencia exacta syss coprimalidad

  El cociente vale `1` —no hay defecto— exactamente cuando `gcd(a,b) = 1`,
  es decir, cuando `a` y `b` son coprimos.  La base `{5, 6}` de H74 es el
  caso limpio (`gcd 5 6 = 1`); el par `{m_2, m_3} = {6, 6}` es el caso
  maximamente defectuoso (`gcd 6 6 = 6`).

  ## 3. Las colisiones no se agotan en `{2, 3}`

  `gcd(m_5, m_11) = gcd(5, 55) = 5` y `gcd(m_7, m_13) = gcd(28, 91) = 7`:
  el defecto reaparece en pares que no contienen ni a `2` ni a `3`.  Por eso
  ninguna correccion finita sobre `{2, 3}` puede convertir el producto en una
  identidad; la correccion es la serie completa de defectos de `lcm`.

  ## 4. La descomposicion modulo `30`, exacta y trivial

  `M({5, 6}) = M({5}) union M({6})` porque `M` conmuta con la union, y
  `lcm(5, 6) = 30`.  El censo de `n <= 100` se parte en `33` de la base y
  `3` residuales (`28, 56, 91`), que suman los `36` de H74.  La particion es
  exacta, pero no explica la densidad: solo separa lo que ya estaba separado.
-/

open Antiprisma2AdicoH71
open RangoAparicionH72
open LeyTresSumandosAntiprismaH66
open ResonanciaCompuestaH73
open CriterioRangoResonanciaH74

namespace DefectoIndependenciaH75

/-! ## 1. El defecto por pares es el `gcd` -/

/-- `gcd(a,b) * lcm(a,b) = a * b` es la identidad de Euler--Bezout aditiva.
El factor que un producto independiente sobrecuenta, `a*b / lcm(a,b)`, es
entonces exactamente `gcd(a,b)`. -/
theorem defecto_par (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    a * b / Nat.lcm a b = Nat.gcd a b := by
  have hl : 0 < Nat.lcm a b := Nat.lcm_pos ha hb
  have h : a * b = Nat.lcm a b * Nat.gcd a b := (Nat.lcm_mul_gcd a b).symm
  rw [h]
  exact Nat.mul_div_right (Nat.gcd a b) hl

/-- No hay defecto syss los dos enteros son coprimos.  Es la forma exacta de
la hipotesis de independencia que el producto de Euler supone. -/
theorem independencia_iff_coprime (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    a * b / Nat.lcm a b = 1 ↔ Nat.Coprime a b := by
  rw [defecto_par a b ha hb, Nat.coprime_iff_gcd_eq_one]

/-- La base `{5, 6}` de H74 es el caso sin defecto: `gcd 5 6 = 1`. -/
theorem base_sin_defecto : 5 * 6 / Nat.lcm 5 6 = 1 := by decide

/-- El par `{m_2, m_3} = {6, 6}` es el caso maximamente defectuoso: el
cociente es `6`, no `1`. -/
theorem defecto_dos_tres : 6 * 6 / Nat.lcm 6 6 = 6 := by decide

/-- La independencia falla ya en el primer par: `6 * 6 / lcm(6,6) != 1`. -/
theorem no_independencia_dos_tres : ¬ (6 * 6 / Nat.lcm 6 6 = 1) := by decide

/-! ## 2. La interseccion de multiplos es el `lcm` -/

/-- `m_a | n` y `m_b | n` syss `lcm(m_a, m_b) | n`.  Es la razon de que la
densidad de la interseccion sea `1/lcm` y no `1/(m_a m_b)`. -/
theorem interseccion_multiplos (a b n : Nat) :
    a ∣ n ∧ b ∣ n ↔ Nat.lcm a b ∣ n :=
  Nat.lcm_dvd_iff.symm

/-- Con `m_5 = 5` y `m_6 = 6`: ser multiplo de ambos es serlo de `30`. -/
theorem treinta_iff (n : Nat) : 30 ∣ n ↔ 5 ∣ n ∧ 6 ∣ n := by
  rw [← (by decide : Nat.lcm 5 6 = 30)]
  exact Nat.lcm_dvd_iff

/-! ## 3. Las colisiones fuera de `{2, 3}` -/

/-- `Colisiona a b` significa que los dos periodos comparten un factor. -/
def Colisiona (a b : Nat) : Prop := 1 < Nat.gcd a b

instance colisionaDecidable (a b : Nat) : Decidable (Colisiona a b) := by
  unfold Colisiona
  infer_instance

/-- `m_2 = m_3 = 6`: la colision de H74. -/
theorem colision_dos_tres : Colisiona 6 6 := by decide

/-- `m_5 = 5`, `m_11 = 55`: colision que no toca ni a `2` ni a `3`. -/
theorem colision_cinco_once : Colisiona 5 55 := by decide

/-- `m_7 = 28`, `m_13 = 91`: otra colision fuera de `{2, 3}`. -/
theorem colision_siete_trece : Colisiona 28 91 := by decide

/-- `m_2 = 6`, `m_17 = 153`: el factor `3` enlaza la fibra del `2` con la
del `17`, extendiendo la componente conexa. -/
theorem colision_dos_diecisiete : Colisiona 6 153 := by decide

/-- `m_2 = 6`, `m_7 = 28`: el factor `2` enlaza la fibra del `2` con la del
`7`.  Con `colision_siete_trece`, la cadena `2 - 7 - 13` queda conectada. -/
theorem colision_dos_siete : Colisiona 6 28 := by decide

/-! ## 4. La base modulo `30` y su censo exacto -/

/-- Todo multiplo de `5` o de `6` resuena: es la union `M({5, 6})`. -/
theorem resuena_base30 (n : Nat) (hn : 0 < n) (h : 5 ∣ n ∨ 6 ∣ n) :
    Resuena n := by
  cases h with
  | inl h5 => exact resuena_de_multiplo_cinco n hn h5
  | inr h6 => exact resuena_de_seis n hn h6

/-- `n <= 100`: la base modulo `30` aporta `33` resonantes. -/
theorem censo_cien_base30 :
    ((List.range 100).filter
      (fun k => decide (5 ∣ (k + 1) ∨ 6 ∣ (k + 1)))).length = 33 := by
  decide

/-- `n <= 100`: el residuo fuera de `M({5, 6})` aporta `3` resonantes. -/
theorem censo_cien_residual :
    ((List.range 100).filter
      (fun k => decide (Resuena (k + 1) ∧ ¬ (5 ∣ (k + 1) ∨ 6 ∣ (k + 1))))).length
      = 3 := by
  decide

/-- Los tres residuales de `n <= 100` son exactamente `28`, `56` y `91`. -/
theorem residual_cien :
    ((List.range 100).filter
      (fun k => decide (Resuena (k + 1) ∧ ¬ (5 ∣ (k + 1) ∨ 6 ∣ (k + 1))))).map
      (fun k => k + 1) = [28, 56, 91] := by
  decide

/-- La descomposicion del censo de H74: `33 + 3 = 36`. -/
theorem censo_cien_descompone : 33 + 3 = 36 := by decide

end DefectoIndependenciaH75
