import FormalizacionMonotile.Topologia.FactorizacionGeneralH102

/-!
  H103: la cota cuantitativa de la mitad -- y dos correcciones al relato.

  H101 y H102 dejaron escrito, en sus propios docstrings, que la cota estricta
  en las familias de `2` y `5` necesitaba `alfa_p <= (p + 1) / 2` para
  `p >= 7`, y que H98 solo daba `alfa_p <= p + 1` (`rango_dvd_vecino`).  Al ir
  a demostrarlo, la lectura del arbol obliga a corregir dos cosas:

  * **La cota estricta nunca necesito la mitad.**  H98 ya demuestra
    `rango_menor : alpha_p < p` para todo primo impar distinto de `5`, y lo
    hace **de la misma** `rango_dvd_mitad`: si `alpha_p | m` o `alpha_p | m+1`
    con `p = 2 m + 1`, entonces `alpha_p <= m + 1 < p`.  H99 ya levanta eso a
    `alfaTorre_menor : alpha_(p^k) < p^k`.  O sea: el docstring de H101
    describia como hueco algo que estaba probado tres hitos antes.

  * **La forma cuantitativa si es nueva, y si sirve.**  `alpha_p < p` es una
    desigualdad estricta; para **combinar** torres hace falta el valor, no la
    estricta: `alpha_p <= (p + 1) / 2`.  Eso no estaba enunciado y aqui se
    deriva como corolario de `rango_dvd_mitad` con `Nat.le_of_dvd`.  Es la
    pieza que la clasificacion de las familias excepcionales va a necesitar
    (comparar `lcm` de una parte `2` con el rango de una torre impar).

  * **El muro real de las familias mixtas es otro.**  `esRangoMul` (H100)
    necesita `Primo 2` y `Primo 5` para escribir el rango de `2 p` o `5 p`, y
    en el arbol no hay ninguna prueba concreta de `Primo n`: `Primo` exige la
    ley de Euclides como campo y el arbol solo la tiene como hipotesis.  Ese
    es el siguiente paso honesto, no la cota.

  ## Lo que queda probado y lo que no

  Probado: `rango_le_mitad` (la cota con `m`), `rango_le_mitad_div` (la forma
  `(p + 1) / 2`), `alfaTorre_le_mitad` (la misma en toda la torre) y
  `dos_alfaTorre_le` (la forma sin division, `2 alpha <= (p + 1) p^(k-1)`).

  No probado: `Primo 2` ni `Primo 5` (por eso no hay todavia rangos de `2p` ni
  de `5p`), y la clasificacion completa de los `m` con `alpha_m >= m`.
-/

set_option maxHeartbeats 1000000

namespace CotaMitadH103

open AnatomiaColisionesH76
open TorrePotenciasPrimoH99
open CotaAlphaIncondicionalH98

/-! ## 1. La cota de la mitad en el primo -/

/-- **`alpha_p <= m + 1` para `p = 2 m + 1`.**  La ley de Lucas de H98 dice que
el rango divide a `m` o a `m + 1`; con el rango positivo, dividir acota. -/
theorem rango_le_mitad (p m : Nat) (hp : Primo p) (h5 : p ≠ 5)
    (hodd : p = 2 * m + 1) : rango p ≤ m + 1 := by
  have hp1 : 1 < p := hp.1
  have hm0 : 0 < m := by omega
  rcases rango_dvd_mitad p m hp h5 hodd with h | h
  · have hle : rango p ≤ m := Nat.le_of_dvd hm0 h
    omega
  · exact Nat.le_of_dvd (Nat.succ_pos m) h

/-- **La cota fuerte: `alpha_p <= (p + 1) / 2`.**  Para todo primo impar
distinto de `5`.  Es la forma cuantitativa: la mitad del vecino. -/
theorem rango_le_mitad_div (p : Nat) (hp : Primo p) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    rango p ≤ (p + 1) / 2 := by
  obtain ⟨m, hm⟩ := existe_mitad p hp h2
  have hle := rango_le_mitad p m hp h5 hm
  have hdiv : (p + 1) / 2 = m + 1 := by omega
  omega

/-! ## 2. La cota en toda la torre -/

/-- **`alpha_(p^k) <= ((p + 1) / 2) p^(k-1)`.**  El orden del nivel `k` divide
al del nivel `1` levantado (H99) y el del nivel `1` es la mitad del vecino. -/
theorem alfaTorre_le_mitad (p k : Nat) (hp : Primo p) (h2 : p ≠ 2) (h5 : p ≠ 5)
    (hk : 1 ≤ k) : alfaTorre p k ≤ ((p + 1) / 2) * p ^ (k - 1) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hppos : 0 < p ^ (k - 1) := Nat.pow_pos hp0
  have hle : alfaTorre p k ≤ rango p * p ^ (k - 1) :=
    Nat.le_of_dvd (Nat.mul_pos (rango_pos p hp) hppos) (alfaTorre_dvd p hp k hk)
  have hmit : rango p ≤ (p + 1) / 2 := rango_le_mitad_div p hp h2 h5
  exact Nat.le_trans hle (Nat.mul_le_mul_right _ hmit)

/-- **La cota sin division.**  `2 alpha_(p^k) <= (p + 1) p^(k-1)`: la forma en
que la cota se compone sin arrastrar `Nat.div` por el camino. -/
theorem dos_alfaTorre_le (p k : Nat) (hp : Primo p) (h2 : p ≠ 2) (h5 : p ≠ 5)
    (hk : 1 ≤ k) : 2 * alfaTorre p k ≤ (p + 1) * p ^ (k - 1) := by
  have hle := alfaTorre_le_mitad p k hp h2 h5 hk
  have htwo : 2 * ((p + 1) / 2) ≤ p + 1 := Nat.mul_div_le (p + 1) 2
  have h1 : 2 * alfaTorre p k ≤ 2 * (((p + 1) / 2) * p ^ (k - 1)) :=
    Nat.mul_le_mul_left 2 hle
  have h2' : 2 * (((p + 1) / 2) * p ^ (k - 1)) =
      (2 * ((p + 1) / 2)) * p ^ (k - 1) := by rw [Nat.mul_assoc]
  have h3 : (2 * ((p + 1) / 2)) * p ^ (k - 1) ≤ (p + 1) * p ^ (k - 1) :=
    Nat.mul_le_mul_right _ htwo
  omega

end CotaMitadH103
