import FormalizacionMonotile.Topologia.FrobeniusPhiH97
import FormalizacionMonotile.Topologia.OrdenConstructivoH94
import FormalizacionMonotile.Topologia.LucasDescensoH78

/-!
  H98: el rango de aparicion deja de ser una medicion.

  H77 redujo la conexidad del grafo de colisiones a un input aritmetico local,
  `alpha_p < p` para todo primo fuera de `{2, 5}`, y H78 lo reescribio como la
  ley de Lucas `z(p) | p +- 1`, que entraba como hipotesis.  H97 demuestra la
  congruencia de Frobenius

      `phi^(p-1) = 1`   o   `phi^(p+1) = -1   (mod p)`,

  que es la fuente de esa ley.  Aqui se compone todo y el input desaparece: el
  rango se **define** por el orden construido de H94 y las dos cotas se
  demuestran en el kernel.

  ## 1. El testigo uniforme

  Para un primo `p` hay tres dietas de exponente que devuelve `1`:

  * `p = 2`: `phi^6 = 1 (mod 2)`, por `decide`;
  * `p = 5`: `phi^20 = 1 (mod 5)` (`H94`) y `20 | 120`, porque `5` es el primo
    ramificado y `p^2 - 1 = 24` **no** alcanza (aqui `p(p^2-1)` si: `120`);
  * `p` impar distinto de `5`: la rama de Frobenius de H97, con
    `2m | p(p-1)(p+1)` o `4(m+1) | p(p-1)(p+1)`.

  De ahi `techo p = p (p-1) (p+1)`, un unico exponente para todo primo.  Con el
  testigo, `esOrdenMod_ordenDe` de H94 da el orden sin escanear nada.

  ## 2. El rango y sus dos cotas

  `rango p = ord_p(phi) / gcd(ord_p(phi), 4)` es el `alpha_p` de H93/H72.  Con
  el orden en la mano:

  * **cota inferior** `2 <= rango p`: si fuera `1`, `phi^4 = 1 (mod p)` y
    `fib_iff_pot_cuatro` daria `p | F_2 = 1`;
  * **cota superior** `rango p < p`: Frobenius deja `rango p | m` (rama
    escindida) o `rango p | m + 1` (rama inerte), y en los dos casos el
    cociente es menor que `p = 2m+1`.  Se prueba en la forma fuerte
    `rango_dvd_mitad`, que es la ley de Lucas ya demostrada: el rango divide a
    la mitad `(p +- 1)/2`.

  ## 3. La conexidad

  H77 pedia `f n < n` para **todo** `n >= 3`, y eso es falso para el rango
  verdadero: `alpha_25 = 25`.  Por eso H98 no instancia `conecta_de_rangos`
  sino el descenso sobre primos de H78: en un primo se baja al rango (menor que
  `p`), y del rango se baja a un factor primo suyo (`existe_primo_dvd`), que ya
  es menor.  El puente sigue siendo `5 - 31 - 3 - 2`, con los valores exactos
  `rango 5 = 5` y `rango 2 = 3`.

  ## Lo que queda probado y lo que no

  Probado: el testigo uniforme, `2 <= alpha_p < p` para todo primo `p != 2, 5`,
  y la conexidad `Conecta (periodo p (alpha_p)) (periodo 2 (alpha_2))` para
  todo primo `p`, sin hipotesis medidas ni axiomas nuevos.

  No probado: nada de homologia (H77 ya la refuto en grado `2`); y el valor
  `alpha_5 = 5` se calcula con `ordenDe 5 120 = 20` por `decide`, no por teoria
  de ramificacion.
-/

set_option maxHeartbeats 1000000

namespace CotaAlphaIncondicionalH98

open LevantamientoBinomialH86
open AnatomiaColisionesH76
open OrdenConstructivoH94
open PuenteOrdenImparH89
open TorreAlphaExactaH93
open LeyTresSumandosAntiprismaH66

/-! ## 1. El testigo uniforme -/

/-- Exponente que devuelve `1` modulo todo primo: `p (p-1) (p+1)`. -/
def techo (p : Nat) : Nat := p * (p - 1) * (p + 1)

/-- El techo es positivo en todo primo. -/
theorem techo_pos (p : Nat) (hp : Primo p) : 0 < techo p := by
  have h1 : 1 < p := hp.1
  have h2 : 0 < p - 1 := by omega
  have h3 : 0 < p + 1 := by omega
  unfold techo
  exact Nat.mul_pos (Nat.mul_pos (by omega) h2) h3

/-- **Rama escindida.**  Con `p = 2m+1`, la mitad `2m = p-1` divide al techo. -/
theorem dosm_dvd_techo (p m : Nat) (h : p = 2 * m + 1) : 2 * m ∣ techo p := by
  have hp1 : p - 1 = 2 * m := by omega
  refine ⟨p * (p + 1), ?_⟩
  unfold techo
  rw [hp1, Nat.mul_comm p (2 * m), Nat.mul_assoc]

/-- **Rama inerte.**  Con `p = 2m+1`, el exponente `2(m+1) = p+1` entra dos
veces en el techo: `4(m+1) = 2 (2 (m+1))` lo divide. -/
theorem cuatro_dvd_techo (p m : Nat) (h : p = 2 * m + 1) :
    2 * (2 * (m + 1)) ∣ techo p := by
  have hp1 : p - 1 = 2 * m := by omega
  have hp2 : p + 1 = 2 * (m + 1) := by omega
  refine ⟨p * m, ?_⟩
  unfold techo
  rw [hp1, hp2]
  ac_rfl

/-- **De un retorno a sus multiplos.**  Si `phi^k = 1` y `k | j`, entonces
`phi^j = 1`: se escribe `j = k c`, se factoriza `pot (c*k)` y se aplica
`cong_pot`. -/
theorem cong_de_multiplo (q k j : Nat) (h : CongZPhi q (pot k phi) uno) (hd : k ∣ j) :
    CongZPhi q (pot j phi) uno := by
  obtain ⟨c, hc⟩ := hd
  have h1 : pot j phi = pot c (pot k phi) := by
    rw [hc, Nat.mul_comm k c, EscaleraImparH88.pot_mul]
  rw [h1]
  have hp := BaseImparRamificacionH87.cong_pot q c (pot k phi) uno h
  rwa [TorreAlphaExactaH93.pot_uno_pot] at hp

/-- Un primo impar distinto de dos se escribe `2m+1`. -/
theorem existe_mitad (p : Nat) (hp : Primo p) (h2 : p ≠ 2) : ∃ m, p = 2 * m + 1 := by
  have hd : 2 ∣ p + 1 := LucasDescensoH78.dos_dvd_succ_of_primo p hp h2
  obtain ⟨k, hk⟩ := hd
  exact ⟨k - 1, by omega⟩

/-- **El techo devuelve `1` en todo primo.**  Tres casos: `p = 2` (`6`), `p = 5`
(`120 = 20 * 6`, con el testigo de H94) y la dicotomia de Frobenius de H97. -/
theorem cong_techo (p : Nat) (hp : Primo p) : CongZPhi p (pot (techo p) phi) uno := by
  by_cases h2 : p = 2
  · subst h2
    decide
  · by_cases h5 : p = 5
    · subst h5
      exact cong_de_multiplo 5 20 (techo 5) OrdenConstructivoH94.testigo_cinco.1
        ⟨6, by decide⟩
    · obtain ⟨m, hm⟩ := existe_mitad p hp h2
      rcases FrobeniusPhiH97.frobenius_ramas p m hp h5 hm with h | h
      · exact cong_de_multiplo p (2 * m) (techo p) h (dosm_dvd_techo p m hm)
      · have h4 : CongZPhi p (pot (2 * (2 * (m + 1))) phi) uno :=
          OrdenConstructivoH94.cong_uno_de_menos_uno p (2 * (m + 1)) h
        exact cong_de_multiplo p (2 * (2 * (m + 1))) (techo p) h4
          (cuatro_dvd_techo p m hm)

/-! ## 2. El rango de aparicion -/

/-- El orden de `phi` modulo `p`, tomado con el testigo `techo p`. -/
def ordPhi (p : Nat) : Nat := ordenDe p (techo p)

/-- El rango de aparicion `alpha_p = ord / gcd(ord, 4)`, el de H93. -/
def rango (p : Nat) : Nat := ordPhi p / Nat.gcd (ordPhi p) 4

/-- El orden construido satisface la especificacion completa. -/
theorem ordPhi_spec (p : Nat) (hp : Primo p) : EsOrdenMod p phi (ordPhi p) :=
  esOrdenMod_ordenDe p (techo p) (techo_pos p hp) (cong_techo p hp)

/-- El rango es positivo. -/
theorem rango_pos (p : Nat) (hp : Primo p) : 0 < rango p := by
  have hd := orden_pos p phi (ordPhi p) (ordPhi_spec p hp)
  have hg : 0 < Nat.gcd (ordPhi p) 4 := Nat.gcd_pos_of_pos_left 4 hd
  exact Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left (ordPhi p) 4)) hg

/-- **Cota inferior.**  `2 <= alpha_p`: si el rango fuera `1`, `p` dividiria a
`F_2 = 1`, que es `fib_iff_alfa` con `n = 1`. -/
theorem rango_dos_le (p : Nat) (hp : Primo p) : 2 ≤ rango p := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hpos := rango_pos p hp
  have hne : rango p ≠ 1 := by
    intro h1
    have hiff := TorreAlphaExactaH93.fib_iff_alfa p (ordPhi p) hp0 (ordPhi_spec p hp) 1
    have hdvd : (p : Int) ∣ fib (2 * 1) := by
      rw [hiff]
      show rango p ∣ 1
      rw [h1]
      exact Nat.dvd_refl 1
    have hfib : fib (2 * 1) = 1 := by decide
    rw [hfib] at hdvd
    have hnat : p ∣ 1 := Int.ofNat_dvd.mp hdvd
    have hone : p = 1 := Nat.dvd_one.mp hnat
    have hp1 : 1 < p := hp.1
    omega
  omega

/-- **La ley de Lucas, demostrada.**  Para `p = 2m+1` primo distinto de `5`, el
rango divide a la mitad: `m` en la rama escindida, `m+1` en la inerte. -/
theorem rango_dvd_mitad (p m : Nat) (hp : Primo p) (h5 : p ≠ 5) (hodd : p = 2 * m + 1) :
    rango p ∣ m ∨ rango p ∣ m + 1 := by
  have hord := ordPhi_spec p hp
  have hdpos := orden_pos p phi (ordPhi p) hord
  have hm1 : 1 ≤ m := by have := hp.1; omega
  rcases FrobeniusPhiH97.frobenius_ramas p m hp h5 hodd with h | h
  · left
    have h4 : CongZPhi p (pot (4 * m) phi) uno :=
      cong_de_multiplo p (2 * m) (4 * m) h ⟨2, by omega⟩
    have hdvd : ordPhi p ∣ 4 * m :=
      orden_minimo p phi (ordPhi p) hord (4 * m) (by omega) h4
    exact (TorreAlphaExactaH93.dvd_cuatro_iff_div (ordPhi p) m hdpos).1 hdvd
  · right
    have h4 : CongZPhi p (pot (4 * (m + 1)) phi) uno := by
      have hh := OrdenConstructivoH94.cong_uno_de_menos_uno p (2 * (m + 1)) h
      rwa [show 2 * (2 * (m + 1)) = 4 * (m + 1) by omega] at hh
    have hdvd : ordPhi p ∣ 4 * (m + 1) :=
      orden_minimo p phi (ordPhi p) hord (4 * (m + 1)) (by omega) h4
    exact (TorreAlphaExactaH93.dvd_cuatro_iff_div (ordPhi p) (m + 1) hdpos).1 hdvd

/-- **La ley de Lucas en su forma clasica.**  `alpha_p` divide a `p-1` o a
`p+1`; lo que H78 pedia como hipotesis (`hdiv`), aqui es teorema. -/
theorem rango_dvd_vecino (p : Nat) (hp : Primo p) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    rango p ∣ p - 1 ∨ rango p ∣ p + 1 := by
  obtain ⟨m, hm⟩ := existe_mitad p hp h2
  rcases rango_dvd_mitad p m hp h5 hm with h | h
  · left
    have h1 : p - 1 = 2 * m := by omega
    rw [h1]
    exact Nat.dvd_trans h ⟨2, by omega⟩
  · right
    have h1 : p + 1 = 2 * (m + 1) := by omega
    rw [h1]
    exact Nat.dvd_trans h ⟨2, by omega⟩

/-- **Cota superior.**  `alpha_p < p` para todo primo impar distinto de `5`. -/
theorem rango_menor (p : Nat) (hp : Primo p) (h2 : p ≠ 2) (h5 : p ≠ 5) : rango p < p := by
  obtain ⟨m, hm⟩ := existe_mitad p hp h2
  have hp1 : 1 < p := hp.1
  have hpos := rango_pos p hp
  have hm1 : 1 ≤ m := by omega
  have hm0 : 0 < m := by omega
  rcases rango_dvd_mitad p m hp h5 hm with h | h
  · have hle : rango p ≤ m := Nat.le_of_dvd hm0 h
    have hmp : m < p := by omega
    omega
  · have hle : rango p ≤ m + 1 := Nat.le_of_dvd (by omega) h
    have hmp : m + 1 < p := by omega
    omega

/-! ## 3. Los dos valores exactos de la base -/

/-- `alpha_5 = 5`: el orden de `phi` modulo `5` es `20` (primo ramificado). -/
theorem rango_cinco : rango 5 = 5 := by
  have htecho : techo 5 = 120 := by decide
  have h20 : ordenDe 5 120 = 20 := by decide
  unfold rango ordPhi
  rw [htecho, h20]
  decide

/-- `alpha_2 = 3`: `phi^3 = 1` modulo `2` y ningun exponente menor. -/
theorem rango_dos : rango 2 = 3 := by
  have htecho : techo 2 = 6 := by decide
  have h6 : ordenDe 2 6 = 3 := by decide
  unfold rango ordPhi
  rw [htecho, h6]
  decide

/-- El puente `5 - 31 - 3 - 2` de H77, ahora con los valores del rango. -/
theorem puente : DescensoNervioH77.Conecta (periodo 5 (rango 5)) (periodo 2 (rango 2)) := by
  rw [rango_cinco, rango_dos]
  exact DescensoNervioH77.cadena_cinco_dos

/-! ## 4. La conexidad incondicional -/

/-- **La conexidad del grafo de colisiones, sin input medido.**  Todo primo
conecta su periodo con `m_2`: en un primo se baja al rango (que es menor), y
del rango se baja a un factor primo suyo, que ya es menor para la induccion
fuerte.  La excepcion `5` la cubre el puente. -/
theorem conexidad :
    ∀ p, Primo p → DescensoNervioH77.Conecta (periodo p (rango p)) (periodo 2 (rango 2)) := by
  intro p
  induction p using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hn2 : n = 2
    · subst hn2
      exact DescensoNervioH77.Conecta.refl _
    · by_cases hn5 : n = 5
      · subst hn5
        exact puente
      · have hn0 : 0 < n := by have := hn.1; omega
        have hposn := rango_pos n hn
        have hlt : rango n < n := rango_menor n hn hn2 hn5
        obtain ⟨r, hrp, hrd⟩ := LucasDescensoH78.existe_primo_dvd (rango n) (rango_dos_le n hn)
        have hr1 : 1 < r := hrp.1
        have hr0 : 0 < r := by omega
        have hle : r ≤ rango n := Nat.le_of_dvd (by have := rango_pos n hn; omega) hrd
        have hrlt : r < n := Nat.lt_of_le_of_lt hle hlt
        have hrpos : 0 < rango r := rango_pos r hrp
        have harista : DescensoNervioH77.Conecta (periodo n (rango n)) (periodo r (rango r)) :=
          DescensoNervioH77.Conecta.arista _ _ (DescensoNervioH77.arista_de_factor_comun _ _ r
            (periodo_pos n (rango n) hn0 hposn)
            (periodo_pos r (rango r) hr0 hrpos)
            hr1
            (Nat.dvd_trans hrd (Nat.dvd_lcm_right n (rango n)))
            (Nat.dvd_lcm_left r (rango r)))
        exact DescensoNervioH77.Conecta.trans _ _ _ harista (ih r hrlt hrp)

end CotaAlphaIncondicionalH98
