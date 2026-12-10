import FormalizacionMonotile.Topologia.DescensoNervioH77

/-!
  H78a: de la ley de aparicion de Fibonacci al descenso.

  H77 dejo la conexidad del grafo de colisiones reducida a un input aritmetico
  local: `alpha_p < p` para todo primo fuera de `{2, 5}`.  Aqui se demuestra
  ese input en el kernel a partir de su unica fuente, el teorema de Lucas
  (1878):

    `z(p) | p - (5/p)`,  con `(5/p)` el simbolo de Legendre,

  del que solo se usa la parte aritmetica: para `p` primo impar, `z(p)` divide
  a `p - 1` o a `p + 1`, y nada mas.  Eso basta:

  * si `z | p - 1`, entonces `z <= p - 1 < p`;
  * si `z | p + 1` y `z < p + 1`, todo multiplo propio es `<= (p+1)/2 < p`;
  * si `z | p + 1` y `z = p + 1`, entonces `p + 1` es par y `z / gcd(z,2) =
    (p+1)/2 < p`.

  El rango proyectivo es `alfa z = z / gcd(z, 2)`, que es la cantidad que H72
  midio y H77 uso.  Con esto la conexidad deja de depender de una medicion: el
  auditor de H77 sigue midiendo `z(p) | p +- 1` hasta `10^6`, pero como
  *contraste* de un teorema conocido, no como su sustituto.

  ## El descenso sobre primos

  H77 bajo el descenso sobre `2 <= p`, pero el paso aritmetico solo esta
  probado para primos.  Aqui el descenso se escribe por induccion fuerte sobre
  primos: en el paso se toma un factor primo `r` del rango, y como el rango es
  menor que `p`, `r < p` y la hipotesis inductiva se aplica a `r`.  La
  existencia de ese factor primo no usa el teorema fundamental de la
  aritmetica: se prueba por induccion fuerte, y la irreducibilidad da la
  propiedad de Euclides con `Nat.Coprime`.

  ## Lo que NO se demuestra aqui

  El teorema de Lucas mismo no se formaliza: `z(p) | p - (5/p)` entra como
  hipotesis (`hdiv`).  Lo que se demuestra es que **esa** hipotesis, y no una
  desigualdad ad hoc, implica `alfa_p < p` y por tanto la conexidad.  Tampoco se
  dice nada del caso `p = 5` (`z(5) = 5`), que sigue siendo la excepcion
  geometrica con su puente `5 - 31 - 3 - 2`.
-/

set_option maxHeartbeats 1000000

namespace LucasDescensoH78

open AnatomiaColisionesH76
open DescensoNervioH77

/-! ## 1. El rango proyectivo -/

/-- Rango proyectivo del periodo: `z / gcd(z, 2)`.  Es `alpha_p` de H72. -/
def alfa (z : Nat) : Nat := z / z.gcd 2

/-- El rango nunca supera al periodo. -/
theorem alfa_le (z : Nat) : alfa z ≤ z :=
  Nat.div_le_self z _

/-- Valores pequenos, para fijar la definicion. -/
theorem alfa_cuatro : alfa 4 = 2 := by decide

theorem alfa_seis : alfa 6 = 3 := by decide

theorem alfa_cinco : alfa 5 = 5 := by decide

theorem alfa_tres : alfa 3 = 3 := by decide

/-! ## 2. La paridad de un primo distinto de dos -/

/-- Un primo distinto de `2` es impar, escrito como divisibilidad: `2` divide a
`p + 1`.  Se usa solo la lista de divisores triviales, no la propiedad de
Euclides. -/
theorem dos_dvd_succ_of_primo (p : Nat) (hp : Primo p) (h2 : p ≠ 2) :
    2 ∣ p + 1 := by
  have hnot : ¬ 2 ∣ p := by
    intro hd
    rcases primo_dvd_self p 2 hp hd with h | h
    · exact absurd h (by decide)
    · exact absurd h.symm h2
  have hmod : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hnot
    · exact h
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hmod])

/-! ## 3. El paso aritmetico: `z | p +- 1` implica `alfa z < p` -/

/-- **De Lucas al rango.**  Para `p` primo distinto de `2`, si el periodo divide
a `p - 1` o a `p + 1`, el rango proyectivo es estrictamente menor que `p`.  No
se usa la minimalidad de `z`: es una desigualdad sobre un divisor, valida para
cualquier multiplo del periodo. -/
theorem alfa_menor_de_divisor (p z : Nat) (hp : Primo p) (h2 : p ≠ 2)
    (h : z ∣ p - 1 ∨ z ∣ p + 1) : alfa z < p := by
  have hp1 : 1 < p := hp.1
  rcases h with h | h
  · -- `z | p - 1`: el divisor es menor que `p`
    have hpos : 0 < p - 1 := by omega
    have hle : z ≤ p - 1 := Nat.le_of_dvd hpos h
    have hlt : p - 1 < p := by omega
    have hz : alfa z ≤ z := alfa_le z
    omega
  · -- `z | p + 1`: o es propio, o es `p + 1` y entonces el rango es la mitad
    have hpos : 0 < p + 1 := by omega
    have hle : z ≤ p + 1 := Nat.le_of_dvd hpos h
    rcases Nat.lt_or_ge z (p + 1) with hlt | hge
    · obtain ⟨k, hk⟩ := h
      have hk2 : 2 ≤ k := by
        have hk0 : k ≠ 0 := by
          intro h0
          rw [h0] at hk
          simp at hk
        have hk1 : k ≠ 1 := by
          intro h1
          rw [h1, Nat.mul_one] at hk
          omega
        omega
      have hz2 : 2 * z ≤ p + 1 := by
        rw [hk]
        calc 2 * z = z * 2 := Nat.mul_comm 2 z
          _ ≤ z * k := Nat.mul_le_mul_left z hk2
      have hzp : z < p := by omega
      exact Nat.lt_of_le_of_lt (alfa_le z) hzp
    · -- `z = p + 1`: `p + 1` es par y el rango es `(p+1)/2`
      have hzeq : z = p + 1 := Nat.le_antisymm hle hge
      have hgcd : z.gcd 2 = 2 := by
        rw [hzeq]
        exact Nat.gcd_eq_right (dos_dvd_succ_of_primo p hp h2)
      have hvalor : alfa z = (p + 1) / 2 := by
        unfold alfa
        rw [hgcd, hzeq]
      rw [hvalor]
      omega

/-! ## 4. Un factor primo de todo entero mayor que uno -/

/-- **Euclides desde la irreducibilidad.**  Un entero mayor que uno cuyos unicos
divisores son `1` y el mismo es primo en el sentido de H76.  La propiedad de
Euclides sale del `gcd`: si `p | a*b` y `p` no divide a `a`, el `gcd(p,a)` no
puede ser `p`, luego es `1`, y `p` divide a `b`. -/
theorem primo_de_irreducible (n : Nat) (h1 : 1 < n)
    (hdiv : ∀ d, d ∣ n → d = 1 ∨ d = n) : Primo n := by
  refine ⟨h1, ?_, hdiv⟩
  intro a b hab
  by_cases ha : n ∣ a
  · exact Or.inl ha
  · refine Or.inr ?_
    have hcop : Nat.gcd n a = 1 := by
      have hg : Nat.gcd n a ∣ n := Nat.gcd_dvd_left n a
      rcases hdiv (Nat.gcd n a) hg with h | h
      · exact h
      · exfalso
        apply ha
        rw [← h]
        exact Nat.gcd_dvd_right n a
    have hab' : n ∣ b * a := by rw [Nat.mul_comm]; exact hab
    exact Nat.Coprime.dvd_of_dvd_mul_right hcop hab'

/-- Si `n` no es primo y `n >= 2`, tiene un divisor propio mayor que uno. -/
theorem existe_factor_propio (n : Nat) (hn : 2 ≤ n) (h : ¬ Primo n) :
    ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n := by
  by_cases hex : ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n
  · exact hex
  · exfalso
    apply h
    refine primo_de_irreducible n (by omega) ?_
    intro d hd
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · refine Or.inr ?_
      by_cases hdn : d = n
      · exact hdn
      · exfalso
        apply hex
        refine ⟨d, ?_, ?_, hd⟩
        · have hd0 : d ≠ 0 := by
            intro h0
            rw [h0, Nat.zero_dvd] at hd
            omega
          omega
        · have hle : d ≤ n := Nat.le_of_dvd (by omega) hd
          omega

/-- **Todo entero mayor que uno tiene un factor primo.**  Induccion fuerte: o es
primo, o tiene un divisor propio, al que se aplica la hipotesis inductiva. -/
theorem existe_primo_dvd (n : Nat) (hn : 2 ≤ n) : ∃ r, Primo r ∧ r ∣ n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hpn : Primo n
    · exact ⟨n, hpn, Nat.dvd_refl n⟩
    · obtain ⟨d, hd2, hdlt, hdd⟩ := existe_factor_propio n hn hpn
      obtain ⟨r, hrp, hrd⟩ := ih d hdlt hd2
      exact ⟨r, hrp, Nat.dvd_trans hrd hdd⟩

/-! ## 5. La conexidad, sin input medido -/

/-- **Conexidad a partir de Lucas.**  Con `z : Nat -> Nat` cualquier funcion que
divida a `p - 1` o a `p + 1` en todo primo impar, y con rango al menos dos, el
rango es menor que `p`, tiene un factor primo `r < p`, y la induccion fuerte
conecta cada primo con `m_2`.  La unica excepcion sigue siendo `5`, cubierta
por el puente. -/
theorem conexidad_de_lucas
    (z : Nat → Nat)
    (hdiv : ∀ p, Primo p → p ≠ 2 → z p ∣ p - 1 ∨ z p ∣ p + 1)
    (hmin : ∀ p, Primo p → 2 ≤ alfa (z p))
    (hpuente : Conecta (periodo 5 (alfa (z 5))) (periodo 2 (alfa (z 2)))) :
    ∀ p, Primo p → Conecta (periodo p (alfa (z p))) (periodo 2 (alfa (z 2))) := by
  intro p
  induction p using Nat.strongRecOn with
  | _ n ih =>
    intro hpn
    by_cases hn2 : n = 2
    · subst hn2
      exact Conecta.refl _
    · by_cases hn5 : n = 5
      · subst hn5
        exact hpuente
      · -- el paso: factor primo del rango, estrictamente menor que `n`
        have hn1 : 1 < n := hpn.1
        have hn0 : 0 < n := by omega
        have ha2 : 2 ≤ alfa (z n) := hmin n hpn
        have ha0 : 0 < alfa (z n) := by omega
        have halt : alfa (z n) < n :=
          alfa_menor_de_divisor n (z n) hpn hn2 (hdiv n hpn hn2)
        obtain ⟨r, hrp, hrd⟩ := existe_primo_dvd (alfa (z n)) ha2
        have hr1 : 1 < r := hrp.1
        have hr0 : 0 < r := by omega
        have hle : r ≤ alfa (z n) := Nat.le_of_dvd ha0 hrd
        have hrlt : r < n := Nat.lt_of_le_of_lt hle halt
        have hra0 : 0 < alfa (z r) := by
          have := hmin r hrp
          omega
        -- la arista y la hipotesis inductiva
        have harista : Conecta (periodo n (alfa (z n))) (periodo r (alfa (z r))) :=
          Conecta.arista _ _ (arista_de_factor_comun _ _ r
            (periodo_pos n (alfa (z n)) hn0 ha0)
            (periodo_pos r (alfa (z r)) hr0 hra0)
            hr1
            (Nat.dvd_trans hrd (Nat.dvd_lcm_right n (alfa (z n))))
            (Nat.dvd_lcm_left r (alfa (z r))))
        exact Conecta.trans _ _ _ harista (ih r hrlt hrp)

end LucasDescensoH78
