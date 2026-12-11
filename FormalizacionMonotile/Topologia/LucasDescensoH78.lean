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
  aritmetica: se prueba con una busqueda acotada sobre los divisores
  (`menorHasta`, seccion 4b), sin axioma de eleccion, y la irreducibilidad da
  la propiedad de Euclides con `Nat.Coprime`.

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

/-! ## 4b. La busqueda acotada: el testigo computable -/

/-- Busqueda del **menor** divisor `>= 2` de `n` que no pasa de `k`; devuelve
`0` si no hay ninguno.  El test es `decide` sobre `Nat` (`% 0`, `<=` y `= 0`),
todas decidibles con instancias computables: **no entra `Classical.choice`**.
Es el testigo que sustituye a la eleccion implicita de `existe_factor_propio`. -/
def menorHasta (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      if decide (menorHasta n k = 0) && decide (2 ≤ k + 1) && decide (n % (k + 1) = 0)
      then k + 1
      else menorHasta n k

/-- Ecuacion de la busqueda, por `rfl`: no hay lema de unfolding que probar. -/
theorem menorHasta_succ (n k : Nat) :
    menorHasta n (k + 1) =
      (if decide (menorHasta n k = 0) && decide (2 ≤ k + 1) && decide (n % (k + 1) = 0)
       then k + 1 else menorHasta n k) := rfl

/-- **Lo que devuelve la busqueda es un divisor valido.**  O es `0` (nada
encontrado), o es un numero `>= 2`, dentro del limite, que divide a `n`. -/
theorem menorHasta_spec (n : Nat) :
    ∀ k, menorHasta n k = 0 ∨
      (2 ≤ menorHasta n k ∧ menorHasta n k ≤ k ∧ n % menorHasta n k = 0) := by
  intro k
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
      rw [menorHasta_succ n k]
      by_cases hc : decide (menorHasta n k = 0) && decide (2 ≤ k + 1) && decide (n % (k + 1) = 0)
      · rw [if_pos hc]
        have hh := hc
        rw [Bool.and_eq_true, Bool.and_eq_true] at hh
        obtain ⟨⟨_, h2⟩, h3⟩ := hh
        exact Or.inr ⟨of_decide_eq_true h2, Nat.le_refl _, of_decide_eq_true h3⟩
      · rw [if_neg hc]
        rcases ih with h | ⟨a, b, c⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, Nat.le_trans b (Nat.le_succ k), c⟩

/-- **Si hay algun divisor en el rango, la busqueda no devuelve `0`.** -/
theorem menorHasta_ne_zero (n : Nat) :
    ∀ k e, 2 ≤ e → e ≤ k → n % e = 0 → menorHasta n k ≠ 0 := by
  intro k
  induction k with
  | zero =>
      intro e he2 hek _
      omega
  | succ k ih =>
      intro e he2 hek hmod
      rw [menorHasta_succ n k]
      by_cases hc : decide (menorHasta n k = 0) && decide (2 ≤ k + 1) && decide (n % (k + 1) = 0)
      · rw [if_pos hc]
        omega
      · rw [if_neg hc]
        by_cases hcase : e ≤ k
        · exact ih e he2 hcase hmod
        · have hkm : k + 1 = e := by omega
          intro h0
          apply hc
          rw [Bool.and_eq_true, Bool.and_eq_true]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [h0]; exact decide_eq_true rfl
          · rw [hkm]; exact decide_eq_true he2
          · rw [hkm]; exact decide_eq_true hmod

/-- **Minimalidad: nada en el rango queda por debajo del resultado.**  Es la
pieza que convierte "un divisor" en "un divisor primo". -/
theorem menorHasta_min (n : Nat) :
    ∀ k, menorHasta n k ≠ 0 → ∀ e, e ≠ 0 → 2 ≤ e → e ≤ k → n % e = 0 →
      menorHasta n k ≤ e := by
  intro k
  induction k with
  | zero =>
      intro hne e _ _ hek _
      omega
  | succ k ih =>
      intro hne e he0 he2 hek hmod
      rw [menorHasta_succ n k] at hne ⊢
      by_cases hc : decide (menorHasta n k = 0) && decide (2 ≤ k + 1) && decide (n % (k + 1) = 0)
      · rw [if_pos hc] at hne ⊢
        have hh := hc
        rw [Bool.and_eq_true, Bool.and_eq_true] at hh
        obtain ⟨⟨h0, _⟩, _⟩ := hh
        have hzk : menorHasta n k = 0 := of_decide_eq_true h0
        have hek1 : e = k + 1 := by
          rcases Nat.lt_or_ge e (k + 1) with hlt | hge
          · exfalso
            exact menorHasta_ne_zero n k e he2 (Nat.le_of_lt_succ hlt) hmod hzk
          · exact (Nat.le_antisymm hge hek).symm
        rw [hek1]
        exact Nat.le_refl _
      · rw [if_neg hc] at hne ⊢
        by_cases hcase : e ≤ k
        · exact ih hne e he0 he2 hcase hmod
        · have hspec := menorHasta_spec n k
          rcases hspec with h0 | ⟨_, hle, _⟩
          · exact absurd h0 hne
          · have hek1 : e = k + 1 := by
              rcases Nat.lt_or_ge e (k + 1) with hlt | hge
              · exact absurd (Nat.le_of_lt_succ hlt) hcase
              · exact (Nat.le_antisymm hge hek).symm
            rw [hek1]
            exact Nat.le_trans hle (Nat.le_succ k)

/-- **Todo entero mayor que uno tiene un factor primo.**  La prueba no elige
nada: toma el menor divisor de `n` que encuentra la busqueda acotada
`menorHasta n n` y demuestra que es irreducible (`primo_de_irreducible`).
Todo el termino de prueba queda en `[propext, Quot.sound]`, **sin
`Classical.choice`**: `existe_factor_propio`, que si lo usaba, ya no hace
falta aqui. -/
theorem existe_primo_dvd (n : Nat) (hn : 2 ≤ n) : ∃ r, Primo r ∧ r ∣ n := by
  have hmodn : n % n = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_refl n)
  have hne : menorHasta n n ≠ 0 := menorHasta_ne_zero n n n hn (Nat.le_refl n) hmodn
  have hspec := menorHasta_spec n n
  rcases hspec with h0 | ⟨hd2, hdle, hdmod⟩
  · exact absurd h0 hne
  · refine ⟨menorHasta n n, ?_, Nat.dvd_of_mod_eq_zero hdmod⟩
    refine primo_de_irreducible _ (by omega) ?_
    intro e he
    by_cases he1 : e = 1
    · exact Or.inl he1
    · refine Or.inr ?_
      have he0 : e ≠ 0 := by
        intro h0
        rw [h0, Nat.zero_dvd] at he
        exact hne he
      have hle : e ≤ menorHasta n n := Nat.le_of_dvd (by omega) he
      have hdivn : e ∣ n := Nat.dvd_trans he (Nat.dvd_of_mod_eq_zero hdmod)
      have hmod : n % e = 0 := Nat.mod_eq_zero_of_dvd hdivn
      have he2 : 2 ≤ e := by omega
      exact Nat.le_antisymm hle
        (menorHasta_min n n hne e he0 he2 (Nat.le_trans hle hdle) hmod)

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
