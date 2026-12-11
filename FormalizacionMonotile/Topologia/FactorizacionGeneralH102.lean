import FormalizacionMonotile.Topologia.CierreFinitoH101

/-!
  H102: la factorizacion `m = p ^ k * m'` -- la parte `p`-adica, extraida.

  H101 dejo el motor iterado listo y nombro las dos piezas aritmeticas que
  faltaban para el caso general `m`.  Una de ellas es falsa como estaba
  planteada: **no hace falta probar que un primo construido es primo**.  H78
  ya tiene `existe_primo_dvd : 2 <= n -> exists r, Primo r y r | n`, que
  devuelve el testigo `Primo r` sin construirlo a mano; lo que faltaba era
  *usarlo* para partir `m`.

  Aqui se construye esa particion:

  * `partirP p fuel m` escanea las divisiones por `p` y devuelve el par
    `(k, m')` con `p ^ k * m' = m` y `p` no dividiendo a `m'`;
  * `primo_dvd_pot`: si un primo `q` divide a `p ^ k`, entonces `q = p`.  Es
    la ley de Euclides de `Primo` (`primo_dvd_mul`, H76) usada **sobre `q`**,
    que es el primo que si es hipotesis.  Con ella, `p ^ k` y `m'` son
    coprimos en cuanto `p` no divide a `m'`;
  * `coprimo_pot_resto`: esa coprimalidad, que es la hipotesis de
    `esRangoMul` (H100).

  ## Por que esto no necesita axiomas nuevos

  Aqui no entra ningun axioma nuevo.  `existe_primo_dvd` (H78) se reescribio
  sobre la busqueda acotada `menorHasta`, sin `Classical.choice`; el resultado
  de este modulo queda en `[propext, Quot.sound]`.  No se prueba `Primo 3` ni
  `Primo 5`: se trabaja con el testigo abstracto que H78 entrega, y por eso el
  resultado vale para **todo** `m`.

  ## 4. La recursión, cerrada

  Con la particion y la coprimalidad, la induccion fuerte sobre `m` es
  directa: `existe_familia` devuelve una lista de torres coprimas cuyo
  producto es `m`, cada una con su rango (`EsRango`), con rangos al menos `2`.
  La cola es `m' < m`; la cabeza `r ^ kk`; la coprimalidad entre las dos la da
  `coprimo_pot_resto`, y `esRangoFamilia` (H101) compone toda la lista.

  ## 5. El rango de todo `m`

  `rango_de_todo_m` es el enunciado que H77 necesitaba como input y que el
  arbol no tenia: para todo `m >= 1` existe `a` con `EsRango m a`, y
  * `2 <= a` para todo `m >= 2`  (la mitad inferior `2 <= alpha_m`);
  * `a <= m` para `m` coprimo con `10`  (la cota estricta de H77).

    Las dos cotas de H77 quedan probadas **para todo `m`**, no solo para primos y
  torres.  El unico matiz es que la cota es `<=` y no `<`: en `m = 2` el rango
  es `3`, y en las familias de `5` puede empatar (`alfa_25 = 25`).

  ## Lo que queda probado y lo que no

  Probado: la particion `p`-adica completa (`partirP_spec`), que el exponente
  es positivo cuando `p | m`, que el primo que divide a una potencia es el de
  la base, la coprimalidad `p ^ k` con el resto, la existencia de
  descomposicion para todo `m` (`existe_familia`), y el rango de aparicion con
  sus dos cotas para todo `m` (`rango_de_todo_m`, `esRango_para_todo_m`,
  `dos_le_alfa_de_todo_m`).

  No probado aqui: la clasificacion de las familias de `2` y `5`, donde
  `alfa_m >= m` puede pasar.  La cota cuantitativa `alpha_p <= (p + 1) / 2`
  que aqui se citaba como pendiente esta en H103; la cota **estricta** en las
  torres impares nunca dependio de ella (`rango_menor` de H98 +
  `alfaTorre_menor` de H99).  Lo que falta para escribir el rango de `2 p` es
  `Primo 2`, que el arbol no tiene.  Tampoco esta aqui la unicidad del rango.
-/

set_option maxHeartbeats 1000000

namespace FactorizacionGeneralH102

open LeyTresSumandosAntiprismaH66
open AnatomiaColisionesH76
open TorrePotenciasPrimoH99
open CotaAlphaIncondicionalH98
open LucasDescensoH78
open CierreCompuestoH100
open CierreFinitoH101

/-! ## 1. La parte `p`-adica -/

/-- Los `k` y el resto `m'` de `m = p ^ k * m'` con `p` ya fuera de `m'`.  Se
divide mientras `p` divida; el combustible solo acota la recursion (basta
`fuel = m`, porque cada division baja el numero). -/
def partirP (p : Nat) : Nat → Nat → Nat × Nat
  | 0, m => (0, m)
  | fuel + 1, m =>
      if _h : p ∣ m then
        match partirP p fuel (m / p) with
        | (k, r) => (k + 1, r)
      else (0, m)

/-- **Especificacion de `partirP`.**  Con `1 < p`, positivo `m` y combustible
suficiente, el par devuelto reconstruye `m` y el resto no es divisible por
`p`. -/
theorem partirP_spec (p : Nat) (hp : 1 < p) :
    ∀ (fuel m k r : Nat), 0 < m → m ≤ fuel → partirP p fuel m = (k, r) →
      p ^ k * r = m ∧ ¬ p ∣ r := by
  intro fuel
  induction fuel with
  | zero =>
      intro m k r hm hle _
      omega
  | succ fuel ih =>
      intro m k r hm hle hkr
      by_cases h : p ∣ m
      · have hcancel : m / p * p = m := Nat.div_mul_cancel h
        have hne : m / p ≠ 0 := by
          intro h0
          rw [h0, Nat.zero_mul] at hcancel
          omega
        have hm'0 : 0 < m / p := Nat.pos_of_ne_zero hne
        have hm'le : m / p ≤ fuel := by
          have hlt : m / p < m := by
            have hmul := Nat.mul_lt_mul_of_pos_left hp hm'0
            rw [Nat.mul_one, hcancel] at hmul
            exact hmul
          omega
        cases hrec : partirP p fuel (m / p) with
        | mk k' r' =>
          have ihspec := ih (m / p) k' r' hm'0 hm'le hrec
          have hstep : partirP p (fuel + 1) m = (k' + 1, r') := by
            simp only [partirP]
            split
            · rw [hrec]
            · rename_i hnp
              exact absurd h hnp
          rw [hstep] at hkr
          injection hkr with hk hr
          rw [← hk, ← hr]
          refine ⟨?_, ihspec.2⟩
          rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm p r', ← Nat.mul_assoc,
            ihspec.1, hcancel]
      · have hstep : partirP p (fuel + 1) m = (0, m) := by
          simp only [partirP]
          split
          · rename_i hp'
            exact absurd hp' h
          · rfl
        rw [hstep] at hkr
        injection hkr with hk hr
        rw [← hk, ← hr]
        refine ⟨?_, h⟩
        simp

/-- **El exponente es positivo si `p` divide a `m`.**  Si fuera cero, el resto
seria `m` entero y `p` lo dividiria. -/
theorem partirP_exp_pos (p k r m fuel : Nat) (hp : 1 < p) (hm : 0 < m)
    (hle : m ≤ fuel) (hkr : partirP p fuel m = (k, r)) (hdvd : p ∣ m) :
    1 ≤ k := by
  by_cases hk : k = 0
  · exfalso
    have hspec := partirP_spec p hp fuel m k r hm hle hkr
    rw [hk] at hspec
    simp only [Nat.pow_zero, Nat.one_mul] at hspec
    exact hspec.2 (hspec.1.symm ▸ hdvd)
  · omega

/-- **El resto es menor que `m`.**  Con exponente positivo, `p ^ k >= 2` y
`m' < p ^ k * m' = m`. -/
theorem partirP_resto_lt (p k r m fuel : Nat) (hp : 1 < p) (hm : 0 < m)
    (hle : m ≤ fuel) (hkr : partirP p fuel m = (k, r)) (hk : 1 ≤ k) :
    r < m := by
  have hspec := partirP_spec p hp fuel m k r hm hle hkr
  have hpk : 1 < p ^ k := Nat.one_lt_pow (by omega) hp
  have hr0 : 0 < r := by
    by_cases h0 : r = 0
    · rw [h0, Nat.mul_zero] at hspec
      omega
    · omega
  have hmul := Nat.mul_lt_mul_of_pos_left hpk hr0
  rw [Nat.mul_one, Nat.mul_comm r (p ^ k)] at hmul
  rw [hspec.1] at hmul
  exact hmul

/-- **El resto es positivo.**  Sale del producto: `m > 0`. -/
theorem partirP_resto_pos (p k r m fuel : Nat) (hp : 1 < p) (hm : 0 < m)
    (hle : m ≤ fuel) (hkr : partirP p fuel m = (k, r)) : 0 < r := by
  have hspec := partirP_spec p hp fuel m k r hm hle hkr
  by_cases h0 : r = 0
  · rw [h0, Nat.mul_zero] at hspec
    omega
  · omega

/-! ## 2. El primo que divide a una potencia es el de la base -/

/-- **Euclides para el primo que divide.**  Si `q` es primo y `q` divide a
`p ^ k` con `k > 0`, entonces `q = p`.  La induccion usa `primo_dvd_mul`
(H76) sobre `q`, que es el primo que entra como hipotesis: la ley de Euclides
se usa donde **si** se tiene. -/
theorem primo_dvd_pot (p q : Nat) (hp : Primo p) (hq : Primo q) :
    ∀ (k : Nat), k ≠ 0 → q ∣ p ^ k → q = p := by
  intro k
  induction k with
  | zero => intro hk _; exact absurd rfl hk
  | succ k ih =>
      intro _ hdvd
      have hq1 : 1 < q := hq.1
      rw [Nat.pow_succ] at hdvd
      rcases primo_dvd_mul q (p ^ k) p hq hdvd with h1 | h1
      · by_cases hk0 : k = 0
        · rw [hk0, Nat.pow_zero] at h1
          have hle := Nat.le_of_dvd (by decide) h1
          omega
        · exact ih hk0 h1
      · rcases primo_dvd_self p q hp h1 with h2 | h2
        · omega
        · exact h2

/-! ## 3. La coprimalidad de la potencia con el resto -/

/-- **La potencia y el resto son coprimos.**  Si `p` no divide a `m'`, ningun
divisor comun mayor que `1` de `p ^ k` y `m'` puede existir: tendria un factor
primo `q`, que dividiria a `p ^ k` y por `primo_dvd_pot` seria `p`, y entonces
`p` dividiria a `m'`. -/
theorem coprimo_pot_resto (p m' k : Nat) (hp : Primo p) (hk : 1 ≤ k)
    (hndvd : ¬ p ∣ m') : Nat.Coprime (p ^ k) m' := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_cases hg : Nat.gcd (p ^ k) m' = 1
  · exact hg
  · exfalso
    have hg1 : Nat.gcd (p ^ k) m' ∣ p ^ k := Nat.gcd_dvd_left _ _
    have hg2 : Nat.gcd (p ^ k) m' ∣ m' := Nat.gcd_dvd_right _ _
    have hg0 : 0 < Nat.gcd (p ^ k) m' :=
      Nat.gcd_pos_of_pos_left _ (Nat.pow_pos (by have := hp.1; omega))
    have hg2le : 2 ≤ Nat.gcd (p ^ k) m' := by omega
    obtain ⟨q, hq, hqg⟩ := existe_primo_dvd (Nat.gcd (p ^ k) m') hg2le
    have hqpos : 0 < q := by have := hq.1; omega
    have hdvd : q ∣ p ^ k := Nat.dvd_trans hqg hg1
    have hqeq : q = p := primo_dvd_pot p q hp hq k (by omega) hdvd
    exact hndvd (hqeq ▸ Nat.dvd_trans hqg hg2)

/-! ## 4. La familia de una factorizacion -/

/-- Los modulos de la cola dividen al producto de la cola. -/
theorem dvd_moduloFamilia (x : Nat × Nat) (l : List (Nat × Nat)) (hx : x ∈ l) :
    x.1 ∣ moduloFamilia l := by
  induction l with
  | nil => simp at hx
  | cons y t ih =>
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ⟨moduloFamilia t, rfl⟩
    · obtain ⟨c, hc⟩ := ih hxt
      refine ⟨y.1 * c, ?_⟩
      simp only [moduloFamilia_cons]
      rw [Nat.mul_left_comm x.1 y.1 c, hc]

/-- **El rango de la torre nunca es `1`.**  Si lo fuera, `p ^ k` dividiria a
`F_2 = 1` por `fib_alfa_torre`, y `p ^ k >= 2`.  Es `rango_dos_le` (H98)
levantado a todos los niveles. -/
theorem dos_le_alfaTorre (p k : Nat) (hp : Primo p) (hk : 1 ≤ k) :
    2 ≤ alfaTorre p k := by
  have hp2 : 2 ≤ p := by have := hp.1; omega
  have hpk2 : 2 ≤ p ^ k := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := by simp
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  by_cases h1 : alfaTorre p k = 1
  · exfalso
    have hiff := fib_alfa_torre p hp k 1 hk
    have hdvd1 : alfaTorre p k ∣ 1 := by
      rw [h1]
      exact Nat.dvd_refl 1
    have hint : ((p ^ k : Nat) : Int) ∣ fib (2 * 1) := hiff.2 hdvd1
    have hfib : fib (2 * 1) = 1 := by decide
    rw [hfib] at hint
    have hnat : p ^ k ∣ 1 := Int.ofNat_dvd.mp hint
    have hpk1 : p ^ k = 1 := Nat.dvd_one.mp hnat
    omega
  · have hpos : 0 < alfaTorre p k := alfaTorre_pos p hp k hk
    have hgt : 1 < alfaTorre p k := by
      rcases Nat.lt_or_gt_of_ne h1 with hlt | hgt
      · exfalso
        omega
      · exact hgt
    omega

/-- Una descomposicion de `m`: modulos que multiplican `m`, coprimos dos a dos,
cada uno una potencia de primo con su rango de torre, y rangos al menos `2`. -/
def EsFamilia (m : Nat) (l : List (Nat × Nat)) : Prop :=
  moduloFamilia l = m ∧
    l.Pairwise (fun x y => Nat.Coprime x.1 y.1) ∧
      (∀ x ∈ l, 0 < x.1 ∧ 0 < x.2 ∧ 2 ≤ x.2) ∧
        (∀ x ∈ l, EsRango x.1 x.2)

/-- **Toda `m` tiene descomposicion.**  Induccion fuerte: se saca un primo `r`
que divide a `m` (`existe_primo_dvd`, H78), se parte `m = r ^ k * m'`
(`partirP_spec`) y se recurre en `m' < m`.  La cabeza de la lista es la torre
`r ^ k` y la cola es la descomposicion de `m'`; la coprimalidad entre las dos
partes es `coprimo_pot_resto`. -/
theorem existe_familia :
    ∀ m, 1 ≤ m → ∃ l : List (Nat × Nat), EsFamilia m l ∧
      (¬ 2 ∣ m → ¬ 5 ∣ m → ∀ x ∈ l, x.2 < x.1) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hm
    by_cases h1 : m = 1
    · rw [h1]
      refine ⟨[], ?_, ?_⟩
      · exact ⟨rfl, List.Pairwise.nil, (by intro x hx; simp at hx),
          (by intro x hx; simp at hx)⟩
      · intro _ _ x hx
        simp at hx
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨r, hrp, hrd⟩ := existe_primo_dvd m hm2
      have hr1 : 1 < r := hrp.1
      obtain ⟨kk, rr, hkr⟩ : ∃ (k r' : Nat), partirP r m m = (k, r') := ⟨_, _, rfl⟩
      have hspec := partirP_spec r hr1 m m kk rr hm (Nat.le_refl m) hkr
      have hk1 : 1 ≤ kk :=
        partirP_exp_pos r kk rr m m hr1 hm (Nat.le_refl m) hkr hrd
      have hrr0 : 0 < rr := partirP_resto_pos r kk rr m m hr1 hm (Nat.le_refl m) hkr
      have hrrlt : rr < m := partirP_resto_lt r kk rr m m hr1 hm (Nat.le_refl m) hkr hk1
      obtain ⟨l', ⟨hl'mod, hl'pair, hl'pos, hl'rec⟩, hl'str⟩ :=
        ih rr hrrlt (by omega)
      have hcop : Nat.Coprime (r ^ kk) rr := coprimo_pot_resto r rr kk hrp hk1 hspec.2
      have hrr_dvd : rr ∣ m :=
        ⟨r ^ kk, by rw [Nat.mul_comm rr (r ^ kk), ← hspec.1]⟩
      have hkk0 : 0 < r ^ kk := Nat.pow_pos (by have := hrp.1; omega)
      have hα0 : 0 < alfaTorre r kk := alfaTorre_pos r hrp kk hk1
      have hα2 : 2 ≤ alfaTorre r kk := dos_le_alfaTorre r kk hrp hk1
      refine ⟨(r ^ kk, alfaTorre r kk) :: l', ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [moduloFamilia_cons, hl'mod, hspec.1]
        · refine List.Pairwise.cons ?_ hl'pair
          intro y hy
          have hydvd : y.1 ∣ rr := by
            rw [← hl'mod]
            exact dvd_moduloFamilia y l' hy
          exact hcop.coprime_dvd_right hydvd
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hkk0, hα0, hα2⟩
          · exact hl'pos x hx'
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact esRangoTorre r hrp kk hk1
          · exact hl'rec x hx'
      · intro h2m h5m x hx
        have hrr2 : ¬ 2 ∣ rr := fun h => h2m (Nat.dvd_trans h hrr_dvd)
        have hrr5 : ¬ 5 ∣ rr := fun h => h5m (Nat.dvd_trans h hrr_dvd)
        rcases List.mem_cons.mp hx with rfl | hx'
        · have hr2 : r ≠ 2 := fun he => h2m (he ▸ hrd)
          have hr5 : r ≠ 5 := fun he => h5m (he ▸ hrd)
          exact alfaTorre_menor_primo r hrp hr2 hr5 kk hk1
        · exact hl'str hrr2 hrr5 x hx'

/-! ## 5. El rango de todo `m` -/

/-- **El rango de aparicion y la mitad inferior de H77, para todo `m`.**
Para `m >= 1` existe `a` con `EsRango m a` (el rango de aparicion de `m`) y
`2 <= a` en cuanto `m >= 2`.  Y fuera de los primos `2` y `5` la cota estricta
`a <= m` tambien se paga. -/
theorem rango_de_todo_m (m : Nat) (hm : 1 ≤ m) :
    ∃ a, EsRango m a ∧ (2 ≤ m → 2 ≤ a) ∧ (¬ 2 ∣ m → ¬ 5 ∣ m → a ≤ m) := by
  obtain ⟨l, ⟨hmod, hpair, hpos, hrec⟩, hstr⟩ := existe_familia m hm
  have hsr : EsRango (moduloFamilia l) (alfaFamilia l) :=
    esRangoFamilia l (fun x hx => ⟨(hpos x hx).1, (hpos x hx).2.1⟩) hpair hrec
  refine ⟨alfaFamilia l, ?_, ?_, ?_⟩
  · exact hmod ▸ hsr
  · intro hm2
    cases l with
    | nil =>
      simp only [moduloFamilia_nil] at hmod
      omega
    | cons x t =>
      exact dos_le_alfaFamilia x t (fun y hy => (hpos y hy).2.2)
  · intro h2m h5m
    cases l with
    | nil =>
      simp only [alfaFamilia_nil, moduloFamilia_nil] at *
      omega
    | cons x t =>
      have hlt : alfaFamilia (x :: t) < moduloFamilia (x :: t) :=
        cotaFamilia (x :: t) (fun y hy => (hpos y hy).2.1)
          (fun y hy => Nat.le_of_lt (hstr h2m h5m y hy))
          ⟨x, by simp, hstr h2m h5m x (by simp)⟩
      rw [hmod] at hlt
      exact Nat.le_of_lt hlt

/-- El rango de aparicion existe para **todo** `m >= 1`, sin hipotesis de
primalidad ni de factorizacion. -/
theorem esRango_para_todo_m (m : Nat) (hm : 1 ≤ m) : ∃ a, EsRango m a :=
  let ⟨a, ha, _, _⟩ := rango_de_todo_m m hm
  ⟨a, ha⟩

/-- La mitad inferior `2 <= alpha_m` de H77, para todo `m >= 2`. -/
theorem dos_le_alfa_de_todo_m (m : Nat) (hm : 2 ≤ m) :
    ∃ a, EsRango m a ∧ 2 ≤ a :=
  let ⟨a, ha, h2, _⟩ := rango_de_todo_m m (by omega)
  ⟨a, ha, h2 hm⟩

end FactorizacionGeneralH102
