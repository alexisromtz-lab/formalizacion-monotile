import FormalizacionMonotile.Topologia.PisanoOrdenH118

/-!
  H119: el periodo de Pisano **existe** para todo `m >= 1`, con cota `m * m`.

  H118 dejo el periodo y el orden como datos (`EsPeriodo`, `EsOrdenMod`) y su
  seccion 4 apunto el hueco: la existencia general no estaba probada, solo
  familias y casos concretos.  Aqui se cierra el lado del **periodo**; el lado
  del **rango** (`EsRango`) no se sigue de esto —ya estaba en H102, y el
  comentario de la seccion 5 precisa que es lo que queda abierto—.

  ## 1. Retroceso de Fibonacci: de una colision al periodo

  El unico ingrediente aritmetico es que la recurrencia se puede leer hacia
  atras.  Como `F_(n+2) = F_(n+1) + F_n`,

      `m | F_(n+2) - F_(r+2)`  y  `m | F_(n+1) - F_(r+1)`  =>  `m | F_n - F_r`.

  Iterando hasta el indice `0` (`colision_aux`): si los pares
  `(F_i, F_(i+1))` y `(F_j, F_(j+1))` coinciden modulo `m`, entonces

      `m | F_(j-i)`  y  `m | F_(j-i+1) - 1`,

  es decir, `EsPisano m (j-i)`.  Esto es lo que convierte una **colision** en un
  **retorno**.  Notese que no hace falta que el mapa de pares sea inyectivo: el
  retroceso es el que permite restar los dos indices.

  ## 2. Palomar constructivo, sin Mathlib ni `Finset`

  Los pares `(F_k mod m, F_(k+1) mod m)` viven en un conjunto de `m * m`
  elementos, que aqui se codifica como el numero

      `cod m k = ((F_k mod m) como Nat) * m + (F_(k+1) mod m como Nat) < m * m`.

  El principio del palomar se prueba a mano (`inyectiva_acotada`): si `f` es
  inyectiva sobre `0..N` y todos sus valores son `< M`, entonces `N < M`.  La
  induccion es sobre `N` y **borra el valor `f (N+1)`** del recorrido: el mapa
  `g k = if f k < v then f k else f k - 1` (con `v = f (N+1)`) es inyectivo sobre
  `0..N` y toma valores `< M - 1`, de donde `N <= M - 2`.  Asi la contradiccion
  es puramente aritmetica, sin decidir igualdades en `Z[phi]/(m)`.

  Con eso, sobre `k = 0, ..., m*m` hay dos indices distintos con el mismo codigo
  (`existe_colision`), y la seccion 1 los convierte en `EsPisano m d` con
  `1 <= d <= m*m` (`existe_pisano_acotado`).

  ## 3. El minimo retorno divide a todos

  Dos retornos dan un retorno: si `pi < r` y ambos son `EsPisano`, sus pares son
  los dos congruentes a `(0, 1)`, y `colision_aux` produce
  `EsPisano m (r - pi)` (`retorno_resta`).  Con un retorno testigo `d`, el minimo
  existe por buena ordenacion (lo damos constructivo, `existe_minimo`, con una
  decidibilidad acotada hecha a mano en `decLt`), y una induccion fuerte sobre
  `r` muestra que **divide** a todo retorno: si `r < pi` contradice la
  minimalidad, y si `pi < r` entonces `r - pi` es un retorno menor y la
  hipotesis inductiva da `pi | r - pi`, luego `pi | r`.  Por tanto el minimo es
  un `EsPeriodo`.

  ## 4. Lo que cambia

  Para todo `m >= 1`:

      `existe_periodo_pisano : ∃ pi, EsPeriodo m pi ∧ pi <= m*m`,

  sin hipotesis sobre `2`, `5` ni primalidad, y por H118 el mismo numero es   el orden de `phi` (`existe_orden_phi`).  Los enunciados de H117/H118 que llevaban
  `EsPeriodo` como hipotesis se pueden leer ahora con el periodo del `m` dado
  (`dicotomia_con_periodo`); el rango `EsRango` entra como dato aqui, y H120 lo
  vuelve incondicional con `rango_de_todo_m` de H102.

  ## 5. Frontera: `EsRango` no sale de aqui (pero ya esta en H102)

  El plan tentador era deducir `∃ a, EsRango m a` del periodo y de H117.  No es
  asi: `EsRango m a` afirma `m | F_(2n) <=> a | n`, y el periodo solo dice
  `m | F_pi`.  La implicacion que falta es que los ceros de Fibonacci modulo `m`
  son exactamente los multiplos del **rango de aparicion** `alfa(m)`, y de ahi
  `pi = 2 alfa` o `pi = 4 alfa`.  Eso pide la formula de adicion de Fibonacci y
  la identidad de Cassini, y es un modulo propio.

  Esa frontera no deja el rango abierto: `EsRango` ya estaba demostrado
  incondicionalmente en `FactorizacionGeneralH102.rango_de_todo_m` (para todo
  `m >= 1`, con testigo constructivo), y `RangoIncondicionalH120` lo usa para
  volver incondicionales la dicotomia y los criterios de H117/H118.  Aqui no se
  importa H102 para no engordar la cadena de este modulo; el enganche vive en
  H120.

  Lo que **no** esta probado entonces no es `EsRango` ni el periodo, sino el
  puente entre el rango de aparicion clasico `alfa(m)` (`m | F_k <=> alfa | k`)
  y el parametro `a` de `EsRango`: la igualdad `a = alfa / gcd(alfa, 2)`, y con
  ella el teorema de Wall `pi in {alfa, 2 alfa, 4 alfa}`.  Ese es el contenido
  de H121, no de este modulo.

  Axiomas: `[propext, Quot.sound]`, sin `Classical.choice`.
-/

set_option maxHeartbeats 1000000

namespace ExistenciaPisanoH119

open LeyTresSumandosAntiprismaH66
open LevantamientoBinomialH86
open PuenteOrdenImparH89
open CierreCompuestoH100
open PisanoOrdenH118

/-! ## 1. Retroceso de Fibonacci -/

/-- **La recurrencia hacia atras.**  De las dos congruencias en `n+2` y `n+1` se
obtiene la de `n`, restando: `F_(n+2) - F_(r+2)` es
`(F_(n+1) - F_(r+1)) + (F_n - F_r)`. -/
theorem paso_atras_fib (m n r : Nat)
    (h2 : (m : Int) ∣ fib (n + 2) - fib (r + 2))
    (h1 : (m : Int) ∣ fib (n + 1) - fib (r + 1)) :
    (m : Int) ∣ fib n - fib r := by
  have e : fib (n + 2) - fib (r + 2) =
      (fib (n + 1) - fib (r + 1)) + (fib n - fib r) := by
    rw [fib_succ_succ n, fib_succ_succ r]
    omega
  rw [e] at h2
  have hd := Int.dvd_sub h2 h1
  rwa [show (fib (n + 1) - fib (r + 1)) + (fib n - fib r)
        - (fib (n + 1) - fib (r + 1)) = fib n - fib r from by omega] at hd

/-- Si `m` divide a una diferencia, divide a la diferencia opuesta. -/
theorem dvd_neg_sub {m : Nat} {a b : Int} (h : (m : Int) ∣ a - b) :
    (m : Int) ∣ b - a := by
  have hneg := Int.dvd_neg.mpr h
  rwa [show -(a - b) = b - a from by omega] at hneg

/-- **Del par repetido al par en `0`.**  Si los pares en `i` y en `j` coinciden
modulo `m` (con `i <= j`), retrocediendo `i` veces queda el par en `0` y el par
en `j - i`: de ahi `m | F_(j-i)` y `m | F_(j-i+1) - 1`. -/
theorem colision_aux (m : Nat) : ∀ i j : Nat, i ≤ j →
    (m : Int) ∣ fib j - fib i →
    (m : Int) ∣ fib (j + 1) - fib (i + 1) →
    (m : Int) ∣ fib (j - i) ∧ (m : Int) ∣ fib (j - i + 1) - 1 := by
  intro i
  induction i with
  | zero =>
      intro j _ h1 h2
      exact ⟨by simpa [fib_cero] using h1, by simpa [fib_uno] using h2⟩
  | succ i ih =>
      intro j hle h1 h2
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h2a : (m : Int) ∣ fib (i + 2) - fib (j' + 2) := by
        have hsub : (m : Int) ∣ fib (j' + 2) - fib (i + 2) := by
          have h := h2
          rwa [show (j' + 1) + 1 = j' + 2 from by omega,
            show (i + 1) + 1 = i + 2 from by omega] at h
        exact dvd_neg_sub hsub
      have h1a : (m : Int) ∣ fib (i + 1) - fib (j' + 1) := dvd_neg_sub h1
      have hstep := paso_atras_fib m i j' h2a h1a
      obtain ⟨hA, hB⟩ := ih j' (by omega) (dvd_neg_sub hstep) h1
      have e1 : (j' + 1) - (i + 1) = j' - i := by omega
      have e2 : (j' + 1) - (i + 1) + 1 = j' - i + 1 := by omega
      rw [e2, e1]
      exact ⟨hA, hB⟩

/-- **Una colision es un retorno.**  Si `i < j` y los pares `(F_i, F_(i+1))` y
`(F_j, F_(j+1))` coinciden modulo `m`, entonces `j - i` es periodo de Pisano. -/
theorem pisano_de_colision (m i j : Nat) (hij : i < j)
    (h1 : (m : Int) ∣ fib j - fib i)
    (h2 : (m : Int) ∣ fib (j + 1) - fib (i + 1)) :
    EsPisano m (j - i) := by
  obtain ⟨hA, hB⟩ := colision_aux m i j (Nat.le_of_lt hij) h1 h2
  exact ⟨by omega, hA, hB⟩

/-! ## 2. El palomar, a mano -/

/-- Decidibilidad de "hay un `k < n` con `p k`", por recursion sobre `n`: el
buscador acotado que sustituye a `Nat.find`, que no esta en el nucleo. -/
def decLt (p : Nat → Prop) [DecidablePred p] : (n : Nat) → Decidable (∃ k, k < n ∧ p k)
  | 0 => isFalse (by rintro ⟨k, hk, _⟩; exact Nat.not_lt_zero k hk)
  | n + 1 =>
      match decLt p n with
      | isTrue h => isTrue (by obtain ⟨k, hk, hpk⟩ := h; exact ⟨k, by omega, hpk⟩)
      | isFalse h =>
          if hp : p n then isTrue ⟨n, by omega, hp⟩
          else isFalse (by
            rintro ⟨k, hk, hpk⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
            · exact h ⟨k, hlt, hpk⟩
            · exact hp (heq ▸ hpk))

/-- **Palomar sobre `Nat`.**  Si `f` es inyectiva sobre `0..N` y todos sus
valores son `< M`, entonces `N < M`.  La induccion borra el valor `f (N+1)`:
`g k = f k` si `f k < v` y `f k - 1` si no, con `v = f (N+1)`, es inyectiva
sobre `0..N` y toma valores `< M - 1`. -/
theorem inyectiva_acotada : ∀ N M : Nat, ∀ f : Nat → Nat,
    (∀ i j, i ≤ N → j ≤ N → f i = f j → i = j) →
    (∀ k, k ≤ N → f k < M) → N < M := by
  intro N
  induction N with
  | zero =>
      intro M f _ hb
      cases M with
      | zero => exact absurd (hb 0 (Nat.le_refl 0)) (Nat.not_lt_zero (f 0))
      | succ M => exact Nat.succ_pos M
  | succ N ih =>
      intro M f hinj hb
      cases M with
      | zero => exact absurd (hb 0 (Nat.zero_le _)) (Nat.not_lt_zero (f 0))
      | succ M =>
          cases M with
          | zero =>
              have h0 : f 0 = 0 := by
                have := hb 0 (by omega)
                omega
              have h1 : f 1 = 0 := by
                have := hb 1 (by omega)
                omega
              have he : (0 : Nat) = 1 :=
                hinj 0 1 (by omega) (by omega) (by rw [h0, h1])
              omega
          | succ M =>
              let g : Nat → Nat := fun k => if f k < f (N + 1) then f k else f k - 1
              have hgv : ∀ k, g k = (if f k < f (N + 1) then f k else f k - 1) :=
                fun k => rfl
              have hvle : f (N + 1) ≤ M + 1 := by
                have := hb (N + 1) (Nat.le_refl _)
                omega
              have hinj' : ∀ i j, i ≤ N → j ≤ N → g i = g j → i = j := by
                intro i j hi hj heq
                have hfi : i ≤ N + 1 := by omega
                have hfj : j ≤ N + 1 := by omega
                have hfj_ne : f j ≠ f (N + 1) := by
                  intro he
                  have : j = N + 1 := hinj j (N + 1) hfj (Nat.le_refl _) he
                  omega
                have hfi_ne : f i ≠ f (N + 1) := by
                  intro he
                  have : i = N + 1 := hinj i (N + 1) hfi (Nat.le_refl _) he
                  omega
                rcases Nat.lt_or_ge (f i) (f (N + 1)) with hi1 | hi1 <;>
                  rcases Nat.lt_or_ge (f j) (f (N + 1)) with hj1 | hj1
                · apply hinj i j hfi hfj
                  rwa [hgv i, hgv j, ite_eq_left hi1, ite_eq_left hj1] at heq
                · exfalso
                  have hgt : f (N + 1) < f j := by omega
                  rw [hgv i, hgv j, ite_eq_left hi1, ite_eq_right (by omega)] at heq
                  omega
                · exfalso
                  have hgt : f (N + 1) < f i := by omega
                  rw [hgv i, hgv j, ite_eq_right (by omega), ite_eq_left hj1] at heq
                  omega
                · apply hinj i j hfi hfj
                  rw [hgv i, hgv j, ite_eq_right (by omega), ite_eq_right (by omega)] at heq
                  omega
              have hb' : ∀ k, k ≤ N → g k < M + 1 := by
                intro k hk
                have hk' : k ≤ N + 1 := by omega
                have hfk : f k < M + 2 := hb k hk'
                by_cases hkv : f k < f (N + 1)
                · rw [hgv k, ite_eq_left hkv]
                  omega
                · have hne : f k ≠ f (N + 1) := by
                    intro he
                    have : k = N + 1 := hinj k (N + 1) hk' (Nat.le_refl _) he
                    omega
                  rw [hgv k, ite_eq_right hkv]
                  omega
              have := ih (M + 1) g hinj' hb'
              omega

/-- **El palomar, en la forma que se usa.**  Una funcion sobre `0..N` con
valores `< M` no puede ser inyectiva: hay dos indices distintos con el mismo
valor. -/
theorem no_inyectiva (f : Nat → Nat) (N M : Nat) (hNM : M ≤ N)
    (hb : ∀ k, k ≤ N → f k < M) :
    ∃ i j, i ≤ N ∧ j ≤ N ∧ i ≠ j ∧ f i = f j := by
  haveI hinner : ∀ i : Nat, Decidable (∃ j, j < N + 1 ∧ i ≠ j ∧ f i = f j) :=
    fun i => decLt (fun j => i ≠ j ∧ f i = f j) (N + 1)
  haveI houter : Decidable (∃ i, i < N + 1 ∧ ∃ j, j < N + 1 ∧ i ≠ j ∧ f i = f j) :=
    decLt (fun i => ∃ j, j < N + 1 ∧ i ≠ j ∧ f i = f j) (N + 1)
  by_cases h : ∃ i, i < N + 1 ∧ ∃ j, j < N + 1 ∧ i ≠ j ∧ f i = f j
  · obtain ⟨i, hi, j, hj, hne, he⟩ := h
    exact ⟨i, j, by omega, by omega, hne, he⟩
  · exfalso
    have hinj : ∀ i j, i ≤ N → j ≤ N → f i = f j → i = j := by
      intro i j hi hj he
      by_cases hne : i = j
      · exact hne
      · exact absurd ⟨i, by omega, j, by omega, hne, he⟩ h
    have := inyectiva_acotada N M f hinj hb
    omega

/-- El residuo de `F_k` modulo `m`, como entero en `[0, m)`. -/
def residuo (m k : Nat) : Int := fib k % (m : Int)

/-- El mismo residuo, como `Nat`. -/
def residuoSig (m k : Nat) : Nat := (residuo m k).toNat

/-- **El codigo del par.**  `a * m + b` con `a`, `b` los dos residuos: es
inyectivo en el par y vale `< m * m`. -/
def cod (m k : Nat) : Nat := residuoSig m k * m + residuoSig m (k + 1)

/-- El residuo, como `Nat`, esta por debajo de `m`. -/
theorem residuoSig_lt (m k : Nat) (hm : 1 ≤ m) : residuoSig m k < m := by
  have hm0 : (m : Int) ≠ 0 := by omega
  have hpos : (0 : Int) < (m : Int) := by omega
  have h1 : residuo m k < (m : Int) := Int.emod_lt_of_pos _ hpos
  have h2 : 0 ≤ residuo m k := Int.emod_nonneg _ hm0
  exact (Int.toNat_lt h2).mpr h1

/-- **El codigo cabe en `m * m`.** -/
theorem cod_lt (m k : Nat) (hm : 1 ≤ m) : cod m k < m * m := by
  have ha : residuoSig m k < m := residuoSig_lt m k hm
  have hb : residuoSig m (k + 1) < m := residuoSig_lt m (k + 1) hm
  have h1 : residuoSig m k * m + residuoSig m (k + 1) <
      residuoSig m k * m + m := Nat.add_lt_add_left hb _
  have h2 : residuoSig m k * m + m = (residuoSig m k + 1) * m := by
    rw [Nat.succ_mul]
  have h3 : (residuoSig m k + 1) * m ≤ m * m :=
    Nat.mul_le_mul_right m (by omega)
  exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3

/-- **El codigo separa las coordenadas.**  Dos pares con coordenadas `< m` y el
mismo codigo son el mismo par. -/
theorem cod_inyectivo (m a b a' b' : Nat) (ha : a < m) (hb : b < m)
    (ha' : a' < m) (hb' : b' < m)
    (h : a * m + b = a' * m + b') : a = a' ∧ b = b' := by
  have aux : ∀ a b a' b', a < m → b < m → a' < m → b' < m →
      a * m + b = a' * m + b' → a ≤ a' → a = a' ∧ b = b' := by
    intro a b a' b' ha hb ha' hb' h hle
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
    have h2 : a * m + b = a * m + (t * m + b') := by
      rw [Nat.add_mul, Nat.add_assoc] at h
      exact h
    have hb_eq : b = t * m + b' := Nat.add_left_cancel h2
    have ht : t = 0 := by
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · exact h0
      · have h1 : 1 * m ≤ t * m := Nat.mul_le_mul_right m hpos
        have : m ≤ t * m := by simpa using h1
        omega
    rw [ht] at hb_eq ⊢
    simp only [Nat.zero_mul, Nat.zero_add] at hb_eq
    exact ⟨rfl, hb_eq⟩
  rcases Nat.le_total a a' with hle | hle
  · exact aux a b a' b' ha hb ha' hb' h hle
  · obtain ⟨h1, h2⟩ := aux a' b' a b ha' hb' ha hb h.symm hle
    exact ⟨h1.symm, h2.symm⟩

/-- **El codigo da la colision de residuos.**  Si `cod m i = cod m j`, los dos
residuos coinciden, y por tanto `m` divide a las dos diferencias. -/
theorem cod_dvd (m i j : Nat) (hm : 1 ≤ m) (h : cod m i = cod m j) :
    (m : Int) ∣ fib j - fib i ∧ (m : Int) ∣ fib (j + 1) - fib (i + 1) := by
  obtain ⟨hA, hB⟩ :=
    cod_inyectivo m (residuoSig m i) (residuoSig m (i + 1))
      (residuoSig m j) (residuoSig m (j + 1))
      (residuoSig_lt m i hm) (residuoSig_lt m (i + 1) hm)
      (residuoSig_lt m j hm) (residuoSig_lt m (j + 1) hm) h
  have hm0 : (m : Int) ≠ 0 := by omega
  have clave : ∀ k l : Nat, residuoSig m k = residuoSig m l →
      (m : Int) ∣ fib l - fib k := by
    intro k l hkl
    have hk0 : 0 ≤ residuo m k := Int.emod_nonneg _ hm0
    have hl0 : 0 ≤ residuo m l := Int.emod_nonneg _ hm0
    have hcast : ((residuoSig m k : Nat) : Int) = ((residuoSig m l : Nat) : Int) := by
      rw [hkl]
    have hres : residuo m k = residuo m l := by
      simpa only [residuoSig, Int.toNat_of_nonneg hk0, Int.toNat_of_nonneg hl0] using hcast
    rw [Int.dvd_iff_emod_eq_zero]
    exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).1 hres.symm
  exact ⟨clave i j hA, clave (i + 1) (j + 1) hB⟩

/-- **Hay una colision entre `0` y `m * m`.**  Son `m*m + 1` codigos distintos
en `m*m` huecos. -/
theorem existe_colision (m : Nat) (hm : 1 ≤ m) :
    ∃ i j, i ≤ m * m ∧ j ≤ m * m ∧ i ≠ j ∧ cod m i = cod m j :=
  no_inyectiva (cod m) (m * m) (m * m) (Nat.le_refl _) (fun k _ => cod_lt m k hm)

/-- **Existe un retorno, y por debajo de `m * m`.**  La colision de la seccion
anterior, leida como colision de pares, es un periodo de Pisano. -/
theorem existe_pisano_acotado (m : Nat) (hm : 1 ≤ m) :
    ∃ d, 1 ≤ d ∧ d ≤ m * m ∧ EsPisano m d := by
  obtain ⟨i, j, hi, hj, hne, heq⟩ := existe_colision m hm
  have hd := cod_dvd m i j hm heq
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨j - i, by omega, by omega, pisano_de_colision m i j hlt hd.1 hd.2⟩
  · have h1 : (m : Int) ∣ fib i - fib j := dvd_neg_sub hd.1
    have h2 : (m : Int) ∣ fib (i + 1) - fib (j + 1) := dvd_neg_sub hd.2
    exact ⟨i - j, by omega, by omega, pisano_de_colision m j i hlt h1 h2⟩

/-! ## 3. El minimo retorno y su divisibilidad -/

local instance instDecDvdInt (a b : Int) : Decidable (a ∣ b) :=
  decidable_of_iff (b % a = 0) Int.dvd_iff_emod_eq_zero.symm

local instance instDecEsPisano (m k : Nat) : Decidable (EsPisano m k) := by
  unfold EsPisano
  infer_instance

/-- **Minimo por buena ordenacion**, constructivo: de un testigo `N` se obtiene
el minimo global de `p`.  Induccion fuerte sobre `N`, con la busqueda acotada
`decLt` para decidir si hay algo mas abajo. -/
theorem existe_minimo (p : Nat → Prop) [DecidablePred p] (N : Nat) (hN : p N) :
    ∃ n, p n ∧ ∀ m, p m → n ≤ m :=
  Nat.strongRecOn (motive := fun N => p N → ∃ n, p n ∧ ∀ m, p m → n ≤ m) N
    (fun N ih hN => by
      cases hdec : decLt p N with
      | isTrue hex =>
          obtain ⟨k, hk, hpk⟩ := hex
          exact ih k hk hpk
      | isFalse hex =>
          refine ⟨N, hN, ?_⟩
          intro m hm
          rcases Nat.lt_or_ge m N with hlt | hge
          · exact absurd ⟨m, hlt, hm⟩ hex
          · exact hge)
    hN

/-- **Dos retornos dan un retorno.**  Si `pi < r` y los dos son `EsPisano`, sus
pares son los dos congruentes a `(0, 1)`, y el retroceso produce
`EsPisano m (r - pi)`. -/
theorem retorno_resta (m pi r : Nat) (hpi : EsPisano m pi) (hr : EsPisano m r)
    (hlt : pi < r) : EsPisano m (r - pi) := by
  obtain ⟨-, h1pi, h2pi⟩ := hpi
  obtain ⟨-, h1r, h2r⟩ := hr
  have hd1 : (m : Int) ∣ fib r - fib pi := Int.dvd_sub h1r h1pi
  have hd2 : (m : Int) ∣ fib (r + 1) - fib (pi + 1) := by
    have h := Int.dvd_sub h2r h2pi
    rwa [show fib (r + 1) - 1 - (fib (pi + 1) - 1) =
      fib (r + 1) - fib (pi + 1) from by omega] at h
  exact pisano_de_colision m pi r hlt hd1 hd2

/-- **El minimo retorno divide a todos.**  Es la definicion por division de
`EsPeriodo`: induccion fuerte sobre `r`, con `retorno_resta` para bajar. -/
theorem periodo_del_minimo (m pi : Nat) (hpi : EsPisano m pi)
    (hmin : ∀ k, EsPisano m k → pi ≤ k) : EsPeriodo m pi := by
  refine ⟨hpi, ?_⟩
  have hpi1 : 1 ≤ pi := hpi.1
  have key : ∀ r, EsPisano m r → pi ∣ r := fun r =>
    Nat.strongRecOn (motive := fun r => EsPisano m r → pi ∣ r) r
      (fun r ih hr => by
        rcases Nat.lt_trichotomy r pi with hlt | heq | hgt
        · exact absurd (hmin r hr) (by omega)
        · exact ⟨1, by simp [heq]⟩
        · have hret : EsPisano m (r - pi) := retorno_resta m pi r hpi hr hgt
          obtain ⟨c, hc⟩ := ih (r - pi) (by omega) hret
          refine ⟨c + 1, ?_⟩
          have hr' : r = (r - pi) + pi := by omega
          rw [hr', hc, Nat.mul_succ])
  intro r _ hr
  exact key r hr

/-- **El periodo existe y es unico.**  La existencia sale del minimo retorno; la
unicidad, de que dos periodos se dividen mutuamente. -/
theorem esPeriodo_uniq {m pi pi' : Nat} (h : EsPeriodo m pi) (h' : EsPeriodo m pi') :
    pi = pi' := by
  obtain ⟨hp, hmin⟩ := h
  obtain ⟨hp', hmin'⟩ := h'
  exact Nat.dvd_antisymm (hmin pi' hp'.1 hp') (hmin' pi hp.1 hp)

/-! ## 4. Cierre: el periodo, para todo `m >= 1` -/

/-- **`pi(m)` existe, y por debajo de `m * m`.**  Sin primalidad, sin `2` ni `5`
fuera, y sin `Classical.choice`: el palomar es constructivo y el minimo se busca
con `decLt`. -/
theorem existe_periodo_pisano (m : Nat) (hm : 1 ≤ m) :
    ∃ pi, EsPeriodo m pi ∧ pi ≤ m * m := by
  obtain ⟨d, -, hd, hpd⟩ := existe_pisano_acotado m hm
  obtain ⟨pi, hpi, hmin⟩ := existe_minimo (EsPisano m) d hpd
  have hpile : pi ≤ d := hmin d hpd
  exact ⟨pi, periodo_del_minimo m pi hpi hmin, by omega⟩

/-- **El orden de `phi` existe.**  Es H118 leido al reves: el periodo del `m`
dado es el orden de `phi` en `Z[phi]/(m)`. -/
theorem existe_orden_phi (m : Nat) (hm : 1 ≤ m) : ∃ o, EsOrdenMod m phi o := by
  obtain ⟨pi, hpi, -⟩ := existe_periodo_pisano m hm
  exact ⟨pi, (periodo_iff_orden m pi).1 hpi⟩

/-- **La dicotomia de H118, con el periodo ya existente.**  Para todo `m >= 3` y
todo rango `a`, el periodo (que ahora existe, con cota) es `2a` o `4a`.  Lo
unico que sigue siendo dato es `EsRango m a`. -/
theorem dicotomia_con_periodo (m a : Nat) (hm : 3 ≤ m) (h : EsRango m a) (ha : 1 ≤ a) :
    ∃ pi, EsPeriodo m pi ∧ pi ≤ m * m ∧ (pi = 2 * a ∨ pi = 4 * a) := by
  obtain ⟨pi, hpi, hle⟩ := existe_periodo_pisano m (by omega)
  exact ⟨pi, hpi, hle, pisano_dicotomia m a pi hm h ha hpi⟩

/-- **Cierre H119.**  Existe el periodo para todo `m >= 1`, con cota `m * m`; es
unico; es el orden de `phi`; y la dicotomia de H118 se puede enunciar con el
periodo ya existente. -/
theorem cierre_h119 :
    (∀ m : Nat, 1 ≤ m → ∃ pi, EsPeriodo m pi) ∧
    (∀ m : Nat, 1 ≤ m → ∃ pi, EsPeriodo m pi ∧ pi ≤ m * m) ∧
    (∀ m pi pi' : Nat, EsPeriodo m pi → EsPeriodo m pi' → pi = pi') ∧
    (∀ m : Nat, 1 ≤ m → ∃ o, EsOrdenMod m phi o) ∧
    (∀ m a : Nat, 3 ≤ m → EsRango m a → 1 ≤ a →
      ∃ pi, EsPeriodo m pi ∧ pi ≤ m * m ∧ (pi = 2 * a ∨ pi = 4 * a)) :=
  ⟨fun m hm => (existe_periodo_pisano m hm).imp (fun _ hp => hp.1),
    existe_periodo_pisano,
    fun _ _ _ h h' => esPeriodo_uniq h h',
    existe_orden_phi,
    dicotomia_con_periodo⟩

end ExistenciaPisanoH119
