import FormalizacionMonotile.Topologia.TorreAlphaExactaH93

/-!
  H94: el orden de `phi` deja de ser un parametro y el rango divide la mitad.

  H89--H93 midieron siempre con el orden como dato: `EsOrdenMod q phi d` entra
  como hipotesis y los teoremas dicen que *si* el orden es `d`, entonces el
  rango de aparicion es `d / gcd(d, 4)`.  Aqui se cierra la mitad de ese hueco
  que no necesita Frobenius: en cuanto hay **un** exponente positivo que
  devuelve `1`, el orden existe, es unico y se calcula por comparacion.
  La unicidad y la minimalidad no se postulan: salen de un escaneo acotado.

  ## 1. El escaneo

  `primerDesde P lo fuel` recorre `lo, lo+1, ..., lo+fuel` y devuelve el primer
  indice que cumple `P` (o `lo` si no hay ninguno).  La especificacion es la
  fuerte: devuelve un indice en el rango, cumple `P`, y **ningun** indice
  anterior del rango lo cumple.  Es la version lineal de `buscarAux` de H62;
  aqui no hace falta biseccion porque el rango es el exponente que devuelve `1`,
  que en la practica es `p -+ 1` y no una ventana grande.

  ## 2. El orden existe

  Con un testigo `phi^M = 1 (mod q)` y `M > 0`, el escaneo de `[1, M]` produce
  `ordenDe q M`, que es el minimo exponente positivo con esa propiedad.  Falta
  lo que la definicion de orden pide de mas: que todo exponente que devuelve `1`
  sea multiplo de el.  Se prueba con la division euclidea: si `r = d c + s` con
  `s < d`, entonces `phi^s = phi^r (phi^d)^(-c) = 1`, y la minimalidad obliga a
  `s = 0`.  La cancelacion se evita: no se invierte nada, se compone la
  congruencia de `phi^r` con la de `phi^(d c)` y se usa que `phi^d = 1`.

  ## 3. El rango divide la mitad

  Con el orden ya construido, la mitad deductiva de H77 se escribe sin
  hipotesis de orden: de `phi^(p-1) = 1` o `phi^(p+1) = -1` (mod `p`) sale

      `alpha_p = gcd... / gcd(.,4)`   divide a   `(p -+ 1) / 2`,

  que es `alpha_p | (p - eps)/2`, es decir `alpha_p < p`.  Es `fib_de_cong_uno`
  de H93 compuesto con `fib_iff_alfa`: `p | F_(2m)` y `2m = p -+ 1` dejan
  `alpha_p | m`, sin Frobenius y sin reciprocidad cuadratica.

  ## Lo que queda probado y lo que no

  Probado: si hay un retorno, el orden existe y es el minimo; el rango de
  aparicion divide la mitad `(p -+ 1)/2` en cuanto la congruencia de Frobenius
  se conoce; y dos testigos (`q = 5` y `q = 8`) que ejercitan el escaneo.

  No probado, y no se insinua:

  - la congruencia de Frobenius misma, `phi^(p-1) = 1` o `phi^(p+1) = -1`
    (mod `p`): necesita el pequeno teorema de Fermat y el criterio de Euler para
    `5`, o sea el binomio `(a + b)^p` en `Nat`.  Ese binomio es la puerta del
    bloque siguiente, no de este: ni `Nat.choose` ni `add_pow` existen en este
    toolchain, la suma hay que construirla con recursion propia;
  - que el orden construido sea el que la torre de H91 necesita en cada nivel:
    `ordenDe` mide el nivel para el que se le da el testigo, y la compatibilidad
    entre niveles sigue siendo la escalera de H89/H91.
-/

set_option maxHeartbeats 1000000

namespace OrdenConstructivoH94

open LevantamientoBinomialH86
open BaseImparRamificacionH87
open EscaleraImparH88
open PuenteOrdenImparH89
open CriterioNormaProfundidadH91
open PuenteAlphaTorreH92
open TorreAlphaExactaH93

/-! ## 1. El escaneo acotado -/

/-- Primer indice de `[lo, lo + fuel]` que cumple `P`; si no hay ninguno,
devuelve `lo`.  La recursion es estructural en el combustible. -/
def primerDesde (P : Nat → Prop) [DecidablePred P] (lo : Nat) : Nat → Nat
  | 0 => lo
  | fuel + 1 => if P lo then lo else primerDesde P (lo + 1) fuel

/-- **Especificacion fuerte del escaneo.**  Si `P` se cumple en el extremo
derecho, el resultado esta en el rango, cumple `P` y es el primero. -/
theorem primerDesde_spec (P : Nat → Prop) [DecidablePred P] :
    ∀ fuel lo, P (lo + fuel) →
      lo ≤ primerDesde P lo fuel ∧ primerDesde P lo fuel ≤ lo + fuel ∧
        P (primerDesde P lo fuel) ∧
        ∀ k, lo ≤ k → k < primerDesde P lo fuel → ¬ P k := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo hP
      simp only [primerDesde]
      exact ⟨Nat.le_refl _, by omega, hP, by omega⟩
  | succ fuel ih =>
      intro lo hP
      simp only [primerDesde]
      split
      · rename_i hPlo
        exact ⟨Nat.le_refl _, by omega, hPlo, by omega⟩
      · rename_i hnPlo
        have hP' : P (lo + 1 + fuel) := by
          rw [show lo + 1 + fuel = lo + (fuel + 1) by omega]
          exact hP
        obtain ⟨h1, h2, h3, h4⟩ := ih (lo + 1) hP'
        refine ⟨by omega, by omega, h3, ?_⟩
        intro k hk hkr hPk
        by_cases hkl : k = lo
        · subst hkl
          exact hnPlo hPk
        · exact h4 k (by omega) hkr hPk

/-! ## 2. El orden, construido -/

/-- **El orden de `phi` modulo `q`, calculado.**  Se escanea `[1, M]` con el
testigo `M` como cota. -/
def ordenDe (q M : Nat) : Nat :=
  primerDesde (fun k => CongZPhi q (pot k phi) uno) 1 (M - 1)

/-- **Especificacion de `ordenDe`.**  Devuelve un exponente positivo, acotado
por `M`, que devuelve `1`, y ningun exponente positivo menor lo hace. -/
theorem ordenDe_spec (q M : Nat) (hM : 0 < M)
    (h : CongZPhi q (pot M phi) uno) :
    1 ≤ ordenDe q M ∧ ordenDe q M ≤ M ∧
      CongZPhi q (pot (ordenDe q M) phi) uno ∧
      ∀ k, 1 ≤ k → k < ordenDe q M → ¬ CongZPhi q (pot k phi) uno := by
  have hP : CongZPhi q (pot (1 + (M - 1)) phi) uno := by
    rw [show 1 + (M - 1) = M by omega]
    exact h
  have hspec := primerDesde_spec (fun k => CongZPhi q (pot k phi) uno) (M - 1) 1 hP
  simp only [ordenDe]
  exact ⟨hspec.1, by omega, hspec.2.2.1, hspec.2.2.2⟩

/-- **El orden existe si hay un retorno.**  Con un testigo positivo, `ordenDe`
cumple la definicion completa de `EsOrdenMod`: la divisibilidad de todo
exponente que devuelve `1` sale de la division euclidea y de la minimalidad del
escaneo.  Esto elimina `EsOrdenMod` del contrato de H89--H93. -/
theorem esOrdenMod_ordenDe (q M : Nat) (hM : 0 < M)
    (h : CongZPhi q (pot M phi) uno) : EsOrdenMod q phi (ordenDe q M) := by
  obtain ⟨h1, _h2, h3, h4⟩ := ordenDe_spec q M hM h
  have hd : 0 < ordenDe q M := by omega
  refine ⟨hd, h3, ?_⟩
  intro r hr hrc
  have hmod : ordenDe q M * (r / ordenDe q M) + r % ordenDe q M = r :=
    Nat.div_add_mod r (ordenDe q M)
  have hlt : r % ordenDe q M < ordenDe q M := Nat.mod_lt r hd
  -- `phi^r` se parte en el bloque `d` y el resto `r % d`
  have hsplit : pot r phi =
      pot (ordenDe q M * (r / ordenDe q M)) phi ⊠ pot (r % ordenDe q M) phi := by
    conv => lhs; rw [← hmod]
    rw [pot_add]
  have hmul : pot (ordenDe q M * (r / ordenDe q M)) phi =
      pot (r / ordenDe q M) (pot (ordenDe q M) phi) := by
    rw [Nat.mul_comm, EscaleraImparH88.pot_mul]
  -- el bloque es `1` por ser potencia del orden
  have hcong1 : CongZPhi q (pot (ordenDe q M * (r / ordenDe q M)) phi) uno := by
    rw [hmul]
    have hh := cong_pot q (r / ordenDe q M) (pot (ordenDe q M) phi) uno h3
    rwa [pot_uno_pot] at hh
  -- y multiplicar por `1` no mueve al resto
  have hcong2 : CongZPhi q
      (pot (ordenDe q M * (r / ordenDe q M)) phi ⊠ pot (r % ordenDe q M) phi)
      (pot (r % ordenDe q M) phi) := by
    have hp := cong_por q _ uno (pot (r % ordenDe q M) phi)
      (pot (r % ordenDe q M) phi) hcong1 (cong_refl q _)
    rwa [uno_por] at hp
  have hchain : CongZPhi q (pot r phi) (pot (r % ordenDe q M) phi) := by
    rw [hsplit]
    exact hcong2
  have hPs : CongZPhi q (pot (r % ordenDe q M) phi) uno :=
    cong_trans q _ _ _ (cong_symm q _ _ hchain) hrc
  -- el resto no puede ser positivo: seria un exponente menor
  have hs : r % ordenDe q M = 0 := by
    by_cases hz : r % ordenDe q M = 0
    · exact hz
    · exact absurd hPs (h4 (r % ordenDe q M) (by omega) hlt)
  exact ⟨r / ordenDe q M, by omega⟩

/-! ## 3. El rango de aparicion divide la mitad -/

/-- **La mitad escindida.**  Si `phi^(2m) = 1 (mod q)` y el orden de `phi` es
`d`, el rango de aparicion `d / gcd(d, 4)` divide a `m`.  Con `2m = p - 1` esto
es `alpha_p | (p - 1)/2`: la cota que H77 usaba como hipotesis aritmetica. -/
theorem alfa_dvd_mitad_uno (q m d : Nat) (hq : 0 < q) (hord : EsOrdenMod q phi d)
    (h : CongZPhi q (pot (2 * m) phi) uno) : d / Nat.gcd d 4 ∣ m :=
  (fib_iff_alfa q d hq hord m).1 (fib_de_cong_uno q m h)

/-- **La mitad inerte.**  La version con `phi^(2m) = -1 (mod q)`, que con
`2m = p + 1` da `alpha_p | (p + 1)/2`. -/
theorem alfa_dvd_mitad_menos_uno (q m d : Nat) (hq : 0 < q)
    (hord : EsOrdenMod q phi d) (h : CongZPhi q (pot (2 * m) phi) (esc (-1) uno)) :
    d / Nat.gcd d 4 ∣ m :=
  (fib_iff_alfa q d hq hord m).1 (fib_de_cong_menos_uno q m h)

/-- **Sin hipotesis de orden.**  Con el testigo positivo, `esOrdenMod_ordenDe`
suministra el `d`: la conclusion habla del orden construido y no de un dato. -/
theorem alfa_dvd_mitad_uno_autonomo (q m : Nat) (hq : 0 < q) (hm : 0 < m)
    (h : CongZPhi q (pot (2 * m) phi) uno) :
    ordenDe q (2 * m) / Nat.gcd (ordenDe q (2 * m)) 4 ∣ m :=
  alfa_dvd_mitad_uno q m (ordenDe q (2 * m)) hq
    (esOrdenMod_ordenDe q (2 * m) (Nat.mul_pos (by decide) hm) h) h

/-- **De `-1` a `1`.**  Si `phi^M = -1 (mod q)`, su cuadrado devuelve `1`: el
testigo que `ordenDe` necesita para el lado inerte. -/
theorem cong_uno_de_menos_uno (q M : Nat)
    (h : CongZPhi q (pot M phi) (esc (-1) uno)) :
    CongZPhi q (pot (2 * M) phi) uno := by
  have hsq : esc (-1) uno ⊠ esc (-1) uno = uno := by decide
  have hsum : 2 * M = M + M := by omega
  rw [hsum, pot_add]
  have hp := cong_por q (pot M phi) (esc (-1) uno) (pot M phi) (esc (-1) uno) h h
  rwa [hsq] at hp

/-- **Sin hipotesis de orden, lado inerte.** -/
theorem alfa_dvd_mitad_menos_uno_autonomo (q m : Nat) (hq : 0 < q) (hm : 0 < m)
    (h : CongZPhi q (pot (2 * m) phi) (esc (-1) uno)) :
    ordenDe q (2 * (2 * m)) / Nat.gcd (ordenDe q (2 * (2 * m))) 4 ∣ 2 * m :=
  alfa_dvd_mitad_uno q (2 * m) (ordenDe q (2 * (2 * m))) hq
    (esOrdenMod_ordenDe q (2 * (2 * m))
      (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hm))
      (cong_uno_de_menos_uno q (2 * m) h))
    (cong_uno_de_menos_uno q (2 * m) h)

/-- **Testigo `q = 5`.**  `phi^20 = 1 (mod 5)`, asi que el escaneo arranca con
testigo y devuelve un exponente entre `1` y `20`; que sea el minimo lo dice
`ordenDe_spec`, no este enunciado. -/
theorem testigo_cinco : CongZPhi 5 (pot 20 phi) uno ∧
    1 ≤ ordenDe 5 20 ∧ ordenDe 5 20 ≤ 20 := by
  have h : CongZPhi 5 (pot 20 phi) uno := by decide
  exact ⟨h, (ordenDe_spec 5 20 (by decide) h).1, (ordenDe_spec 5 20 (by decide) h).2.1⟩

/-- **Testigo `q = 8`.**  El caso no primo, donde el modulo ya es potencia y el
escaneo no usa ninguna hipotesis aritmetica. -/
theorem testigo_ocho : CongZPhi 8 (pot 12 phi) uno ∧ 1 ≤ ordenDe 8 12 := by
  have h : CongZPhi 8 (pot 12 phi) uno := by decide
  exact ⟨h, (ordenDe_spec 8 12 (by decide) h).1⟩

/-- **El corolario en forma de cota.**  `alpha_q` no solo divide a `m`: tambien
se deja acotar por el, que es la forma en que H77 lo consume. -/
theorem alfa_cota (q m d : Nat) (hq : 0 < q) (hord : EsOrdenMod q phi d)
    (h : CongZPhi q (pot (2 * m) phi) uno) (hm : 0 < m) :
    d / Nat.gcd d 4 ≤ m :=
  Nat.le_of_dvd hm (alfa_dvd_mitad_uno q m d hq hord h)

end OrdenConstructivoH94
