import FormalizacionMonotile.Topologia.CotaMitadH103

/-!
  H104: los primos que faltaban, y las primeras familias mixtas con cota.

  H103 dejo escrito el muro: `esRangoMul` (H100) compone dos factores coprimos,
  pero para escribir el rango de `2 p` o de `5 p` hace falta `Primo 2` o
  `Primo 5`, y en el arbol **no habia ninguna prueba concreta de `Primo n`**.
  `Primo` (H76) es una proposicion con dos cuantificadores sobre `Nat` (la ley
  de Euclides y la lista de divisores), asi que ni `decide` ni `simp` la
  atacan directamente.

  Aqui se construye el unico ladrillo que faltaba, y con el se cierran las
  primeras familias mixtas.

  ## 1. Un constructor que reduce `Primo p` a dos tablas finitas

  Las dos condiciones de `Primo p` para `p` **concreto** son decidibles:

  * **divisores** (`divisores_de_mod`): alcanza con revisar `p % d` para todo
    `2 <= d < p`.  Si `d | p` entonces `d <= p` (`Nat.le_of_dvd`), y los casos
    `d = 0, 1, p` se descartan a mano; el resto cae en la tabla;
  * **Euclides** (`euclides_de_mod`): `p | a b` equivale a
    `((a % p) * (b % p)) % p = 0` (`Nat.dvd_iff_mod_eq_zero` y `Nat.mul_mod`),
    de modo que la ley de Euclides se reduce a la tabla de productos nula
    modulo `p`.

  El kernel comprueba la tabla por `decide` en el momento de la prueba: no se
  ejecuta nada en tiempo de compilacion del binario, es reduccion de `Nat`.
  Con eso, `Primo 2`, `Primo 3`, `Primo 5` y `Primo 7` son de una linea, y
  cualquier primo pequeno que haga falta despues es otra linea.

  ## 2. Las torres de `2` y de `5` entran en `EsRango`

  `esRangoTorre` (H100) solo pedia el `Primo` del nivel 1.  Con los testigos
  concretos quedan `EsRango (2^k) (alfaTorre 2 k)` y lo mismo para `3` y `5`.

  ## 3. Las familias mixtas: el resultado nuevo

  Con `Primo 2` y `Primo 5` ya se puede aplicar `esRangoMul` a un factor par o
  ramificado contra una torre impar.  La cota se arma con la forma **sin
  division** de H103, `2 alpha_(p^k) <= (p + 1) p^(k-1)`:

  * **`2 p^k`** (`p >= 7`): `alpha = lcm 3 (alpha_(p^k)) <= 3 alpha_(p^k)`, y
    `2 alpha <= (p+1) p^(k-1)`; como `3 (p+1) < 4 p` para `p > 3`, sale
    `alpha < 2 p^k`.  El margen **no** existe en `p = 3`: alli
    `lcm 3 2 = 6 = 2 * 3`, y por eso la hipotesis es `3 < p`, no `p != 2`;
  * **`5 p^k`** (`p != 5`): `alpha = lcm 5 (alpha_(p^k)) <= 5 alpha_(p^k)` y
    ahora `5 (p+1) < 10 p` para todo `p > 1`, asi que la cota vale desde
    `p = 3` sin margen extra.  El caso `p = 2` queda fuera porque `10` es
    justamente una de las excepciones (`alpha_10 = 15`).

  ## 4. Las excepciones, certificadas

  No se clasifica nada: se dejan tres valores exactos que cualquier
  clasificacion futura tiene que respetar, y que corrigen el intento de
  escribir "solo las familias de `5` son excepcionales":

  * `alpha_6 = 6`: el `lcm 3 2` de `6 = 2 * 3` iguala al modulo, asi que la
    cota estricta **tambien** falla fuera de las familias de `5`;
  * `alpha_10 = 15 > 10`: el `lcm` del compuesto `2 * 5` supera al modulo;
  * `alpha_2 = 3 > 2`: el testigo base de H98, que ninguna familia de `5`
    contiene.

  ## Lo que queda probado y lo que no

  Probado: `Primo 2`, `Primo 3`, `Primo 5`, `Primo 7`; las torres de `2`, `3`
  y `5` dentro de `EsRango`; y las cotas estrictas
  `alpha_(2 p^k) < 2 p^k` (`3 < p`) y `alpha_(5 p^k) < 5 p^k` (`p != 5`).

  No probado: la clasificacion completa de los `m` con `alpha_m >= m`.  Con
  esto quedan certificadas las excepciones `2`, `6`, `10` y las potencias de
  `5`, pero falta el resto de las familias (en particular `2 * 5^k` y
  `6 * 5^k`), y falta ademas la igualdad exacta `alpha_(5^k) = 5^k` para
  `k >= 3`, que no se sigue de `alfaTorre_cinco_cuadrado` (H99, solo `k = 2`).
-/

set_option maxHeartbeats 1000000

namespace PrimosConcretosH104

open AnatomiaColisionesH76
open TorrePotenciasPrimoH99
open CotaAlphaIncondicionalH98
open CierreCompuestoH100
open CotaMitadH103

/-! ## 1. El constructor: `Primo p` desde dos tablas -/

/-- **Divisores triviales desde la tabla de restos.**  Si ningun `d` entre `2`
y `p - 1` divide a `p`, los unicos divisores de `p` son `1` y `p`. -/
theorem divisores_de_mod (p : Nat) (hp2 : 2 ≤ p)
    (hdiv : ∀ d, d < p → 2 ≤ d → p % d ≠ 0) :
    ∀ d, d ∣ p → d = 1 ∨ d = p := by
  intro d hd
  have hp0 : 0 < p := by omega
  by_cases h1 : d = 1
  · exact Or.inl h1
  · right
    have hd2 : 2 ≤ d := by
      rcases Nat.lt_or_gt_of_ne h1 with h | h
      · have hd0 : d = 0 := by omega
        subst hd0
        obtain ⟨c, hc⟩ := hd
        simp at hc
        omega
      · omega
    have hle : d ≤ p := Nat.le_of_dvd hp0 hd
    have hnlt : ¬ d < p := by
      intro hlt
      have hmod : p % d = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
      exact hdiv d hlt hd2 hmod
    omega

/-- **La ley de Euclides desde la tabla de productos.**  Si ningun producto de
restos no nulos se anula modulo `p`, entonces `p` es primo para el producto.
La traduccion es `Nat.dvd_iff_mod_eq_zero` mas `Nat.mul_mod`. -/
theorem euclides_de_mod (p : Nat) (hp0 : 0 < p)
    (heucl : ∀ r1, r1 < p → ∀ r2, r2 < p → (r1 * r2) % p = 0 → r1 = 0 ∨ r2 = 0) :
    ∀ a b, p ∣ a * b → p ∣ a ∨ p ∣ b := by
  intro a b hab
  have hmod : (a * b) % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hab
  rw [Nat.mul_mod] at hmod
  rcases heucl (a % p) (Nat.mod_lt a hp0) (b % p) (Nat.mod_lt b hp0) hmod with h | h
  · exact Or.inl (Nat.dvd_of_mod_eq_zero h)
  · exact Or.inr (Nat.dvd_of_mod_eq_zero h)

/-- **`Primo p` desde dos tablas de `Nat`.**  Es el constructor que faltaba en
el arbol: para un `p` concreto, las dos tablas se cierran con `decide`. -/
theorem primo_de_decide (p : Nat) (hp2 : 2 ≤ p)
    (hdiv : ∀ d, d < p → 2 ≤ d → p % d ≠ 0)
    (heucl : ∀ r1, r1 < p → ∀ r2, r2 < p → (r1 * r2) % p = 0 → r1 = 0 ∨ r2 = 0) :
    Primo p :=
  ⟨by omega, euclides_de_mod p (by omega) heucl, divisores_de_mod p hp2 hdiv⟩

/-! ## 2. Los cuatro testigos -/

/-- `2` es primo.  La tabla de divisores es vacia y la de restos tiene cuatro
casos. -/
theorem primo_dos : Primo 2 :=
  primo_de_decide 2 (by decide) (by decide) (by decide)

/-- `3` es primo: nueve productos de restos. -/
theorem primo_tres : Primo 3 :=
  primo_de_decide 3 (by decide) (by decide) (by decide)

/-- `5` es primo: veinticinco productos de restos.  Es el que desbloquea la
familia `5 p^k` y el puente `5 - 31 - 3 - 2` visto como modulo compuesto. -/
theorem primo_cinco : Primo 5 :=
  primo_de_decide 5 (by decide) (by decide) (by decide)

/-- `7` es primo: el primer miembro de la familia `2 p^k` con margen. -/
theorem primo_siete : Primo 7 :=
  primo_de_decide 7 (by decide) (by decide) (by decide)

/-! ## 3. Las torres concretas dentro de `EsRango` -/

/-- La torre de `2` tiene rango `alfaTorre 2 k`. -/
theorem esRango_dos_pot (k : Nat) (hk : 1 ≤ k) : EsRango (2 ^ k) (alfaTorre 2 k) :=
  esRangoTorre 2 primo_dos k hk

/-- La torre de `3` tiene rango `alfaTorre 3 k`. -/
theorem esRango_tres_pot (k : Nat) (hk : 1 ≤ k) : EsRango (3 ^ k) (alfaTorre 3 k) :=
  esRangoTorre 3 primo_tres k hk

/-- La torre de `5` tiene rango `alfaTorre 5 k`. -/
theorem esRango_cinco_pot (k : Nat) (hk : 1 ≤ k) : EsRango (5 ^ k) (alfaTorre 5 k) :=
  esRangoTorre 5 primo_cinco k hk

/-! ## 4. Las familias mixtas `2 p^k` y `5 p^k` -/

/-- **El rango de `2 p^k`.**  Con `p` impar, la parte `2` aporta `alpha_2 = 3`
y la torre aporta `alfaTorre p k`; dos primos distintos son coprimos, asi que
el rango es el `lcm`.  Es la primera vez que el arbol escribe el rango de un
modulo con un factor par y otro impar. -/
theorem esRango_dos_por_torre (p k : Nat) (hp : Primo p) (h2 : p ≠ 2) (hk : 1 ≤ k) :
    EsRango (2 * p ^ k) (Nat.lcm 3 (alfaTorre p k)) := by
  have hcop : Nat.Coprime (2 ^ 1) (p ^ k) :=
    (coprimo_de_distintos 2 p primo_dos hp (by omega)).pow 1 k
  have h := esRangoMul (2 ^ 1) (p ^ k) (alfaTorre 2 1) (alfaTorre p k) hcop
    (esRangoTorre 2 primo_dos 1 (by decide)) (esRangoTorre p hp k hk)
  simpa [alfaTorre_uno, rango_dos] using h

/-- **El rango de `5 p^k`.**  La parte ramificada aporta `alpha_5 = 5`, y el
resto de la torre el suyo: `lcm 5 (alfaTorre p k)`. -/
theorem esRango_cinco_por_torre (p k : Nat) (hp : Primo p) (h5 : p ≠ 5) (hk : 1 ≤ k) :
    EsRango (5 * p ^ k) (Nat.lcm 5 (alfaTorre p k)) := by
  have hcop : Nat.Coprime (5 ^ 1) (p ^ k) :=
    (coprimo_de_distintos 5 p primo_cinco hp (fun h => h5 h.symm)).pow 1 k
  have h := esRangoMul (5 ^ 1) (p ^ k) (alfaTorre 5 1) (alfaTorre p k) hcop
    (esRangoTorre 5 primo_cinco 1 (by decide)) (esRangoTorre p hp k hk)
  simpa [alfaTorre_uno, rango_cinco] using h

/-! ## 5. Las dos cotas estrictas nuevas -/

/-- **`alpha_(2 p^k) < 2 p^k` para `p > 3`.**  La cuenta: `lcm 3 alpha <= 3 alpha`,
y `2 alpha <= (p + 1) p^(k-1)` (H103); con `3 (p + 1) < 4 p` el doble del
`lcm` cabe en `2 (2 p^k)`.  En `p = 3` no hay margen (`lcm 3 2 = 6 = 2 * 3`),
por eso la hipotesis es `3 < p`. -/
theorem lcm_tres_menor (p k : Nat) (hp : Primo p) (h2 : p ≠ 2) (h5 : p ≠ 5)
    (hk : 1 ≤ k) (h3 : 3 < p) : Nat.lcm 3 (alfaTorre p k) < 2 * p ^ k := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hP : 0 < p ^ (k - 1) := Nat.pow_pos hp0
  have hα : 0 < alfaTorre p k := alfaTorre_pos p hp k hk
  have hpos : 0 < 3 * alfaTorre p k := Nat.mul_pos (by decide) hα
  have hdvd : Nat.lcm 3 (alfaTorre p k) ∣ 3 * alfaTorre p k :=
    Nat.lcm_dvd (Nat.dvd_mul_right 3 (alfaTorre p k))
      (Nat.dvd_mul_left (alfaTorre p k) 3)
  have hle : Nat.lcm 3 (alfaTorre p k) ≤ 3 * alfaTorre p k := Nat.le_of_dvd hpos hdvd
  have h2le : 2 * Nat.lcm 3 (alfaTorre p k) ≤ 6 * alfaTorre p k := by
    have h := Nat.mul_le_mul_left 2 hle
    rw [show 2 * (3 * alfaTorre p k) = 6 * alfaTorre p k by
      rw [← Nat.mul_assoc]] at h
    exact h
  have hdose := dos_alfaTorre_le p k hp h2 h5 hk
  have h6le : 6 * alfaTorre p k ≤ 3 * ((p + 1) * p ^ (k - 1)) := by
    have h := Nat.mul_le_mul_left 3 hdose
    rw [show 3 * (2 * alfaTorre p k) = 6 * alfaTorre p k by
      rw [← Nat.mul_assoc]] at h
    exact h
  have hkey : 3 * (p + 1) < 4 * p := by omega
  have hmul : 3 * ((p + 1) * p ^ (k - 1)) < 4 * (p * p ^ (k - 1)) := by
    rw [← Nat.mul_assoc 3 (p + 1) (p ^ (k - 1)),
      ← Nat.mul_assoc 4 p (p ^ (k - 1))]
    exact Nat.mul_lt_mul_of_pos_right hkey hP
  have hpk : p * p ^ (k - 1) = p ^ k := (pow_escalon p k hk).symm
  have hfin0 : 2 * Nat.lcm 3 (alfaTorre p k) < 4 * (p * p ^ (k - 1)) := by
    omega
  have hfin : 2 * Nat.lcm 3 (alfaTorre p k) < 2 * (2 * p ^ k) := by
    rw [← hpk]
    omega
  omega

/-- **El cierre de la familia `2 p^k`.**  Las dos caras juntas: el rango de
`2 p^k` es `lcm 3 (alfaTorre p k)` (H100 + `Primo 2`), y ese rango baja
estrictamente del modulo para `p >= 7`.  Es el paso de H77 en un compuesto con
factor par, que H100 no podia escribir. -/
theorem cierre_dos_por_torre (p k : Nat) (hp : Primo p) (h2 : p ≠ 2) (h5 : p ≠ 5)
    (hk : 1 ≤ k) (h3 : 3 < p) :
    EsRango (2 * p ^ k) (Nat.lcm 3 (alfaTorre p k)) ∧
      Nat.lcm 3 (alfaTorre p k) < 2 * p ^ k :=
  ⟨esRango_dos_por_torre p k hp h2 hk, lcm_tres_menor p k hp h2 h5 hk h3⟩
/-- **`alpha_(5 p^k) < 5 p^k` para todo `p != 5`** (incluido `p = 3`, donde el
margen es justo).  La parte ramificada no estorba: `lcm 5 alpha <= 5 alpha` y
`5 (p + 1) < 10 p` para todo `p > 1`. -/
theorem lcm_cinco_menor (p k : Nat) (hp : Primo p) (h2 : p ≠ 2) (h5 : p ≠ 5)
    (hk : 1 ≤ k) : Nat.lcm 5 (alfaTorre p k) < 5 * p ^ k := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hP : 0 < p ^ (k - 1) := Nat.pow_pos hp0
  have hα : 0 < alfaTorre p k := alfaTorre_pos p hp k hk
  have hpos : 0 < 5 * alfaTorre p k := Nat.mul_pos (by decide) hα
  have hdvd : Nat.lcm 5 (alfaTorre p k) ∣ 5 * alfaTorre p k :=
    Nat.lcm_dvd (Nat.dvd_mul_right 5 (alfaTorre p k))
      (Nat.dvd_mul_left (alfaTorre p k) 5)
  have hle : Nat.lcm 5 (alfaTorre p k) ≤ 5 * alfaTorre p k := Nat.le_of_dvd hpos hdvd
  have h2le : 2 * Nat.lcm 5 (alfaTorre p k) ≤ 10 * alfaTorre p k := by
    have h := Nat.mul_le_mul_left 2 hle
    rw [show 2 * (5 * alfaTorre p k) = 10 * alfaTorre p k by
      rw [← Nat.mul_assoc]] at h
    exact h
  have hdose := dos_alfaTorre_le p k hp h2 h5 hk
  have h10le : 10 * alfaTorre p k ≤ 5 * ((p + 1) * p ^ (k - 1)) := by
    have h := Nat.mul_le_mul_left 5 hdose
    rw [show 5 * (2 * alfaTorre p k) = 10 * alfaTorre p k by
      rw [← Nat.mul_assoc]] at h
    exact h
  have hkey : 5 * (p + 1) < 10 * p := by
    have := hp.1
    omega
  have hmul : 5 * ((p + 1) * p ^ (k - 1)) < 10 * (p * p ^ (k - 1)) := by
    rw [← Nat.mul_assoc 5 (p + 1) (p ^ (k - 1)),
      ← Nat.mul_assoc 10 p (p ^ (k - 1))]
    exact Nat.mul_lt_mul_of_pos_right hkey hP
  have hpk : p * p ^ (k - 1) = p ^ k := (pow_escalon p k hk).symm
  have hfin0 : 2 * Nat.lcm 5 (alfaTorre p k) < 10 * (p * p ^ (k - 1)) := by
    omega
  have hfin : 2 * Nat.lcm 5 (alfaTorre p k) < 2 * (5 * p ^ k) := by
    rw [← hpk]
    omega
  omega

/-- **El cierre de la familia `5 p^k`.**  Rango y cota juntos para la parte
ramificada; aqui la cota vale desde `p = 3`, sin exigir margen extra. -/
theorem cierre_cinco_por_torre (p k : Nat) (hp : Primo p) (h2 : p ≠ 2) (h5 : p ≠ 5)
    (hk : 1 ≤ k) :
    EsRango (5 * p ^ k) (Nat.lcm 5 (alfaTorre p k)) ∧
      Nat.lcm 5 (alfaTorre p k) < 5 * p ^ k :=
  ⟨esRango_cinco_por_torre p k hp h5 hk, lcm_cinco_menor p k hp h2 h5 hk⟩

/-! ## 6. Las excepciones certificadas -/

/-- `alpha_3 = 2`: el rango de `3` es la mitad exacta del vecino `4`.  Es la
mitad de la rama escindida de H98 sin ningun margen. -/
theorem rango_tres : rango 3 = 2 := by
  rcases rango_dvd_mitad 3 1 primo_tres (by decide) (by decide) with h | h
  · have hle : rango 3 ≤ 1 := Nat.le_of_dvd (by decide) h
    have hge := rango_dos_le 3 primo_tres
    omega
  · exact Nat.le_antisymm (Nat.le_of_dvd (by decide) h) (rango_dos_le 3 primo_tres)

/-- **`alpha_6 = 6`.**  El `lcm 3 2` del compuesto `6 = 2 * 3` iguala al
modulo: la cota estricta **tambien** falla fuera de las familias de `5`, y
ninguna clasificacion que solo exceptue potencias de `5` es correcta. -/
theorem lcm_tres_frontera : Nat.lcm 3 (alfaTorre 3 1) = 6 := by
  rw [alfaTorre_uno, rango_tres]
  decide

/-- **`alpha_10 = 15 > 10`.**  El compuesto `2 * 5` es la excepcion mas grande
de la base: `lcm 3 5 = 15`, y el modulo solo tiene `10`. -/
theorem lcm_dos_cinco : Nat.lcm 3 (alfaTorre 5 1) = 15 := by
  rw [alfaTorre_uno, rango_cinco]
  decide

/-- `15 > 10`: la excepcion, en la forma que rompe la cota de H77. -/
theorem lcm_dos_cinco_supera : 10 < Nat.lcm 3 (alfaTorre 5 1) := by
  rw [lcm_dos_cinco]
  decide

end PrimosConcretosH104
