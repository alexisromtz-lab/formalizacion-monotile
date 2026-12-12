import FormalizacionMonotile.Topologia.ClaseUnoModCuatroH115

/-!
  H116: el signo en los primos escindidos es un solo bit, `4 | ord(phi)`.

  H114 fijo el signo en la clase `p = 3 (mod 4)` y H115 mostro que la clase
  `p = 1 (mod 4)` no lo fija: `29` da `+1` y `41` da `-1`.  H115 dejo el
  criterio **declarado y no adjudicado**, con la conjetura de que haria falta
  el criterio de Euler para `5` y reciprocidad cuadratica, que no estan en el
  arbol.

  No hace falta ninguna de las dos.  El bit lo decide el orden de `phi`.

  ## 1. El enunciado

  Para `p` primo con `3 <= p` y `EsRango p a`:

      p | F_(2a-1) + 1   <=>   4 | ord_p(phi).

  Es una equivalencia, no una condicion necesaria, y no menciona la clase de
  `p` modulo `4`, ni la escision, ni el valor de `F_(2a-1)`.

  ## 2. Por que es exacto

  `ord` es el primer `k >= 1` con `phi^k = 1` (`ordPhi_spec`).  Por H110 los
  retornos son los multiplos de `2a` si el escalar es `+1` y los de `4a` si no
  lo es, asi que

      ord = 2a   (escalar +1)     o     ord = 4a   (escalar -1).

  El `a` del arbol no es libre: `rango p = ord / gcd(ord, 4)`.  Luego

  * si `4 | ord`, el `gcd` vale `4`, `a = ord/4` y `ord = 4a`: el escalar es
    `-1`, y no por un calculo sino porque `phi^(ord/2)` tiene orden `2` y el
    unico elemento de orden `2` que `p` primo deja en el anillo es `-1`
    (la factorizacion `(c-1)(c+1)` se reparte con Euclides, `H112`);
  * si `4` no divide a `ord`, el `gcd` vale `1` o `2`; el caso `1` daria
    `ord = 2a` con `a` impar, que H110 descarta, y el caso `2` da `ord = 2a`,
    es decir el escalar `+1`.

  ## 3. Lo que se cae de aqui

  Toda la clase de H114 sale de un teorema aritmetico de cuatro lineas: en un
  escindido `ord | p - 1` y, con `p = 3 (mod 4)`, `p - 1 ≡ 2 (mod 4)` fuerza
  `4` no divide a `ord`, luego el signo es `+1`.  La "obstruccion 2-adica"
  nunca fue una obstruccion: era `v2(ord) <= 1`.  Y la clase `1 (mod 4)` deja
  los dos signos porque `p - 1` ahi si es multiplo de `4`, con lo que `ord`
  puede o no serlo: `29` tiene `ord = 14` y `41` tiene `ord = 40`.

  El testigo nuevo, `61`, rompe la ultima regla de bolsillo que quedaba: es
  `1 (mod 4)`, escindido, con `a = (p-1)/4 = 15` —el mismo `a` relativo que
  `29`— y sin embargo su escalar es `-1`, porque `ord = 60` y `60` si es
  multiplo de `4`.

  ## 4. Frontera

  El criterio es de primos.  En `m = 2` falla (`ord = 3`, escalar `+1`), y en
  el compuesto `15` falla por el tercer caso de H111 (`ord = 40`, pero el
  escalar es `11`, raiz de `1` distinta de `+-1`).  Los dos quedan como
  falsadores explicitos.  No se toca la escision: `p | 5^m - 1` sigue entrando
  como hipotesis donde hace falta.

  Axiomas: `[propext, Quot.sound]`, sin `Classical.choice` ni `grind`.
-/

set_option maxHeartbeats 1000000

namespace CriterioEscisionH116

open LeyTresSumandosAntiprismaH66
open LevantamientoBinomialH86
open BaseImparRamificacionH87
open FrobeniusPhiH97
open CierreCompuestoH100
open PuenteOrdenImparH89
open ColapsoProyectivoH108
open CassiniOrbitasH109
open OrdenExactoOrbitaH110
open SimetriaCentralH111
open SignoLocalH112
open AnatomiaColisionesH76
open CotaAlphaIncondicionalH98
open PrimosConcretosH104
open PotenciasCincoH105
open EscindidosTresModCuatroH114
open ClaseUnoModCuatroH115

/-! ## 1. El `a` de `EsRango` es el `rango` de H98 -/

/-- **El rango es unico.**  Si `EsRango p a` y `EsRango p b`, las dos
equivalencias evaluadas en `b` y en `a` dan `a | b` y `b | a`.  Es lo que
permite escribir `a = rango p`, y con ello `a = ord / gcd(ord, 4)`. -/
theorem esRango_unico (p a b : Nat) (ha : EsRango p a) (hb : EsRango p b) :
    a = b := by
  have hab : a ∣ b := (ha b).1 ((hb b).2 (Nat.dvd_refl b))
  have hba : b ∣ a := (hb a).1 ((ha a).2 (Nat.dvd_refl a))
  exact Nat.dvd_antisymm hab hba

/-- **`EsRango p a` obliga a `a = rango p`.**  El `rango` de H98 es el orden
construido dividido por `gcd(ord, 4)`; aqui se ve que no hay otro. -/
theorem rango_de_esRango (p a : Nat) (hp : Primo p) (h : EsRango p a) :
    a = rango p :=
  esRango_unico p a (rango p) h (esRangoPrimo p hp)

/-- El `a` de un primo es positivo: es `rango p`, y `rango_dos_le` da `2 <= a`. -/
theorem uno_le_de_esRango (p a : Nat) (hp : Primo p) (h : EsRango p a) : 1 ≤ a := by
  have hpos := rango_pos p hp
  have hra := rango_de_esRango p a hp h
  omega

/-! ## 2. El orden leido en `a` -/

/-- **Si `4 | ord`, entonces `ord = 4a`.**  `a` es `ord / gcd(ord, 4)` y el
`gcd` vale `4`, asi que `a` es exactamente la cuarta parte del orden. -/
theorem orden_de_cuatro_a (p a : Nat) (hp : Primo p) (hr : EsRango p a)
    (h4 : 4 ∣ ordPhi p) : ordPhi p = 4 * a := by
  have hra := rango_de_esRango p a hp hr
  rw [hra]
  show ordPhi p = 4 * (ordPhi p / Nat.gcd (ordPhi p) 4)
  rw [Nat.gcd_eq_right h4, Nat.mul_comm]
  exact (Nat.div_mul_cancel h4).symm

/-! ## 3. El criterio -/

/-- **`c = -1` si y solo si `4` divide al orden de `phi`.**  Para `p` primo con
`3 <= p` y `EsRango p a`:

    p | F_(2a-1) + 1   <=>   4 | ord_p(phi).

  Direccion `=>`: con `c = -1` los retornos son los multiplos de `4a` (H111) y
  `ord` es un retorno, luego `4 | 4a | ord`.
  Direccion `<=`: `ord = 4a`, `phi^(2a) = phi^(ord/2)` no es `1` (minimalidad
  del orden) pero su cuadrado si, y `p` primo deja `c = -1` por Euclides. -/
theorem signo_menos_iff_cuatro_dvd_orden (p a : Nat) (hp : Primo p) (h3 : 3 ≤ p)
    (hr : EsRango p a) :
    ((p : Int) ∣ fib (2 * a - 1) + 1) ↔ 4 ∣ ordPhi p := by
  have hspec := ordPhi_spec p hp
  have hcong := orden_cong p phi (ordPhi p) hspec
  have hmin := orden_minimo p phi (ordPhi p) hspec
  have ha := uno_le_de_esRango p a hp hr
  constructor
  · intro hplus
    have hdiv := (retornos_cuatro_a_signo p a (ordPhi p) h3 hr ha hplus).1 hcong
    exact Nat.dvd_trans ⟨a, rfl⟩ hdiv
  · intro h4
    have hda := orden_de_cuatro_a p a hp hr h4
    have hnot : ¬ (p : Int) ∣ fib (2 * a - 1) - 1 := by
      intro hmenos
      have hc : CongZPhi p (pot (2 * a) phi) uno :=
        cong_trans p _ _ _ (pot_par_escalar p a hr ha)
          ((cong_esc_uno p (fib (2 * a - 1))).2 hmenos)
      have hdvd := hmin (2 * a) (by omega) hc
      have hle := Nat.le_of_dvd (by omega : 0 < 2 * a) hdvd
      omega
    have hinv := escalar_involucion p a hr ha
    have hfac : fib (2 * a - 1) * fib (2 * a - 1) - 1 =
        (fib (2 * a - 1) - 1) * (fib (2 * a - 1) + 1) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
    have hprod : (p : Int) ∣ (fib (2 * a - 1) - 1) * (fib (2 * a - 1) + 1) := by
      rw [← hfac]
      exact hinv
    rcases primo_dvd_mul_int p hp hprod with hA | hB
    · exact absurd hA hnot
    · exact hB

/-- **La otra cara del criterio.**  Para `p` primo con `3 <= p`, el escalar es
`+1` exactamente cuando `4` no divide al orden.  Es la misma equivalencia
negada, mas la dicotomia local de H112 para descartar el tercer caso de H111
en un primo impar. -/
theorem signo_mas_iff_cuatro_no_dvd_orden (p a : Nat) (hp : Primo p) (h3 : 3 ≤ p)
    (hr : EsRango p a) :
    ((p : Int) ∣ fib (2 * a - 1) - 1) ↔ ¬ 4 ∣ ordPhi p := by
  have ha := uno_le_de_esRango p a hp hr
  have hp2 : p ≠ 2 := by omega
  have hdic : ((p : Int) ∣ fib (2 * a - 1) - 1) ∨
      ((p : Int) ∣ fib (2 * a - 1) + 1) := by
    have h := signo_potencia_impar p 1 a hp hp2 (by decide) (by simpa using hr) ha
    simpa using h
  have hiff := signo_menos_iff_cuatro_dvd_orden p a hp h3 hr
  constructor
  · intro hmenos h4
    have hplus := hiff.2 h4
    have h2 : (p : Int) ∣ 2 := by
      have hd := Int.dvd_sub hplus hmenos
      rwa [show fib (2 * a - 1) + 1 - (fib (2 * a - 1) - 1) = 2 from by omega] at hd
    exact primo_no_dvd_dos p hp hp2 h2
  · intro h4
    rcases hdic with hmenos | hplus
    · exact hmenos
    · exact absurd (hiff.1 hplus) h4

/-! ## 4. H114 como caso particular: `p = 3 (mod 4)` -/

/-- **En `p = 3 (mod 4)` el orden no es multiplo de `4`.**  Si `phi^(2m) = 1`,
minimalidad da `ord | 2m`, y `p = 2m+1 = 3 (mod 4)` obliga a `m` impar, con lo
que `2m` no es multiplo de `4`.  Es `no_cuatro_dvd_doble` de H114, ahora leido
en el orden y no en la clase del escalar. -/
theorem cuatro_no_dvd_orden_de_tres_mod_cuatro (p m : Nat) (hp : Primo p)
    (hodd : p = 2 * m + 1) (h4 : p % 4 = 3)
    (hret : CongZPhi p (pot (2 * m) phi) uno) : ¬ 4 ∣ ordPhi p := by
  intro hdvd
  have hspec := ordPhi_spec p hp
  have hmin := orden_minimo p phi (ordPhi p) hspec
  have hdvd2 : ordPhi p ∣ 2 * m := hmin (2 * m) (by omega) hret
  have h4dvd : 4 ∣ 2 * m := Nat.dvd_trans hdvd hdvd2
  exact no_cuatro_dvd_doble m (impar_de_tres_mod_cuatro p m hodd h4) h4dvd

/-- **H114, rederivado del criterio.**  En un primo escindido con
`p = 3 (mod 4)` el escalar es `+1`, sin la hipotesis de simetria central de
H111 y sin el rodeo por `retornos_cuatro_a_signo`: `p - 1 = 2m` no es multiplo
de `4`, luego `4` no divide al orden, luego el signo es `+1`. -/
theorem signo_uno_de_tres_mod_cuatro (p m a : Nat) (hp : Primo p) (h5 : p ≠ 5)
    (hodd : p = 2 * m + 1) (h4 : p % 4 = 3) (hsplit : p ∣ 5 ^ m - 1)
    (hr : EsRango p a) :
    (p : Int) ∣ fib (2 * a - 1) - 1 :=
  (signo_mas_iff_cuatro_no_dvd_orden p a hp (tres_le_de_hodd p m hp hodd) hr).2
    (cuatro_no_dvd_orden_de_tres_mod_cuatro p m hp hodd h4
      (pot_escindido_uno p m hp h5 hodd hsplit))

/-! ## 5. Las consecuencias 2-adicas, ahora corolarios -/

/-- **Con `c = -1` el orden duplica `a` y divide a `p - 1`.**  Es el enunciado
que se usaba como "obstruccion 2-adica": en un escindido, `c = -1` obliga a
`4a | p - 1`.  Ya no es una hipotesis, sale de que `p - 1 = 2m` es un retorno y
los retornos con signo `-1` son los multiplos de `4a`. -/
theorem negativo_cuatro_a_dvd (p m a : Nat) (hp : Primo p) (h5 : p ≠ 5)
    (hodd : p = 2 * m + 1) (hsplit : p ∣ 5 ^ m - 1) (hr : EsRango p a)
    (hc : (p : Int) ∣ fib (2 * a - 1) + 1) : 4 * a ∣ p - 1 := by
  have hdiv := (retornos_cuatro_a_signo p a (2 * m) (tres_le_de_hodd p m hp hodd)
    hr (uno_le_de_esRango p a hp hr) hc).1
    (pot_escindido_uno p m hp h5 hodd hsplit)
  rw [show p - 1 = 2 * m by omega]
  exact hdiv

/-- **La contrapositiva util.**  Si `4a` no divide a `p - 1`, el escalar de un
primo escindido es `+1`.  Cubre de golpe la clase de H114 (donde `4a` nunca
divide a `p - 1`) y los escindidos con `p = 1 (mod 4)` en los que el orden no
alcanza a ser multiplo de `4`. -/
theorem mas_uno_de_no_cuatro_a (p m a : Nat) (hp : Primo p) (h5 : p ≠ 5)
    (hodd : p = 2 * m + 1) (hsplit : p ∣ 5 ^ m - 1) (hr : EsRango p a)
    (hnd : ¬ 4 * a ∣ p - 1) :
    (p : Int) ∣ fib (2 * a - 1) - 1 := by
  have h3 : 3 ≤ p := tres_le_de_hodd p m hp hodd
  by_cases hc : (p : Int) ∣ fib (2 * a - 1) + 1
  · exact absurd (negativo_cuatro_a_dvd p m a hp h5 hodd hsplit hr hc) hnd
  · have ha := uno_le_de_esRango p a hp hr
    have hp2 : p ≠ 2 := by omega
    have hdic : ((p : Int) ∣ fib (2 * a - 1) - 1) ∨
        ((p : Int) ∣ fib (2 * a - 1) + 1) := by
      have h := signo_potencia_impar p 1 a hp hp2 (by decide) (by simpa using hr) ha
      simpa using h
    rcases hdic with hmenos | hplus
    · exact hmenos
    · exact absurd hplus hc

/-! ## 6. Los tres testigos: `29`, `41` y el nuevo `61` -/

/-- El orden de `phi` modulo `29` es `14 = 2a`: no es multiplo de `4`. -/
theorem orden_veintinueve : ordPhi 29 = 14 := by decide

/-- Y por eso `29` esta en el lado `+1` del criterio. -/
theorem no_cuatro_orden_veintinueve : ¬ 4 ∣ ordPhi 29 := by decide

/-- El orden de `phi` modulo `41` es `40 = 4a`: si es multiplo de `4`. -/
theorem orden_cuarenta_y_uno : ordPhi 41 = 40 := by decide

/-- Y por eso `41` esta en el lado `-1`. -/
theorem cuatro_orden_cuarenta_y_uno : 4 ∣ ordPhi 41 := by decide

/-- `61` es primo. -/
theorem primo_sesenta_y_uno : Primo 61 :=
  primo_de_decide 61 (by decide) (by decide) (by decide)

/-- El rango de `61` es `15 = (p-1)/4`: el mayor `a` que admite un escindido. -/
theorem rango_sesenta_y_uno : rango 61 = 15 := by decide

/-- `EsRango 61 15`. -/
theorem esRango_sesenta_y_uno : EsRango 61 15 := by
  have h := esRangoPrimo 61 primo_sesenta_y_uno
  rwa [rango_sesenta_y_uno] at h

/-- `61` es escindido: `5` es cuadrado modulo `61` (`61 % 5 = 1`). -/
theorem escindido_sesenta_y_uno : 61 ∣ 5 ^ 30 - 1 := by decide

/-- `61` es `1 (mod 4)`, la misma clase que `29` y `41`. -/
theorem sesenta_y_uno_uno_mod_cuatro : 61 % 4 = 1 := by decide

/-- El orden de `phi` modulo `61` es `60`: multiplo de `4`. -/
theorem orden_sesenta_y_uno : ordPhi 61 = 60 := by decide

/-- **`p = 61`: `c = -1`.**  `F_29 = 514229 = 61 * 8430 - 1`.  Es un tercer
testigo de la clase `1 (mod 4)` y del signo `-1`, con `a = (p-1)/4` igual que
`29`: ni la clase ni el tamaño relativo de `a` deciden, el orden si. -/
theorem signo_menos_sesenta_y_uno : (61 : Int) ∣ fib (2 * 15 - 1) + 1 := by decide

/-- El criterio aplicado al testigo nuevo, por el lado `<=`. -/
theorem testigo_sesenta_y_uno :
    (61 : Int) ∣ fib (2 * 15 - 1) + 1 ∧ 4 ∣ ordPhi 61 :=
  ⟨signo_menos_sesenta_y_uno, by decide⟩

/-- Los tres testigos en una linea: mismo anillo, dos valores del bit. -/
theorem tres_ordenes :
    ordPhi 29 = 14 ∧ ordPhi 41 = 40 ∧ ordPhi 61 = 60 :=
  ⟨orden_veintinueve, orden_cuarenta_y_uno, orden_sesenta_y_uno⟩

/-! ## 7. Los dos falsadores de la version general -/

/-- **`m = 2` queda fuera del criterio.**  `ord = 3` (no multiplo de `4`) y sin
embargo `2 | F_5 + 1 = 6`: en el anillo modulo `2` la paridad de H110 se rompe,
igual que en `dos_no_basta`. -/
theorem dos_fuera_del_criterio :
    (2 : Int) ∣ fib (2 * 3 - 1) + 1 ∧ ¬ 4 ∣ ordPhi 2 := by
  refine ⟨by decide, by decide⟩

/-- **Y la version compuesta tambien falla.**  `15` tiene `ord = 40`, multiplo
de `4`, pero su escalar es `11`, no `-1`: es el tercer caso de H111, que H112
desterro a los compuestos.  El criterio es de primos y no de modulos. -/
theorem quince_fuera_del_criterio :
    4 ∣ ordPhi 15 ∧ ¬ (15 : Int) ∣ fib (2 * 10 - 1) + 1 :=
  ⟨by decide, by decide⟩

/-! ## 8. Cierre -/

/-- **Cierre H116.**  La unicidad del rango, el criterio `c = -1 <-> 4 | ord`,
su cara `+1`, la rederivacion de H114 por la via 2-adica del orden, las dos
consecuencias sobre `p - 1`, los tres testigos (`29`, `41`, `61`) y los dos
falsadores (`2` y `15`). -/
theorem cierre_h116 :
    (∀ p a b : Nat, EsRango p a → EsRango p b → a = b) ∧
      (∀ p a : Nat, Primo p → 3 ≤ p → EsRango p a →
        (((p : Int) ∣ fib (2 * a - 1) + 1) ↔ 4 ∣ ordPhi p)) ∧
      (∀ p a : Nat, Primo p → 3 ≤ p → EsRango p a →
        (((p : Int) ∣ fib (2 * a - 1) - 1) ↔ ¬ 4 ∣ ordPhi p)) ∧
      (∀ p m a : Nat, Primo p → p ≠ 5 → p = 2 * m + 1 → p % 4 = 3 →
        p ∣ 5 ^ m - 1 → EsRango p a → (p : Int) ∣ fib (2 * a - 1) - 1) ∧
      (∀ p m a : Nat, Primo p → p ≠ 5 → p = 2 * m + 1 → p ∣ 5 ^ m - 1 →
        EsRango p a → (p : Int) ∣ fib (2 * a - 1) + 1 → 4 * a ∣ p - 1) ∧
      (∀ p m a : Nat, Primo p → p ≠ 5 → p = 2 * m + 1 → p ∣ 5 ^ m - 1 →
        EsRango p a → ¬ 4 * a ∣ p - 1 → (p : Int) ∣ fib (2 * a - 1) - 1) ∧
      (ordPhi 29 = 14 ∧ ordPhi 41 = 40 ∧ ordPhi 61 = 60) ∧
      ((2 : Int) ∣ fib (2 * 3 - 1) + 1 ∧ ¬ 4 ∣ ordPhi 2) ∧
      (4 ∣ ordPhi 15 ∧ ¬ (15 : Int) ∣ fib (2 * 10 - 1) + 1) :=
  ⟨fun p a b => esRango_unico p a b,
    fun p a => signo_menos_iff_cuatro_dvd_orden p a,
    fun p a => signo_mas_iff_cuatro_no_dvd_orden p a,
    fun p m a => signo_uno_de_tres_mod_cuatro p m a,
    fun p m a => negativo_cuatro_a_dvd p m a,
    fun p m a => mas_uno_de_no_cuatro_a p m a,
    tres_ordenes, dos_fuera_del_criterio, quince_fuera_del_criterio⟩

end CriterioEscisionH116
