import FormalizacionMonotile.Topologia.ComposicionSignoH113

/-!
  H114: los primos escindidos con `p = 3 (mod 4)` no tienen antipoda.

  H112 dejo el signo local en `{+1, -1}` sin decir cual; H111 mostro que el
  signo `-1` es exactamente la simetria central (la orbita de `(1,0)` pasa por
  `-(1,0)`).  Este modulo fija el signo **por congruencia del primo**, en una
  clase infinita y sin calcular `F_(2a-1)` a mano.

  ## 1. La obstruccion 2-adica

  Sea `p = 2m+1` primo **escindido**, es decir `p | 5^m - 1` (la rama de H97 en
  la que `5` es cuadrado modulo `p`).  Entonces `phi^(2m) = 1 (mod p)`, o sea
  que `2m = p - 1` es un retorno.

  Si el escalar fuera `-1`, H110 diria que los retornos son exactamente los
  multiplos de `4a`; como `p-1` es un retorno, `4a | 2m` y por tanto `4 | p-1`.
  Pero `p = 2m+1 = 3 (mod 4)` obliga a `m` impar, y un `m` impar nunca cumple
  `4 | 2m` (`no_cuatro_dvd_doble`).  Contradiccion.

  Queda `p | F_(2a-1) - 1`: en todo primo escindido `3 (mod 4)` el signo es
  `+1`, el periodo es exactamente `2a` y no hay antipoda.

  ## 2. Por que la clase `11, 19 (mod 20)` no se escribe como tal

  Por reciprocidad cuadratica `(5/p) = (p/5)`, luego los escindidos son
  `p = +-1 (mod 5)`; junto con `p = 3 (mod 4)` eso es `p = 11, 19 (mod 20)`.
  H97 ya reduce la rama a la tabla `p | 5^m - 1` / `p | 5^m + 1`
  (`cinco_mitad`), pero el criterio de Euler **no** se formaliza aqui: la
  reciprocidad cuadratica no esta en el arbol y no se postula.  Por eso el
  teorema toma `p | 5^m - 1` como hipotesis y la clase se certifica con dos
  testigos explicitos, `11` y `19`.

  ## 3. Lo que se prueba

  * `no_cuatro_dvd_doble`, `impar_de_tres_mod_cuatro`: la aritmetica 2-adica;
  * `pot_escindido_uno`: escindido implica `phi^(p-1) = 1 (mod p)`;
  * `signo_uno_escindido`: el teorema principal (`c = +1`);
  * `escindido_orden_dos_a`, `escindido_sin_antipoda`: los dos corolarios;
  * `testigo_once` (`p = 11`) y `testigo_diecinueve` (`p = 19`).

  Axiomas: `[propext, Quot.sound]`, sin `Classical.choice` ni `grind`.
-/

set_option maxHeartbeats 1000000

namespace EscindidosTresModCuatroH114

open LevantamientoBinomialH86
open BaseImparRamificacionH87
open FrobeniusPhiH97
open CierreCompuestoH100
open OrdenExactoOrbitaH110
open SimetriaCentralH111
open AnatomiaColisionesH76
open CotaAlphaIncondicionalH98
open PrimosConcretosH104
open LeyTresSumandosAntiprismaH66

/-! ## 1. La aritmetica 2-adica de `p = 3 (mod 4)` -/

/-- **Un `m` impar nunca divide a `2m` por `4`.**  `4 | 2m` da `2m = 4t`, es
decir `m = 2t` despues de cancelar el `2`. -/
theorem no_cuatro_dvd_doble (m : Nat) (hm : ¬ 2 ∣ m) : ¬ 4 ∣ 2 * m := by
  rintro ⟨t, ht⟩
  have h2 : 2 * m = 2 * (2 * t) := by omega
  have hm2 : m = 2 * t := Nat.mul_left_cancel (by decide : 0 < 2) h2
  exact hm ⟨t, hm2⟩

/-- **`p = 2m+1` es `3 (mod 4)` solo si `m` es impar.**  Si `m = 2s` entonces
`p = 4s+1`, que deja resto `1`; aqui solo se usa esta direccion. -/
theorem impar_de_tres_mod_cuatro (p m : Nat) (hodd : p = 2 * m + 1)
    (h4 : p % 4 = 3) : ¬ 2 ∣ m := by
  rintro ⟨s, hs⟩
  have hp : p = 1 + 4 * s := by omega
  have hmod : (1 + 4 * s) % 4 = 1 := by
    rw [Nat.add_mul_mod_self_left]
  rw [hp] at h4
  omega

/-- `p = 2m+1` primo implica `p >= 3`: `m = 0` daria `p = 1`.  Es la hipotesis
`3 <= m` que piden los teoremas de orden de H110. -/
theorem tres_le_de_hodd (p m : Nat) (hp : Primo p) (hodd : p = 2 * m + 1) :
    3 ≤ p := by
  have h1 := hp.1
  omega

/-! ## 2. La rama escindida: `p - 1` es un retorno -/

/-- **Escindido implica `phi^(p-1) = 1 (mod p)`.**  Es la rama izquierda de
`frobenius_ramas` (H97) elegida por la hipotesis `p | 5^m - 1`, sin pasar por
la disyuncion: se compone `frobenius_dos_phi` con `cong_rama_escindida`,
se cancela el `2` y se multiplica por el inverso `-1 + phi`. -/
theorem pot_escindido_uno (p m : Nat) (hp : Primo p) (_h5 : p ≠ 5)
    (hodd : p = 2 * m + 1) (h : p ∣ 5 ^ m - 1) :
    CongZPhi p (pot (2 * m) phi) uno := by
  have hbase := frobenius_dos_phi p m hp hodd
  have h2 : CongZPhi (2 * m + 1) (esc 2 (pot (2 * m + 1) phi)) (esc 2 phi) := by
    have hh := cong_trans p _ _ _ hbase (cong_rama_escindida p m h)
    rwa [hodd] at hh
  have hcancel := cong_dos_cancel m h2
  have hlhs : pot (2 * m + 1) phi ⊠ (⟨-1, 1⟩ : ZPhi) = pot (2 * m) phi := by
    rw [pot_succ (2 * m), por_assoc, phi_por_inv, por_uno]
  have hstep := cong_por p (pot (2 * m + 1) phi) phi (⟨-1, 1⟩ : ZPhi) ⟨-1, 1⟩
    (by rwa [hodd]) (FrobeniusZPhiH96.cong_refl p _)
  rw [hlhs, phi_por_inv] at hstep
  exact hstep

/-! ## 3. El teorema principal: el signo es `+1` -/

/-- **Escindido y `3 (mod 4)`: el escalar es `+1`.**  Si fuera `-1`, `p-1`
seria un retorno no multiplo de `2a`, luego multiplo de `4a` (H110), y entonces
`4` dividiria a `p-1 = 2m` con `m` impar. -/
theorem signo_uno_escindido (p m a : Nat) (hp : Primo p) (h5 : p ≠ 5)
    (hodd : p = 2 * m + 1) (h4 : p % 4 = 3) (hsplit : p ∣ 5 ^ m - 1)
    (hr : EsRango p a) (ha : 1 ≤ a) :
    (p : Int) ∣ fib (2 * a - 1) - 1 := by
  by_cases hc : (p : Int) ∣ fib (2 * a - 1) - 1
  · exact hc
  · exfalso
    have hp3 := tres_le_de_hodd p m hp hodd
    have hret := pot_escindido_uno p m hp h5 hodd hsplit
    have hdiv : 4 * a ∣ 2 * m :=
      (retornos_cuatro_a p a (2 * m) hp3 hr ha hc).1 hret
    have h4dvd : 4 ∣ 2 * m := Nat.dvd_trans ⟨a, rfl⟩ hdiv
    exact no_cuatro_dvd_doble m (impar_de_tres_mod_cuatro p m hodd h4) h4dvd

/-! ## 4. Los dos corolarios: periodo `2a` y ausencia de antipoda -/

/-- **El periodo es exactamente `2a`.**  Los retornos de `phi` son los multiplos
de `2a`, no de `4a`: la mitad de H110 queda cerrada en esta clase de primos. -/
theorem escindido_orden_dos_a (p m a k : Nat) (hp : Primo p) (h5 : p ≠ 5)
    (hodd : p = 2 * m + 1) (h4 : p % 4 = 3) (hsplit : p ∣ 5 ^ m - 1)
    (hr : EsRango p a) (ha : 1 ≤ a) :
    CongZPhi p (pot k phi) uno ↔ 2 * a ∣ k :=
  retornos_dos_a p a k (tres_le_de_hodd p m hp hodd) hr ha
    (signo_uno_escindido p m a hp h5 hodd h4 hsplit hr ha)

/-- **No hay antipoda.**  Ninguna potencia de `phi` es `-1` modulo `p`, es decir
que la orbita de `(1,0)` no pasa por su opuesta.  Es `uno_sin_antipoda` (H111)
alimentado por el signo `+1`. -/
theorem escindido_sin_antipoda (p m a : Nat) (hp : Primo p) (h5 : p ≠ 5)
    (hodd : p = 2 * m + 1) (h4 : p % 4 = 3) (hsplit : p ∣ 5 ^ m - 1)
    (hr : EsRango p a) (ha : 1 ≤ a) :
    ¬ ∃ k, 1 ≤ k ∧ CongZPhi p (pot k phi) neguno :=
  uno_sin_antipoda p a (tres_le_de_hodd p m hp hodd) hr ha
    (signo_uno_escindido p m a hp h5 hodd h4 hsplit hr ha)

/-! ## 5. Los dos testigos de la clase `11, 19 (mod 20)` -/

/-- `11` es primo (tabla de divisores vacia hasta `10` y `121` productos nulos
modulo `11`). -/
theorem primo_once : Primo 11 :=
  primo_de_decide 11 (by decide) (by decide) (by decide)

/-- El rango de `11` es `5`: el orden de `phi` es `10` y `rango = ord / gcd(ord,4)`. -/
theorem rango_once : rango 11 = 5 := by decide

/-- `EsRango 11 5`. -/
theorem esRango_once : EsRango 11 5 := by
  have h := esRangoPrimo 11 primo_once
  rwa [rango_once] at h

/-- `11` es escindido: `5` es cuadrado modulo `11` (`5^5 = 3125 = 11 * 284 + 1`). -/
theorem escindido_once : 11 ∣ 5 ^ 5 - 1 := by decide

/-- **`p = 11`: `c = +1`.**  `11 = 2 * 5 + 1 = 3 (mod 4)` y escindido, luego
`11 | F_9 - 1 = 33`. -/
theorem testigo_once : (11 : Int) ∣ fib (2 * 5 - 1) - 1 :=
  signo_uno_escindido 11 5 5 primo_once (by decide) (by decide) (by decide)
    escindido_once esRango_once (by decide)

/-- `19` es primo (tabla de `361` productos nulos modulo `19`). -/
theorem primo_diecinueve : Primo 19 :=
  primo_de_decide 19 (by decide) (by decide) (by decide)

/-- El rango de `19` es `9`: orden `18`, y `18 / gcd(18,4) = 9`. -/
theorem rango_diecinueve : rango 19 = 9 := by decide

/-- `EsRango 19 9`. -/
theorem esRango_diecinueve : EsRango 19 9 := by
  have h := esRangoPrimo 19 primo_diecinueve
  rwa [rango_diecinueve] at h

/-- `19` es escindido: `5^9 = 1953125 = 19 * 102796 + 1`. -/
theorem escindido_diecinueve : 19 ∣ 5 ^ 9 - 1 := by decide

/-- **`p = 19`: `c = +1`.**  `19 = 2 * 9 + 1 = 3 (mod 4)` y escindido, luego
`19 | F_17 - 1 = 1596`. -/
theorem testigo_diecinueve : (19 : Int) ∣ fib (2 * 9 - 1) - 1 :=
  signo_uno_escindido 19 9 9 primo_diecinueve (by decide) (by decide) (by decide)
    escindido_diecinueve esRango_diecinueve (by decide)

/-! ## 6. Cierre -/

/-- **Cierre H114.**  La obstruccion `4 | 2m` con `m` impar, el retorno `p-1`
de los escindidos, el signo `+1` con periodo `2a` y sin antipoda, y los dos
testigos `11` y `19` de la clase `11, 19 (mod 20)`. -/
theorem cierre_h114 :
    (∀ m, ¬ 2 ∣ m → ¬ 4 ∣ 2 * m) ∧
      (∀ p m, p = 2 * m + 1 → p % 4 = 3 → ¬ 2 ∣ m) ∧
      (∀ p m a, Primo p → p ≠ 5 → p = 2 * m + 1 → p % 4 = 3 →
        p ∣ 5 ^ m - 1 → EsRango p a → 1 ≤ a →
        (p : Int) ∣ fib (2 * a - 1) - 1) ∧
      (11 : Int) ∣ fib (2 * 5 - 1) - 1 ∧
      (19 : Int) ∣ fib (2 * 9 - 1) - 1 :=
  ⟨no_cuatro_dvd_doble, fun p m h1 h2 => impar_de_tres_mod_cuatro p m h1 h2,
    fun p m a hp h5 hodd h4 hsplit hr ha =>
      signo_uno_escindido p m a hp h5 hodd h4 hsplit hr ha,
    testigo_once, testigo_diecinueve⟩

end EscindidosTresModCuatroH114
