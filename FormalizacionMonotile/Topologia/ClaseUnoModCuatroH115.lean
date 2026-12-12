import FormalizacionMonotile.Topologia.EscindidosTresModCuatroH114

/-!
  H115: la clase `p = 1 (mod 4)` NO decide el signo.

  H114 fijo el signo en una clase infinita: todo primo escindido con
  `p = 3 (mod 4)` tiene `c = +1`, periodo `2a` y ninguna antipoda. La
  generalizacion que se cae sola es esta:

  > en la rama escindida el signo siempre es `+1`.

  Es falsa, y este modulo publica los dos testigos que la rompen: `29` y `41`
  son primos, los dos `= 1 (mod 4)`, los dos escindidos (`5` es cuadrado
  modulo los dos), y sin embargo

      c = +1  (mod 29)      c = -1  (mod 41).

  ## 1. Por que esto es un resultado y no una curiosidad

  La hipotesis `p % 4 = 3` de H114 no es decorativa: es el unico ingrediente
  que convierte la obstruccion 2-adica `4 | p - 1` en contradiccion. Con
  `p = 1 (mod 4)` esa obstruccion no existe, y el signo NO es funcion de la
  clase de congruencia: `29` da `+1` con `a = 7` y `41` da `-1` con `a = 10`.
  Lo que decide el signo en esta clase queda **declarado y no adjudicado**:
  haria falta el criterio de Euler para `5` y reciprocidad cuadratica, que no
  estan en el arbol y no se postulan aqui.

  ## 2. Lo que se prueba

  * `primo_*`, `rango_*`, `esRango_*`, `escindido_*` de `29` y `41`;
  * `signo_mas_veintinueve`: `29 | F_13 - 1 = 232`;
  * `signo_menos_cuarenta_y_uno`: `41 | F_19 + 1 = 4182`;
  * `periodo_*`: periodo `2a` en `29` y `4a` con antipoda en `41`;
  * `no_toda_clase_uno_mod_cuatro`: la generalizacion falsa de H114, negada
    con el testigo `41`.

  Axiomas: `[propext, Quot.sound]`, sin `Classical.choice` ni `grind`.
-/

set_option maxHeartbeats 1000000

namespace ClaseUnoModCuatroH115

open LeyTresSumandosAntiprismaH66
open LevantamientoBinomialH86
open BaseImparRamificacionH87
open FrobeniusPhiH97
open CierreCompuestoH100
open OrdenExactoOrbitaH110
open SimetriaCentralH111
open AnatomiaColisionesH76
open CotaAlphaIncondicionalH98
open PrimosConcretosH104

/-! ## 1. El testigo `+1`: `p = 29`, `a = 7` -/

/-- `29` es primo. -/
theorem primo_veintinueve : Primo 29 :=
  primo_de_decide 29 (by decide) (by decide) (by decide)

/-- El rango de `29` en el sentido de este arbol: `29 | F_(2n) <-> 7 | n`. -/
theorem rango_veintinueve : rango 29 = 7 := by decide

/-- `EsRango 29 7`. -/
theorem esRango_veintinueve : EsRango 29 7 := by
  have h := esRangoPrimo 29 primo_veintinueve
  rwa [rango_veintinueve] at h

/-- `29` es escindido: `5` es cuadrado modulo `29` (`5^14 = 29 * 210465712 + 1`). -/
theorem escindido_veintinueve : 29 ∣ 5 ^ 14 - 1 := by decide

/-- **`29` es `1 (mod 4)`.**  El primo mas pequeno de la clase que H114 no
cubre, y del signo `+1`. -/
theorem veintinueve_uno_mod_cuatro : 29 % 4 = 1 := by decide

/-- **`p = 29`: `c = +1`.**  `F_13 = 233 = 29 * 8 + 1`. -/
theorem signo_mas_veintinueve : (29 : Int) ∣ fib (2 * 7 - 1) - 1 := by decide

/-- **El periodo de `29` es `2a = 14`.**  Los retornos de `phi` son los
multiplos de `14`, no de `28`: con `c = +1` no hay simetria central. -/
theorem periodo_veintinueve (k : Nat) :
    CongZPhi 29 (pot k phi) uno ↔ 2 * 7 ∣ k :=
  retornos_dos_a 29 7 k (by decide) esRango_veintinueve (by decide)
    signo_mas_veintinueve

/-- **`29` no tiene antipoda.**  La orbita de `(1,0)` no pasa por su opuesta
modulo `29`, igual que en la clase de H114. -/
theorem sin_antipoda_veintinueve :
    ¬ ∃ k, 1 ≤ k ∧ CongZPhi 29 (pot k phi) neguno :=
  uno_sin_antipoda 29 7 (by decide) esRango_veintinueve (by decide)
    signo_mas_veintinueve

/-! ## 2. El testigo `-1`: `p = 41`, `a = 10` -/

/-- `41` es primo. -/
theorem primo_cuarenta_y_uno : Primo 41 :=
  primo_de_decide 41 (by decide) (by decide) (by decide)

/-- El rango de `41` en el sentido de este arbol: `41 | F_(2n) <-> 10 | n`. -/
theorem rango_cuarenta_y_uno : rango 41 = 10 := by decide

/-- `EsRango 41 10`. -/
theorem esRango_cuarenta_y_uno : EsRango 41 10 := by
  have h := esRangoPrimo 41 primo_cuarenta_y_uno
  rwa [rango_cuarenta_y_uno] at h

/-- `41` es escindido: `5` es cuadrado modulo `41` (`5^20 = 41 * 233331322 + 1`). -/
theorem escindido_cuarenta_y_uno : 41 ∣ 5 ^ 20 - 1 := by decide

/-- **`41` es `1 (mod 4)`**, la misma clase que `29`. -/
theorem cuarenta_y_uno_uno_mod_cuatro : 41 % 4 = 1 := by decide

/-- **`p = 41`: `c = -1`.**  `F_19 = 4181 = 41 * 102 - 1`.  Es el escalar que
H114 prohibe en `p = 3 (mod 4)` y que aqui aparece sin obstruccion. -/
theorem signo_menos_cuarenta_y_uno : (41 : Int) ∣ fib (2 * 10 - 1) + 1 := by decide

/-- **El periodo de `41` es `4a = 40`, con antipoda en `2a = 20`.**  El signo
`-1` es simetria central, igual que en los inertes de H112. -/
theorem periodo_cuarenta_y_uno (k : Nat) :
    CongZPhi 41 (pot k phi) uno ↔ 4 * 10 ∣ k :=
  retornos_cuatro_a_signo 41 10 k (by decide) esRango_cuarenta_y_uno (by decide)
    signo_menos_cuarenta_y_uno

/-- **`41` tiene antipoda en el tiempo `2a = 20`.** -/
theorem antipoda_cuarenta_y_uno : CongZPhi 41 (pot (2 * 10) phi) neguno :=
  neguno_pot_dos_a 41 10 esRango_cuarenta_y_uno (by decide)
    signo_menos_cuarenta_y_uno

/-! ## 3. El falsador: la generalizacion de H114 es falsa -/

/-- **La clase `1 (mod 4)` no decide el signo.**  No es cierto que en todo
primo escindido con `p = 1 (mod 4)` el escalar sea `+1`: `41` lo desmiente,
con `a = 10` y `41 | F_19 + 1`.  Es la razon exacta por la que H114 lleva
`p % 4 = 3` como hipotesis y no como adorno. -/
theorem no_toda_clase_uno_mod_cuatro :
    ¬ (∀ (p a : Nat), Primo p → p % 4 = 1 → 1 ≤ a → EsRango p a →
        (p : Int) ∣ fib (2 * a - 1) - 1) := by
  intro htodo
  have hmenos := htodo 41 10 primo_cuarenta_y_uno cuarenta_y_uno_uno_mod_cuatro
    (by decide) esRango_cuarenta_y_uno
  have hmas := signo_menos_cuarenta_y_uno
  have hd := Int.dvd_sub hmas hmenos
  have hdos : (41 : Int) ∣ (2 : Int) := by
    rwa [show fib (2 * 10 - 1) + 1 - (fib (2 * 10 - 1) - 1) = 2 from by omega] at hd
  omega

/-- **Los dos signos conviven en la misma clase.**  `29` y `41` son primos,
los dos `= 1 (mod 4)`, los dos escindidos, y sus escalares son `+1` y `-1`.
El signo no es funcion de la clase de congruencia modulo `4`. -/
theorem dos_signos_en_la_misma_clase :
    29 % 4 = 1 ∧ 41 % 4 = 1 ∧
      29 ∣ 5 ^ 14 - 1 ∧ 41 ∣ 5 ^ 20 - 1 ∧
      (29 : Int) ∣ fib (2 * 7 - 1) - 1 ∧
      (41 : Int) ∣ fib (2 * 10 - 1) + 1 :=
  ⟨veintinueve_uno_mod_cuatro, cuarenta_y_uno_uno_mod_cuatro,
    escindido_veintinueve, escindido_cuarenta_y_uno,
    signo_mas_veintinueve, signo_menos_cuarenta_y_uno⟩

/-! ## 4. Cierre -/

/-- **Cierre H115.**  Los dos testigos de la clase `1 (mod 4)` con signos
opuestos, sus periodos (`2a` y `4a`), la antipoda de `41` y la negacion de la
generalizacion falsa de H114. -/
theorem cierre_h115 :
    29 % 4 = 1 ∧ 41 % 4 = 1 ∧
      (29 : Int) ∣ fib (2 * 7 - 1) - 1 ∧
      (41 : Int) ∣ fib (2 * 10 - 1) + 1 ∧
      (∀ k, CongZPhi 29 (pot k phi) uno ↔ 2 * 7 ∣ k) ∧
      (∀ k, CongZPhi 41 (pot k phi) uno ↔ 4 * 10 ∣ k) ∧
      CongZPhi 41 (pot (2 * 10) phi) neguno ∧
      (¬ (∀ (p a : Nat), Primo p → p % 4 = 1 → 1 ≤ a → EsRango p a →
          (p : Int) ∣ fib (2 * a - 1) - 1)) :=
  ⟨veintinueve_uno_mod_cuatro, cuarenta_y_uno_uno_mod_cuatro,
    signo_mas_veintinueve, signo_menos_cuarenta_y_uno,
    periodo_veintinueve, periodo_cuarenta_y_uno,
    antipoda_cuarenta_y_uno, no_toda_clase_uno_mod_cuatro⟩

end ClaseUnoModCuatroH115
