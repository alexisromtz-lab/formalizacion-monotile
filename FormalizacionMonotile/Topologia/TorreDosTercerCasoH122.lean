import FormalizacionMonotile.Topologia.PotenciasDosH106
import FormalizacionMonotile.Topologia.PisanoOrdenH118
import FormalizacionMonotile.Topologia.ColapsoProyectivoH108
import FormalizacionMonotile.Topologia.TorrePotenciasPrimoH99

/-!
  H122: el escalar exacto de la torre de `2` y el tercer caso en todo nivel.

  `H117` dejo dicho, y es cierto, que `4 | o` no decide el signo: lo unico que
  mide es `c != +1`.  El testigo minimo era `m = 8` (`a = 3`, `c = 5`,
  `o = 12`), y `H113` explico de donde nace el tercer caso: de la torre de `2`
  o del desacuerdo entre bloques por `CRT`.  Faltaba la **ley** de la torre:
  `c_8 = 5`, `c_16 = 9`, `c_32 = 17`... y no se sabia si era una coincidencia
  de los tres primeros niveles.

  Aqui se identifica el escalar de `2^k` en forma cerrada:

      `c_(2^k) = F_(2 alfa - 1) = 2^(k-1) + 1   (mod 2^k)`,   `k >= 3`,

  con `alfa = alfaTorre 2 k = 3 * 2^(k-3)` (H106).  En consecuencia **todo**
  `2^k` con `k >= 3` es tercer caso, con una familia infinita de escalares
  explicitos: `c = 2^(k-1)+1` es una involucion no trivial modulo `2^k`
  (`c^2 = 1`, `c != +-1`), y el criterio `4 | o <-> c = -1` no puede
  mejorarse a `c = -1` ni restringiendose a modulos potencia de primo.

  ## 1. El cuadrado de Fibonacci

  El unico ingrediente nuevo de algebra es la identidad exacta

      `F_(4a-1) = F_(2a-1)^2 + F_(2a)^2`,

  que sale de `phi^(4a) = (phi^(2a))^2` leido en coordenadas (`pot_doble`,
  `pot_coords`): la parte racional de `(u + v phi)^2` es `u^2 + v^2`.

  ## 2. La elevacion, sin congruencias

  Con `a_n = 3 * 2^n` y `c_n = F_(2 a_n - 1)`, la identidad anterior da

      `c_(n+1) = c_n^2 + F_(2 a_n)^2`   (igualdad exacta en `Int`),

  porque `a_(n+1) = 2 a_n`.  Como `2^(n+3) | F_(2 a_n)` (`dvd_fib_par` con
  `esRango_dos_exacto`), el termino cuadratico es invisible modulo `2^(n+4)`:

      `c_n = 2^(n+2) + 1 + 2^(n+3) t`,  `F = 2^(n+3) s`

      ==> `c_(n+1) = 2^(n+3) + 1 + 2^(n+4) * ( ... )`.

  La cuenta es un polinomio de grado 2 en `t, s`; el termino `2^(2n+4)` que
  sobra es divisible por `2^(n+4)`.  No hace falta ninguna ley de congruencia
  nueva ni el orden: solo la base `c_0 = F_5 = 5` y esta elevacion.

  ## 3. El tercer caso, en todo nivel

  Con `c = 2^(k-1) + 1 (mod 2^k)`, si `2^k | c - 1` entonces `2^k | 2^(k-1)`,
  imposible porque `0 < 2^(k-1) < 2^k` (`Int.le_of_dvd`).  Si `2^k | c + 1`,
  entonces `2^k | 2^(k-1) + 2`, tambien imposible porque
  `2^(k-1) + 2 < 2^k` para `k >= 3`.  Salen las dos negaciones sin decidir
  ningun primo ni ningun orden concreto.

  ## 4. La involucion

  `(2^(k-1)+1)^2 = 2^(2k-2) + 2^k + 1 = 1 (mod 2^k)`: el escalar de la torre
  tiene orden exactamente `2` en `(Z/2^k)^*`.  Ese es el dato que `H123`
  necesita para decidir cuando un multiplo `2^k * n` hereda el tercer caso:
  al elevar a `t = a / alfa_(2^k)`, la contribucion del bloque `2^k` vale `1`
  si `t` es par y `c != 1` si `t` es impar.

  Axiomas: `[propext, Quot.sound]`, sin `Classical.choice`, sin `sorry`, sin
  `native_decide`.  Solo aritmetica entera exacta y `decide` sobre `ZPhi`.
-/

set_option maxHeartbeats 1000000

namespace TorreDosTercerCasoH122

open LeyTresSumandosAntiprismaH66
open LevantamientoBinomialH86
open PotenciasDosH106
open PisanoOrdenH118
open ColapsoProyectivoH108
open TorrePotenciasPrimoH99

/-! ## 1. El cuadrado de Fibonacci -/

/-- **`F_(4a-1) = F_(2a-1)^2 + F_(2a)^2`.**  Es la parte racional de
`phi^(4a) = (phi^(2a))^2` en coordenadas, sin induccion nueva sobre
Fibonacci. -/
theorem fib_cuad (a : Nat) (ha : 1 ≤ a) :
    fib (4 * a - 1) = fib (2 * a - 1) * fib (2 * a - 1) +
      fib (2 * a) * fib (2 * a) := by
  have h1 := pot_coords (2 * a) (by omega)
  have h2 := pot_coords (4 * a) (by omega)
  have hsq : pot (4 * a) phi = cuad (pot (2 * a) phi) := by
    rw [show 4 * a = 2 * (2 * a) from by omega, pot_doble]
  rw [h2, h1] at hsq
  have hre := congrArg ZPhi.re hsq
  simpa [cuad, por] using hre

/-! ## 2. La elevacion de un nivel al siguiente -/

/-- **La base.**  `alfa(8) = 3` y `c_8 = F_5 = 5 = 2^2 + 1`. -/
theorem escalar_torre_base :
    (2 ^ (0 + 3) : Int) ∣ fib (2 * (3 * 2 ^ 0) - 1) - ((2 : Int) ^ (0 + 2) + 1) := by
  decide

/-- **La identidad escalar.**  Con `m = 2^n`, `A = 4m`, `B = 8m`,

    `(A+1+Bt)^2 + (Bs)^2 - (B+1) = 16m (m + 4m t + t + 4m t^2 + 4m s^2)`.

  El termino `A^2 = 16m^2` se come el `-B`, y el factor `16m = 2B` sale de
  `2(A+1)Bt` y de `B^2`.  Se prueba por expansion y `omega`, con las cuatro
  reagrupaciones de numerales que `ac_rfl` por si solo no ve. -/
theorem identidad_escalar (m t s : Int) :
    (m * 4 + 1 + m * 8 * t) * (m * 4 + 1 + m * 8 * t) +
      (m * 8 * s) * (m * 8 * s) - (m * 8 + 1) =
    m * 16 * (m + 4 * m * t + t + 4 * m * t * t + 4 * m * s * s) := by
  have key1 : (2 : Int) * (m * (t * 8)) = m * (t * 16) := by
    rw [show (16 : Int) = 8 * 2 from by decide]
    ac_rfl
  have key2 : (2 : Int) * (m * (m * (t * 32))) = m * (m * (t * 64)) := by
    rw [show (64 : Int) = 32 * 2 from by decide]
    ac_rfl
  have h44 : (4 : Int) * 4 = 16 := by decide
  have h416 : (4 : Int) * 16 = 64 := by decide
  have h88 : (8 : Int) * 8 = 64 := by decide
  have h48 : (4 : Int) * 8 = 32 := by decide
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.mul_one, Int.one_mul, Int.add_assoc, Int.add_comm, Int.add_left_comm]
  rw [h44, h416, h88, h48]
  omega

/-- **El paso aritmetico.**  Si `c = 2^(n+2) + 1 (mod 2^(n+3))` y
`2^(n+3) | F`, entonces `c^2 + F^2 = 2^(n+3) + 1 (mod 2^(n+4))`.  Es la
cuenta del enunciado: el testigo de la divisibilidad es explicito. -/
theorem escalar_paso (n : Nat) (c F : Int)
    (hc : (2 ^ (n + 3) : Int) ∣ c - ((2 : Int) ^ (n + 2) + 1))
    (hF : (2 ^ (n + 3) : Int) ∣ F) :
    (2 ^ (n + 4) : Int) ∣ c * c + F * F - ((2 : Int) ^ (n + 3) + 1) := by
  obtain ⟨t, ht⟩ := hc
  obtain ⟨s, hs⟩ := hF
  have hc' : c = ((2 : Int) ^ (n + 2) + 1) + (2 : Int) ^ (n + 3) * t := by omega
  rw [hc', hs]
  have e2 : (2 : Int) ^ (n + 2) = (2 : Int) ^ n * 4 := by
    rw [Int.pow_add, show (2 : Int) ^ 2 = 4 from by decide]
  have e3 : (2 : Int) ^ (n + 3) = (2 : Int) ^ n * 8 := by
    rw [Int.pow_add, show (2 : Int) ^ 3 = 8 from by decide]
  have e4 : (2 : Int) ^ (n + 4) = (2 : Int) ^ n * 16 := by
    rw [Int.pow_add, show (2 : Int) ^ 4 = 16 from by decide]
  rw [e2, e3, e4]
  exact ⟨(2 : Int) ^ n + 4 * (2 : Int) ^ n * t + t +
    4 * (2 : Int) ^ n * t * t + 4 * (2 : Int) ^ n * s * s,
    identidad_escalar ((2 : Int) ^ n) t s⟩

/-- **La torre, en la forma `n`.**  Para todo `n`,
`2^(n+3) | F_(2 * 3 * 2^n - 1) - (2^(n+2) + 1)`.  Induccion: el caso
`n = 0` es `decide` y el paso es `fib_cuad` + `escalar_paso`, con
`2^(n+3) | F_(2 a_n)` de `esRango_dos_exacto`. -/
theorem escalar_torre_aux : ∀ n : Nat,
    (2 ^ (n + 3) : Int) ∣
      fib (2 * (3 * 2 ^ n) - 1) - ((2 : Int) ^ (n + 2) + 1) := by
  intro n
  induction n with
  | zero => exact escalar_torre_base
  | succ n ih =>
      have hpn : 2 ^ (n + 1) = 2 * 2 ^ n := by
        rw [Nat.pow_add, show (2 : Nat) ^ 1 = 2 from by decide, Nat.mul_comm]
      have harg : 2 * (3 * 2 ^ (n + 1)) - 1 = 4 * (3 * 2 ^ n) - 1 := by
        rw [hpn]
        omega
      have hsq := fib_cuad (3 * 2 ^ n)
        (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
      have hF : (2 ^ (n + 3) : Int) ∣ fib (2 * (3 * 2 ^ n)) := by
        have hr := esRango_dos_exacto (n + 3) (by omega)
        rw [show (n + 3) - 3 = n from by omega] at hr
        exact dvd_fib_par (2 ^ (n + 3)) (3 * 2 ^ n) hr
      have hstep := escalar_paso n (fib (2 * (3 * 2 ^ n) - 1))
        (fib (2 * (3 * 2 ^ n))) ih hF
      rw [show (n + 1) + 3 = n + 4 from by omega,
        show (n + 1) + 2 = n + 3 from by omega, harg, hsq]
      exact hstep

/-! ## 3. El escalar de `2^k` en forma cerrada -/

/-- **El escalar de la torre de `2`.**  Para todo `k >= 3`,

    `F_(2 alfa(2^k) - 1) = 2^(k-1) + 1  (mod 2^k)`.

  Es la ley que `H113` dejaba abierta: el tercer caso de la torre no es un
  accidente de `8`, `16` y `32`, es el escalar `2^(k-1)+1` en todo nivel. -/
theorem escalar_torre_dos (k : Nat) (hk : 3 ≤ k) :
    (2 ^ k : Int) ∣ fib (2 * alfaTorre 2 k - 1) - ((2 : Int) ^ (k - 1) + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  have h := escalar_torre_aux n
  rw [alfaTorre_dos (n + 3) (by omega), show n + 3 - 3 = n from by omega,
    show n + 3 - 1 = n + 2 from by omega]
  exact h

/-- **`c = 2^(k-1)+1` no es `+1` ni `-1`.**  La primera negacion pide
`2^k | 2^(k-1)`, la segunda `2^k | 2^(k-1) + 2`; en los dos casos el multiplo
es positivo y menor que `2^k`, y `Int.le_of_dvd` lo proscribe. -/
theorem tercer_aux (n : Nat) :
    ¬ (2 ^ (n + 3) : Int) ∣ fib (2 * (3 * 2 ^ n) - 1) - 1 ∧
    ¬ (2 ^ (n + 3) : Int) ∣ fib (2 * (3 * 2 ^ n) - 1) + 1 := by
  obtain ⟨t, ht⟩ := escalar_torre_aux n
  have hc : fib (2 * (3 * 2 ^ n) - 1) =
      ((2 : Int) ^ (n + 2) + 1) + (2 : Int) ^ (n + 3) * t := by omega
  have hm : (0 : Int) < (2 : Int) ^ n := Int.pow_pos (by decide)
  have e2 : (2 : Int) ^ (n + 2) = (2 : Int) ^ n * 4 := by
    rw [Int.pow_add, show (2 : Int) ^ 2 = 4 from by decide]
  have e3 : (2 : Int) ^ (n + 3) = (2 : Int) ^ n * 8 := by
    rw [Int.pow_add, show (2 : Int) ^ 3 = 8 from by decide]
  constructor
  · intro h1
    obtain ⟨u, hu⟩ := h1
    have hd : (2 : Int) ^ (n + 3) ∣ (2 : Int) ^ (n + 2) := by
      have he : (fib (2 * (3 * 2 ^ n) - 1) - 1) -
          (fib (2 * (3 * 2 ^ n) - 1) - ((2 : Int) ^ (n + 2) + 1)) =
            (2 : Int) ^ (n + 2) := by omega
      rw [← he]
      exact Int.dvd_sub ⟨u, hu⟩ ⟨t, ht⟩
    rw [e2, e3] at hd
    have hle := Int.le_of_dvd (by omega : (0 : Int) < (2 : Int) ^ n * 4) hd
    omega
  · intro h1
    obtain ⟨u, hu⟩ := h1
    have hd : (2 : Int) ^ (n + 3) ∣ (2 : Int) ^ (n + 2) + 2 := by
      have he : (fib (2 * (3 * 2 ^ n) - 1) + 1) -
          (fib (2 * (3 * 2 ^ n) - 1) - ((2 : Int) ^ (n + 2) + 1)) =
            (2 : Int) ^ (n + 2) + 2 := by omega
      rw [← he]
      exact Int.dvd_sub ⟨u, hu⟩ ⟨t, ht⟩
    rw [e2, e3] at hd
    have hle := Int.le_of_dvd (by omega : (0 : Int) < (2 : Int) ^ n * 4 + 2) hd
    omega

/-- **Todo `2^k`, con `k >= 3`, es tercer caso.**  El escalar de la torre no
es `+-1` en ningun nivel: `4 | o` y `c != -1` a la vez, para todo `k`. -/
theorem tercer_caso_torre_dos (k : Nat) (hk : 3 ≤ k) :
    ¬ (2 ^ k : Int) ∣ fib (2 * alfaTorre 2 k - 1) - 1 ∧
    ¬ (2 ^ k : Int) ∣ fib (2 * alfaTorre 2 k - 1) + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  have h := tercer_aux n
  rw [alfaTorre_dos (n + 3) (by omega), show n + 3 - 3 = n from by omega]
  exact h

/-! ## 4. La involucion y la lectura en el orden -/

/-- **El escalar de la torre es una involucion no trivial.**
`(2^(k-1)+1)^2 = 1 (mod 2^k)`: el orden del escalar en `(Z/2^k)^*` es
exactamente `2`.  Es el dato que decide, en `H123`, si un multiplo
`2^k * n` hereda el tercer caso. -/
theorem involucion_escalar_torre_dos (k : Nat) (hk : 3 ≤ k) :
    (2 ^ k : Int) ∣ ((2 : Int) ^ (k - 1) + 1) * ((2 : Int) ^ (k - 1) + 1) - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  have e2 : (2 : Int) ^ (n + 2) = (2 : Int) ^ n * 4 := by
    rw [Int.pow_add, show (2 : Int) ^ 2 = 4 from by decide]
  have e3 : (2 : Int) ^ (n + 3) = (2 : Int) ^ n * 8 := by
    rw [Int.pow_add, show (2 : Int) ^ 3 = 8 from by decide]
  rw [show n + 3 - 1 = n + 2 from by omega, e2, e3]
  have h44 : (4 : Int) * 4 = 16 := by decide
  have key : (2 : Int) * ((2 : Int) ^ n * ((2 : Int) ^ n * 8)) =
      (2 : Int) ^ n * ((2 : Int) ^ n * 16) := by
    rw [show (16 : Int) = 8 * 2 from by decide]
    ac_rfl
  refine ⟨(2 : Int) ^ n * 2 + 1, ?_⟩
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.mul_one, Int.one_mul, Int.add_assoc, Int.add_comm, Int.add_left_comm]
  rw [h44]
  omega

/-- **El criterio `4 | o <-> c = -1` falla en toda la torre.**  El orden de
`phi` modulo `2^k` es `ordTorre 2 k = 3 * 2^(k-1)`, que es divisible por `4`
desde `k >= 3` (H106), y el escalar no es `-1`: el criterio de `H116` no se
puede reforzar a `c = -1` ni en potencias de primo. -/
theorem criterio_falla_torre_dos (k : Nat) (hk : 3 ≤ k) :
    4 ∣ ordTorre 2 k ∧ ¬ (2 ^ k : Int) ∣ fib (2 * alfaTorre 2 k - 1) + 1 :=
  ⟨by rw [ordTorre_dos k (by omega)]; exact cuatro_dvd_dos_pot k hk,
    (tercer_caso_torre_dos k hk).2⟩

/-! ## 5. Instancias en el kernel -/

/-- `c_8 = 5`, `c_16 = 9`, `c_32 = 17`: los tres primeros escalares de la
torre, calculados con la formula y comprobados por `decide`. -/
theorem instancias_escalar :
    ((2 ^ 3 : Int) ∣ fib 5 - 5) ∧
    ((2 ^ 4 : Int) ∣ fib 11 - 9) ∧
    ((2 ^ 5 : Int) ∣ fib 23 - 17) := by
  decide

/-! ## 6. Cierre -/

/-- **Cierre H122.**  El cuadrado de Fibonacci, el escalar exacto de la torre,
el tercer caso en todo `k >= 3`, la involucion del escalar, la refutacion del
criterio reforzado y las tres instancias concretas. -/
theorem cierre_h122 :
    (∀ a : Nat, 1 ≤ a → fib (4 * a - 1) =
      fib (2 * a - 1) * fib (2 * a - 1) + fib (2 * a) * fib (2 * a)) ∧
    (∀ k : Nat, 3 ≤ k →
      (2 ^ k : Int) ∣ fib (2 * alfaTorre 2 k - 1) - ((2 : Int) ^ (k - 1) + 1)) ∧
    (∀ k : Nat, 3 ≤ k →
      ¬ (2 ^ k : Int) ∣ fib (2 * alfaTorre 2 k - 1) - 1 ∧
      ¬ (2 ^ k : Int) ∣ fib (2 * alfaTorre 2 k - 1) + 1) ∧
    (∀ k : Nat, 3 ≤ k →
      (2 ^ k : Int) ∣ ((2 : Int) ^ (k - 1) + 1) * ((2 : Int) ^ (k - 1) + 1) - 1) ∧
    (∀ k : Nat, 3 ≤ k →
      4 ∣ ordTorre 2 k ∧ ¬ (2 ^ k : Int) ∣ fib (2 * alfaTorre 2 k - 1) + 1) ∧
    ((2 ^ 3 : Int) ∣ fib 5 - 5) ∧
    ((2 ^ 4 : Int) ∣ fib 11 - 9) ∧
    ((2 ^ 5 : Int) ∣ fib 23 - 17) :=
  ⟨fib_cuad, escalar_torre_dos, tercer_caso_torre_dos,
    involucion_escalar_torre_dos, criterio_falla_torre_dos,
    instancias_escalar.1, instancias_escalar.2.1, instancias_escalar.2.2⟩

end TorreDosTercerCasoH122
