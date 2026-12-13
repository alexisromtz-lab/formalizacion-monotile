import FormalizacionMonotile.Topologia.ExistenciaPisanoH119
import FormalizacionMonotile.Topologia.FactorizacionGeneralH102

/-!
  H120: el cierre **incondicional**.  La dicotomia de Pisano, el criterio de la
  parte 2-adica y el criterio sin tercer caso, sin pedir `EsRango` como dato.

  ## Lo que ya estaba y lo que faltaba

  `H118` dejo los tres enunciados con `EsRango m a` como hipotesis, y `H119`
  volvio incondicional el **periodo** (`existe_periodo_pisano`, con cota
  `pi <= m*m`).  El lado del **rango** no estaba pendiente: `H102` ya lo tiene
  (`FactorizacionGeneralH102.rango_de_todo_m`, para todo `m >= 1`, con testigo
  constructivo).  Lo unico que aqui se hace es **usarlo**, y ese uso es la parte
  delicada.

  ## La trampa: `omega` sobre una implicacion

  `rango_de_todo_m` devuelve la mitad inferior como una implicacion,
  `2 <= m -> 2 <= a`.  Si se le pide a `omega` que saque `1 <= a` de ahi, `omega`
  resuelve el caso por contradiccion y arrastra `Classical.choice`: `lake build`
  no lo ve, solo `#print axioms`.  Por eso aqui las implicaciones se aplican a
  mano (`Nat.lt_of_le_of_ne` para `2 <= m`, `Nat.le_trans` para `1 <= a`), y el
  caso `m = 1` se paga con el testigo explicito `esRango_uno` en vez de pedirle
  la cota a `H102` (que para `m = 1` no da ninguna).

  ## Lo que queda probado

  Para todo `m >= 3` existe un rango `a >= 1` y un periodo `pi <= m*m` con

    `pi = 2a` o `pi = 4a`,
    `4 | pi  <=>  m no divide a F_(2a-1) - 1`,
    `m divide a F_(2a-1) - 1 o a F_(2a-1) + 1  =>  (4 | pi <=> m divide a F_(2a-1) + 1)`.

  Axiomas: `[propext, Quot.sound]`, sin `Classical.choice`, sin `sorry`.

  ## La frontera

  Esto **no** es el teorema de Wall.  Wall dice `pi in {alfa, 2alfa, 4alfa}` con
  `alfa` el rango de aparicion clasico (`m | F_k <=> alfa | k`), y aqui el
  parametro es el `a` de `EsRango`, que solo controla los indices **pares**.
  Pasar de `a` a `alfa` es el contenido de `H121`: ceros de Fibonacci por la
  formula de adicion y Cassini, `a = alfa / gcd(alfa, 2)`, y de ahi Wall.
-/

set_option maxHeartbeats 1000000

namespace RangoIncondicionalH120

open LeyTresSumandosAntiprismaH66
open CierreCompuestoH100
open CriterioUniversalH117
open PisanoOrdenH118
open ExistenciaPisanoH119
open FactorizacionGeneralH102

/-! ## 1. El rango, sin hipotesis -/

/-- **El rango de `1`.**  La unica opcion: `1` divide a todo. -/
theorem esRango_uno : EsRango 1 1 :=
  fun n => ⟨fun _ => Nat.one_dvd n, fun _ => Int.one_dvd _⟩

/-- **Existe rango positivo para todo `m >= 1`.**  Es `rango_de_todo_m` (H102)
con la cota inferior extraida **sin** `omega` sobre la implicacion: el caso
`m = 1` va por el testigo explicito y el resto por `Nat.lt_of_le_of_ne`. -/
theorem rango_incondicional (m : Nat) (hm : 1 ≤ m) :
    ∃ a, EsRango m a ∧ 1 ≤ a := by
  by_cases h1 : m = 1
  · exact ⟨1, h1.symm ▸ esRango_uno, Nat.le_refl 1⟩
  · obtain ⟨a, ha, h2, _⟩ := rango_de_todo_m m hm
    have hm2 : 2 ≤ m := Nat.lt_of_le_of_ne hm (Ne.symm h1)
    exact ⟨a, ha, Nat.le_trans (by decide : 1 ≤ 2) (h2 hm2)⟩

/-! ## 2. Los tres enunciados de H117/H118, sin `EsRango` -/

/-- **La dicotomia de Pisano, incondicional.**  Para todo `m >= 3` el periodo
existe, esta por debajo de `m*m`, y es `2a` o `4a` para el rango `a` de `m`. -/
theorem dicotomia_incondicional (m : Nat) (hm : 3 ≤ m) :
    ∃ a pi, EsRango m a ∧ 1 ≤ a ∧ EsPeriodo m pi ∧ pi ≤ m * m ∧
      (pi = 2 * a ∨ pi = 4 * a) := by
  have hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 3) hm
  obtain ⟨a, ha, ha1⟩ := rango_incondicional m hm1
  obtain ⟨pi, hpi, hpile⟩ := existe_periodo_pisano m hm1
  exact ⟨a, pi, ha, ha1, hpi, hpile, pisano_dicotomia m a pi hm ha ha1 hpi⟩

/-- **La parte 2-adica del periodo, incondicional.**  `4 | pi` es exactamente
que el escalar no sea `+1`, con el `a` del rango de `m`. -/
theorem cuatro_dvd_incondicional (m : Nat) (hm : 3 ≤ m) :
    ∃ a pi, EsRango m a ∧ 1 ≤ a ∧ EsPeriodo m pi ∧ pi ≤ m * m ∧
      (4 ∣ pi ↔ ¬ (m : Int) ∣ fib (2 * a - 1) - 1) := by
  have hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 3) hm
  obtain ⟨a, ha, ha1⟩ := rango_incondicional m hm1
  obtain ⟨pi, hpi, hpile⟩ := existe_periodo_pisano m hm1
  exact ⟨a, pi, ha, ha1, hpi, hpile, pisano_cuatro_dvd_iff m a pi hm ha ha1 hpi⟩

/-- **El criterio sin tercer caso, incondicional.**  Si el escalar no cae en el
tercer caso de `H111` —`m | c - 1` o `m | c + 1`—, entonces `c = -1` es
equivalente a `4 | pi`.  Ese "si" es la unica hipotesis que queda, y no habla de
`m = 2` ni del idempotente no trivial. -/
theorem criterio_incondicional (m : Nat) (hm : 3 ≤ m) :
    ∃ a pi, EsRango m a ∧ 1 ≤ a ∧ EsPeriodo m pi ∧ pi ≤ m * m ∧
      (((m : Int) ∣ fib (2 * a - 1) - 1 ∨ (m : Int) ∣ fib (2 * a - 1) + 1) →
        (4 ∣ pi ↔ (m : Int) ∣ fib (2 * a - 1) + 1)) := by
  have hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 3) hm
  obtain ⟨a, ha, ha1⟩ := rango_incondicional m hm1
  obtain ⟨pi, hpi, hpile⟩ := existe_periodo_pisano m hm1
  refine ⟨a, pi, ha, ha1, hpi, hpile, fun hno => ?_⟩
  exact criterio_sin_tercer_caso m a pi hm ha ha1 (periodo_es_orden m pi hpi) hno

/-! ## 3. Cierre -/

/-- **Cierre H120.**  Los tres enunciados de `H117`/`H118` son incondicionales
para `m >= 3`: existe el rango `a >= 1`, existe el periodo con cota, y la
dicotomia, la parte 2-adica y el criterio sin tercer caso valen con ese `a`. -/
theorem cierre_h120 :
    (∀ m : Nat, 1 ≤ m → ∃ a, EsRango m a ∧ 1 ≤ a) ∧
    (∀ m : Nat, 3 ≤ m → ∃ a pi, EsRango m a ∧ 1 ≤ a ∧ EsPeriodo m pi ∧
      pi ≤ m * m ∧ (pi = 2 * a ∨ pi = 4 * a)) ∧
    (∀ m : Nat, 3 ≤ m → ∃ a pi, EsRango m a ∧ 1 ≤ a ∧ EsPeriodo m pi ∧
      pi ≤ m * m ∧ (4 ∣ pi ↔ ¬ (m : Int) ∣ fib (2 * a - 1) - 1)) ∧
    (∀ m : Nat, 3 ≤ m → ∃ a pi, EsRango m a ∧ 1 ≤ a ∧ EsPeriodo m pi ∧
      pi ≤ m * m ∧
        (((m : Int) ∣ fib (2 * a - 1) - 1 ∨ (m : Int) ∣ fib (2 * a - 1) + 1) →
          (4 ∣ pi ↔ (m : Int) ∣ fib (2 * a - 1) + 1))) :=
  ⟨rango_incondicional, dicotomia_incondicional, cuatro_dvd_incondicional,
    criterio_incondicional⟩

end RangoIncondicionalH120
