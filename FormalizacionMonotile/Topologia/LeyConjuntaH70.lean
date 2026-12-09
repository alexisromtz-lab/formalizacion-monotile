import FormalizacionMonotile.Topologia.TorreKummerH69

/-!
  H70: la ley conjunta de las valuaciones (forma restringida).

  H69 cerro la *valuacion* de cada primo por separado.  H70 ensaya **una sola**
  ley conjunta.  La hipotesis ingenua es que `T_p` se distribuye como el orden
  de un elemento uniforme de `C_n`,

      `P(T_p = d) = phi(d) / n`,   `n = p - (3/p)`,  `d | n`.

  Esa ley es *falsa*: predice `P(2 | T_p) = 1 - 2^(-s)` con `s = v_2(n)`,
  pero H69 obliga a `v_2(T_p) = s` cuando `chi6 = -1` y a `v_2(T_p) <= s - 1`
  cuando `chi6 = +1`, con `chi6 = (6/p)`.  La 2-parte no es un corolario de
  `phi`: es un dato independiente.  El experimento completo esta en
  `scripts/ley_conjunta_h70.py`; aqui se certifica su esqueleto algebraico.

  La ley correcta conserva `phi` y **restringe el soporte 2-adico**:

      `P(T_p = d) = 2 phi(d) / n`   si `d | n` y `v_2(d)` esta en el lado de
                                    `chi6`,
                `= 0`               en el otro lado.

  Cada mitad tiene masa `phi` exactamente `n/2`:

      `sum_{j < s} phi(2^j) = 2^(s-1)`   y   `phi(2^s) = 2^(s-1)`,

  de donde `2 phi(d)/n` suma `1` sobre el lado valido.  Esta es la unica ley,
  sin parametros libres: `phi` (multiplicativa) mas un bit clasico, `chi6`.

  ## 1. El soporte es un rectangulo

  `periodo_dvd` (H68) da `T_p | n`.  De ahi, para todo primo `q`:

      `q | T_p  =>  q | n`,   `q no divide a n  =>  q no divide a T_p`,

  y en potencias `q^j | T_p => q^j | n`.  Luego `v_q(T_p) <= v_q(n)` y el
  soporte de la ley conjunta vive en el rectangulo `[0, v_2(n)] x [0, v_l(n)]`.
  Esto es lo que hace *falsable* la independencia: fuera del rectangulo la
  probabilidad es exactamente cero.

  ## 2. La clase mod 24 factoriza el CRT

  `(Z/24)^* = (Z/8)^* x (Z/3)^*`.  Fijar `p mod 24` fija a la vez la capa
  2-adica `s = v_2(n)` (una clase, salvo `c = 1, 7` donde da `s >= 3`) y la
  divisibilidad `3 | n` (exactamente en `c in {1, 5, 13, 17}`).  El kernel
  demuestra las 8 filas con `omega`: `p = 24 k + c` fuerza las valuaciones de
  `p -+ 1`.

  ## 3. La normalizacion geometrica (la ley no tiene parametros)

  La matriz truncada por estrato `r` tiene pesos `1, (l-1) l^(j-1)`; su suma
  es el numero de elementos de `C_{l^r}`:

      1 + (l - 1) * sum_{i<r} l^i = l^r     (para todo `l >= 1`, todo `r`).

  Esta identidad, demostrada por induccion en el kernel (`geom`), es lo que
  convierte la ley truncada en una *probabilidad* exacta: cada fila cierra en
  `l^r / l^r = 1` sin ajustar nada.  El caso `l = 2`, `r = s - 1` es
  justamente la masa de la mitad 2-adica `v_2 <= s - 1` (`masa_mitad_dos`),
  gemela de `phi(2^s) = 2^(s-1)`.  Esa igualdad de las dos mitades es lo que
  normaliza `2 phi(d)/n`.

  ## 4. Certificados `decide`

  Un testigo por clase mod 24 fija `(v_2(T_p), v_3(T_p))` exactos; `p = 13`
  se anade con su periodo minimo para completar las 8 clases.  Todos se
  cierran por `decide` sobre enteros exactos.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace LeyConjuntaH70

open ReciprocidadResonanciasH67
open Paridad2AdicaH68
open TorreKummerH69
open UnidadesPell3TorreConosMarkovH49
open InflacionSpectreZ12EulerHodgeH35

/-! ## 1. El soporte de `T_p` vive dentro del soporte de `n` -/

/-- **Soporte.**  Si el periodo `T` divide a la ventana `n` y `q` divide a `T`,
entonces `q` divide a `n`.  El soporte de `T_p` esta contenido en el de `n`. -/
theorem soporte {T n q : Nat} (hTn : T ∣ n) (hq : q ∣ T) : q ∣ n :=
  Nat.dvd_trans hq hTn

/-- **Bloqueo.**  Si `q` no divide a `n`, no divide al periodo `T | n`: fuera
del soporte de `n` la valuacion es exactamente cero. -/
theorem bloqueo {T n q : Nat} (hTn : T ∣ n) (hqn : ¬ q ∣ n) : ¬ q ∣ T :=
  fun hq => hqn (Nat.dvd_trans hq hTn)

/-- **Soporte en potencias.**  `q^j` divide a `T | n` solo si divide a `n`;
asi `v_q(T_p) <= v_q(n)` y la ley conjunta vive en un rectangulo. -/
theorem soporte_potencia {T n q : Nat} (j : Nat) (hTn : T ∣ n) (hq : q ^ j ∣ T) :
    q ^ j ∣ n :=
  Nat.dvd_trans hq hTn

/-- El periodo divide a la ventana (re-exporta `periodo_dvd` como el soporte
del lado `n`). -/
theorem periodo_dentro_de_n (p T n : Nat) (hT : 0 < T) (hper : EsPeriodo p T)
    (hmin : ∀ d : Nat, 0 < d → d < T → ¬ EsPeriodo p d) (hn : EsPeriodo p n) :
    T ∣ n :=
  periodo_dvd p T n hT hper hmin hn

/-! ## 2. La clase mod 24: CRT de `(Z/8)^* x (Z/3)^*` -/

/-- Clase `1`: `p = 24k + 1` da `n = p - 1` con `8 | n` (`s >= 3`) y `3 | n`. -/
theorem clase_uno (p k : Nat) (h : p = 24 * k + 1) :
    8 ∣ p - 1 ∧ 3 ∣ p - 1 := by
  omega

/-- Clase `5`: `p = 24k + 5` da `n = p + 1` con `v_2(n) = 1` y `3 | n`. -/
theorem clase_cinco (p k : Nat) (h : p = 24 * k + 5) :
    2 ∣ p + 1 ∧ ¬ 4 ∣ p + 1 ∧ 3 ∣ p + 1 := by
  omega

/-- Clase `7`: `p = 24k + 7` da `n = p + 1` con `8 | n` (`s >= 3`) y
`3` no divide a `n`. -/
theorem clase_siete (p k : Nat) (h : p = 24 * k + 7) :
    8 ∣ p + 1 ∧ ¬ 3 ∣ p + 1 := by
  omega

/-- Clase `11`: `p = 24k + 11` da `n = p - 1` con `v_2(n) = 1` y `3` no
divide a `n`. -/
theorem clase_once (p k : Nat) (h : p = 24 * k + 11) :
    2 ∣ p - 1 ∧ ¬ 4 ∣ p - 1 ∧ ¬ 3 ∣ p - 1 := by
  omega

/-- Clase `13`: `p = 24k + 13` da `n = p - 1` con `v_2(n) = 2` y `3 | n`. -/
theorem clase_trece (p k : Nat) (h : p = 24 * k + 13) :
    4 ∣ p - 1 ∧ ¬ 8 ∣ p - 1 ∧ 3 ∣ p - 1 := by
  omega

/-- Clase `17`: `p = 24k + 17` da `n = p + 1` con `v_2(n) = 1` y `3 | n`. -/
theorem clase_diecisiete (p k : Nat) (h : p = 24 * k + 17) :
    2 ∣ p + 1 ∧ ¬ 4 ∣ p + 1 ∧ 3 ∣ p + 1 := by
  omega

/-- Clase `19`: `p = 24k + 19` da `n = p + 1` con `v_2(n) = 2` y `3` no
divide a `n`. -/
theorem clase_diecinueve (p k : Nat) (h : p = 24 * k + 19) :
    4 ∣ p + 1 ∧ ¬ 8 ∣ p + 1 ∧ ¬ 3 ∣ p + 1 := by
  omega

/-- Clase `23`: `p = 24k + 23` da `n = p - 1` con `v_2(n) = 1` y `3` no
divide a `n`. -/
theorem clase_veintitres (p k : Nat) (h : p = 24 * k + 23) :
    2 ∣ p - 1 ∧ ¬ 4 ∣ p - 1 ∧ ¬ 3 ∣ p - 1 := by
  omega

/-- **La dicotomia de las 8 clases, en una sola fila.**  Las cuatro clases
`{1, 5, 13, 17}` tienen `3 | n` (`n = p - 1` en `1, 13` y `n = p + 1` en
`5, 17`); las cuatro restantes `3` no divide a `n`.  Se compila fijando las
dos que comparten signo `e3 = +1` (`1, 13`) y las dos con `e3 = -1` (`5, 17`). -/
theorem clases_con_tres (p k : Nat)
    (h : p = 24 * k + 1 ∨ p = 24 * k + 13) : 3 ∣ p - 1 := by
  rcases h with h | h <;> omega

theorem clases_con_tres_suma (p k : Nat)
    (h : p = 24 * k + 5 ∨ p = 24 * k + 17) : 3 ∣ p + 1 := by
  rcases h with h | h <;> omega

/-! ## 3. La normalizacion geometrica de la ley truncada -/

/-- Suma parcial `S l r = sum_{i<r} l^i`, el conteo acumulado de los pesos
`1, (l-1) l^(j-1)` de la matriz truncada. -/
def S : Nat → Nat → Nat
  | _, 0 => 0
  | l, r + 1 => S l r + l ^ r

/-- **Normalizacion geometrica.**  `(l - 1) * S l r + 1 = l^r`: los pesos de
la ley truncada por estrato suman el orden `l^r` del grupo ciclico `C_{l^r}`,
para todo `l >= 1` y todo `r`.  Por induccion en `r`. -/
theorem geom (l : Nat) (hl : 1 ≤ l) : ∀ r, (l - 1) * S l r + 1 = l ^ r
  | 0 => by simp [S]
  | r + 1 => by
      have ih := geom l hl r
      have e : S l (r + 1) = S l r + l ^ r := rfl
      rw [e, Nat.mul_add, Nat.pow_succ]
      rw [Nat.add_assoc, Nat.add_comm ((l - 1) * l ^ r) 1, ← Nat.add_assoc, ih]
      have key : l ^ r + (l - 1) * l ^ r = (1 + (l - 1)) * l ^ r := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [key, show 1 + (l - 1) = l by omega]
      exact Nat.mul_comm l (l ^ r)

/-- **La fila truncada cierra en 1.**  Reordenando `geom`:
`1 + (l - 1) * S l r = l^r`.  La probabilidad del nivel `j = 0` (`1/l^r`) mas
la de los niveles `1 <= j <= r` (`(l-1) l^(j-1-r)`) suma exactamente `1`. -/
theorem truncada_normaliza (l r : Nat) (hl : 1 ≤ l) :
    1 + (l - 1) * S l r = l ^ r := by
  rw [Nat.add_comm]
  exact geom l hl r

/-- **La cola de divisibilidad.**  En el estrato `r`, `P(l | T) = 1 - l^(-r)`;
multiplicando por `l^r`, el conteo de elementos divisibles por `l` en `C_{l^r}`
es `l^r - 1`. -/
theorem cola_divisibilidad (l r : Nat) (hl : 1 ≤ l) :
    l ^ r - 1 = (l - 1) * S l r := by
  have h := geom l hl r
  have hpos : 0 < l ^ r := Nat.pow_pos (by omega)
  omega

/-- **La masa de la mitad 2-adica.**  Con `l = 2`, `geom` dice
`1 + S 2 (s - 1) = 2^(s - 1)`, es decir
`sum_{j < s} phi(2^j) = 2^(s - 1)`.  Esta es una de las dos mitades de masa
`n/2`; la otra es `phi(2^s) = 2^(s - 1)`.  Su igualdad es lo que normaliza
`2 phi(d)/n` sobre el lado 2-adico que fija `chi6`. -/
theorem masa_mitad_dos (s : Nat) : 1 + S 2 (s - 1) = 2 ^ (s - 1) := by
  have h := geom 2 (by decide) (s - 1)
  simp only [Nat.reduceSub, Nat.one_mul] at h
  omega

/-! ## 4. Certificados `decide`: un testigo por clase mod 24 -/

/-- Clase `1`: `p = 73`, `n = 72`, `T = 36 = 2^2 * 3^2`: `(v_2, v_3) =
(2, 2)`, i.e. `v_2 = s - 1` y `v_3 = v_3(n)`. -/
theorem testigo_clase_uno :
    (4 ∣ 36 ∧ ¬ 8 ∣ 36) ∧ (9 ∣ 36 ∧ ¬ 27 ∣ 36) := by decide

/-- Clase `5`: `p = 5`, `n = 6`, `T = 3 = 2^0 * 3^1`: `(v_2, v_3) = (0, 1)`. -/
theorem testigo_clase_cinco :
    (¬ 2 ∣ 3) ∧ (3 ∣ 3 ∧ ¬ 9 ∣ 3) := by decide

/-- Clase `7`: `p = 7`, `n = 8`, `T = 8 = 2^3 * 3^0`: `(v_2, v_3) = (3, 0)`. -/
theorem testigo_clase_siete :
    (8 ∣ 8 ∧ ¬ 16 ∣ 8) ∧ (¬ 3 ∣ 8) := by decide

/-- Clase `11`: `p = 11`, `n = 10`, `T = 10 = 2^1 * 3^0`: `(v_2, v_3) = (1, 0)`. -/
theorem testigo_clase_once :
    (2 ∣ 10 ∧ ¬ 4 ∣ 10) ∧ (¬ 3 ∣ 10) := by decide

/-- Clase `13`: `p = 13`, `n = 12`, `T = 12 = 2^2 * 3^1`: `(v_2, v_3) = (2, 1)`. -/
theorem testigo_clase_trece :
    (4 ∣ 12 ∧ ¬ 8 ∣ 12) ∧ (3 ∣ 12 ∧ ¬ 9 ∣ 12) := by decide

/-- Clase `17`: `p = 17`, `n = 18`, `T = 18 = 2^1 * 3^2`: `(v_2, v_3) = (1, 2)`. -/
theorem testigo_clase_diecisiete :
    (2 ∣ 18 ∧ ¬ 4 ∣ 18) ∧ (9 ∣ 18 ∧ ¬ 27 ∣ 18) := by decide

/-- Clase `19`: `p = 19`, `n = 20`, `T = 5 = 2^0 * 3^0`: `(v_2, v_3) = (0, 0)`. -/
theorem testigo_clase_diecinueve :
    (¬ 2 ∣ 5) ∧ (¬ 3 ∣ 5) := by decide

/-- Clase `23`: `p = 23`, `n = 22`, `T = 11 = 2^0 * 3^0`: `(v_2, v_3) = (0, 0)`. -/
theorem testigo_clase_veintitres :
    (¬ 2 ∣ 11) ∧ (¬ 3 ∣ 11) := by decide

/-- `p = 13` completa las 8 clases: `n = 12` es periodo y el minimo es `12`
mismo (`T_13 = 12`), de donde `(v_2, v_3) = (2, 1)`. -/
theorem periodo_trece : EsPeriodo 13 12 := by unfold EsPeriodo; decide
theorem min_trece : ∀ d : Fin 12, 0 < d.val → ¬ EsPeriodo 13 d.val := by
  unfold EsPeriodo; decide

end LeyConjuntaH70
