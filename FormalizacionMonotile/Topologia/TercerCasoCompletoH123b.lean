import FormalizacionMonotile.Topologia.TercerCasoExponentesH123
import FormalizacionMonotile.Topologia.TorreDosTercerCasoH122

/-!
  H123b: el tercer caso de `2^k * n`, cerrado por la paridad del exponente.

  `H123a` cerro el tercer caso entre dos bloques **que ya ven `+-1`**.  La torre
  de `2` no es un bloque asi (`c_8 = 5`), y por eso H123a no la toca.  `H122`
  dio su ley: `c_(2^k) = 2^(k-1) + 1 (mod 2^k)`, una involucion no trivial.
  Este modulo pega las dos piezas **sin factorizar `n` y sin `lcm`**.

  ## 1. La observacion que ahorra todo el arbol

  El unico dato que hace falta de la parte impar no es su escalar, es una
  division: si un bloque `u` ya ve `+1` (`u | c - 1`), entonces

      `u * n` no ve `+-1`  <=>  `n | c - 1`  es falsa,

  porque `u * n | c - 1` se reparte (`dvd_mul_coprime_iff`) y la rama `c + 1`
  la mata `u`.  La condicion `u | c + 1` no aparece en la conclusion: **nunca
  se necesita el escalar de `n`, ni su rango, ni su factorizacion.**  Esa es la
  razon por la que el recorte de tres lemas funciona, y es mas fuerte de lo que
  decia el plan original (`L2` no pide `2^k | c + 1` como hipotesis, pide su
  **negacion**, que sale de `2^k | c - 1` y `k >= 2`).

  ## 2. Las tres piezas

  * **`tercer_caso_dos_impar` (`k <= 1`)**: si `c` es impar, el bloque `2` ve
    `+1` y `-1` a la vez (`1 = -1 mod 2`), asi que no distingue nada:
    `tercer_caso (2n) c <-> tercer_caso n c`, con **el mismo `c`**.  Aqui esta
    la correccion de fondo al plan original: el enunciado `tercer(2n) <->
    tercer(n)` solo es literal si se lee con el **mismo escalar**; el escalar
    de `2n` no es el de `n` cuando `3` no divide `alpha(n)` (`alpha(5) = 5`,
    `alpha(10) = 15`).  Identificar los dos escalares es la teoria de `lcm`,
    que este modulo no necesita y no usa.
  * **`tercer_caso_bloque_sub` (`k >= 2`)**: con `2 <= k` y `2^k | c - 1`, el
    bloque no ve `+1` (`c + 1 = 2 mod 2^k` y `4 | 2^k`), y el criterio queda
    `tercer_caso (2^k n) c <-> ¬ n | c - 1`.  `k = 2` y `k >= 3` con `t` par
    son **el mismo lema**: el puente `k = 2` solo aporta la hipotesis
    (`cuatro_dvd_escalar`, via `signo_componente` con `alpha(4) = 3`).
  * **`tercer_caso_torre` (`k >= 3`)**: con `t = a / alpha(2^k)`,
    `tercer_caso (2^k n) c <-> (t impar) o (¬ n | c - 1)`.  Si `t` es par,
    `t = 2q` y `c_k^(2q) = 1` por `pot_par_involucion`; si `t` es impar,
    `c_k^(2q+1) = c_k = 2^(k-1) + 1` y `torre_no_ve_pm_uno` proscribe las dos
    ramas.  El tercer caso de la torre es **automatico**, no heredado.

  ## 3. Lo que no se afirma

  No se factoriza `n`, no se calcula `lcm` de rangos y no se identifica
  `c_(2^k n)` con `c_n`.  La tabla sellada `EVIDENCIA_TERCER_CASO.json` (H125)
  cubre los `10^4` primeros modulos y `EVIDENCIA_ESTADO.json` sigue siendo
  deuda de herramental, fuera de este cierre.

  Axiomas: `[propext, Quot.sound]`; sin `Classical.choice`, sin `sorry`.
-/

set_option maxHeartbeats 1000000

namespace TercerCasoCompletoH123b

open CierreCompuestoH100
open ComposicionSignoH113
open LeyTresSumandosAntiprismaH66
open PotenciasCincoH105
open PotenciasDosH106
open CassiniOrbitasH109
open ClasificacionExcepcionesH107
open PrimosConcretosH104
open TorrePotenciasPrimoH99
open TorreDosTercerCasoH122
open TercerCasoExponentesH123

/-- **El tercer caso de `m` con escalar `c`**: `c` no es `+1` ni `-1` modulo
`m`.  Solo aritmetica de `Int`; no menciona Fibonacci. -/
def TercerCaso (m : Nat) (c : Int) : Prop :=
  ¬ (m : Int) ∣ c - 1 ∧ ¬ (m : Int) ∣ c + 1

/-! ## 0. Herramientas de divisibilidad -/

/-- **Repartir una divisibilidad entre dos modulos coprimos, en las dos
direcciones.**  La ida son dos `Int.dvd_trans`; la vuelta es
`uniforme_sube_gen` con `eps = 0`. -/
theorem dvd_mul_coprime_iff (u v : Nat) (x : Int) (hcop : Nat.Coprime u v) :
    (((u * v : Nat) : Int) ∣ x) ↔ ((u : Int) ∣ x ∧ (v : Int) ∣ x) := by
  have hdivu : (u : Int) ∣ ((u * v : Nat) : Int) := by
    refine ⟨(v : Int), ?_⟩
    simp [Int.natCast_mul]
  have hdivv : (v : Int) ∣ ((u * v : Nat) : Int) := by
    refine ⟨(u : Int), ?_⟩
    simp [Int.natCast_mul, Int.mul_comm]
  constructor
  · intro h
    exact ⟨Int.dvd_trans hdivu h, Int.dvd_trans hdivv h⟩
  · rintro ⟨hu, hv⟩
    have h := uniforme_sube_gen u v x 0 hcop (by simpa using hu) (by simpa using hv)
    rwa [Int.sub_zero] at h

/-- `x^2 = x * x` en `Int`, sin `ring`: es `x^(1+1)`. -/
theorem sq_eq (x : Int) : x ^ 2 = x * x := by
  rw [show (2 : Nat) = 1 + 1 from rfl, Int.pow_add, Int.pow_one]

/-! ## 1. El bloque `2` no distingue (`k <= 1`) -/

/-- **Si el bloque `u` ve `+1` y `-1` a la vez, el tercer caso no depende de
`u`.**  Con `u v` coprimos, `u | c - 1` y `u | c + 1`,

    `tercer_caso (u v) c  <->  `tercer_caso v c`

con **el mismo `c`**.  Es el lema que el plan original pedia para `u = 2`
(`1 = -1 mod 2`), pero el enunciado vale para cualquier `u`: la hipotesis
"ve `+1` y `-1`" es exactamente lo que hace inofensiva la rama `c +- 1`. -/
theorem reduccion_bloque_inputente (u v : Nat) (c : Int) (hcop : Nat.Coprime u v)
    (hsub : (u : Int) ∣ c - 1) (hplus : (u : Int) ∣ c + 1) :
    TercerCaso (u * v) c ↔ TercerCaso v c := by
  have key : ∀ x : Int, (u : Int) ∣ x → ((((u * v : Nat) : Int) ∣ x) ↔ ((v : Int) ∣ x)) := by
    intro x hx
    rw [dvd_mul_coprime_iff u v x hcop]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  unfold TercerCaso
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 ((key (c - 1) hsub).mpr h),
      fun h => h2 ((key (c + 1) hplus).mpr h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 ((key (c - 1) hsub).mp h),
      fun h => h2 ((key (c + 1) hplus).mp h)⟩

/-- **`L1`: el bloque `2` no distingue.**  Para `n` impar y `c` impar,
`tercer_caso (2n) c <-> tercer_caso n c`, con el mismo escalar.  El `6` es la
instancia negativa: `c_6 = F_11 = 89` y `3 | 89 + 1`, asi que `6 | 90` y no es
tercer caso aunque su bloque `3` no vea `+1`. -/
theorem tercer_caso_dos_impar (n : Nat) (c : Int) (hcop : Nat.Coprime 2 n)
    (hodd : ∃ w : Int, c = 2 * w + 1) :
    TercerCaso (2 * n) c ↔ TercerCaso n c := by
  obtain ⟨w, hw⟩ := hodd
  have hsub : (2 : Int) ∣ c - 1 := ⟨w, by rw [hw]; omega⟩
  have hplus : (2 : Int) ∣ c + 1 := ⟨w + 1, by rw [hw]; omega⟩
  exact reduccion_bloque_inputente 2 n c hcop hsub hplus

/-! ## 2. Un bloque que ve `+1` (`k >= 2`) -/

/-- **`L2` reducido a su forma util.**  Si el bloque `u` ve `+1` y **no** ve
`-1`, el criterio del producto es una sola negacion:

    `tercer_caso (u v) c  <->  ¬ (v | c - 1)`.

No se pide `u | c + 1`: se pide exactamente su negacion, que es lo que
`2^k` cumple cuando `2^k | c - 1` y `k >= 2`. -/
theorem reduccion_bloque_sub (u v : Nat) (c : Int) (hcop : Nat.Coprime u v)
    (hsub : (u : Int) ∣ c - 1) (hplus : ¬ (u : Int) ∣ c + 1) :
    TercerCaso (u * v) c ↔ ¬ ((v : Int) ∣ c - 1) := by
  have key : (((u * v : Nat) : Int) ∣ c - 1) ↔ ((v : Int) ∣ c - 1) := by
    rw [dvd_mul_coprime_iff u v (c - 1) hcop]
    exact ⟨fun h => h.2, fun h => ⟨hsub, h⟩⟩
  have key2 : ¬ (((u * v : Nat) : Int) ∣ c + 1) := by
    intro h
    rw [dvd_mul_coprime_iff u v (c + 1) hcop] at h
    exact hplus h.1
  unfold TercerCaso
  exact ⟨fun h => fun hv => h.1 (key.mpr hv), fun h => ⟨fun hd => h (key.mp hd), key2⟩⟩

/-- **`4 | 2^k` para `k >= 2`**, en `Int`: `2^k = 2^(k-2) * 4`. -/
theorem cuatro_dvd_pot_dos (k : Nat) (hk : 2 ≤ k) : (4 : Int) ∣ (2 : Int) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h : (2 : Int) ^ (j + 2) = (2 : Int) ^ j * 4 := by
    rw [Int.pow_add, show (2 : Int) ^ 2 = 4 from by decide]
  rw [h]
  exact ⟨(2 : Int) ^ j, Int.mul_comm ((2 : Int) ^ j) 4⟩

/-- **Si el bloque ve `+1`, no ve `-1`.**  `c + 1 = (c - 1) + 2`, asi que
`2^k | c + 1` y `2^k | c - 1` darian `2^k | 2`, y `4 | 2^k` lo prohibe
(`4 <= 2`).  Es la asimetria `2`-adica que sostiene todo H123b. -/
theorem no_dvd_dos_pot_plus (k : Nat) (hk : 2 ≤ k) (c : Int)
    (h : (2 ^ k : Int) ∣ c - 1) : ¬ (2 ^ k : Int) ∣ c + 1 := by
  intro hp
  have hd : (2 ^ k : Int) ∣ (2 : Int) := by
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := h
    refine ⟨u - v, ?_⟩
    rw [Int.mul_sub, ← hu, ← hv]
    omega
  have h42 : (4 : Int) ∣ (2 : Int) := Int.dvd_trans (cuatro_dvd_pot_dos k hk) hd
  have hle := Int.le_of_dvd (by decide : (0 : Int) < 2) h42
  omega

/-- **`k >= 2` con `2^k | c - 1`: el criterio se reduce a la parte impar.** -/
theorem tercer_caso_bloque_sub (k n : Nat) (c : Int) (hk : 2 ≤ k)
    (hcop : Nat.Coprime (2 ^ k) n) (hsub : (2 ^ k : Int) ∣ c - 1) :
    TercerCaso (2 ^ k * n) c ↔ ¬ ((n : Int) ∣ c - 1) :=
  reduccion_bloque_sub (2 ^ k) n c hcop hsub (no_dvd_dos_pot_plus k hk c hsub)

/-! ## 3. El puente `k = 2`: `4` siempre ve `+1` -/

/-- `alpha(4) = 3`, la fila plana de H106. -/
theorem esRango_cuatro : EsRango 4 3 := by
  have h : EsRango (2 ^ 2) (alfaTorre 2 2) := PotenciasDosH106.esRango_dos 2 (by decide)
  rwa [show (2 : Nat) ^ 2 = 4 from by decide, alfaTorre_dos_dos] at h

/-- **El puente `k = 2`.**  Si `a` es el rango de `4n`, entonces `4 | c - 1`:
`signo_componente` proyecta sobre el bloque `4` con exponente `a / 3`, y
`F_5 = 5 = 1 (mod 4)` elevado a cualquier cosa sigue siendo `1`.  Es la
hipotesis que `tercer_caso_bloque_sub` necesita para `k = 2`. -/
theorem cuatro_dvd_escalar (n a : Nat) (hr : EsRango (4 * n) a) (ha : 1 ≤ a) :
    (4 : Int) ∣ fib (2 * a - 1) - 1 := by
  have hcomp : (4 : Int) ∣ fib (2 * a - 1) - fib (2 * 3 - 1) ^ (a / 3) :=
    signo_componente 4 (4 * n) 3 a esRango_cuatro hr (Nat.dvd_mul_right 4 n)
      (by decide) ha
  have h5 : fib (2 * 3 - 1) = (5 : Int) := by decide
  rw [h5] at hcomp
  have hpow : (4 : Int) ∣ (5 : Int) ^ (a / 3) - 1 := by
    have hp := dvd_pot_sub 4 5 1 (by decide : (4 : Int) ∣ (5 : Int) - 1) (a / 3)
    have h1 : (1 : Int) ^ (a / 3) = 1 := Int.one_pow
    rwa [h1] at hp
  have hsum := Int.dvd_add hcomp hpow
  rwa [show fib (2 * a - 1) - (5 : Int) ^ (a / 3) + ((5 : Int) ^ (a / 3) - 1) =
    fib (2 * a - 1) - 1 from by omega] at hsum

/-- **`k = 2` cerrado.**  Para `n` impar, `4n` es tercer caso exactamente
cuando `n` no ve `+1`: `12` y `20` lo cumplen, `4` no (su `n = 1` ve `+1`). -/
theorem tercer_caso_cuatro (n a : Nat) (hcop : Nat.Coprime 4 n)
    (hm : EsRango (4 * n) a) (ha : 1 ≤ a) :
    TercerCaso (4 * n) (fib (2 * a - 1)) ↔ ¬ ((n : Int) ∣ fib (2 * a - 1) - 1) := by
  have hsub : (4 : Int) ∣ fib (2 * a - 1) - 1 := cuatro_dvd_escalar n a hm ha
  have hplus : ¬ (4 : Int) ∣ fib (2 * a - 1) + 1 := by
    have h := no_dvd_dos_pot_plus 2 (by decide) (fib (2 * a - 1)) (by simpa using hsub)
    simpa using h
  exact reduccion_bloque_sub 4 n (fib (2 * a - 1)) hcop hsub hplus

/-! ## 4. La torre: paridad del exponente (`k >= 3`) -/

/-- **Potencia par de una involucion.**  Si `2^k | x^2 - 1` entonces
`2^k | x^(2q) - 1` para todo `q`.  Induccion con
`x^(2q+2) - 1 = (x^(2q) - 1) x^2 + (x^2 - 1)`. -/
theorem pot_par_involucion (k q : Nat) (x : Int)
    (hx : (2 ^ k : Int) ∣ x * x - 1) : (2 ^ k : Int) ∣ x ^ (2 * q) - 1 := by
  induction q with
  | zero =>
      refine ⟨0, ?_⟩
      rw [Int.mul_zero, Int.pow_zero]
      omega
  | succ q ih =>
      have h2 : x ^ 2 = x * x := sq_eq x
      have hstep : x ^ (2 * (q + 1)) = x ^ (2 * q) * (x * x) := by
        rw [show 2 * (q + 1) = 2 * q + 2 from by omega, Int.pow_add, h2]
      have hdecomp : x ^ (2 * q) * (x * x) - 1 =
          (x ^ (2 * q) - 1) * (x * x) + (x * x - 1) := by
        rw [Int.sub_mul, Int.one_mul]
        int_ring
      rw [hstep, hdecomp]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left (c := x * x) ih) hx

/-- **La involucion del escalar de la torre, en la forma de Fibonacci.**
`c_k = F_(2 alpha(2^k) - 1)` cumple `c_k^2 = 1 (mod 2^k)`: es
`involucion_escalar_torre_dos` llevado de `2^(k-1)+1` a `c_k` por
`escalar_torre_dos`. -/
theorem involucion_escalar_fib (k : Nat) (hk : 3 ≤ k) :
    (2 ^ k : Int) ∣ fib (2 * alfaTorre 2 k - 1) * fib (2 * alfaTorre 2 k - 1) - 1 := by
  have hcomp := dvd_pot_sub (2 ^ k) (fib (2 * alfaTorre 2 k - 1))
    ((2 : Int) ^ (k - 1) + 1) (escalar_torre_dos k hk) 2
  have hsum := Int.dvd_add hcomp (involucion_escalar_torre_dos k hk)
  rwa [show fib (2 * alfaTorre 2 k - 1) ^ 2 - ((2 : Int) ^ (k - 1) + 1) ^ 2 +
      (((2 : Int) ^ (k - 1) + 1) * ((2 : Int) ^ (k - 1) + 1) - 1) =
      fib (2 * alfaTorre 2 k - 1) * fib (2 * alfaTorre 2 k - 1) - 1 from by
    rw [sq_eq, sq_eq]
    omega] at hsum

/-- **Si la torre no ve `+-1`.**  Con `2^k | x - (2^(k-1) + 1)` y `k >= 3`, ni
`2^k | x - 1` ni `2^k | x + 1`: los multiplos que habria que dividir son
`2^(k-1)` y `2^(k-1) + 2`, ambos positivos y menores que `2^k`.  Es el
argumento de `tercer_aux` (H122) para un `x` cualquiera. -/
theorem torre_no_ve_pm_uno (k : Nat) (hk : 3 ≤ k) (x : Int)
    (hx : (2 ^ k : Int) ∣ x - ((2 : Int) ^ (k - 1) + 1)) :
    ¬ (2 ^ k : Int) ∣ x - 1 ∧ ¬ (2 ^ k : Int) ∣ x + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  have e2 : (2 : Int) ^ (n + 2) = (2 : Int) ^ n * 4 := by
    rw [Int.pow_add, show (2 : Int) ^ 2 = 4 from by decide]
  have e3 : (2 : Int) ^ (n + 3) = (2 : Int) ^ n * 8 := by
    rw [Int.pow_add, show (2 : Int) ^ 3 = 8 from by decide]
  constructor
  · intro h1
    have hd : (2 ^ (n + 3) : Int) ∣ (2 : Int) ^ (n + 2) := by
      have he : x - 1 - (x - ((2 : Int) ^ (n + 2) + 1)) = (2 : Int) ^ (n + 2) := by omega
      rw [← he]
      exact Int.dvd_sub h1 hx
    rw [e2, e3] at hd
    have hle := Int.le_of_dvd (by omega : (0 : Int) < (2 : Int) ^ n * 4) hd
    omega
  · intro h1
    have hd : (2 ^ (n + 3) : Int) ∣ (2 : Int) ^ (n + 2) + 2 := by
      have he : x + 1 - (x - ((2 : Int) ^ (n + 2) + 1)) = (2 : Int) ^ (n + 2) + 2 := by omega
      rw [← he]
      exact Int.dvd_sub h1 hx
    rw [e2, e3] at hd
    have hle := Int.le_of_dvd (by omega : (0 : Int) < (2 : Int) ^ n * 4 + 2) hd
    omega

/-- **`t` par: la torre ve `+1`.**  Con `t = a / alpha(2^k) = 2q`,
`c_k^t = (c_k^2)^q = 1 (mod 2^k)`, y `signo_componente` lleva eso a
`2^k | F_(2a-1) - 1`.  Es la hipotesis que dispara `L2`. -/
theorem torre_escalar_par (k m a : Nat) (hk : 3 ≤ k) (hm : EsRango m a)
    (hdiv : 2 ^ k ∣ m) (ha : 1 ≤ a) (hq : ∃ q, a / alfaTorre 2 k = 2 * q) :
    (2 ^ k : Int) ∣ fib (2 * a - 1) - 1 := by
  obtain ⟨q, hqt⟩ := hq
  have hk1 : 1 ≤ k := by omega
  have halpha : 1 ≤ alfaTorre 2 k := by
    have hp := alfaTorre_pos 2 primo_dos k hk1
    omega
  have hr : EsRango (2 ^ k) (alfaTorre 2 k) := esRango_dos_pot k hk1
  have hcomp : (2 ^ k : Int) ∣
      fib (2 * a - 1) - fib (2 * alfaTorre 2 k - 1) ^ (a / alfaTorre 2 k) :=
    signo_componente (2 ^ k) m (alfaTorre 2 k) a hr hm hdiv halpha ha
  have hbase : (2 ^ k : Int) ∣ fib (2 * alfaTorre 2 k - 1) ^ (a / alfaTorre 2 k) - 1 := by
    have h1 : (2 ^ k : Int) ∣ fib (2 * alfaTorre 2 k - 1) ^ (a / alfaTorre 2 k) -
        ((2 : Int) ^ (k - 1) + 1) ^ (a / alfaTorre 2 k) :=
      dvd_pot_sub (2 ^ k) (fib (2 * alfaTorre 2 k - 1)) ((2 : Int) ^ (k - 1) + 1)
        (escalar_torre_dos k hk) _
    have h2 : (2 ^ k : Int) ∣ ((2 : Int) ^ (k - 1) + 1) ^ (a / alfaTorre 2 k) - 1 := by
      rw [hqt]
      exact pot_par_involucion k q ((2 : Int) ^ (k - 1) + 1)
        (involucion_escalar_torre_dos k hk)
    have hsum := Int.dvd_add h1 h2
    rwa [show fib (2 * alfaTorre 2 k - 1) ^ (a / alfaTorre 2 k) -
        ((2 : Int) ^ (k - 1) + 1) ^ (a / alfaTorre 2 k) +
        (((2 : Int) ^ (k - 1) + 1) ^ (a / alfaTorre 2 k) - 1) =
        fib (2 * alfaTorre 2 k - 1) ^ (a / alfaTorre 2 k) - 1 from by omega] at hsum
  have hsum := Int.dvd_add hcomp hbase
  rwa [show fib (2 * a - 1) - fib (2 * alfaTorre 2 k - 1) ^ (a / alfaTorre 2 k) +
      (fib (2 * alfaTorre 2 k - 1) ^ (a / alfaTorre 2 k) - 1) =
      fib (2 * a - 1) - 1 from by omega] at hsum

/-- **`t` impar: la torre no ve `+-1`.**  Con `t = 2q + 1`,
`c_k^t = c_k^(2q) · c_k = c_k (mod 2^k)`, y `c_k = 2^(k-1) + 1`; entonces
`torre_no_ve_pm_uno` cierra. -/
theorem torre_escalar_impar (k m a : Nat) (hk : 3 ≤ k) (hm : EsRango m a)
    (hdiv : 2 ^ k ∣ m) (ha : 1 ≤ a) (hq : ∃ q, a / alfaTorre 2 k = 2 * q + 1) :
    (2 ^ k : Int) ∣ fib (2 * a - 1) - ((2 : Int) ^ (k - 1) + 1) := by
  obtain ⟨q, hqt⟩ := hq
  have hk1 : 1 ≤ k := by omega
  have halpha : 1 ≤ alfaTorre 2 k := by
    have hp := alfaTorre_pos 2 primo_dos k hk1
    omega
  have hr : EsRango (2 ^ k) (alfaTorre 2 k) := esRango_dos_pot k hk1
  have hcomp : (2 ^ k : Int) ∣
      fib (2 * a - 1) - fib (2 * alfaTorre 2 k - 1) ^ (a / alfaTorre 2 k) :=
    signo_componente (2 ^ k) m (alfaTorre 2 k) a hr hm hdiv halpha ha
  have hpot : (2 ^ k : Int) ∣
      fib (2 * alfaTorre 2 k - 1) ^ (a / alfaTorre 2 k) - fib (2 * alfaTorre 2 k - 1) := by
    have hp : (2 ^ k : Int) ∣
        fib (2 * alfaTorre 2 k - 1) ^ (2 * q) - 1 :=
      pot_par_involucion k q (fib (2 * alfaTorre 2 k - 1)) (involucion_escalar_fib k hk)
    have hmul := Int.dvd_mul_of_dvd_left
      (c := fib (2 * alfaTorre 2 k - 1)) hp
    have hstep : fib (2 * alfaTorre 2 k - 1) ^ (2 * q + 1) =
        fib (2 * alfaTorre 2 k - 1) ^ (2 * q) * fib (2 * alfaTorre 2 k - 1) := by
      rw [Int.pow_add, Int.pow_one]
    have he : (fib (2 * alfaTorre 2 k - 1) ^ (2 * q) - 1) *
        fib (2 * alfaTorre 2 k - 1) =
        fib (2 * alfaTorre 2 k - 1) ^ (2 * q) * fib (2 * alfaTorre 2 k - 1) -
          fib (2 * alfaTorre 2 k - 1) := by
      rw [Int.sub_mul, Int.one_mul]
    rw [hqt, hstep, ← he]
    exact hmul
  have hsum := Int.dvd_add (Int.dvd_add hcomp hpot) (escalar_torre_dos k hk)
  rwa [show fib (2 * a - 1) - fib (2 * alfaTorre 2 k - 1) ^ (a / alfaTorre 2 k) +
      (fib (2 * alfaTorre 2 k - 1) ^ (a / alfaTorre 2 k) -
        fib (2 * alfaTorre 2 k - 1)) +
      (fib (2 * alfaTorre 2 k - 1) - ((2 : Int) ^ (k - 1) + 1)) =
      fib (2 * a - 1) - ((2 : Int) ^ (k - 1) + 1) from by omega] at hsum

/-- Todo natural es par o impar, con testigo explicito.  Evita depender de
`Nat.even_or_odd` (no esta en core). -/
theorem par_o_impar : ∀ t : Nat, (∃ q, t = 2 * q) ∨ (∃ q, t = 2 * q + 1) := by
  intro t
  induction t with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ t ih =>
      rcases ih with ⟨q, hq⟩ | ⟨q, hq⟩
      · right
        exact ⟨q, by omega⟩
      · left
        exact ⟨q + 1, by omega⟩

/-- **`L3` / `H123b` para `k >= 3`: el criterio completo.**  Con
`t = a / alpha(2^k)`,

    `tercer_caso (2^k n) c  <->  (t impar)  o  (¬ n | c - 1)`.

Si `t` es par, la torre ve `+1` y manda la parte impar (`L2`); si `t` es
impar, el tercer caso es **automatico** y no importa nada de `n`. -/
theorem tercer_caso_torre (k n a : Nat) (hk : 3 ≤ k) (hcop : Nat.Coprime (2 ^ k) n)
    (hm : EsRango (2 ^ k * n) a) (ha : 1 ≤ a) :
    TercerCaso (2 ^ k * n) (fib (2 * a - 1)) ↔
      (¬ 2 ∣ (a / alfaTorre 2 k) ∨ ¬ ((n : Int) ∣ fib (2 * a - 1) - 1)) := by
  have hk2 : 2 ≤ k := by omega
  have hdiv : 2 ^ k ∣ 2 ^ k * n := Nat.dvd_mul_right (2 ^ k) n
  have hdivInt : (2 ^ k : Int) ∣ (((2 ^ k * n : Nat)) : Int) := by
    refine ⟨(n : Int), ?_⟩
    simp [Int.natCast_mul]
  rcases par_o_impar (a / alfaTorre 2 k) with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hsub : (2 ^ k : Int) ∣ fib (2 * a - 1) - 1 :=
      torre_escalar_par k (2 ^ k * n) a hk hm hdiv ha ⟨q, hq⟩
    have hred := tercer_caso_bloque_sub k n (fib (2 * a - 1)) hk2 hcop hsub
    have hev : 2 ∣ (a / alfaTorre 2 k) := ⟨q, hq⟩
    constructor
    · intro h
      exact Or.inr (hred.mp h)
    · rintro (h2 | h)
      · exact absurd hev h2
      · exact hred.mpr h
  · have hx : (2 ^ k : Int) ∣ fib (2 * a - 1) - ((2 : Int) ^ (k - 1) + 1) :=
      torre_escalar_impar k (2 ^ k * n) a hk hm hdiv ha ⟨q, hq⟩
    obtain ⟨h1, h2⟩ := torre_no_ve_pm_uno k hk (fib (2 * a - 1)) hx
    have hterc : TercerCaso (2 ^ k * n) (fib (2 * a - 1)) :=
      ⟨fun hd => h1 (Int.dvd_trans hdivInt hd),
        fun hd => h2 (Int.dvd_trans hdivInt hd)⟩
    have hodd : ¬ 2 ∣ (a / alfaTorre 2 k) := by
      rintro ⟨w, hw⟩
      omega
    exact ⟨fun _ => Or.inl hodd, fun _ => hterc⟩

/-! ## 5. Instancias en el kernel -/

/-- `EsRango 12 6`: `lcm(alpha_4, alpha_3) = lcm(3, 2) = 6`. -/
theorem esRango_doce : EsRango 12 6 := by
  have h := esRangoMul 4 3 3 2
    ((coprimo_de_distintos 2 3 primo_dos primo_tres (by decide)).pow 2 1)
    esRango_cuatro CassiniOrbitasH109.rango_tres
  have hc : Nat.lcm 3 2 = 6 := by decide
  simpa [hc] using h

/-- `EsRango 20 15`: `lcm(alpha_4, alpha_5) = lcm(3, 5) = 15`. -/
theorem esRango_veinte : EsRango 20 15 := by
  have h := esRangoMul 4 5 3 5
    ((coprimo_de_distintos 2 5 primo_dos primo_cinco (by decide)).pow 2 1)
    esRango_cuatro (esRango_cinco_exacto 1 (by decide))
  have hc : Nat.lcm 3 5 = 15 := by decide
  simpa [hc] using h

/-- `EsRango 16 6`: la fila de H106 en `k = 4`. -/
theorem esRango_dieciseis : EsRango 16 6 := by
  have h : EsRango (2 ^ 4) (alfaTorre 2 4) := esRango_dos_exacto 4 (by decide)
  have ha : alfaTorre 2 4 = 6 := by
    rw [alfaTorre_dos 4 (by decide)]
  rw [show (2 : Nat) ^ 4 = 16 from by decide, ha] at h
  exact h

/-- `EsRango 48 6`: `lcm(alpha_16, alpha_3) = lcm(6, 2) = 6`. -/
theorem esRango_cuarenta_y_ocho : EsRango 48 6 := by
  have h := esRangoMul 16 3 6 2
    ((coprimo_de_distintos 2 3 primo_dos primo_tres (by decide)).pow 4 1)
    esRango_dieciseis CassiniOrbitasH109.rango_tres
  have hc : Nat.lcm 6 2 = 6 := by decide
  simpa [hc] using h

/-- **`6` no es tercer caso.**  `c_6 = F_11 = 89`; el bloque `3` no ve `+1`
(`89 = 2 mod 3`), pero si `-1` (`90 = 0 mod 3`), y `2` tambien, asi que
`6 | 90`.  Es el contraste exacto con `12`: el mismo escalar, un factor `2`
que cambia la respuesta. -/
theorem seis_no_es_tercero : ¬ TercerCaso 6 (fib (2 * 6 - 1)) := by
  have hiff := tercer_caso_dos_impar 3 (fib (2 * 6 - 1)) (by decide)
    ⟨44, by decide⟩
  intro h
  exact (hiff.mp h).2 (by decide)

/-- **`8 = 2^3 · 1` es tercer caso**, y lo es por la torre: `t = 3/3 = 1` es
impar.  Ninguna parte impar, ninguna casualidad. -/
theorem ocho_tercero : TercerCaso 8 (fib (2 * 3 - 1)) := by
  have hα : alfaTorre 2 3 = 3 := by
    rw [alfaTorre_dos 3 (by decide)]
  have hiff := tercer_caso_torre 3 1 3 (by decide) (by decide) esRango_ocho (by decide)
  have hodd : ¬ 2 ∣ (3 / alfaTorre 2 3) := by
    rw [hα]
    decide
  simpa using hiff.mpr (Or.inl hodd)

/-- **`12 = 4 · 3` es tercer caso**, por el puente `k = 2`: `4 | 88` y
`3 ∤ 88`. -/
theorem doce_tercero : TercerCaso 12 (fib (2 * 6 - 1)) := by
  have hiff := tercer_caso_cuatro 3 6 (by decide) esRango_doce (by decide)
  exact hiff.mpr (by decide)

/-- **`20 = 4 · 5` es tercer caso**: `4 | 514228` y `5 ∤ 514228`. -/
theorem veinte_tercero : TercerCaso 20 (fib (2 * 15 - 1)) := by
  have hiff := tercer_caso_cuatro 5 15 (by decide) esRango_veinte (by decide)
  exact hiff.mpr (by decide)

/-- **`24 = 8 · 3` es tercer caso** con `t = 6/3 = 2` **par**: la torre ve
`+1` (`8 | 88`) y decide la parte impar (`3 ∤ 88`).  Es el caso simetrico de
`8`, y el que H123a no podia ver porque `c_8 = 5` no es `+-1`. -/
theorem veinticuatro_tercero : TercerCaso 24 (fib (2 * 6 - 1)) := by
  have hα : alfaTorre 2 3 = 3 := by
    rw [alfaTorre_dos 3 (by decide)]
  have hiff := tercer_caso_torre 3 3 6 (by decide) (by decide) esRango_veinticuatro (by decide)
  have hev : 2 ∣ (6 / alfaTorre 2 3) := by
    rw [hα]
    decide
  simpa using hiff.mpr (Or.inr (by decide))

/-- **`30 = 2 · 15` es tercer caso** y el bloque `2` no interviene: vale el
mismo `c_30 = F_59`, y `15` ya decidia.  Es `L1` en su forma positiva. -/
theorem treinta_tercero : TercerCaso 30 (fib (2 * 30 - 1)) := by
  have hiff := tercer_caso_dos_impar 15 (fib (2 * 30 - 1)) (by decide)
    ⟨(fib (2 * 30 - 1) - 1) / 2, by decide⟩
  exact hiff.mpr ⟨by decide, by decide⟩

/-- **`48 = 2^4 · 3` es tercer caso** con `t = 6/6 = 1` impar: automatico por
la torre de nivel `4`. -/
theorem cuarenta_y_ocho_tercero : TercerCaso 48 (fib (2 * 6 - 1)) := by
  have hα : alfaTorre 2 4 = 6 := by
    rw [alfaTorre_dos 4 (by decide)]
  have hiff := tercer_caso_torre 4 3 6 (by decide) (by decide)
    esRango_cuarenta_y_ocho (by decide)
  have hodd : ¬ 2 ∣ (6 / alfaTorre 2 4) := by
    rw [hα]
    decide
  simpa using hiff.mpr (Or.inl hodd)

/-! ## 6. Cierre -/

/-- **Cierre H123b.**  La transferencia del bloque `2`, la reduccion por un
bloque que ve `+1`, el puente `k = 2` y el criterio completo de la torre con
la paridad del exponente, mas los seis testigos. -/
theorem cierre_h123b :
    (∀ u v : Nat, (c : Int) → Nat.Coprime u v → (u : Int) ∣ c - 1 →
      (u : Int) ∣ c + 1 → (TercerCaso (u * v) c ↔ TercerCaso v c)) ∧
    (∀ u v : Nat, (c : Int) → Nat.Coprime u v → (u : Int) ∣ c - 1 →
      ¬ (u : Int) ∣ c + 1 →
      (TercerCaso (u * v) c ↔ ¬ ((v : Int) ∣ c - 1))) ∧
    (∀ k n : Nat, (c : Int) → 2 ≤ k → Nat.Coprime (2 ^ k) n →
      (2 ^ k : Int) ∣ c - 1 →
      (TercerCaso (2 ^ k * n) c ↔ ¬ ((n : Int) ∣ c - 1))) ∧
    (∀ n a : Nat, EsRango (4 * n) a → 1 ≤ a → (4 : Int) ∣ fib (2 * a - 1) - 1) ∧
    (∀ k n a : Nat, 3 ≤ k → Nat.Coprime (2 ^ k) n → EsRango (2 ^ k * n) a →
      1 ≤ a →
      (TercerCaso (2 ^ k * n) (fib (2 * a - 1)) ↔
        (¬ 2 ∣ (a / alfaTorre 2 k) ∨ ¬ ((n : Int) ∣ fib (2 * a - 1) - 1)))) ∧
    (¬ TercerCaso 6 (fib (2 * 6 - 1))) ∧
    TercerCaso 8 (fib (2 * 3 - 1)) ∧
    TercerCaso 12 (fib (2 * 6 - 1)) ∧
    TercerCaso 20 (fib (2 * 15 - 1)) ∧
    TercerCaso 24 (fib (2 * 6 - 1)) ∧
    TercerCaso 30 (fib (2 * 30 - 1)) ∧
    TercerCaso 48 (fib (2 * 6 - 1)) :=
  ⟨fun u v c => reduccion_bloque_inputente u v c,
   fun u v c => reduccion_bloque_sub u v c,
   fun k n c => tercer_caso_bloque_sub k n c,
   cuatro_dvd_escalar,
   fun k n a => tercer_caso_torre k n a,
   seis_no_es_tercero, ocho_tercero, doce_tercero, veinte_tercero,
   veinticuatro_tercero, treinta_tercero, cuarenta_y_ocho_tercero⟩

end TercerCasoCompletoH123b
