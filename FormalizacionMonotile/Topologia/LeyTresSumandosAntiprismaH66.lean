/-
  H66: ley de tres sumandos del grupo critico, paridades de `b_m` y la
  escalera dorada del antiprisma.

  H65 cerro la ley de orden `tau(C_n [] K_2) = n (a_n - 1)` y refuto dos
  formas de grupo concretas (`n = 15` impar, `n = 6` par).  H66 sube al
  kernel la *razon* de esas refutaciones y abre un frente nuevo.

  ## 1. Por que fallaban las formas de dos sumandos

  Un primo `p` que divide a la vez a `c` y a `n` no puede vivir en dos
  factores.  El grupo real `Z/c + Z/c + Z/n` tiene `p`-rango `3`; la forma
  colapsada `Z/c + Z/(n c)` tiene `p`-rango `2`.  Esta es la obstruccion
  general (`rango_primo_comun`), de la que `n = 15` era solo el primer caso.

  ## 2. Los tres subcuerpos de `Q(zeta_12)` como filtros aritmeticos

  El cuerpo ciclotomico `Q(zeta_12)` tiene grupo de Galois `(Z/2)^2` y tres
  subcuerpos cuadraticos.  Su rango de unidades separa el unico grado de
  libertad continuo de los dos filtros de torsion:

  * `Q(sqrt 3)` (discriminante `+12`, rango de unidades `1`): la unidad
    fundamental `mu = 2 + sqrt 3` gobierna la escalera de Pell y la entropia
    `log mu` del prisma.  Es el grado de libertad hiperbolico.
  * `Q(i)` (discriminante `-4`, rango `0`): el primo `2` ramifica y produce
    el filtro `4 | n`.  Aqui se demuestra que `b_m` es par syss `m` es par,
    que es exactamente el corte entre `n = 2m` con `m` par o impar.
  * `Q(sqrt(-3))` (discriminante `-3`, rango `0`): el primo `3` ramifica y
    explica el factor `3` de `tau(2m) = 12 m b_m^2`; aqui se demuestra que
    `3` divide siempre a `a_(2m) - 1`.

  ## 3. La escalera dorada del antiprisma

  El antiprisma `A_n` (dos ciclos de `n` vertices unidos por un zigzag) tiene
  `4 n` aristas y es `4`-regular.  El certificado exacto comprueba
  `tau(A_n) = 2 n F_(2n)^2` para `3 <= n <= 40`.  La sucesion `F_(2n)` no
  obedece a la cuadratica de `mu` sino a la de `phi^2`: `x^2 - 3x + 1`, con
  traza `3` en lugar de `4`.  Aqui se formaliza esa segunda escalera.

  Todo lo demostrado es decidible en el kernel: no hay `sorry`, ni
  `native_decide`, ni axiomas propios.  La forma normal de Smith general y el
  teorema del arbol siguen en el certificado computacional.
-/
import FormalizacionMonotile.Topologia.PrismasDodecagonalH65

set_option maxHeartbeats 1000000

namespace LeyTresSumandosAntiprismaH66

open PrismasDodecagonalH65
open InflacionSpectreZ12EulerHodgeH35
open AsintoticaProfundidadYDominioFundamentalH64

/-! ## 1. Paridad de la parte irracional `b_m` y de la escalera `c_m`

  `b_m` es la coordenada irracional de `mu^m = a_m + b_m sqrt 3`.  Su paridad
  es la del indice: esto es lo que separa los dos regimenes del prisma par y,
  en la lectura de subcuerpos, es el filtro de `Q(i)`. -/

/-- **Paridad conjunta.**  `a_m` tiene la paridad opuesta a `m` y `b_m` la
misma.  La induccion necesita las dos coordenadas a la vez. -/
theorem paridad_parMu (m : Nat) :
    (parMu m).1 % 2 = (1 - (m : Int)) % 2 ∧
    (parMu m).2 % 2 = (m : Int) % 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
      rw [parMu_succ]
      constructor <;> omega

/-- **`b_m` tiene la paridad de `m`.** -/
theorem b_paridad (m : Nat) : (parMu m).2 % 2 = (m : Int) % 2 :=
  (paridad_parMu m).2

/-- Si `m` es impar, `b_m` es impar. -/
theorem cast_paridad (m : Nat) (h : m % 2 = 1) : (m : Int) % 2 = 1 := by
  omega

theorem b_impar_de_m_impar (m : Nat) (h : m % 2 = 1) :
    (parMu m).2 % 2 = 1 := by
  rw [b_paridad, cast_paridad m h]

/-- **El filtro `4 | n` visto en `b_m`:** `b_m` es par syss `m` es par. -/
theorem b_par_iff (m : Nat) : (parMu m).2 % 2 = 0 ↔ (m : Int) % 2 = 0 := by
  rw [b_paridad]

/-- **Reescritura del filtro:** `4` divide a `n = 2m` syss `b_m` es par. -/
theorem cuatro_dv_filtro (m : Nat) :
    (4 : Int) ∣ 2 * (m : Int) ↔ (parMu m).2 % 2 = 0 := by
  rw [b_paridad, Int.dvd_iff_emod_eq_zero]
  omega

/-- **La escalera `c_m` es siempre impar.**  Por eso los prismas impares no
tienen `2`-torsion en `c_m`: toda la `2`-torsion viene del factor `n`. -/
theorem escalera_impar (m : Nat) : escalera m % 2 = 1 := by
  have h1 := (paridad_parMu (m + 1)).2
  have h0 := (paridad_parMu m).2
  unfold escalera
  omega

/-- **El filtro de `Q(sqrt(-3))`:** `3` divide siempre a `a_(2m) - 1`.
Es el factor `3` de `tau(2m) = 12 m b_m^2`. -/
theorem tres_dvide_par (m : Nat) : (3 : Int) ∣ (parMu (2 * m)).1 - 1 := by
  rw [a_doble_menos_uno]
  exact ⟨2 * ((parMu m).2 * (parMu m).2), by grind⟩

/-! ## 2. Ley de tres sumandos: la obstruccion general

  El grupo real del prisma impar es `Z/c + Z/c + Z/n`.  Su forma normal de
  Smith es `Z/g + Z/c + Z/l` con `g = gcd(c,n)` y `l = lcm(c,n)`.  El orden
  se conserva (`g c l = c^2 n`), pero el numero de factores no: cualquier
  primo comun abre un tercer factor.  Aqui se demuestra la obstruccion sin
  teoria de grupos abstracta, contando rangos de torsion por un primo. -/

/-- **El orden del triple de Smith es el orden real:** `g c l = c^2 n`. -/
theorem tres_sumandos_orden (c n : Nat) :
    Nat.gcd c n * c * Nat.lcm c n = c * c * n := by
  have h : Nat.gcd c n * Nat.lcm c n = c * n := Nat.gcd_mul_lcm c n
  calc Nat.gcd c n * c * Nat.lcm c n
      = c * (Nat.gcd c n * Nat.lcm c n) := by grind
    _ = c * (c * n) := by rw [h]
    _ = c * c * n := by grind

/-- **La cadena de divisibilidad de Smith:** `g | c | l`. -/
theorem tres_sumandos_cadena (c n : Nat) :
    Nat.gcd c n ∣ c ∧ c ∣ Nat.lcm c n :=
  ⟨Nat.gcd_dvd_left c n, Nat.dvd_lcm_left c n⟩

/-- **Obstruccion de un primo comun.**  Si `p` divide a `c` y a `n`, el grupo
real de tres sumandos tiene `p`-rango `3`, mientras que la forma colapsada
`Z/c + Z/(n c)` tiene `p`-rango `2`.  No son isomorfos. -/
theorem rango_primo_comun (p c n : Int) (hc : p ∣ c) (hn : p ∣ n) :
    cuentaDivisores p [c, c, n] = 3 ∧
    cuentaDivisores p [c, n * c] = 2 := by
  have hnc : p ∣ n * c := by
    rcases hn with ⟨k, hk⟩
    exact ⟨k * c, by rw [hk, Int.mul_assoc]⟩
  constructor <;> simp [cuentaDivisores, hc, hn, hnc]

/-- Instancia `n = 15`: el primo `5` divide a `c_7 = 13775` y a `15`. -/
theorem refuta_quince :
    cuentaDivisores 5 [13775, 13775, 15] = 3 ∧
    cuentaDivisores 5 [13775, 15 * 13775] = 2 :=
  rango_primo_comun 5 13775 15 (by decide) (by decide)

/-- El triple de Smith de `n = 15` tiene el orden real:
`5 * 13775 * 41325 = 13775^2 * 15`. -/
theorem quince_orden_smith :
    (5 : Int) * 13775 * 41325 = 13775 * 13775 * 15 := by decide

/-- La cadena de Smith de `n = 15`: `5 | 13775 | 41325`. -/
theorem quince_cadena_smith :
    (5 : Int) ∣ 13775 ∧ (13775 : Int) ∣ 41325 := by decide

/-- **Obstruccion par general.**  Si `n = 2m` con `m` impar, la forma real
`[b_m, b_m, 12m]` tiene `2`-rango `1`, y la forma par ingenua
`[m, 2 b_m, 6 b_m]` tiene `2`-rango `2`.  Generaliza el contraejemplo `n = 6`
de H65 a todo el regimen `n = 2 (mod 4)`. -/
theorem dos_rango_par (m : Nat) (hm : m % 2 = 1) :
    cuentaDivisores 2 [(parMu m).2, (parMu m).2, 12 * (m : Int)] = 1 ∧
    cuentaDivisores 2 [(m : Int), 2 * (parMu m).2, 6 * (parMu m).2] = 2 := by
  have hb : (parMu m).2 % 2 = 1 := b_impar_de_m_impar m hm
  have hmodd : (m : Int) % 2 = 1 := cast_paridad m hm
  have hb2 : ¬ (2 : Int) ∣ (parMu m).2 := by
    intro hd
    have hz : (parMu m).2 % 2 = 0 := Int.emod_eq_zero_of_dvd hd
    omega
  have hm2 : ¬ (2 : Int) ∣ (m : Int) := by
    intro hd
    have hz : (m : Int) % 2 = 0 := Int.emod_eq_zero_of_dvd hd
    omega
  have h12 : (2 : Int) ∣ 12 * (m : Int) := ⟨6 * (m : Int), by grind⟩
  have h2b : (2 : Int) ∣ 2 * (parMu m).2 := ⟨(parMu m).2, by grind⟩
  have h6b : (2 : Int) ∣ 6 * (parMu m).2 := ⟨3 * (parMu m).2, by grind⟩
  constructor <;> simp [cuentaDivisores, hb2, hm2, h12, h2b, h6b]

/-- Instancia `n = 6`: la forma real `[15,15,36]` tiene `2`-rango `1`; la
forma ingenua `[3,30,90]` tiene `2`-rango `2`. -/
theorem refuta_seis :
    cuentaDivisores 2 [15, 15, 36] = 1 ∧
    cuentaDivisores 2 [3, 30, 90] = 2 :=
  dos_rango_par 3 (by decide)

/-! ## 3. Las resonancias reales: correccion de la lista propuesta

  Un primo comun a `c_m` y a `n = 2m+1` es lo que abre el tercer factor.
  Para `n <= 63` las resonancias verdaderas son `n = 15` (`g = 5`) y
  `n = 45` (`g = 5`); los valores `21, 33, 35, 51, 55, 63` que se habian
  propuesto como resonantes son en realidad coprimos. -/

/-- `n = 15` resuena: `gcd(c_7, 15) = 5`. -/
theorem quince_resuena : Int.gcd (escalera 7) 15 = 5 := by decide

/-- `n = 21` NO resuena: `gcd(c_10, 21) = 1`. -/
theorem veintiuno_no_resuena : Int.gcd (escalera 10) 21 = 1 := by decide

/-- `n = 33` NO resuena. -/
theorem treinta_y_tres_no_resuena : Int.gcd (escalera 16) 33 = 1 := by decide

/-- `n = 35` NO resuena. -/
theorem treinta_y_cinco_no_resuena : Int.gcd (escalera 17) 35 = 1 := by decide

/-- `n = 45` resuena: `gcd(c_22, 45) = 5`. -/
theorem cuarenta_y_cinco_resuena : Int.gcd (escalera 22) 45 = 5 := by decide

/-- `n = 51` NO resuena. -/
theorem cincuenta_y_uno_no_resuena : Int.gcd (escalera 25) 51 = 1 := by decide

/-- `n = 55` NO resuena. -/
theorem cincuenta_y_cinco_no_resuena : Int.gcd (escalera 27) 55 = 1 := by decide

/-- `n = 63` NO resuena. -/
theorem sesenta_y_tres_no_resuena : Int.gcd (escalera 31) 63 = 1 := by decide

/-! ## 4. La escalera dorada `F_(2n)` del antiprisma

  El antiprisma cambia la unidad fundamental: en lugar de `mu = 2 + sqrt 3`
  (traza `4`, ecuacion `x^2 - 4x + 1`) aparece `phi^2` (traza `3`, ecuacion
  `x^2 - 3x + 1`).  La sucesion `F_(2n)` es la escalera con esa traza. -/

/-- Fibonacci en `Int`, para evitar restas en `Nat`. -/
def fib : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

theorem fib_cero : fib 0 = 0 := rfl
theorem fib_uno : fib 1 = 1 := rfl

theorem fib_succ_succ (n : Nat) : fib (n + 2) = fib (n + 1) + fib n := rfl

/-- Identidad de cuatro pasos: `F_(k+4) = 3 F_(k+2) - F_k`. -/
theorem fib_desplaza (k : Nat) : fib (k + 4) = 3 * fib (k + 2) - fib k := by
  have h2 : fib (k + 2) = fib (k + 1) + fib k := rfl
  have h3 : fib (k + 3) = fib (k + 2) + fib (k + 1) := rfl
  have h4 : fib (k + 4) = fib (k + 3) + fib (k + 2) := rfl
  omega

/-- La escalera dorada: `G_n = F_(2n)`. -/
def dorado (n : Nat) : Int := fib (2 * n)

theorem dorado_cero : dorado 0 = 0 := rfl
theorem dorado_uno : dorado 1 = 1 := rfl

/-- **`G_n` obedece a `x^2 - 3x + 1`:** `G_(n+2) = 3 G_(n+1) - G_n`.  Es la
misma recurrencia de `phi^2 = (3 + sqrt 5)/2`, con traza `3` en vez de `4`. -/
theorem dorado_rec (n : Nat) :
    dorado (n + 2) = 3 * dorado (n + 1) - dorado n := by
  unfold dorado
  have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
  have h3 : 2 * (n + 2) = 2 * n + 4 := by omega
  rw [h3, h2]
  exact fib_desplaza (2 * n)

theorem dorado_dos : dorado 2 = 3 := by decide
theorem dorado_tres : dorado 3 = 8 := by decide
theorem dorado_cuatro : dorado 4 = 21 := by decide
theorem dorado_cinco : dorado 5 = 55 := by decide
theorem dorado_seis : dorado 6 = 144 := by decide

/-- El orden predicho del antiprisma: `2 n F_(2n)^2`. -/
def ordenAntiprisma (n : Nat) : Int := 2 * (n : Int) * dorado n * dorado n

/-- **El orden del antiprisma, valores certificados.**  El certificado exacto
comprueba `tau(A_n) = 2 n F_(2n)^2` para `3 <= n <= 40`.  Aqui se registran
los valores en el kernel. -/
theorem antiprisma_valores :
    ordenAntiprisma 3 = 384 ∧
    ordenAntiprisma 4 = 3528 ∧
    ordenAntiprisma 5 = 30250 ∧
    ordenAntiprisma 6 = 248832 ∧
    ordenAntiprisma 7 = 1989806 ∧
    ordenAntiprisma 8 = 15586704 := by
  decide

/-- **Contraste de las dos escaleras.**  El prisma itera `parMu` con la
recurrencia de traza `4` (`x^2 - 4x + 1`, unidad `mu = 2 + sqrt 3`); el
antiprisma itera `dorado` con la de traza `3` (`x^2 - 3x + 1`, unidad
`phi^2`, cuerpo `Q(sqrt 5)`).  Los dos coeficientes son exactamente las
trazas de las dos unidades fundamentales. -/
theorem dos_escaleras :
    (∀ n : Nat, dorado (n + 2) = 3 * dorado (n + 1) - dorado n) ∧
    (∀ n : Nat, parMu (n + 2) =
      (4 * (parMu (n + 1)).1 - (parMu n).1,
       4 * (parMu (n + 1)).2 - (parMu n).2)) :=
  ⟨dorado_rec, parMu_dos_pasos⟩

end LeyTresSumandosAntiprismaH66
