import FormalizacionMonotile.Topologia.CorrimientoPotenciasH85

/-!
  H86: el levantamiento binomial — de donde salen `hesc` y la meseta 2-adica.

  H84 y H85 dejaron la torre del periodo como aritmetica de `Nat`: la escalera
  `ord (k+1) = q * ord k`, el umbral `k0` y la altura `c` entran como hipotesis
  y el corrimiento de la potencia es `vq q l`.  Falta el origen de esas
  hipotesis, y ese origen es el anillo `Z[phi]/(q^k)` con `phi^2 = phi + 1`, no
  `Nat`.  Este modulo trae el anillo a kernel por primera vez.

  ## 1. El anillo

  `ZPhi` es el par `re + im * phi` con `phi^2 = phi + 1`.  La multiplicacion es
  el producto de Gaussianos retorcido por la relacion:

      (a + b phi)(c + d phi) = (ac + bd) + (ad + bc + bd) phi

  La congruencia `CongZPhi m x y` es la divisibilidad de las dos componentes de
  `x - y` por `m`, que en el anillo es `m` dividiendo a `x - y`.  Todas las
  cuentas son de `Int`: cero `Float`, cero `Nat` disfrazado.

  ## 2. La potencia desplazada

  El unico hecho de anillo que la torre necesita es que al elevar a `q` un
  elemento de la forma `1 + q^k * alpha` solo sobrevive el termino lineal:

      (1 + q^k alpha)^q = 1 + q^(k+1) alpha + q^(2k) * T(q)

  con `T(q)` entero en el anillo.  No hace falta el binomio explicito ni la
  primalidad de `q`: el desarrollo `(1 + x)^j = 1 + j x + x^2 * b_j` se lleva
  por induccion con `b_j` existencial (`pot_desplazado`), y en `j = q` el error
  es `x^2 * b_q = q^(2k) * alpha^2 * b_q`.  Para `k >= 2` se tiene `2k >= k+2`
  y el error es divisible por `q^(k+2)`: de ahi `levantamiento_alto`, que vale
  para todo `q >= 2` sin hipotesis de primalidad.

  En `k = 1` el error solo aporta `q^2` y el levantamiento falla justo cuando
  `q` no divide al coeficiente del termino cuadratico.  Para primos impares
  `q | C(q,2)` y el paso sigue siendo exacto; el caso que rompe es `q = 2`,
  donde `C(2,2) = 1` es impar.  Eso es la meseta 2-adica de H81: hay `k0 = 3`.

  ## 3. La obstruccion Artin-Schreier en `q = 2`

  En `k = 1` la identidad es exacta y sin coeficientes que estimar:

      (1 + 2 alpha)^2 = 1 + 4 (alpha + alpha^2)

  El termino `4 (alpha + alpha^2)` es divisible por `8` exactamente cuando las
  dos componentes de `alpha + alpha^2` son pares, y eso ocurre exactamente
  cuando `alpha.im` es par.  Si lo es, el cuadrado ya es `1 (mod 8)` y la
  valoracion no sube en `k = 1 -> 2`; el elemento queda plano un peldano mas y
  la escalera arranca en `k0 = 3`.  Si no lo es, el cuadrado es `5 (mod 8)` y
  sube enseguida: `k0 = 1`.  Es el polinomio `X + X^2` de la 2-adica: sus
  raices son los dos elementos de `F_2` dentro de `F_4 = ZPhi/(2)`, y solo las
  clases de `alpha` con `im` par caen en ellas.

  ## Lo que estos teoremas son y lo que no son

  Son cuentas exactas en el anillo: desarrollo de la potencia, congruencia y
  paridad.  Lo que no se demuestra aqui es que el orden del grupo de unidades
  de `Z[phi]/(q^k)` siga la escalera — eso entra en H84 como `hesc` y sigue
  siendo medicion (`scripts/universalidad_h81.py`) — ni la ramificacion
  `5 = (2 phi - 1)^2`, que fija `c_5 = 1` y es el siguiente corte.  El caso
  `k = 1` para primos impares queda fuera por el coeficiente `C(q,2)`; en `q`
  impar `q | C(q,2)` y el argumento de `levantamiento_alto` se traslada con el
  termino cuadratico contado, mientras que en `q = 2` no hay tal termino que
  matar y por eso hay meseta.

  El falsador que acompaño esta formalizacion (modelo exacto de `ZPhi` modulo
  `q^k`, enteros puros, efimero y no versionado) midio las dos mitades:

  - `q = 2`: los `16` residuos de `alpha` modulo `4` cumplen
    `(1 + 2 alpha)^2 = 1 + 4 (alpha + alpha^2)` exacto, y `(1 + 2 alpha)^2 = 1
    (mod 8)` ocurre exactamente cuando `alpha.im` es par — la meseta;
  - `q = 5`, ramificado: en las `20` unidades de `Z[phi]/(5)`, `5` divide al
    orden exactamente cuando la componente en `2 phi - 1` no es nula, que es la
    forma medida de `c_5 = 1`.

  Ambas: CONFIRMADA, cero discrepancias.
-/

set_option maxHeartbeats 1000000

namespace LevantamientoBinomialH86

/-! ## 1. El anillo `Z[phi]` -/

/-- Los enteros de `Q(sqrt 5)`: `re + im * phi` con `phi^2 = phi + 1`. -/
structure ZPhi where
  re : Int
  im : Int
deriving DecidableEq, Repr

@[ext] theorem ZPhi.ext {x y : ZPhi} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x
  cases y
  simp_all

def cero : ZPhi := ⟨0, 0⟩

def uno : ZPhi := ⟨1, 0⟩

/-- `phi` es la raiz de `X^2 = X + 1`. -/
def phi : ZPhi := ⟨0, 1⟩

def mas (x y : ZPhi) : ZPhi := ⟨x.re + y.re, x.im + y.im⟩

/-- El producto: `(a + b phi)(c + d phi) = (ac + bd) + (ad + bc + bd) phi`. -/
def por (x y : ZPhi) : ZPhi :=
  ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩

/-- La multiplicacion por un entero. -/
def esc (n : Int) (x : ZPhi) : ZPhi := ⟨n * x.re, n * x.im⟩

/-- El cuadrado. -/
def cuad (x : ZPhi) : ZPhi := por x x

infixl:70 " ⊠ " => por
infixl:65 " ⊞ " => mas

/-- Congruencia modulo `m`: las dos componentes de `x - y` son multiplos de `m`. -/
abbrev CongZPhi (m : Nat) (x y : ZPhi) : Prop :=
  (m : Int) ∣ x.re - y.re ∧ (m : Int) ∣ x.im - y.im

/-- Normalizador: despliega las operaciones, distribuye y cierra con `omega`.
Las identidades de anillo son lineales en los monomios de las componentes, asi
que `omega` las cierra en cuanto `simp` las deja con los mismos atomos. -/
macro "zphi" : tactic =>
  `(tactic|
    (ext <;>
      simp only [por, mas, esc, cuad, uno, cero, Int.mul_add, Int.add_mul,
        Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.mul_one, Int.one_mul,
        Int.mul_zero, Int.zero_mul, Int.add_assoc, Int.add_comm, Int.add_left_comm,
        Int.add_zero, Int.zero_add] <;>
      omega))

/-! ### 1.1 Las leyes del anillo -/

theorem mas_comm (x y : ZPhi) : x ⊞ y = y ⊞ x := by zphi

theorem mas_assoc (x y z : ZPhi) : (x ⊞ y) ⊞ z = x ⊞ (y ⊞ z) := by zphi

theorem mas_cero (x : ZPhi) : x ⊞ cero = x := by zphi

theorem cero_mas (x : ZPhi) : cero ⊞ x = x := by zphi

theorem por_comm (x y : ZPhi) : x ⊠ y = y ⊠ x := by zphi

theorem por_assoc (x y z : ZPhi) : (x ⊠ y) ⊠ z = x ⊠ (y ⊠ z) := by zphi

theorem por_mas (x y z : ZPhi) : x ⊠ (y ⊞ z) = (x ⊠ y) ⊞ (x ⊠ z) := by zphi

theorem mas_por (x y z : ZPhi) : (x ⊞ y) ⊠ z = (x ⊠ z) ⊞ (y ⊠ z) := by zphi

theorem por_uno (x : ZPhi) : x ⊠ uno = x := by zphi

theorem uno_por (x : ZPhi) : uno ⊠ x = x := by zphi

theorem por_cero (x : ZPhi) : x ⊠ cero = cero := by zphi

/-- Cierra una igualdad que solo reordena sumas: despliega `⊞` componente a
componente y deja los productos como atomos, asi que `omega` solo ve una
combinacion lineal y no tiene que normalizar monomios. -/
macro "mas_ac" : tactic =>
  `(tactic| (ext <;> simp only [mas, cuad] <;> omega))

/-- Normalizador para una igualdad de `Int` que sale de un calculo de
componentes: despliega, distribuye y cierra con `omega`. -/
macro "int_ring" : tactic =>
  `(tactic|
    (simp only [por, mas, esc, cuad, uno, cero, Int.mul_add, Int.add_mul,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.mul_one, Int.one_mul,
      Int.mul_zero, Int.zero_mul, Int.add_assoc, Int.add_comm, Int.add_left_comm,
      Int.add_zero, Int.zero_add] <;>
    omega))

theorem cero_por (x : ZPhi) : cero ⊠ x = cero := by zphi

/-! ### 1.2 La multiplicacion por enteros -/

theorem esc_mas (m : Int) (x y : ZPhi) : esc m (x ⊞ y) = esc m x ⊞ esc m y := by zphi

theorem esc_por (m : Int) (x y : ZPhi) : esc m (x ⊠ y) = esc m x ⊠ y := by zphi

theorem esc_comp (m n : Int) (x : ZPhi) : esc m (esc n x) = esc (m * n) x := by zphi

theorem esc_uno (x : ZPhi) : esc 1 x = x := by zphi

theorem esc_cero (x : ZPhi) : esc 0 x = cero := by zphi

theorem esc_por_esc (m n : Int) (x y : ZPhi) :
    esc m x ⊠ esc n y = esc (m * n) (x ⊠ y) := by zphi

theorem mas_esc (m n : Int) (x : ZPhi) : esc m x ⊞ esc n x = esc (m + n) x := by zphi

theorem esc_uno_por (m : Int) (x : ZPhi) : esc m x = x ⊠ esc m uno := by zphi

theorem dos_esc (x : ZPhi) : x ⊞ x = esc 2 x := by zphi

/-! ## 2. La potencia y su desplazamiento -/

/-- `pot j x` es `x` elevado a `j` en el anillo. -/
def pot : Nat → ZPhi → ZPhi
  | 0, _ => uno
  | n + 1, x => por (pot n x) x

theorem pot_succ (n : Nat) (x : ZPhi) : pot (n + 1) x = pot n x ⊠ x := rfl

theorem pot_uno (x : ZPhi) : pot 1 x = x := by
  show por (pot 0 x) x = x
  exact uno_por x

theorem pot_dos (x : ZPhi) : pot 2 x = cuad x := by
  show por (pot 1 x) x = por x x
  rw [pot_uno]

/-- **El cuadrado de una suma con `1`.**  `(1 + x)^2 = 1 + x + x + x^2`, sin
coeficientes que estimar: es la identidad que en `x = q^k alpha` da el termino
lineal `2 q^k alpha` de la medicion. -/
theorem cuad_suma (x : ZPhi) : cuad (uno ⊞ x) = (uno ⊞ (x ⊞ x)) ⊞ cuad x := by zphi

/-- La potencia de un multiplo escalar: `(s x)^2 = s^2 x^2`. -/
theorem cuad_esc (s : Int) (x : ZPhi) : cuad (esc s x) = esc (s * s) (cuad x) := by
  show esc s x ⊠ esc s x = esc (s * s) (por x x)
  rw [esc_por_esc]

/-- **El cuadrado desplazado.**  `(1 + s alpha)^2 = 1 + 2 s alpha + s^2 alpha^2`.
Es la forma del cuadrado que usan los dos regimenes: con `s = 2^k` y `k >= 2` el
termino `s^2` ya es divisible por `2^(k+2)`, y con `s = 2` es el termino
cuadratico que decide la meseta. -/
theorem cuadrado_desplazado (s : Int) (alpha : ZPhi) :
    cuad (uno ⊞ esc s alpha) = (uno ⊞ esc (s + s) alpha) ⊞ esc (s * s) (cuad alpha) := by
  zphi

/-- **El paso inductivo del desplazamiento.**  Multiplicar `1 + j x + x^2 b` por
`1 + x` da `1 + (j+1) x + x^2 b'` con `b' = b + j + x b`: el coeficiente de
`x^2` no se calcula, solo se acumula. -/
theorem paso_binomial (j : Nat) (x b : ZPhi) :
    ((uno ⊞ esc (↑j) x) ⊞ (cuad x ⊠ b)) ⊠ (uno ⊞ x) =
      (((uno ⊞ (esc (↑j) x ⊞ x)) ⊞ ((x ⊠ x) ⊠ esc (↑j) uno)) ⊞ (cuad x ⊠ b))
        ⊞ (cuad x ⊠ (b ⊠ x)) := by
  rw [mas_por (uno ⊞ esc (↑j) x) (cuad x ⊠ b) (uno ⊞ x)]
  rw [por_mas (uno ⊞ esc (↑j) x) uno x]
  rw [por_mas (cuad x ⊠ b) uno x]
  rw [por_uno (uno ⊞ esc (↑j) x), por_uno (cuad x ⊠ b)]
  rw [mas_por uno (esc (↑j) x) x]
  rw [uno_por x]
  rw [por_assoc (cuad x) b x]
  rw [← esc_por (↑j) x x]
  rw [esc_uno_por (↑j) (por x x)]
  mas_ac

/-- **La potencia generica con el termino cuadratico aparte.**  Para todo `j`
existe `b` con `(1 + x)^j = 1 + j x + x^2 b`.  No se calcula `b` — que seria
`C(j,2) x^2 + ...` — porque para la torre basta con que exista: el error es
siempre un multiplo de `x^2`, y en `x = q^k alpha` eso es `q^(2k)`. -/
theorem pot_desplazado (j : Nat) (x : ZPhi) :
    ∃ b : ZPhi, pot j (uno ⊞ x) = (uno ⊞ esc (↑j) x) ⊞ (cuad x ⊠ b) := by
  induction j with
  | zero =>
      refine ⟨cero, ?_⟩
      show uno = (uno ⊞ esc (0 : Int) x) ⊞ (cuad x ⊠ cero)
      simp only [esc_cero, mas_cero, por_cero]
  | succ j ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨(esc (↑j) uno ⊞ b) ⊞ (b ⊠ x), ?_⟩
      rw [pot_succ, hb, paso_binomial]
      rw [show (↑(j + 1) : Int) = ↑j + 1 from by omega]
      rw [show esc (↑j) x ⊞ x = esc (↑j + 1) x from by
        rw [← mas_esc (↑j) 1 x, esc_uno]]
      rw [por_mas, por_mas]
      mas_ac

/-! ## 3. La congruencia y el levantamiento -/

/-- Congruencia y suma: sumar algo congruente con `0` no cambia la clase. -/
theorem cong_mas_der (m : Nat) (x y : ZPhi) :
    CongZPhi m (x ⊞ y) x ↔ CongZPhi m y cero := by
  constructor
  · rintro ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩
    exact ⟨⟨c1, by simp only [mas, cero] at h1 ⊢; omega⟩,
      ⟨c2, by simp only [mas, cero] at h2 ⊢; omega⟩⟩
  · rintro ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩
    exact ⟨⟨c1, by simp only [mas, cero] at h1 ⊢; omega⟩,
      ⟨c2, by simp only [mas, cero] at h2 ⊢; omega⟩⟩

/-- Un multiplo escalar de un multiplo de `m` es congruente con `0`. -/
theorem cong_esc_cero (m : Nat) (s : Int) (z : ZPhi) (h : (m : Int) ∣ s) :
    CongZPhi m (esc s z) cero := by
  obtain ⟨c, hc⟩ := h
  refine ⟨⟨c * z.re, ?_⟩, ⟨c * z.im, ?_⟩⟩
  · show s * z.re - 0 = (m : Int) * (c * z.re)
    rw [hc, Int.mul_assoc]
    simp only [Int.sub_zero]
  · show s * z.im - 0 = (m : Int) * (c * z.im)
    rw [hc, Int.mul_assoc]
    simp only [Int.sub_zero]

/-- **El levantamiento, para todo `q` y `k >= 2`.**  Si `x = q^k alpha`, entonces
`(1 + x)^q = 1 + q x + x^2 b`, y `x^2 = q^(2k) (alpha^2 b)` es divisible por
`q^(k+2)` porque `2k >= k + 2`.  No se usa la primalidad de `q` ni el valor de
`b`: el error es siempre un multiplo de `x^2`. -/
theorem levantamiento_alto (q k : Nat) (hk : 2 ≤ k) (alpha : ZPhi) :
    CongZPhi (q ^ (k + 2)) (pot q (uno ⊞ esc ((q : Int) ^ k) alpha))
      (uno ⊞ esc ((q : Int) ^ (k + 1)) alpha) := by
  obtain ⟨b, hb⟩ := pot_desplazado q (esc ((q : Int) ^ k) alpha)
  have h1 : esc (↑q) (esc ((q : Int) ^ k) alpha) = esc ((q : Int) ^ (k + 1)) alpha := by
    rw [esc_comp, Int.mul_comm (↑q) ((q : Int) ^ k), ← Int.pow_succ]
  have h2 : cuad (esc ((q : Int) ^ k) alpha) =
      esc (((q : Int) ^ k) * ((q : Int) ^ k)) (cuad alpha) := cuad_esc _ _
  have h3 : ((q : Int) ^ k) * ((q : Int) ^ k) = (q : Int) ^ (2 * k) := by
    rw [← Int.pow_add]
    congr 1
    omega
  have hdiv : ((q : Int) ^ (k + 2)) ∣ ((q : Int) ^ (2 * k)) :=
    ⟨(q : Int) ^ (2 * k - (k + 2)), by
      rw [← Int.pow_add]
      congr 1
      omega⟩
  rw [hb, h1, h2, h3]
  rw [cong_mas_der]
  rw [← esc_por]
  exact cong_esc_cero (q ^ (k + 2)) ((q : Int) ^ (2 * k)) (cuad alpha ⊠ b) hdiv

/-- **El caso `q = 2`.**  El cuadrado de un elemento de la forma `1 + 2^k alpha`
ya es `1 + 2^(k+1) alpha` modulo `2^(k+2)` en cuanto `k >= 2`: dos peldanos de
torre bastan para que el termino cuadratico `2^(2k)` desaparezca. -/
theorem levantamiento_dos_alto (k : Nat) (hk : 2 ≤ k) (alpha : ZPhi) :
    CongZPhi (2 ^ (k + 2)) (cuad (uno ⊞ esc ((2 : Int) ^ k) alpha))
      (uno ⊞ esc ((2 : Int) ^ (k + 1)) alpha) := by
  have h := levantamiento_alto 2 k hk alpha
  rwa [pot_dos] at h

/-! ## 4. La obstruccion Artin-Schreier en `q = 2` -/

/-- **El cuadrado en `k = 1`, exacto.**  `(1 + 2 alpha)^2 = 1 + 4 (alpha + alpha^2)`,
sin aproximacion: el termino cuadratico es exactamente el que decide si el
escalon `k = 1 -> 2` sube o se queda plano. -/
theorem artin_schreier_dos (alpha : ZPhi) :
    cuad (uno ⊞ esc 2 alpha) = uno ⊞ esc 4 (alpha ⊞ cuad alpha) := by
  rw [cuadrado_desplazado]
  rw [show (2 + 2 : Int) = 4 from by omega, show (2 * 2 : Int) = 4 from by omega]
  rw [esc_mas]
  mas_ac

/-- El producto de dos enteros consecutivos es par. -/
theorem dos_dvd_mul_succ (n : Int) : (2 : Int) ∣ n * (n + 1) := by
  by_cases h : (2 : Int) ∣ n
  · obtain ⟨k, hk⟩ := h
    exact ⟨k * (n + 1), by rw [hk, Int.mul_assoc]⟩
  · have hmod : n % 2 ≠ 0 := fun h0 => h (Int.dvd_iff_emod_eq_zero.mpr h0)
    have hlt : n % 2 < 2 := Int.emod_lt_of_pos n (by omega)
    have hnn : 0 ≤ n % 2 := Int.emod_nonneg n (by omega)
    have hon : n % 2 = 1 := by omega
    have hdec : n = 2 * (n / 2) + 1 := by
      have := Int.emod_add_mul_ediv n 2
      omega
    refine ⟨n * (n / 2 + 1), ?_⟩
    have hstep : n + 1 = 2 * (n / 2 + 1) := by rw [hdec]; omega
    rw [hstep, Int.mul_comm n (2 * (n / 2 + 1)), Int.mul_assoc,
      Int.mul_comm (n / 2 + 1) n]

/-- `n` y `n^2` tienen la misma paridad. -/
theorem dos_dvd_cuadrado (n : Int) : (2 : Int) ∣ n * n ↔ (2 : Int) ∣ n := by
  constructor
  · intro h
    have h1 : (2 : Int) ∣ n * n - n := by
      have h2 := dos_dvd_mul_succ (n - 1)
      rwa [Int.sub_add_cancel, Int.sub_mul, Int.one_mul] at h2
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := h1
    exact ⟨a - b, by omega⟩
  · rintro ⟨c, hc⟩
    exact ⟨c * n, by rw [hc, Int.mul_assoc]⟩

/-- Si `2` ya divide a `x`, la paridad de `x + y` es la de `y`. -/
theorem dos_dvd_add_izq (x y : Int) (h : (2 : Int) ∣ x) :
    (2 : Int) ∣ x + y ↔ (2 : Int) ∣ y := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := h
    exact ⟨b - a, by omega⟩
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := h
    exact ⟨a + b, by omega⟩

/-- La parte imaginaria de `alpha + alpha^2` es siempre par: es
`alpha.im (alpha.im + 1) + 2 alpha.re alpha.im`, y los dos sumandos son pares. -/
theorem im_artin_schreier (alpha : ZPhi) : (2 : Int) ∣ (alpha ⊞ cuad alpha).im := by
  have hsq : (alpha ⊞ cuad alpha).im =
      alpha.im * (alpha.im + 1) + alpha.re * alpha.im + alpha.re * alpha.im := by int_ring
  rw [hsq]
  obtain ⟨a, ha⟩ := dos_dvd_mul_succ alpha.im
  exact ⟨a + alpha.re * alpha.im, by omega⟩

theorem cero_re : cero.re = 0 := rfl

theorem cero_im : cero.im = 0 := rfl

/-- El `2` de `Nat` y el `2` de `Int` son el mismo termino. -/
theorem dos_nat : ((2 : Nat) : Int) = (2 : Int) := rfl

/-- La parte real de `alpha + alpha^2` es par exactamente cuando `alpha.im` lo
es.  Es `alpha.im^2 + alpha.re (alpha.re + 1)`: el sumando de `alpha.re` es
siempre par y solo queda la paridad de `alpha.im`. -/
theorem re_artin_schreier (alpha : ZPhi) :
    (2 : Int) ∣ (alpha ⊞ cuad alpha).re ↔ (2 : Int) ∣ alpha.im := by
  have hre : (alpha ⊞ cuad alpha).re =
      alpha.im * alpha.im + alpha.re * (alpha.re + 1) := by int_ring
  rw [hre]
  rw [show alpha.im * alpha.im + alpha.re * (alpha.re + 1) =
      alpha.re * (alpha.re + 1) + alpha.im * alpha.im from by omega]
  rw [dos_dvd_add_izq (alpha.re * (alpha.re + 1)) (alpha.im * alpha.im)
    (dos_dvd_mul_succ alpha.re)]
  exact dos_dvd_cuadrado alpha.im

/-- Dividir por `4` la congruencia: `8` divide a `4 z` exactamente cuando `2`
divide a `z`. -/
theorem cong_cuatro_ocho (z : ZPhi) : CongZPhi 8 (esc 4 z) cero ↔ CongZPhi 2 z cero := by
  constructor
  · rintro ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩
    refine ⟨⟨c1, ?_⟩, ⟨c2, ?_⟩⟩ <;>
      simp only [esc, cero, Int.sub_zero] at h1 h2 ⊢ <;> omega
  · rintro ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩
    refine ⟨⟨c1, ?_⟩, ⟨c2, ?_⟩⟩ <;>
      simp only [esc, cero, Int.sub_zero] at h1 h2 ⊢ <;> omega

/-- **La meseta 2-adica.**  El cuadrado de `1 + 2 alpha` es `1` modulo `8`
exactamente cuando `alpha.im` es par.  Si lo es, la valoracion no sube en
`k = 1 -> 2` y la escalera se retrasa hasta `k0 = 3`; si no, sube de inmediato
(`k0 = 1`). -/
theorem meseta_ocho (alpha : ZPhi) :
    CongZPhi 8 (cuad (uno ⊞ esc 2 alpha)) uno ↔ (2 : Int) ∣ alpha.im := by
  rw [artin_schreier_dos]
  rw [cong_mas_der 8 uno (esc 4 (alpha ⊞ cuad alpha))]
  rw [cong_cuatro_ocho]
  have hz : CongZPhi 2 (alpha ⊞ cuad alpha) cero ↔
      (2 : Int) ∣ (alpha ⊞ cuad alpha).re ∧ (2 : Int) ∣ (alpha ⊞ cuad alpha).im := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa only [dos_nat, cero_re, Int.sub_zero] using h1,
        by simpa only [dos_nat, cero_im, Int.sub_zero] using h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa only [dos_nat, cero_re, Int.sub_zero] using h1,
        by simpa only [dos_nat, cero_im, Int.sub_zero] using h2⟩
  rw [hz, re_artin_schreier]
  exact ⟨fun h => h.1, fun h => ⟨h, im_artin_schreier alpha⟩⟩

/-- La clase `alpha = 1` — el elemento `3`, racional — cae en la meseta: su
cuadrado es `9 = 1 (mod 8)`. -/
theorem meseta_uno : CongZPhi 8 (cuad (uno ⊞ esc 2 uno)) uno := by
  rw [meseta_ocho]
  show (2 : Int) ∣ (0 : Int)
  exact ⟨0, rfl⟩

/-- La clase `alpha = phi` no cae en la meseta: `(1 + 2 phi)^2 = 5 (mod 8)`, asi
que la valoracion sube ya en `k = 1 -> 2`. -/
theorem no_meseta_phi : ¬ CongZPhi 8 (cuad (uno ⊞ esc 2 phi)) uno := by
  rw [meseta_ocho]
  show ¬ ((2 : Int) ∣ (1 : Int))
  intro h
  obtain ⟨c, hc⟩ := h
  omega

end LevantamientoBinomialH86
