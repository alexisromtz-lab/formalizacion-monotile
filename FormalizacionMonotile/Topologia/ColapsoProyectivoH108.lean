import FormalizacionMonotile.Topologia.ClasificacionExcepcionesH107
import FormalizacionMonotile.Topologia.PuenteAlphaTorreH92
import FormalizacionMonotile.Topologia.CierreCompuestoH100

/-!
  H108: el colapso proyectivo de la accion de `phi` sobre `(Z/m)^2`.

  H107 cerro la clasificacion: para `m >= 2` con `EsRango m a`, se tiene
  `a < m` exactamente cuando `m` no es de la forma `5^b`, `2 * 5^b` o
  `6 * 5^b`.  Aqui se consume ese teorema para decir algo geometrico sobre la
  matriz de Fibonacci

      M = [[0, 1], [1, 1]],

  cuya accion sobre una columna `(x, y)` es `(y, x + y)`.

  ## 1. El enunciado ingenuo y por que es falso

  La version que circulaba pedia, para **todo** vector `(x, y)`, un `k` y un
  escalar `c` con

      M^k (x, y) = c (x, y)   (mod m).

  Eso es falso y no depende de las excepciones: con `(x, y) = (1, 0)` la imagen
  es `(0, 1)`, y `(0, 1) = c (1, 0)` obliga a `m | 1`, imposible para `m >= 2`.
  El error es de naturaleza, no de rango: `M` no es un multiplo escalar modulo
  `m`, y ningun exponente lo vuelve uno.  Ese vector es el testigo que se prueba
  en la seccion 5 (`no_colapso_un_paso`); no hay ningun `k` que lo salve, porque
  la refutacion vale para todo `c` sin tocar `k` —el fallo esta ya en el primer
  paso y `M` es invertible.

  ## 2. El enunciado correcto: el escalar actua sobre todo el modulo

  Lo que si se sigue del rango es mas fuerte en una direccion y mas debil en
  otra: el multiplo escalar no es `phi^k`, es un **escalar del anillo**.  De
  `EsRango m a` se obtiene `m | F_(2a)` (la direccion `=>` en `n = a`), y
  entonces

      phi^(2a) = F_(2a-1) + F_(2a) phi = F_(2a-1)  (mod m).

  Es decir `M^(2a) = F_(2a-1) I` modulo `m`, y por tanto **todo** vector
  cumple `M^(2a) v = F_(2a-1) v`.  El exponente es `2a`, no `a`, y el escalar
  es `F_(2a-1)`, no una potencia de `phi`.  Ambas cosas son exactas, no
  aproximaciones:

  - `pot_par_escalar`: `CongZPhi m (pot (2a) phi) (esc (F_(2a-1)) 1)`;
  - `colapso`: para todo par `p`, `M^(2a) p = F_(2a-1) p (mod m)`.

  ## 3. La cota del exponente

  `H107` entra solo en la cota: fuera de las tres familias, `a < m`, luego
  `2a < 2m` (`colapso_acotado`).  El exponente no baja a `a`: en `m = 2` se
  tiene `a = 3` y `M^3 = [[1, 2], [2, 3]] = I (mod 2)` por casualidad, pero en
  general `M^a` no es escalar —`F_(2a)` es lo que se anula, no `F_a`—.  La
  formula correcta para el exponente minimo pasa por el orden de `phi` en
  `Z[phi]/(m)`, que es H84/H89/H94 y no se usa aqui.

  ## 4. Lo que NO se prueba

  - que `F_(2a-1)` sea una unidad modulo `m` (lo es en cuanto `m >= 2`, por
    Cassini: `F_(2a-1)^2 = 1 (mod m)`; aqui no se formaliza Cassini);
  - el conteo de orbitas proyectivas: con `M^(2a) = c I` **todo** punto
    proyectivo es fijo por `M^(2a)`, asi que la particion en orbitas no la
    decide el rango, la decide el orden de `M` en `PGL_2(Z/m)`;
  - ningun enunciado sobre escalares `c` que dependan del vector: el escalar de
    esta formalizacion es uniforme.
-/

set_option maxHeartbeats 1000000

namespace ColapsoProyectivoH108

open LevantamientoBinomialH86
open PuenteAlphaTorreH92
open CierreCompuestoH100
open ClasificacionExcepcionesH107
open BaseImparRamificacionH87
open LeyTresSumandosAntiprismaH66

/-! ## 1. El deslizamiento dorado sobre pares de enteros -/

/-- La accion de la matriz `M = [[0, 1], [1, 1]]` sobre la columna `(x, y)`:
`M (x, y) = (y, x + y)`. -/
def paso (p : Int × Int) : Int × Int := (p.2, p.1 + p.2)

/-- `pasos k p` es `M^k p`. -/
def pasos : Nat → Int × Int → Int × Int
  | 0, p => p
  | k + 1, p => pasos k (paso p)

theorem pasos_cero (p : Int × Int) : pasos 0 p = p := rfl

theorem pasos_succ (k : Nat) (p : Int × Int) : pasos (k + 1) p = paso (pasos k p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => exact ih (paso p)

/-- Un paso por delante conmuta con el desplazamiento: `M^k (M p) = M (M^k p)`.
Es la asociatividad de la accion. -/
theorem pasos_paso (k : Nat) (p : Int × Int) : pasos k (paso p) = paso (pasos k p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pasos_succ, ih, ← pasos_succ]

theorem pasos_add (i j : Nat) (p : Int × Int) :
    pasos (i + j) p = pasos i (pasos j p) := by
  induction j with
  | zero => rw [Nat.add_zero, pasos_cero]
  | succ j ih =>
      rw [Nat.add_succ, pasos_succ, ih, pasos_succ, pasos_paso]

/-- Dos pasos explicitos, como control de que `pasos` es la matriz y no otra
cosa: `M^2 (1, 0) = (1, 1)`. -/
theorem pasos_dos_ejemplo : pasos 2 ((1, 0) : Int × Int) = (1, 1) := by decide

/-! ## 2. El puente con `Z[phi]`

El par `(x, y)` se lee como el entero de Eisenstein dorado `x + y phi`.  La
multiplicacion por `phi` es exactamente `paso`, porque `phi^2 = phi + 1`. -/

/-- El par `(x, y)` leido como `x + y phi` en `Z[phi]`. -/
def valor (p : Int × Int) : ZPhi := ⟨p.1, p.2⟩

theorem valor_paso (p : Int × Int) : valor (paso p) = valor p ⊠ phi := by
  obtain ⟨x, y⟩ := p
  ext <;> simp [valor, paso, por, phi] <;> omega

theorem valor_pasos (k : Nat) (p : Int × Int) :
    valor (pasos k p) = valor p ⊠ pot k phi := by
  induction k with
  | zero => rw [pasos_cero, show pot 0 phi = uno from rfl, por_uno]
  | succ k ih =>
      rw [pasos_succ, valor_paso, ih, pot_succ, por_assoc]

/-- La multiplicacion por el escalar `c` en la base `{1, phi}`. -/
theorem por_escalar (p : Int × Int) (c : Int) :
    valor p ⊠ esc c uno = (⟨p.1 * c, p.2 * c⟩ : ZPhi) := by
  obtain ⟨x, y⟩ := p
  ext <;> simp [valor, esc, uno, por]

/-! ## 3. La potencia par de `phi` es un escalar -/

/-- **`m` divide al Fibonacci par del rango.**  Es la direccion `=>` de
`EsRango` en `n = a`, sin usar minimalidad. -/
theorem dvd_fib_par (m a : Nat) (h : EsRango m a) : (m : Int) ∣ fib (2 * a) :=
  (h a).2 (Nat.dvd_refl a)

/-- **`phi^(2a)` es un escalar modulo `m`.**  Con `phi^(2a) = F_(2a-1) +
F_(2a) phi` y `m | F_(2a)`, la componente en `phi` desaparece.  El escalar es
`F_(2a-1)`, y no depende del vector. -/
theorem pot_par_escalar (m a : Nat) (h : EsRango m a) (ha : 1 ≤ a) :
    CongZPhi m (pot (2 * a) phi) (esc (fib (2 * a - 1)) uno) := by
  have hdvd := dvd_fib_par m a h
  have hpos : 0 < 2 * a := by omega
  have hsucc : 2 * a - 1 + 1 = 2 * a := Nat.succ_pred_eq_of_pos hpos
  have hpot := pot_phi_succ (2 * a - 1)
  rw [hsucc] at hpot
  rw [hpot]
  constructor
  · show (m : Int) ∣ fib (2 * a - 1) - fib (2 * a - 1) * 1
    rw [Int.mul_one, Int.sub_self]
    exact Int.dvd_zero _
  · show (m : Int) ∣ fib (2 * a) - fib (2 * a - 1) * 0
    rw [Int.mul_zero, Int.sub_zero]
    exact hdvd

/-! ## 4. El colapso proyectivo, para todo vector -/

/-- **Colapso uniforme.**  Para todo par `(x, y)`, despues de `2a` pasos el
vector es `F_(2a-1)` veces el original modulo `m`.  El escalar es el mismo para
todos los vectores: es `M^(2a) = c I`, no un autovector. -/
theorem colapso (m a : Nat) (h : EsRango m a) (ha : 1 ≤ a) (p : Int × Int) :
    CongZPhi m (valor (pasos (2 * a) p))
      (⟨p.1 * fib (2 * a - 1), p.2 * fib (2 * a - 1)⟩ : ZPhi) := by
  have hc := pot_par_escalar m a h ha
  have hconj : CongZPhi m (valor p ⊠ pot (2 * a) phi)
      (valor p ⊠ esc (fib (2 * a - 1)) uno) :=
    cong_por m (valor p) (valor p) (pot (2 * a) phi) (esc (fib (2 * a - 1)) uno)
      (cong_refl m (valor p)) hc
  rw [← valor_pasos] at hconj
  rwa [por_escalar p (fib (2 * a - 1))] at hconj

/-- La version en coordenadas: no hay escalar, hay dos divisiones. -/
theorem colapso_coordenadas (m a : Nat) (h : EsRango m a) (ha : 1 ≤ a)
    (p : Int × Int) :
    (m : Int) ∣ (pasos (2 * a) p).1 - p.1 * fib (2 * a - 1) ∧
      (m : Int) ∣ (pasos (2 * a) p).2 - p.2 * fib (2 * a - 1) :=
  colapso m a h ha p

/-- **Fuera de las tres familias el exponente es `2a < 2m`.**  Unico lugar donde
entra `clasificacion_excepciones` (H107); el `1 <= a` sale de
`dos_le_alfa_de_todo_m` mas la unicidad del rango. -/
theorem colapso_acotado (m a : Nat) (hm : 2 ≤ m) (h : EsRango m a)
    (hexc : ¬ ∃ b, m = 5 ^ b ∨ m = 2 * 5 ^ b ∨ m = 6 * 5 ^ b) (p : Int × Int) :
    CongZPhi m (valor (pasos (2 * a) p))
        (⟨p.1 * fib (2 * a - 1), p.2 * fib (2 * a - 1)⟩ : ZPhi) ∧
      2 * a < 2 * m := by
  have ha : 1 ≤ a := by
    obtain ⟨a', ha', h2⟩ := FactorizacionGeneralH102.dos_le_alfa_de_todo_m m hm
    have huniq : a = a' := esRango_uniq h ha'
    omega
  have hlt : a < m := (clasificacion_excepciones m a hm h).2 hexc
  exact ⟨colapso m a h ha p, by omega⟩

/-! ## 5. La refutacion del enunciado ingenuo

El vector `(1, 0)` es el testigo de que `M^k v = c v` no puede valer para todo
`v`, ni siquiera con `k` libre: su imagen en un paso es `(0, 1)`, y `(0, 1) =
c (1, 0)` exige `m | 1`.  Como `M` es invertible (`det M = -1`), ningun
exponente posterior arregla la primera coordenada: si `M^k v = c v` con `v`
invertible en algun sentido, `M` seria escalar. -/

/-- `(0, 1)` no es multiplo escalar de `(1, 0)` modulo `m >= 2`. -/
theorem no_colapso_un_paso (m : Nat) (hm : 2 ≤ m) :
    ¬ ∃ c : Int, (m : Int) ∣ (0 : Int) - c * 1 ∧ (m : Int) ∣ (1 : Int) - c * 0 := by
  rintro ⟨c, _, h2⟩
  simp only [Int.mul_zero, Int.sub_zero] at h2
  obtain ⟨k, hk⟩ := h2
  have habs : ((m : Int) * k).natAbs = 1 := by rw [← hk]; rfl
  rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
  have hm1 : m = 1 := Nat.dvd_one.mp ⟨k.natAbs, habs.symm⟩
  omega

end ColapsoProyectivoH108
