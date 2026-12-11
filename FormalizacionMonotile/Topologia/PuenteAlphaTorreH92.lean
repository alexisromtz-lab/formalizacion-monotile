import FormalizacionMonotile.Topologia.CriterioNormaProfundidadH91
import FormalizacionMonotile.Topologia.RangoAparicionH72

/-!
  H92: el puente universal entre el rango de aparicion y la potencia de `phi`.

  H72 midio el periodo proyectivo de `N = M_phi^2` modulo `p` como el indice
  `n` con `p | F_(2n)`, y H86--H91 estudiaron el orden de `phi` en
  `Z[phi]/(q^k)`.  Los dos objetos son el mismo, pero la identificacion usual
  pasa por `sqrt 5` y por tanto exige `gcd(q, 5) = 1`.  Aqui se cierra el
  puente sin invertir `sqrt 5` y **sin excluir ningun modulo**:

      q | F_(2n)   <==>   phi^(4n) = 1  (mod q),        q >= 1 cualquiera.

  ## 1. La identidad en la base `1, phi`

  En `Z[phi]`, `phi^(n+1) = F_n + F_(n+1) phi`, y conjugando
  `phi'^(n+1) = F_(n+2) - F_(n+1) phi`.  Su diferencia tiene componentes
  `(-F_(n+1), 2 F_(n+1))`, es decir

      phi^(n+1) - phi'^(n+1) = F_(n+1) (2 phi - 1).

  Como `2 phi - 1` tiene segunda componente `2`, la division por `sqrt 5`
  desaparece.  La divisibilidad de las dos componentes de `F (2 phi - 1)` es
  exactamente `q | F`, tambien para `q = 2`: alli `q | 2 F` no implica `q | F`,
  pero la componente racional es `-F`, no una combinacion con `sqrt 5`, asi que
  el criterio no se degrada.

  ## 2. La potencia cuarta

  `phi phi' = -1`, luego `phi^(2n)` por su conjugado es `1` en todo nivel.
  Entonces

      phi^(4n) = phi^(2n) phi^(2n)
               = phi^(2n) (phi'^(2n) + F_(2n) (2 phi - 1))
               = 1 + phi^(2n) F_(2n) (2 phi - 1),

  y multiplicar por la unidad `phi^(2n)` —de inversa `phi'^(2n)`— conserva la
  divisibilidad por `q`.  El resultado es la equivalencia de arriba, sin casos
  especiales en `q = 2` ni en `q = 5`.  En particular `q = 5` entra: la
  ramificacion `5 = (2 phi - 1)^2` no afecta a la equivalencia, solo al tamano
  de `U(5)`, que sigue siendo medicion.

  ## 3. Lo que se gana y lo que no

  Lo que queda probado: el puente es una equivalencia exacta para **todo**
  modulo `q >= 1`, incluidos `q = 2` y `q = 5`; la potencia cuarta de `phi` es
  el testigo proyectivo de H72 (`puente_H72_H86`), y hay testigos `decide`
  para `q = 2`, `q = 5` y un negativo (`q = 2`, `n = 1`).

  Lo que **no** queda probado, y no se insinua:

  - que `alpha_(q^k) = ord_(q^k)(phi) / gcd(ord_(q^k)(phi), 4)`: la formula es
    correcta, pero exige la teoria de orden minimal de H84/H89 y no se usa aqui;
  - que `alpha_q | q - (5/q)` (la mitad aritmetica de H77): necesita el
    pequeno teorema de Fermat en `F_q` o reciprocidad cuadratica, que este
    toolchain sin Mathlib no trae; sigue siendo medicion;
  - el conteo `|U(q^k)|`: sigue fuera, como en H90 y H91.
-/

set_option maxHeartbeats 1000000

namespace PuenteAlphaTorreH92

open LevantamientoBinomialH86
open UnidadesNormaZPhiH90
open RangoAparicionH72
open LeyTresSumandosAntiprismaH66
open BaseImparRamificacionH87
open EscaleraImparH88

/-! ## 1. Potencias de `phi` y Fibonacci -/

/-- `phi^(n+1) = F_n + F_(n+1) phi`: la potencia dorada escrita en la base
`{1, phi}`.  Es la version en `ZPhi` de `parNu_form` de H71/H72. -/
theorem pot_phi_succ (n : Nat) :
    pot (n + 1) phi = (⟨fib n, fib (n + 1)⟩ : ZPhi) := by
  induction n with
  | zero =>
      rw [pot_uno]
      decide
  | succ n ih =>
      show por (pot (n + 1) phi) phi = (⟨fib (n + 1), fib (n + 2)⟩ : ZPhi)
      rw [ih]
      ext <;> simp [por, phi, fib_succ_succ] <;> omega

/-- `phi' = 1 - phi`, el conjugado de `phi` en la base `{1, phi}`. -/
theorem conj_phi : conj phi = (⟨1, -1⟩ : ZPhi) := by decide

/-- La conjugacion conmuta con las potencias. -/
theorem pot_conj (n : Nat) : pot n (conj phi) = conj (pot n phi) := by
  induction n with
  | zero =>
      rw [show pot 0 (conj phi) = uno from rfl,
        show pot 0 phi = uno from rfl, conj_uno]
  | succ n ih =>
      show por (pot n (conj phi)) (conj phi) = conj (por (pot n phi) phi)
      rw [ih, conj_por]

/-- `phi'^(n+1) = F_(n+2) - F_(n+1) phi`: el conjugado de `pot_phi_succ`. -/
theorem pot_conj_phi_succ (n : Nat) :
    pot (n + 1) (conj phi) = (⟨fib (n + 2), -fib (n + 1)⟩ : ZPhi) := by
  rw [pot_conj, pot_phi_succ]
  ext <;> simp [conj, fib_succ_succ] <;> omega

/-- La potencia de `phi` es multiplicativa en el exponente. -/
theorem pot_mul (m n : Nat) (x : ZPhi) :
    pot m x ⊠ pot n x = pot (m + n) x := by
  induction n with
  | zero =>
      rw [Nat.add_zero, show pot 0 x = uno from rfl, por_uno]
  | succ n ih =>
      rw [show pot (n + 1) x = pot n x ⊠ x from rfl]
      rw [← por_assoc, ih]
      rw [show m + (n + 1) = (m + n) + 1 from by omega]
      rfl

/-- La norma de una potencia es la potencia de la norma. -/
theorem norma_pot (n : Nat) (x : ZPhi) : norma (pot n x) = (norma x) ^ n := by
  induction n with
  | zero =>
      rw [show pot 0 x = uno from rfl, show norma uno = 1 from by decide,
        Int.pow_zero]
  | succ n ih =>
      rw [pot_succ, norma_mul, ih, Int.pow_succ]

/-- `(-1)^(2n) = 1`: la potencia de `phi` por su conjugado no depende del nivel
porque `N(phi) = -1` y el exponente es par. -/
theorem neg_uno_pot_dos (n : Nat) : (-1 : Int) ^ (2 * n) = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Nat.mul_succ, Int.pow_add, ih]
      decide

/-- **`phi^(2n)` por su conjugado es `1`.**  Es la unidad que permite cancelar
`phi^(2n)` modulo cualquier `q`, sin hipotesis sobre `q`. -/
theorem pot_dos_conj (n : Nat) :
    pot (2 * n) phi ⊠ pot (2 * n) (conj phi) = uno := by
  have hphi : norma phi = -1 := by decide
  rw [pot_conj, mul_conj, norma_pot, hphi, neg_uno_pot_dos n, esc_uno]

/-- `2 phi - 1`, la diferencia `phi - phi'`, con componentes `(-1, 2)` en la
base `{1, phi}`. -/
def dosPhiMenosUno : ZPhi := ⟨-1, 2⟩

/-- **La potencia como conjugada mas Fibonacci.**  Para todo `m`,

    `phi^m = phi'^m + F_m (2 phi - 1)`.

Es la forma aditiva de la identidad de Binet en la base `{1, phi}`, con `m = 0`
incluido (`F_0 = 0`). -/
theorem pot_phi_descomp (m : Nat) :
    pot m phi = pot m (conj phi) ⊞ esc (fib m) dosPhiMenosUno := by
  rcases m with _ | k
  · rw [show pot 0 phi = uno from rfl,
      show pot 0 (conj phi) = uno from rfl,
      show fib 0 = (0 : Int) from rfl,
      show esc (0 : Int) dosPhiMenosUno = cero from rfl,
      mas_cero]
  · rw [pot_phi_succ k, pot_conj_phi_succ k]
    ext <;> simp [mas, esc, dosPhiMenosUno, fib_succ_succ] <;> omega

/-! ## 2. El puente universal -/

/-- Las componentes de `F (2 phi - 1)` son `-F` y `2F`.  Por eso la condicion
`q | F` se lee en la primera componente, donde no hay factor `2` que estorbe:
esa es la razon de que `q = 2` no necesite un caso aparte. -/
theorem esc_dosPhiMenosUno (F : Int) :
    esc F dosPhiMenosUno = (⟨-F, F + F⟩ : ZPhi) := by
  ext <;> simp only [esc, dosPhiMenosUno] <;> omega

/-- `q` divide a `F_(2n)` si y solo si la diferencia de potencias conjugadas es
`0` modulo `q`. -/
theorem fib_iff_diferencia (q n : Nat) :
    (q : Int) ∣ fib (2 * n) ↔
      CongZPhi q (esc (fib (2 * n)) dosPhiMenosUno) cero := by
  constructor
  · intro h
    constructor
    · have h' : (q : Int) ∣ -(fib (2 * n)) := Int.dvd_neg.mpr h
      simpa [esc, dosPhiMenosUno, cero] using h'
    · have h2 : (q : Int) ∣ fib (2 * n) * 2 :=
        Int.dvd_mul_of_dvd_left (c := 2) h
      simpa [esc, dosPhiMenosUno, cero] using h2
  · rintro ⟨hre, _⟩
    have h' : (q : Int) ∣ -(fib (2 * n)) := by
      simpa [esc, dosPhiMenosUno, cero] using hre
    exact Int.dvd_neg.mp h'

/-- La descomposicion de `phi^(4n)`: `1` mas `phi^(2n)` por la diferencia de
potencias conjugadas.  Es la identidad de la introduccion, sin restas. -/
theorem pot_cuatro_descomp (n : Nat) :
    pot (4 * n) phi =
      uno ⊞ (pot (2 * n) phi ⊠ esc (fib (2 * n)) dosPhiMenosUno) := by
  calc pot (4 * n) phi
      = pot (2 * n) phi ⊠ pot (2 * n) phi := by
        rw [show 4 * n = 2 * n + 2 * n from by omega, ← pot_mul]
    _ = pot (2 * n) phi ⊠
          (pot (2 * n) (conj phi) ⊞ esc (fib (2 * n)) dosPhiMenosUno) := by
        rw [pot_phi_descomp]
    _ = (pot (2 * n) phi ⊠ pot (2 * n) (conj phi)) ⊞
          (pot (2 * n) phi ⊠ esc (fib (2 * n)) dosPhiMenosUno) :=
        por_mas _ _ _
    _ = uno ⊞
          (pot (2 * n) phi ⊠ esc (fib (2 * n)) dosPhiMenosUno) := by
        rw [pot_dos_conj]

/-- **El puente universal.**  Para todo `q >= 1` y todo `n`,

    `q | F_(2n)`  <==>  `phi^(4n) = 1 (mod q)`.

No se invierte `sqrt 5`, no se pide `gcd(q, 5) = 1` y no hay excepcion en
`q = 2`: la equivalencia vale en el nivel que se quiera, en particular en toda
la torre `q^k`. -/
theorem fib_iff_pot_cuatro (q n : Nat) :
    (q : Int) ∣ fib (2 * n) ↔ CongZPhi q (pot (4 * n) phi) uno := by
  constructor
  · intro hF
    have hD0 : CongZPhi q (esc (fib (2 * n)) dosPhiMenosUno) cero :=
      (fib_iff_diferencia q n).1 hF
    have hX : CongZPhi q
        (pot (2 * n) phi ⊠ esc (fib (2 * n)) dosPhiMenosUno) cero := by
      simpa [por_cero] using cong_por q (pot (2 * n) phi) (pot (2 * n) phi)
        (esc (fib (2 * n)) dosPhiMenosUno) cero (cong_refl q _) hD0
    have hsum := cong_mas q uno uno
      (pot (2 * n) phi ⊠ esc (fib (2 * n)) dosPhiMenosUno) cero
      (cong_refl q uno) hX
    rw [mas_cero] at hsum
    rwa [pot_cuatro_descomp]
  · intro hp
    have hX0 : CongZPhi q
        (pot (2 * n) phi ⊠ esc (fib (2 * n)) dosPhiMenosUno) cero := by
      have h' : CongZPhi q
          (uno ⊞ (pot (2 * n) phi ⊠ esc (fib (2 * n)) dosPhiMenosUno)) uno := by
        rwa [← pot_cuatro_descomp]
      exact (cong_mas_der q uno
        (pot (2 * n) phi ⊠ esc (fib (2 * n)) dosPhiMenosUno)).mp h'
    have hmul := cong_por q
      (pot (2 * n) (conj phi)) (pot (2 * n) (conj phi))
      (pot (2 * n) phi ⊠ esc (fib (2 * n)) dosPhiMenosUno) cero
      (cong_refl q _) hX0
    have hunit : pot (2 * n) (conj phi) ⊠ pot (2 * n) phi = uno := by
      rw [por_comm]
      exact pot_dos_conj n
    have hassoc : pot (2 * n) (conj phi) ⊠
        (pot (2 * n) phi ⊠ esc (fib (2 * n)) dosPhiMenosUno) =
          uno ⊠ esc (fib (2 * n)) dosPhiMenosUno := by
      rw [← por_assoc, hunit]
    rw [hassoc, uno_por] at hmul
    have hmul' : CongZPhi q (esc (fib (2 * n)) dosPhiMenosUno) cero := by
      simpa [por_cero] using hmul
    exact (fib_iff_diferencia q n).2 hmul'

/-- **El puente entre las dos islas.**  El periodo proyectivo de H72 —`p` divide
a `F_(2n)`— es exactamente `phi^(4n) = 1` en `Z[phi]/(p)`.  Es `fib_iff_pot_cuatro`
leido a traves de `proyectivo_iff_fib`, y vale para todo primo, incluidos `2` y
`5`, que H72 no excluia pero cuya separacion de casos ya no hace falta. -/
theorem puente_H72_H86 (p n : Nat) :
    EsProyectivoPhi p n ↔ CongZPhi p (pot (4 * n) phi) uno := by
  rw [proyectivo_iff_fib, ← Int.ofNat_dvd_left, fib_iff_pot_cuatro]

/-! ## 3. Testigos: `q = 2`, `q = 5` y un negativo -/

/-- `2 | F_6 = 8`, luego `phi^12 = 1` modulo `2`.  El caso `q = 2` entra sin
tocar la meseta de H86. -/
theorem puente_dos_seis : CongZPhi 2 (pot (4 * 3) phi) uno :=
  (fib_iff_pot_cuatro 2 3).1 (by decide)

/-- `5 | F_10 = 55`, luego `phi^20 = 1` modulo `5`.  El primo ramificado entra
sin invertir `2 phi - 1`. -/
theorem puente_cinco_diez : CongZPhi 5 (pot (4 * 5) phi) uno :=
  (fib_iff_pot_cuatro 5 5).1 (by decide)

/-- `2` no divide a `F_2 = 1`, luego `phi^4` no es `1` modulo `2`.  El puente
tambien es falso donde debe serlo. -/
theorem puente_dos_uno_neg : ¬ CongZPhi 2 (pot (4 * 1) phi) uno := by
  rw [← fib_iff_pot_cuatro 2 1]
  decide

end PuenteAlphaTorreH92
