import FormalizacionMonotile.Topologia.CentralizadorSpectreSucesionConoPellH42

/-!
# CayleyHamiltonSpectreNaturalidadConoPellH43

H42 identifico `specM` con la multiplicacion por `mu = 2 + sqrt3` y probo que
centraliza `D12`.  H43 cierra el frente algebraico del Spectre:

* **Polinomio caracteristico doble.**  `specM` satisface
  `t^2 - 4t + 1 = 0`, luego su polinomio caracteristico es
  `(t^2 - 4t + 1)^2 = t^4 - 8t^3 + 18t^2 - 8t + 1`; se verifica
  Cayley-Hamilton y la factorizacion exacta.
* **Traza y norma.**  `specM^n = (a_n - 2 b_n) I + b_n specM`, de donde
  `tr(specM^n) = 4 a_n`, la recurrencia `t_{n+2} = 4 t_{n+1} - t_n`,
  `det(specM) = 1`, `det(specM^n) = 1` y
  `specM^T G_H specM = 7 G_H + 12 G_K`.
* **Naturalidad del cono.**  El signo `Phi(alpha,beta)` actua sobre el cono
  de un morfismo de cadenas, con formulas exactas para `conoD1`, `conoD2`,
  inclusiones y conectores; en la diagonal es un morfismo de cadenas.
* **Pell-3 e indices.**  La ecuacion `a_n^2 - 3 b_n^2 = 1`, las leyes de
  duplicacion y las identidades de indice impar
  `b_{2n+1} = b_{n+1}^2 - b_n^2`,
  `a_{2n+1} = a_{n+1} a_n + 3 b_{n+1} b_n`.  Se refuta formalmente la
  identidad ingenua `b_{2n+1} = b_n^2 + b_{n+1}^2` con el contraejemplo
  `b_3 = 15 != 17 = b_1^2 + b_2^2`.

Todo es aritmetica exacta sobre `Int`; sin `sorry`, sin `native_decide`, sin
Mathlib y sin axiomas propios.
-/

namespace CayleyHamiltonSpectreNaturalidadConoPellH43

set_option maxHeartbeats 1000000

open AnomaliaCubicaHodgeNormaZ12H32
open ReticuloHermiticoConoDiferencialH39
open WeylA2DihedroD12PoincareH33
open InflacionSpectreZ12EulerHodgeH35
open Pell3CartanKillingSpectreH36
open DiedralD12ConectorConoAdicionSpectreH41
open CentralizadorSpectreSucesionConoPellH42
open UnificacionMaestraH40

/-! ## 1. Polinomio caracteristico doble de `M_Spec` -/

/-- Traza de una matriz `4 x 4`. -/
def trazaM4 (A : M4) : Int := A.a00 + A.a11 + A.a22 + A.a33

/-- Combinacion `u I + v M_Spec`, el anillo `Z[specM]`. -/
def combinacionM4 (u v : Int) : M4 :=
  sumaM4 (escalaM4 u idM4) (escalaM4 v specM)

/-- **Polinomio minimo del Spectre**: `M_Spec^2 = 4 M_Spec - I`. -/
theorem specM_cuadrado :
    mulM4 specM specM = combinacionM4 (-1) 4 := by
  decide

/-- Evaluacion del polinomio caracteristico
`t^4 - 8t^3 + 18t^2 - 8t + 1` en `M_Spec`. -/
def polinomioCaracteristicoM4 : M4 :=
  sumaM4
    (sumaM4
      (sumaM4
        (sumaM4 (potenciaM4 specM 4)
          (escalaM4 (-8) (potenciaM4 specM 3)))
        (escalaM4 18 (potenciaM4 specM 2)))
      (escalaM4 (-8) specM))
    idM4

/-- **Cayley-Hamilton para el Spectre**:
`M_Spec^4 - 8 M_Spec^3 + 18 M_Spec^2 - 8 M_Spec + I = 0`. -/
theorem cayley_hamilton_spectre :
    polinomioCaracteristicoM4 = ceroM4 := by
  decide

/-- **Factorizacion del polinomio caracteristico**:
`t^4 - 8t^3 + 18t^2 - 8t + 1 = (t^2 - 4t + 1)^2`. -/
theorem chi_factorizado (t : Int) :
    t * t * t * t - 8 * (t * t * t) + 18 * (t * t) - 8 * t + 1 =
      (t * t - 4 * t + 1) * (t * t - 4 * t + 1) := by
  grind

/-- Producto por la combinacion `u I + v M_Spec`: cierre del anillo. -/
theorem mul_specM_combinacion (u v : Int) :
    mulM4 specM (combinacionM4 u v) = combinacionM4 (-v) (u + 4 * v) := by
  simp [combinacionM4, sumaM4, escalaM4, mulM4, idM4, specM]
  grind

/-! ## 2. Potencias, traza y determinante -/

/-- **Forma normal de las potencias**:
`M_Spec^n = (a_n - 2 b_n) I + b_n M_Spec`. -/
theorem potencia_specM_forma (n : Nat) :
    potenciaM4 specM n =
      combinacionM4 ((parMu n).1 - 2 * (parMu n).2) ((parMu n).2) := by
  induction n with
  | zero => decide
  | succ n ih =>
      show mulM4 specM (potenciaM4 specM n) =
        combinacionM4 ((parMu (n + 1)).1 - 2 * (parMu (n + 1)).2)
          ((parMu (n + 1)).2)
      rw [ih, mul_specM_combinacion]
      have h1 : (parMu (n + 1)).1 - 2 * (parMu (n + 1)).2 =
          -((parMu n).2) := by
        rw [parMu_succ]
        omega
      have h2 : (parMu (n + 1)).2 =
          ((parMu n).1 - 2 * (parMu n).2) + 4 * ((parMu n).2) := by
        rw [parMu_succ]
        omega
      rw [h1, h2]

/-- Traza de la combinacion `u I + v M_Spec`. -/
theorem traza_combinacion (u v : Int) :    trazaM4 (combinacionM4 u v) = 4 * u + 8 * v := by
  simp [trazaM4, combinacionM4, sumaM4, escalaM4, idM4, specM]
  grind

/-- **Traza de las potencias**: `tr(M_Spec^n) = 4 a_n`. -/
theorem traza_potencia_specM (n : Nat) :
    trazaM4 (potenciaM4 specM n) = 4 * (parMu n).1 := by
  rw [potencia_specM_forma, traza_combinacion]
  grind

/-- **Paso doble de `parMu`**: `p_{n+2} = 4 p_{n+1} - p_n`. -/
theorem parMu_dos_pasos (n : Nat) :
    parMu (n + 2) =
      (4 * (parMu (n + 1)).1 - (parMu n).1,
       4 * (parMu (n + 1)).2 - (parMu n).2) := by
  rw [show n + 2 = (n + 1) + 1 by omega, parMu_succ, parMu_succ]
  simp
  constructor <;> omega

/-- Recurrencia de la traza: `t_{n+2} = 4 t_{n+1} - t_n`. -/
theorem traza_specM_recurrencia (n : Nat) :
    trazaM4 (potenciaM4 specM (n + 2)) =
      4 * trazaM4 (potenciaM4 specM (n + 1)) -
        trazaM4 (potenciaM4 specM n) := by
  rw [traza_potencia_specM, traza_potencia_specM, traza_potencia_specM,
      parMu_dos_pasos]
  omega

/-- **Determinante de la combinacion**:
`det(u I + v M_Spec) = (u^2 + 4uv + v^2)^2`. -/
theorem det_combinacion (u v : Int) :
    detM4 (combinacionM4 u v) =
      (u * u + 4 * u * v + v * v) * (u * u + 4 * u * v + v * v) := by
  simp [detM4, det3, combinacionM4, sumaM4, escalaM4, idM4, specM]
  grind

/-- **El Spectre es unimodular**: `det(M_Spec) = 1`. -/
theorem determinante_spectre_uno : detM4 specM = 1 := by
  decide

/-- **Todas las potencias son unimodulares**: `det(M_Spec^n) = 1`. -/
theorem determinante_potencia_spectre (n : Nat) :
    detM4 (potenciaM4 specM n) = 1 := by
  rw [potencia_specM_forma, det_combinacion]
  have h : ((parMu n).1 - 2 * (parMu n).2) *
        ((parMu n).1 - 2 * (parMu n).2) +
      4 * ((parMu n).1 - 2 * (parMu n).2) * ((parMu n).2) +
      ((parMu n).2) * ((parMu n).2) =
      (parMu n).1 * (parMu n).1 -
        3 * ((parMu n).2 * (parMu n).2) := by
    grind
  rw [h, pell3_invariante_inflacion n]
  decide

/-- **Norma espectral**: `M_Spec^T G_H M_Spec = 7 G_H + 12 G_K`. -/
theorem norma_espectral_gram :
    mulM4 (mulM4 (transposeM4 specM) GH) specM =
      sumaM4 (escalaM4 7 GH) (escalaM4 12 GK) := by
  decide

/-- **Traza y norma del Spectre**, empaquetadas:
`tr(M_Spec^n) = 4 a_n` para todo `n` y la identidad de Gram. -/
theorem traza_y_norma_spectre :
    (∀ n : Nat, trazaM4 (potenciaM4 specM n) = 4 * (parMu n).1) ∧
    mulM4 (mulM4 (transposeM4 specM) GH) specM =
      sumaM4 (escalaM4 7 GH) (escalaM4 12 GK) :=
  ⟨traza_potencia_specM, norma_espectral_gram⟩

/-! ## 3. Naturalidad del cono: el signo `Phi(alpha,beta)` -/

/-- Signo entero `+1` (true) o `-1` (false). -/
def signo : Bool → Int
  | false => -1
  | true => 1

/-- **Automorfismo de signo del cono**: escala el sumando `D` por `alpha` y
el sumando `C` por `beta`, con `alpha, beta` signos. -/
def Phi (alpha beta : Bool) (p : Int × Int) : Int × Int :=
  (signo alpha * p.1, signo beta * p.2)

/-- Una aplicacion aditiva es lineal para los signos. -/
theorem aditivo_escala_signo (g : Int → Int)
    (hg : ∀ x y : Int, g (x + y) = g x + g y) (s : Bool) (x : Int) :
    g (signo s * x) = signo s * g x := by
  cases s with
  | false =>
      simp only [signo]
      show g (-1 * x) = -1 * g x
      rw [show (-1 : Int) * x = -x by omega,
          show (-1 : Int) * g x = -g x by omega]
      exact aditivo_neg g hg x
  | true =>
      simp only [signo]
      rw [show (1 : Int) * x = x by omega,
          show (1 : Int) * g x = g x by omega]

/-- **Formula del primer diferencial del cono bajo `Phi`**. -/
theorem phi_conoD1 (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (alpha beta : Bool) (p : Int × Int) :
    conoD1 C D f (Phi alpha beta p) =
      signo alpha * D.d1 p.1 + signo beta * f.f0 p.2 := by
  obtain ⟨d, c⟩ := p
  show D.d1 (signo alpha * d) + f.f0 (signo beta * c) =
    signo alpha * D.d1 d + signo beta * f.f0 c
  rw [aditivo_escala_signo D.d1 D.d1_add alpha d,
      aditivo_escala_signo f.f0 f.f0_add beta c]

/-- **Formula del segundo diferencial del cono bajo `Phi`**. -/
theorem phi_conoD2 (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (alpha beta : Bool) (p : Int × Int) :
    conoD2 C D f (Phi alpha beta p) =
      (signo alpha * D.d2 p.1 + signo beta * f.f1 p.2,
       -(signo beta * C.d1 p.2)) := by
  obtain ⟨d, c⟩ := p
  show (D.d2 (signo alpha * d) + f.f1 (signo beta * c),
        -(C.d1 (signo beta * c))) =
    (signo alpha * D.d2 d + signo beta * f.f1 c,
      -(signo beta * C.d1 c))
  rw [aditivo_escala_signo D.d2 D.d2_add alpha d,
      aditivo_escala_signo f.f1 f.f1_add beta c,
      aditivo_escala_signo C.d1 C.d1_add beta c]

/-- **`Phi` diagonal es un morfismo de cadenas del cono**. -/
theorem phi_diagonal_diferencial (C D : Complejo3Int)
    (f : AplicacionCadena3 C D) (s : Bool) (p : Int × Int) :
    conoD1 C D f (Phi s s p) = signo s * conoD1 C D f p ∧
    conoD2 C D f (Phi s s p) = Phi s s (conoD2 C D f p) := by
  constructor
  · rw [phi_conoD1]
    show signo s * D.d1 p.1 + signo s * f.f0 p.2 =
      signo s * (D.d1 p.1 + f.f0 p.2)
    grind
  · apply Prod.ext
    · rw [phi_conoD2]
      show signo s * D.d2 p.1 + signo s * f.f1 p.2 =
        signo s * (D.d2 p.1 + f.f1 p.2)
      grind
    · rw [phi_conoD2]
      change -(signo s * C.d1 p.2) = signo s * (-(C.d1 p.2))
      cases s <;> simp [signo]

/-- **Naturalidad en las inclusiones**: el primer sumando se escala por
`alpha`; el segundo, que entra en la ranura `D`, tambien. -/
theorem phi_inclusion (alpha beta : Bool) (y z : Int) :
    Phi alpha beta (inclusion1 y) = inclusion1 (signo alpha * y) ∧
    Phi alpha beta (inclusion2 z) = inclusion2 (signo alpha * z) := by
  constructor <;> simp [Phi, inclusion1, inclusion2]

/-- **Naturalidad en los conectores**: el conector lee el sumando `C`,
luego escala por `beta`. -/
theorem phi_conector (alpha beta : Bool) (p : Int × Int) :
    conector1 (Phi alpha beta p) = signo beta * conector1 p ∧
    conector2 (Phi alpha beta p) = signo beta * conector2 p := by
  constructor <;> simp [Phi, conector1, conector2]

/-- **Naturalidad completa del cono** bajo el signo `Phi(alpha,beta)`:
diferenciales, diagonal, inclusiones y conectores. -/
theorem naturalidad_phi_cono (C D : Complejo3Int)
    (f : AplicacionCadena3 C D) :
    (∀ (alpha beta : Bool) (p : Int × Int),
        conoD1 C D f (Phi alpha beta p) =
          signo alpha * D.d1 p.1 + signo beta * f.f0 p.2) ∧
    (∀ (alpha beta : Bool) (p : Int × Int),
        conoD2 C D f (Phi alpha beta p) =
          (signo alpha * D.d2 p.1 + signo beta * f.f1 p.2,
           -(signo beta * C.d1 p.2))) ∧
    (∀ (s : Bool) (p : Int × Int),
        conoD1 C D f (Phi s s p) = signo s * conoD1 C D f p ∧
        conoD2 C D f (Phi s s p) = Phi s s (conoD2 C D f p)) ∧
    (∀ (alpha beta : Bool) (y z : Int),
        Phi alpha beta (inclusion1 y) = inclusion1 (signo alpha * y) ∧
        Phi alpha beta (inclusion2 z) = inclusion2 (signo alpha * z)) ∧
    (∀ (alpha beta : Bool) (p : Int × Int),
        conector1 (Phi alpha beta p) = signo beta * conector1 p ∧
        conector2 (Phi alpha beta p) = signo beta * conector2 p) :=
  ⟨phi_conoD1 C D f, phi_conoD2 C D f, phi_diagonal_diferencial C D f,
   phi_inclusion, phi_conector⟩

/-! ## 4. Pell-3: ecuacion, duplicacion e indices impares -/

/-- **Ecuacion de Pell-3**: `a_n^2 - 3 b_n^2 = 1`. -/
theorem ecuacion_pell3 (n : Nat) :
    (parMu n).1 * (parMu n).1 -
      3 * ((parMu n).2 * (parMu n).2) = 1 :=
  pell3_invariante_inflacion n

/-- **Suma de cuadrados de indice par**:
`a_{2n} = a_n^2 + 3 b_n^2`. -/
theorem pell3_indice_par_suma_cuadrados (n : Nat) :
    (parMu (2 * n)).1 =
      (parMu n).1 * (parMu n).1 +
        3 * ((parMu n).2 * (parMu n).2) :=
  (pell_duplicacion n).2.1

/-- **Producto doble de indice par**: `b_{2n} = 2 a_n b_n`. -/
theorem pell3_indice_par_producto (n : Nat) :
    (parMu (2 * n)).2 = 2 * ((parMu n).1 * (parMu n).2) :=
  (pell_duplicacion n).2.2

/-- **Suma de productos de indice impar**:
`a_{2n+1} = a_{n+1} a_n + 3 b_{n+1} b_n`. -/
theorem pell3_indice_impar_productos (n : Nat) :
    (parMu (2 * n + 1)).1 =
      (parMu (n + 1)).1 * (parMu n).1 +
        3 * ((parMu (n + 1)).2 * (parMu n).2) := by
  have h := pell_adicion (n + 1) n
  rw [show n + 1 + n = 2 * n + 1 by omega] at h
  exact h.1

/-- **Diferencia de cuadrados de indice impar**:
`b_{2n+1} = b_{n+1}^2 - b_n^2`. -/
theorem pell3_indice_impar_diferencia_cuadrados (n : Nat) :
    (parMu (2 * n + 1)).2 =
      (parMu (n + 1)).2 * (parMu (n + 1)).2 -
        (parMu n).2 * (parMu n).2 := by
  have h := pell_adicion (n + 1) n
  rw [show n + 1 + n = 2 * n + 1 by omega] at h
  rw [h.2, parMu_succ]
  grind

/-- La ecuacion de Pell-3 tambien vale en indice impar. -/
theorem pell3_indice_impar_norma (n : Nat) :
    (parMu (2 * n + 1)).1 * (parMu (2 * n + 1)).1 -
      3 * ((parMu (2 * n + 1)).2 * (parMu (2 * n + 1)).2) = 1 :=
  pell3_invariante_inflacion (2 * n + 1)

/-- **La identidad ingenua es falsa**: `b_3 = 15` frente a
`b_1^2 + b_2^2 = 1 + 16 = 17`. -/
theorem identidad_ingenua_falsa :
    ¬ ((parMu 3).2 = (parMu 1).2 * (parMu 1).2 +
      (parMu 2).2 * (parMu 2).2) := by
  decide

end CayleyHamiltonSpectreNaturalidadConoPellH43
