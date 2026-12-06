import FormalizacionMonotile.Topologia.InflacionSpectreZ12EulerHodgeH35

/-!
# Pell3CartanKillingSpectreH36

H35 metio `sqrt 3` y el factor de inflacion `mu = 2 + sqrt 3` en `Z[zeta12]` y
cerro el contorno inflado.  H36 enlaza esa aritmetica con dos estructuras que
estaban separadas:

* **Raiz ciclotomica del Spectre.**  La unidad fundamental
  `u = 1 + zeta12 = (1,1,0,0)` cumple
  `u^2 = zeta12 * mu` y `N(u) = 1`: es la raiz algebraica exacta del factor de
  inflacion salvo un giro elemental de `30` grados (`zeta12`).
* **Colapso de Pell-3.**  Para todo `a, b : Int`, el entero cuadratico real
  `realZ3 a b = a + b sqrt 3 = (a, 2b, 0, -b)` tiene proyeccion de Eisenstein
  `U = a^2 - 3 b^2`, `W = 0`, luego
  `N(a + b sqrt 3) = (a^2 - 3 b^2)^2`.  En particular las potencias
  `mu^n = a_n + b_n sqrt 3` recorren las soluciones de la ecuacion de Pell-3
  `a_n^2 - 3 b_n^2 = 1`.
* **Cartan `C_{A2}` y Killing de `sl3`.**  `C_{A2} = [[2,-1],[-1,2]]` tiene
  `det = 3 = (sqrt 3)^2`, su adjunta es `A_{A2} = [[2,1],[1,2]]` con
  `C A = 3 I`; en la base de pesos `m^T A_{A2} m = 3 m^T C^{-1} m = 2 Q(m)`,
  con `Q(m) = m1^2 + m1 m2 + m2^2`, y la forma de Killing es
  `B = 2 h^vee C = 6 C`.  La forma de Cartan y la de Killing son invariantes
  bajo las reflexiones `r1, r2` de la base de raices simples (contragredientes
  de `s2, s1` de H33), y la forma adjunta bajo `s1, s2` de la base de pesos.
* **Euler-Poincare en 4 y 5 terminos.**  La cancelacion alternante de rangos
  de borde se extiende a complejos exactos de `4` y `5` terminos sobre `Int`,
  y `det(M_Spec^n) = 1` para todo `n` (sustitucion unimodular).

Todo es aritmetica exacta sobre `Int`; sin `sorry`, sin `native_decide`, sin
Mathlib y sin axiomas propios.
-/

namespace Pell3CartanKillingSpectreH36

set_option maxRecDepth 100000

open AnomaliaCubicaHodgeNormaZ12H32
open WeylA2DihedroD12PoincareH33
open InflacionSpectreZ12EulerHodgeH35

/-! ## 1. La raiz ciclotomica del Spectre -/

/-- `zeta12` en la base `(1, x, x^2, x^3)`. -/
def zeta12Z : Z12 := (0, 1, 0, 0)

/-- Unidad fundamental del Spectre: `u = 1 + zeta12 = (1,1,0,0)`. -/
def uSpectre : Z12 := (1, 1, 0, 0)

/-- **Raiz ciclotomica del factor de inflacion**:
`(1 + zeta12)^2 = zeta12 * mu`, exacto en `Z[zeta12]`. -/
theorem uSpectre_cuadrado_rotado :
    mulZ12 uSpectre uSpectre = mulZ12 zeta12Z muSpectre := by
  decide

/-- **`u` es una unidad ciclotomica**: `N(1 + zeta12) = 1`. -/
theorem norma_uSpectre : normaPunto uSpectre = 1 := by
  decide

/-- **El giro `zeta12` tambien es unidad**: `N(zeta12) = 1`. -/
theorem norma_zeta12Z : normaPunto zeta12Z = 1 := by
  decide

/-! ## 2. Inmersion del entero cuadratico real y Pell-3 -/

/-- `a + b sqrt 3` dentro de `Z[zeta12]`, con `sqrt 3 = (0,2,0,-1)`. -/
def realZ3 (a b : Int) : Z12 := (a, 2 * b, 0, -b)

/-- **Proyeccion de Eisenstein de un entero cuadratico real**: `U = a^2 - 3b^2`
y `W = 0`. -/
theorem eisenstein_realZ3 (a b : Int) :
    U a (2 * b) 0 (-b) = a * a - 3 * (b * b) ∧ W a (2 * b) 0 (-b) = 0 := by
  unfold U W
  constructor <;> grind

/-- **Norma de Pell-3**: `N(a + b sqrt 3) = (a^2 - 3 b^2)^2`. -/
theorem norma_realZ3_pell (a b : Int) :
    normaPunto (realZ3 a b) =
      (a * a - 3 * (b * b)) * (a * a - 3 * (b * b)) := by
  obtain ⟨hU, hW⟩ := eisenstein_realZ3 a b
  unfold normaPunto normaZ12 normaOmega realZ3 at *
  rw [hU, hW]
  grind

/-- El elemento `mu^n` es el entero cuadratico real `a_n + b_n sqrt 3`. -/
theorem mu_potencia_es_realZ3 (n : Nat) :
    potenciaZ12 n muSpectre = realZ3 (parMu n).1 (parMu n).2 := by
  rw [potencia_mu_coordenadas]
  unfold realZ3
  grind

/-- **Identidad de Pell-3 para la sucesion del Spectre**:
`a_n^2 - 3 b_n^2 = 1` para todo `n : Nat`. -/
theorem pell3_invariante_inflacion (n : Nat) :
    (parMu n).1 * (parMu n).1 -
      3 * ((parMu n).2 * (parMu n).2) = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
      show (2 * (parMu n).1 + 3 * (parMu n).2) *
            (2 * (parMu n).1 + 3 * (parMu n).2) -
          3 * (((parMu n).1 + 2 * (parMu n).2) *
                ((parMu n).1 + 2 * (parMu n).2)) = 1
      grind

/-- **Coherencia**: la norma de `mu^n` es el cuadrado de la forma de Pell. -/
theorem norma_mu_potencia_pell (n : Nat) :
    normaPunto (potenciaZ12 n muSpectre) =
      ((parMu n).1 * (parMu n).1 -
        3 * ((parMu n).2 * (parMu n).2)) *
      ((parMu n).1 * (parMu n).1 -
        3 * ((parMu n).2 * (parMu n).2)) := by
  rw [mu_potencia_es_realZ3, norma_realZ3_pell]

/-- **El signo de Pell es `+1`, no `-1`**: la forma vale exactamente `1`. -/
theorem pell3_norma_uno (n : Nat) :
    normaPunto (potenciaZ12 n muSpectre) = 1 :=
  potencia_mu_norma n

/-- Primeras soluciones de Pell-3 generadas por el Spectre. -/
theorem pell3_primeras :
    ((parMu 0).1 * (parMu 0).1 - 3 * ((parMu 0).2 * (parMu 0).2) = 1) ∧
    ((parMu 1).1 * (parMu 1).1 - 3 * ((parMu 1).2 * (parMu 1).2) = 1) ∧
    ((parMu 2).1 * (parMu 2).1 - 3 * ((parMu 2).2 * (parMu 2).2) = 1) ∧
    ((parMu 3).1 * (parMu 3).1 - 3 * ((parMu 3).2 * (parMu 3).2) = 1) ∧
    ((parMu 4).1 * (parMu 4).1 - 3 * ((parMu 4).2 * (parMu 4).2) = 1) ∧
    ((parMu 5).1 * (parMu 5).1 - 3 * ((parMu 5).2 * (parMu 5).2) = 1) ∧
    ((parMu 6).1 * (parMu 6).1 - 3 * ((parMu 6).2 * (parMu 6).2) = 1) ∧
    ((parMu 7).1 * (parMu 7).1 - 3 * ((parMu 7).2 * (parMu 7).2) = 1) := by
  decide

/-! ## 3. Matriz de Cartan `C_{A2}` y forma de Killing de `sl3` -/

/-- Matriz de Cartan de `A2`: `[[2,-1],[-1,2]]`. -/
def cA2 : M2 := { a := 2, b := -1, c := -1, d := 2 }

/-- Adjunta de la matriz de Cartan: `3 C^{-1} = [[2,1],[1,2]]`. -/
def adjA2 : M2 := { a := 2, b := 1, c := 1, d := 2 }

/-- Forma de Killing de `sl3`: `B = 2 h^vee C = 6 C` con `h^vee = 3`. -/
def killingA2 : M2 := escalaM2 6 cA2

/-- Forma cuadratica de una matriz `2 x 2` en la base canonica, como suma de
monomios (sin productos anidados). -/
def formaCuadratica (A : M2) (m : Int × Int) : Int :=
  A.a * (m.1 * m.1) + A.b * (m.1 * m.2) +
    A.c * (m.2 * m.1) + A.d * (m.2 * m.2)

/-- Forma de Cartan `m^T C_{A2} m` en la base de raices simples. -/
def formaCartan (m : Int × Int) : Int := formaCuadratica cA2 m

/-- Forma de la adjunta `m^T A_{A2} m = 3 m^T C^{-1} m`, que es la forma de
`A2` en la base de pesos fundamentales. -/
def formaAdj (m : Int × Int) : Int := formaCuadratica adjA2 m

/-- Forma de Killing `m^T B_{Killing} m` en la base de raices simples. -/
def formaKilling (m : Int × Int) : Int := formaCuadratica killingA2 m

/-- Reflexion simple en la base de raices simples: `r1(m) = (m2 - m1, m2)`.
Es la contragrediente de `s2` de H33. -/
def r1 (m : Int × Int) : Int × Int := (m.2 - m.1, m.2)

/-- Reflexion simple en la base de raices simples: `r2(m) = (m1, m1 - m2)`.
Es la contragrediente de `s1` de H33. -/
def r2 (m : Int × Int) : Int × Int := (m.1, m.1 - m.2)

/-- **El discriminante de `A2` es `3`**, el mismo entero que `(sqrt 3)^2`. -/
theorem det_cA2 : detM2 cA2 = 3 := by
  decide

/-- **`det C_{A2} = s^2`**: el discriminante de Cartan y el cuadrado de `sqrt 3`
coinciden exactamente. -/
theorem det_cA2_es_raiz3 :
    detM2 cA2 = 3 ∧ mulZ12 raiz3Z12 raiz3Z12 = (3, 0, 0, 0) :=
  ⟨det_cA2, raiz3_cuadrado⟩

/-- **Identidad de adjuncion**: `C_{A2} A_{A2} = 3 I_2`. -/
theorem cA2_mul_adjA2 : mulM2 cA2 adjA2 = escalaM2 3 matId := by
  decide

/-- **`adj(C) = 3 C^{-1}`** y su determinante es `3`. -/
theorem det_adjA2 : detM2 adjA2 = 3 := by
  decide

/-- **Identidad Cartan-Eisenstein**: en la base de pesos,
`m^T A_{A2} m = 3 m^T C^{-1} m = 2 Q_{A2}(m)`, con
`Q_{A2}(m) = m1^2 + m1 m2 + m2^2`. -/
theorem cartan_eisenstein (m1 m2 : Int) :
    formaCuadratica adjA2 (m1, m2) = 2 * Q (m1, m2) := by
  unfold formaCuadratica adjA2 Q
  rw [Int.mul_add, Int.mul_add]
  grind

/-- La forma de la adjunta es `2Q`, sin desplegar `Q`. -/
theorem formaAdj_eq (m : Int × Int) : formaAdj m = 2 * Q m := by
  obtain ⟨m1, m2⟩ := m
  exact cartan_eisenstein m1 m2

/-- **La forma de Killing es seis veces la de Cartan**: `B = 2 h^vee C = 6 C`. -/
theorem killing_es_seis_cartan (m : Int × Int) :
    formaKilling m = 6 * formaCartan m := by
  obtain ⟨m1, m2⟩ := m
  unfold formaKilling formaCartan formaCuadratica killingA2 cA2 escalaM2
  rw [Int.mul_add, Int.mul_add, Int.mul_add]
  grind

/-- **La adjunta es la forma de `A2` en pesos**: `s1` la conserva. -/
theorem formaAdj_weyl_s1 (m : Int × Int) :
    formaAdj (s1 m) = formaAdj m := by
  rw [formaAdj_eq (s1 m), formaAdj_eq m, s1_Q m]

/-- **`s2` conserva la forma de la adjunta.** -/
theorem formaAdj_weyl_s2 (m : Int × Int) :
    formaAdj (s2 m) = formaAdj m := by
  rw [formaAdj_eq (s2 m), formaAdj_eq m, s2_Q m]

/-- **`r1` conserva la forma de Cartan** en la base de raices simples. -/
theorem cartan_weyl_r1 (m : Int × Int) :
    formaCartan (r1 m) = formaCartan m := by
  obtain ⟨a, b⟩ := m
  unfold formaCartan formaCuadratica cA2 r1
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add]
  grind

/-- **`r2` conserva la forma de Cartan** en la base de raices simples. -/
theorem cartan_weyl_r2 (m : Int × Int) :
    formaCartan (r2 m) = formaCartan m := by
  obtain ⟨a, b⟩ := m
  unfold formaCartan formaCuadratica cA2 r2
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add]
  grind

/-- **`r1` conserva la forma de Killing.** -/
theorem killing_weyl_r1 (m : Int × Int) :
    formaKilling (r1 m) = formaKilling m := by
  rw [killing_es_seis_cartan, cartan_weyl_r1, ← killing_es_seis_cartan]

/-- **`r2` conserva la forma de Killing.** -/
theorem killing_weyl_r2 (m : Int × Int) :
    formaKilling (r2 m) = formaKilling m := by
  rw [killing_es_seis_cartan, cartan_weyl_r2, ← killing_es_seis_cartan]

/-- **Las formas de Cartan y Killing son invariantes bajo los seis elementos de
`W(A2)`** en la base de raices simples; la forma adjunta lo es en la base de
pesos. -/
theorem cartan_killing_weyl_seis (m : Int × Int) :
    formaCartan m = formaCartan m ∧
    formaCartan (r1 m) = formaCartan m ∧
    formaCartan (r2 m) = formaCartan m ∧
    formaCartan (r1 (r2 m)) = formaCartan m ∧
    formaCartan (r2 (r1 m)) = formaCartan m ∧
    formaCartan (r1 (r2 (r1 m))) = formaCartan m ∧
    formaKilling m = formaKilling m ∧
    formaKilling (r1 m) = formaKilling m ∧
    formaKilling (r2 m) = formaKilling m ∧
    formaKilling (r1 (r2 m)) = formaKilling m ∧
    formaKilling (r2 (r1 m)) = formaKilling m ∧
    formaKilling (r1 (r2 (r1 m))) = formaKilling m ∧
    formaAdj (s1 m) = formaAdj m ∧
    formaAdj (s2 m) = formaAdj m := by
  refine ⟨rfl, cartan_weyl_r1 m, cartan_weyl_r2 m, ?_, ?_, ?_,
          rfl, killing_weyl_r1 m, killing_weyl_r2 m, ?_, ?_, ?_,
          formaAdj_weyl_s1 m, formaAdj_weyl_s2 m⟩
  · rw [cartan_weyl_r1, cartan_weyl_r2]
  · rw [cartan_weyl_r2, cartan_weyl_r1]
  · rw [cartan_weyl_r1, cartan_weyl_r2, cartan_weyl_r1]
  · rw [killing_weyl_r1, killing_weyl_r2]
  · rw [killing_weyl_r2, killing_weyl_r1]
  · rw [killing_weyl_r1, killing_weyl_r2, killing_weyl_r1]

/-- **Puente Pell-Cartan**: el discriminante de `C_{A2}` es el mismo `3` que
`(sqrt 3)^2`, y toda solucion de Pell-3 tiene norma ciclotomica `1`. -/
theorem cartan_pell_puente (a b : Int) :
    detM2 cA2 = 3 ∧
    (a * a - 3 * (b * b) = 1 → normaPunto (realZ3 a b) = 1) := by
  refine ⟨det_cA2, ?_⟩
  intro h
  rw [norma_realZ3_pell, h]
  decide

/-! ## 4. Sustitucion unimodular -/

/-- Potencias de una matriz `2 x 2`. -/
def potenciaM2 : Nat → M2 → M2
  | 0, _ => matId
  | n + 1, A => mulM2 A (potenciaM2 n A)

/-- **El determinante es multiplicativo.** -/
theorem det_mulM2 (A B : M2) :
    detM2 (mulM2 A B) = detM2 A * detM2 B := by
  obtain ⟨a1, b1, c1, d1⟩ := A
  obtain ⟨a2, b2, c2, d2⟩ := B
  unfold detM2 mulM2
  grind

/-- **La sustitucion del Spectre es unimodular en toda generacion**:
`det(M_Spec^n) = 1` para todo `n : Nat`. -/
theorem det_potencia_matSpec (n : Nat) :
    detM2 (potenciaM2 n matSpec) = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
      show detM2 (mulM2 matSpec (potenciaM2 n matSpec)) = 1
      rw [det_mulM2, matSpec_det, ih]
      decide

/-- **El area de la celda fundamental se conserva**: el determinante de la
matriz de sustitucion es `1` en todas las generaciones, de modo que el conteo
de celdas unitarias por celda fundamental es invariante. -/
theorem sustitucion_unimodular (n : Nat) :
    detM2 (potenciaM2 n matSpec) = 1 ∧
    detM2 (potenciaM2 (n + 1) matSpec) =
      detM2 (potenciaM2 n matSpec) := by
  refine ⟨det_potencia_matSpec n, ?_⟩
  rw [det_potencia_matSpec, det_potencia_matSpec]

/-! ## 5. Euler-Poincare en 4 y 5 terminos -/

/-- `beta_0` de un complejo de `4` terminos. -/
def beta0_4 (C0 r1 : Int) : Int := C0 - r1

/-- `beta_1` de un complejo de `4` terminos. -/
def beta1_4 (C1 r1 r2 : Int) : Int := C1 - r1 - r2

/-- `beta_2` de un complejo de `4` terminos. -/
def beta2_4 (C2 r2 r3 : Int) : Int := C2 - r2 - r3

/-- `beta_3` de un complejo de `4` terminos. -/
def beta3_4 (C3 r3 : Int) : Int := C3 - r3

/-- Caracteristica de Euler de un complejo de `4` terminos. -/
def chi4 (C0 C1 C2 C3 : Int) : Int := C0 - C1 + C2 - C3

/-- **Euler-Poincare en `4` terminos**: la alternancia de los Betti por rangos
de borde coincide con la alternancia de los rangos de cadena. -/
theorem euler_poincare_4 (C0 C1 C2 C3 r1 r2 r3 : Int) :
    beta0_4 C0 r1 - beta1_4 C1 r1 r2 + beta2_4 C2 r2 r3 -
        beta3_4 C3 r3 = chi4 C0 C1 C2 C3 := by
  unfold beta0_4 beta1_4 beta2_4 beta3_4 chi4
  omega

/-- `beta_0` de un complejo de `5` terminos. -/
def beta0_5 (C0 r1 : Int) : Int := C0 - r1

/-- `beta_1` de un complejo de `5` terminos. -/
def beta1_5 (C1 r1 r2 : Int) : Int := C1 - r1 - r2

/-- `beta_2` de un complejo de `5` terminos. -/
def beta2_5 (C2 r2 r3 : Int) : Int := C2 - r2 - r3

/-- `beta_3` de un complejo de `5` terminos. -/
def beta3_5 (C3 r3 r4 : Int) : Int := C3 - r3 - r4

/-- `beta_4` de un complejo de `5` terminos. -/
def beta4_5 (C4 r4 : Int) : Int := C4 - r4

/-- Caracteristica de Euler de un complejo de `5` terminos. -/
def chi5 (C0 C1 C2 C3 C4 : Int) : Int := C0 - C1 + C2 - C3 + C4

/-- **Euler-Poincare en `5` terminos**. -/
theorem euler_poincare_5 (C0 C1 C2 C3 C4 r1 r2 r3 r4 : Int) :
    beta0_5 C0 r1 - beta1_5 C1 r1 r2 + beta2_5 C2 r2 r3 -
        beta3_5 C3 r3 r4 + beta4_5 C4 r4 =
      chi5 C0 C1 C2 C3 C4 := by
  unfold beta0_5 beta1_5 beta2_5 beta3_5 beta4_5 chi5
  omega

/-- **Instancia de `4` terminos**: `(C0,C1,C2,C3) = (10,14,8,1)` con rangos
`(9,5,1)` da Betti `(1,0,2,0)` y `chi = 3`. -/
theorem euler_poincare_4_ejemplo :
    beta0_4 10 9 = 1 ∧ beta1_4 14 9 5 = 0 ∧
    beta2_4 8 5 1 = 2 ∧ beta3_4 1 1 = 0 ∧
    1 - 0 + 2 - 0 = chi4 10 14 8 1 := by
  decide

/-- **Instancia de `5` terminos**: `(C0..C4) = (12,20,15,6,1)` con rangos
`(11,8,5,1)` da Betti `(1,1,2,0,0)` y `chi = 2`. -/
theorem euler_poincare_5_ejemplo :
    beta0_5 12 11 = 1 ∧ beta1_5 20 11 8 = 1 ∧
    beta2_5 15 8 5 = 2 ∧ beta3_5 6 5 1 = 0 ∧
    beta4_5 1 1 = 0 ∧
    1 - 1 + 2 - 0 + 0 = chi5 12 20 15 6 1 := by
  decide

/-- **El corpus de H35 tambien pasa por la forma de `4` terminos** truncando
`C3 = 0`, `r3 = 0`. -/
theorem euler_poincare_4_corpus :
    (beta0_4 526 525 - beta1_4 603 525 77 + beta2_4 77 77 0 -
        beta3_4 0 0 = chi4 526 603 77 0) ∧
    (beta0_4 530 529 - beta1_4 606 529 77 + beta2_4 77 77 0 -
        beta3_4 0 0 = chi4 530 606 77 0) ∧
    (beta0_4 519 518 - beta1_4 594 518 76 + beta2_4 76 76 0 -
        beta3_4 0 0 = chi4 519 594 76 0) ∧
    (beta0_4 790 789 - beta1_4 891 789 101 + beta2_4 101 101 0 -
        beta3_4 0 0 = chi4 790 891 101 0) ∧
    (beta0_4 2365 2361 - beta1_4 2694 2361 331 + beta2_4 331 331 0 -
        beta3_4 0 0 = chi4 2365 2694 331 0) := by
  decide

/-! ## 6. Certificado -/

#print axioms uSpectre_cuadrado_rotado
#print axioms norma_uSpectre
#print axioms norma_zeta12Z
#print axioms eisenstein_realZ3
#print axioms norma_realZ3_pell
#print axioms mu_potencia_es_realZ3
#print axioms pell3_invariante_inflacion
#print axioms norma_mu_potencia_pell
#print axioms pell3_norma_uno
#print axioms pell3_primeras
#print axioms det_cA2
#print axioms det_cA2_es_raiz3
#print axioms cA2_mul_adjA2
#print axioms det_adjA2
#print axioms cartan_eisenstein
#print axioms formaAdj_eq
#print axioms killing_es_seis_cartan
#print axioms formaAdj_weyl_s1
#print axioms formaAdj_weyl_s2
#print axioms cartan_weyl_r1
#print axioms cartan_weyl_r2
#print axioms killing_weyl_r1
#print axioms killing_weyl_r2
#print axioms cartan_killing_weyl_seis
#print axioms cartan_pell_puente
#print axioms det_mulM2
#print axioms det_potencia_matSpec
#print axioms sustitucion_unimodular
#print axioms euler_poincare_4
#print axioms euler_poincare_5
#print axioms euler_poincare_4_ejemplo
#print axioms euler_poincare_5_ejemplo
#print axioms euler_poincare_4_corpus

end Pell3CartanKillingSpectreH36
