import FormalizacionMonotile.Topologia.CayleyHamiltonSpectreNaturalidadConoPellH43

/-!
# DeflacionSpectreHomotopiaConoBezoutPellH44

H43 cerro el frente algebraico del Spectre con Cayley-Hamilton y la
naturalidad del cono bajo signos.  H44 anade cuatro piezas:

* **Deflacion entera.**  Como `specM^2 = 4 specM - I`, la matriz
  `deflacionM = 4 I - specM` es la inversa entera de `M_Spec`:
  `deflacionM * specM = specM * deflacionM = I` y `det(deflacionM) = 1`.
  Sus formas de Gram son las conjugadas de Galois de las del Spectre:
  `deflacionM^T G_H deflacionM = 7 G_H - 12 G_K` y
  `deflacionM^T G_K deflacionM = -4 G_H + 7 G_K`.
* **Escalado cuadratico.**  La accion de las potencias sobre las formas de
  Gram sigue la ley
  `(specM^n)^T G_H specM^n = a_{2n} G_H + 3 b_{2n} G_K` y
  `(specM^n)^T G_K specM^n = b_{2n} G_H + a_{2n} G_K`, probada por
  induccion con la asociatividad del producto y la bilinealidad de la forma.
* **Homotopia de cadena.**  Si `f` y `g` son aplicaciones de cadena
  homotopicas, sus inducidos en homologia coinciden: las diferencias son
  fronteras en grado `1` y nulas en grado `2`.  Mas aun, los conos
  `Cone(f)` y `Cone(g)` son isomorfos mediante el isomorfismo `Psi_h`
  `(y, x) |-> (y - h_0 x, x)` con inversa `(y, x) |-> (y + h_0 x, x)`.
* **Bezout y pares.**  La identidad correcta de Bezout para Pell-3 es
  `a_n b_{n+1} - a_{n+1} b_n = 1` (la version con el signo opuesto del
  enunciado original es falsa).  Se anaden las identidades pares
  `a_{2n} = 2 a_n^2 - 1 = 6 b_n^2 + 1`, `b_{2n} = 2 a_n b_n` y la
  dualidad de paridad `a_{2n+1} = 2 a_{2n} + 3 b_{2n}`,
  `b_{2n+1} = a_{2n} + 2 b_{2n}`.

Todo es aritmetica exacta sobre `Int`; sin `sorry`, sin `native_decide`, sin
Mathlib y sin axiomas propios.
-/

namespace DeflacionSpectreHomotopiaConoBezoutPellH44

set_option maxHeartbeats 1000000

open AnomaliaCubicaHodgeNormaZ12H32
open ReticuloHermiticoConoDiferencialH39
open WeylA2DihedroD12PoincareH33
open InflacionSpectreZ12EulerHodgeH35
open Pell3CartanKillingSpectreH36
open DiedralD12ConectorConoAdicionSpectreH41
open CentralizadorSpectreSucesionConoPellH42
open CayleyHamiltonSpectreNaturalidadConoPellH43
open UnificacionMaestraH40

/-! ## 1. Deflacion entera: la inversa `M_Spec^(-1)` -/

/-- **Matriz de deflacion** `4 I - M_Spec`, la inversa entera del Spectre. -/
def deflacionM : M4 := combinacionM4 4 (-1)

/-- La deflacion es exactamente `4 I - M_Spec`. -/
theorem deflacion_forma_combinacion :
    deflacionM = sumaM4 (escalaM4 4 idM4) (escalaM4 (-1) specM) := rfl

/-- **El Spectre es invertible sobre `Z`**: `deflacionM` es su inversa por la
izquierda y por la derecha. -/
theorem inversa_spectre_izquierda_derecha :
    mulM4 deflacionM specM = idM4 ∧ mulM4 specM deflacionM = idM4 := by
  constructor <;> decide

/-- **La deflacion es unimodular**: `det(M_Spec^(-1)) = 1`. -/
theorem determinante_deflacion_uno : detM4 deflacionM = 1 := by
  decide

/-- Forma de Gram `M^T G M`. -/
def gramM4 (G M : M4) : M4 := mulM4 (mulM4 (transposeM4 M) G) M

/-- La forma de Gram es lineal en la matriz de Gram: escalado. -/
theorem gramM4_escala (k : Int) (G M : M4) :
    gramM4 (escalaM4 k G) M = escalaM4 k (gramM4 G M) := by
  simp [gramM4, escalaM4, mulM4]
  grind

/-- La forma de Gram es aditiva en la matriz de Gram. -/
theorem gramM4_suma (G1 G2 M : M4) :
    gramM4 (sumaM4 G1 G2) M = sumaM4 (gramM4 G1 M) (gramM4 G2 M) := by
  simp [gramM4, sumaM4, mulM4]
  grind

/-- **Asociatividad de la forma de Gram**:
`gram(G, A B) = gram(gram(G, A), B)`. -/
theorem gramM4_mul (G A B : M4) :
    gramM4 G (mulM4 A B) = gramM4 (gramM4 G A) B := by
  simp only [gramM4]
  rw [transposeM4_mul]
  calc
    mulM4 (mulM4 (mulM4 (transposeM4 B) (transposeM4 A)) G) (mulM4 A B)
        = mulM4 (mulM4 (transposeM4 B) (mulM4 (transposeM4 A) G))
            (mulM4 A B) := by
          rw [mulM4_asoc (transposeM4 B) (transposeM4 A) G]
    _ = mulM4 (transposeM4 B)
          (mulM4 (mulM4 (transposeM4 A) G) (mulM4 A B)) := by
          rw [mulM4_asoc (transposeM4 B) (mulM4 (transposeM4 A) G)
                (mulM4 A B)]
    _ = mulM4 (transposeM4 B)
          (mulM4 (mulM4 (mulM4 (transposeM4 A) G) A) B) := by
          rw [mulM4_asoc (mulM4 (transposeM4 A) G) A B]
    _ = mulM4 (mulM4 (transposeM4 B)
          (mulM4 (mulM4 (transposeM4 A) G) A)) B := by
          rw [← mulM4_asoc]

/-- **Formas de Gram de la deflacion**: las conjugadas de Galois.
`deflacionM^T G_H deflacionM = 7 G_H - 12 G_K` y
`deflacionM^T G_K deflacionM = -4 G_H + 7 G_K`. -/
theorem deflacion_formas_GH_GK :
    gramM4 GH deflacionM =
      sumaM4 (escalaM4 7 GH) (escalaM4 (-12) GK) ∧
    gramM4 GK deflacionM =
      sumaM4 (escalaM4 (-4) GH) (escalaM4 7 GK) := by
  constructor <;> decide

/-! ## 2. Bilinealidad del producto de matrices -/

/-- El producto distribuye por la izquierda sobre la suma. -/
theorem mulM4_suma_izq (A B C : M4) :
    mulM4 (sumaM4 A B) C = sumaM4 (mulM4 A C) (mulM4 B C) := by
  simp [mulM4, sumaM4]
  grind

/-- El producto distribuye por la derecha sobre la suma. -/
theorem mulM4_suma_der (A B C : M4) :
    mulM4 A (sumaM4 B C) = sumaM4 (mulM4 A B) (mulM4 A C) := by
  simp [mulM4, sumaM4]
  grind

/-- El producto conmuta con el escalado por la izquierda. -/
theorem mulM4_escala_izq (k : Int) (A B : M4) :
    mulM4 (escalaM4 k A) B = escalaM4 k (mulM4 A B) := by
  simp [mulM4, escalaM4]
  grind

/-- El producto conmuta con el escalado por la derecha. -/
theorem mulM4_escala_der (k : Int) (A B : M4) :
    mulM4 A (escalaM4 k B) = escalaM4 k (mulM4 A B) := by
  simp [mulM4, escalaM4]
  grind

/-- **La deflacion centraliza `D12`**, como cualquier potencia del Spectre. -/
theorem deflacion_conmuta_mem_d12M (M : M4) (h : M ∈ d12M) :
    mulM4 deflacionM M = mulM4 M deflacionM := by
  have hS := spectre_conmuta_mem_d12M M h
  simp only [deflacionM, combinacionM4]
  rw [mulM4_suma_izq, mulM4_suma_der, mulM4_escala_izq, mulM4_escala_der,
      mulM4_escala_izq, mulM4_escala_der, mulM4_id_izq, mulM4_id_der, hS]

/-! ## 3. Escalado cuadratico de las formas de Gram -/

/-- **Dos pasos de `parMu` en indices pares**:
`parMu (2n+2) = (7 a_{2n} + 12 b_{2n}, 4 a_{2n} + 7 b_{2n})`. -/
theorem parMu_pares_dos_pasos (n : Nat) :
    parMu (2 * n + 2) =
      (7 * (parMu (2 * n)).1 + 12 * (parMu (2 * n)).2,
       4 * (parMu (2 * n)).1 + 7 * (parMu (2 * n)).2) := by
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, parMu_succ, parMu_succ]
  simp
  constructor <;> omega

/-- Identidad de normalizacion para la forma `G_H`. -/
theorem combinacion_gram_H (a b : Int) :
    sumaM4 (escalaM4 7 (sumaM4 (escalaM4 a GH) (escalaM4 (3 * b) GK)))
           (escalaM4 12 (sumaM4 (escalaM4 b GH) (escalaM4 a GK))) =
      sumaM4 (escalaM4 (7 * a + 12 * b) GH)
             (escalaM4 (3 * (4 * a + 7 * b)) GK) := by
  simp [escalaM4, sumaM4]
  grind

/-- Identidad de normalizacion para la forma `G_K`. -/
theorem combinacion_gram_K (a b : Int) :
    sumaM4 (escalaM4 4 (sumaM4 (escalaM4 a GH) (escalaM4 (3 * b) GK)))
           (escalaM4 7 (sumaM4 (escalaM4 b GH) (escalaM4 a GK))) =
      sumaM4 (escalaM4 (4 * a + 7 * b) GH)
             (escalaM4 (7 * a + 12 * b) GK) := by
  simp [escalaM4, sumaM4]
  grind

/-- **Ley de escalado cuadratico de las formas de Gram**:
`(specM^n)^T G_H specM^n = a_{2n} G_H + 3 b_{2n} G_K` y
`(specM^n)^T G_K specM^n = b_{2n} G_H + a_{2n} G_K`. -/
theorem escalado_cuadratico_potencia_spectre (n : Nat) :
    gramM4 GH (potenciaM4 specM n) =
      sumaM4 (escalaM4 ((parMu (2 * n)).1) GH)
             (escalaM4 (3 * (parMu (2 * n)).2) GK) ∧
    gramM4 GK (potenciaM4 specM n) =
      sumaM4 (escalaM4 ((parMu (2 * n)).2) GH)
             (escalaM4 ((parMu (2 * n)).1) GK) := by
  induction n with
  | zero => constructor <;> decide
  | succ n ih =>
      have hH : gramM4 GH specM =
          sumaM4 (escalaM4 7 GH) (escalaM4 12 GK) := by
        simp only [gramM4, norma_espectral_gram]
      have hK : gramM4 GK specM =
          sumaM4 (escalaM4 4 GH) (escalaM4 7 GK) := by decide
      constructor
      · show gramM4 GH (mulM4 specM (potenciaM4 specM n)) = _
        rw [gramM4_mul, hH, gramM4_suma, gramM4_escala, gramM4_escala,
            ih.1, ih.2,
            show 2 * (n + 1) = 2 * n + 2 by omega,
            parMu_pares_dos_pasos n]
        exact combinacion_gram_H _ _
      · show gramM4 GK (mulM4 specM (potenciaM4 specM n)) = _
        rw [gramM4_mul, hK, gramM4_suma, gramM4_escala, gramM4_escala,
            ih.1, ih.2,
            show 2 * (n + 1) = 2 * n + 2 by omega,
            parMu_pares_dos_pasos n]
        exact combinacion_gram_K _ _

/-! ## 4. Homotopia de cadena e isomorfismo de conos -/

/-- Homotopia de cadena entre dos aplicaciones de cadena `f` y `g`. -/
structure HomotopiaCadena3 {C D : Complejo3Int}
    (f g : AplicacionCadena3 C D) where
  h0 : Int → Int
  h1 : Int → Int
  h0_add : ∀ x y : Int, h0 (x + y) = h0 x + h0 y
  h1_add : ∀ x y : Int, h1 (x + y) = h1 x + h1 y
  f0_sub : ∀ x : Int, f.f0 x - g.f0 x = D.d1 (h0 x)
  f1_sub : ∀ x : Int,
    f.f1 x - g.f1 x = h0 (C.d1 x) + D.d2 (h1 x)
  f2_sub : ∀ x : Int, f.f2 x - g.f2 x = h1 (C.d2 x)

/-- **La homotopia induce igualdad en homologia**: en grado `0` la
diferencia es una frontera de `D`, en grado `1` (sobre ciclos) es una
frontera de `D`, y en grado `2` (sobre ciclos) es nula. -/
theorem homotopia_induce_igualdad_homologia {C D : Complejo3Int}
    {f g : AplicacionCadena3 C D} (H : HomotopiaCadena3 f g) :
    (∀ x : Int, f.f0 x - g.f0 x = D.d1 (H.h0 x)) ∧
    (∀ x : Int, C.d1 x = 0 →
      ∃ y : Int, f.f1 x - g.f1 x = D.d2 y) ∧
    (∀ x : Int, C.d2 x = 0 → f.f2 x - g.f2 x = 0) := by
  refine ⟨H.f0_sub, ?_, ?_⟩
  · intro x hx
    refine ⟨H.h1 x, ?_⟩
    rw [H.f1_sub x, hx, aditivo_cero H.h0 H.h0_add, Int.zero_add]
  · intro x hx
    rw [H.f2_sub x, hx, aditivo_cero H.h1 H.h1_add]

/-- Aplicacion de complejos entre los conos de `s` y `t`: cuatro componentes
que conmutan con los diferenciales del cono. -/
structure AplicacionCono3 {C D : Complejo3Int}
    (s t : AplicacionCadena3 C D) where
  psi0 : Int → Int
  psi1 : Int × Int → Int × Int
  psi2 : Int × Int → Int × Int
  psi3 : Int → Int
  conmuta_d1 : ∀ p : Int × Int,
    psi0 (conoD1 C D s p) = conoD1 C D t (psi1 p)
  conmuta_d2 : ∀ p : Int × Int,
    psi1 (conoD2 C D s p) = conoD2 C D t (psi2 p)
  conmuta_d3 : ∀ x : Int,
    psi2 (conoD3 C D s x) = conoD3 C D t (psi3 x)

/-- **El isomorfismo de conos `Psi_h`**: manda `(y, x)` a
`(y - h_0 x, x)` y `(z, x)` a `(z - h_1 x, x)`. -/
def Psi {C D : Complejo3Int} {f g : AplicacionCadena3 C D}
    (H : HomotopiaCadena3 f g) : AplicacionCono3 g f where
  psi0 := fun y => y
  psi1 := fun p => (p.1 - H.h0 p.2, p.2)
  psi2 := fun p => (p.1 - H.h1 p.2, p.2)
  psi3 := fun x => x
  conmuta_d1 := by
    intro p
    obtain ⟨y, x⟩ := p
    show D.d1 y + g.f0 x = D.d1 (y - H.h0 x) + f.f0 x
    rw [aditivo_sub D.d1 D.d1_add]
    have h := H.f0_sub x
    omega
  conmuta_d2 := by
    intro p
    obtain ⟨z, x⟩ := p
    have hneg : H.h0 (-(C.d1 x)) = -H.h0 (C.d1 x) :=
      aditivo_neg H.h0 H.h0_add (C.d1 x)
    show (D.d2 z + g.f1 x - H.h0 (-(C.d1 x)), -(C.d1 x)) =
      (D.d2 (z - H.h1 x) + f.f1 x, -(C.d1 x))
    rw [aditivo_sub D.d2 D.d2_add, hneg]
    have h := H.f1_sub x
    exact Prod.ext (by omega) rfl
  conmuta_d3 := by
    intro w
    have hneg : H.h1 (-(C.d2 w)) = -H.h1 (C.d2 w) :=
      aditivo_neg H.h1 H.h1_add (C.d2 w)
    show (g.f2 w - H.h1 (-(C.d2 w)), -(C.d2 w)) =
      (f.f2 w, -(C.d2 w))
    rw [hneg]
    have h := H.f2_sub w
    exact Prod.ext (by omega) rfl

/-- **La inversa `Psi_h^(-1)`**: manda `(y, x)` a `(y + h_0 x, x)` y
`(z, x)` a `(z + h_1 x, x)`. -/
def PsiInv {C D : Complejo3Int} {f g : AplicacionCadena3 C D}
    (H : HomotopiaCadena3 f g) : AplicacionCono3 f g where
  psi0 := fun y => y
  psi1 := fun p => (p.1 + H.h0 p.2, p.2)
  psi2 := fun p => (p.1 + H.h1 p.2, p.2)
  psi3 := fun x => x
  conmuta_d1 := by
    intro p
    obtain ⟨y, x⟩ := p
    show D.d1 y + f.f0 x = D.d1 (y + H.h0 x) + g.f0 x
    rw [D.d1_add]
    have h := H.f0_sub x
    omega
  conmuta_d2 := by
    intro p
    obtain ⟨z, x⟩ := p
    have hneg : H.h0 (-(C.d1 x)) = -H.h0 (C.d1 x) :=
      aditivo_neg H.h0 H.h0_add (C.d1 x)
    show (D.d2 z + f.f1 x + H.h0 (-(C.d1 x)), -(C.d1 x)) =
      (D.d2 (z + H.h1 x) + g.f1 x, -(C.d1 x))
    rw [D.d2_add, hneg]
    have h := H.f1_sub x
    exact Prod.ext (by omega) rfl
  conmuta_d3 := by
    intro w
    have hneg : H.h1 (-(C.d2 w)) = -H.h1 (C.d2 w) :=
      aditivo_neg H.h1 H.h1_add (C.d2 w)
    show (f.f2 w + H.h1 (-(C.d2 w)), -(C.d2 w)) =
      (g.f2 w, -(C.d2 w))
    rw [hneg]
    have h := H.f2_sub w
    exact Prod.ext (by omega) rfl

/-- **Conos de aplicaciones homotopicas son isomorfos**: existen
aplicaciones de complejos `Psi_h` y `Psi_h^(-1)` entre `Cone(g)` y
`Cone(f)` inversas mutuas grado a grado. -/
theorem isomorfismo_conos_homotopicos {C D : Complejo3Int}
    {f g : AplicacionCadena3 C D} (H : HomotopiaCadena3 f g) :
    ∃ Phi : AplicacionCono3 g f, ∃ PsiI : AplicacionCono3 f g,
      (∀ y : Int, Phi.psi0 y = y) ∧ (∀ w : Int, Phi.psi3 w = w) ∧
      (∀ y : Int, PsiI.psi0 y = y) ∧ (∀ w : Int, PsiI.psi3 w = w) ∧
      (∀ p : Int × Int, PsiI.psi1 (Phi.psi1 p) = p) ∧
      (∀ p : Int × Int, Phi.psi1 (PsiI.psi1 p) = p) ∧
      (∀ p : Int × Int, PsiI.psi2 (Phi.psi2 p) = p) ∧
      (∀ p : Int × Int, Phi.psi2 (PsiI.psi2 p) = p) := by
  refine ⟨Psi H, PsiInv H, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨y, x⟩ := p
    show (y - H.h0 x + H.h0 x, x) = (y, x)
    exact Prod.ext (by omega) rfl
  · intro p
    obtain ⟨y, x⟩ := p
    show (y + H.h0 x - H.h0 x, x) = (y, x)
    exact Prod.ext (by omega) rfl
  · intro p
    obtain ⟨z, x⟩ := p
    show (z - H.h1 x + H.h1 x, x) = (z, x)
    exact Prod.ext (by omega) rfl
  · intro p
    obtain ⟨z, x⟩ := p
    show (z + H.h1 x - H.h1 x, x) = (z, x)
    exact Prod.ext (by omega) rfl

/-! ## 5. Bezout, identidades pares y dualidad de paridad Pell-3 -/

/-- **Identidad de Bezout de Pell-3**:
`a_n b_{n+1} - a_{n+1} b_n = 1`. -/
theorem bezout_pell3 (n : Nat) :
    (parMu n).1 * (parMu (n + 1)).2 -
      (parMu (n + 1)).1 * (parMu n).2 = 1 := by
  rw [parMu_succ]
  have h := pell3_invariante_inflacion n
  grind

/-- La variante con el signo del enunciado original es falsa: el
determinante vale `1`, no `-1`. -/
theorem bezout_pell3_signo_invertido (n : Nat) :
    (parMu (n + 1)).1 * (parMu n).2 -
      (parMu n).1 * (parMu (n + 1)).2 = -1 := by
  have h := bezout_pell3 n
  omega

/-- Ejemplos explicitos de Bezout. -/
theorem bezout_pell3_explicito :
    (parMu 0).1 * (parMu 1).2 - (parMu 1).1 * (parMu 0).2 = 1 ∧
    (parMu 1).1 * (parMu 2).2 - (parMu 2).1 * (parMu 1).2 = 1 ∧
    (parMu 2).1 * (parMu 3).2 - (parMu 3).1 * (parMu 2).2 = 1 ∧
    (parMu 3).1 * (parMu 4).2 - (parMu 4).1 * (parMu 3).2 = 1 ∧
    (parMu 4).1 * (parMu 5).2 - (parMu 5).1 * (parMu 4).2 = 1 := by
  decide

/-- **Identidades pares de Pell-3**:
`a_{2n} = 2 a_n^2 - 1 = 6 b_n^2 + 1` y `b_{2n} = 2 a_n b_n`. -/
theorem identidades_pares_pell3 (n : Nat) :
    (parMu (2 * n)).1 = 2 * ((parMu n).1 * (parMu n).1) - 1 ∧
    (parMu (2 * n)).1 = 6 * ((parMu n).2 * (parMu n).2) + 1 ∧
    (parMu (2 * n)).2 = 2 * ((parMu n).1 * (parMu n).2) := by
  have h := pell_duplicacion n
  have hp := pell3_invariante_inflacion n
  refine ⟨h.1, ?_, h.2.2⟩
  rw [h.2.1]
  grind

/-- **Dualidad de paridad**: `a_{2n+1} = 2 a_{2n} + 3 b_{2n}` y
`b_{2n+1} = a_{2n} + 2 b_{2n}`. -/
theorem dualidad_paridad_pell3 (n : Nat) :
    (parMu (2 * n + 1)).1 = 2 * (parMu (2 * n)).1 +
      3 * (parMu (2 * n)).2 ∧
    (parMu (2 * n + 1)).2 = (parMu (2 * n)).1 +
      2 * (parMu (2 * n)).2 := by
  rw [parMu_succ]
  exact ⟨rfl, rfl⟩

/-! ## 6. Sello conjunto -/

/-- **Cierre H44**: deflacion entera, formas de Gram conjugadas, escalado
cuadratico, homotopia de cadena, isomorfismo de conos, Bezout y leyes
pares de Pell-3. -/
theorem cierre_h44 {C D : Complejo3Int} {f g : AplicacionCadena3 C D}
    (H : HomotopiaCadena3 f g) (M : M4) (hM : M ∈ d12M) (n : Nat) :
    mulM4 deflacionM specM = idM4 ∧
    mulM4 specM deflacionM = idM4 ∧
    detM4 deflacionM = 1 ∧
    gramM4 GH deflacionM =
      sumaM4 (escalaM4 7 GH) (escalaM4 (-12) GK) ∧
    gramM4 GK deflacionM =
      sumaM4 (escalaM4 (-4) GH) (escalaM4 7 GK) ∧
    mulM4 deflacionM M = mulM4 M deflacionM ∧
    gramM4 GH (potenciaM4 specM n) =
      sumaM4 (escalaM4 ((parMu (2 * n)).1) GH)
             (escalaM4 (3 * (parMu (2 * n)).2) GK) ∧
    gramM4 GK (potenciaM4 specM n) =
      sumaM4 (escalaM4 ((parMu (2 * n)).2) GH)
             (escalaM4 ((parMu (2 * n)).1) GK) ∧
    (∀ x : Int, f.f0 x - g.f0 x = D.d1 (H.h0 x)) ∧
    (∀ x : Int, C.d1 x = 0 →
      ∃ y : Int, f.f1 x - g.f1 x = D.d2 y) ∧
    (∀ x : Int, C.d2 x = 0 → f.f2 x - g.f2 x = 0) ∧
    (parMu n).1 * (parMu (n + 1)).2 -
      (parMu (n + 1)).1 * (parMu n).2 = 1 ∧
    (parMu (2 * n)).1 = 2 * ((parMu n).1 * (parMu n).1) - 1 ∧
    (parMu (2 * n)).1 = 6 * ((parMu n).2 * (parMu n).2) + 1 ∧
    (parMu (2 * n)).2 = 2 * ((parMu n).1 * (parMu n).2) := by
  have hinv := inversa_spectre_izquierda_derecha
  have hdet := determinante_deflacion_uno
  have hforms := deflacion_formas_GH_GK
  have hconm := deflacion_conmuta_mem_d12M M hM
  have hesc := escalado_cuadratico_potencia_spectre n
  have hhom := homotopia_induce_igualdad_homologia H
  have hbez := bezout_pell3 n
  have hpares := identidades_pares_pell3 n
  exact ⟨hinv.1, hinv.2, hdet, hforms.1, hforms.2, hconm,
    hesc.1, hesc.2, hhom.1, hhom.2.1, hhom.2.2, hbez,
    hpares.1, hpares.2.1, hpares.2.2⟩

/-! ## 7. Certificado de axiomas -/

#print axioms deflacion_forma_combinacion
#print axioms inversa_spectre_izquierda_derecha
#print axioms determinante_deflacion_uno
#print axioms gramM4_escala
#print axioms gramM4_suma
#print axioms gramM4_mul
#print axioms deflacion_formas_GH_GK
#print axioms mulM4_suma_izq
#print axioms mulM4_suma_der
#print axioms mulM4_escala_izq
#print axioms mulM4_escala_der
#print axioms deflacion_conmuta_mem_d12M
#print axioms parMu_pares_dos_pasos
#print axioms combinacion_gram_H
#print axioms combinacion_gram_K
#print axioms escalado_cuadratico_potencia_spectre
#print axioms homotopia_induce_igualdad_homologia
#print axioms isomorfismo_conos_homotopicos
#print axioms bezout_pell3
#print axioms bezout_pell3_signo_invertido
#print axioms bezout_pell3_explicito
#print axioms identidades_pares_pell3
#print axioms dualidad_paridad_pell3
#print axioms cierre_h44

end DeflacionSpectreHomotopiaConoBezoutPellH44
