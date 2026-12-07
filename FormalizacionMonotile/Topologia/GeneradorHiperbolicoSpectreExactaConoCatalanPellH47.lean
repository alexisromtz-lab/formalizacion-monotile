import FormalizacionMonotile.Topologia.MinimoPotenciaSpectrePuppeConoPellH46

/-!
# GeneradorHiperbolicoSpectreExactaConoCatalanPellH47

H46 cerro la ecuacion cuadratica universal de `M_Spec^n`, el polinomio
caracteristico `(t^2 - 2 a_n t + 1)^2`, la polarizacion de las formas de Gram,
la rotacion de Puppe y el algebra de Pell-3.  H47 separa la parte hiperbolica
del Spectre y la conecta con la sucesion exacta del cono y las identidades de
Catalan:

* **Generador hiperbolico.**  `J_Spec = M_Spec - 2 I` satisface `J_Spec^2 =
  3 I`, tiene traza nula y determinante `9`.  Es la matriz de multiplicacion
  por `sqrt 3` en la base del reticulo.
* **Potencias bilaterales.**  `M_Spec^n = a_n I + b_n J_Spec` y
  `M_Spec^{-n} = a_n I - b_n J_Spec`, con `M_Spec^{-1} = 4 I - M_Spec`.
  Las combinaciones par e impar dan las identidades de cosh y sinh:
  `M^n + M^{-n} = 2 a_n I` y `M^n - M^{-n} = 2 b_n J_Spec`.
* **Exactitud y aciclicidad.**  La sucesion larga exacta del cono y la
  equivalencia `Cono(f)` aciclico `<=>` `f_*` es isomorfismo en los tres
  grados.
* **Catalan y divisibilidad.**  Para `k <= n`,
  `a_{n-k} a_{n+k} - a_n^2 = 3 b_k^2` y
  `b_n^2 - b_{n-k} b_{n+k} = b_k^2`; ademas `b_m | b_{k m}` y
  `a_k | a_{(2q+1)k}`, con el resto `a_k | a_{2k} + 1` que explica por que
  los multiplos pares no son divisibles.

Todo es aritmetica exacta sobre `Int`; sin `sorry`, sin `native_decide`, sin
Mathlib y sin axiomas propios.
-/

namespace GeneradorHiperbolicoSpectreExactaConoCatalanPellH47

set_option maxHeartbeats 1000000

open AnomaliaCubicaHodgeNormaZ12H32
open ReticuloHermiticoConoDiferencialH39
open WeylA2DihedroD12PoincareH33
open InflacionSpectreZ12EulerHodgeH35
open Pell3CartanKillingSpectreH36
open DiedralD12ConectorConoAdicionSpectreH41
open CentralizadorSpectreSucesionConoPellH42
open CayleyHamiltonSpectreNaturalidadConoPellH43
open DeflacionSpectreHomotopiaConoBezoutPellH44
open InvarianciaNormaSpectreCincoConoCassiniPellH45
open MinimoPotenciaSpectrePuppeConoPellH46
open UnificacionMaestraH40

/-! ## 1. El generador hiperbolico `J_Spec = M_Spec - 2 I` -/

/-- **Generador hiperbolico** del Spectre: `J_Spec = M_Spec - 2 I`, es decir
la matriz de multiplicacion por `sqrt 3`. -/
def J_Spec : M4 := combinacionM4 (-2) 1

/-- Matriz explicita del generador hiperbolico. -/
theorem J_Spec_matriz :
    J_Spec =
      { a00 := 0, a01 := 1, a02 := 0, a03 := -1
        a10 := 2, a11 := 0, a12 := 1, a13 := 0
        a20 := 0, a21 := 1, a22 := 0, a23 := 2
        a30 := -1, a31 := 0, a32 := 1, a33 := 0 } := by
  decide

/-- **Cuadrado del generador**: `J_Spec^2 = 3 I`. -/
theorem cuadrado_generador_hiperbolico :
    mulM4 J_Spec J_Spec = escalaM4 3 idM4 := by
  decide

/-- **Traza nula** del generador hiperbolico. -/
theorem traza_generador_hiperbolico : trazaM4 J_Spec = 0 := by
  decide

/-- **Determinante** del generador: `det J_Spec = 9`. -/
theorem determinante_generador_hiperbolico : detM4 J_Spec = 9 := by
  decide

/-- **Accion del generador sobre las formas de Gram**: conserva `G_H` y `G_K`
salvo el factor `3`, y mezcla ambas formas por la parte antisimetrica. -/
theorem accion_generador_formas_GH_GK :
    mulM4 (mulM4 (transposeM4 J_Spec) GH) J_Spec = escalaM4 3 GH ∧
    mulM4 (mulM4 (transposeM4 J_Spec) GK) J_Spec = escalaM4 3 GK ∧
    sumaM4 (mulM4 (transposeM4 J_Spec) GH) (mulM4 GH J_Spec) =
      escalaM4 6 GK ∧
    sumaM4 (mulM4 (transposeM4 J_Spec) GK) (mulM4 GK J_Spec) =
      escalaM4 2 GH := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ## 2. Anillo `Z[J_Spec]` y potencias bilaterales -/

/-- Combinacion `u I + v J_Spec`, el anillo `Z[J_Spec]`. -/
def combinacionJ (u v : Int) : M4 := combinacionM4 (u - 2 * v) v

/-- La combinacion hiperbolica es aditiva en sus coeficientes. -/
theorem combinacionJ_suma (u v u' v' : Int) :
    sumaM4 (combinacionJ u v) (combinacionJ u' v') =
      combinacionJ (u + u') (v + v') := by
  simp only [combinacionJ]
  rw [combinacionM4_suma]
  congr 1
  grind

/-- La combinacion hiperbolica conmuta con el escalado. -/
theorem combinacionJ_escala (k u v : Int) :
    escalaM4 k (combinacionJ u v) = combinacionJ (k * u) (k * v) := by
  simp only [combinacionJ]
  rw [combinacionM4_escala]
  congr 1
  grind

/-- **Producto en el anillo `Z[J_Spec]`**:
`(u I + v J)(u' I + v' J) = (u u' + 3 v v') I + (u v' + v u') J`,
porque `J^2 = 3 I`. -/
theorem combinacionJ_mul (u v u' v' : Int) :
    mulM4 (combinacionJ u v) (combinacionJ u' v') =
      combinacionJ (u * u' + 3 * (v * v')) (u * v' + v * u') := by
  simp only [combinacionJ]
  rw [combinacionM4_mul]
  congr 1 <;> grind

/-- `1 I + 0 J` es la identidad. -/
theorem combinacionJ_uno : combinacionJ 1 0 = idM4 := by
  decide

/-- `0 I + 0 J` es la matriz nula. -/
theorem combinacionJ_cero : combinacionJ 0 0 = ceroM4 := by
  decide

/-- La parte `I` pura es el escalado de la identidad. -/
theorem combinacionJ_cero_der (u : Int) :
    combinacionJ u 0 = escalaM4 u idM4 := by
  simp [combinacionJ, combinacionM4, sumaM4, escalaM4, idM4, specM]

/-- La parte `J` pura es el escalado del generador. -/
theorem combinacionJ_cero_izq (v : Int) :
    combinacionJ 0 v = escalaM4 v J_Spec := by
  unfold combinacionJ J_Spec
  rw [combinacionM4_escala]
  congr 1 <;> grind

/-- El Spectre es `2 I + J_Spec`. -/
theorem combinacionJ_specM : combinacionJ 2 1 = specM := by
  decide

/-- El generador es `0 I + J_Spec`. -/
theorem combinacionJ_generador : combinacionJ 0 1 = J_Spec := by
  decide

/-- La inversa del Spectre es `2 I - J_Spec`. -/
theorem combinacionJ_inversa : combinacionJ 2 (-1) = combinacionM4 4 (-1) := by
  decide

/-- **Potencias positivas**: `M_Spec^n = a_n I + b_n J_Spec`. -/
theorem potencia_specM_combinacionJ (n : Nat) :
    potenciaM4 specM n = combinacionJ (parMu n).1 (parMu n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
      show mulM4 specM (potenciaM4 specM n) =
        combinacionJ (parMu (n + 1)).1 (parMu (n + 1)).2
      rw [ih, ← combinacionJ_specM, combinacionJ_mul, parMu_succ]
      congr 1 <;> grind

/-- **La inversa bilateral del Spectre**: `M_Spec^{-1} = 4 I - M_Spec`. -/
def inversaSpec : M4 := combinacionM4 4 (-1)

/-- La inversa bilateral es la deflacion de H44. -/
theorem inversaSpec_es_deflacion : inversaSpec = deflacionM := rfl

/-- La inversa bilateral es `2 I - J_Spec`. -/
theorem inversaSpec_forma : inversaSpec = combinacionJ 2 (-1) := by
  decide

/-- **Inversa por la izquierda y por la derecha**. -/
theorem inversa_spectre_bilateral :
    mulM4 specM inversaSpec = idM4 ∧
    mulM4 inversaSpec specM = idM4 := by
  constructor <;> decide

/-- **Potencias negativas**: `M_Spec^{-n} = a_n I - b_n J_Spec`. -/
theorem potencia_inversa_combinacionJ (n : Nat) :
    potenciaM4 inversaSpec n = combinacionJ (parMu n).1 (-(parMu n).2) := by
  induction n with
  | zero => decide
  | succ n ih =>
      show mulM4 inversaSpec (potenciaM4 inversaSpec n) =
        combinacionJ (parMu (n + 1)).1 (-(parMu (n + 1)).2)
      rw [ih, inversaSpec_forma, combinacionJ_mul, parMu_succ]
      congr 1 <;> grind

/-- **Identidades de cosh y sinh**: la parte par de las potencias es
`2 a_n I` y la parte impar es `2 b_n J_Spec`. -/
theorem cosh_sinh_potencias (n : Nat) :
    sumaM4 (potenciaM4 specM n) (potenciaM4 inversaSpec n) =
      escalaM4 (2 * (parMu n).1) idM4 ∧
    sumaM4 (potenciaM4 specM n)
        (escalaM4 (-1) (potenciaM4 inversaSpec n)) =
      escalaM4 (2 * (parMu n).2) J_Spec := by
  constructor
  · rw [potencia_specM_combinacionJ n, potencia_inversa_combinacionJ n,
        combinacionJ_suma]
    have h2 : (parMu n).2 + -(parMu n).2 = 0 := by grind
    rw [h2, combinacionJ_cero_der]
    congr 1
    grind
  · rw [potencia_specM_combinacionJ n, potencia_inversa_combinacionJ n,
        combinacionJ_escala, combinacionJ_suma]
    have h1 : (parMu n).1 + -1 * (parMu n).1 = 0 := by grind
    rw [h1, combinacionJ_cero_izq]
    congr 1
    grind

/-- **Descomposicion hiperbolica bilateral**: potencias positivas y negativas
del Spectre, sus productos inversos y las identidades par/impar. -/
theorem descomposicion_hiperbolica_bilateral (n : Nat) :
    potenciaM4 specM n = combinacionJ (parMu n).1 (parMu n).2 ∧
    potenciaM4 inversaSpec n =
      combinacionJ (parMu n).1 (-(parMu n).2) ∧
    mulM4 (potenciaM4 specM n) (potenciaM4 inversaSpec n) = idM4 ∧
    mulM4 (potenciaM4 inversaSpec n) (potenciaM4 specM n) = idM4 ∧
    sumaM4 (potenciaM4 specM n) (potenciaM4 inversaSpec n) =
      escalaM4 (2 * (parMu n).1) idM4 ∧
    sumaM4 (potenciaM4 specM n)
        (escalaM4 (-1) (potenciaM4 inversaSpec n)) =
      escalaM4 (2 * (parMu n).2) J_Spec := by
  refine ⟨potencia_specM_combinacionJ n,
          potencia_inversa_combinacionJ n, ?_, ?_,
          (cosh_sinh_potencias n).1, (cosh_sinh_potencias n).2⟩
  · rw [potencia_specM_combinacionJ n, potencia_inversa_combinacionJ n,
        combinacionJ_mul]
    have h1 : (parMu n).1 * (parMu n).1 +
        3 * ((parMu n).2 * -(parMu n).2) = 1 := by
      have h := pell3_invariante_inflacion n
      grind
    have h2 : (parMu n).1 * -(parMu n).2 + (parMu n).2 * (parMu n).1 = 0 := by
      grind
    rw [h1, h2, combinacionJ_uno]
  · rw [potencia_specM_combinacionJ n, potencia_inversa_combinacionJ n,
        combinacionJ_mul]
    have h1 : (parMu n).1 * (parMu n).1 +
        3 * (-(parMu n).2 * (parMu n).2) = 1 := by
      have h := pell3_invariante_inflacion n
      grind
    have h2 : (parMu n).1 * (parMu n).2 + -(parMu n).2 * (parMu n).1 = 0 := by
      grind
    rw [h1, h2, combinacionJ_uno]

/-! ## 3. Exactitud de la sucesion larga y aciclicidad del cono -/

/-- **Sucesion larga exacta del cono** de una aplicacion de cadena, en sus
seis tramos. -/
theorem sucesion_exacta_larga_cono (C D : Complejo3Int)
    (f : AplicacionCadena3 C D) :
    (∀ z : Int, (∃ p : Int × Int, conoD1 C D f p = z) ↔
      ∃ x : Int, ∃ y : Int, D.d1 y = z - f.f0 x) ∧
    (∀ z : Int, D.d1 z = 0 →
      ((∃ p : Int × Int, conoD2 C D f p = (z, 0)) ↔
        ∃ x : Int, C.d1 x = 0 ∧ ∃ y : Int, D.d2 y = z - f.f1 x)) ∧
    (∀ z : Int, D.d2 z = 0 →
      ((∃ x : Int, conoD3 C D f x = (z, 0)) ↔
        ∃ x : Int, C.d2 x = 0 ∧ z = f.f2 x)) ∧
    (∀ x : Int, (∃ y : Int, D.d1 y = f.f0 x) ↔
      ∃ y : Int, conoD1 C D f (y, x) = 0) ∧
    (∀ x : Int, C.d1 x = 0 →
      ((∃ y : Int, D.d2 y = f.f1 x) ↔
        ∃ y : Int, conoD2 C D f (y, x) = (0, 0))) ∧
    (∀ x : Int, C.d2 x = 0 →
      (f.f2 x = 0 ↔ conoD3 C D f x = (0, 0))) :=
  sucesion_larga_exacta

/-- **Criterio de cuasi-isomorfismo** en los tres grados: sobreyectividad e
inyectividad de `f_*` sobre homologia. -/
structure ConoCuasi (C D : Complejo3Int) (f : AplicacionCadena3 C D) : Prop where
  h0_sobre : ∀ z : Int, ∃ x : Int, ∃ y : Int, D.d1 y = z - f.f0 x
  h0_exacto : ∀ x : Int, (∃ y : Int, D.d1 y = f.f0 x) → ∃ y : Int, C.d1 y = x
  h1_sobre : ∀ z : Int, D.d1 z = 0 →
    ∃ x : Int, C.d1 x = 0 ∧ ∃ y : Int, D.d2 y = z - f.f1 x
  h1_exacto : ∀ x x' : Int, C.d1 x = 0 → C.d1 x' = 0 →
    (∃ y : Int, D.d2 y = f.f1 x - f.f1 x') → ∃ y : Int, C.d2 y = x - x'
  h2_sobre : ∀ z : Int, D.d2 z = 0 → ∃ x : Int, C.d2 x = 0 ∧ z = f.f2 x
  h2_exacto : ∀ x : Int, C.d2 x = 0 → f.f2 x = 0 → x = 0

/-- Un cono aciclico es un cuasi-isomorfismo. -/
theorem aciclico_implica_cuasi (C D : Complejo3Int)
    (f : AplicacionCadena3 C D)
    (h : ConoAciclico (C := C) (D := D) (f := f)) :
    ConoCuasi C D f := by
  have hq := cuasi_isomorfismo h
  exact
    { h0_sobre := hq.1.1
      h0_exacto := hq.1.2
      h1_sobre := hq.2.1.1
      h1_exacto := hq.2.1.2
      h2_sobre := hq.2.2.1
      h2_exacto := hq.2.2.2 }

/-- Un cuasi-isomorfismo vuelve aciclico el cono. -/
theorem cuasi_implica_aciclico (C D : Complejo3Int)
    (f : AplicacionCadena3 C D) (h : ConoCuasi C D f) :
    ConoAciclico (C := C) (D := D) (f := f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨x, y, hy⟩ := h.h0_sobre z
    refine ⟨(y, x), ?_⟩
    show D.d1 y + f.f0 x = z
    omega
  · rintro ⟨y, x⟩ hp
    have hp' : D.d1 y + f.f0 x = 0 := hp
    have hb : ∃ y' : Int, D.d1 y' = f.f0 x :=
      ⟨-y, by
        rw [UnificacionMaestraH40.d1_neg D y]
        omega⟩
    obtain ⟨u, hu⟩ := h.h0_exacto x hb
    have hz : D.d1 (y + f.f1 u) = 0 := by
      rw [D.d1_add, ← f.f0_d1 u, hu]
      omega
    obtain ⟨x₁, hx₁, y₁, hy₁⟩ := h.h1_sobre (y + f.f1 u) hz
    refine ⟨(y₁, x₁ + (-u)), ?_⟩
    have hc1 : C.d1 (x₁ + (-u)) = -x := by
      rw [C.d1_add, aditivo_neg C.d1 C.d1_add u, hu, hx₁]
      omega
    have hf1 : f.f1 (x₁ + (-u)) = f.f1 x₁ - f.f1 u := by
      rw [f.f1_add, aditivo_neg f.f1 f.f1_add u]
      omega
    show (D.d2 y₁ + f.f1 (x₁ + (-u)), -(C.d1 (x₁ + (-u)))) = (y, x)
    rw [hc1, hf1, hy₁]
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨y, x⟩ hp
    have h1 : D.d2 y + f.f1 x = 0 := by
      simpa [DiedralD12ConectorConoAdicionSpectreH41.conoD2] using congrArg Prod.fst hp
    have h2 : -(C.d1 x) = 0 := by
      simpa [DiedralD12ConectorConoAdicionSpectreH41.conoD2] using congrArg Prod.snd hp
    have hx : C.d1 x = 0 := by omega
    have hb : ∃ y' : Int, D.d2 y' = f.f1 x - f.f1 0 :=
      ⟨-y, by
        rw [aditivo_cero f.f1 f.f1_add, UnificacionMaestraH40.d2_neg D y]
        omega⟩
    obtain ⟨u, hu⟩ := h.h1_exacto x 0 hx (by rw [aditivo_cero C.d1 C.d1_add]) hb
    have hx2 : C.d2 u = x := by
      omega
    have hz : D.d2 (y + f.f2 u) = 0 := by
      rw [D.d2_add, ← f.f1_d2 u, hx2]
      omega
    obtain ⟨x₂, hx₂, hz₂⟩ := h.h2_sobre (y + f.f2 u) hz
    refine ⟨x₂ + (-u), ?_⟩
    have hc2 : C.d2 (x₂ + (-u)) = -x := by
      rw [C.d2_add, aditivo_neg C.d2 C.d2_add u, hx₂, hx2]
      omega
    have hf2 : f.f2 (x₂ + (-u)) = f.f2 x₂ - f.f2 u := by
      rw [f.f2_add, aditivo_neg f.f2 f.f2_add u]
      omega
    show (f.f2 (x₂ + (-u)), -(C.d2 (x₂ + (-u)))) = (y, x)
    rw [hc2, hf2]
    simp only [Prod.mk.injEq]
    omega
  · intro x hx
    have h1 : f.f2 x = 0 := by
      simpa [DiedralD12ConectorConoAdicionSpectreH41.conoD3] using congrArg Prod.fst hx
    have h2 : -(C.d2 x) = 0 := by
      simpa [DiedralD12ConectorConoAdicionSpectreH41.conoD3] using congrArg Prod.snd hx
    exact h.h2_exacto x (by omega) h1

/-- **Exactitud total equivale a aciclicidad del cono**: el complejo cono es
aciclico si y solo si `f_*` es isomorfismo en los tres grados. -/
theorem cuasi_isomorfismo_ssi_cono_aciclico (C D : Complejo3Int)
    (f : AplicacionCadena3 C D) :
    ConoAciclico (C := C) (D := D) (f := f) ↔ ConoCuasi C D f :=
  ⟨aciclico_implica_cuasi C D f, cuasi_implica_aciclico C D f⟩

/-! ## 4. Identidades de Catalan en Pell-3 -/

/-- **Identidad de Catalan para `a`**: para `k <= n`,
`a_{n-k} a_{n+k} - a_n^2 = 3 b_k^2`. -/
theorem catalan_a_pell3 (n k : Nat) (hk : k ≤ n) :
    (parMu (n - k)).1 * (parMu (n + k)).1 -
        (parMu n).1 * (parMu n).1 =
      3 * ((parMu k).2 * (parMu k).2) := by
  have ha := (pell_adicion k n).1
  have hb := (diferencia_pell3 k n hk).1
  have hn := pell3_invariante_inflacion n
  have hk' := pell3_invariante_inflacion k
  rw [show n + k = k + n by omega, ha, hb]
  grind

/-- **Identidad de Catalan para `b`**: para `k <= n`,
`b_n^2 - b_{n-k} b_{n+k} = b_k^2`. -/
theorem catalan_b_pell3 (n k : Nat) (hk : k ≤ n) :
    (parMu n).2 * (parMu n).2 -
        (parMu (n - k)).2 * (parMu (n + k)).2 =
      (parMu k).2 * (parMu k).2 := by
  have ha := (pell_adicion k n).2
  have hb := (diferencia_pell3 k n hk).2
  have hn := pell3_invariante_inflacion n
  have hk' := pell3_invariante_inflacion k
  rw [show n + k = k + n by omega, ha, hb]
  grind

/-- Ejemplos de Catalan: `(n, k) = (2, 1)` y `(3, 2)`. -/
theorem catalan_ejemplos :
    (parMu 1).1 * (parMu 3).1 - (parMu 2).1 * (parMu 2).1 =
        3 * ((parMu 1).2 * (parMu 1).2) ∧
    (parMu 2).2 * (parMu 2).2 - (parMu 1).2 * (parMu 3).2 =
        (parMu 1).2 * (parMu 1).2 ∧
    (parMu 1).1 * (parMu 5).1 - (parMu 3).1 * (parMu 3).1 =
        3 * ((parMu 2).2 * (parMu 2).2) := by
  decide

/-! ## 5. Divisibilidad en Pell-3 -/

/-- **Divisibilidad de `b` en multiplos**: `b_m` divide a `b_{k m}`. -/
theorem divisibilidad_b_pell3 (k m : Nat) :
    (parMu m).2 ∣ (parMu (k * m)).2 :=
  divisibilidad_escalas_pell3 k m

/-- **Resto de `a` en el doble**: `a_k` divide a `a_{2k} + 1`, por lo que
`a_k` nunca divide a `a_{2k}`. -/
theorem resto_a_doble_pell3 (k : Nat) :
    (parMu k).1 ∣ (parMu (2 * k)).1 + 1 := by
  rw [(pell_duplicacion k).1]
  refine ⟨2 * (parMu k).1, ?_⟩
  grind

/-- **Paso de divisibilidad de `a`**: si `a_k` divide a `a_m`, entonces
divide a `a_{m+2k}` (pasando por `b_{m+k}`). -/
theorem paso_divisibilidad_a_pell3 (k m : Nat)
    (h : (parMu k).1 ∣ (parMu m).1) :
    (parMu k).1 ∣ (parMu (m + 2 * k)).1 := by
  obtain ⟨c, hc⟩ := h
  have hb : (parMu k).1 ∣ (parMu (m + k)).2 := by
    have h := (pell_adicion m k).2
    rw [h]
    refine ⟨c * (parMu k).2 + (parMu m).2, ?_⟩
    rw [hc]
    grind
  have ha : (parMu (m + 2 * k)).1 =
      (parMu (m + k)).1 * (parMu k).1 +
        3 * ((parMu (m + k)).2 * (parMu k).2) := by
    have h := (pell_adicion (m + k) k).1
    rwa [show m + k + k = m + 2 * k by omega] at h
  obtain ⟨d, hd⟩ := hb
  rw [ha, hd]
  refine ⟨(parMu (m + k)).1 + 3 * (d * (parMu k).2), ?_⟩
  grind

/-- **Divisibilidad de `a` en multiplos impares**: `a_k` divide a
`a_{(2q+1)k}`. -/
theorem divisibilidad_a_impar_pell3 (k q : Nat) :
    (parMu k).1 ∣ (parMu ((2 * q + 1) * k)).1 := by
  induction q with
  | zero =>
      have h : (2 * 0 + 1) * k = k := by grind
      rw [h]
      exact Int.dvd_refl _
  | succ q ih =>
      have hstep := paso_divisibilidad_a_pell3 k ((2 * q + 1) * k) ih
      rwa [show (2 * q + 1) * k + 2 * k =
        (2 * (q + 1) + 1) * k by grind] at hstep

/-- Ejemplos de divisibilidad: impares si, dobles no. -/
theorem divisibilidad_ejemplos_h47 :
    (parMu 2).1 ∣ (parMu 6).1 ∧
    (parMu 3).1 ∣ (parMu 15).1 ∧
    (parMu 2).1 ∣ (parMu 8).2 ∧
    (parMu 2).1 ∣ (parMu 4).1 + 1 := by
  decide

/-! ## 6. Sello conjunto -/

/-- **Cierre H47**: generador hiperbolico `J_Spec = M_Spec - 2 I` con
`J^2 = 3 I`, potencias bilaterales `M^{±n} = a_n I ± b_n J`, exactitud de la
sucesion del cono equivalente a aciclicidad, identidades de Catalan y
divisibilidad en Pell-3. -/
theorem cierre_h47 (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (n k q : Nat) (hk : k ≤ n) :
    mulM4 J_Spec J_Spec = escalaM4 3 idM4 ∧
    trazaM4 J_Spec = 0 ∧
    detM4 J_Spec = 9 ∧
    potenciaM4 specM n = combinacionJ (parMu n).1 (parMu n).2 ∧
    potenciaM4 inversaSpec n =
      combinacionJ (parMu n).1 (-(parMu n).2) ∧
    mulM4 (potenciaM4 specM n) (potenciaM4 inversaSpec n) = idM4 ∧
    sumaM4 (potenciaM4 specM n) (potenciaM4 inversaSpec n) =
      escalaM4 (2 * (parMu n).1) idM4 ∧
    sumaM4 (potenciaM4 specM n)
        (escalaM4 (-1) (potenciaM4 inversaSpec n)) =
      escalaM4 (2 * (parMu n).2) J_Spec ∧
    (ConoAciclico (C := C) (D := D) (f := f) ↔ ConoCuasi C D f) ∧
    ((parMu (n - k)).1 * (parMu (n + k)).1 -
        (parMu n).1 * (parMu n).1 =
      3 * ((parMu k).2 * (parMu k).2)) ∧
    ((parMu n).2 * (parMu n).2 -
        (parMu (n - k)).2 * (parMu (n + k)).2 =
      (parMu k).2 * (parMu k).2) ∧
    ((parMu k).1 ∣ (parMu ((2 * q + 1) * k)).1) ∧
    ((parMu k).1 ∣ (parMu (2 * k)).1 + 1) := by
  refine ⟨cuadrado_generador_hiperbolico,
          traza_generador_hiperbolico,
          determinante_generador_hiperbolico,
          potencia_specM_combinacionJ n,
          potencia_inversa_combinacionJ n,
          (descomposicion_hiperbolica_bilateral n).2.2.1,
          (cosh_sinh_potencias n).1,
          (cosh_sinh_potencias n).2,
          cuasi_isomorfismo_ssi_cono_aciclico C D f,
          catalan_a_pell3 n k hk,
          catalan_b_pell3 n k hk,
          divisibilidad_a_impar_pell3 k q,
          resto_a_doble_pell3 k⟩

/-! ## 7. Certificado de axiomas -/

#print axioms J_Spec_matriz
#print axioms cuadrado_generador_hiperbolico
#print axioms traza_generador_hiperbolico
#print axioms determinante_generador_hiperbolico
#print axioms accion_generador_formas_GH_GK
#print axioms combinacionJ_suma
#print axioms combinacionJ_escala
#print axioms combinacionJ_mul
#print axioms combinacionJ_uno
#print axioms combinacionJ_cero
#print axioms combinacionJ_cero_der
#print axioms combinacionJ_cero_izq
#print axioms combinacionJ_specM
#print axioms combinacionJ_generador
#print axioms combinacionJ_inversa
#print axioms potencia_specM_combinacionJ
#print axioms inversaSpec_es_deflacion
#print axioms inversaSpec_forma
#print axioms inversa_spectre_bilateral
#print axioms potencia_inversa_combinacionJ
#print axioms cosh_sinh_potencias
#print axioms descomposicion_hiperbolica_bilateral
#print axioms sucesion_exacta_larga_cono
#print axioms aciclico_implica_cuasi
#print axioms cuasi_implica_aciclico
#print axioms cuasi_isomorfismo_ssi_cono_aciclico
#print axioms catalan_a_pell3
#print axioms catalan_b_pell3
#print axioms catalan_ejemplos
#print axioms divisibilidad_b_pell3
#print axioms resto_a_doble_pell3
#print axioms paso_divisibilidad_a_pell3
#print axioms divisibilidad_a_impar_pell3
#print axioms divisibilidad_ejemplos_h47
#print axioms cierre_h47

end GeneradorHiperbolicoSpectreExactaConoCatalanPellH47
