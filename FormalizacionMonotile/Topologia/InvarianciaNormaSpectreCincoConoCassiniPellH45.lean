import FormalizacionMonotile.Topologia.DeflacionSpectreHomotopiaConoBezoutPellH44

/-!
# InvarianciaNormaSpectreCincoConoCassiniPellH45

H44 cerro la deflacion entera del Spectre, el escalado cuadratico de las
formas de Gram, la homotopia de cadena y las leyes de Bezout pares.  H45
anade cinco piezas:

* **Reduccion lineal de las potencias.**  Como `specM^2 = 4 specM - I`, toda
  potencia del Spectre es combinacion entera de `I` y `specM`.  La forma
  normal de H43 usa el par `(a_n, b_n)`; aqui se reduce el coeficiente de
  `I` al par consecutivo: `specM^(n+1) = b_{n+1} specM - b_n I`, es decir
  `potenciaM4 specM (n+1) = combinacionM4 (-(parMu n).2) ((parMu (n+1)).2)`.
* **Invariancia de la norma.**  La accion de `specM^n` sobre `Z[zeta12]` es
  la multiplicacion por `mu^n`, luego conserva la norma ciclotomica:
  `N(specM^n v) = N(v)`.  La forma bicuadratica
  `Q_H(v)^2 - 3 Q_K(v)^2` es exactamente `4 N(v)`, asi que tambien es
  invariante bajo toda potencia del Spectre.
* **Funtorialidad del cono.**  Las aplicaciones de conos tienen identidad y
  composicion, y ambas respetan los diferenciales: `idCono` y `compCono`
  forman una categoria sobre cada par de aplicaciones de cadena.
* **Lema de los cinco constructivo.**  Un isomorfismo de conos (inversas
  grado a grado y preservacion del cero) transporta la aciclicidad de un
  cono al otro.  En particular, dos aplicaciones homotopicas tienen conos
  simultaneamente aciclicos y, por el criterio de H42, el mismo
  cuasi-isomorfismo.
* **Cassini y suma de indices.**  La identidad de Cassini se escribe como
  determinante de la matriz de dos pasos, y la adicion de Pell-3 da
  `b_{m+n+1} = b_{m+1} b_{n+1} - b_m b_n` y
  `a_{m+n+1} = a_{m+1} a_n + 3 b_{m+1} b_n`.

Todo es aritmetica exacta sobre `Int`; sin `sorry`, sin `native_decide`, sin
Mathlib y sin axiomas propios.
-/

namespace InvarianciaNormaSpectreCincoConoCassiniPellH45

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
open UnificacionMaestraH40

/-! ## 1. Reduccion lineal de las potencias del Spectre -/

/-- **Coeficiente lineal reducido**:
`a_{n+1} - 2 b_{n+1} = -b_n`. -/
theorem parMu_a_sub_dos_b (n : Nat) :
    (parMu (n + 1)).1 - 2 * (parMu (n + 1)).2 = -(parMu n).2 := by
  rw [parMu_succ]
  simp
  omega

/-- **Reduccion lineal de la potencia**: `specM^(n+1) = b_{n+1} specM -
b_n I`. -/
theorem potencia_spectre_lineal (n : Nat) :
    potenciaM4 specM (n + 1) =
      combinacionM4 (-(parMu n).2) ((parMu (n + 1)).2) := by
  rw [potencia_specM_forma (n + 1), parMu_a_sub_dos_b]

/-- La reduccion lineal escrita con `sumaM4` y `escalaM4`. -/
theorem potencia_spectre_lineal_forma (n : Nat) :
    potenciaM4 specM (n + 1) =
      sumaM4 (escalaM4 (-(parMu n).2) idM4)
             (escalaM4 ((parMu (n + 1)).2) specM) := by
  rw [potencia_spectre_lineal, combinacionM4]

/-- **Ejemplos de la reduccion lineal**: los primeros pasos explicitos. -/
theorem potencia_spectre_lineal_explicito :
    potenciaM4 specM 1 = combinacionM4 (-(parMu 0).2) ((parMu 1).2) ∧
    potenciaM4 specM 2 = combinacionM4 (-(parMu 1).2) ((parMu 2).2) ∧
    potenciaM4 specM 3 = combinacionM4 (-(parMu 2).2) ((parMu 3).2) ∧
    potenciaM4 specM 4 = combinacionM4 (-(parMu 3).2) ((parMu 4).2) := by
  decide

/-! ## 2. Invariancia de la norma ciclotomica y bicuadratica -/

/-- El uno de `Z[zeta12]` es neutro por la izquierda para el producto. -/
theorem mulZ12_uno_izq (v : Z12) : mulZ12 unoZ v = v := by
  obtain ⟨a0, a1, a2, a3⟩ := v
  simp [mulZ12, unoZ]

/-- **La accion de `specM^n` es la multiplicacion por `mu^n`**:
`actM4 (specM^n) v = mu^n * v`. -/
theorem actM4_potencia_specM (n : Nat) (v : Z12) :
    actM4 (potenciaM4 specM n) v = mulZ12 (potenciaZ12 n muSpectre) v := by
  induction n with
  | zero =>
      show actM4 idM4 v = mulZ12 unoZ v
      rw [mulZ12_uno_izq]
      obtain ⟨a0, a1, a2, a3⟩ := v
      simp [actM4, idM4]
  | succ n ih =>
      show actM4 (mulM4 specM (potenciaM4 specM n)) v =
        mulZ12 (mulZ12 muSpectre (potenciaZ12 n muSpectre)) v
      rw [act_mulM4, specM_act, ih, ← mul_asoc]

/-- **La accion del Spectre conserva la norma ciclotomica**:
`N(specM^n v) = N(v)`. -/
theorem invariancia_norma_spectre (n : Nat) (v : Z12) :
    normaPunto (actM4 (potenciaM4 specM n) v) = normaPunto v := by
  rw [actM4_potencia_specM, norma_multiplicativa, potencia_mu_norma]
  simp

/-- La forma bicuadratica `Q_H(v)^2 - 3 Q_K(v)^2`. -/
def normaBicuadratica (v : Z12) : Int :=
  formaCuadratica4 GH v * formaCuadratica4 GH v -
    3 * (formaCuadratica4 GK v * formaCuadratica4 GK v)

/-- **Identidad maestra en forma bicuadratica**: `Q_bic(v) = 4 N(v)`. -/
theorem norma_bicuadratica_cuatro_norma (v : Z12) :
    normaBicuadratica v = 4 * normaPunto v := by
  rw [normaBicuadratica]
  exact (norma_maestra v).symm

/-- **La forma bicuadratica es invariante bajo toda potencia del Spectre**:
`Q_bic(specM^n v) = Q_bic(v)`. -/
theorem invariancia_norma_bicuadratica_spectre (n : Nat) (v : Z12) :
    normaBicuadratica (actM4 (potenciaM4 specM n) v) =
      normaBicuadratica v := by
  simp only [norma_bicuadratica_cuatro_norma]
  rw [invariancia_norma_spectre n v]

/-- **Ejemplos de invariancia**: la norma se conserva en los primeros pasos
para el generador `1` y para `mu`. -/
theorem invariancia_norma_explicita :
    normaPunto (actM4 (potenciaM4 specM 0) (1, 0, 0, 0)) = 1 ∧
    normaPunto (actM4 (potenciaM4 specM 1) (1, 0, 0, 0)) = 1 ∧
    normaPunto (actM4 (potenciaM4 specM 2) (1, 0, 0, 0)) = 1 ∧
    normaPunto (actM4 (potenciaM4 specM 3) (1, 0, 0, 0)) = 1 := by
  decide

/-! ## 3. Funtorialidad del cono -/

/-- **Identidad del cono**: la aplicacion de complejos identidad. -/
def idCono {C D : Complejo3Int} (s : AplicacionCadena3 C D) :
    AplicacionCono3 s s where
  psi0 := fun x => x
  psi1 := fun p => p
  psi2 := fun p => p
  psi3 := fun x => x
  conmuta_d1 := fun _ => rfl
  conmuta_d2 := fun _ => rfl
  conmuta_d3 := fun _ => rfl

/-- **Composicion de aplicaciones de conos**. -/
def compCono {C D : Complejo3Int} {s t u : AplicacionCadena3 C D}
    (F : AplicacionCono3 t u) (G : AplicacionCono3 s t) :
    AplicacionCono3 s u where
  psi0 := fun x => F.psi0 (G.psi0 x)
  psi1 := fun p => F.psi1 (G.psi1 p)
  psi2 := fun p => F.psi2 (G.psi2 p)
  psi3 := fun x => F.psi3 (G.psi3 x)
  conmuta_d1 := by
    intro p
    show F.psi0 (G.psi0 (conoD1 C D s p)) =
      conoD1 C D u (F.psi1 (G.psi1 p))
    rw [G.conmuta_d1 p, F.conmuta_d1 (G.psi1 p)]
  conmuta_d2 := by
    intro p
    show F.psi1 (G.psi1 (conoD2 C D s p)) =
      conoD2 C D u (F.psi2 (G.psi2 p))
    rw [G.conmuta_d2 p, F.conmuta_d2 (G.psi2 p)]
  conmuta_d3 := by
    intro x
    show F.psi2 (G.psi2 (conoD3 C D s x)) =
      conoD3 C D u (F.psi3 (G.psi3 x))
    rw [G.conmuta_d3 x, F.conmuta_d3 (G.psi3 x)]

/-- **Neutro por la izquierda**: `idCono t * F = F`. -/
theorem funtorialidad_cono_id_izq {C D : Complejo3Int}
    {s t : AplicacionCadena3 C D} (F : AplicacionCono3 s t)
    (p : Int × Int) (x : Int) :
    (compCono (idCono t) F).psi0 x = F.psi0 x ∧
    (compCono (idCono t) F).psi1 p = F.psi1 p ∧
    (compCono (idCono t) F).psi2 p = F.psi2 p ∧
    (compCono (idCono t) F).psi3 x = F.psi3 x := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Neutro por la derecha**: `F * idCono s = F`. -/
theorem funtorialidad_cono_id_der {C D : Complejo3Int}
    {s t : AplicacionCadena3 C D} (F : AplicacionCono3 s t)
    (p : Int × Int) (x : Int) :
    (compCono F (idCono s)).psi0 x = F.psi0 x ∧
    (compCono F (idCono s)).psi1 p = F.psi1 p ∧
    (compCono F (idCono s)).psi2 p = F.psi2 p ∧
    (compCono F (idCono s)).psi3 x = F.psi3 x := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Asociatividad del cono**: `(H * G) * F = H * (G * F)`. -/
theorem funtorialidad_cono_asoc {C D : Complejo3Int}
    {s t u v : AplicacionCadena3 C D} (H : AplicacionCono3 u v)
    (G : AplicacionCono3 t u) (F : AplicacionCono3 s t)
    (p : Int × Int) (x : Int) :
    (compCono (compCono H G) F).psi0 x =
      (compCono H (compCono G F)).psi0 x ∧
    (compCono (compCono H G) F).psi1 p =
      (compCono H (compCono G F)).psi1 p ∧
    (compCono (compCono H G) F).psi2 p =
      (compCono H (compCono G F)).psi2 p ∧
    (compCono (compCono H G) F).psi3 x =
      (compCono H (compCono G F)).psi3 x := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 4. Isomorfismo de conos y lema de los cinco constructivo -/

/-- **Isomorfismo de conos**: inversas grado a grado y preservacion del cero
en los cuatro grados. -/
structure IsomorfismoCono {C D : Complejo3Int}
    {s t : AplicacionCadena3 C D} (F : AplicacionCono3 s t) where
  inv0 : Int → Int
  inv1 : Int × Int → Int × Int
  inv2 : Int × Int → Int × Int
  inv3 : Int → Int
  izq0 : ∀ x : Int, inv0 (F.psi0 x) = x
  der0 : ∀ x : Int, F.psi0 (inv0 x) = x
  izq1 : ∀ p : Int × Int, inv1 (F.psi1 p) = p
  der1 : ∀ p : Int × Int, F.psi1 (inv1 p) = p
  izq2 : ∀ p : Int × Int, inv2 (F.psi2 p) = p
  der2 : ∀ p : Int × Int, F.psi2 (inv2 p) = p
  izq3 : ∀ x : Int, inv3 (F.psi3 x) = x
  der3 : ∀ x : Int, F.psi3 (inv3 x) = x
  cero0 : F.psi0 0 = 0
  cero1 : F.psi1 (0, 0) = (0, 0)
  cero2 : F.psi2 (0, 0) = (0, 0)
  cero3 : F.psi3 0 = 0

/-- Un isomorfismo de conos es inyectivo en grado `0`. -/
theorem isomorfismoCono_inyectivo_psi0 {C D : Complejo3Int}
    {s t : AplicacionCadena3 C D} {F : AplicacionCono3 s t}
    (I : IsomorfismoCono F) {x y : Int} (h : F.psi0 x = F.psi0 y) :
    x = y := by
  calc
    x = I.inv0 (F.psi0 x) := (I.izq0 x).symm
    _ = I.inv0 (F.psi0 y) := by rw [h]
    _ = y := I.izq0 y

/-- Un isomorfismo de conos es inyectivo en grado `1`. -/
theorem isomorfismoCono_inyectivo_psi1 {C D : Complejo3Int}
    {s t : AplicacionCadena3 C D} {F : AplicacionCono3 s t}
    (I : IsomorfismoCono F) {p q : Int × Int} (h : F.psi1 p = F.psi1 q) :
    p = q := by
  calc
    p = I.inv1 (F.psi1 p) := (I.izq1 p).symm
    _ = I.inv1 (F.psi1 q) := by rw [h]
    _ = q := I.izq1 q

/-- Un isomorfismo de conos es inyectivo en grado `2`. -/
theorem isomorfismoCono_inyectivo_psi2 {C D : Complejo3Int}
    {s t : AplicacionCadena3 C D} {F : AplicacionCono3 s t}
    (I : IsomorfismoCono F) {p q : Int × Int} (h : F.psi2 p = F.psi2 q) :
    p = q := by
  calc
    p = I.inv2 (F.psi2 p) := (I.izq2 p).symm
    _ = I.inv2 (F.psi2 q) := by rw [h]
    _ = q := I.izq2 q

/-- Un isomorfismo de conos es inyectivo en grado `3`. -/
theorem isomorfismoCono_inyectivo_psi3 {C D : Complejo3Int}
    {s t : AplicacionCadena3 C D} {F : AplicacionCono3 s t}
    (I : IsomorfismoCono F) {x y : Int} (h : F.psi3 x = F.psi3 y) :
    x = y := by
  calc
    x = I.inv3 (F.psi3 x) := (I.izq3 x).symm
    _ = I.inv3 (F.psi3 y) := by rw [h]
    _ = y := I.izq3 y

/-- El isomorfismo `Psi_h` de H44 es un isomorfismo de conos. -/
def isomorfismoCono_Psi {C D : Complejo3Int}
    {f g : AplicacionCadena3 C D} (H : HomotopiaCadena3 f g) :
    IsomorfismoCono (Psi H) where
  inv0 := fun y => y
  inv1 := fun p => (p.1 + H.h0 p.2, p.2)
  inv2 := fun p => (p.1 + H.h1 p.2, p.2)
  inv3 := fun x => x
  izq0 := fun _ => rfl
  der0 := fun _ => rfl
  izq1 := by
    intro p
    obtain ⟨y, x⟩ := p
    show (y - H.h0 x + H.h0 x, x) = (y, x)
    exact Prod.ext (by omega) rfl
  der1 := by
    intro p
    obtain ⟨y, x⟩ := p
    show (y + H.h0 x - H.h0 x, x) = (y, x)
    exact Prod.ext (by omega) rfl
  izq2 := by
    intro p
    obtain ⟨z, x⟩ := p
    show (z - H.h1 x + H.h1 x, x) = (z, x)
    exact Prod.ext (by omega) rfl
  der2 := by
    intro p
    obtain ⟨z, x⟩ := p
    show (z + H.h1 x - H.h1 x, x) = (z, x)
    exact Prod.ext (by omega) rfl
  izq3 := fun _ => rfl
  der3 := fun _ => rfl
  cero0 := rfl
  cero1 := by
    show (0 - H.h0 0, 0) = (0, 0)
    rw [aditivo_cero H.h0 H.h0_add]
    rfl
  cero2 := by
    show (0 - H.h1 0, 0) = (0, 0)
    rw [aditivo_cero H.h1 H.h1_add]
    rfl
  cero3 := rfl

/-- La inversa `Psi_h^(-1)` de H44 tambien es un isomorfismo de conos. -/
def isomorfismoCono_PsiInv {C D : Complejo3Int}
    {f g : AplicacionCadena3 C D} (H : HomotopiaCadena3 f g) :
    IsomorfismoCono (PsiInv H) where
  inv0 := fun y => y
  inv1 := fun p => (p.1 - H.h0 p.2, p.2)
  inv2 := fun p => (p.1 - H.h1 p.2, p.2)
  inv3 := fun x => x
  izq0 := fun _ => rfl
  der0 := fun _ => rfl
  izq1 := by
    intro p
    obtain ⟨y, x⟩ := p
    show (y + H.h0 x - H.h0 x, x) = (y, x)
    exact Prod.ext (by omega) rfl
  der1 := by
    intro p
    obtain ⟨y, x⟩ := p
    show (y - H.h0 x + H.h0 x, x) = (y, x)
    exact Prod.ext (by omega) rfl
  izq2 := by
    intro p
    obtain ⟨z, x⟩ := p
    show (z + H.h1 x - H.h1 x, x) = (z, x)
    exact Prod.ext (by omega) rfl
  der2 := by
    intro p
    obtain ⟨z, x⟩ := p
    show (z - H.h1 x + H.h1 x, x) = (z, x)
    exact Prod.ext (by omega) rfl
  izq3 := fun _ => rfl
  der3 := fun _ => rfl
  cero0 := rfl
  cero1 := by
    show (0 + H.h0 0, 0) = (0, 0)
    rw [aditivo_cero H.h0 H.h0_add]
    rfl
  cero2 := by
    show (0 + H.h1 0, 0) = (0, 0)
    rw [aditivo_cero H.h1 H.h1_add]
    rfl
  cero3 := rfl

/-- **Lema de los cinco constructivo**: un isomorfismo de conos transporta
la aciclicidad del cono de origen al cono de destino. -/
theorem lema_cinco_cono_aciclico {C D : Complejo3Int}
    {s t : AplicacionCadena3 C D} (F : AplicacionCono3 s t)
    (I : IsomorfismoCono F)
    (h : ConoAciclico (C := C) (D := D) (f := s)) :
    ConoAciclico (C := C) (D := D) (f := t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨p, hp⟩ := h.1 (I.inv0 z)
    refine ⟨F.psi1 p, ?_⟩
    rw [← F.conmuta_d1 p, hp, I.der0 z]
  · intro p hp
    have hciclo : conoD1 C D s (I.inv1 p) = 0 := by
      apply isomorfismoCono_inyectivo_psi0 I
      rw [F.conmuta_d1 (I.inv1 p), I.der1 p, hp, I.cero0]
    obtain ⟨q, hq⟩ := h.2.1 (I.inv1 p) hciclo
    refine ⟨F.psi2 q, ?_⟩
    rw [← F.conmuta_d2 q, hq, I.der1 p]
  · intro p hp
    have hciclo : conoD2 C D s (I.inv2 p) = (0, 0) := by
      apply isomorfismoCono_inyectivo_psi1 I
      rw [F.conmuta_d2 (I.inv2 p), I.der2 p, hp, I.cero1]
    obtain ⟨w, hw⟩ := h.2.2.1 (I.inv2 p) hciclo
    refine ⟨F.psi3 w, ?_⟩
    rw [← F.conmuta_d3 w, hw, I.der2 p]
  · intro x hx
    have hx' : DiedralD12ConectorConoAdicionSpectreH41.conoD3 C D s
        (I.inv3 x) = (0, 0) := by
      apply isomorfismoCono_inyectivo_psi2 I
      rw [F.conmuta_d3 (I.inv3 x), I.der3 x, hx, I.cero2]
    have hzero := h.2.2.2 (I.inv3 x) hx'
    rw [← I.der3 x, hzero, I.cero3]

/-- **Criterio del lema de los cinco**: bajo un isomorfismo de conos, la
aciclicidad de un cono implica el cuasi-isomorfismo del otro. -/
theorem lema_cinco_cono_cuasi_isomorfismo {C D : Complejo3Int}
    {s t : AplicacionCadena3 C D} (F : AplicacionCono3 s t)
    (I : IsomorfismoCono F)
    (h : ConoAciclico (C := C) (D := D) (f := s)) :
    ((∀ z : Int, ∃ x : Int, ∃ y : Int, D.d1 y = z - t.f0 x) ∧
     (∀ x : Int, (∃ y : Int, D.d1 y = t.f0 x) → ∃ y : Int, C.d1 y = x)) ∧
    ((∀ z : Int, D.d1 z = 0 →
      ∃ x : Int, C.d1 x = 0 ∧ ∃ y : Int, D.d2 y = z - t.f1 x) ∧
     (∀ x x' : Int, C.d1 x = 0 → C.d1 x' = 0 →
      (∃ y : Int, D.d2 y = t.f1 x - t.f1 x') →
      ∃ y : Int, C.d2 y = x - x')) ∧
    ((∀ z : Int, D.d2 z = 0 →
      ∃ x : Int, C.d2 x = 0 ∧ z = t.f2 x) ∧
     (∀ x : Int, C.d2 x = 0 → t.f2 x = 0 → x = 0)) :=
  cuasi_isomorfismo (lema_cinco_cono_aciclico F I h)

/-- **La aciclicidad es invariante por homotopia de cadena**. -/
theorem aciclicidad_conos_homotopicos {C D : Complejo3Int}
    {f g : AplicacionCadena3 C D} (H : HomotopiaCadena3 f g) :
    ConoAciclico (C := C) (D := D) (f := f) ↔
      ConoAciclico (C := C) (D := D) (f := g) := by
  constructor
  · intro h
    exact lema_cinco_cono_aciclico (PsiInv H) (isomorfismoCono_PsiInv H) h
  · intro h
    exact lema_cinco_cono_aciclico (Psi H) (isomorfismoCono_Psi H) h

/-! ## 5. Cassini e identidades de suma de indices para Pell-3 -/

/-- **Cassini como determinante**: las matrices de dos pasos tienen
determinantes `3` y `-1`. -/
theorem cassini_determinante_pell3 (n : Nat) :
    (parMu (n + 2)).1 * (parMu n).1 -
        (parMu (n + 1)).1 * (parMu (n + 1)).1 = 3 ∧
    (parMu (n + 2)).2 * (parMu n).2 -
        (parMu (n + 1)).2 * (parMu (n + 1)).2 = -1 :=
  ⟨cassini_a n, cassini_b n⟩

/-- **Suma de indices en la componente `b`**:
`b_{m+n+1} = b_{m+1} b_{n+1} - b_m b_n`. -/
theorem suma_indices_b_pell3 (m n : Nat) :
    (parMu (m + n + 1)).2 =
      (parMu (m + 1)).2 * (parMu (n + 1)).2 -
        (parMu m).2 * (parMu n).2 := by
  have h1 := pell_adicion (m + n) 1
  have h2 := pell_adicion m n
  rw [h1.2, h2.1, h2.2, parMu_succ m, parMu_succ n]
  simp only [parMu_uno]
  grind

/-- **Suma de indices en la componente `a`**:
`a_{m+n+1} = a_{m+1} a_n + 3 b_{m+1} b_n`. -/
theorem suma_indices_a_pell3 (m n : Nat) :
    (parMu (m + n + 1)).1 =
      (parMu (m + 1)).1 * (parMu n).1 +
        3 * ((parMu (m + 1)).2 * (parMu n).2) := by
  have h1 := pell_adicion (m + n) 1
  have h2 := pell_adicion m n
  rw [h1.1, h2.1, h2.2, parMu_succ m]
  simp only [parMu_uno]
  grind

/-- **Suma de indices simetrica**: `b_{m+n} = a_m b_n + b_m a_n`. -/
theorem suma_indices_b_simetrica (m n : Nat) :
    (parMu (m + n)).2 =
      (parMu m).1 * (parMu n).2 + (parMu m).2 * (parMu n).1 :=
  (pell_adicion m n).2

/-- **Ejemplos de suma de indices** para los primeros pares. -/
theorem suma_indices_explicito :
    (parMu (0 + 0 + 1)).2 =
        (parMu 1).2 * (parMu 1).2 - (parMu 0).2 * (parMu 0).2 ∧
    (parMu (1 + 1 + 1)).2 =
        (parMu 2).2 * (parMu 2).2 - (parMu 1).2 * (parMu 1).2 ∧
    (parMu (2 + 1 + 1)).2 =
        (parMu 3).2 * (parMu 2).2 - (parMu 2).2 * (parMu 1).2 ∧
    (parMu (2 + 2 + 1)).2 =
        (parMu 3).2 * (parMu 3).2 - (parMu 2).2 * (parMu 2).2 := by
  decide

/-! ## 6. Sello conjunto -/

/-- **Cierre H45**: reduccion lineal, invariancia de norma ciclotomica y
bicuadratica, funtorialidad del cono, lema de los cinco constructivo,
Cassini y suma de indices de Pell-3. -/
theorem cierre_h45 {C D : Complejo3Int} {f g : AplicacionCadena3 C D}
    (H : HomotopiaCadena3 f g) (F : AplicacionCono3 f g)
    (I : IsomorfismoCono F) (n m : Nat) (v : Z12) :
    potenciaM4 specM (n + 1) =
        combinacionM4 (-(parMu n).2) ((parMu (n + 1)).2) ∧
    actM4 (potenciaM4 specM n) v =
        mulZ12 (potenciaZ12 n muSpectre) v ∧
    normaPunto (actM4 (potenciaM4 specM n) v) = normaPunto v ∧
    normaBicuadratica (actM4 (potenciaM4 specM n) v) =
        normaBicuadratica v ∧
    (∀ p : Int × Int, (compCono (idCono g) F).psi1 p = F.psi1 p) ∧
    (∀ p : Int × Int, (compCono F (idCono f)).psi1 p = F.psi1 p) ∧
    (ConoAciclico (C := C) (D := D) (f := f) →
      ConoAciclico (C := C) (D := D) (f := g)) ∧
    (ConoAciclico (C := C) (D := D) (f := g) →
      ConoAciclico (C := C) (D := D) (f := f)) ∧
    (parMu (m + n + 1)).2 =
        (parMu (m + 1)).2 * (parMu (n + 1)).2 -
          (parMu m).2 * (parMu n).2 ∧
    (parMu (m + n + 1)).1 =
        (parMu (m + 1)).1 * (parMu n).1 +
          3 * ((parMu (m + 1)).2 * (parMu n).2) ∧
    (parMu (n + 2)).1 * (parMu n).1 -
        (parMu (n + 1)).1 * (parMu (n + 1)).1 = 3 ∧
    (parMu (n + 2)).2 * (parMu n).2 -
        (parMu (n + 1)).2 * (parMu (n + 1)).2 = -1 := by
  have hlin := potencia_spectre_lineal n
  have hact := actM4_potencia_specM n v
  have hnorm := invariancia_norma_spectre n v
  have hbic := invariancia_norma_bicuadratica_spectre n v
  have hid1 := fun p => (funtorialidad_cono_id_izq F p 0).2.1
  have hid2 := fun p => (funtorialidad_cono_id_der F p 0).2.1
  have hacic := lema_cinco_cono_aciclico F I
  have hacic' := (aciclicidad_conos_homotopicos H).2
  have hb := suma_indices_b_pell3 m n
  have ha := suma_indices_a_pell3 m n
  have hc := cassini_determinante_pell3 n
  exact ⟨hlin, hact, hnorm, hbic, hid1, hid2, hacic, hacic', hb, ha,
    hc.1, hc.2⟩

/-! ## 7. Certificado de axiomas -/

#print axioms parMu_a_sub_dos_b
#print axioms potencia_spectre_lineal
#print axioms potencia_spectre_lineal_forma
#print axioms potencia_spectre_lineal_explicito
#print axioms mulZ12_uno_izq
#print axioms actM4_potencia_specM
#print axioms invariancia_norma_spectre
#print axioms norma_bicuadratica_cuatro_norma
#print axioms invariancia_norma_bicuadratica_spectre
#print axioms invariancia_norma_explicita
#print axioms funtorialidad_cono_id_izq
#print axioms funtorialidad_cono_id_der
#print axioms funtorialidad_cono_asoc
#print axioms isomorfismoCono_inyectivo_psi0
#print axioms isomorfismoCono_inyectivo_psi1
#print axioms isomorfismoCono_inyectivo_psi2
#print axioms isomorfismoCono_inyectivo_psi3
#print axioms isomorfismoCono_Psi
#print axioms isomorfismoCono_PsiInv
#print axioms lema_cinco_cono_aciclico
#print axioms lema_cinco_cono_cuasi_isomorfismo
#print axioms aciclicidad_conos_homotopicos
#print axioms cassini_determinante_pell3
#print axioms suma_indices_b_pell3
#print axioms suma_indices_a_pell3
#print axioms suma_indices_b_simetrica
#print axioms suma_indices_explicito
#print axioms cierre_h45

end InvarianciaNormaSpectreCincoConoCassiniPellH45
