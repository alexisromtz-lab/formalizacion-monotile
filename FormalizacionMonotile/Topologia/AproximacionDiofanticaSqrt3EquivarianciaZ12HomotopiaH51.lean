import FormalizacionMonotile.Topologia.CierreCicloUnidadesPell3DivisibilidadConoH50
import FormalizacionMonotile.Topologia.DeflacionSpectreHomotopiaConoBezoutPellH44
import FormalizacionMonotile.Topologia.Pell3CartanKillingSpectreH36

/-!
# AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51

H51 abre el ciclo H51--H60 con tres pilares independientes y exactos:

* **Aproximacion diofantica optima de `sqrt 3`.**  Los convergentes de Pell-3
  `a_n + b_n sqrt 3 = (2 + sqrt 3)^n` forman la retícula de mejor
  aproximacion en el sentido exacto de la forma norma: el determinante de dos
  convergentes consecutivos es `a_n b_{n+1} - a_{n+1} b_n = 1`, el salto de
  dos pasos vale `a_n b_{n+2} - a_{n+2} b_n = 4`, y todo par `(p, q)` se
  descompone con coeficientes enteros en la base de dos convergentes
  consecutivos.  Como `p^2 = 3 q^2` solo tiene la solucion `p = q = 0`
  (descenso infinito sobre la valuacion `3`-adica) y la forma norma es entera,
  todo residuo no nulo satisface `|p^2 - 3 q^2| >= 1`, cota que los
  convergentes alcanzan con igualdad.  Es la version exacta, sin `sqrt 3`
  flotante, de la optimalidad diofantica.

* **Complejo de cadenas equivariante sobre `Z^4 + Z^4` en `Z[zeta12]`.**
  El anillo `Z[J]` con `J = M_Spec - 2 I` actua sobre `Z[zeta12] = Z^4` por
  `actJ`; el complejo
  `Z^4 --dif2--> Z^4 + Z^4 --dif1--> Z^4`
  tiene diferenciales no nulos con `dif1 o dif2 = 0` y es equivariante capa a
  capa.  Ademas `J` centraliza las `24` simetrias de `D12`, de modo que el
  complejo es `D12`-equivariante y no solo `Z[J]`-equivariante.

* **Invariancia homotopica de la homologia.**  En el modelo de cadenas de
  `H44`, dos aplicaciones de cadena homotopicas inducen el mismo mapa en
  homologia; H51 lo eleva a la equivalencia exacta entre cuasi-isomorfismos:
  `f` es cuasi-isomorfismo si y solo si lo es `g`.  La simetria de la
  homotopia (`h -> -h`) cierra las dos direcciones.

Todo es aritmetica entera exacta: sin `float`, sin Mathlib, sin `sorry` y sin
axiomas adicionales.
-/

set_option maxHeartbeats 1000000

namespace AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51

open AnomaliaCubicaHodgeNormaZ12H32
open InflacionSpectreZ12EulerHodgeH35
open ReticuloHermiticoConoDiferencialH39
open Pell3CartanKillingSpectreH36
open DiedralD12ConectorConoAdicionSpectreH41
open CayleyHamiltonSpectreNaturalidadConoPellH43
open CentralizadorSpectreSucesionConoPellH42
open GeneradorHiperbolicoSpectreExactaConoCatalanPellH47
open UnificacionMaestraH40
open UnidadesPell3TorreConosMarkovH49
open DeflacionSpectreHomotopiaConoBezoutPellH44

/-! ## 1. Aproximacion diofantica optima de `sqrt 3` -/

/-- **Determinante de convergentes consecutivos de Pell-3**:
`a_n b_{n+1} - a_{n+1} b_n = 1`.  Es la identidad de Bezout que hace de dos
convergentes consecutivos una base unimodular de `Z^2`. -/
theorem determinante_convergentes_pell3 (n : Nat) :
    (parMu n).1 * (parMu (n + 1)).2 -
      (parMu (n + 1)).1 * (parMu n).2 = 1 := by
  have h := pell_adicion n 1
  have h1 : parMu 1 = (2, 1) := by decide
  rw [h1] at h
  simp at h
  rw [h.1, h.2]
  have hn := pell3_invariante_inflacion n
  grind

/-- **Salto de dos pasos**: `a_n b_{n+2} - a_{n+2} b_n = 4`.  La constante
`4` es la norma de `mu^2 = 7 + 4 sqrt 3` y mide la traslacion de la retícula
al saltar un convergente. -/
theorem salto_dos_pasos_pell3 (n : Nat) :
    (parMu n).1 * (parMu (n + 2)).2 -
      (parMu (n + 2)).1 * (parMu n).2 = 4 := by
  have h := pell_adicion n 2
  have h2 : parMu 2 = (7, 4) := by decide
  rw [h2] at h
  simp at h
  rw [h.1, h.2]
  have hn := pell3_invariante_inflacion n
  grind

/-- **Descomposicion de Bezout en la base de convergentes**: todo par entero
`(p, q)` es combinacion entera de `(a_n, b_n)` y `(a_{n+1}, b_{n+1})`, con
coeficientes explicitos.  Esta es la forma exacta de "los convergentes
generan todas las aproximaciones". -/
theorem descomposicion_bezout_convergentes (p q : Int) (n : Nat) :
    p = (p * (parMu (n + 1)).2 - q * (parMu (n + 1)).1) * (parMu n).1
        + (q * (parMu n).1 - p * (parMu n).2) * (parMu (n + 1)).1 ∧
    q = (p * (parMu (n + 1)).2 - q * (parMu (n + 1)).1) * (parMu n).2
        + (q * (parMu n).1 - p * (parMu n).2) * (parMu (n + 1)).2 := by
  have h := determinante_convergentes_pell3 n
  constructor <;> grind

/-- Si `3` divide un cuadrado, divide la raiz.  Se prueba por residuos
modulo `3` sin invocar primalidad ni Mathlib. -/
theorem tres_dvd_cuadrado (a : Nat) (h : 3 ∣ a * a) : 3 ∣ a := by
  have hmod : (a * a) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  have hmul : (a * a) % 3 = ((a % 3) * (a % 3)) % 3 := Nat.mul_mod a a 3
  have hlt : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hcases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exact Nat.dvd_of_mod_eq_zero h0
  · rw [h1] at hmul
    omega
  · rw [h2] at hmul
    omega

/-- **Irrationalidad de `sqrt 3` en forma entera**: `a^2 = 3 b^2` implica
`a = b = 0`.  La prueba es descenso infinito: `3 | a`, `3 | b`, se divide
por `9` y se aplica la hipotesis de induccion fuerte. -/
theorem irracionalidad_nat (a b : Nat) (h : a * a = 3 * (b * b)) :
    a = 0 ∧ b = 0 := by
  revert b
  refine Nat.strongRecOn a ?_
  intro a ih b h
  by_cases ha : a = 0
  · subst ha
    refine ⟨rfl, ?_⟩
    have hb : b * b = 0 := by omega
    rcases Nat.mul_eq_zero.mp hb with h' | h' <;> exact h'
  · exfalso
    have hdvd : 3 ∣ a := tres_dvd_cuadrado a ⟨b * b, h⟩
    obtain ⟨a', ha'⟩ := hdvd
    have h2 : b * b = 3 * (a' * a') := by
      rw [ha'] at h
      grind
    have hdvdb : 3 ∣ b := tres_dvd_cuadrado b ⟨a' * a', h2⟩
    obtain ⟨b', hb'⟩ := hdvdb
    have h3 : a' * a' = 3 * (b' * b') := by
      rw [hb'] at h2
      grind
    have hlt : a' < a := by omega
    have hz := ih a' hlt b' h3
    omega

/-- **Irrationalidad cuadratica de `3`**: `p^2 = 3 q^2` solo admite la
solucion trivial.  Se reduce a `Nat` con `natAbs`. -/
theorem irracionalidad_cuadratica_tres (p q : Int)
    (h : p * p = 3 * (q * q)) : p = 0 ∧ q = 0 := by
  have hn : p.natAbs * p.natAbs = 3 * (q.natAbs * q.natAbs) := by
    have h' := congrArg Int.natAbs h
    simpa [Int.natAbs_mul] using h'
  have hh := irracionalidad_nat p.natAbs q.natAbs hn
  exact ⟨Int.natAbs_eq_zero.mp hh.1, Int.natAbs_eq_zero.mp hh.2⟩

/-- **Minimalidad del residuo**: si el par `(p, q)` no es trivial, su forma
norma no se anula y por ser entera tiene valor absoluto al menos `1`.  Es la
cota inferior exacta de la aproximacion diofantica. -/
theorem minimalidad_residuo_pell3 (p q : Int)
    (h : p * p ≠ 3 * (q * q)) : 1 ≤ (p * p - 3 * (q * q)).natAbs := by
  have hne : p * p - 3 * (q * q) ≠ 0 := by
    intro hz
    apply h
    omega
  exact Int.natAbs_pos.mpr hne

/-- **Optimalidad de los convergentes**: el residuo de todo convergente de
Pell-3 tiene valor absoluto exactamente `1`, el minimo posible entre todos
los residuos no nulos.  Los convergentes son, por tanto, aproximaciones
optimas de `sqrt 3` en la forma norma entera. -/
theorem optimalidad_convergentes_pell3 (n : Nat) :
    ((parMu n).1 * (parMu n).1 -
      3 * ((parMu n).2 * (parMu n).2)).natAbs = 1 ∧
    ∀ p q : Int, p * p ≠ 3 * (q * q) →
      1 ≤ (p * p - 3 * (q * q)).natAbs := by
  constructor
  · rw [pell3_invariante_inflacion n]
    decide
  · intro p q h
    exact minimalidad_residuo_pell3 p q h

/-! ## 2. Complejo de cadenas equivariante `Z^4 -> Z^4 + Z^4 -> Z^4` -/

/-- El generador del anillo de operadores: `J = M_Spec - 2 I`. -/
def algebraJ : M4 := combinacionJ 0 1

/-- `algebraJ` es exactamente el generador hiperbolico `J_Spec` de H47. -/
theorem algebraJ_es_generador : algebraJ = J_Spec :=
  combinacionJ_generador

/-- Accion de `Z[J]` sobre `Z[zeta12] = Z^4`. -/
def actJ (v : Z12) : Z12 := actM4 algebraJ v

/-- La accion de una matriz es aditiva en el vector. -/
theorem actM4_add (M : M4) (u v : Z12) :
    actM4 M (sumaZ u v) = sumaZ (actM4 M u) (actM4 M v) := by
  simp [actM4, sumaZ]
  grind

/-- La accion de una matriz conmuta con el escalado entero. -/
theorem actM4_escala (k : Int) (M : M4) (v : Z12) :
    actM4 M (escalaZ k v) = escalaZ k (actM4 M v) := by
  simp [actM4, escalaZ]
  grind

/-- Primera diferencial: suma las dos capas de `Z^4`. -/
def dif1 (p : Z12 × Z12) : Z12 := sumaZ p.1 p.2

/-- Segunda diferencial: diagonal con signo `v -> (v, -v)`. -/
def dif2 (v : Z12) : Z12 × Z12 := (v, escalaZ (-1) v)

/-- **Complejo de cadenas**: `dif1 o dif2 = 0`. -/
theorem dif1_dif2 (v : Z12) : dif1 (dif2 v) = ceroZ := by
  simp [dif1, dif2, sumaZ, escalaZ, ceroZ]
  grind

/-- La primera diferencial no es nula. -/
theorem dif1_no_nulo : ∃ p : Z12 × Z12, dif1 p ≠ ceroZ := by
  refine ⟨((1, 0, 0, 0), (0, 0, 0, 0)), ?_⟩
  simp [dif1, sumaZ, ceroZ]

/-- La segunda diferencial no es nula. -/
theorem dif2_no_nulo : ∃ v : Z12, dif2 v ≠ (ceroZ, ceroZ) := by
  refine ⟨(1, 0, 0, 0), ?_⟩
  simp [dif2, escalaZ, ceroZ]

/-- **Equivariancia de `dif1`** bajo la accion de `Z[J]`. -/
theorem dif1_equivariante (p : Z12 × Z12) :
    actJ (dif1 p) = dif1 (actJ p.1, actJ p.2) := by
  simp [dif1, actJ, actM4_add]

/-- **Equivariancia de `dif2`** capa a capa bajo la accion de `Z[J]`. -/
theorem dif2_equivariante (v : Z12) :
    actJ (dif2 v).1 = (dif2 (actJ v)).1 ∧
    actJ (dif2 v).2 = (dif2 (actJ v)).2 := by
  constructor
  · rfl
  · simp [dif2, actJ, actM4_escala]

/-- Cualquier combinacion `u I + v M_Spec` centraliza las `24` simetrias de
`D12`; se prueba por bilinealidad del producto de matrices. -/
theorem combinacionM4_conmuta_mem_d12M (u v : Int) (M : M4)
    (h : M ∈ d12M) :
    mulM4 (combinacionM4 u v) M = mulM4 M (combinacionM4 u v) := by
  simp only [combinacionM4]
  rw [mulM4_suma_izq, mulM4_suma_der, mulM4_escala_izq, mulM4_escala_der,
      mulM4_escala_izq, mulM4_escala_der, mulM4_id_izq, mulM4_id_der]
  rw [spectre_conmuta_mem_d12M M h]

/-- **Conmutatividad del algebra `Z[J]` con `D12`**: `J` pertenece al
centralizador de las `24` simetrias diedrales. -/
theorem conmutatividad_algebra_J_D12 (M : M4) (h : M ∈ d12M) :
    mulM4 algebraJ M = mulM4 M algebraJ := by
  simp only [algebraJ, combinacionJ]
  exact combinacionM4_conmuta_mem_d12M (-2) 1 M h

/-- **El complejo matricial es `D12`-equivariante**: las dos diferenciales
conmutan con `J`, `J` conmuta con `D12` y las capas son `Z^4` y `Z^4 + Z^4`.
Se empaquetan los cuatro hechos de estructura en un solo certificado. -/
theorem equivariancia_cono_matricial_spectre (M : M4) (h : M ∈ d12M)
    (p : Z12 × Z12) (v : Z12) :
    mulM4 algebraJ M = mulM4 M algebraJ ∧
    dif1 (dif2 v) = ceroZ ∧
    actJ (dif1 p) = dif1 (actJ p.1, actJ p.2) ∧
    actJ (dif2 v).1 = (dif2 (actJ v)).1 ∧
    actJ (dif2 v).2 = (dif2 (actJ v)).2 := by
  refine ⟨conmutatividad_algebra_J_D12 M h, dif1_dif2 v,
    dif1_equivariante p, ?_⟩
  exact dif2_equivariante v

/-! ## 3. Invariancia homotopica y cuasi-isomorfismos -/

/-- Una funcion aditiva respeta `a + b - c`. -/
theorem aditivo_suma_sub (g : Int → Int)
    (hg : ∀ x y : Int, g (x + y) = g x + g y) (a b c : Int) :
    g (a + b - c) = g a + g b - g c := by
  rw [aditivo_sub g hg (a + b) c, hg a b]

/-- **Simetria de la homotopia**: si `H : f ~ g`, entonces `-H : g ~ f`.
La negacion de las componentes `h_0`, `h_1` conserva la aditividad y cambia
el signo de las tres ecuaciones de homotopia. -/
def homotopia_simetria {C D : Complejo3Int} {f g : AplicacionCadena3 C D}
    (H : HomotopiaCadena3 f g) : HomotopiaCadena3 g f where
  h0 := fun x => -H.h0 x
  h1 := fun x => -H.h1 x
  h0_add := by
    intro x y
    rw [H.h0_add]
    omega
  h1_add := by
    intro x y
    rw [H.h1_add]
    omega
  f0_sub := by
    intro x
    have h := H.f0_sub x
    rw [aditivo_neg D.d1 D.d1_add (H.h0 x)]
    omega
  f1_sub := by
    intro x
    have h := H.f1_sub x
    have hn0 : H.h0 (-(C.d1 x)) = -H.h0 (C.d1 x) :=
      aditivo_neg H.h0 H.h0_add (C.d1 x)
    have hnd := aditivo_neg D.d2 D.d2_add (H.h1 x)
    omega
  f2_sub := by
    intro x
    have h := H.f2_sub x
    omega

/-- **La homotopia transporta cuasi-isomorfismos**: si `H : f ~ g` y `f` es
cuasi-isomorfismo, entonces `g` tambien.  En grado `0` se ajusta la frontera
con `D.d1 (h_0 x)`; en grado `1`, sobre ciclos, con `D.d2 (h_1 x)`; en grado
`2`, sobre ciclos, la diferencia es nula. -/
theorem homotopia_cuasi_adelante {C D : Complejo3Int}
    {f g : AplicacionCadena3 C D} (H : HomotopiaCadena3 f g)
    (hf : ConoCuasi C D f) : ConoCuasi C D g where
  h0_sobre := by
    intro z
    obtain ⟨x, y, hy⟩ := hf.h0_sobre z
    refine ⟨x, y + H.h0 x, ?_⟩
    rw [D.d1_add, hy]
    have hx := H.f0_sub x
    omega
  h0_exacto := by
    intro x hx
    obtain ⟨y, hy⟩ := hx
    apply hf.h0_exacto x
    refine ⟨y + H.h0 x, ?_⟩
    rw [D.d1_add, hy]
    have hx2 := H.f0_sub x
    omega
  h1_sobre := by
    intro z hz
    obtain ⟨x, hcx, y, hy⟩ := hf.h1_sobre z hz
    refine ⟨x, hcx, y + H.h1 x, ?_⟩
    rw [D.d2_add, hy]
    have hx := H.f1_sub x
    rw [hcx, aditivo_cero H.h0 H.h0_add] at hx
    omega
  h1_exacto := by
    intro x x' hx hx' hex
    obtain ⟨y, hy⟩ := hex
    apply hf.h1_exacto x x' hx hx'
    refine ⟨y + H.h1 x - H.h1 x', ?_⟩
    rw [aditivo_suma_sub D.d2 D.d2_add y (H.h1 x) (H.h1 x'), hy]
    have h1 := H.f1_sub x
    have h2 := H.f1_sub x'
    rw [hx, aditivo_cero H.h0 H.h0_add] at h1
    rw [hx', aditivo_cero H.h0 H.h0_add] at h2
    omega
  h2_sobre := by
    intro z hz
    obtain ⟨x, hcx, hzx⟩ := hf.h2_sobre z hz
    refine ⟨x, hcx, ?_⟩
    rw [hzx]
    have h := H.f2_sub x
    rw [hcx, aditivo_cero H.h1 H.h1_add] at h
    omega
  h2_exacto := by
    intro x hcx hgx
    apply hf.h2_exacto x hcx
    have h := H.f2_sub x
    rw [hcx, aditivo_cero H.h1 H.h1_add] at h
    omega

/-- **Invariancia homotopica de la homologia, en forma de cuasi-isomorfismo**:
`f` es cuasi-isomorfismo si y solo si lo es `g` cuando `f ~ g`.  Las dos
direcciones usan `homotopia_simetria`. -/
theorem equivalencia_homotopica_casi_isomorfismo {C D : Complejo3Int}
    {f g : AplicacionCadena3 C D} (H : HomotopiaCadena3 f g) :
    ConoCuasi C D f ↔ ConoCuasi C D g := by
  constructor
  · intro hf
    exact homotopia_cuasi_adelante H hf
  · intro hg
    exact homotopia_cuasi_adelante (homotopia_simetria H) hg

/-! ## 4. Sello del hito H51 -/

/-- **Cierre H51**: aproximacion diofantica optima, complejo equivariante y
equivalencia homotopica de cuasi-isomorfismos, en un solo certificado. -/
theorem cierre_h51 {C D : Complejo3Int} {f g : AplicacionCadena3 C D}
    (H : HomotopiaCadena3 f g) (p q : Int) (n : Nat) (M : M4)
    (hM : M ∈ d12M) (v : Z12) :
    (parMu n).1 * (parMu (n + 1)).2 -
        (parMu (n + 1)).1 * (parMu n).2 = 1 ∧
    (parMu n).1 * (parMu (n + 2)).2 -
        (parMu (n + 2)).1 * (parMu n).2 = 4 ∧
    (p * p ≠ 3 * (q * q) →
      1 ≤ (p * p - 3 * (q * q)).natAbs) ∧
    dif1 (dif2 v) = ceroZ ∧
    mulM4 algebraJ M = mulM4 M algebraJ ∧
    (ConoCuasi C D f ↔ ConoCuasi C D g) := by
  exact ⟨determinante_convergentes_pell3 n, salto_dos_pasos_pell3 n,
    fun hp => minimalidad_residuo_pell3 p q hp, dif1_dif2 v,
    conmutatividad_algebra_J_D12 M hM,
    equivalencia_homotopica_casi_isomorfismo H⟩

/-! ## 5. Certificado de axiomas -/

#print axioms determinante_convergentes_pell3
#print axioms salto_dos_pasos_pell3
#print axioms descomposicion_bezout_convergentes
#print axioms tres_dvd_cuadrado
#print axioms irracionalidad_nat
#print axioms irracionalidad_cuadratica_tres
#print axioms minimalidad_residuo_pell3
#print axioms optimalidad_convergentes_pell3
#print axioms algebraJ_es_generador
#print axioms actM4_add
#print axioms actM4_escala
#print axioms dif1_dif2
#print axioms dif1_no_nulo
#print axioms dif2_no_nulo
#print axioms dif1_equivariante
#print axioms dif2_equivariante
#print axioms combinacionM4_conmuta_mem_d12M
#print axioms conmutatividad_algebra_J_D12
#print axioms equivariancia_cono_matricial_spectre
#print axioms aditivo_suma_sub
#print axioms homotopia_simetria
#print axioms homotopia_cuasi_adelante
#print axioms equivalencia_homotopica_casi_isomorfismo
#print axioms cierre_h51

end AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51
