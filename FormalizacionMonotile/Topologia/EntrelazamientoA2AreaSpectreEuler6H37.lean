import FormalizacionMonotile.Topologia.Pell3CartanKillingSpectreH36

/-!
# EntrelazamientoA2AreaSpectreEuler6H37

H36 mantuvo separadas dos bases de `A2`: la de raices simples, donde viven
la matriz de Cartan `C_{A2}` y las reflexiones `r1, r2`, y la de pesos, donde
vive `adj(C_{A2})` con las reflexiones `s1, s2`.  H37 las **enlaza** y anade
el factor de area del Spectre y Euler-Poincare de `6` terminos:

* **Entrelazamiento raices `->` pesos.**  El cambio de base `m = C_{A2} k`
  conjuga las dos acciones de Weyl:
  `s1(C k) = C r1(k)` y `s2(C k) = C r2(k)` para todo `k : Z^2`, de modo que
  no son dos sistemas independientes sino el mismo `W(A2)` visto en dos
  bases.  La forma que se transporta es la **adjunta**: con `m = C k`,
  `m^T adj(C) m = k^T C adj(C) C k = 3 (k^T C k)`, luego
  `2 Q_{A2}(C k) = 3 (k^T C k)`, con el factor `3 = det C_{A2}`.  (La forma de
  Cartan en raices `C` **no** se transporta: `formaCartan(C k) = 14` para
  `k = (1,0)`.)
* **Factor de area del Spectre.**  `mu^2 = 7 + 4 sqrt 3 = (7,8,0,-4)` es el
  cuadrado exacto de `mu = 2 + sqrt 3`; cumple
  `(mu^2)^2 - 14 mu^2 + 1 = 0`, es unidad (`N(mu^2) = 1`) y su matriz
  `M_Spec^2 = [[11,8],[4,3]]` tiene traza `14`, determinante `1`,
  Cayley-Hamilton `M_Spec^4 - 14 M_Spec^2 + I = 0` y sigue conjugada en
  `GL_2(Z)` a la multiplicacion por `mu^2` en la base `(1, sqrt 3)`.
* **Poblaciones Spectre/Mystic.**  `M_pop = [[7,1],[6,1]]` es unimodular
  (`tr = 8`, `det = 1`, `M_pop^2 - 8 M_pop + I = 0`,
  `det(M_pop^n) = 1`), y `(S_n, M_n) = M_pop^n (1,0)` genera
  `(1,0), (7,6), (55,48), (433,378), ...`.  Modela la dinamica de especies de
  sustitucion; **no** afirma aperiodicidad global.
* **Euler-Poincare en `6` terminos.**  La cancelacion alternante de rangos
  de borde se extiende a `C_0 -> ... -> C_5`, y la aditividad de
  Mayer-Vietoris `chi(A U B) + chi(A n B) = chi(A) + chi(B)` se instancia en
  los complejos sellados (`h14`, `h15`, `limpio`, `corona`).

Todo es aritmetica exacta sobre `Int`; sin `sorry`, sin `native_decide`, sin
Mathlib y sin axiomas propios.
-/

namespace EntrelazamientoA2AreaSpectreEuler6H37

set_option maxRecDepth 100000

open AnomaliaCubicaHodgeNormaZ12H32
open WeylA2DihedroD12PoincareH33
open InflacionSpectreZ12EulerHodgeH35
open Pell3CartanKillingSpectreH36

/-! ## 1. Entrelazamiento exacto raices <-> pesos de `A2` -/

/-- Cambio de base de raices a pesos: `m = C_{A2} k`, es decir
`(2 k1 - k2, -k1 + 2 k2)`. -/
def raicesAPesosA2 (k : Int × Int) : Int × Int :=
  (2 * k.1 - k.2, -k.1 + 2 * k.2)

/-- Forma de Cartan leida en coordenadas de raices: `k^T C_{A2} k`. -/
def formaCartanK (k1 k2 : Int) : Int :=
  2 * (k1 * k1) - 2 * (k1 * k2) + 2 * (k2 * k2)

/-- **El cambio de base conjuga `s1` con `r1`**: `s1(C k) = C(r1 k)`. -/
theorem entrelazamiento_weyl_s1 (k : Int × Int) :
    s1 (raicesAPesosA2 k) = raicesAPesosA2 (r1 k) := by
  obtain ⟨k1, k2⟩ := k
  unfold s1 raicesAPesosA2 r1
  simp only [Int.sub_eq_add_neg, Int.mul_add]
  grind

/-- **El cambio de base conjuga `s2` con `r2`**: `s2(C k) = C(r2 k)`. -/
theorem entrelazamiento_weyl_s2 (k : Int × Int) :
    s2 (raicesAPesosA2 k) = raicesAPesosA2 (r2 k) := by
  obtain ⟨k1, k2⟩ := k
  unfold s2 raicesAPesosA2 r2
  simp only [Int.sub_eq_add_neg, Int.mul_add]
  grind

/-- **La forma de Cartan en raices es literalmente `k^T C k`.** -/
theorem formaCartanK_eq_cartan (k1 k2 : Int) :
    formaCartanK k1 k2 = k1 * (2 * k1 - k2) + k2 * (-k1 + 2 * k2) := by
  unfold formaCartanK
  simp only [Int.sub_eq_add_neg, Int.mul_add]
  grind

/-- **Identidad metrica exacta**: `2 Q_{A2}(C k) = 3 (k^T C_{A2} k)`.
El factor `3` es `det C_{A2} = (sqrt 3)^2`: la forma de pesos `2Q` y la de
raices `C` difieren exactamente por el discriminante de `A2`. -/
theorem identidad_metrica_raices_pesos (k1 k2 : Int) :
    2 * Q (raicesAPesosA2 (k1, k2)) =
      3 * (k1 * (2 * k1 - k2) + k2 * (-k1 + 2 * k2)) := by
  unfold Q raicesAPesosA2
  simp only [Int.sub_eq_add_neg, Int.mul_add]
  grind

/-- **La forma adjunta en la base de pesos es `3 k^T C k`**: con `m = C k`,
`C adj(C) = 3 I` convierte la forma de pesos `2Q` en la forma de raices.
Cuidado con las bases: `formaCartan (C k) = 14` para `k = (1,0)`, no `2`;
la que se transporta es la **adjunta**, no la de Cartan en raices. -/
theorem formaAdj_raicesAPesos (k : Int × Int) :
    formaAdj (raicesAPesosA2 k) = 3 * formaCartanK k.1 k.2 := by
  rw [formaAdj_eq]
  obtain ⟨k1, k2⟩ := k
  rw [identidad_metrica_raices_pesos, formaCartanK_eq_cartan]

/-- **Las dos bases de H36 son el mismo `W(A2)`**: el cambio de base
`m = C_{A2} k` entrelaza `r1, r2` (raices) con `s1, s2` (pesos) y transporta
la forma adjunta a `3 k^T C k`, con el factor `3 = det C_{A2}`. -/
theorem entrelazamiento_a2_completo (k : Int × Int) :
    s1 (raicesAPesosA2 k) = raicesAPesosA2 (r1 k) ∧
    s2 (raicesAPesosA2 k) = raicesAPesosA2 (r2 k) ∧
    formaAdj (raicesAPesosA2 k) = 2 * Q (raicesAPesosA2 k) ∧
    formaAdj (raicesAPesosA2 k) = 3 * formaCartanK k.1 k.2 := by
  refine ⟨entrelazamiento_weyl_s1 k, entrelazamiento_weyl_s2 k,
          formaAdj_eq _, formaAdj_raicesAPesos k⟩

/-! ## 2. Factor de area `mu^2 = 7 + 4 sqrt 3` -/

/-- Cuadrado del factor de inflacion: `mu^2 = 7 + 4 sqrt 3 = (7,8,0,-4)`. -/
def mu2Spectre : Z12 := (7, 8, 0, -4)

/-- El conjugado de `mu^2`: `7 - 4 sqrt 3 = (7,-8,0,4)`. -/
def mu2Conjugado : Z12 := (7, -8, 0, 4)

/-- **`mu^2` es literalmente el cuadrado de `mu`** en `Z[zeta12]`. -/
theorem mu2Spectre_eq_cuadrado :
    mulZ12 muSpectre muSpectre = mu2Spectre := by
  decide

/-- **`mu^2` es el entero cuadratico real `7 + 4 sqrt 3`.** -/
theorem mu2Spectre_es_realZ3 : mu2Spectre = realZ3 7 4 := by
  decide

/-- **Polinomio minimo de `mu^2`**: `(mu^2)^2 - 14 mu^2 + 1 = 0`. -/
theorem mu2Spectre_polinomio_minimo :
    mulZ12 mu2Spectre mu2Spectre =
      sumaZ (escalaZ 14 mu2Spectre) (escalaZ (-1) unoZ) := by
  decide

/-- La misma identidad leida como valor cero en `Z[zeta12]`. -/
theorem mu2Spectre_polinomio_minimo_cero :
    sumaZ (sumaZ (mulZ12 mu2Spectre mu2Spectre)
        (escalaZ (-14) mu2Spectre)) unoZ = ceroZ := by
  decide

/-- **`mu^2` es una unidad**: `(7 + 4 sqrt 3)(7 - 4 sqrt 3) = 1`. -/
theorem mu2Spectre_unidad : mulZ12 mu2Spectre mu2Conjugado = unoZ := by
  decide

/-- **Norma unitaria del factor de area**: `N(mu^2) = 1`. -/
theorem norma_mu2Spectre : normaPunto mu2Spectre = 1 := by
  decide

/-- La forma de Pell de `(7,4)` vale `1`: `49 - 48 = 1`. -/
theorem pell3_mu2 : 7 * 7 - 3 * (4 * 4) = 1 := by
  decide

/-! ## 3. `M_Spec^2`, Cayley-Hamilton y conjugacion entera -/

/-- Cuadrado de la matriz de sustitucion del Spectre. -/
def matSpec2 : M2 := mulM2 matSpec matSpec

/-- **`M_Spec^2 = [[11,8],[4,3]]`.** -/
theorem matSpec2_datos :
    matSpec2 = { a := 11, b := 8, c := 4, d := 3 } := by
  decide

/-- **Traza de `M_Spec^2`**: `14`, la traza de la multiplicacion por `mu^2`. -/
theorem matSpec2_traza : trazaM2 matSpec2 = 14 := by
  decide

/-- **Determinante de `M_Spec^2`**: `1`. -/
theorem matSpec2_det : detM2 matSpec2 = 1 := by
  decide

/-- **Cayley-Hamilton para `mu^2`**: `M_Spec^4 - 14 M_Spec^2 + I = 0`. -/
theorem matSpec_ch_cuadrado :
    mulM2 matSpec2 matSpec2 = subM2 (escalaM2 14 matSpec2) matId := by
  decide

/-- **Conjugacion entera**: `M_Spec^2 P = P M_mu^2`, con `P = [[3,5],[1,2]]`
de determinante `1`. -/
theorem matSpec2_conjugada :
    mulM2 matSpec2 matP = mulM2 matP (mulM2 matMu matMu) := by
  decide

/-- La multiplicacion por `mu^2` en la base `(1, sqrt 3)` es
`[[7,12],[4,7]]`. -/
theorem matMu2_datos :
    mulM2 matMu matMu = { a := 7, b := 12, c := 4, d := 7 } := by
  decide

/-- **El factor de area es exactamente el determinante de la sustitucion**:
`mu^2` y `M_Spec^2` comparten el polinomio caracteristico
`t^2 - 14 t + 1`. -/
theorem area_spectre_completa :
    mulZ12 muSpectre muSpectre = mu2Spectre ∧
    normaPunto mu2Spectre = 1 ∧
    trazaM2 matSpec2 = 14 ∧
    detM2 matSpec2 = 1 ∧
    mulM2 matSpec2 matSpec2 = subM2 (escalaM2 14 matSpec2) matId := by
  exact ⟨mu2Spectre_eq_cuadrado, norma_mu2Spectre, matSpec2_traza,
         matSpec2_det, matSpec_ch_cuadrado⟩

/-! ## 4. Matriz unimodular de poblaciones Spectre/Mystic -/

/-- Matriz de sustitucion de especies Spectre/Mystic: `[[7,1],[6,1]]`. -/
def matPop : M2 := { a := 7, b := 1, c := 6, d := 1 }

/-- **Traza de `M_pop`**: `8`. -/
theorem matPop_traza : trazaM2 matPop = 8 := by
  decide

/-- **`M_pop` es unimodular**: `det = 1`. -/
theorem matPop_det : detM2 matPop = 1 := by
  decide

/-- **Cayley-Hamilton de `M_pop`**: `M_pop^2 - 8 M_pop + I = 0`. -/
theorem matPop_cayley_hamilton :
    mulM2 matPop matPop = subM2 (escalaM2 8 matPop) matId := by
  decide

/-- **La sustitucion de especies es unimodular en toda generacion**:
`det(M_pop^n) = 1` para todo `n : Nat`. -/
theorem det_potencia_matPop (n : Nat) :
    detM2 (potenciaM2 n matPop) = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
      show detM2 (mulM2 matPop (potenciaM2 n matPop)) = 1
      rw [det_mulM2, matPop_det, ih]
      decide

/-- Poblaciones `(S_n, M_n)` generadas por `M_pop` desde `(1,0)`. -/
def poblacionesPop : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 =>
      let p := poblacionesPop n
      (7 * p.1 + p.2, 6 * p.1 + p.2)

/-- Paso de la recurrencia de poblaciones. -/
theorem poblacionesPop_succ (n : Nat) :
    poblacionesPop (n + 1) =
      (7 * (poblacionesPop n).1 + (poblacionesPop n).2,
       6 * (poblacionesPop n).1 + (poblacionesPop n).2) := rfl

/-- La primera columna de `M_pop^(n+1)` es `M_pop` por la de `M_pop^n`. -/
theorem primera_columna_succ (n : Nat) :
    ((potenciaM2 (n + 1) matPop).a, (potenciaM2 (n + 1) matPop).c) =
      (7 * (potenciaM2 n matPop).a + (potenciaM2 n matPop).c,
       6 * (potenciaM2 n matPop).a + (potenciaM2 n matPop).c) := by
  simp [potenciaM2, matPop, mulM2]

/-- **La poblacion es exactamente la primera columna de `M_pop^n`**:
`(S_n, M_n) = M_pop^n (1,0)`. -/
theorem poblacionesPop_matriz (n : Nat) :
    poblacionesPop n = ((potenciaM2 n matPop).a, (potenciaM2 n matPop).c) := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [poblacionesPop_succ, ih, primera_columna_succ]

/-- **Primeras generaciones de especies**: `(1,0), (7,6), (55,48)`,
`(433,378), (3409,2976), (26839,23430), (211303,184464)`. -/
theorem poblacionesPop_primeras :
    poblacionesPop 0 = (1, 0) ∧ poblacionesPop 1 = (7, 6) ∧
    poblacionesPop 2 = (55, 48) ∧ poblacionesPop 3 = (433, 378) ∧
    poblacionesPop 4 = (3409, 2976) ∧ poblacionesPop 5 = (26839, 23430) ∧
    poblacionesPop 6 = (211303, 184464) := by
  decide

/-- **Cierre de especies**: `M_pop` es unimodular, cumple Cayley-Hamilton y
genera las poblaciones exactas; la matriz de area `M_Spec^2` tiene el mismo
tipo (`t^2 - 14 t + 1`) con traza `14`.  Esto modela la dinamica de
sustitucion, **sin** afirmar aperiodicidad global. -/
theorem especies_unimodulares (n : Nat) :
    detM2 matPop = 1 ∧
    detM2 (potenciaM2 n matPop) = 1 ∧
    mulM2 matPop matPop = subM2 (escalaM2 8 matPop) matId ∧
    poblacionesPop 1 = (7, 6) := by
  exact ⟨matPop_det, det_potencia_matPop n, matPop_cayley_hamilton,
         (poblacionesPop_primeras).2.1⟩

/-! ## 5. Euler-Poincare en `6` terminos -/

/-- `beta_0` de un complejo de `6` terminos. -/
def beta0_6 (C0 r1 : Int) : Int := C0 - r1

/-- `beta_1` de un complejo de `6` terminos. -/
def beta1_6 (C1 r1 r2 : Int) : Int := C1 - r1 - r2

/-- `beta_2` de un complejo de `6` terminos. -/
def beta2_6 (C2 r2 r3 : Int) : Int := C2 - r2 - r3

/-- `beta_3` de un complejo de `6` terminos. -/
def beta3_6 (C3 r3 r4 : Int) : Int := C3 - r3 - r4

/-- `beta_4` de un complejo de `6` terminos. -/
def beta4_6 (C4 r4 r5 : Int) : Int := C4 - r4 - r5

/-- `beta_5` de un complejo de `6` terminos. -/
def beta5_6 (C5 r5 : Int) : Int := C5 - r5

/-- Caracteristica de Euler de un complejo de `6` terminos. -/
def chi6 (C0 C1 C2 C3 C4 C5 : Int) : Int :=
  C0 - C1 + C2 - C3 + C4 - C5

/-- **Euler-Poincare en `6` terminos**: la alternancia de los Betti por
rangos de borde coincide con la alternancia de los rangos de cadena. -/
theorem euler_poincare_6 (C0 C1 C2 C3 C4 C5 r1 r2 r3 r4 r5 : Int) :
    beta0_6 C0 r1 - beta1_6 C1 r1 r2 + beta2_6 C2 r2 r3 -
        beta3_6 C3 r3 r4 + beta4_6 C4 r4 r5 - beta5_6 C5 r5 =
      chi6 C0 C1 C2 C3 C4 C5 := by
  unfold beta0_6 beta1_6 beta2_6 beta3_6 beta4_6 beta5_6 chi6
  omega

/-- **Instancia de `6` terminos**: `(C0..C5) = (14,26,30,20,6,1)` con rangos
`(13,12,10,2,1)` da Betti `(1,1,8,8,3,0)` y `chi = 3`. -/
theorem euler_poincare_6_ejemplo :
    beta0_6 14 13 = 1 ∧ beta1_6 26 13 12 = 1 ∧
    beta2_6 30 12 10 = 8 ∧ beta3_6 20 10 2 = 8 ∧
    beta4_6 6 2 1 = 3 ∧ beta5_6 1 1 = 0 ∧
    1 - 1 + 8 - 8 + 3 - 0 = chi6 14 26 30 20 6 1 := by
  decide

/-- **El complejo total del corpus pasa a `6` terminos** truncando
`C3 = C4 = C5 = 0`: Betti `(4,2,0,0,0,0)` y `chi = 2`. -/
theorem euler_poincare_6_corpus :
    beta0_6 2365 2361 - beta1_6 2694 2361 331 + beta2_6 331 331 0 -
        beta3_6 0 0 0 + beta4_6 0 0 0 - beta5_6 0 0 =
      chi6 2365 2694 331 0 0 0 := by
  decide

/-! ## 6. Aditividad de Mayer-Vietoris -/

/-- Caracteristica de Euler de la union por la regla de Mayer-Vietoris. -/
def chiMV (chiA chiB chiInt : Int) : Int := chiA + chiB - chiInt

/-- **Mayer-Vietoris**: `chi(A U B) + chi(A n B) = chi(A) + chi(B)`. -/
theorem mayer_vietoris (chiA chiB chiInt : Int) :
    chiMV chiA chiB chiInt + chiInt = chiA + chiB := by
  unfold chiMV
  omega

/-- Version con la union dada como hipotesis. -/
theorem mayer_vietoris_union (chiA chiB chiInt chiUnion : Int)
    (h : chiUnion = chiMV chiA chiB chiInt) :
    chiUnion + chiInt = chiA + chiB := by
  rw [h]
  exact mayer_vietoris chiA chiB chiInt

/-- **Instancia sellada**: `h14` y `h15` se pegan en `limpio` (interseccion)
y `corona` (union): `0 + 1 - 1 = 0`. -/
theorem mayer_vietoris_corpus :
    chi6 526 603 77 0 0 0 = 0 ∧
    chi6 530 606 77 0 0 0 = 1 ∧
    chi6 519 594 76 0 0 0 = 1 ∧
    chi6 790 891 101 0 0 0 = 0 ∧
    chiMV (chi6 526 603 77 0 0 0) (chi6 530 606 77 0 0 0)
        (chi6 519 594 76 0 0 0) = chi6 790 891 101 0 0 0 ∧
    chiMV (chi6 526 603 77 0 0 0) (chi6 530 606 77 0 0 0)
        (chi6 519 594 76 0 0 0) + chi6 519 594 76 0 0 0 =
      chi6 526 603 77 0 0 0 + chi6 530 606 77 0 0 0 := by
  decide

/-! ## 7. Cierre unificado -/

/-- **Cierre H37**: entrelazamiento raices/pesos, factor de area `mu^2`,
unimodularidad de especies, Euler-Poincare en `6` terminos y
Mayer-Vietoris, en un solo teorema. -/
theorem cierre_h37 (k1 k2 : Int) (n : Nat) :
    s1 (raicesAPesosA2 (k1, k2)) = raicesAPesosA2 (r1 (k1, k2)) ∧
    s2 (raicesAPesosA2 (k1, k2)) = raicesAPesosA2 (r2 (k1, k2)) ∧
    2 * Q (raicesAPesosA2 (k1, k2)) =
      3 * (k1 * (2 * k1 - k2) + k2 * (-k1 + 2 * k2)) ∧
    mulZ12 muSpectre muSpectre = mu2Spectre ∧
    normaPunto mu2Spectre = 1 ∧
    detM2 matPop = 1 ∧
    detM2 (potenciaM2 n matPop) = 1 ∧
    (beta0_6 14 13 - beta1_6 26 13 12 + beta2_6 30 12 10 -
        beta3_6 20 10 2 + beta4_6 6 2 1 - beta5_6 1 1 =
      chi6 14 26 30 20 6 1) ∧
    chiMV (chi6 526 603 77 0 0 0) (chi6 530 606 77 0 0 0)
        (chi6 519 594 76 0 0 0) = chi6 790 891 101 0 0 0 := by
  refine ⟨entrelazamiento_weyl_s1 (k1, k2), entrelazamiento_weyl_s2 (k1, k2),
          identidad_metrica_raices_pesos k1 k2, mu2Spectre_eq_cuadrado,
          norma_mu2Spectre, matPop_det, det_potencia_matPop n, ?_,
          mayer_vietoris_corpus.2.2.2.2.1⟩
  exact euler_poincare_6 14 26 30 20 6 1 13 12 10 2 1

/-! ## 8. Certificado -/

#print axioms entrelazamiento_weyl_s1
#print axioms entrelazamiento_weyl_s2
#print axioms formaCartanK_eq_cartan
#print axioms identidad_metrica_raices_pesos
#print axioms formaAdj_raicesAPesos
#print axioms entrelazamiento_a2_completo
#print axioms mu2Spectre_eq_cuadrado
#print axioms mu2Spectre_es_realZ3
#print axioms mu2Spectre_polinomio_minimo
#print axioms mu2Spectre_polinomio_minimo_cero
#print axioms mu2Spectre_unidad
#print axioms norma_mu2Spectre
#print axioms pell3_mu2
#print axioms matSpec2_datos
#print axioms matSpec2_traza
#print axioms matSpec2_det
#print axioms matSpec_ch_cuadrado
#print axioms matSpec2_conjugada
#print axioms matMu2_datos
#print axioms area_spectre_completa
#print axioms matPop_traza
#print axioms matPop_det
#print axioms matPop_cayley_hamilton
#print axioms det_potencia_matPop
#print axioms poblacionesPop_succ
#print axioms primera_columna_succ
#print axioms poblacionesPop_matriz
#print axioms poblacionesPop_primeras
#print axioms especies_unimodulares
#print axioms euler_poincare_6
#print axioms euler_poincare_6_ejemplo
#print axioms euler_poincare_6_corpus
#print axioms mayer_vietoris
#print axioms mayer_vietoris_union
#print axioms mayer_vietoris_corpus
#print axioms cierre_h37

end EntrelazamientoA2AreaSpectreEuler6H37
