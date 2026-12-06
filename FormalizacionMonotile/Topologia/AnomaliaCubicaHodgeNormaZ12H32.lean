import FormalizacionMonotile.Topologia.CasimirTensorGaussBonnetA2H31

/-!
# AnomaliaCubicaHodgeNormaZ12H32: norma de `Z[zeta12]`, anomalia cubica y Hodge-Euler

H31 cerro Gauss-Bonnet combinatorio y la fusion tensorial de `A2`.  H32 une tres
piezas discretas que hasta ahora vivian separadas:

* **Norma ciclotomica de `Z[zeta12]`.**  Para `z = a0 + a1 x + a2 x^2 + a3 x^3`
  con `x^4 = x^2 - 1`, se define `U = a0^2 - a2^2 + 2 a1 a3 + a3^2` y
  `W = 2 a0 a2 + a2^2 - a1^2 - 2 a1 a3`; la norma es `N(z) = U^2 + U W + W^2`.
  La identidad `4 N = (2U + W)^2 + 3 W^2` prueba `N >= 0`, y `N(z) = 0` si y
  solo si `U = W = 0`.  El producto de `Z[zeta12]` induce en el par `(U, W)` el
  producto de `Z[omega]` (`omega^2 + omega + 1 = 0`), de donde
  `N(z w) = N(z) N(w)`.  Los generadores canonicos dan `N(1) = N(zeta12) =
  N(1 - zeta12) = 1` y `N(1 + zeta12^2) = 9 = 3 C_2(8)`.
* **Anomalia cubica de `A2`.**  `A3(p,q)` es el coeficiente cubico de la
  representacion dominante `(p,q)`; es entero en la caja `p + q <= 4`, se anula
  en las autoconjugadas, es antisimetrico y cancela en las cinco fusiones
  `3 x 3b`, `3 x 3`, `3 x 6`, `3 x 8` y `8 x 8`.
* **Hodge-Euler y Mayer-Vietoris.**  `chi = b0 - b1 + b2` reproduce el Euler
  celular de los cuatro parches (anillo/anillo/disco/disco) y del total
  (esfera).  La suma de `V - E + F` y la suma de defectos `delta_V + delta_F`
  se pegan sin correccion; el total `4 = 2 chi` coincide con la suma de los
  cuatro defectos.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace AnomaliaCubicaHodgeNormaZ12H32

set_option maxRecDepth 100000

open WeylCasimirA2H28
open IndiceDynkinEulerA2H30

/-! ## 1. Norma ciclotomica de `Z[zeta12]` -/

/-- Un elemento `a0 + a1 x + a2 x^2 + a3 x^3` de `Z[zeta12]`. -/
abbrev Z12 := Int × Int × Int × Int

/-- `U = a0^2 - a2^2 + 2 a1 a3 + a3^2`. -/
def U (a0 a1 a2 a3 : Int) : Int :=
  a0*a0 - a2*a2 + 2*a1*a3 + a3*a3

/-- `W = 2 a0 a2 + a2^2 - a1^2 - 2 a1 a3`. -/
def W (a0 a1 a2 a3 : Int) : Int :=
  2*a0*a2 + a2*a2 - a1*a1 - 2*a1*a3

/-- Norma de Eisenstein en el par `(U, W)`: `u^2 + u w + w^2`. -/
def normaOmega (u w : Int) : Int := u*u + u*w + w*w

/-- Norma ciclotomica `N(z) = U^2 + U W + W^2`. -/
def normaZ12 (a0 a1 a2 a3 : Int) : Int :=
  normaOmega (U a0 a1 a2 a3) (W a0 a1 a2 a3)

/-- **Identidad de suma de cuadrados**: `4 N = (2U + W)^2 + 3 W^2`. -/
theorem norma_suma (a0 a1 a2 a3 : Int) :
    4 * normaZ12 a0 a1 a2 a3 =
      (2 * U a0 a1 a2 a3 + W a0 a1 a2 a3) *
        (2 * U a0 a1 a2 a3 + W a0 a1 a2 a3)
      + 3 * (W a0 a1 a2 a3 * W a0 a1 a2 a3) := by
  unfold normaZ12 normaOmega U W
  grind

/-- Todo cuadrado entero es no negativo. -/
theorem cuadrado_no_negativo (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hh : 0 ≤ (-x) * (-x) := Int.mul_nonneg h' h'
    rwa [Int.neg_mul_neg] at hh

/-- **La norma no es negativa.** -/
theorem norma_no_negativa (a0 a1 a2 a3 : Int) :
    0 ≤ normaZ12 a0 a1 a2 a3 := by
  have h4 := norma_suma a0 a1 a2 a3
  have hA : 0 ≤ (2 * U a0 a1 a2 a3 + W a0 a1 a2 a3) *
      (2 * U a0 a1 a2 a3 + W a0 a1 a2 a3) := cuadrado_no_negativo _
  have hB : 0 ≤ W a0 a1 a2 a3 * W a0 a1 a2 a3 := cuadrado_no_negativo _
  have h3 : 0 ≤ 3 * (W a0 a1 a2 a3 * W a0 a1 a2 a3) := by omega
  omega

/-- **La norma se anula solo en el origen**: `N(z) = 0` si y solo si `U = W = 0`. -/
theorem norma_cero_iff (a0 a1 a2 a3 : Int) :
    normaZ12 a0 a1 a2 a3 = 0 ↔
      U a0 a1 a2 a3 = 0 ∧ W a0 a1 a2 a3 = 0 := by
  constructor
  · intro h
    have h4 := norma_suma a0 a1 a2 a3
    have hA : 0 ≤ (2 * U a0 a1 a2 a3 + W a0 a1 a2 a3) *
        (2 * U a0 a1 a2 a3 + W a0 a1 a2 a3) := cuadrado_no_negativo _
    have hB : 0 ≤ W a0 a1 a2 a3 * W a0 a1 a2 a3 := cuadrado_no_negativo _
    have h3 : 0 ≤ 3 * (W a0 a1 a2 a3 * W a0 a1 a2 a3) := by omega
    have hsum : (2 * U a0 a1 a2 a3 + W a0 a1 a2 a3) *
        (2 * U a0 a1 a2 a3 + W a0 a1 a2 a3)
        + 3 * (W a0 a1 a2 a3 * W a0 a1 a2 a3) = 0 := by omega
    have hAz : (2 * U a0 a1 a2 a3 + W a0 a1 a2 a3) *
        (2 * U a0 a1 a2 a3 + W a0 a1 a2 a3) = 0 := by omega
    have hBz : 3 * (W a0 a1 a2 a3 * W a0 a1 a2 a3) = 0 := by omega
    have hWW : W a0 a1 a2 a3 * W a0 a1 a2 a3 = 0 := by omega
    have hW : W a0 a1 a2 a3 = 0 := by
      rcases Int.mul_eq_zero.mp hWW with h | h <;> exact h
    have h2 : 2 * U a0 a1 a2 a3 + W a0 a1 a2 a3 = 0 := by
      rcases Int.mul_eq_zero.mp hAz with h | h <;> exact h
    exact ⟨by omega, hW⟩
  · rintro ⟨hU, hW⟩
    unfold normaZ12 normaOmega
    rw [hU, hW]
    decide

/-- Producto en `Z[zeta12]`, usando `x^4 = x^2 - 1`. -/
def mulZ12 (a b : Z12) : Z12 :=
  let a0 := a.1; let a1 := a.2.1; let a2 := a.2.2.1; let a3 := a.2.2.2
  let b0 := b.1; let b1 := b.2.1; let b2 := b.2.2.1; let b3 := b.2.2.2
  (a0*b0 - a1*b3 - a3*b1 - a2*b2 - a3*b3,
   a0*b1 + a1*b0 - a2*b3 - a3*b2,
   a0*b2 + a1*b1 + a2*b0 + a1*b3 + a3*b1 + a2*b2,
   a0*b3 + a1*b2 + a2*b1 + a3*b0 + a2*b3 + a3*b2)

/-- Paso de `Z[zeta12]` a `Z[omega]` mediante `(U, W)`. -/
def phi (z : Z12) : Int × Int :=
  (U z.1 z.2.1 z.2.2.1 z.2.2.2, W z.1 z.2.1 z.2.2.1 z.2.2.2)

/-- Producto de Eisenstein en `Z[omega]`: `(u1 u2 - w1 w2, u1 w2 + w1 u2 + w1 w2)`. -/
def mulOmega (x y : Int × Int) : Int × Int :=
  (x.1*y.1 - x.2*y.2, x.1*y.2 + x.2*y.1 + x.2*y.2)

/-- **`phi` es multiplicativo.** -/
theorem phi_mul (a b : Z12) :
    phi (mulZ12 a b) = mulOmega (phi a) (phi b) := by
  unfold phi mulOmega mulZ12 U W
  grind

/-- **La norma de Eisenstein es multiplicativa.** -/
theorem normaOmega_mul (u1 w1 u2 w2 : Int) :
    normaOmega (mulOmega (u1,w1) (u2,w2)).1
        (mulOmega (u1,w1) (u2,w2)).2 =
      normaOmega u1 w1 * normaOmega u2 w2 := by
  unfold mulOmega normaOmega
  grind

/-- La norma de un punto de `Z[zeta12]`. -/
def normaPunto (z : Z12) : Int := normaZ12 z.1 z.2.1 z.2.2.1 z.2.2.2

/-- `normaPunto` es la norma de `phi(z)`. -/
theorem normaPunto_eq (z : Z12) :
    normaPunto z = normaOmega (phi z).1 (phi z).2 := rfl

/-- **La norma ciclotomica es multiplicativa.** -/
theorem norma_multiplicativa (a b : Z12) :
    normaPunto (mulZ12 a b) = normaPunto a * normaPunto b := by
  simp only [normaPunto_eq]
  rw [phi_mul]
  exact normaOmega_mul (phi a).1 (phi a).2 (phi b).1 (phi b).2

/-- **Generador `1`**: `N(1) = 1`. -/
theorem norma_uno : normaZ12 1 0 0 0 = 1 := by decide

/-- **Generador `zeta12`**: `N(zeta12) = 1`. -/
theorem norma_zeta12 : normaZ12 0 1 0 0 = 1 := by decide

/-- **Uniformizador**: `N(1 - zeta12) = 1`. -/
theorem norma_uno_menos_zeta12 : normaZ12 1 (-1) 0 0 = 1 := by decide

/-- **Rama corta**: `N(1 + zeta12^2) = 9`. -/
theorem norma_uno_mas_zeta12_cuadrado : normaZ12 1 0 1 0 = 9 := by decide

/-- **Puente con `A2`**: las tres unidades valen `dim(1) = 1` y `N(1 + zeta12^2)`
coincide con `3 C_2(8) = 9`. -/
theorem norma_puente_casimir :
    normaZ12 1 0 0 0 = weylDim 0 0 ∧
    normaZ12 0 1 0 0 = weylDim 0 0 ∧
    normaZ12 1 (-1) 0 0 = weylDim 0 0 ∧
    normaZ12 1 0 1 0 = casimir3 1 1 := by decide

/-! ## 2. Anomalia cubica de `A2` -/

/-- Numerador de la anomalia cubica. -/
def numeradorAnomalia (p q : Int) : Int :=
  (p - q) * (p + 2*q + 3) * (2*p + q + 3) *
    (p + 1) * (q + 1) * (p + q + 2)

/-- `A3(p,q) = (p-q)(p+2q+3)(2p+q+3)(p+1)(q+1)(p+q+2) / 120`. -/
def anomaliaCubicaA2 (p q : Int) : Int := numeradorAnomalia p q / 120

/-- **Divisibilidad por `120`** en la caja `0 <= p`, `0 <= q`, `p + q <= 4`. -/
theorem anomalia_caja_entera (p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : p + q ≤ 4) : 120 ∣ numeradorAnomalia p q := by
  have hp4 : p ≤ 4 := by omega
  have hq4 : q ≤ 4 := by omega
  have hp' : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
  rcases hp' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Tabla de los 15 dominantes.** -/
theorem anomalia_tabla :
    dominantes.map (fun w => anomaliaCubicaA2 w.1 w.2) =
      [0, 1, -1, 7, -7, 0, 27, -27, 14, -14, 77, -77, 64, -64, 0] := by
  decide

/-- **Toda representacion autoconjugada tiene anomalia nula.** -/
theorem anomalia_autoconjugada (p : Int) : anomaliaCubicaA2 p p = 0 := by
  unfold anomaliaCubicaA2 numeradorAnomalia
  simp

/-- **Antisimetria** en la caja: `A3(q,p) = -A3(p,q)`. -/
theorem anomalia_antisimetrica (p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : p + q ≤ 4) :
    anomaliaCubicaA2 p q + anomaliaCubicaA2 q p = 0 := by
  have hp4 : p ≤ 4 := by omega
  have hq4 : q ≤ 4 := by omega
  have hp' : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
  rcases hp' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Fusion `3 x 3b = 8 + 1`**: `0 = 0`. -/
theorem anomalia_fusion_3_3b :
    weylDim 0 1 * anomaliaCubicaA2 1 0 + weylDim 1 0 * anomaliaCubicaA2 0 1 =
      anomaliaCubicaA2 1 1 + anomaliaCubicaA2 0 0 := by decide

/-- **Fusion `3 x 3 = 6 + 3b`**: `6 = 7 - 1`. -/
theorem anomalia_fusion_3_3 :
    weylDim 1 0 * anomaliaCubicaA2 1 0 + weylDim 1 0 * anomaliaCubicaA2 1 0 =
      anomaliaCubicaA2 2 0 + anomaliaCubicaA2 0 1 := by decide

/-- **Fusion `3 x 6 = 10 + 8`**: `27 = 27 + 0`. -/
theorem anomalia_fusion_3_6 :
    weylDim 2 0 * anomaliaCubicaA2 1 0 + weylDim 1 0 * anomaliaCubicaA2 2 0 =
      anomaliaCubicaA2 3 0 + anomaliaCubicaA2 1 1 := by decide

/-- **Fusion `3 x 8 = 15 + 6b + 3`**: `8 = 14 - 7 + 1`. -/
theorem anomalia_fusion_3_8 :
    weylDim 1 1 * anomaliaCubicaA2 1 0 + weylDim 1 0 * anomaliaCubicaA2 1 1 =
      anomaliaCubicaA2 2 1 + anomaliaCubicaA2 0 2 + anomaliaCubicaA2 1 0 := by decide

/-- **Fusion `8 x 8 = 27 + 10 + 10b + 8 + 8 + 1`**: `0 = 0`. -/
theorem anomalia_fusion_8_8 :
    weylDim 1 1 * anomaliaCubicaA2 1 1 + weylDim 1 1 * anomaliaCubicaA2 1 1 =
      anomaliaCubicaA2 2 2 + anomaliaCubicaA2 3 0 + anomaliaCubicaA2 0 3 +
        anomaliaCubicaA2 1 1 + anomaliaCubicaA2 1 1 + anomaliaCubicaA2 0 0 := by decide

/-! ## 3. Hodge-Euler y pegado Mayer-Vietoris -/

/-- Euler-Hodge `chi = b0 - b1 + b2`. -/
def eulerHodge (b0 b1 b2 : Int) : Int := b0 - b1 + b2

/-- **Cancelacion de rangos (Euler-Poincare)**: `b0 - b1 + b2 = c0 - c1 + c2`. -/
theorem hodge_euler_rango (b0 b1 b2 c0 c1 c2 r1 r2 : Int)
    (h0 : b0 = c0 - r1) (h1 : b1 = c1 - r1 - r2) (h2 : b2 = c2 - r2) :
    b0 - b1 + b2 = c0 - c1 + c2 := by omega

/-- **H14 (anillo)**: `b0 = b2 = 1`, `b1 = 2`, `chi = 0`. -/
theorem hodge_h14 : eulerHodge 1 2 1 = 0 := by decide

/-- **H15 (disco)**: `chi = 1`. -/
theorem hodge_h15 : eulerHodge 1 0 0 = 1 := by decide

/-- **LIMPIO (disco)**: `chi = 1`. -/
theorem hodge_limpio : eulerHodge 1 0 0 = 1 := by decide

/-- **CORONA (anillo)**: `chi = 0`. -/
theorem hodge_corona : eulerHodge 1 2 1 = 0 := by decide

/-- **Total (esfera)**: `b0 = b2 = 1`, `b1 = 0`, `chi = 2`. -/
theorem hodge_total : eulerHodge 1 0 1 = 2 := by decide

/-- **Pegado de los cuatro parches**: `0 + 1 + 1 + 0 = 2`. -/
theorem hodge_suma_parches :
    eulerHodge 1 2 1 + eulerHodge 1 0 0 + eulerHodge 1 0 0 + eulerHodge 1 2 1 =
      eulerHodge 1 0 1 := by decide

/-- **Euler celular aditivo**: la suma de `V - E + F` es el `V - E + F` total. -/
theorem euler_encolado (V1 E1 F1 V2 E2 F2 V3 E3 F3 V4 E4 F4 : Int) :
    (V1 + V2 + V3 + V4) - (E1 + E2 + E3 + E4) + (F1 + F2 + F3 + F4) =
      (V1 - E1 + F1) + (V2 - E2 + F2) + (V3 - E3 + F3) + (V4 - E4 + F4) := by
  omega

/-- **Curvatura aditiva**: la suma de `delta_V + delta_F` es el defecto total. -/
theorem curvatura_encolado (dV1 dF1 dV2 dF2 dV3 dF3 dV4 dF4 : Int) :
    (dV1 + dV2 + dV3 + dV4) + (dF1 + dF2 + dF3 + dF4) =
      (dV1 + dF1) + (dV2 + dF2) + (dV3 + dF3) + (dV4 + dF4) := by
  omega

/-- **Mayer-Vietoris, Euler**: los cuatro parches suman `2` y el total da `2`. -/
theorem mayer_vietoris_euler :
    ((526:Int) - 603 + 77) + (530 - 606 + 77) +
      (519 - 594 + 76) + (790 - 891 + 101) = 2 ∧
    ((526:Int) + 530 + 519 + 790) - (603 + 606 + 594 + 891) +
      (77 + 77 + 76 + 101) = 2 := by decide

/-- **Mayer-Vietoris, curvatura**: los cuatro defectos suman `4`, igual que el
total `3795 + (-3791)`. -/
theorem mayer_vietoris_curvatura :
    ((885:Int) + 886 + 875 + 1149) + (-885 + -884 + -873 + -1149) = 4 ∧
    ((885:Int) + -885) + (886 + -884) + (875 + -873) + (1149 + -1149) = 4 := by
  decide

/-- **Cierre discreto**: `4 = 2 chi(esfera)`. -/
theorem mayer_vietoris_total :
    (4:Int) = 2 * eulerHodge 1 0 1 := by
  unfold eulerHodge
  decide

#print axioms norma_suma
#print axioms norma_no_negativa
#print axioms norma_cero_iff
#print axioms norma_multiplicativa
#print axioms norma_uno
#print axioms norma_zeta12
#print axioms norma_uno_menos_zeta12
#print axioms norma_uno_mas_zeta12_cuadrado
#print axioms norma_puente_casimir
#print axioms anomalia_caja_entera
#print axioms anomalia_tabla
#print axioms anomalia_autoconjugada
#print axioms anomalia_antisimetrica
#print axioms anomalia_fusion_3_3b
#print axioms anomalia_fusion_3_3
#print axioms anomalia_fusion_3_6
#print axioms anomalia_fusion_3_8
#print axioms anomalia_fusion_8_8
#print axioms hodge_euler_rango
#print axioms hodge_h14
#print axioms hodge_h15
#print axioms hodge_limpio
#print axioms hodge_corona
#print axioms hodge_total
#print axioms hodge_suma_parches
#print axioms euler_encolado
#print axioms curvatura_encolado
#print axioms mayer_vietoris_euler
#print axioms mayer_vietoris_curvatura
#print axioms mayer_vietoris_total

end AnomaliaCubicaHodgeNormaZ12H32
