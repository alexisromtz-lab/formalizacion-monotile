import FormalizacionMonotile.Topologia.EntrelazamientoA2AreaSpectreEuler6H37

/-!
# HermiticaZ12DeflacionSpectreConoH38

H37 dejo el Spectre en `Z[zeta12]` con su factor de area `mu^2 = 7 + 4 sqrt3`.
H38 cierra tres piezas que estaban separadas:

* **Metrica hermitica exacta.**  La conjugacion de `Z[zeta12]` es
  `conj (a0,a1,a2,a3) = (a0+a2, a1, -a2, -(a1+a3))`; es una involucion y un
  automorfismo de anillo.  El producto
  `z * conj z = H(z) + K(z) sqrt3`, con
  `H = a0^2+a1^2+a2^2+a3^2+a0a2+a1a3` y `K = a0a1+a1a2+a2a3`, y la norma
  ciclotomica colapsa a la forma de Pell
  `N(z) = H(z)^2 - 3 K(z)^2`.  `H` es **definida positiva**:
  `4H = (2a0+a2)^2 + 3a2^2 + (2a1+a3)^2 + 3a3^2`, y es invariante bajo la
  multiplicacion por `zeta12` (giro de `30` grados).
* **Deflacion bilateral.**  `mu = 2 + sqrt3` es unidad; su inversa es
  `muBar = 2 - sqrt3 = conj mu`.  La deflacion `mu^{-n} = muBar^n` se escribe
  en coordenadas de Chebyshev `(p_n, q_n)` con `p_{n+1} = 2p_n + 3q_n`,
  `q_{n+1} = p_n + 2q_n` y las recurrencias de segundo orden
  `p_{n+2} = 4p_{n+1} - p_n`, `q_{n+2} = 4q_{n+1} - q_n`.  El producto
  bilateral es exactamente `1`: `mu^n * muBar^n = 1`, y toda potencia
  deflactada es unidad (`N = 1`).
* **Dualidad de anomalia y cono.**  `weylDim p q = weylDim q p` y
  `A3(p,q) + A3(q,p) = 0` para todo `p, q : Int` (no solo en la caja): la
  anomalia cubica de `sl3` es antisimetrica bajo la dualidad de pesos.  El
  cono de una aplicacion de cadena entre complejos de `3` terminos tiene
  `4` terminos, `(D0, D1+C0, D2+C1, C2)`, de donde
  `chi(Cono) = chi(D) - chi(C)`; se instancia en los encajes sellados
  `h14 -> h15` y `limpio -> total`.

Todo es aritmetica exacta sobre `Int`; sin `sorry`, sin `native_decide`, sin
Mathlib y sin axiomas propios.
-/

namespace HermiticaZ12DeflacionSpectreConoH38

set_option maxRecDepth 100000

open AnomaliaCubicaHodgeNormaZ12H32
open WeylCasimirA2H28
open SpectreContornoWeylUniversalLefschetzH34
open InflacionSpectreZ12EulerHodgeH35
open Pell3CartanKillingSpectreH36
open EntrelazamientoA2AreaSpectreEuler6H37

/-! ## 1. Conjugacion hermitica de `Z[zeta12]` -/

/-- Conjugacion de `Z[zeta12]` en la base `(1, x, x^2, x^3)`:
`x -> x^(-1) = x - x^3` sobre las unidades unidad-norma, extendida
linealmente. En coordenadas: `(a0+a2, a1, -a2, -(a1+a3))`. -/
def conjZ12 : Z12 → Z12
  | (a0, a1, a2, a3) => (a0 + a2, a1, -a2, -(a1 + a3))

/-- Parte real de la forma hermitica: `H(z) = <z,z>`. -/
def H : Z12 → Int
  | (a0, a1, a2, a3) =>
      a0*a0 + a1*a1 + a2*a2 + a3*a3 + a0*a2 + a1*a3

/-- Parte `sqrt3` de la forma hermitica: `K(z) = Im(z * conj z) / sqrt3`. -/
def K : Z12 → Int
  | (a0, a1, a2, a3) => a0*a1 + a1*a2 + a2*a3

/-- Forma hermitica bilineal `h(z,w) = z * conj w`. -/
def herm (z w : Z12) : Z12 := mulZ12 z (conjZ12 w)

/-- **La conjugacion es involutiva**: `conj (conj z) = z`. -/
theorem conj_invol (z : Z12) : conjZ12 (conjZ12 z) = z := by
  obtain ⟨a0, a1, a2, a3⟩ := z
  unfold conjZ12
  grind

/-- **La conjugacion es un automorfismo de anillo**: `conj(z w) = conj z conj w`. -/
theorem conj_mul (z w : Z12) :
    conjZ12 (mulZ12 z w) = mulZ12 (conjZ12 z) (conjZ12 w) := by
  obtain ⟨a0, a1, a2, a3⟩ := z
  obtain ⟨b0, b1, b2, b3⟩ := w
  unfold conjZ12 mulZ12
  grind

/-- **Forma hermitica real**: `z * conj z = H(z) + K(z) sqrt3`. -/
theorem mul_conj_real (z : Z12) :
    mulZ12 z (conjZ12 z) = realZ3 (H z) (K z) := by
  obtain ⟨a0, a1, a2, a3⟩ := z
  unfold mulZ12 conjZ12 realZ3 H K
  grind

/-- **La forma hermitica es autoconjugada**: `h(z,z) = conj h(z,z)`. -/
theorem herm_autoconjugada (z : Z12) :
    conjZ12 (herm z z) = mulZ12 (conjZ12 z) z := by
  unfold herm
  rw [conj_mul, conj_invol]

/-- **La norma ciclotomica es la forma de Pell de `(H, K)**:
`N(z) = H(z)^2 - 3 K(z)^2`. -/
theorem norma_eq_pell (z : Z12) :
    normaPunto z = H z * H z - 3 * (K z * K z) := by
  obtain ⟨a0, a1, a2, a3⟩ := z
  unfold normaPunto normaZ12 normaOmega U W H K
  grind

/-- **Identidad de suma de cuadrados para `H`**:
`4H = (2a0+a2)^2 + 3a2^2 + (2a1+a3)^2 + 3a3^2`. -/
theorem H_cuatro (z : Z12) :
    4 * H z = (2*z.1 + z.2.2.1)*(2*z.1 + z.2.2.1)
      + 3*(z.2.2.1*z.2.2.1)
      + (2*z.2.1 + z.2.2.2)*(2*z.2.1 + z.2.2.2)
      + 3*(z.2.2.2*z.2.2.2) := by
  obtain ⟨a0, a1, a2, a3⟩ := z
  unfold H
  grind

/-- **`H` no es negativa**: `0 <= H(z)`. -/
theorem H_no_neg (z : Z12) : 0 ≤ H z := by
  have h := H_cuatro z
  have h1 := cuadrado_no_negativo (2*z.1 + z.2.2.1)
  have h2 := cuadrado_no_negativo z.2.2.1
  have h3 := cuadrado_no_negativo (2*z.2.1 + z.2.2.2)
  have h4 := cuadrado_no_negativo z.2.2.2
  omega

/-- **`H` es definida positiva**: `H(z) = 0` solo en el origen. -/
theorem H_definida (z : Z12) (hz : H z = 0) : z = (0, 0, 0, 0) := by
  obtain ⟨a0, a1, a2, a3⟩ := z
  simp only [H] at hz
  have h4 : 4*(a0*a0 + a1*a1 + a2*a2 + a3*a3 + a0*a2 + a1*a3)
      = (2*a0 + a2)*(2*a0 + a2) + 3*(a2*a2)
        + (2*a1 + a3)*(2*a1 + a3) + 3*(a3*a3) := by grind
  have h1 := cuadrado_no_negativo (2*a0 + a2)
  have h2 := cuadrado_no_negativo a2
  have h3 := cuadrado_no_negativo (2*a1 + a3)
  have h4n := cuadrado_no_negativo a3
  have hsq : (2*a0 + a2)*(2*a0 + a2) + 3*(a2*a2)
        + (2*a1 + a3)*(2*a1 + a3) + 3*(a3*a3) = 0 := by omega
  have hA : (2*a0 + a2)*(2*a0 + a2) = 0 := by omega
  have hB : 3*(a2*a2) = 0 := by omega
  have hC : (2*a1 + a3)*(2*a1 + a3) = 0 := by omega
  have hD : 3*(a3*a3) = 0 := by omega
  have ha2 : a2 = 0 := by
    have h : a2*a2 = 0 := by omega
    rcases Int.mul_eq_zero.mp h with h | h <;> exact h
  have ha3 : a3 = 0 := by
    have h : a3*a3 = 0 := by omega
    rcases Int.mul_eq_zero.mp h with h | h <;> exact h
  have ha0 : a0 = 0 := by
    have h : 2*a0 + a2 = 0 := by
      rcases Int.mul_eq_zero.mp hA with h | h <;> exact h
    omega
  have ha1 : a1 = 0 := by
    have h : 2*a1 + a3 = 0 := by
      rcases Int.mul_eq_zero.mp hC with h | h <;> exact h
    omega
  subst ha0; subst ha1; subst ha2; subst ha3
  rfl

/-- **La metrica hermitica es definida positiva**:
`0 <= H(z)` y `H(z) = 0` si y solo si `z = 0`. -/
theorem hermitica_definida_positiva (z : Z12) :
    0 ≤ H z ∧ (H z = 0 ↔ z = (0, 0, 0, 0)) := by
  refine ⟨H_no_neg z, ⟨H_definida z, ?_⟩⟩
  rintro rfl
  decide

/-- **La metrica es invariante bajo el giro `zeta12`**:
`H(zeta12 * z) = H(z)` para todo `z`. -/
theorem hermitica_invariante_rotacion (z : Z12) :
    H (mulZ12 zeta12Z z) = H z := by
  obtain ⟨a0, a1, a2, a3⟩ := z
  unfold mulZ12 zeta12Z H
  grind

/-! ## 2. El elemento de Spectre y su deflacion -/

/-- **`u = 1 + zeta12` tiene norma hermitica `mu`**:
`u * conj u = 2 + sqrt3 = mu`. -/
theorem uSpectre_mul_conj :
    mulZ12 uSpectre (conjZ12 uSpectre) = muSpectre := by
  decide

/-- `H(u) = 2` y `K(u) = 1`, las coordenadas de `mu`. -/
theorem H_K_uSpectre : H uSpectre = 2 ∧ K uSpectre = 1 := by
  constructor <;> decide

/-- El inverso de `mu` es su conjugado: `muBar = 2 - sqrt3 = realZ3 2 (-1)`. -/
theorem muConjugado_realZ3 : muConjugado = realZ3 2 (-1) := by
  decide

/-- Deflacion `mu^(-n) = muBar^n`, en coordenadas `p_n - q_n sqrt3`. -/
def deflacion (n : Nat) : Z12 := realZ3 (parMu n).1 (-(parMu n).2)

/-- Arranque de la deflacion: `mu^(-0) = 1`. -/
theorem deflacion_cero : deflacion 0 = unoZ := by
  decide

/-- **Paso de la deflacion**: multiplicar por `muBar`. -/
theorem deflacion_succ (n : Nat) :
    deflacion (n + 1) = mulZ12 muConjugado (deflacion n) := by
  rw [show deflacion (n+1) = realZ3 (parMu (n+1)).1 (-(parMu (n+1)).2)
    from rfl]
  rw [parMu_succ]
  unfold deflacion muConjugado realZ3 mulZ12
  grind

/-- **La deflacion es literalmente `muBar^n`. -/
theorem deflacion_es_potencia (n : Nat) :
    deflacion n = potenciaZ12 n muConjugado := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [deflacion_succ, ih]
      show mulZ12 muConjugado (potenciaZ12 n muConjugado)
        = potenciaZ12 (n + 1) muConjugado
      rfl

/-- **Producto de enteros cuadraticos reales**:
`(a + b sqrt3)(c + d sqrt3) = (ac + 3bd) + (ad + bc) sqrt3`. -/
theorem realZ3_mul (a b c d : Int) :
    mulZ12 (realZ3 a b) (realZ3 c d) =
      realZ3 (a*c + 3*(b*d)) (a*d + b*c) := by
  unfold realZ3 mulZ12
  grind

/-- **Deflacion bilateral exacta**: `mu^n * mu^(-n) = 1` para todo `n`. -/
theorem producto_bilateral (n : Nat) :
    mulZ12 (potenciaZ12 n muSpectre) (deflacion n) = unoZ := by
  cases h : parMu n with
  | mk p q =>
    have hp : potenciaZ12 n muSpectre = realZ3 p q := by
      rw [mu_potencia_es_realZ3 n, h]
    have hd : deflacion n = realZ3 p (-q) := by
      unfold deflacion; rw [h]
    rw [hp, hd, realZ3_mul]
    have hpell : p*p - 3*(q*q) = 1 := by
      simpa [h] using pell3_invariante_inflacion n
    have hlin : p*(-q) + q*p = 0 := by grind
    have hcuad : p*p + 3*(q*(-q)) = p*p - 3*(q*q) := by grind
    rw [hlin, hcuad, hpell]
    decide

/-- **Toda potencia deflactada es unidad**: `N(mu^(-n)) = 1`. -/
theorem norma_deflacion (n : Nat) : normaPunto (deflacion n) = 1 := by
  cases h : parMu n with
  | mk p q =>
    have hd : deflacion n = realZ3 p (-q) := by
      unfold deflacion; rw [h]
    rw [hd, norma_realZ3_pell]
    have hpell : p*p - 3*(q*q) = 1 := by
      simpa [h] using pell3_invariante_inflacion n
    have hsq : p*p - 3*((-q)*(-q)) = 1 := by
      rw [show (-q)*(-q) = q*q by grind]; exact hpell
    rw [hsq]
    decide

/-- **Primeras deflaciones**: `1, 2-sqrt3, 7-4sqrt3, 26-15sqrt3, ...`. -/
theorem deflacion_primeras :
    deflacion 0 = (1, 0, 0, 0) ∧
    deflacion 1 = (2, -2, 0, 1) ∧
    deflacion 2 = (7, -8, 0, 4) ∧
    deflacion 3 = (26, -30, 0, 15) ∧
    deflacion 4 = (97, -112, 0, 56) ∧
    deflacion 5 = (362, -418, 0, 209) := by
  decide

/-! ## 3. Recurrencias de Chebyshev y dualidad de anomalia -/

/-- **Chebyshev de primer orden para `p`**: `p_(n+1) = 2p_n + 3q_n`. -/
theorem chebyshev_p_succ (n : Nat) :
    (parMu (n+1)).1 = 2*(parMu n).1 + 3*(parMu n).2 := by
  rw [parMu_succ]

/-- **Chebyshev de primer orden para `q`**: `q_(n+1) = p_n + 2q_n`. -/
theorem chebyshev_q_succ (n : Nat) :
    (parMu (n+1)).2 = (parMu n).1 + 2*(parMu n).2 := by
  rw [parMu_succ]

/-- **Chebyshev de segundo orden para `p`**: `p_(n+2) = 4p_(n+1) - p_n`. -/
theorem chebyshev_p (n : Nat) :
    (parMu (n+2)).1 = 4*(parMu (n+1)).1 - (parMu n).1 := by
  rw [show n + 2 = (n+1)+1 by omega, parMu_succ, parMu_succ]
  grind

/-- **Chebyshev de segundo orden para `q`**: `q_(n+2) = 4q_(n+1) - q_n`. -/
theorem chebyshev_q (n : Nat) :
    (parMu (n+2)).2 = 4*(parMu (n+1)).2 - (parMu n).2 := by
  rw [show n + 2 = (n+1)+1 by omega, parMu_succ, parMu_succ]
  grind

/-- Primeras coordenadas: `(1,0), (2,1), (7,4), (26,15), (97,56), (362,209)`. -/
theorem parMu_primeras :
    parMu 0 = (1, 0) ∧ parMu 1 = (2, 1) ∧ parMu 2 = (7, 4) ∧
    parMu 3 = (26, 15) ∧ parMu 4 = (97, 56) ∧ parMu 5 = (362, 209) := by
  decide

/-- **La dimension de Weyl es simetrica**: `dim(p,q) = dim(q,p)`. -/
theorem weyl_dim_simetrica (p q : Int) : weylDim p q = weylDim q p := by
  have h1 := weyl_dim_entera p q
  have h2 := weyl_dim_entera q p
  have h : (p+1)*(q+1)*(p+q+2) = (q+1)*(p+1)*(q+p+2) := by grind
  omega

/-- **Dualidad de la anomalia cubica**: `A3(p,q) + A3(q,p) = 0`. -/
theorem anomalia_dual (p q : Int) :
    anomaliaCubicaA2 p q + anomaliaCubicaA2 q p = 0 := by
  have h1 := anomalia_universal p q
  have h2 := anomalia_universal q p
  have hw : weylDim q p = weylDim p q := weyl_dim_simetrica q p
  rw [hw] at h2
  have hfac : 2 * weylDim p q * (p - q) * (p + 2*q + 3) * (2*p + q + 3)
      + 2 * weylDim p q * (q - p) * (q + 2*p + 3) * (2*q + p + 3) = 0 := by
    grind
  have hsum : 120 * anomaliaCubicaA2 p q
      + 120 * anomaliaCubicaA2 q p = 0 := by
    rw [h1, h2]
    exact hfac
  omega

/-- La dualidad en forma de igualdad: `A3(q,p) = -A3(p,q)`. -/
theorem anomalia_dual_eq (p q : Int) :
    anomaliaCubicaA2 q p = -anomaliaCubicaA2 p q := by
  have h := anomalia_dual p q
  omega

/-! ## 4. Cono de una aplicacion de cadena -/

/-- Caracteristica de Euler de un complejo de `3` terminos. -/
def chi3 (C0 C1 C2 : Int) : Int := C0 - C1 + C2

/-- Caracteristica de Euler del cono de una aplicacion de cadena entre
complejos de `3` terminos: terminos `(D0, D1+C0, D2+C1, C2)`. -/
def chiCono (D0 D1 D2 C0 C1 C2 : Int) : Int :=
  D0 - (D1 + C0) + (D2 + C1) - C2

/-- **Teorema del cono**: `chi(Cono) = chi(D) - chi(C)`. -/
theorem chi_cono (D0 D1 D2 C0 C1 C2 : Int) :
    chiCono D0 D1 D2 C0 C1 C2 = chi3 D0 D1 D2 - chi3 C0 C1 C2 := by
  unfold chiCono chi3
  omega

/-- **El cono de un cuasi-isomorfismo tiene caracteristica cero**. -/
theorem chi_cono_exacto (D0 D1 D2 C0 C1 C2 : Int)
    (h : chi3 D0 D1 D2 = chi3 C0 C1 C2) :
    chiCono D0 D1 D2 C0 C1 C2 = 0 := by
  rw [chi_cono, h]
  omega

/-- **Encaje `h14 -> h15`**: el complejo crece en `(4, 3, 0)` celdas y la
caracteristica sube exactamente en `1`, como el cono de una `1-celda`. -/
theorem h14_sub_h15 :
    526 ≤ 530 ∧ 603 ≤ 606 ∧ 77 ≤ 77 ∧
    chi3 530 606 77 = chi3 526 603 77 + 1 := by
  decide

/-- **Encaje `limpio -> total`**: el complejo crece en `(1846, 2100, 255)`
celdas y la caracteristica sube exactamente en `1`. -/
theorem limpio_sub_total :
    519 ≤ 2365 ∧ 594 ≤ 2694 ∧ 76 ≤ 331 ∧
    chi3 2365 2694 331 = chi3 519 594 76 + 1 := by
  decide

/-- **El cono de los dos encajes vale `1`**, en ambos casos. -/
theorem cono_encajes :
    chi3 530 606 77 - chi3 526 603 77 = 1 ∧
    chi3 2365 2694 331 - chi3 519 594 76 = 1 ∧
    chiCono 530 606 77 526 603 77 = 1 ∧
    chiCono 2365 2694 331 519 594 76 = 1 := by
  decide

/-! ## 5. Cierre unificado -/

/-- **Cierre H38**: conjugacion hermitica, forma definida positiva, giro,
`u conj u = mu`, deflacion bilateral, recurrencias de Chebyshev, dualidad de
la anomalia, simetria de la dimension y `chi(Cono) = chi(D) - chi(C)`. -/
theorem cierre_h38 (z : Z12) (n : Nat) (p q : Int) :
    conjZ12 (conjZ12 z) = z ∧
    mulZ12 z (conjZ12 z) = realZ3 (H z) (K z) ∧
    normaPunto z = H z * H z - 3 * (K z * K z) ∧
    0 ≤ H z ∧
    H (mulZ12 zeta12Z z) = H z ∧
    mulZ12 uSpectre (conjZ12 uSpectre) = muSpectre ∧
    mulZ12 (potenciaZ12 n muSpectre) (deflacion n) = unoZ ∧
    normaPunto (deflacion n) = 1 ∧
    (parMu (n+2)).1 = 4*(parMu (n+1)).1 - (parMu n).1 ∧
    weylDim p q = weylDim q p ∧
    anomaliaCubicaA2 p q + anomaliaCubicaA2 q p = 0 ∧
    chiCono 530 606 77 526 603 77 = 1 := by
  refine ⟨conj_invol z, mul_conj_real z, norma_eq_pell z, H_no_neg z,
          hermitica_invariante_rotacion z, uSpectre_mul_conj,
          producto_bilateral n, norma_deflacion n, chebyshev_p n,
          weyl_dim_simetrica p q, anomalia_dual p q, ?_⟩
  decide

/-! ## 6. Certificado -/

#print axioms conj_invol
#print axioms conj_mul
#print axioms mul_conj_real
#print axioms herm_autoconjugada
#print axioms norma_eq_pell
#print axioms H_cuatro
#print axioms H_no_neg
#print axioms H_definida
#print axioms hermitica_definida_positiva
#print axioms hermitica_invariante_rotacion
#print axioms uSpectre_mul_conj
#print axioms H_K_uSpectre
#print axioms muConjugado_realZ3
#print axioms deflacion_cero
#print axioms deflacion_succ
#print axioms deflacion_es_potencia
#print axioms realZ3_mul
#print axioms producto_bilateral
#print axioms norma_deflacion
#print axioms deflacion_primeras
#print axioms chebyshev_p_succ
#print axioms chebyshev_q_succ
#print axioms chebyshev_p
#print axioms chebyshev_q
#print axioms parMu_primeras
#print axioms weyl_dim_simetrica
#print axioms anomalia_dual
#print axioms anomalia_dual_eq
#print axioms chi_cono
#print axioms chi_cono_exacto
#print axioms h14_sub_h15
#print axioms limpio_sub_total
#print axioms cono_encajes
#print axioms cierre_h38

end HermiticaZ12DeflacionSpectreConoH38
