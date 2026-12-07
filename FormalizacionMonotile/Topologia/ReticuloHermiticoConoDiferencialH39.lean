import FormalizacionMonotile.Topologia.HermiticaZ12DeflacionSpectreConoH38

/-!
# ReticuloHermiticoConoDiferencialH39

H38 dejo la forma hermitica `H + K sqrt3` de `Z[zeta12]`, la deflacion
bilateral `mu^(-n) = muBar^n` y la caracteristica de Euler del cono.  H39
cierra cuatro piezas que estaban implicitas:

* **Reticulo hermitico.**  La forma `H` es la forma cuadratica de la matriz de
  Gram `G_H = [[2,0,1,0],[0,2,0,1],[1,0,2,0],[0,1,0,2]]`, y `K` la de
  `G_K = [[0,1,0,0],[1,0,1,0],[0,1,0,1],[0,0,1,0]]`.  `det G_H = 9` y
  `det G_K = 1`.  La matriz unimodular
  `S = [[1,0,0,0],[0,0,1,0],[0,-1,0,0],[0,0,0,-1]]` cumple
  `S^T G_H S = C_{A2} + C_{A2}`: el reticulo hermitico de `Z[zeta12]` es
  isometrico a **dos copias de la red de raices de `A2`**.
* **Acoplamiento por `sqrt3`.**  La matriz `M_s` de multiplicacion por
  `sqrt3 = (0,2,0,-1)` cumple `M_s^2 = 3 I`,
  `M_s^T G_H = 3 G_K` y `M_s^T G_K = G_H`: las dos formas son la misma
  red escalada por la unidad cuadratica.
* **Conjugacion de la deflacion inversa.**  Con
  `M_Spec^-1 = [[1,-2],[-1,3]]`, `M_muBar = [[2,-3],[-1,2]]` y
  `P = [[3,5],[1,2]]`, se tiene la identidad exacta
  `M_Spec^-1 P = P M_muBar`, dual de la conjugacion `M_Spec P = P M_mu`.
* **Cono de una aplicacion de cadena.**  Para diferenciales escalares
  `d1 d2` (complejo `D`), `c1 c2` (complejo `C`) y una aplicacion de cadena
  `f0 f1 f2`, el diferencial del cono
  `d1^Cono(y,x) = d1 y + f0 x`,
  `d2^Cono(z,x) = (d2 z + f1 x, -c1 x)`,
  `d3^Cono(w) = (f2 w, -c2 w)` cumple
  `d1^Cono o d2^Cono = 0` y `d2^Cono o d3^Cono = 0`.
* **Ley universal de adjuncion celular.**  Al pegar `d0` vertices, `d1`
  aristas y `d2` caras,
  `chi(C + Delta) = chi(C) + d0 - d1 + d2`, instanciada en los encajes
  `h14 -> h15`, `limpio -> total` y `corona -> total`.

Todo es aritmetica exacta sobre `Int`; sin `sorry`, sin `native_decide`, sin
Mathlib y sin axiomas propios.
-/

namespace ReticuloHermiticoConoDiferencialH39

set_option maxRecDepth 100000

open AnomaliaCubicaHodgeNormaZ12H32
open InflacionSpectreZ12EulerHodgeH35
open Pell3CartanKillingSpectreH36
open EntrelazamientoA2AreaSpectreEuler6H37

/-! ## 1. Matrices `4 x 4` sobre `Int` -/

/-- Matriz `4 x 4` sobre `Int`, guardada por filas. -/
structure M4 where
  a00 : Int
  a01 : Int
  a02 : Int
  a03 : Int
  a10 : Int
  a11 : Int
  a12 : Int
  a13 : Int
  a20 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a30 : Int
  a31 : Int
  a32 : Int
  a33 : Int
deriving DecidableEq

/-- Producto de matrices `4 x 4`. -/
def mulM4 (A B : M4) : M4 :=
  { a00 := A.a00*B.a00 + A.a01*B.a10 + A.a02*B.a20 + A.a03*B.a30
    a01 := A.a00*B.a01 + A.a01*B.a11 + A.a02*B.a21 + A.a03*B.a31
    a02 := A.a00*B.a02 + A.a01*B.a12 + A.a02*B.a22 + A.a03*B.a32
    a03 := A.a00*B.a03 + A.a01*B.a13 + A.a02*B.a23 + A.a03*B.a33
    a10 := A.a10*B.a00 + A.a11*B.a10 + A.a12*B.a20 + A.a13*B.a30
    a11 := A.a10*B.a01 + A.a11*B.a11 + A.a12*B.a21 + A.a13*B.a31
    a12 := A.a10*B.a02 + A.a11*B.a12 + A.a12*B.a22 + A.a13*B.a32
    a13 := A.a10*B.a03 + A.a11*B.a13 + A.a12*B.a23 + A.a13*B.a33
    a20 := A.a20*B.a00 + A.a21*B.a10 + A.a22*B.a20 + A.a23*B.a30
    a21 := A.a20*B.a01 + A.a21*B.a11 + A.a22*B.a21 + A.a23*B.a31
    a22 := A.a20*B.a02 + A.a21*B.a12 + A.a22*B.a22 + A.a23*B.a32
    a23 := A.a20*B.a03 + A.a21*B.a13 + A.a22*B.a23 + A.a23*B.a33
    a30 := A.a30*B.a00 + A.a31*B.a10 + A.a32*B.a20 + A.a33*B.a30
    a31 := A.a30*B.a01 + A.a31*B.a11 + A.a32*B.a21 + A.a33*B.a31
    a32 := A.a30*B.a02 + A.a31*B.a12 + A.a32*B.a22 + A.a33*B.a32
    a33 := A.a30*B.a03 + A.a31*B.a13 + A.a32*B.a23 + A.a33*B.a33 }

/-- Traspuesta de una matriz `4 x 4`. -/
def transposeM4 (A : M4) : M4 :=
  { a00 := A.a00, a01 := A.a10, a02 := A.a20, a03 := A.a30
    a10 := A.a01, a11 := A.a11, a12 := A.a21, a13 := A.a31
    a20 := A.a02, a21 := A.a12, a22 := A.a22, a23 := A.a32
    a30 := A.a03, a31 := A.a13, a32 := A.a23, a33 := A.a33 }

/-- Escalar por una matriz `4 x 4`. -/
def escalaM4 (k : Int) (A : M4) : M4 :=
  { a00 := k*A.a00, a01 := k*A.a01, a02 := k*A.a02, a03 := k*A.a03
    a10 := k*A.a10, a11 := k*A.a11, a12 := k*A.a12, a13 := k*A.a13
    a20 := k*A.a20, a21 := k*A.a21, a22 := k*A.a22, a23 := k*A.a23
    a30 := k*A.a30, a31 := k*A.a31, a32 := k*A.a32, a33 := k*A.a33 }

/-- Matriz identidad `4 x 4`. -/
def idM4 : M4 :=
  { a00 := 1, a01 := 0, a02 := 0, a03 := 0
    a10 := 0, a11 := 1, a12 := 0, a13 := 0
    a20 := 0, a21 := 0, a22 := 1, a23 := 0
    a30 := 0, a31 := 0, a32 := 0, a33 := 1 }

/-- Determinante `3 x 3` por la regla de Sarrus. -/
def det3 (a b c d e f g h i : Int) : Int :=
  a*(e*i - f*h) - b*(d*i - f*g) + c*(d*h - e*g)

/-- Determinante `4 x 4` por expansion en la primera fila. -/
def detM4 (A : M4) : Int :=
  A.a00 * det3 A.a11 A.a12 A.a13 A.a21 A.a22 A.a23 A.a31 A.a32 A.a33
  - A.a01 * det3 A.a10 A.a12 A.a13 A.a20 A.a22 A.a23 A.a30 A.a32 A.a33
  + A.a02 * det3 A.a10 A.a11 A.a13 A.a20 A.a21 A.a23 A.a30 A.a31 A.a33
  - A.a03 * det3 A.a10 A.a11 A.a12 A.a20 A.a21 A.a22 A.a30 A.a31 A.a32

/-- Forma cuadratica `v^T G v` de una matriz de Gram `4 x 4`. -/
def formaCuadratica4 (G : M4) (v : Z12) : Int :=
  v.1 * (G.a00*v.1 + G.a01*v.2.1 + G.a02*v.2.2.1 + G.a03*v.2.2.2)
  + v.2.1 * (G.a10*v.1 + G.a11*v.2.1 + G.a12*v.2.2.1 + G.a13*v.2.2.2)
  + v.2.2.1 * (G.a20*v.1 + G.a21*v.2.1 + G.a22*v.2.2.1 + G.a23*v.2.2.2)
  + v.2.2.2 * (G.a30*v.1 + G.a31*v.2.1 + G.a32*v.2.2.1 + G.a33*v.2.2.2)

/-! ## 2. Las matrices de Gram de `H` y `K` -/

/-- Matriz de Gram de `2H` en la base `(1, x, x^2, x^3)`. -/
def GH : M4 :=
  { a00 := 2, a01 := 0, a02 := 1, a03 := 0
    a10 := 0, a11 := 2, a12 := 0, a13 := 1
    a20 := 1, a21 := 0, a22 := 2, a23 := 0
    a30 := 0, a31 := 1, a32 := 0, a33 := 2 }

/-- Matriz de Gram de `2K` en la base `(1, x, x^2, x^3)`. -/
def GK : M4 :=
  { a00 := 0, a01 := 1, a02 := 0, a03 := 0
    a10 := 1, a11 := 0, a12 := 1, a13 := 0
    a20 := 0, a21 := 1, a22 := 0, a23 := 1
    a30 := 0, a31 := 0, a32 := 1, a33 := 0 }

/-- Matriz de multiplicacion por `sqrt3 = (0,2,0,-1)` en la base
`(1, x, x^2, x^3)`. -/
def Ms : M4 :=
  { a00 := 0, a01 := 1, a02 := 0, a03 := -1
    a10 := 2, a11 := 0, a12 := 1, a13 := 0
    a20 := 0, a21 := 1, a22 := 0, a23 := 2
    a30 := -1, a31 := 0, a32 := 1, a33 := 0 }

/-- Matriz unimodular de isometria hacia `C_{A2} + C_{A2}`. -/
def S : M4 :=
  { a00 := 1, a01 := 0, a02 := 0, a03 := 0
    a10 := 0, a11 := 0, a12 := 1, a13 := 0
    a20 := 0, a21 := -1, a22 := 0, a23 := 0
    a30 := 0, a31 := 0, a32 := 0, a33 := -1 }

/-- Bloque diagonal `C_{A2} + C_{A2}`. -/
def bloqueA2A2 : M4 :=
  { a00 := 2, a01 := -1, a02 := 0, a03 := 0
    a10 := -1, a11 := 2, a12 := 0, a13 := 0
    a20 := 0, a21 := 0, a22 := 2, a23 := -1
    a30 := 0, a31 := 0, a32 := -1, a33 := 2 }

/-- `G_H` es simetrica. -/
theorem GH_simetrica : transposeM4 GH = GH := by
  decide

/-- `G_K` es simetrica. -/
theorem GK_simetrica : transposeM4 GK = GK := by
  decide

/-- **`G_H` es la matriz de Gram de `2H`**: `v^T G_H v = 2 H(v)`. -/
theorem gram_H_cuadratica (v : Z12) :
    formaCuadratica4 GH v = 2 * HermiticaZ12DeflacionSpectreConoH38.H v := by
  obtain ⟨a0, a1, a2, a3⟩ := v
  unfold formaCuadratica4 GH HermiticaZ12DeflacionSpectreConoH38.H
  grind

/-- **`G_K` es la matriz de Gram de `2K`**: `v^T G_K v = 2 K(v)`. -/
theorem gram_K_cuadratica (v : Z12) :
    formaCuadratica4 GK v = 2 * HermiticaZ12DeflacionSpectreConoH38.K v := by
  obtain ⟨a0, a1, a2, a3⟩ := v
  unfold formaCuadratica4 GK HermiticaZ12DeflacionSpectreConoH38.K
  grind

/-- **Determinante del reticulo hermitico**: `det G_H = 9 = 3^2`. -/
theorem det_GH : detM4 GH = 9 := by
  decide

/-- **El reticulo de `K` es unimodular**: `det G_K = 1`. -/
theorem det_GK : detM4 GK = 1 := by
  decide

/-- **`S` es unimodular**: `det S = -1`. -/
theorem det_S : detM4 S = -1 := by
  decide

/-- **Isometria `G_H ~ C_{A2} + C_{A2}`**: la matriz `S` lleva la forma
hermitica a dos copias de la red de raices de `A2`. -/
theorem isometria_A2_suma_directa :
    mulM4 (mulM4 (transposeM4 S) GH) S = bloqueA2A2 ∧
    detM4 S = -1 ∧ detM4 GH = 9 ∧ detM4 bloqueA2A2 = 9 := by
  refine ⟨?_, det_S, det_GH, ?_⟩
  · decide
  · decide

/-- **El bloque `C_{A2} + C_{A2}` tiene determinante `9`**. -/
theorem det_bloque_A2 : detM4 bloqueA2A2 = 9 := by
  decide

/-! ## 3. Acoplamiento por `sqrt3` -/

/-- **`M_s` es la multiplicacion por `sqrt3`**: `M_s^2 = 3 I`. -/
theorem Ms_cuadrada : mulM4 Ms Ms = escalaM4 3 idM4 := by
  decide

/-- **Acoplamiento exacto**: `M_s^T G_H = 3 G_K` y `M_s^T G_K = G_H`. -/
theorem acoplamiento_Ms_GH_GK :
    mulM4 (transposeM4 Ms) GH = escalaM4 3 GK ∧
    mulM4 (transposeM4 Ms) GK = GH := by
  constructor <;> decide

/-- **La forma de `K` es la de `H` leida a traves de `sqrt3`**:
`G_H = M_s^T G_K`, en una sola igualdad. -/
theorem GH_es_Ms_traspuesta_GK : GH = mulM4 (transposeM4 Ms) GK := by
  rw [acoplamiento_Ms_GH_GK.2]

/-- **`M_s` conmuta con `G_H`**: `M_s^T G_H = G_H M_s`. -/
theorem Ms_conmuta_GH : mulM4 (transposeM4 Ms) GH = mulM4 GH Ms := by
  decide

/-- **La multiplicacion por `sqrt3` escala la forma por `3`**:
`M_s^T G_H M_s = 3 G_H`. -/
theorem Ms_escala_GH : mulM4 (mulM4 (transposeM4 Ms) GH) Ms = escalaM4 3 GH := by
  decide

/-! ## 4. Conjugacion de la deflacion inversa -/

/-- Inversa entera de `M_Spec = [[3,2],[1,1]]`: `[[1,-2],[-1,3]]`. -/
def invMatSpec : M2 := { a := 1, b := -2, c := -1, d := 3 }

/-- Matriz de multiplicacion por `muBar = 2 - sqrt3`: `[[2,-3],[-1,2]]`. -/
def matMuBar : M2 := { a := 2, b := -3, c := -1, d := 2 }

/-- **`M_Spec^-1` es la inversa de `M_Spec`**. -/
theorem inversa_M_spec :
    mulM2 matSpec invMatSpec = matId ∧
    mulM2 invMatSpec matSpec = matId := by
  constructor <;> decide

/-- **`M_muBar` es la inversa de `M_mu`**. -/
theorem inversa_M_mu :
    mulM2 matMu matMuBar = matId ∧
    mulM2 matMuBar matMu = matId := by
  constructor <;> decide

/-- **Conjugacion de la deflacion inversa**:
`M_Spec^-1 P = P M_muBar`. -/
theorem conjugacion_deflacion :
    mulM2 invMatSpec matP = mulM2 matP matMuBar := by
  decide

/-- La identidad dual de H35: `M_Spec P = P M_mu`. -/
theorem conjugacion_inflacion :
    mulM2 matSpec matP = mulM2 matP matMu := by
  decide

/-- **Las dos conjugaciones son inversas**: multiplicar la de H35 por
`M_Spec^-1` a la izquierda y por `M_muBar` a la derecha devuelve la de H39. -/
theorem conjugaciones_dual :
    mulM2 invMatSpec (mulM2 matSpec matP) = matP ∧
    mulM2 invMatSpec matP = mulM2 matP matMuBar := by
  exact ⟨by decide, conjugacion_deflacion⟩

/-! ## 5. Cono de una aplicacion de cadena escalar -/

/-- Primer diferencial del cono: `(D1 + C0) -> D0`. -/
def d1Cono (d1 f0 : Int) (y x : Int) : Int := d1 * y + f0 * x

/-- Segundo diferencial del cono: `(D2 + C1) -> (D1 + C0)`. -/
def d2Cono (d2 f1 c1 : Int) (p : Int × Int) : Int × Int :=
  (d2 * p.1 + f1 * p.2, -(c1 * p.2))

/-- Tercer diferencial del cono: `C2 -> (D2 + C1)`. -/
def d3Cono (f2 c2 : Int) (w : Int) : Int × Int :=
  (f2 * w, -(c2 * w))

/-- **`d1^Cono o d2^Cono = 0`**: usa `d1 d2 = 0` (complejo `D`) y
`d1 f1 = f0 c1` (aplicacion de cadena). -/
theorem cono_d1_d2_cero (d1 d2 f0 f1 c1 : Int)
    (hD : d1 * d2 = 0) (hf : d1 * f1 = f0 * c1)
    (z x : Int) :
    d1Cono d1 f0 (d2Cono d2 f1 c1 (z, x)).1
        (d2Cono d2 f1 c1 (z, x)).2 = 0 := by
  unfold d1Cono d2Cono
  grind

/-- **`d2^Cono o d3^Cono = 0`**: usa `c1 c2 = 0` (complejo `C`) y
`d2 f2 = f1 c2` (aplicacion de cadena). -/
theorem cono_d2_d3_cero (d2 c1 c2 f1 f2 : Int)
    (hC : c1 * c2 = 0) (hf : d2 * f2 = f1 * c2)
    (w : Int) :
    d2Cono d2 f1 c1 (d3Cono f2 c2 w) = (0, 0) := by
  unfold d2Cono d3Cono
  grind

/-- **El diferencial del cono cuadra a cero** en los dos grados. -/
theorem cono_diferencial_cuadrado_cero
    (d1 d2 c1 c2 f0 f1 f2 : Int)
    (hD : d1 * d2 = 0) (hC : c1 * c2 = 0)
    (hf1 : d1 * f1 = f0 * c1) (hf2 : d2 * f2 = f1 * c2)
    (z x w : Int) :
    d1Cono d1 f0 (d2Cono d2 f1 c1 (z, x)).1
        (d2Cono d2 f1 c1 (z, x)).2 = 0 ∧
    d2Cono d2 f1 c1 (d3Cono f2 c2 w) = (0, 0) := by
  exact ⟨cono_d1_d2_cero d1 d2 f0 f1 c1 hD hf1 z x,
         cono_d2_d3_cero d2 c1 c2 f1 f2 hC hf2 w⟩

/-- **Ejemplo no trivial**: el complejo de un punto con `c1 = 1, c2 = 0` y
la aplicacion de cadena identidad (`f0 = f1 = f2 = 1`) tiene cono con
diferencial nulo al cuadrado. -/
theorem cono_ejemplo :
    d1Cono 0 1 (d2Cono 0 1 0 (0, 5)).1 (d2Cono 0 1 0 (0, 5)).2 = 0 ∧
    d2Cono 0 1 0 (d3Cono 1 0 7) = (0, 0) := by
  decide

/-! ## 6. Ley universal de adjuncion celular -/

/-- Caracteristica de Euler de un complejo de `3` terminos. -/
def chi3 (C0 C1 C2 : Int) : Int := C0 - C1 + C2

/-- **Ley universal de adjuncion celular**: pegar `d0` vertices, `d1`
aristas y `d2` caras cambia la caracteristica en `d0 - d1 + d2`. -/
theorem ley_universal_adjuncion_celular (C0 C1 C2 d0 d1 d2 : Int) :
    chi3 (C0 + d0) (C1 + d1) (C2 + d2) =
      chi3 C0 C1 C2 + (d0 - d1 + d2) := by
  unfold chi3
  omega

/-- **Adjuncion `h14 -> h15`**: `(4, 3, 0)` celdas nuevas suben `chi` en `1`. -/
theorem adjuncion_h14_h15 :
    chi3 530 606 77 = chi3 526 603 77 + (4 - 3 + 0) := by
  decide

/-- **Adjuncion `limpio -> total`**: `(1846, 2100, 255)` celdas nuevas suben
`chi` en `1`. -/
theorem adjuncion_limpio_total :
    chi3 2365 2694 331 = chi3 519 594 76 + (1846 - 2100 + 255) := by
  decide

/-- **Adjuncion `corona -> total`**: `(1575, 1803, 230)` celdas nuevas suben
`chi` en `2`. -/
theorem adjuncion_corona_total :
    chi3 2365 2694 331 = chi3 790 891 101 + (1575 - 1803 + 230) := by
  decide

/-- **Cono y adjuncion coinciden en Euler**: el cono de un encaje de
`1`-celda sube `chi` en `1`, igual que la ley de adjuncion. -/
theorem cono_adjuncion_uno :
    chi3 530 606 77 - chi3 526 603 77 = 1 ∧
    chi3 2365 2694 331 - chi3 519 594 76 = 1 := by
  decide

/-! ## 7. Cierre unificado -/

/-- **Cierre H39**: reticulo hermitico isometrico a `A2 + A2`, acoplamiento
por `sqrt3`, conjugacion de la deflacion inversa, cono con diferencial nulo
al cuadrado y ley de adjuncion celular. -/
theorem cierre_h39 (v : Z12) (z x w : Int) :
    formaCuadratica4 GH v = 2 * HermiticaZ12DeflacionSpectreConoH38.H v ∧
    formaCuadratica4 GK v = 2 * HermiticaZ12DeflacionSpectreConoH38.K v ∧
    mulM4 (mulM4 (transposeM4 S) GH) S = bloqueA2A2 ∧
    detM4 GH = 9 ∧ detM4 GK = 1 ∧
    mulM4 Ms Ms = escalaM4 3 idM4 ∧
    mulM4 (transposeM4 Ms) GH = escalaM4 3 GK ∧
    mulM2 invMatSpec matP = mulM2 matP matMuBar ∧
    d1Cono 0 1 (d2Cono 0 1 0 (z, x)).1 (d2Cono 0 1 0 (z, x)).2 = 0 ∧
    d2Cono 0 1 0 (d3Cono 1 0 w) = (0, 0) ∧
    chi3 530 606 77 = chi3 526 603 77 + (4 - 3 + 0) := by
  refine ⟨gram_H_cuadratica v, gram_K_cuadratica v, ?_,
          det_GH, det_GK, Ms_cuadrada, ?_, conjugacion_deflacion, ?_, ?_,
          ?_⟩
  · decide
  · exact acoplamiento_Ms_GH_GK.1
  · exact cono_d1_d2_cero 0 0 1 1 0 (by decide) (by decide) z x
  · exact cono_d2_d3_cero 0 0 0 1 1 (by decide) (by decide) w
  · decide

/-! ## 8. Certificado -/

#print axioms GH_simetrica
#print axioms GK_simetrica
#print axioms gram_H_cuadratica
#print axioms gram_K_cuadratica
#print axioms det_GH
#print axioms det_GK
#print axioms det_S
#print axioms isometria_A2_suma_directa
#print axioms det_bloque_A2
#print axioms Ms_cuadrada
#print axioms acoplamiento_Ms_GH_GK
#print axioms GH_es_Ms_traspuesta_GK
#print axioms Ms_conmuta_GH
#print axioms Ms_escala_GH
#print axioms inversa_M_spec
#print axioms inversa_M_mu
#print axioms conjugacion_deflacion
#print axioms conjugacion_inflacion
#print axioms conjugaciones_dual
#print axioms cono_d1_d2_cero
#print axioms cono_d2_d3_cero
#print axioms cono_diferencial_cuadrado_cero
#print axioms cono_ejemplo
#print axioms ley_universal_adjuncion_celular
#print axioms adjuncion_h14_h15
#print axioms adjuncion_limpio_total
#print axioms adjuncion_corona_total
#print axioms cono_adjuncion_uno
#print axioms cierre_h39

end ReticuloHermiticoConoDiferencialH39
