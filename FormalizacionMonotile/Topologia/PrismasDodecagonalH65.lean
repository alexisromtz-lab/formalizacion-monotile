/-
  H65: prismas `C_n [] K_2`, escalera de Pell `c_m` y el dodecagono.

  H64 cerro la cota `7/2`, el dominio fundamental de `mu = 2 + sqrt 3` y la
  obstruccion mod 3.  Este modulo cierra la aritmetica que comparten tres
  objetos que hasta ahora vivian separados:

  * **Prismas.**  El laplaciano reducido de `C_n [] K_2` tiene orden
    `tau(n) = n (a_n - 1)`, con `a_n = (parMu n).1`.  La matriz de
    transferencia `T = [[2,3],[1,2]]` de la escalera de Pell cumple
    `T^n = [[a_n, 3 b_n],[b_n, a_n]]`, `det T = 1`, `traza T = 4` y
    `T^2 = 4 T - 1`; sus dos valores propios son `mu` y `mu^-1`, los mismos
    de H64.  Aqui se demuestran las dos leyes de paridad que hacen `tau`
    computable en tiempo `O(log n)`: `tau(2m) = 12 m b_m^2` y
    `tau(2m+1) = (2m+1) c_m^2`, con la escalera
    `c_m = b_(m+1) + b_m = a_(m+1) - a_m`.

  * **Refutacion de la forma de Gemini.**  Se certifican, por aritmetica
    exacta y sin grupo abstracto, los dos contraejemplos: en `n = 15` el
    factor `c_7 = 13775` no es coprimo con `15`, y en `n = 6` la forma par
    propuesta no tiene el mismo `2`-rango que el grupo real.

  * **Dodecagono.**  El espectro del laplaciano de `C_12` es
    `0, 4, 3^2, 2^2, 1^2, (2 +- sqrt 3)^2`: el polinomio caracteristico
    entero se factoriza exactamente y el factor `x^2 - 4x + 1` (el de `mu`)
    aparece con multiplicidad 2.  La adyacencia anula
    `x (x^2-4) (x^2-1) (x^2-3)`.

  * **Escision de `-3`.**  `x^2 + 3 = 0` tiene solucion mod `p` exactamente
    para `p = 1 (mod 3)` y en la rama `p = 3`, y no para `p = 2 (mod 3)`.

  Todo el contenido algebraico de este modulo es decidible en el kernel: no
  hay `sorry`, ni `native_decide`, ni axiomas propios.  Las identidades que
  requieren el teorema del arbol o la forma normal de Smith viven en el
  certificado computacional `EVIDENCIA_PRISMAS_DODECAGONAL_H65.json`, que
  recalcula enteros exactos.
-/
import FormalizacionMonotile.Topologia.AsintoticaProfundidadYDominioFundamentalH64

set_option maxHeartbeats 1000000

namespace PrismasDodecagonalH65

open ProfundidadEfectivaPell3H61
open AnilloConductor2EisensteinYLogPellH62
open InflacionSpectreZ12EulerHodgeH35
open UnidadesPell3TorreConosMarkovH49
open AsintoticaProfundidadYDominioFundamentalH64

/-! ## 1. La matriz de transferencia del prisma

El prisma `C_n [] K_2` se lee columna a columna: cada paso de la escalera
aplica la misma matriz `T = [[2,3],[1,2]]`.  Tiene las propiedades de una
unidad de Pell: determinante `1`, traza `4` y ecuacion `T^2 = 4T - 1`, de
modo que sus valores propios son `mu` y `mu^-1`. -/

/-- Producto de matrices `2 x 2` guardadas por filas en una tupla de cuatro
componentes. -/
def mulM (A B : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let a := A.1
  let b := A.2.1
  let c := A.2.2.1
  let d := A.2.2.2
  let e := B.1
  let f := B.2.1
  let g := B.2.2.1
  let h := B.2.2.2
  (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)

/-- Multiplo escalar de una matriz `2 x 2`. -/
def escM (k : Int) (A : Int × Int × Int × Int) : Int × Int × Int × Int :=
  (k * A.1, k * A.2.1, k * A.2.2.1, k * A.2.2.2)

/-- Resta de matrices `2 x 2`. -/
def subM (A B : Int × Int × Int × Int) : Int × Int × Int × Int :=
  (A.1 - B.1, A.2.1 - B.2.1, A.2.2.1 - B.2.2.1, A.2.2.2 - B.2.2.2)

/-- Determinante de una matriz `2 x 2`. -/
def detM (A : Int × Int × Int × Int) : Int :=
  A.1 * A.2.2.2 - A.2.1 * A.2.2.1

/-- Traza de una matriz `2 x 2`. -/
def trazaM (A : Int × Int × Int × Int) : Int := A.1 + A.2.2.2

/-- La matriz de transferencia del prisma: `T = [[2,3],[1,2]]`, la
multiplicacion por `mu = 2 + sqrt 3`. -/
def TM : Int × Int × Int × Int := (2, 3, 1, 2)

/-- Potencias de `T`. -/
def potM : Nat → Int × Int × Int × Int
  | 0 => (1, 0, 0, 1)
  | n + 1 => mulM TM (potM n)

/-- **Formula cerrada.**  `T^n = [[a_n, 3 b_n],[b_n, a_n]]`: las dos
coordenadas de `mu^n` leen la matriz de transferencia. -/
theorem potM_eq (n : Nat) :
    potM n = ((parMu n).1, 3 * (parMu n).2, (parMu n).2, (parMu n).1) := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [potM, ih, parMu_succ]
      unfold mulM TM
      grind

/-- `det T = 1`. -/
theorem TM_det : detM TM = 1 := by decide

/-- `traza T = 4`. -/
theorem TM_traza : trazaM TM = 4 := by decide

/-- **Ecuacion de Pell de `T`:** `T^2 - 4T = -1`. -/
theorem TM_cayley : subM (mulM TM TM) (escM 4 TM) = (-1, 0, 0, -1) := by
  decide

/-- El determinante es multiplicativo. -/
theorem detM_mul (A B : Int × Int × Int × Int) :
    detM (mulM A B) = detM A * detM B := by
  unfold detM mulM
  grind

/-- **`T` es una unidad:** todas sus potencias tienen determinante `1`.  Por
tanto la escalera de Pell del prisma no pierde informacion al iterarse. -/
theorem potM_det (n : Nat) : detM (potM n) = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [potM, detM_mul, ih, TM_det]
      decide

/-- **Recurrencia de dos pasos del prisma:** `T^(n+2) = 4 T^(n+1) - T^n`,
la misma que cumple `parMu`. -/
theorem potM_dos_pasos (n : Nat) :
    potM (n + 2) = subM (escM 4 (potM (n + 1))) (potM n) := by
  rw [potM_eq (n + 2), potM_eq (n + 1), potM_eq n, parMu_dos_pasos n]
  unfold subM escM
  grind

/-- `mu = 2 + sqrt 3` anula `x^2 - 4x + 1`: la misma cuadratica que el
dodecagono del tramo 4. -/
theorem mu_raiz_cuadratica :
    (parMu 2).1 = 4 * (parMu 1).1 - 1 ∧ (parMu 2).2 = 4 * (parMu 1).2 := by
  decide

/-! ## 2. La escalera `c_m` y las leyes de paridad de `tau` -/

/-- La escalera `c_m = b_(m+1) + b_m`, la cantidad que gobierna el prisma
impar. -/
def escalera (m : Nat) : Int := (parMu (m + 1)).2 + (parMu m).2

/-- La escalera es tambien el salto de `a`: `c_m = a_(m+1) - a_m`. -/
theorem escalera_eq_salto (m : Nat) :
    escalera m = (parMu (m + 1)).1 - (parMu m).1 := by
  rw [escalera, parMu_succ]
  omega

/-- **Ley par.**  `a_(2m) - 1 = 6 b_m^2`: el prisma par tiene orden
`12 m b_m^2`. -/
theorem a_doble_menos_uno (m : Nat) :
    (parMu (2 * m)).1 - 1 = 6 * ((parMu m).2 * (parMu m).2) := by
  rw [parMu_doble]
  have h := normaPar_parMu m
  unfold normaPar at h
  grind

/-- **Ley impar.**  `a_(2m+1) - 1 = c_m^2`: el prisma impar tiene orden
`(2m+1) c_m^2`. -/
theorem a_impar_menos_uno (m : Nat) :
    (parMu (2 * m + 1)).1 - 1 = escalera m * escalera m := by
  unfold escalera
  have hmul := parMu_mulPar (2 * m) 1
  have h1 : parMu 1 = (2, 1) := rfl
  rw [h1] at hmul
  have ha : (parMu (2 * m + 1)).1 =
      2 * (parMu (2 * m)).1 + 3 * (parMu (2 * m)).2 := by
    have hf := congrArg Prod.fst hmul
    simp only [mulPar] at hf
    omega
  rw [ha, parMu_doble]
  have hsucc : (parMu (m + 1)).2 = (parMu m).1 + 2 * (parMu m).2 := by
    rw [parMu_succ]
  rw [hsucc]
  have h := normaPar_parMu m
  unfold normaPar at h
  grind

/-- La parte irracional se duplica: `b_(2m) = 2 a_m b_m`. -/
theorem b_doble (m : Nat) :
    (parMu (2 * m)).2 = 2 * (parMu m).1 * (parMu m).2 := by
  rw [parMu_doble]
  rw [Int.mul_assoc]

/-- **Orden del grupo critico del prisma:** `tau(n) = n (a_n - 1)`.  Es el
numero de arboles generadores de `C_n [] K_2`; el certificado comprueba que
coincide con el determinante del laplaciano reducido para `3 <= n <= 32`. -/
def ordenPrisma (n : Nat) : Int := (n : Int) * ((parMu n).1 - 1)

/-- **`tau` par en forma cerrada:** `tau(2m) = 12 m b_m^2`. -/
theorem ordenPrisma_par (m : Nat) :
    ordenPrisma (2 * m) = 12 * (m : Int) * ((parMu m).2 * (parMu m).2) := by
  unfold ordenPrisma
  rw [a_doble_menos_uno]
  push_cast
  grind

/-- **`tau` impar en forma cerrada:** `tau(2m+1) = (2m+1) c_m^2`. -/
theorem ordenPrisma_impar (m : Nat) :
    ordenPrisma (2 * m + 1) =
      (2 * (m : Int) + 1) * (escalera m * escalera m) := by
  unfold ordenPrisma
  rw [a_impar_menos_uno]
  push_cast
  grind

/-- El prisma triangular tiene `75` arboles. -/
theorem ordenPrisma_tres : ordenPrisma 3 = 75 := by decide

/-- El cubo (`n = 4`) tiene `384` arboles: `12 * 2 * 4^2`. -/
theorem ordenPrisma_cuatro : ordenPrisma 4 = 384 := by decide

/-- El prisma pentagonal tiene `1805 = 5 * 19^2` arboles: `5 c_2^2`. -/
theorem ordenPrisma_cinco : ordenPrisma 5 = 1805 := by decide

/-- `tau(2m) = 12 m b_m^2` en `m = 2`: `384 = 12 * 2 * 16`. -/
theorem ordenPrisma_par_dos :
    ordenPrisma (2 * 2) = 12 * 2 * ((parMu 2).2 * (parMu 2).2) := by decide

/-- `tau(2m+1) = (2m+1) c_m^2` en `m = 2`: `1805 = 5 * 361`. -/
theorem ordenPrisma_impar_dos :
    ordenPrisma (2 * 2 + 1) = 5 * (escalera 2 * escalera 2) := by decide

/-! ## 3. Refutacion de la forma propuesta por Gemini

La forma impar `Z/c_m + Z/(n c_m)` y la par `Z/m + Z/(2 b_m) + Z/(6 b_m)`
no son leyes generales.  Los dos fallos se certifican aqui con invariantes
que no necesitan teoria de grupos abstracta: divisibilidad de los factores y
rango de la torsion por un primo. -/

/-- `c_7 = 13775`. -/
theorem escalera_siete : escalera 7 = 13775 := by decide

/-- `c_7` no es coprimo con `15`: `5` divide a los dos.  La forma impar
propuesta daria `Z/13775 + Z/206625`; el grupo real tiene tres factores
`[5, 13775, 41325]`. -/
theorem quince_no_coprimo :
    (5 : Int) ∣ (15 : Int) ∧ (5 : Int) ∣ escalera 7 := by
  refine ⟨by decide, ?_⟩
  rw [escalera_siete]
  decide

/-- El orden del prisma `n = 15` es `15 c_7^2 = 2 846 259 375`. -/
theorem ordenPrisma_quince :
    ordenPrisma 15 = 15 * escalera 7 * escalera 7 := by decide

/-- Rango de la torsion por un primo: cuantos factores de una lista son
multiplos de `d`.  Es el invariante que distingue grupos abelianos finitos sin
construir el grupo. -/
def cuentaDivisores (d : Int) (xs : List Int) : Nat :=
  (xs.filter (fun x => decide (d ∣ x))).length

/-- **Contraejemplo impar `n = 15`.**  El grupo real `[5, 13775, 41325]` tiene
`5`-rango `3`; la forma propuesta `[13775, 206625]` tiene `5`-rango `2`.  No
son isomorfos. -/
theorem contraejemplo_quince :
    cuentaDivisores 5 [5, 13775, 41325] = 3 ∧
    cuentaDivisores 5 [13775, 15 * 13775 / 5] = 2 := by
  decide

/-- **Contraejemplo par `n = 6`.**  El grupo real `[3, 15, 180]` tiene
`2`-rango `1`; la forma propuesta `[3, 30, 90]` tiene `2`-rango `2`. -/
theorem contraejemplo_seis :
    cuentaDivisores 2 [3, 15, 180] = 1 ∧
    cuentaDivisores 2 [3, 2 * (parMu 3).2, 6 * (parMu 3).2] = 2 := by
  decide

/-- **Contraejemplo par `n = 10`.**  La forma propuesta ya falla como cadena
de divisibilidad: `5` no divide a `2 b_5 = 418`.  El grupo real es
`[209, 12540]`, con `209 = b_5`. -/
theorem contraejemplo_diez :
    ¬ ((5 : Int) ∣ 2 * (parMu 5).2) ∧
    ordenPrisma 10 = (parMu 5).2 * (12 * 5 * (parMu 5).2) := by
  refine ⟨by decide, ?_⟩
  decide

/-! ## 4. El dodecagono y el factor `x^2 - 4x + 1` -/

/-- Suma de polinomios con coeficientes en grado creciente. -/
def padd : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: padd xs ys

/-- Desplazamiento `p |-> x p`. -/
def pshift (a : List Int) : List Int := 0 :: a

/-- Producto de polinomios con coeficientes en grado creciente. -/
def pmul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, b => padd (b.map (fun y => x * y)) (pshift (pmul xs b))

/-- Polinomio caracteristico de `L(C_12)`, calculado por Newton. -/
def coefC12 : List Int :=
  [0, -144, 1716, -8008, 19305, -27456, 24752,
    -14688, 5814, -1520, 252, -24, 1]

/-- Cociente de `coefC12` por `(x^2 - 4x + 1)^2`. -/
def qC12 : List Int :=
  [0, -144, 564, -904, 769, -376, 106, -16, 1]

/-- `x^2 - 4x + 1`, el polinomio minimo de `mu = 2 + sqrt 3`. -/
def factorMu : List Int := [1, -4, 1]

/-- **Factorizacion espectral del dodecagono.**
`x (x-4) (x-3)^2 (x-2)^2 (x-1)^2 (x^2-4x+1)^2` es exactamente el
polinomio caracteristico de `L(C_12)`: los valores propios son
`2 - 2 cos(30 k)` para `k = 0..11` y los dos pares `2 +- sqrt 3` aparecen
dos veces cada uno. -/
theorem espectro_dodecagono :
    pmul [0, 1]
        (pmul [-4, 1]
          (pmul (pmul [-3, 1] [-3, 1])
            (pmul (pmul [-2, 1] [-2, 1])
              (pmul (pmul [-1, 1] [-1, 1])
                (pmul factorMu factorMu))))) = coefC12 := by
  decide

/-- **`mu` divide al dodecagono con multiplicidad 2:** el cociente exacto de
`coefC12` por `(x^2-4x+1)^2` es `qC12`. -/
theorem dodecagono_factor :
    pmul factorMu (pmul factorMu qC12) = coefC12 := by
  decide

/-- El cociente es lo que queda tras quitar el factor de `mu`:
`x (x-4) (x-3)^2 (x-2)^2 (x-1)^2`. -/
theorem dodecagono_cociente :
    pmul [0, 1]
        (pmul [-4, 1]
          (pmul (pmul [-3, 1] [-3, 1])
            (pmul (pmul [-2, 1] [-2, 1])
              (pmul [-1, 1] [-1, 1])))) = qC12 := by
  decide

/-- La adyacencia del dodecagono anula `x (x^2-4) (x^2-1) (x^2-3)`, es decir
`x^7 - 8x^5 + 19x^3 - 12x`. -/
theorem adyacencia_minimal :
    pmul [0, 1]
        (pmul [-4, 0, 1]
          (pmul [-1, 0, 1] [-3, 0, 1])) =
      [0, -12, 0, 19, 0, -8, 0, 1] := by
  decide

/-- Cambio de signo de todos los coeficientes. -/
def pneg (a : List Int) : List Int := a.map (fun x => -x)

/-- Composicion de polinomios: `pcomp p q = p(q(x))`. -/
def pcomp : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, q => padd [x] (pmul q (pcomp xs q))

/-- Minimo de la adyacencia de `C_12`: `x^7 - 8x^5 + 19x^3 - 12x`. -/
def adjMinC12 : List Int := [0, -12, 0, 19, 0, -8, 0, 1]

/-- Minimo del laplaciano de `C_12`:
`x (x-1)(x-2)(x-3)(x-4)(x^2-4x+1)`. -/
def lapMinC12 : List Int :=
  pmul [0, 1]
    (pmul [-4, 1]
      (pmul [-3, 1] (pmul [-2, 1] (pmul [-1, 1] factorMu))))

/-- Quita los coeficientes lideres nulos. -/
def pstrip (a : List Int) : List Int :=
  (a.reverse.dropWhile (fun x => x == 0)).reverse

/-- **El minimo del laplaciano es el de la adyacencia con `x = 2 - y`.**
Componer `x^7 - 8x^5 + 19x^3 - 12x` con `x = 2 - y` da, salvo signo, el
minimo del laplaciano.  El factor `y^2-4y+1` aparece porque `2 - mu` es
`mu^-1`, la otra raiz de la misma cuadratica. -/
theorem sustitucion_adyacencia :
    pstrip (pcomp adjMinC12 [2, -1]) = pneg lapMinC12 := by
  decide

/-- **El minimo divide al caracteristico con multiplicidad 2 en `mu`:**
`coefC12 = lapMin * (x-1)(x-2)(x-3)(x^2-4x+1)`. -/
theorem caracteristico_por_minimo :
    pmul lapMinC12
        (pmul [-3, 1] (pmul [-2, 1] (pmul [-1, 1] factorMu))) = coefC12 := by
  decide

/-! ## 5. Escision de `-3` modulo primos -/

/-- `x^2 + 3 = 0 (mod p)` tiene solucion. -/
def tieneRaiz (a p : Int) : Bool :=
  (List.range p.toNat).any (fun x => (((x : Int) * (x : Int) - a) % p) == 0)

/-- **Ley de escision de `-3` en primos pequenos.**  `-3` es residuo mod `p`
si y solo si `p = 1 (mod 3)`; en la rama `p = 3` hay una raiz y en
`p = 2 (mod 3)` ninguna.  Es la parte que H64 no cubria: alli solo se probo
que `-3` nunca es un cuadrado perfecto entero, que es la obstruccion mod 3
inerte. -/
theorem escision_pequenos :
    tieneRaiz (-3) 3 = true ∧ tieneRaiz (-3) 5 = false ∧
    tieneRaiz (-3) 7 = true ∧ tieneRaiz (-3) 11 = false ∧
    tieneRaiz (-3) 13 = true ∧ tieneRaiz (-3) 17 = false ∧
    tieneRaiz (-3) 19 = true ∧ tieneRaiz (-3) 23 = false ∧
    tieneRaiz (-3) 29 = false ∧ tieneRaiz (-3) 31 = true := by
  decide

/-- La ley de escision escrita como equivalencia sobre una ventana de primos:
`p mod 3 = 1` si y solo si `-3` es residuo. -/
theorem escision_clase_uno :
    ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].filter
        (fun p => tieneRaiz (-3) p)) = [3, 7, 13, 19, 31, 37, 43] := by
  decide

/-- Los primos `2 (mod 3)` de la misma ventana, que no escinden. -/
theorem inertes_clase_dos :
    ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].filter
        (fun p => !(tieneRaiz (-3) p))) = [5, 11, 17, 23, 29, 41] := by
  decide

end PrismasDodecagonalH65
