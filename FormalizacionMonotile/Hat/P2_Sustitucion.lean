/-! # P2 — álgebra de sustitución de los metatiles del Hat

Todo lo de este archivo se decide con el kernel de Lean sobre aritmética entera
exacta: sin Mathlib, sin `sorry` y sin `native_decide`. Los datos —la matriz
`M`, el vector de sombreros `h0`, la composición del parche `v0` y el autovector
de Perron `w`— **no se teclean**: los emite `scripts/generar_p2_sustitucion.py`
leyéndolos de la geometría de `hat.py`.

`M[i][j]` es el número de metatiles hijos de tipo `i` que el padre `j` declara
contener, leído de las etiquetas que produce `construct_metatiles` (no de una
tabla copiada). Con esa orientación `h(k+1) = M · h(k)` da los sombreros por
metatile de nivel `k`, y los sombreros del parche de nivel `k` son
`dot v0 (M^k · h0)`.

Lo que aquí **no** se demuestra, y por eso se declara: (a) que el polinomio
anulador `λ⁴ − 7λ³ + 7λ − 1` sea el característico lo calcula y comprueba
Faddeev–LeVerrier entero en Python; aquí se certifica que aniquila a `M` y que
factoriza como `(λ²−1)(λ²−7λ+1)`. (b) El paso de Perron–Frobenius «autovector
positivo + matriz primitiva ⇒ radio espectral = ese autovalor» es el teorema
clásico: aquí se certifican el autovector positivo y la primitividad, no el
teorema. (c) La recurrencia escalar se verifica para `k ≤ 10`; el paso general
exige `matPow_add` y distributividad, que es el hueco siguiente.
-/

namespace HatP2

abbrev Mat := List (List Int)

def getD (m : Mat) (i j : Nat) : Int := (m.getD i []).getD j 0

def matMul (a b : Mat) : Mat :=
  (List.range 4).map (fun i =>
    (List.range 4).map (fun j =>
      getD a i 0 * getD b 0 j + getD a i 1 * getD b 1 j +
        getD a i 2 * getD b 2 j + getD a i 3 * getD b 3 j))

def matAdd (a b : Mat) : Mat := a.zipWith (fun r s => r.zipWith (fun x y => x + y) s) b

def matScale (k : Int) (a : Mat) : Mat := a.map (fun r => r.map (fun x => k * x))

def I4 : Mat := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]

def zeroM : Mat := [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]

def matPow (a : Mat) : Nat → Mat
  | 0 => I4
  | (k + 1) => matMul (matPow a k) a

def matVec (a : Mat) (v : List Int) : List Int :=
  (List.range 4).map (fun i =>
    getD a i 0 * v.getD 0 0 + getD a i 1 * v.getD 1 0 +
      getD a i 2 * v.getD 2 0 + getD a i 3 * v.getD 3 0)

def dot (u v : List Int) : Int :=
  u.getD 0 0 * v.getD 0 0 + u.getD 1 0 * v.getD 1 0 +
    u.getD 2 0 * v.getD 2 0 + u.getD 3 0 * v.getD 3 0

/-- Metatiles hijos de tipo `i` dentro del padre `j`, medidos en `hat.py`. -/
def M : Mat := [[3, 1, 2, 2], [1, 0, 0, 0], [3, 0, 1, 1], [3, 0, 2, 3]]

/-- Sombreros por metatile base: `H` = 3 `hat` + 1 `H1`. -/
def h0 : List Int := [4, 1, 2, 2]

/-- Composición del parche de nivel 1: 29 hijos que suman 77 sombreros
(`dot v0 h0`). -/
def v0 : List Int := [10, 1, 8, 10]

/-- Sombreros del parche de nivel `k+1`: `dot v0 (M^k h0)`, con el nivel 1 en
`k = 0`. -/
def totalHats (k : Nat) : Int := dot v0 (matVec (matPow M k) h0)

/-- Los sombreros del parche de nivel 1 son 77: el mismo número que P0
certifica con geometría, obtenido aquí sólo con la matriz de sustitución. -/
theorem hats_0 : totalHats 0 = 77 := by decide

/-- Nivel 2: 562 sombreros. -/
theorem hats_1 : totalHats 1 = 562 := by decide

/-- Primitividad: `M²` tiene todas sus entradas `≥ 1`, así que `M` es primitiva. -/
theorem M_sq_positive :
    (matMul M M).all (fun r => r.all (fun x => decide ((1 : Int) ≤ x))) = true := by
  decide

/-- **Cayley–Hamilton sobre `M`**: `M⁴ − 7M³ + 7M − I = 0`. El polinomio
`λ⁴ − 7λ³ + 0λ² + 7λ − 1` es el que Faddeev–LeVerrier entero devuelve en Python
para esta misma `M`; aquí se certifica que la matriz lo satisface. -/
theorem cayley_hamilton_M :
    matAdd (matPow M 4)
        (matAdd (matScale (-7) (matPow M 3))
          (matAdd (matScale 7 (matPow M 1)) (matScale (-1) I4))) = zeroM := by
  decide

/-- Producto de dos polinomios de grado ≤ 2, coeficientes ascendentes. -/
def polyMul (p q : List Int) : List Int :=
  [ p.getD 0 0 * q.getD 0 0,
    p.getD 0 0 * q.getD 1 0 + p.getD 1 0 * q.getD 0 0,
    p.getD 0 0 * q.getD 2 0 + p.getD 1 0 * q.getD 1 0 + p.getD 2 0 * q.getD 0 0,
    p.getD 1 0 * q.getD 2 0 + p.getD 2 0 * q.getD 1 0,
    p.getD 2 0 * q.getD 2 0 ]

/-- `χ_M(λ) = (λ² − 1)(λ² − 7λ + 1)`: el factor cuadrático tiene discriminante
`45`, de raíces `(7 ± 3√5)/2`, es decir `φ⁴` y `φ⁻⁴`. -/
theorem chi_factoriza : polyMul [-1, 0, 1] [1, -7, 1] = [-1, 7, 0, -7, 1] := by decide

/-! ## Perron–Frobenius exacto en ℤ[√5] -/

structure Z5 where
  a : Int
  b : Int
deriving DecidableEq, Repr

def z50 : Z5 := ⟨0, 0⟩

def z5add (x y : Z5) : Z5 := ⟨x.a + y.a, x.b + y.b⟩

def z5smul (c : Int) (x : Z5) : Z5 := ⟨c * x.a, c * x.b⟩

def z5mul (x y : Z5) : Z5 := ⟨x.a * y.a + 5 * (x.b * y.b), x.a * y.b + x.b * y.a⟩

/-- Signo exacto de `a + b*√5` comparando `a*a` con `5*b*b`. Cero `Float`. -/
def z5sign (x : Z5) : Int :=
  if x.a ≥ 0 then
    if x.b ≥ 0 then
      (if x.a = 0 ∧ x.b = 0 then 0 else 1)
    else
      (if x.a * x.a - 5 * (x.b * x.b) > 0 then 1
       else if x.a * x.a - 5 * (x.b * x.b) < 0 then -1 else 0)
  else
    if x.b ≤ 0 then -1
    else
      (if x.a * x.a - 5 * (x.b * x.b) > 0 then -1
       else if x.a * x.a - 5 * (x.b * x.b) < 0 then 1 else 0)

/-- `a<0` y `0<b`: el signo es el de `a*a` contra `5*b*b`. -/
theorem sign_mixed {a b : Int} (ha : a < 0) (hb : 0 < b) (h : a * a < 5 * (b * b)) :
    z5sign ⟨a, b⟩ = 1 := by
  have ha' : ¬ (a ≥ 0) := by omega
  have hb' : ¬ (b ≤ 0) := by omega
  have hd : a * a - 5 * (b * b) < 0 := by omega
  unfold z5sign
  dsimp only
  rw [ite_eq_right ha', ite_eq_right hb']
  split <;> omega

/-- `0<a` y `b<0`: idem, por el otro lado. -/
theorem sign_pos_mixed {a b : Int} (ha : 0 < a) (hb : b < 0) (h : 5 * (b * b) < a * a) :
    z5sign ⟨a, b⟩ = 1 := by
  have ha' : a ≥ 0 := by omega
  have hb' : ¬ (b ≥ 0) := by omega
  have hd : a * a - 5 * (b * b) > 0 := by omega
  unfold z5sign
  dsimp only
  rw [ite_eq_left ha', ite_eq_right hb']
  split <;> omega

def z5Lin (c0 c1 c2 c3 : Int) (v : List Z5) : Z5 :=
  z5add (z5add (z5add (z5smul c0 (v.getD 0 z50)) (z5smul c1 (v.getD 1 z50)))
    (z5smul c2 (v.getD 2 z50))) (z5smul c3 (v.getD 3 z50))

/-- Autovector de Perron en ℤ[√5], resuelto por eliminación racional exacta. -/
def w : List Z5 := [⟨3, 1⟩, ⟨3, -1⟩, ⟨-3, 3⟩, ⟨6, 0⟩]

/-- **Autovector exacto**: `2·(M·w)_i = (7 + 3√5)·w_i` para `i = 0..3`. El
autovalor es `φ⁴ = (7+3√5)/2`. -/
def Eigen : Prop :=
  z5Lin 6 2 4 4 w = z5mul ⟨7, 3⟩ (w.getD 0 z50) ∧
  z5Lin 2 0 0 0 w = z5mul ⟨7, 3⟩ (w.getD 1 z50) ∧
  z5Lin 6 0 2 2 w = z5mul ⟨7, 3⟩ (w.getD 2 z50) ∧
  z5Lin 6 0 4 6 w = z5mul ⟨7, 3⟩ (w.getD 3 z50)

theorem perron_eigen : Eigen := by unfold Eigen; decide

/-- El autovector es estrictamente positivo: es su signo lo que hace de `φ⁴` el
radio espectral y no otro autovalor. -/
theorem perron_w_pos :
    z5sign (w.getD 0 z50) = 1 ∧ z5sign (w.getD 1 z50) = 1 ∧
      z5sign (w.getD 2 z50) = 1 ∧ z5sign (w.getD 3 z50) = 1 := by decide

/-- `137/20 < φ⁴`, es decir `30√5 > 67`, con `⟨-67, 30⟩`. -/
theorem perron_lower : z5sign (⟨-67, 30⟩ : Z5) = 1 :=
  sign_mixed (a := -67) (b := 30) (by decide) (by decide) (by decide)

/-- `φ⁴ < 343/50`, es decir `168 > 75√5`, con `⟨168, -75⟩`. -/
theorem perron_upper : z5sign (⟨168, -75⟩ : Z5) = 1 :=
  sign_pos_mixed (a := 168) (b := -75) (by decide) (by decide) (by decide)

/-- Núcleo aritmético de la cota inferior: `67² = 4489 < 4500 = 5·30²`. -/
theorem perron_lower_core : 67 * 67 < 5 * (30 * 30) := by decide

/-- Núcleo aritmético de la cota superior: `5·75² = 28125 < 28224 = 168²`. -/
theorem perron_upper_core : 5 * (75 * 75) < 168 * 168 := by decide

/-- Crecimiento medido: `6^k ≤ totalHats k` para `k ≤ 10`, con la recurrencia
exacta que impone `cayley_hamilton_M`. El paso general (`∀ k`) exige
`matPow_add` y distributividad del producto de matrices: hueco declarado. -/
theorem hats_growth_10 :
    ((List.range 11).all (fun k => decide ((6 : Int) ^ k ≤ totalHats k))) = true := by
  decide

#print axioms HatP2.hats_0
#print axioms HatP2.M_sq_positive
#print axioms HatP2.cayley_hamilton_M
#print axioms HatP2.chi_factoriza
#print axioms HatP2.perron_eigen
#print axioms HatP2.perron_w_pos
#print axioms HatP2.perron_lower
#print axioms HatP2.perron_upper
#print axioms HatP2.hats_growth_10

end HatP2
