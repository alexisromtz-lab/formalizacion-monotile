/-! # Separación exacta en ℤ² — kernel geométrico autónomo

Este módulo es el núcleo geométrico que el parche del Hat usaba sin nombrarlo. No
importa **nada** de `Hat/`, ni P0, ni los 77 sombreros, ni `pairOK`: solo el núcleo
de Lean 4 (`Int`, `List`, `Bool`, `omega`). Cualquier retículo exacto que se pueda
codificar en ℤ² —el Hat en ℤ[√3], el Spectre en ℤ[ζ₁₂], un nesting CAD— puede
citarlo sin arrastrar las 14 000 líneas del parche.

Lo que certifica:

* `properCross_false_of_boxDisj` — cajas de arista disjuntas ⇒ no hay cruce propio.
  Es la poda fina que `pairOK` necesita dentro del producto 13 × 13.
* `not_exists_onSeg_of_boxDisj` — cajas estrictamente disjuntas ⇒ los segmentos
  **cerrados** no comparten ningún punto. Cubre extremos, uniones en T y
  colinealidad, que `properCross` no mira, y se prueba con cuatro casos de `omega`.
* `onSeg` — pertenencia al segmento cerrado sin divisiones: colinealidad más caja.
  Es válida también con `a = b`.

La prueba es algebraica y exacta sobre `Int`: una separación de proyecciones impide
que los dos productos de determinantes tengan a la vez signo negativo. No usa
Mathlib, ni `nlinarith`, ni `sorry`, ni `native_decide`.

## Nombres

Las definiciones viven en `namespace HatP1` por compatibilidad histórica: el
`P1_Kernel` generado y `P1_Reescala` las citan con ese prefijo y no cambian. Al
final del archivo, `namespace SeparacionZ2` ofrece la misma pieza con nombres
neutros (`SeparacionZ2.Pt`, `SeparacionZ2.onSeg`, …) para consumidores externos.
La fachada son alias, no copias: `Pt`, `Box` y `bbox` se definen **una sola vez**.
-/

namespace HatP1

/-- Punto entero del plano. -/
structure Pt where
  x : Int
  y : Int
deriving DecidableEq, Repr

/-- Constructor abreviado de puntos. -/
def P (x y : Int) : Pt := ⟨x, y⟩

/-- Determinante de los tres puntos: positivo si `o, a, b` giran a la izquierda. -/
def cross (o a b : Pt) : Int :=
  (a.x - o.x) * (b.y - o.y) - (a.y - o.y) * (b.x - o.x)

/-- Producto escalar entero. -/
def dot (p q : Pt) : Int := p.x * q.x + p.y * q.y

/-- Dos segmentos **no degenerados** son colineales, apuntan en el mismo sentido y
se solapan en un tramo de longitud positiva. Es la cláusula que `properCross` no
mira: dos aristas pueden compartir un tramo con los interiores del mismo lado sin
que ninguna cruce propiamente a la otra. Se decide sin divisiones: se proyectan
los extremos sobre el vector `b - a` y se comparan los productos escalares
enteros, que son la parametrización multiplicada por `dot (b-a) (b-a) > 0`. -/
def colSameDirOverlap (a b c d : Pt) : Bool :=
  let ex := b.x - a.x
  let ey := b.y - a.y
  let fx := d.x - c.x
  let fy := d.y - c.y
  (ex != 0 || ey != 0) &&
  (fx != 0 || fy != 0) &&
  cross a b c == 0 &&
  cross a b d == 0 &&
  decide (0 < ex * fx + ey * fy) &&
  decide (max (dot (P (c.x - a.x) (c.y - a.y)) (P ex ey)) 0
          < min (dot (P (d.x - a.x) (d.y - a.y)) (P ex ey))
                (dot (P ex ey) (P ex ey)))

/-- Como `colSameDirOverlap`, pero con la **orientación declarada** de cada
polígono (`oa`, `ob` ∈ `{-1, 1}`, el signo de su área doblada): el producto
escalar se multiplica por `oa * ob`, de modo que dos polígonos de orientación
opuesta se comparan ya normalizados al mismo sentido. Los guiones crudos de un
polígono horario van al revés; sin este factor, dos fichas adyacentes de
orientación contraria se leerían como solape. -/
def colSameSideOverlap (oa ob : Int) (a b c d : Pt) : Bool :=
  let ex := b.x - a.x
  let ey := b.y - a.y
  let fx := d.x - c.x
  let fy := d.y - c.y
  (ex != 0 || ey != 0) &&
  (fx != 0 || fy != 0) &&
  cross a b c == 0 &&
  cross a b d == 0 &&
  decide (0 < oa * ob * (ex * fx + ey * fy)) &&
  decide (max (dot (P (c.x - a.x) (c.y - a.y)) (P ex ey)) 0
          < min (dot (P (d.x - a.x) (d.y - a.y)) (P ex ey))
                (dot (P ex ey) (P ex ey)))

/-- Cruce propio (transversal estricto) de los segmentos `[a,b]` y `[c,d]`: los
cuatro determinantes tienen signos opuestos por pares. -/
def properCross (a b c d : Pt) : Bool :=
  let s1 := (cross a b c).sign
  let s2 := (cross a b d).sign
  let s3 := (cross c d a).sign
  let s4 := (cross c d b).sign
  s1 * s2 < 0 && s3 * s4 < 0

/-- Caja envolvente alineada con los ejes. -/
structure Box where
  x0 : Int
  x1 : Int
  y0 : Int
  y1 : Int

/-- Caja envolvente de una lista de puntos. Lista vacía ⇒ caja degenerada en el
origen; el resto se pliega desde el primer punto. -/
def bbox (l : List Pt) : Box :=
  match l with
  | [] => ⟨0, 0, 0, 0⟩
  | p :: rest =>
    rest.foldl
      (fun (b : Box) q =>
        { x0 := if q.x < b.x0 then q.x else b.x0
          x1 := if b.x1 < q.x then q.x else b.x1
          y0 := if q.y < b.y0 then q.y else b.y0
          y1 := if b.y1 < q.y then q.y else b.y1 })
      { x0 := p.x, x1 := p.x, y0 := p.y, y1 := p.y }

/-- Dos cajas son disjuntas si sus intervalos no se solapan en `x` ni en `y`.
Desigualdad **estricta**: tocarse no cuenta como disjunción. Es la misma forma
que la condición del `if` de `pairOK`, para que reescribir sea directo. -/
def boxDisj (A B : Box) : Bool :=
  A.x1 < B.x0 || B.x1 < A.x0 || A.y1 < B.y0 || B.y1 < A.y0

/-! ### Poda por caja de arista

La prueba es algebraica y exacta sobre `Int`: una separación de proyecciones
impide que los dos productos de determinantes tengan a la vez signo negativo.
No usa Mathlib, ni `nlinarith`, ni `sorry`, ni `native_decide`. -/

set_option maxHeartbeats 1600000

/-- La caja envolvente de una lista de dos puntos, escrita como cuatro `if`
para poder separarlos con `split`. -/
theorem bbox2_eq (a b : Pt) : bbox [a,b] =
    ⟨if b.x < a.x then b.x else a.x,
     if a.x < b.x then b.x else a.x,
     if b.y < a.y then b.y else a.y,
     if a.y < b.y then b.y else a.y⟩ := by
  simp only [bbox, List.foldl_cons, List.foldl_nil]

theorem bbox2_x1_ge (a b : Pt) : a.x ≤ (bbox [a,b]).x1 := by
  rw [bbox2_eq]; dsimp only; split <;> omega
theorem bbox2_x1_ge_r (a b : Pt) : b.x ≤ (bbox [a,b]).x1 := by
  rw [bbox2_eq]; dsimp only; split <;> omega
theorem bbox2_x0_le (a b : Pt) : (bbox [a,b]).x0 ≤ a.x := by
  rw [bbox2_eq]; dsimp only; split <;> omega
theorem bbox2_x0_le_r (a b : Pt) : (bbox [a,b]).x0 ≤ b.x := by
  rw [bbox2_eq]; dsimp only; split <;> omega
theorem bbox2_y1_ge (a b : Pt) : a.y ≤ (bbox [a,b]).y1 := by
  rw [bbox2_eq]; dsimp only; split <;> omega
theorem bbox2_y1_ge_r (a b : Pt) : b.y ≤ (bbox [a,b]).y1 := by
  rw [bbox2_eq]; dsimp only; split <;> omega
theorem bbox2_y0_le (a b : Pt) : (bbox [a,b]).y0 ≤ a.y := by
  rw [bbox2_eq]; dsimp only; split <;> omega
theorem bbox2_y0_le_r (a b : Pt) : (bbox [a,b]).y0 ≤ b.y := by
  rw [bbox2_eq]; dsimp only; split <;> omega

/-! ### Separación de conjuntos cerrados

`properCross` es un predicado *booleano*: dice si hay un cruce transversal estricto.
La poda necesita algo más fuerte y más barato de enunciar: que los dos segmentos
**cerrados** no compartan ni un punto. Con `boxDisj` estricto (`<`, no `≤`) eso es
cierto para *cualquier* noción de intersección —cruce, contacto en extremo, unión
en T, colinealidad— y se prueba con `omega`, sin las identidades bilineales de la
sección anterior.

La definición de pertenencia evita divisiones: un punto entero `p` está en `[a,b]`
si es colineal con los extremos y cae en la caja de los dos. Para segmentos no
degenerados eso equivale a `p = a + t·(b-a)` con `0 ≤ t ≤ 1`; si `a = b`, la caja
es un punto y la equivalencia sigue valiendo. -/

/-- Pertenencia al segmento cerrado `[a,b]`, sin divisiones: colinealidad más caja. -/
def onSeg (a b p : Pt) : Prop :=
  cross a b p = 0 ∧
    (bbox [a,b]).x0 ≤ p.x ∧ p.x ≤ (bbox [a,b]).x1 ∧
    (bbox [a,b]).y0 ≤ p.y ∧ p.y ≤ (bbox [a,b]).y1

/-- La definición no es vacua: cada extremo pertenece a su segmento. -/
theorem onSeg_left (a b : Pt) : onSeg a b a := by
  refine ⟨?_, bbox2_x0_le a b, bbox2_x1_ge a b, bbox2_y0_le a b, bbox2_y1_ge a b⟩
  unfold cross
  simp only [Int.sub_self, Int.mul_zero]

theorem onSeg_right (a b : Pt) : onSeg a b b := by
  refine ⟨?_, bbox2_x0_le_r a b, bbox2_x1_ge_r a b, bbox2_y0_le_r a b, bbox2_y1_ge_r a b⟩
  unfold cross
  rw [Int.mul_comm (b.x - a.x) (b.y - a.y)]
  simp only [Int.sub_self]

/-- **Separación cerrada**: si las cajas de `[a,b]` y `[c,d]` son disjuntas, los dos
segmentos cerrados no tienen ningún punto en común. Cubre el contacto degenerado
(extremos, T, colinealidad) que `properCross` no mira, y por tanto certifica que la
poda por caja no puede esconder una intersección de ningún tipo. -/
theorem not_exists_onSeg_of_boxDisj {a b c d : Pt}
    (h : boxDisj (bbox [a,b]) (bbox [c,d]) = true) :
    ¬ ∃ p : Pt, onSeg a b p ∧ onSeg c d p := by
  rintro ⟨p, ⟨_, hx0, hx1, hy0, hy1⟩, ⟨_, kx0, kx1, ky0, ky1⟩⟩
  unfold boxDisj at h
  simp only [Bool.or_eq_true, decide_eq_true_iff] at h
  rcases h with ((h1 | h2) | h3) | h4 <;> omega

/-- Invertir los dos extremos de un segmento niega su `cross`. -/
theorem cross_swap (a b c : Pt) : cross b a c = - cross a b c := by
  unfold cross
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_comm]
  omega

/-- `properCross` no distingue el orden de los extremos del primer segmento. -/
theorem properCross_swap_ab (a b c d : Pt) : properCross a b c d = properCross b a c d := by
  unfold properCross
  dsimp only
  rw [cross_swap (a := a) (b := b) (c := c), cross_swap (a := a) (b := b) (c := d)]
  simp only [Int.sign_neg, Int.neg_mul_neg, Int.mul_comm]

/-- `properCross` no distingue el orden de los extremos del segundo segmento. -/
theorem properCross_swap_cd (a b c d : Pt) : properCross a b c d = properCross a b d c := by
  unfold properCross
  dsimp only
  rw [cross_swap (a := c) (b := d) (c := a), cross_swap (a := c) (b := d) (c := b)]
  simp only [Int.sign_neg, Int.neg_mul_neg, Int.mul_comm]

/-- `properCross` es simétrico al intercambiar los dos segmentos. -/
theorem properCross_swap_segments (a b c d : Pt) :
    properCross a b c d = properCross c d a b := by
  unfold properCross
  dsimp only
  rw [Bool.and_comm]

/-! Identidades bilineales exactas que relacionan los cuatro determinantes.
Son polinomios de grado tres; se expanden con `omega` sobre monomios. -/

theorem cross_bilinear_id (a b c d : Pt) :
    cross a b c * (d.x - c.x) + cross c d a * (b.x - a.x)
      = (cross a b d - cross a b c) * (c.x - a.x) := by
  unfold cross
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add, Int.neg_neg,
    Int.mul_comm, Int.mul_left_comm]
  omega

theorem cross_bilinear_id_y (a b c d : Pt) :
    cross a b c * (d.y - c.y) + cross c d a * (b.y - a.y)
      = (cross a b d - cross a b c) * (c.y - a.y) := by
  unfold cross
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add, Int.neg_neg,
    Int.mul_comm, Int.mul_left_comm]
  omega

theorem cross_cd_b_eq (a b c d : Pt) :
    cross c d b = cross c d a - (cross a b d - cross a b c) := by
  unfold cross
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_comm]
  omega

/-- Un producto negativo tiene sus dos factores de signo opuesto. -/
theorem mul_neg_cases {x y : Int} (h : x * y < 0) :
    (x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0) := by
  rcases Int.lt_trichotomy x 0 with hx | hx | hx
  · rcases Int.lt_trichotomy y 0 with hy | hy | hy
    · exfalso
      have hpos : 0 < x * y := Int.mul_pos_of_neg_of_neg hx hy
      omega
    · exfalso
      rw [hy] at h
      simp at h
    · exact Or.inl ⟨hx, hy⟩
  · exfalso
    rw [hx] at h
    simp at h
  · rcases Int.lt_trichotomy y 0 with hy | hy | hy
    · exact Or.inr ⟨hx, hy⟩
    · exfalso
      rw [hy] at h
      simp at h
    · exfalso
      have hpos : 0 < x * y := Int.mul_pos hx hy
      omega

/-- Núcleo aritmético: con `0 ≤ u`, `0 ≤ v`, `u < w` y la identidad
`T*w = A*v + C*u`, los productos `A*(A+T)` y `C*(C-T)` no pueden ser ambos
negativos. Es la convexidad de dos segmentos, escrita sin geometría. -/
theorem core_no_cross (A C T u v w : Int)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hwu : u < w)
    (hid : T * w = A * v + C * u) :
    ¬ (A * (A + T) < 0 ∧ C * (C - T) < 0) := by
  rintro ⟨hA, hC⟩
  have hAc := mul_neg_cases hA
  have hCc := mul_neg_cases hC
  rcases hAc with ⟨hAn, hAp⟩ | ⟨hAp, hAn⟩
  · have hT : 0 < T := by omega
    rcases hCc with ⟨hCn, hCp⟩ | ⟨hCp, hCn⟩
    · omega
    · have hCT : C ≤ T := by omega
      have hAv : A * v ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hv
      have hCu : C * u ≤ T * u := Int.mul_le_mul_of_nonneg_right hCT hu
      have hle : T * w ≤ T * u := by omega
      have hwu' : w ≤ u := Int.le_of_mul_le_mul_left hle (by omega)
      omega
  · have hT : T < 0 := by omega
    rcases hCc with ⟨hCn, hCp⟩ | ⟨hCp, hCn⟩
    · have hTC : T ≤ C := by omega
      have hAv : 0 ≤ A * v := Int.mul_nonneg (by omega) hv
      have hCu : T * u ≤ C * u := Int.mul_le_mul_of_nonneg_right hTC hu
      have hge : T * u ≤ T * w := by omega
      have h2 : -(T*w) ≤ -(T*u) := Int.neg_le_neg_iff.mpr hge
      have h2' : (-T) * w ≤ (-T) * u := by
        rw [Int.neg_mul, Int.neg_mul]
        exact h2
      have hwu' : w ≤ u := Int.le_of_mul_le_mul_left h2' (by omega)
      omega
    · omega

/-- `properCross` como desigualdad de los productos crudos de determinantes:
así se evita razonar sobre `Int.sign` en cada caso. -/
theorem properCross_eq_true_iff (a b c d : Pt) :
    properCross a b c d = true ↔
      cross a b c * cross a b d < 0 ∧ cross c d a * cross c d b < 0 := by
  unfold properCross
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have h : (cross a b c * cross a b d).sign < 0 := by
        rw [Int.sign_mul]; exact h1
      exact Int.sign_neg_iff.mp h
    · have h : (cross c d a * cross c d b).sign < 0 := by
        rw [Int.sign_mul]; exact h2
      exact Int.sign_neg_iff.mp h
  · rintro ⟨h1, h2⟩
    constructor
    · have h : (cross a b c * cross a b d).sign < 0 := Int.sign_neg_iff.mpr h1
      rwa [Int.sign_mul] at h
    · have h : (cross c d a * cross c d b).sign < 0 := Int.sign_neg_iff.mpr h2
      rwa [Int.sign_mul] at h

/-- Caso ordenado de separación en `x`: `a.x ≤ b.x ≤ c.x ≤ d.x` (el último
paso es `b.x < c.x`) implica que no hay cruce propio. -/
theorem properCross_false_of_xsep_ordered {a b c d : Pt}
    (hab : a.x ≤ b.x) (hcd : c.x ≤ d.x) (hbc : b.x < c.x) :
    properCross a b c d = false := by
  rw [Bool.eq_false_iff]
  intro hpc
  obtain ⟨hX, hY⟩ := (properCross_eq_true_iff a b c d).mp hpc
  rw [cross_cd_b_eq (a := a) (b := b) (c := c) (d := d)] at hY
  have hsum : cross a b c + (cross a b d - cross a b c) = cross a b d := by omega
  have hX' : cross a b c * (cross a b c + (cross a b d - cross a b c)) < 0 := by
    rw [hsum]; exact hX
  exact core_no_cross (cross a b c) (cross c d a) (cross a b d - cross a b c)
    (b.x - a.x) (d.x - c.x) (c.x - a.x)
    (by omega) (by omega) (by omega)
    (cross_bilinear_id a b c d).symm ⟨hX', hY⟩

/-- Caso ordenado de separación en `y`. -/
theorem properCross_false_of_ysep_ordered {a b c d : Pt}
    (hab : a.y ≤ b.y) (hcd : c.y ≤ d.y) (hbc : b.y < c.y) :
    properCross a b c d = false := by
  rw [Bool.eq_false_iff]
  intro hpc
  obtain ⟨hX, hY⟩ := (properCross_eq_true_iff a b c d).mp hpc
  rw [cross_cd_b_eq (a := a) (b := b) (c := c) (d := d)] at hY
  have hsum : cross a b c + (cross a b d - cross a b c) = cross a b d := by omega
  have hX' : cross a b c * (cross a b c + (cross a b d - cross a b c)) < 0 := by
    rw [hsum]; exact hX
  exact core_no_cross (cross a b c) (cross c d a) (cross a b d - cross a b c)
    (b.y - a.y) (d.y - c.y) (c.y - a.y)
    (by omega) (by omega) (by omega)
    (cross_bilinear_id_y a b c d).symm ⟨hX', hY⟩

/-- Separación `bbox [a,b]` a la izquierda de `bbox [c,d]` en `x`, sin
suponer el orden de los extremos (se normaliza con los lemas de permutación). -/
theorem properCross_false_of_xleft {a b c d : Pt}
    (h : (bbox [a,b]).x1 < (bbox [c,d]).x0) : properCross a b c d = false := by
  by_cases hab : a.x ≤ b.x
  · by_cases hcd : c.x ≤ d.x
    · have hbc : b.x < c.x := by
        have h1 := bbox2_x1_ge_r a b
        have h2 := bbox2_x0_le c d
        omega
      exact properCross_false_of_xsep_ordered hab hcd hbc
    · have hcd' : d.x ≤ c.x := by omega
      rw [properCross_swap_cd]
      have hbc : b.x < d.x := by
        have h1 := bbox2_x1_ge_r a b
        have h2 := bbox2_x0_le_r c d
        omega
      exact properCross_false_of_xsep_ordered hab hcd' hbc
  · have hab' : b.x ≤ a.x := by omega
    rw [properCross_swap_ab]
    by_cases hcd : c.x ≤ d.x
    · have hbc : a.x < c.x := by
        have h1 := bbox2_x1_ge a b
        have h2 := bbox2_x0_le c d
        omega
      exact properCross_false_of_xsep_ordered hab' hcd hbc
    · have hcd' : d.x ≤ c.x := by omega
      rw [properCross_swap_cd]
      have hbc : a.x < d.x := by
        have h1 := bbox2_x1_ge a b
        have h2 := bbox2_x0_le_r c d
        omega
      exact properCross_false_of_xsep_ordered hab' hcd' hbc

/-- Separación en `x` con `bbox [c,d]` a la izquierda. -/
theorem properCross_false_of_xright {a b c d : Pt}
    (h : (bbox [c,d]).x1 < (bbox [a,b]).x0) : properCross a b c d = false := by
  rw [properCross_swap_segments]
  exact properCross_false_of_xleft (a := c) (b := d) (c := a) (d := b) h

/-- Separación en `y` con `bbox [a,b]` debajo de `bbox [c,d]`. -/
theorem properCross_false_of_yleft {a b c d : Pt}
    (h : (bbox [a,b]).y1 < (bbox [c,d]).y0) : properCross a b c d = false := by
  by_cases hab : a.y ≤ b.y
  · by_cases hcd : c.y ≤ d.y
    · have hbc : b.y < c.y := by
        have h1 := bbox2_y1_ge_r a b
        have h2 := bbox2_y0_le c d
        omega
      exact properCross_false_of_ysep_ordered hab hcd hbc
    · have hcd' : d.y ≤ c.y := by omega
      rw [properCross_swap_cd]
      have hbc : b.y < d.y := by
        have h1 := bbox2_y1_ge_r a b
        have h2 := bbox2_y0_le_r c d
        omega
      exact properCross_false_of_ysep_ordered hab hcd' hbc
  · have hab' : b.y ≤ a.y := by omega
    rw [properCross_swap_ab]
    by_cases hcd : c.y ≤ d.y
    · have hbc : a.y < c.y := by
        have h1 := bbox2_y1_ge a b
        have h2 := bbox2_y0_le c d
        omega
      exact properCross_false_of_ysep_ordered hab' hcd hbc
    · have hcd' : d.y ≤ c.y := by omega
      rw [properCross_swap_cd]
      have hbc : a.y < d.y := by
        have h1 := bbox2_y1_ge a b
        have h2 := bbox2_y0_le_r c d
        omega
      exact properCross_false_of_ysep_ordered hab' hcd' hbc

/-- Separación en `y` con `bbox [c,d]` debajo. -/
theorem properCross_false_of_yright {a b c d : Pt}
    (h : (bbox [c,d]).y1 < (bbox [a,b]).y0) : properCross a b c d = false := by
  rw [properCross_swap_segments]
  exact properCross_false_of_yleft (a := c) (b := d) (c := a) (d := b) h

/-- **Poda por caja de arista**: si las cajas envolventes de los segmentos
`[a,b]` y `[c,d]` son disjuntas (en `x` o en `y`), entonces
`properCross a b c d = false`. Es el atajo `segIntersect_false_of_bbox_disjoint`
del README, con el predicado real del kernel. -/
theorem properCross_false_of_boxDisj {a b c d : Pt}
    (h : boxDisj (bbox [a,b]) (bbox [c,d]) = true) :
    properCross a b c d = false := by
  unfold boxDisj at h
  simp only [Bool.or_eq_true, decide_eq_true_iff] at h
  rcases h with ((h1 | h2) | h3) | h4
  · exact properCross_false_of_xleft h1
  · exact properCross_false_of_xright h2
  · exact properCross_false_of_yleft h3
  · exact properCross_false_of_yright h4

/-- Alias con el nombre que usa el README (`segIntersect_false_of_bbox_disjoint`).
El kernel no define `segIntersect`: el predicado de arista es `properCross`, y el
enunciado se restringe a la lista de dos puntos `[a,b]`. -/
theorem segIntersect_false_of_bbox_disjoint {a b c d : Pt}
    (h : boxDisj (bbox [a,b]) (bbox [c,d]) = true) :
    properCross a b c d = false :=
  properCross_false_of_boxDisj h

end HatP1

/-! ## Fachada neutra

`SeparacionZ2` expone la misma pieza con nombres que no mencionan el Hat. Son
alias (`abbrev` y `export`), no definiciones nuevas: `HatP1.Pt`, `HatP1.Box` y
`HatP1.bbox` siguen siendo los únicos sitios donde se definen. Un consumidor
externo importa este módulo y escribe `SeparacionZ2.onSeg`, sin saber que el
parche del Hat existió. -/
namespace SeparacionZ2

abbrev Pt := HatP1.Pt
abbrev Box := HatP1.Box
abbrev cross := @HatP1.cross
abbrev dot := @HatP1.dot
abbrev colSameDirOverlap := @HatP1.colSameDirOverlap
abbrev properCross := @HatP1.properCross
abbrev bbox := @HatP1.bbox
abbrev boxDisj := @HatP1.boxDisj
abbrev onSeg := @HatP1.onSeg

export HatP1 (P not_exists_onSeg_of_boxDisj properCross_false_of_boxDisj
  segIntersect_false_of_bbox_disjoint onSeg_left onSeg_right)

end SeparacionZ2
