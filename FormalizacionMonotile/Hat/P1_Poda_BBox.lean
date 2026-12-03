import FormalizacionMonotile.Hat.P1_Kernel

/-! # P1 — sonoridad de la poda por caja envolvente

`pairOK` ya trae el atajo: si las cajas envolventes de dos sombreros son disjuntas,
devuelve `true` antes de mirar una sola arista (ver `HatP1.pairOK`). Ese atajo es
la razon por la que el parche se certifica en segundos y no en minutos, pero es
**una definicion, no un teorema**: no se puede citar, no se puede reescribir y no
se puede usar para sustituir una pareja por `true` sin volver a evaluar `bbox`.

Este modulo convierte el atajo en teoremas citables, que es lo que permite a
`P1_Podado` fijar cada valor intermedio una sola vez por sombrero:

* `boxDisj` — el predicado de cajas disjuntas, con la misma forma que el `if` de `pairOK`.
* `pairOK_of_boxDisj` — cajas disjuntas ⇒ `pairOK = true`, sin evaluar aristas ni testigos.
* `box_eq_mk` — `Box` no tiene `DecidableEq`; la igualdad se arma por componentes para
  que el `decide` caiga sobre cuatro `Int` y no sobre una estructura.
* `pairOK_of_boxLits` — la forma que consume el generador: las dos cajas como literales.
* `pairOK_of_edges` — la forma para las parejas con caja solapada: sus 13 × 13 productos
  se evaluan sobre aristas literales en vez de reconstruir `edgesOf` en cada uno.

Sin Mathlib, sin `sorry`, sin `native_decide`, sin aristas de confianza nuevas.
-/

namespace HatP1

/-- Dos cajas son disjuntas si sus intervalos no se solapan en `x` ni en `y`. Misma
forma que la condicion del `if` de `pairOK`, para que reescribir sea directo. -/
def boxDisj (A B : Box) : Bool :=
  A.x1 < B.x0 || B.x1 < A.x0 || A.y1 < B.y0 || B.y1 < A.y0

/-- El atajo de `pairOK`, ahora como teorema: cajas disjuntas ⇒ pareja valida, sin
tocar las 13 aristas ni los testigos internos. -/
theorem pairOK_of_boxDisj {t s : Tile} (h : boxDisj (bbox t.verts) (bbox s.verts) = true) :
    pairOK t s = true := by
  have h' : (decide ((bbox t.verts).x1 < (bbox s.verts).x0)
      || decide ((bbox s.verts).x1 < (bbox t.verts).x0)
      || decide ((bbox t.verts).y1 < (bbox s.verts).y0)
      || decide ((bbox s.verts).y1 < (bbox t.verts).y0)) = true := by
    simpa only [boxDisj] using h
  unfold pairOK
  dsimp only
  rw [h']
  rfl

/-- Igualdad de estructuras `Box` a partir de sus cuatro componentes: `Box` no tiene
`DecidableEq`, asi que la igualdad se arma a mano y el `decide` se queda donde es
barato (cuatro `Int`). -/
theorem box_eq_mk {A : Box} {a b c d : Int}
    (h1 : A.x0 = a) (h2 : A.x1 = b) (h3 : A.y0 = c) (h4 : A.y1 = d) :
    A = ⟨a, b, c, d⟩ := by
  cases A
  simp_all

/-- La forma que consume el generador: las dos cajas llegan como literales y la
condicion de `boxDisj` se decide sobre cuatro desigualdades enteras. -/
theorem pairOK_of_boxLits {t s : Tile} {a0 a1 b0 b1 c0 c1 d0 d1 : Int}
    (hA : bbox t.verts = ⟨a0, a1, b0, b1⟩) (hB : bbox s.verts = ⟨c0, c1, d0, d1⟩)
    (h : (a1 < c0 || c1 < a0 || b1 < d0 || d1 < b0) = true) :
    pairOK t s = true := by
  refine pairOK_of_boxDisj (t := t) (s := s) ?_
  rw [hA, hB]
  simpa [boxDisj] using h

/-- Las parejas con caja solapada si citan sus aristas, pero **una vez**: con
`edgesOf t.verts` y `edgesOf s.verts` ya literales, el `decide` final evalua
`properCross` sobre enteros en vez de reconstruir 13 aristas en cada producto. -/
theorem pairOK_of_edges {t s : Tile} {A B : Box} {e1 e2 : List (Pt × Pt)}
    (hA : bbox t.verts = A) (hB : bbox s.verts = B)
    (hE1 : edgesOf t.verts = e1) (hE2 : edgesOf s.verts = e2)
    (h : (e1.all (fun x => e2.all (fun y => properCross x.1 x.2 y.1 y.2 == false))
        && (inside t.wit s.verts == false) && (inside s.wit t.verts == false)) = true) :
    pairOK t s = true := by
  unfold pairOK
  dsimp only
  rw [hA, hB, hE1, hE2]
  split
  · rfl
  · exact h

/-! ### Poda por caja de arista

`pairOK` decide `properCross` arista por arista. El atajo de caja de sombrero
solo poda parejas; este bloque demuestra el atajo de granularidad fina: si las
cajas de dos segmentos `[a,b]` y `[c,d]` son disjuntas, entonces
`properCross a b c d = false`. Es el `segIntersect_false_of_bbox_disjoint` del
README, enunciado sobre el predicado real del kernel (`properCross`).

La prueba es algebraica y exacta sobre `Int`: una separacion de proyecciones
impide que los dos productos de determinantes tengan a la vez signo negativo.
No usa Mathlib, ni `nlinarith`, ni `sorry`, ni `native_decide`.
-/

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

/-! ### Separacion de conjuntos cerrados

`properCross` es un predicado *booleano*: dice si hay un cruce transversal estricto.
La poda necesita algo mas fuerte y mas barato de enunciar: que los dos segmentos
**cerrados** no compartan ni un punto. Con `boxDisj` estricto (`<`, no `≤`) eso es
cierto para *cualquier* nocion de interseccion —cruce, contacto en extremo, union en T,
colinealidad— y se prueba con `omega`, sin las identidades bilineales de §"poda por
caja de arista".

La definicion de pertenencia evita divisiones: un punto entero `p` esta en `[a,b]` si es
colineal con los extremos y cae en la caja de los dos. Para segmentos no degenerados eso
equivale a `p = a + t·(b-a)` con `0 ≤ t ≤ 1`; si `a = b`, la caja es un punto y la
equivalencia sigue valiendo. -/

/-- Pertenencia al segmento cerrado `[a,b]`, sin divisiones: colinealidad mas caja. -/
def onSeg (a b p : Pt) : Prop :=
  cross a b p = 0 ∧
    (bbox [a,b]).x0 ≤ p.x ∧ p.x ≤ (bbox [a,b]).x1 ∧
    (bbox [a,b]).y0 ≤ p.y ∧ p.y ≤ (bbox [a,b]).y1

/-- La definicion no es vacua: cada extremo pertenece a su segmento. -/
theorem onSeg_left (a b : Pt) : onSeg a b a := by
  refine ⟨?_, bbox2_x0_le a b, bbox2_x1_ge a b, bbox2_y0_le a b, bbox2_y1_ge a b⟩
  unfold cross
  simp only [Int.sub_self, Int.mul_zero]

theorem onSeg_right (a b : Pt) : onSeg a b b := by
  refine ⟨?_, bbox2_x0_le_r a b, bbox2_x1_ge_r a b, bbox2_y0_le_r a b, bbox2_y1_ge_r a b⟩
  unfold cross
  rw [Int.mul_comm (b.x - a.x) (b.y - a.y)]
  simp only [Int.sub_self]

/-- **Separacion cerrada**: si las cajas de `[a,b]` y `[c,d]` son disjuntas, los dos
segmentos cerrados no tienen ningun punto en comun. Cubre el contacto degenerado
(extremos, T, colinealidad) que `properCross` no mira, y por tanto certifica que la poda
por caja no puede esconder una interseccion de ningun tipo. -/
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

/-- `properCross` es simetrico al intercambiar los dos segmentos. -/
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

/-- Nucleo aritmetico: con `0 ≤ u`, `0 ≤ v`, `u < w` y la identidad
`T*w = A*v + C*u`, los productos `A*(A+T)` y `C*(C-T)` no pueden ser ambos
negativos. Es la convexidad de dos segmentos, escrita sin geometria. -/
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
asi se evita razonar sobre `Int.sign` en cada caso. -/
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

/-- Caso ordenado de separacion en `x`: `a.x ≤ b.x ≤ c.x ≤ d.x` (el ultimo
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

/-- Caso ordenado de separacion en `y`. -/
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

/-- Separacion `bbox [a,b]` a la izquierda de `bbox [c,d]` en `x`, sin
suponer el orden de los extremos (se normaliza con los lemas de permutacion). -/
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

/-- Separacion en `x` con `bbox [c,d]` a la izquierda. -/
theorem properCross_false_of_xright {a b c d : Pt}
    (h : (bbox [c,d]).x1 < (bbox [a,b]).x0) : properCross a b c d = false := by
  rw [properCross_swap_segments]
  exact properCross_false_of_xleft (a := c) (b := d) (c := a) (d := b) h

/-- Separacion en `y` con `bbox [a,b]` debajo de `bbox [c,d]`. -/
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

/-- Separacion en `y` con `bbox [c,d]` debajo. -/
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

/-! ### Poda por caja de arista dentro de `pairOK`

`pairOK` evalua los 13 × 13 productos `properCross` de una pareja con caja
solapada. Este bloque lleva la granularidad fina al producto: cada arista se
decide con `edgeOK`, que primero mira su caja de dos puntos y solo evalua
`properCross` si las cajas se solapan. La sonoridad la da el teorema anterior,
asi que el `decide` del generador no cambia de significado: solo deja de hacer
trabajo que el kernel ya sabe que es inutil. -/

/-- Version podada del producto arista × arista: o las cajas de los dos
segmentos son disjuntas (teorema anterior), o el cruce propio ya es falso. -/
def edgeOK (e1 e2 : Pt × Pt) : Bool :=
  boxDisj (bbox [e1.1, e1.2]) (bbox [e2.1, e2.2]) ||
    (properCross e1.1 e1.2 e2.1 e2.2 == false)

/-- `edgeOK` es sonoro: si devuelve `true`, no hay cruce propio. -/
theorem edgeOK_sound {e1 e2 : Pt × Pt} (h : edgeOK e1 e2 = true) :
    properCross e1.1 e1.2 e2.1 e2.2 = false := by
  unfold edgeOK at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact properCross_false_of_boxDisj h
  · simpa using h

/-- La forma que consume el generador para las parejas con caja solapada: el
`decide` recorre el producto 13 × 13 con `edgeOK`, de modo que las aristas con
caja disjunta se cierran sin evaluar `properCross`. -/
theorem pairOK_of_edges_pruned {t s : Tile} {A B : Box} {e1 e2 : List (Pt × Pt)}
    (hA : bbox t.verts = A) (hB : bbox s.verts = B)
    (hE1 : edgesOf t.verts = e1) (hE2 : edgesOf s.verts = e2)
    (h : (e1.all (fun x => e2.all (fun y => edgeOK x y))
        && (inside t.wit s.verts == false) && (inside s.wit t.verts == false)) = true) :
    pairOK t s = true := by
  unfold pairOK
  dsimp only
  rw [hA, hB, hE1, hE2]
  split
  · rfl
  · rw [Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨hEdge, h1⟩, h2⟩ := h
    refine ⟨⟨?_, h1⟩, h2⟩
    rw [List.all_eq_true]
    intro x hx
    rw [List.all_eq_true]
    intro y hy
    exact beq_iff_eq.mpr
      (edgeOK_sound ((List.all_eq_true.mp (List.all_eq_true.mp hEdge x hx)) y hy))

end HatP1
