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

end HatP1
