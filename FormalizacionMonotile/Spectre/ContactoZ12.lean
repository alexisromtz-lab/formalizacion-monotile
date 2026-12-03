import FormalizacionMonotile.Geometria.SeparacionZ2

/-! # Contacto en ℤ[ζ₁₂] — el retículo de 12 pliegues del Spectre

El parche del Hat vive en ℤ[√3]: dos coordenadas enteras porque su retículo tiene
6 pliegues. El Spectre, en cambio, tiene simetría de 12 pliegues y **no cabe en
ℤ²**: por el teorema cristalográfico solo 1, 2, 3, 4 y 6 pliegues son retículos
planos. Un giro exacto de 30° necesita cuatro coordenadas enteras.

Este módulo modela ese retículo sin salir de `Int`:

* `Z12` es `a + b·ζ + c·ζ² + d·ζ³` con `ζ = e^{iπ/6}`, cuatro componentes enteras.
  La relación `ζ⁴ = ζ² − 1` es la que hace que el giro de 30° sea lineal entero.
* `rot30` es multiplicar por `ζ`; `rot60` es multiplicar por `ζ²` (el giro de 60°).
  `rot30_fourth` hace explícita la relación del anillo: cuatro giros de 30° son un
  giro de 60° menos la identidad.
* `proj` es la **sombra hexagonal exacta** `ℤ[ζ₁₂] → ℤ²`: escribe el punto como
  `α + β·ζ` con `α, β ∈ ℤ[ζ²]` y se queda con `α = a + c·ζ²`, es decir con las
  coordenadas enteras `(a, c)`. No es un homomorfismo de anillos (no puede serlo:
  `ℤ²` no contiene una raíz 12-ésima), pero sí es `ℤ`-lineal, exacta y compatible
  con el giro de 60°: `proj (rot60 p) = R60 (proj p)`.
* `R60` es el giro de 60° de la sombra, con matriz entera unimodular
  `(x, y) ↦ (−y, x + y)`, de orden 6.

La separación se hereda del kernel `SeparacionZ2`: basta proyectar y aplicar
`not_exists_onSeg_of_boxDisj`. No se vuelve a demostrar geometría. El hexágono
regular de la sombra se certifica aparte: tres pares de lados no adyacentes no se
cruzan, decidido por el kernel sobre literales.

Sin Mathlib, sin `sorry`, sin `native_decide`, sin axiomas nuevos.
-/

namespace ContactoZ12

open SeparacionZ2

/-- Punto de `ℤ[ζ₁₂]` en la base `1, ζ, ζ², ζ³`: `a + b·ζ + c·ζ² + d·ζ³`. -/
structure Z12 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

/-- Multiplicación por `ζ` (giro de 30°), usando `ζ⁴ = ζ² − 1`:
`ζ·(a + bζ + cζ² + dζ³) = −d + aζ + (b+d)ζ² + cζ³`. -/
def rot30 (p : Z12) : Z12 := ⟨-p.d, p.a, p.b + p.d, p.c⟩

/-- Multiplicación por `ζ² = ω` (giro de 60°): `ω·p = (a + cω) + (b + dω)ζ`. -/
def rot60 (p : Z12) : Z12 := ⟨-p.c, -p.d, p.a + p.c, p.b + p.d⟩

/-- Suma componente a componente. -/
def add (p q : Z12) : Z12 :=
  ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩

/-- Opuesto aditivo. -/
def neg (p : Z12) : Z12 := ⟨-p.a, -p.b, -p.c, -p.d⟩

/-- El giro de 60° es el cuadrado del de 30°: `ζ² = ζ·ζ`. -/
theorem rot60_eq_rot30_rot30 (p : Z12) : rot60 p = rot30 (rot30 p) := by
  cases p with
  | mk a b c d => rfl

/-- **La relación del anillo**: `ζ⁴ = ζ² − 1`. Cuatro giros de 30° son un giro
de 60° menos la identidad. -/
theorem rot30_fourth (p : Z12) :
    rot30 (rot30 (rot30 (rot30 p))) = add (rot60 p) (neg p) := by
  cases p with
  | mk a b c d =>
    rw [Z12.mk.injEq]
    simp only [rot30, rot60, add, neg]
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- La raíz 12-ésima `ζ` en coordenadas. -/
def zeta : Z12 := ⟨0, 1, 0, 0⟩

/-- `ζ² = ω` es la raíz 6-ésima. -/
theorem zeta_rot30 : rot30 zeta = ⟨0, 0, 1, 0⟩ := rfl

/-- Doce giros de 30° vuelven al punto de partida: `ζ` tiene orden 12. -/
theorem rot30_orden12 (p : Z12) :
    rot30 (rot30 (rot30 (rot30 (rot30 (rot30
      (rot30 (rot30 (rot30 (rot30 (rot30 (rot30 p))))))))))) = p := by
  cases p with
  | mk a b c d =>
    rw [Z12.mk.injEq]
    simp only [rot30]
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- Sombra hexagonal exacta: se escribe `p = α + β·ζ` con `α, β ∈ ℤ[ζ²]` y se
devuelve `α = a + c·ζ²`, en las coordenadas enteras `(a, c)`. -/
def proj (p : Z12) : Pt := ⟨p.a, p.c⟩

/-- Giro de 60° de la sombra: matriz entera unimodular `(x, y) ↦ (−y, x + y)`. -/
def R60 (p : Pt) : Pt := ⟨-p.y, p.x + p.y⟩

/-- La proyección es compatible con el giro de 60°: `proj (rot60 p) = R60 (proj p)`.
Esta es la razón de elegir `rot60` y no `rot30` para bajar a `ℤ²`. -/
theorem proj_rot60 (p : Z12) : proj (rot60 p) = R60 (proj p) := rfl

/-- El giro de 60° de la sombra tiene orden 6. -/
theorem R60_orden6 (p : Pt) :
    R60 (R60 (R60 (R60 (R60 (R60 p))))) = p := by
  cases p with
  | mk x y =>
    rw [HatP1.Pt.mk.injEq]
    simp only [R60]
    exact ⟨by omega, by omega⟩

/-! ### Separación heredada del kernel -/

/-- Una arista de Spectre: dos vértices exactos del anillo. -/
structure Edge where
  a : Z12
  b : Z12
deriving DecidableEq, Repr

/-- Caja envolvente de una arista, en la proyección entera. -/
def edgeBox (e : Edge) : Box := bbox [proj e.a, proj e.b]

/-- Predicado de poda: las cajas proyectadas de dos aristas no se tocan. -/
def edgeDisj (e1 e2 : Edge) : Bool := boxDisj (edgeBox e1) (edgeBox e2)

/-- **Separación de aristas**: si las cajas proyectadas son disjuntas, las dos
aristas cerradas no comparten ningún punto de la sombra. Es exactamente
`not_exists_onSeg_of_boxDisj`, sin re-demostrar geometría. -/
theorem no_contact_of_edgeDisj (e1 e2 : Edge) (h : edgeDisj e1 e2 = true) :
    ¬ ∃ q : Pt, onSeg (proj e1.a) (proj e1.b) q ∧
      onSeg (proj e2.a) (proj e2.b) q := by
  unfold edgeDisj edgeBox at h
  exact not_exists_onSeg_of_boxDisj h

/-! ### Testigos no vacuos

Dos pares de aristas de la sombra, separados en `x` y en `y`. La hipótesis se
decide sobre enteros y la conclusión la cierra el kernel. -/

/-- Arista horizontal de `(0,0)` a `(1,0)` en la sombra. -/
def h0 : Edge := ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩

/-- Arista horizontal de `(3,0)` a `(4,0)` en la sombra. -/
def h1 : Edge := ⟨⟨3, 0, 0, 0⟩, ⟨4, 0, 0, 0⟩⟩

/-- Arista vertical de `(0,0)` a `(0,1)` en la sombra. -/
def v0 : Edge := ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩⟩

/-- Arista vertical de `(0,3)` a `(0,4)` en la sombra. -/
def v1 : Edge := ⟨⟨0, 0, 3, 0⟩, ⟨0, 0, 4, 0⟩⟩

/-- La caja de `h0` termina en `x = 1` y la de `h1` empieza en `x = 3`. -/
theorem h0_h1_disjuntas : edgeDisj h0 h1 = true := by decide

/-- La caja de `v0` termina en `y = 1` y la de `v1` empieza en `y = 3`. -/
theorem v0_v1_disjuntas : edgeDisj v0 v1 = true := by decide

/-- Primer lema cerrado de Spectre: las aristas horizontales no se tocan. -/
theorem aristas_horizontales_separadas :
    ¬ ∃ q : Pt, onSeg (proj h0.a) (proj h0.b) q ∧
      onSeg (proj h1.a) (proj h1.b) q :=
  no_contact_of_edgeDisj h0 h1 h0_h1_disjuntas

/-- Segundo lema cerrado de Spectre: las aristas verticales no se tocan. -/
theorem aristas_verticales_separadas :
    ¬ ∃ q : Pt, onSeg (proj v0.a) (proj v0.b) q ∧
      onSeg (proj v1.a) (proj v1.b) q :=
  no_contact_of_edgeDisj v0 v1 v0_v1_disjuntas

/-! ### El hexágono de la sombra

Los seis vértices de un hexágono regular en coordenadas axiales. Sus lados,
tomados en orden, no se cruzan: los tres pares de lados no adyacentes se deciden
directamente sobre los literales enteros. -/

/-- Los seis vértices del hexágono de la sombra, en orden. -/
def hexVerts : List Pt :=
  [⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, -1⟩]

/-- Tres pares de lados no adyacentes del hexágono no se cruzan. -/
theorem hexagono_sin_cruces :
    properCross ⟨1, 0⟩ ⟨0, 1⟩ ⟨-1, 0⟩ ⟨0, -1⟩ = false ∧
    properCross ⟨0, 1⟩ ⟨-1, 1⟩ ⟨0, -1⟩ ⟨1, -1⟩ = false ∧
    properCross ⟨-1, 1⟩ ⟨-1, 0⟩ ⟨1, -1⟩ ⟨1, 0⟩ = false := by
  decide

#print axioms rot60_eq_rot30_rot30
#print axioms rot30_fourth
#print axioms rot30_orden12
#print axioms proj_rot60
#print axioms R60_orden6
#print axioms no_contact_of_edgeDisj
#print axioms aristas_horizontales_separadas
#print axioms aristas_verticales_separadas
#print axioms hexagono_sin_cruces

end ContactoZ12
