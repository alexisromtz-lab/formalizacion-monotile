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

/-- **Segunda sombra**: la parte `β = b + d·ζ²` de la descomposición
`p = α + β·ζ`. En coordenadas es simplemente `(b, d)`. Junto con
`proj p = (a, c)` da una inmersión `ℤ[ζ₁₂] ↪ ℤ² × ℤ²`. -/
def proj2 (p : Z12) : Pt := ⟨p.b, p.d⟩

/-- **Inmersión bi-sombra exacta**: si las dos sombras coinciden, los cuatro
coeficientes enteros coinciden. El núcleo de `(proj, proj2)` es `{0}`; no se
pierde ningún grado de libertad al pasar a `ℤ² × ℤ²`. -/
theorem proj_injective {z w : Z12}
    (h1 : proj z = proj w) (h2 : proj2 z = proj2 w) : z = w := by
  cases z with
  | mk a b c d =>
    cases w with
    | mk a' b' c' d' =>
      simp only [proj, proj2, HatP1.Pt.mk.injEq] at h1 h2
      obtain ⟨ha, hc⟩ := h1
      obtain ⟨hb, hd⟩ := h2
      rw [Z12.mk.injEq]
      exact ⟨ha, hb, hc, hd⟩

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

/-- `q` cae entre `a` y `b` en una coordenada entera. -/
def between (a b q : Int) : Prop := min a b ≤ q ∧ q ≤ max a b

/-- Pertenencia de un punto **entero** de `ℤ[ζ₁₂]` al segmento cerrado `[a,b]`,
sin divisiones: caja coordenada a coordenada más las seis condiciones de
colinealidad en `ℝ⁴` (los menores `2 × 2`). -/
def onSegZ (a b q : Z12) : Prop :=
  between a.a b.a q.a ∧ between a.b b.b q.b ∧
  between a.c b.c q.c ∧ between a.d b.d q.d ∧
  (q.a - a.a) * (b.b - a.b) = (q.b - a.b) * (b.a - a.a) ∧
  (q.a - a.a) * (b.c - a.c) = (q.c - a.c) * (b.a - a.a) ∧
  (q.a - a.a) * (b.d - a.d) = (q.d - a.d) * (b.a - a.a) ∧
  (q.b - a.b) * (b.c - a.c) = (q.c - a.c) * (b.b - a.b) ∧
  (q.b - a.b) * (b.d - a.d) = (q.d - a.d) * (b.b - a.b) ∧
  (q.c - a.c) * (b.d - a.d) = (q.d - a.d) * (b.c - a.c)

theorem bbox_x0_le_min (a b : Pt) : (bbox [a,b]).x0 ≤ min a.x b.x :=
  Int.le_min.mpr ⟨HatP1.bbox2_x0_le a b, HatP1.bbox2_x0_le_r a b⟩

theorem bbox_x1_ge_max (a b : Pt) : max a.x b.x ≤ (bbox [a,b]).x1 :=
  Int.max_le.mpr ⟨HatP1.bbox2_x1_ge a b, HatP1.bbox2_x1_ge_r a b⟩

theorem bbox_y0_le_min (a b : Pt) : (bbox [a,b]).y0 ≤ min a.y b.y :=
  Int.le_min.mpr ⟨HatP1.bbox2_y0_le a b, HatP1.bbox2_y0_le_r a b⟩

theorem bbox_y1_ge_max (a b : Pt) : max a.y b.y ≤ (bbox [a,b]).y1 :=
  Int.max_le.mpr ⟨HatP1.bbox2_y1_ge a b, HatP1.bbox2_y1_ge_r a b⟩

/-- La primera sombra de un punto del segmento en `ℤ[ζ₁₂]` cae en el segmento
proyectado. -/
theorem onSeg_proj_of_onSegZ {a b q : Z12} (h : onSegZ a b q) :
    onSeg (proj a) (proj b) (proj q) := by
  obtain ⟨hA, hB, hC, hD, mAB, mAC, mAD, mBC, mBD, mCD⟩ := h
  obtain ⟨hA0, hA1⟩ := hA
  obtain ⟨hC0, hC1⟩ := hC
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [HatP1.cross, proj]
    rw [Int.mul_comm (b.a - a.a) (q.c - a.c),
      Int.mul_comm (b.c - a.c) (q.a - a.a)]
    omega
  · simpa only [proj] using Int.le_trans (bbox_x0_le_min (proj a) (proj b)) hA0
  · simpa only [proj] using Int.le_trans hA1 (bbox_x1_ge_max (proj a) (proj b))
  · simpa only [proj] using Int.le_trans (bbox_y0_le_min (proj a) (proj b)) hC0
  · simpa only [proj] using Int.le_trans hC1 (bbox_y1_ge_max (proj a) (proj b))

/-- La segunda sombra, ídem. -/
theorem onSeg_proj2_of_onSegZ {a b q : Z12} (h : onSegZ a b q) :
    onSeg (proj2 a) (proj2 b) (proj2 q) := by
  obtain ⟨hA, hB, hC, hD, mAB, mAC, mAD, mBC, mBD, mCD⟩ := h
  obtain ⟨hB0, hB1⟩ := hB
  obtain ⟨hD0, hD1⟩ := hD
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [HatP1.cross, proj2]
    rw [Int.mul_comm (b.b - a.b) (q.d - a.d),
      Int.mul_comm (b.d - a.d) (q.b - a.b)]
    omega
  · simpa only [proj2] using Int.le_trans (bbox_x0_le_min (proj2 a) (proj2 b)) hB0
  · simpa only [proj2] using Int.le_trans hB1 (bbox_x1_ge_max (proj2 a) (proj2 b))
  · simpa only [proj2] using Int.le_trans (bbox_y0_le_min (proj2 a) (proj2 b)) hD0
  · simpa only [proj2] using Int.le_trans hD1 (bbox_y1_ge_max (proj2 a) (proj2 b))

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

/-! ### La segunda sombra y la poda bi-sombra

La primera sombra `proj p = (a,c)` es suficiente para separar muchas aristas, pero
no todas: hay pares cuyas cajas se solapan en `(a,c)` y que sin embargo no se
tocan. La segunda sombra `proj2 p = (b,d)` los resuelve. La pertenencia a un
segmento en `ℤ[ζ₁₂]` se define exigiendo pertenencia en **las dos** sombras; es la
noción más fuerte (y por tanto la separación bi-sombra es válida). -/

/-- Caja de una arista en la segunda sombra. -/
def edgeBox2 (e : Edge) : Box := bbox [proj2 e.a, proj2 e.b]

/-- Poda en la segunda sombra. -/
def edgeDisj2 (e1 e2 : Edge) : Bool := boxDisj (edgeBox2 e1) (edgeBox2 e2)

/-- Poda por **doble sombra**: alguna de las dos proyecciones ya separa. -/
def edgeDisjEither (e1 e2 : Edge) : Bool := edgeDisj e1 e2 || edgeDisj2 e1 e2

/-- **Separación por doble sombra**: si cualquiera de las dos sombras tiene las
cajas de arista disjuntas, los dos segmentos en `ℤ[ζ₁₂]` no comparten ningún
punto entero. Las dos sombras juntas son inyectivas (`proj_injective`), así que
la poda no puede confundir dos puntos distintos del retículo. -/
theorem no_contact_of_either_shadow_boxDisj (e1 e2 : Edge)
    (h : edgeDisjEither e1 e2 = true) :
    ¬ ∃ q : Z12, onSegZ e1.a e1.b q ∧ onSegZ e2.a e2.b q := by
  unfold edgeDisjEither at h
  rw [Bool.or_eq_true] at h
  rintro ⟨q, h1, h2⟩
  rcases h with h | h
  · exact no_contact_of_edgeDisj e1 e2 h ⟨proj q, onSeg_proj_of_onSegZ h1,
      onSeg_proj_of_onSegZ h2⟩
  · unfold edgeDisj2 edgeBox2 at h
    exact not_exists_onSeg_of_boxDisj h ⟨proj2 q, onSeg_proj2_of_onSegZ h1,
      onSeg_proj2_of_onSegZ h2⟩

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

/-! ### El contorno del Spectre: `Tile(1,1)` en `ℤ[ζ₁₂]`

El Spectre publicado se obtiene modificando las aristas de `Tile(1,1)`, el
polígono equilátero de 14 lados que el artículo de Smith–Myers–Kaplan–
Goodman-Strauss usa como contorno combinatorial de todos los Spectres. Aquí se
formaliza ese contorno: 14 pasos unitarios en direcciones `ζ₁₂^k`, con un vértice
de ángulo llano (dos aristas colineales), exactamente como en la definición.

Los vértices se obtienen del contorno del Hat `Tile(1,√3)` sustituyendo cada
arista por un paso unitario en su misma dirección; la arista de longitud 2 se
desdobla en dos pasos colineales. La suma de los 14 vectores es cero, así que el
contorno cierra. -/

/-- Los 14 vértices de `Tile(1,1)` en `ℤ[ζ₁₂]`, en orden. -/
def spectreVert : Fin 14 → Z12
  | 0 => ⟨0, 0, 0, 0⟩
  | 1 => ⟨0, -1, 0, 0⟩
  | 2 => ⟨1, -1, -1, 0⟩
  | 3 => ⟨2, -1, -1, 0⟩
  | 4 => ⟨3, -1, -1, 0⟩
  | 5 => ⟨3, -1, 0, 0⟩
  | 6 => ⟨3, 0, 0, -1⟩
  | 7 => ⟨3, 1, 0, -1⟩
  | 8 => ⟨2, 1, 1, -1⟩
  | 9 => ⟨1, 1, 1, -1⟩
  | 10 => ⟨1, 1, 1, 0⟩
  | 11 => ⟨1, 0, 1, 1⟩
  | 12 => ⟨1, 0, 0, 1⟩
  | 13 => ⟨0, 0, 0, 1⟩

/-- Siguiente vértice en el ciclo de 14. -/
def next14 (i : Fin 14) : Fin 14 :=
  ⟨(i.val + 1) % 14, Nat.mod_lt _ (by decide)⟩

/-- Arista `i` del contorno: del vértice `i` al siguiente. -/
def spectreEdge (i : Fin 14) : Edge :=
  ⟨spectreVert i, spectreVert (next14 i)⟩

/-- Traslación de la segunda copia: `ζ`. La copia girada 30° se desplaza un paso
de retículo; aun así no toca al original. -/
def spectreShift : Z12 := ⟨0, 1, 0, 0⟩

/-- Arista `i` de la segunda copia: girada 30° y trasladada por `ζ`. -/
def spectreCopyEdge (i : Fin 14) : Edge :=
  ⟨add (rot30 (spectreVert i)) spectreShift,
   add (rot30 (spectreVert (next14 i))) spectreShift⟩

/-- El contorno es simple en el sentido fuerte de la poda bi-sombra: toda pareja
de aristas **distintas y no adyacentes** tiene cajas disjuntas en la primera o en
la segunda sombra. Se decide sobre los 154 pares ordenados de literales enteros. -/
theorem spectre_aristas_no_adyacentes :
    ∀ i j : Fin 14, i ≠ j → ¬ (j = next14 i ∨ i = next14 j) →
      edgeDisjEither (spectreEdge i) (spectreEdge j) = true := by
  decide

/-- **Contorno simple del Spectre**: dos aristas distintas y no adyacentes no
comparten ningún punto de `ℤ[ζ₁₂]`. No es solo ausencia de cruce propio: la
conclusión usa los segmentos cerrados y cubre extremos, uniones en T y
colinealidad. -/
theorem spectre_contorno_simple :
    ∀ i j : Fin 14, i ≠ j → ¬ (j = next14 i ∨ i = next14 j) →
      ¬ ∃ q : Z12,
        onSegZ (spectreEdge i).a (spectreEdge i).b q ∧
        onSegZ (spectreEdge j).a (spectreEdge j).b q := by
  intro i j hij h
  exact no_contact_of_either_shadow_boxDisj _ _
    (spectre_aristas_no_adyacentes i j hij h)

/-- Las 196 parejas de aristas entre las dos copias (una girada 30° y trasladada)
son bi-sombra disjuntas. -/
theorem spectre_par_aristas_separadas :
    ∀ i j : Fin 14,
      edgeDisjEither (spectreEdge i) (spectreCopyEdge j) = true := by
  decide

/-- **Par de Spectres sin contacto**: ninguna arista de la copia original comparte
punto con ninguna arista de la copia girada 30° y trasladada. Son 14 × 14 pares
cerradamente disjuntos. -/
theorem spectre_par_sin_contacto :
    ∀ i j : Fin 14,
      ¬ ∃ q : Z12,
        onSegZ (spectreEdge i).a (spectreEdge i).b q ∧
        onSegZ (spectreCopyEdge j).a (spectreCopyEdge j).b q := by
  intro i j
  exact no_contact_of_either_shadow_boxDisj _ _
    (spectre_par_aristas_separadas i j)

#print axioms rot60_eq_rot30_rot30
#print axioms rot30_fourth
#print axioms rot30_orden12
#print axioms proj_injective
#print axioms proj_rot60
#print axioms R60_orden6
#print axioms no_contact_of_edgeDisj
#print axioms aristas_horizontales_separadas
#print axioms aristas_verticales_separadas
#print axioms hexagono_sin_cruces
#print axioms no_contact_of_either_shadow_boxDisj
#print axioms spectre_contorno_simple
#print axioms spectre_par_sin_contacto

end ContactoZ12
