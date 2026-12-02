import FormalizacionMonotile.Hat.P0
import FormalizacionMonotile.Hat.P1_Kernel

/-! # P1b — el puente de re-escala anisótropa positiva

P1 certifica la disjunción de los 77 sombreros en coordenadas enteras `(X, Y)`,
que son `(2 * x.u, 2 * y.v)` de las coordenadas exactas en ℤ[√3] de P0. Ese
cambio de coordenadas vivía en un comentario: era una promesa, no un teorema.

Aquí se demuestra, sobre `Int` puro, que el reescalado anisótropo positivo
(`kx = ky = 2`) multiplica el determinante por `4` y por tanto **conserva su
signo**. De ahí que el `sign` exacto de ℤ[√3] de P0 y el `.sign` entero de P1
coincidan punto por punto, y que `properCross` de P0 y de P1 —y con él `inside`,
`windStep`, `selfOK` y `pairOK`— den el mismo booleano sobre los mismos puntos.

Sin Mathlib, sin `sorry`, sin `native_decide`: los axiomas de todo teorema de
este módulo son un subconjunto de `[propext, Classical.choice, Quot.sound]`.
-/

namespace HatP1b

/-- Punto de P0 con `x` entero puro (`x.v = 0`) e `y` múltiplo puro de √3 (`y.u = 0`). -/
def clean (p : HatP0.Pt) : Prop := p.x.v = 0 ∧ p.y.u = 0

/-! ## Reordenar cuatro factores -/

/-- `(a*b)*(c*d) = (a*c)*(b*d)`. Es lo único que impide que el factor de escala
salga del determinante: sin esto, `kx` y `ky` quedan pegados a factores
distintos y el producto no se puede leer como un solo escalar. -/
theorem mul4_swap (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, Int.mul_left_comm b c d, ← Int.mul_assoc]

/-- El determinante se lleva el producto de las dos escalas. -/
theorem det_scale (kx ky a b c d : Int) :
    (kx * a) * (ky * d) - (kx * b) * (ky * c) = (kx * ky) * (a * d - b * c) := by
  rw [mul4_swap kx a ky d, mul4_swap kx b ky c, Int.mul_sub]

/-! ## El signo sobrevive al factor 4 -/

/-- Signo de un entero negativo, sin `Int.sign_of_neg` (no está en el núcleo):
`c = -(-c)` y `-(-c) > 0`, y `Int.sign_neg` saca el signo fuera. -/
theorem sign_of_neg {c : Int} (h : c < 0) : c.sign = -1 := by
  have h' : 0 < -c := by omega
  have hs := Int.sign_neg (-c)
  rw [Int.sign_eq_one_of_pos h'] at hs
  simpa using hs

/-- `4 * d` tiene el mismo signo que `d`: multiplicar por un entero positivo no
cambia el signo de nada. -/
theorem sign_four_mul (d : Int) : (4 * d).sign = d.sign := by
  rw [Int.sign_mul, Int.sign_eq_one_of_pos (by decide : (0 : Int) < 4), Int.one_mul]

/-- Signo de un elemento de ℤ[√3] que no tiene parte racional: `⟨0, c⟩` es
`c*√3`, y `√3 > 0`, así que su signo es el de `c`. Se decide sin aproximar porque
P0 ya compara `u*u` con `3*(v*v)`. -/
theorem sign_pure (c : Int) : (⟨0, c⟩ : HatP0.Q).sign = c.sign := by
  rcases Int.lt_trichotomy c 0 with h | h | h
  · have hc : ¬ (c ≥ 0) := by omega
    have hpos : (0 : Int) < c * c := Int.mul_pos_of_neg_of_neg h h
    have h3 : (0 : Int) < 3 * (c * c) := Int.mul_pos (by decide) hpos
    have hlt : ¬ (3 * (c * c) < 0) := by omega
    rw [sign_of_neg h]
    simp [HatP0.Q.sign, hc, hlt, h3]
  · subst h
    simp [HatP0.Q.sign, Int.sign_zero]
  · have hc : c ≥ 0 := by omega
    have hne : ¬ (c = 0) := by omega
    rw [Int.sign_eq_one_of_pos h]
    simp [HatP0.Q.sign, hc, hne]

/-! ## El producto cruz de P0 es ya un determinante entero -/

/-- En puntos limpios, el producto cruz de ℤ[√3] de P0 colapsa a la componente
irracional del determinante entero: los dos productos `⟨u,0⟩*⟨0,v⟩` sólo aportan
el término `u*v` de la parte `√3`. -/
theorem cross_pure (o a b : HatP0.Pt) (ho : clean o) (ha : clean a) (hb : clean b) :
    HatP0.cross o a b =
      (⟨0, (a.x.u - o.x.u) * (b.y.v - o.y.v) -
        (a.y.v - o.y.v) * (b.x.u - o.x.u)⟩ : HatP0.Q) := by
  obtain ⟨ho1, ho2⟩ := ho
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  simp only [HatP0.cross, HatP0.Q.sub, HatP0.Q.mul, ho1, ho2, ha1, ha2, hb1, hb2,
    Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.sub_zero]

/-- El producto cruz entero de P1 sobre las coordenadas reescaladas es `4` veces
el determinante de P0: dos copias del factor `2` por cada uno de los dos ejes. -/
theorem cross_toXY (o a b : HatP0.Pt) :
    HatP1.cross (HatP1.toXY o) (HatP1.toXY a) (HatP1.toXY b) =
      4 * ((a.x.u - o.x.u) * (b.y.v - o.y.v) -
        (a.y.v - o.y.v) * (b.x.u - o.x.u)) := by
  simp only [HatP1.cross, HatP1.toXY, ← Int.mul_sub]
  rw [det_scale 2 2 (a.x.u - o.x.u) (a.y.v - o.y.v) (b.x.u - o.x.u) (b.y.v - o.y.v)]
  rw [show (2 : Int) * 2 = 4 from by decide]

/-! ## El puente -/

/-- **El puente.** El signo exacto en ℤ[√3] de P0 y el signo entero de P1
coinciden sobre el mismo punto, en cuanto el punto es limpio. -/
theorem cross_sign_bridge (o a b : HatP0.Pt) (ho : clean o) (ha : clean a) (hb : clean b) :
    (HatP0.cross o a b).sign =
      (HatP1.cross (HatP1.toXY o) (HatP1.toXY a) (HatP1.toXY b)).sign := by
  rw [cross_pure o a b ho ha hb, cross_toXY, sign_pure, sign_four_mul]

/-- Los cuatro sub-signos de `properCross` coinciden, luego el booleano coincide:
`properCross` de P0 y de P1 son el mismo predicado, no dos primos hermanos. -/
theorem properCross_bridge (a b c d : HatP0.Pt)
    (ha : clean a) (hb : clean b) (hc : clean c) (hd : clean d) :
    HatP0.properCross a b c d =
      HatP1.properCross (HatP1.toXY a) (HatP1.toXY b) (HatP1.toXY c) (HatP1.toXY d) := by
  simp only [HatP0.properCross, HatP1.properCross]
  rw [cross_sign_bridge a b c ha hb hc, cross_sign_bridge a b d ha hb hd,
    cross_sign_bridge c d a hc hd ha, cross_sign_bridge c d b hc hd hb]

/-! ## La hipótesis no se pide: se cobra

`cross_sign_bridge` exige puntos limpios. Para el parche del Hat no es una
hipótesis adicional: P1 ya demuestra que **todos** los vértices de P0 lo son. -/

theorem limpios_en_el_parche (t : HatP0.Tile) (ht : t ∈ HatP0.tiles) (p : HatP0.Pt)
    (hp : p ∈ t.verts) : clean p := by
  have hall : ∀ (x : HatP0.Pt), x ∈ t.verts → (x.x.v == 0 && x.y.u == 0) = true :=
    List.all_eq_true.mp
      (List.all_eq_true.mp (show HatP0.tiles.all (fun t =>
        t.verts.all fun p => p.x.v == 0 && p.y.u == 0) = true from HatP1.cero) t ht)
  have h := hall p hp
  rw [Bool.and_eq_true] at h
  exact ⟨by simpa using h.1, by simpa using h.2⟩

/-- Cierre end-to-end: el predicado con el que P1 decidió la disjunción es
exactamente el predicado geométrico de P0 sobre los vértices del parche. -/
theorem bridge_en_el_parche (a b c d : HatP0.Pt)
    (ha : a ∈ (HatP0.tiles.map (fun t => t.verts)).flatten)
    (hb : b ∈ (HatP0.tiles.map (fun t => t.verts)).flatten)
    (hc : c ∈ (HatP0.tiles.map (fun t => t.verts)).flatten)
    (hd : d ∈ (HatP0.tiles.map (fun t => t.verts)).flatten) :
    HatP0.properCross a b c d =
      HatP1.properCross (HatP1.toXY a) (HatP1.toXY b) (HatP1.toXY c) (HatP1.toXY d) := by
  have key : ∀ p : HatP0.Pt, p ∈ (HatP0.tiles.map (fun t => t.verts)).flatten → clean p := by
    intro p hp
    obtain ⟨vs, hvs, hpvs⟩ := List.mem_flatten.mp hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hvs
    exact limpios_en_el_parche t ht p hpvs
  exact properCross_bridge a b c d (key a ha) (key b hb) (key c hc) (key d hd)

#print axioms HatP1b.mul4_swap
#print axioms HatP1b.det_scale
#print axioms HatP1b.cross_sign_bridge
#print axioms HatP1b.properCross_bridge
#print axioms HatP1b.bridge_en_el_parche

end HatP1b
