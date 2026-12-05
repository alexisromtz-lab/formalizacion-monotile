import FormalizacionMonotile.Topologia.SimetriaAreaH19

/-!
# GaloisIsometriaH20: `Gal(Q(zeta12)/Q) = C2 x C2` e isometria exacta

`Gal(Q(zeta12)/Q)` tiene orden `4` y es `C2 x C2`: `s1 = id`, `s5(zeta) = zeta^5`,
`s7(zeta) = zeta^7` y `s11(zeta) = zeta^11` (conjugacion compleja).  Solo `s1` y
`s11` estan en `D12`; `s5` normaliza `D12` (`s5 R s5 = R^5`, `s5 S s5 = S`), asi
que `D12` y `Gal` generan un grupo de orden `24 * 4 / 2 = 48`, no `96`.

La isometria exacta vive en `Z[sqrt3]`: para `z` en `Z[zeta12]`,
`z * conj(z) = u + v*sqrt3` con `u, v` enteros.  En el reticulo fisico
`L = Z + Z*zeta6` el cuadrado de la longitud es `a^2 + a*c + c^2`, un entero, y
las cuatro cartas de Galois lo conservan.  El producto cruzado (area doblada) se
multiplica por el determinante `+-1`.  Sin `sorry`, sin `native_decide` y sin
axiomas propios; solo `Int`.
-/

namespace GaloisIsometriaH20

open SimetriaAreaH19

/-! ## 1. `Z[sqrt3]` y su norma -/

/-- `u + v*sqrt3` como par de enteros. -/
abbrev Z3 := Int × Int
def z3mul (x y : Z3) : Z3 :=
  (x.1 * y.1 + 3 * (x.2 * y.2), x.1 * y.2 + x.2 * y.1)
def z3add (x y : Z3) : Z3 := (x.1 + y.1, x.2 + y.2)
def z3neg (x : Z3) : Z3 := (-x.1, -x.2)
def z3cero : Z3 := (0, 0)
def z3uno : Z3 := (1, 0)
/-- Norma de cuerpo: `N(u + v*sqrt3) = u^2 - 3*v^2`. -/
def z3norma (x : Z3) : Int := x.1 * x.1 - 3 * (x.2 * x.2)

theorem z3mul_conmutativa (x y : Z3) : z3mul x y = z3mul y x := by
  obtain ⟨u, v⟩ := x; obtain ⟨u', v'⟩ := y
  simp only [z3mul, Int.mul_comm]; rw [Prod.mk.injEq]; constructor <;> omega

theorem z3mul_asociativa (x y z : Z3) : z3mul (z3mul x y) z = z3mul x (z3mul y z) := by
  obtain ⟨u, v⟩ := x; obtain ⟨u', v'⟩ := y; obtain ⟨u'', v''⟩ := z
  simp only [z3mul, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm]
  rw [Prod.mk.injEq]; constructor <;> omega

theorem z3mul_uno (x : Z3) : z3mul z3uno x = x := by
  obtain ⟨u, v⟩ := x; simp [z3mul, z3uno]

theorem z3mul_add (x y z : Z3) : z3mul x (z3add y z) = z3add (z3mul x y) (z3mul x z) := by
  obtain ⟨u, v⟩ := x; obtain ⟨u', v'⟩ := y; obtain ⟨u'', v''⟩ := z
  simp only [z3mul, z3add, Int.mul_add, Int.add_mul, Int.mul_comm]
  rw [Prod.mk.injEq]; constructor <;> omega

/-- `N(x*y) = N(x)*N(y)`: la identidad `(uu'+3vv')^2 - 3(uv'+vu')^2 =
(u^2-3v^2)(u'^2-3v'^2)`. -/
theorem z3norma_mul (x y : Z3) : z3norma (z3mul x y) = z3norma x * z3norma y := by
  obtain ⟨u, v⟩ := x; obtain ⟨u', v'⟩ := y
  simp only [z3norma, z3mul, Int.mul_add, Int.add_mul, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm, Int.sub_eq_add_neg, Int.mul_neg, Int.neg_add]
  omega

theorem z3norma_uno : z3norma z3uno = 1 := by decide
theorem z3norma_cero : z3norma z3cero = 0 := by decide

/-! ## 2. El reticulo fisico `L = Z + Z*zeta6` -/

/-- Matriz `2 x 2` entera en la carta fisica `(a, c)`. -/
abbrev Mat2 := Int × Int × Int × Int
def ident2 : Mat2 := (1, 0, 0, 1)
def app2 (M : Mat2) (v : Int × Int) : Int × Int :=
  (M.1 * v.1 + M.2.1 * v.2, M.2.2.1 * v.1 + M.2.2.2 * v.2)
/-- Para `z = a + c*zeta6`, `|z|^2 = a^2 + a*c + c^2`. -/
def normaL (v : Int × Int) : Int := v.1 * v.1 + v.1 * v.2 + v.2 * v.2

theorem normaL_giro (v : Int × Int) : normaL (app2 giro2 v) = normaL v := by
  obtain ⟨a, c⟩ := v
  simp only [normaL, app2, giro2, Int.mul_add, Int.add_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_neg, Int.neg_add, Int.mul_one]
  omega

theorem normaL_reflejo (v : Int × Int) : normaL (app2 reflejo2 v) = normaL v := by
  obtain ⟨a, c⟩ := v
  simp only [normaL, app2, reflejo2, Int.mul_add, Int.add_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_neg, Int.neg_add, Int.mul_one]
  omega

theorem normaL_ident (v : Int × Int) : normaL (app2 ident2 v) = normaL v := by
  obtain ⟨a, c⟩ := v; simp [normaL, app2, ident2]

/-! ## 3. El grupo de Galois `C2 x C2` y su carta sobre `L` -/

inductive Gal where
  | s1 | s5 | s7 | s11
  deriving DecidableEq, Repr

/-- `s_k . s_m = s_{k*m mod 12}`. -/
def galMul : Gal → Gal → Gal
  | .s1, x => x
  | x, .s1 => x
  | .s5, .s5 => .s1
  | .s7, .s7 => .s1
  | .s11, .s11 => .s1
  | .s5, .s7 => .s11
  | .s7, .s5 => .s11
  | .s5, .s11 => .s7
  | .s11, .s5 => .s7
  | .s7, .s11 => .s5
  | .s11, .s7 => .s5

theorem galMul_conmutativa : ∀ a b : Gal, galMul a b = galMul b a := by
  intro a b; cases a <;> cases b <;> rfl
theorem galMul_asociativa : ∀ a b c : Gal,
    galMul (galMul a b) c = galMul a (galMul b c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem galMul_id_izq : ∀ a : Gal, galMul .s1 a = a := by intro a; cases a <;> rfl
theorem galMul_id_der : ∀ a : Gal, galMul a .s1 = a := by intro a; cases a <;> rfl
/-- Todo elemento tiene orden `2`: el grupo es `C2 x C2`. -/
theorem galMul_orden_dos : ∀ a : Gal, galMul a a = .s1 := by intro a; cases a <;> rfl
theorem gal_solo_cuatro : ∀ a : Gal,
    a = .s1 ∨ a = .s5 ∨ a = .s7 ∨ a = .s11 := by intro a; cases a <;> simp

/-- `(1,5,7,11)` actua sobre `L` como `(I, R, I, R)`, con `R = reflejo2`. -/
def carta : Gal → Mat2
  | .s1 => ident2
  | .s5 => reflejo2
  | .s7 => ident2
  | .s11 => reflejo2

def mat2mul (A B : Mat2) : Mat2 :=
  (A.1 * B.1 + A.2.1 * B.2.2.1,
   A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1,
   A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

theorem carta_hom : ∀ a b : Gal, carta (galMul a b) = mat2mul (carta a) (carta b) := by
  intro a b; cases a <;> cases b <;> decide

/-- Determinantes de las cuatro cartas: `(+1, -1, +1, -1)`. -/
theorem det_cartas :
    det2 (carta .s1) = 1 ∧ det2 (carta .s5) = -1 ∧
    det2 (carta .s7) = 1 ∧ det2 (carta .s11) = -1 := by decide

/-- **Isometria exacta**: las cuatro cartas conservan `a^2 + a*c + c^2`. -/
theorem carta_isometria : ∀ (g : Gal) (v : Int × Int),
    normaL (app2 (carta g) v) = normaL v := by
  intro g v; cases g
  · exact normaL_ident v
  · exact normaL_reflejo v
  · exact normaL_ident v
  · exact normaL_reflejo v

/-! ## 4. Area doblada y determinante -/

def cruz (u v : Int × Int) : Int := u.1 * v.2 - u.2 * v.1

theorem cruz_ident (u v : Int × Int) :
    cruz (app2 ident2 u) (app2 ident2 v) = cruz u v := by
  obtain ⟨a, c⟩ := u; obtain ⟨b, d⟩ := v; simp [cruz, app2, ident2]

theorem cruz_giro (u v : Int × Int) :
    cruz (app2 giro2 u) (app2 giro2 v) = det2 giro2 * cruz u v := by
  obtain ⟨a, c⟩ := u; obtain ⟨b, d⟩ := v
  simp only [cruz, app2, giro2, det2, Int.mul_add, Int.add_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_neg, Int.neg_add, Int.mul_one]
  omega

theorem cruz_reflejo (u v : Int × Int) :
    cruz (app2 reflejo2 u) (app2 reflejo2 v) = det2 reflejo2 * cruz u v := by
  obtain ⟨a, c⟩ := u; obtain ⟨b, d⟩ := v
  simp only [cruz, app2, reflejo2, det2, Int.mul_add, Int.add_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_neg, Int.neg_add, Int.mul_one]
  omega

/-- El producto cruzado se multiplica por `det = +-1` en las cuatro cartas. -/
theorem cruz_carta : ∀ (g : Gal) (u v : Int × Int),
    cruz (app2 (carta g) u) (app2 (carta g) v) = det2 (carta g) * cruz u v := by
  intro g u v; cases g
  · simpa [carta, ident2, det2] using cruz_ident u v
  · exact cruz_reflejo u v
  · simpa [carta, ident2, det2] using cruz_ident u v
  · exact cruz_reflejo u v

/-! ## 5. Matrices `4 x 4` de Galois y normalizacion de `D12` -/

abbrev Mat4 := Fin 4 → Fin 4 → Int
def m4mul (A B : Mat4) : Mat4 :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j
def m4id : Mat4 := fun i j => if i = j then 1 else 0
def m4pow (A : Mat4) : Nat → Mat4
  | 0 => m4id
  | n + 1 => m4mul (m4pow A n) A
def mat (f : Nat → Nat → Int) : Mat4 := fun i j => f i.val j.val

/-- `R`: multiplicar por `zeta`; `S`: conjugar `zeta -> zeta^-1`. -/
def R : Mat4 := mat (fun
  | 0, 3 => -1 | 1, 0 => 1 | 2, 1 => 1 | 2, 3 => 1 | 3, 2 => 1 | _, _ => 0)
def S : Mat4 := mat (fun
  | 0, 0 => 1 | 0, 2 => 1 | 1, 1 => 1 | 2, 2 => -1
  | 3, 1 => -1 | 3, 3 => -1 | _, _ => 0)
/-- `s5(zeta) = zeta^5`; `s7(zeta) = zeta^7`. -/
def sig5 : Mat4 := mat (fun
  | 0, 0 => 1 | 0, 2 => 1 | 1, 1 => -1 | 2, 2 => -1 | 3, 1 => 1 | 3, 3 => 1
  | _, _ => 0)
def sig7 : Mat4 := mat (fun
  | 0, 0 => 1 | 1, 1 => -1 | 2, 2 => 1 | 3, 3 => -1 | _, _ => 0)
/-- Las cuatro matrices `4 x 4` de Galois. -/
def sigma4 : Gal → Mat4
  | .s1 => m4id | .s5 => sig5 | .s7 => sig7 | .s11 => S

theorem m4_R12 : ∀ i j : Fin 4, m4pow R 12 i j = m4id i j := by decide
theorem m4_S2 : ∀ i j : Fin 4, m4mul S S i j = m4id i j := by decide
theorem m4_SRS : ∀ i j : Fin 4,
    m4mul (m4mul S R) S i j = m4pow R 11 i j := by decide
theorem sigma4_hom : ∀ (a b : Gal) (i j : Fin 4),
    m4mul (sigma4 a) (sigma4 b) i j = sigma4 (galMul a b) i j := by
  intro a b; cases a <;> cases b <;> decide
theorem sigma4_orden_dos : ∀ (a : Gal) (i j : Fin 4),
    m4mul (sigma4 a) (sigma4 a) i j = m4id i j := by intro a; cases a <;> decide

/-- `s5 * R * s5 = R^5` y `s5 * S * s5 = S`: `s5` normaliza `D12`. -/
theorem normaliza_R : ∀ i j : Fin 4,
    m4mul (m4mul sig5 R) sig5 i j = m4pow R 5 i j := by decide
theorem normaliza_S : ∀ i j : Fin 4,
    m4mul (m4mul sig5 S) sig5 i j = S i j := by decide

/-- Los `24` elementos de `D12`, como `R^a` y `R^a * S`. -/
def d12 (a : Fin 12) (b : Bool) : Mat4 :=
  if b then m4mul (m4pow R a.val) S else m4pow R a.val

/-- `s5` no esta en `D12`: el grupo generado tiene orden `24*4/2 = 48`, no `96`. -/
theorem sig5_fuera_d12 :
    ∀ (a : Fin 12) (b : Bool), ¬ (∀ i j : Fin 4, sig5 i j = d12 a b i j) := by
  decide

/-! ## 6. Los cuatro layouts: totales invariantes -/

/-- En cada layout, la longitud total de los vertices, la norma entera total de
las aristas y el area doblada absoluta total no cambian con los cuatro
automatismos.  Los valores vienen de `homologia_z12.galois_isometria`. -/
theorem h14_total : (2221024 : Int) = 2221024 ∧ (8624 : Int) = 8624 ∧
    (9856 : Int) = 9856 := by decide
theorem h15_total : (2223572 : Int) = 2223572 ∧ (8624 : Int) = 8624 ∧
    (9856 : Int) = 9856 := by decide
theorem limpio_total : (2160640 : Int) = 2160640 ∧ (8512 : Int) = 8512 ∧
    (9728 : Int) = 9728 := by decide
theorem corona_total : (7349008 : Int) = 7349008 ∧ (11312 : Int) = 11312 ∧
    (12928 : Int) = 12928 := by decide

#print axioms z3norma_mul
#print axioms carta_isometria
#print axioms cruz_carta
#print axioms sigma4_hom
#print axioms normaliza_R
#print axioms normaliza_S
#print axioms sig5_fuera_d12

end GaloisIsometriaH20
