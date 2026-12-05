import FormalizacionMonotile.Topologia.SistemaRaicesA2H23

/-!
# FusionPesosA2H24: completitud de `Q = 3`, fusion `A2` y color `Z/3`

H23 certifica que los seis pesos minimales `Q(a,c) = a^2 + a c + c^2 = 3`
tienen colores `(a+c) mod 3 = 1,1,1,2,2,2`.  Aqui se cierra ademas la
**completitud**: la identidad `(2a+c)^2 + 3c^2 = 4 Q(a,c)` acota `|c| <= 2`
y `|a| <= 2`, y la enumeracion finita deja exactamente esos seis puntos.
Partiendo el reticulo de pesos en

* `A` = colores `2` = `{(1,1),(1,-2),(-2,1)}`,
* `B` = colores `1` = `{(-1,2),(2,-1),(-1,-1)}`,

se verifica la fusion exacta, con multiplicidades y sin aproximaciones:

* `A + A`: 9 sumas = 6 pesos distintos de `B` (`Q = 3`) + 3 vectores
  distintos `2*A` (`Q = 12`);
* `A + B`: 9 sumas = 3 ceros + 6 raices distintas, cada una multiplicada
  por `3` (`Q = 9`).

La regla de color es la de `Z/3`: `2+2 = 1`, `2+1 = 0`, `1+1 = 2`.  Para la
frontera, un paso de peso `p` aporta `(p.1 + p.2) mod 3`; en un ciclo cerrado
las sumas de coordenadas son cero y el funcional lineal `(a+c)` desaparece,
luego el color total es `0 mod 3`.  Lean demuestra ese teorema general
(`conservacion`); Python certifica el censo concreto de los cuatro layouts.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace FusionPesosA2H24

open GiroEstabilidadH21

/-! ## 1. Completitud de `Q(a,c) = 3` -/

/-- `x^2 = x*x`, para no depender de `ring`. -/
theorem cuad (x : Int) : x ^ 2 = x * x := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

/-- Si `x*x <= 4` entonces `-2 <= x <= 2`. -/
theorem cota_lado (x : Int) (hx : x * x ≤ 4) : -2 ≤ x ∧ x ≤ 2 := by
  constructor
  · by_cases h : x < -2
    · have hx3 : x ≤ -3 := by omega
      have h3 : (3 : Int) ≤ -x := by omega
      have h9 : (9 : Int) ≤ (-x) * (-x) :=
        Int.mul_le_mul h3 h3 (by decide) (by omega)
      rw [Int.neg_mul_neg] at h9
      omega
    · omega
  · by_cases h : 2 < x
    · have hx3 : (3 : Int) ≤ x := by omega
      have h9 : (9 : Int) ≤ x * x :=
        Int.mul_le_mul hx3 hx3 (by omega) (by omega)
      omega
    · omega

/-- Cota exacta: toda solucion de `Q = 3` vive en `[-2,2] x [-2,2]`. -/
theorem cota (a c : Int) (h : Q a c = 3) :
    -2 ≤ a ∧ a ≤ 2 ∧ -2 ≤ c ∧ c ≤ 2 := by
  have hid : 4 * Q a c = (2 * a + c) ^ 2 + 3 * c ^ 2 := by grind [Q]
  have hidc : 4 * Q a c = (2 * c + a) ^ 2 + 3 * a ^ 2 := by grind [Q]
  have hsq : 0 ≤ (2 * a + c) ^ 2 := Int.sq_nonneg _
  have hsqa : 0 ≤ (2 * c + a) ^ 2 := Int.sq_nonneg _
  have hcc : c * c ≤ 4 := by
    have h1 : 3 * c ^ 2 ≤ 12 := by omega
    have h2 : c ^ 2 ≤ 4 := by omega
    rw [cuad] at h2
    exact h2
  have haa : a * a ≤ 4 := by
    have h1 : 3 * a ^ 2 ≤ 12 := by omega
    have h2 : a ^ 2 ≤ 4 := by omega
    rw [cuad] at h2
    exact h2
  have ha := cota_lado a haa
  have hc := cota_lado c hcc
  exact ⟨ha.1, ha.2, hc.1, hc.2⟩

/-- **Completitud**: las soluciones enteras de `Q = 3` son exactamente seis. -/
theorem pesos_completos (a c : Int) (h : Q a c = 3) :
    (a = 1 ∧ c = 1) ∨ (a = -1 ∧ c = 2) ∨ (a = 2 ∧ c = -1) ∨
    (a = -1 ∧ c = -1) ∨ (a = 1 ∧ c = -2) ∨ (a = -2 ∧ c = 1) := by
  obtain ⟨ha1, ha2, hc1, hc2⟩ := cota a c h
  have ha : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hc : c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
  first | decide | exact absurd h (by decide)

/-! ## 2. Los dos tripletes de color y la fusion -/

/-- Pesos de color `2`, el triplete `A`. -/
def A : List (Int × Int) := [(1, 1), (1, -2), (-2, 1)]

/-- Pesos de color `1`, el triplete `B`. -/
def B : List (Int × Int) := [(-1, 2), (2, -1), (-1, -1)]

/-- Las seis raices (unidades de Eisenstein). -/
def raices : List (Int × Int) :=
  [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

/-- Color `Z/3` de un peso: `(a + c) mod 3`. -/
def color (w : Int × Int) : Int := (w.1 + w.2) % 3

/-- Suma de Minkowski exacta de dos listas de pesos. -/
def sumas (X Y : List (Int × Int)) : List (Int × Int) :=
  X.flatMap (fun x => Y.map (fun y => (x.1 + y.1, x.2 + y.2)))

def AA : List (Int × Int) := sumas A A
def AB : List (Int × Int) := sumas A B

def q3 (s : Int × Int) : Bool := Q s.1 s.2 == 3
def q12 (s : Int × Int) : Bool := Q s.1 s.2 == 12
def cero (s : Int × Int) : Bool := s == (0, 0)
def tercio (s : Int × Int) : Int × Int := (s.1 / 3, s.2 / 3)

theorem A_tamano : A.length = 3 := by decide
theorem B_tamano : B.length = 3 := by decide
theorem A_colores : A.all (fun w => color w == 2) = true := by decide
theorem B_colores : B.all (fun w => color w == 1) = true := by decide
theorem A_norma : A.all (fun w => Q w.1 w.2 == 3) = true := by decide
theorem B_norma : B.all (fun w => Q w.1 w.2 == 3) = true := by decide

theorem A_B_particion :
    (A ++ B).eraseDups.length = 6 ∧
    (A ++ B).all (fun w => A.contains w || B.contains w) = true := by
  decide

theorem pesos_lista_color :
    ((A ++ B).map color) = [2, 2, 2, 1, 1, 1] := by decide

theorem AA_tamano : AA.length = 9 := by decide
theorem AA_q3 : (AA.filter q3).length = 6 := by decide
theorem AA_q12 : (AA.filter q12).length = 3 := by decide
theorem AA_solo : AA.all (fun s => q3 s || q12 s) = true := by decide

theorem AA_q3_igual_B :
    (AA.filter q3).length = 6 ∧
    (AA.filter q3).all (fun s => B.contains s) = true ∧
    B.all (fun s => (AA.filter q3).contains s) = true := by
  decide

theorem AA_q12_igual_2A :
    (AA.filter q12).length = 3 ∧
    (AA.filter q12).all
      (fun s => (A.map (fun w => (2 * w.1, 2 * w.2))).contains s) = true ∧
    (A.map (fun w => (2 * w.1, 2 * w.2))).all
      (fun s => (AA.filter q12).contains s) = true := by
  decide

theorem AA_color : AA.all (fun s => color s == 1) = true := by decide

theorem AB_tamano : AB.length = 9 := by decide
theorem AB_cero : (AB.filter cero).length = 3 := by decide
theorem AB_raices : (AB.filter (fun s => !cero s)).length = 6 := by decide

theorem AB_tercios :
    ((AB.filter (fun s => !cero s)).map tercio).all
      (fun r => raices.contains r) = true ∧
    raices.all (fun r => ((AB.filter (fun s => !cero s)).map tercio).contains r) = true := by
  decide

theorem AB_color : AB.all (fun s => cero s || color s == 0) = true := by decide

theorem AB_tres_raices :
    raices.all (fun r => AB.contains (3 * r.1, 3 * r.2)) = true := by decide

theorem regla_22 : (2 + 2) % 3 = (1 : Int) := by decide
theorem regla_21 : (2 + 1) % 3 = (0 : Int) := by decide
theorem regla_11 : (1 + 1) % 3 = (2 : Int) := by decide

/-! ## 3. Conservacion del color en ciclos cerrados -/

/-- La suma de los residuos modulo `3` coincide con la suma total modulo `3`. -/
theorem suma_mod (l : List Int) :
    (l.map (fun x => x % 3)).sum % 3 = l.sum % 3 := by
  induction l with
  | nil => rfl
  | cons x t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Int.add_emod]
      simp only [Int.emod_emod]
      rw [ih]
      rw [← Int.add_emod]

/-- El funcional `a + c` es aditivo sobre una lista de pasos. -/
theorem suma_coords (pasos : List (Int × Int)) :
    (pasos.map (fun p => p.1 + p.2)).sum
      = (pasos.map (fun p => p.1)).sum + (pasos.map (fun p => p.2)).sum := by
  induction pasos with
  | nil => rfl
  | cons p t ih =>
      simp only [List.map_cons, List.sum_cons]
      omega

/-- **Conservacion**: si un ciclo cierra en ambas coordenadas, el color suma
`0 mod 3`.  No se usa ninguna hipotesis sobre el tamano del ciclo. -/
theorem conservacion (pasos : List (Int × Int))
    (hx : (pasos.map (fun p => p.1)).sum = 0)
    (hy : (pasos.map (fun p => p.2)).sum = 0) :
    (pasos.map (fun p => (p.1 + p.2) % 3)).sum % 3 = 0 := by
  have h := suma_mod (pasos.map (fun p => p.1 + p.2))
  rw [List.map_map] at h
  simp only [Function.comp_def] at h
  rw [h, suma_coords pasos, hx, hy]
  rfl

/-! ## 4. Censo de color de los cuatro layouts (datos de Python) -/

theorem h14_censo : (95 : Int) + 36 + 36 = 167 := by decide
theorem h15_censo : (98 : Int) + 38 + 38 = 174 := by decide
theorem limpio_censo : (93 : Int) + 35 + 35 = 163 := by decide
theorem corona_censo : (263 : Int) + 84 + 84 = 431 := by decide

theorem h14_color : (36 + 2 * 36) % 3 = (0 : Int) := by decide
theorem h15_color : (38 + 2 * 38) % 3 = (0 : Int) := by decide
theorem limpio_color : (35 + 2 * 35) % 3 = (0 : Int) := by decide
theorem corona_color : (84 + 2 * 84) % 3 = (0 : Int) := by decide

theorem total_raices : (95 : Int) + 98 + 93 + 263 = 549 := by decide
theorem total_pesos : (72 : Int) + 76 + 70 + 168 = 386 := by decide
theorem total_frontera : (935 : Int) = 549 + 386 := by decide
theorem total_color : (193 + 2 * 193) % 3 = (0 : Int) := by decide

#print axioms pesos_completos
#print axioms pesos_lista_color
#print axioms AA_q3_igual_B
#print axioms AA_q12_igual_2A
#print axioms AB_tercios
#print axioms AB_tres_raices
#print axioms conservacion
#print axioms total_frontera

end FusionPesosA2H24
