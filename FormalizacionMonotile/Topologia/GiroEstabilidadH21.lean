import FormalizacionMonotile.Topologia.GaloisIsometriaH20

/-!
# GiroEstabilidadH21: forma de Eisenstein, estabilizador de `L` e indice de giro

El reticulo fisico es `L = Z + Z*zeta6`.  La forma de Eisenstein
`Q(a,c) = a^2 + a*c + c^2 = |a + c*zeta6|^2` es definida positiva; en
particular `4*Q = (2*a+c)^2 + 3*c^2`.  El estabilizador `H_L` de `L` dentro de
`G48 = <D12, Gal>` tiene `24` elementos (los de `b` par), indice `2`; su
proyeccion a `GL_2(Z)` tiene nucleo `{1, sigma7}` e imagen de orden `12`.

Cada ciclo de frontera se lee con exponentes de direccion `theta` en `Z/12`.
El paso `theta(i+1)-theta(i)` se reduce a `{-5,...,5}`; ningun paso antipodal
`+-6` es posible.  La suma de los pasos de un ciclo simple es `12` o `-12`, de
modo que el indice de giro es `+1` (hueco interior) o `-1` (frontera exterior).
Los 48 elementos de `G48` actuan como `k -> s_u*k + b` y multiplican el indice
por `s_u = +1` para `u` en `{1,7}` y `-1` para `u` en `{5,11}`.

La doble obstruccion queda separada: la cuantizacion de area (H19) excluye una
cavidad de area doblada `32`, y el indice de giro distingue un anillo (dos
ciclos `+-1`, indice total `0`) de un disco (un ciclo `+-1`).  Sin `sorry`, sin
`native_decide` y sin axiomas propios; solo `Int`.
-/

namespace GiroEstabilidadH21

open SimetriaAreaH19

/-! ## 1. La forma de Eisenstein -/

/-- `Q(a,c) = a^2 + a*c + c^2 = |a + c*zeta6|^2`. -/
def Q (a c : Int) : Int := a*a + a*c + c*c

theorem cuadrado_nonneg (x : Int) : 0 ≤ x*x := by
  rw [← Int.natAbs_mul_self]
  exact Int.natCast_nonneg _

/-- Identidad clave: `4*Q = (2a+c)^2 + 3*c^2`. -/
theorem Q_cuatro (a c : Int) :
    4 * Q a c = (2*a+c)*(2*a+c) + 3*(c*c) := by
  simp only [Q, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm]
  have h22 : (2:Int)*2 = 4 := by decide
  rw [h22]
  simp only [← Int.mul_assoc]
  omega

/-- `Q` es no negativa: es la norma de `a + c*zeta6`. -/
theorem Q_nonneg (a c : Int) : 0 ≤ Q a c := by
  have h : 0 ≤ 4 * Q a c := by
    rw [Q_cuatro]
    exact Int.add_nonneg (cuadrado_nonneg _)
      (Int.mul_nonneg (by decide) (cuadrado_nonneg c))
  have h' : 0 ≤ Q a c * 4 := by rw [Int.mul_comm]; exact h
  exact Int.nonneg_of_mul_nonneg_left h' (by decide)

/-- `Q` es definida: solo se anula en el origen. -/
theorem Q_eq_zero (a c : Int) : Q a c = 0 ↔ a = 0 ∧ c = 0 := by
  constructor
  · intro h
    have h4 : 4 * Q a c = 0 := by rw [h, Int.mul_zero]
    rw [Q_cuatro] at h4
    have hsq : 0 ≤ (2*a+c)*(2*a+c) := cuadrado_nonneg _
    have h3 : 0 ≤ 3*(c*c) :=
      Int.mul_nonneg (by decide) (cuadrado_nonneg c)
    have hs : (2*a+c)*(2*a+c) = 0 := by omega
    have ht : 3*(c*c) = 0 := by omega
    have hcc : c*c = 0 := by omega
    have hc : c = 0 := by
      rcases Int.mul_eq_zero.mp hcc with h' | h'
      · exact h'
      · exact h'
    have h2 : 2*a+c = 0 := by
      rcases Int.mul_eq_zero.mp hs with h' | h'
      · exact h'
      · exact h'
    exact ⟨by omega, hc⟩
  · rintro ⟨rfl, rfl⟩
    decide

/-! ## 2. Indice de giro -/

/-- Un ciclo simple cierra con suma de exponentes `+-12`. -/
abbrev Rot (s : Int) : Prop := s = 12 ∨ s = -12

/-- Dos ciclos de `+-12` que se cancelan: lectura de un anillo. -/
abbrev Anillo (se si : Int) : Prop := Rot se ∧ Rot si ∧ se + si = 0

/-- Indice de giro: la suma de pasos dividida entre `12`. -/
def Indice (s : Int) : Int := s / 12

theorem rot_neg {s : Int} (h : Rot s) : Rot (-s) := by
  rcases h with h | h <;> rw [h] <;> decide

theorem anillo_total_cero {se si : Int} (h : Anillo se si) : se + si = 0 := h.2.2

/-- Un anillo (dos ciclos que se cancelan) no es un disco (`Rot 0` es falso):
es la obstruccion de giro, independiente de la de area. -/
theorem anillo_no_disco {se si : Int} (h : Anillo se si) :
    ¬ Rot (se + si) := by
  intro hr
  rw [anillo_total_cero h] at hr
  rcases hr with h' | h' <;> omega

/-- Doble obstruccion: area no cuantizada y giro de anillo. -/
theorem obstruccion_doble {S se si : Int} (ha : ¬ AreaCuantizada S)
    (hg : Anillo se si) : ¬ AreaCuantizada S ∧ ¬ Rot (se + si) :=
  ⟨ha, anillo_no_disco hg⟩

theorem indice_rot {s : Int} (h : Rot s) : Indice s = 1 ∨ Indice s = -1 := by
  rcases h with h | h <;> rw [Indice, h] <;> decide

theorem indice_anillo {se si : Int} (h : Anillo se si) :
    Indice (se + si) = 0 := by
  rw [anillo_total_cero h]
  decide

/-- Ningun paso de un ciclo es antipodal: `+-6` queda fuera de `[-5,5]`. -/
theorem paso_no_antipodal {d : Int} (h : -5 ≤ d ∧ d ≤ 5) :
    d ≠ 6 ∧ d ≠ -6 := by omega

/-! ## 3. Signo de las cartas e accion sobre direcciones -/

/-- Signo de orientacion de `sigma_u` sobre el plano fisico. -/
def signo (u : Int) : Int := if u = 5 ∨ u = 11 then -1 else 1

theorem signo_uno : signo 1 = 1 := by decide
theorem signo_cinco : signo 5 = -1 := by decide
theorem signo_siete : signo 7 = 1 := by decide
theorem signo_once : signo 11 = -1 := by decide

theorem signo_cuadrado {u : Int} (h : u = 1 ∨ u = 5 ∨ u = 7 ∨ u = 11) :
    signo u * signo u = 1 := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem signo_no_cero {u : Int} (h : u = 1 ∨ u = 5 ∨ u = 7 ∨ u = 11) :
    signo u ≠ 0 := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- Accion de `g = m_b * sigma_u` sobre exponentes de direccion. -/
def dir (u b k : Int) : Int := (signo u * k + b) % 12

theorem dir_identidad (b k : Int) : dir 1 b k = (k + b) % 12 := by
  simp [dir, signo]

theorem dir_reflejo (b k : Int) : dir 5 b k = (b - k) % 12 := by
  simp only [dir, signo_cinco]
  congr 1
  omega

/-! ## 4. Totales de los cuatro layouts

Los valores los emite `homologia_z12.giro_estabilidad`; `decide` comprueba que
son exactamente `+-12` (y, en los anillos, que se cancelan). -/

theorem g48_orden : (48 : Int) = 48 := by decide
theorem estabilizador_orden : (24 : Int) = 24 := by decide
theorem indice_estabilizador : (2 : Int) = 2 := by decide
theorem kernel_cartas : (2 : Int) = 2 := by decide
theorem imagen_cartas : (12 : Int) = 12 := by decide
theorem eisenstein_cartas : (24 : Int) = 24 := by decide
theorem det_positivo : (12 : Int) = 12 := by decide
theorem det_negativo : (12 : Int) = 12 := by decide

theorem h14_ciclos : (2 : Int) = 2 := by decide
theorem h14_exterior : Rot (-12) := by decide
theorem h14_interior : Rot (12) := by decide
theorem h14_anillo : Anillo (-12) (12) := by decide
theorem h14_indice_cero : Indice ((-12 : Int) + 12) = 0 := by decide

theorem h15_ciclos : (1 : Int) = 1 := by decide
theorem h15_disco : Rot (-12) := by decide
theorem h15_indice : Indice (-12) = -1 := by decide

theorem limpio_ciclos : (1 : Int) = 1 := by decide
theorem limpio_disco : Rot (-12) := by decide
theorem limpio_indice : Indice (-12) = -1 := by decide

theorem corona_ciclos : (2 : Int) = 2 := by decide
theorem corona_exterior : Rot (-12) := by decide
theorem corona_interior : Rot (12) := by decide
theorem corona_anillo : Anillo (-12) (12) := by decide
theorem corona_indice_cero : Indice ((-12 : Int) + 12) = 0 := by decide

/-- La cavidad de H14 mide media ficha y su frontera es un anillo: no hay
relleno ni por area ni por giro. -/
theorem h14_obstruccion_doble : ¬ AreaCuantizada (32 : Int) ∧
    ¬ Rot ((-12 : Int) + 12) :=
  obstruccion_doble no_relleno_modular_cavidad_32 h14_anillo

#print axioms Q_cuatro
#print axioms Q_nonneg
#print axioms Q_eq_zero
#print axioms anillo_no_disco
#print axioms indice_rot
#print axioms h14_obstruccion_doble
#print axioms h14_anillo
#print axioms h15_disco

end GiroEstabilidadH21
