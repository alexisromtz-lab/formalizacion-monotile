import FormalizacionMonotile.Topologia.ConservacionTeselaWeylA2H29

/-!
# IndiceDynkinEulerA2H30: indice de Dynkin entero y Euler celular

H29 cerro las leyes por tesela.  H30 une dos invariantes enteros de `A2`:

* **Formula extraña de Freudenthal-de Vries.**  Con `rho = (1,1)`,
  `(rho,rho) = 2`, `hvee = 3` y `dim(8) = 8`, la forma entera es
  `12 * (rho,rho) = hvee * dim(8) = 24`, equivalente a
  `3C2(rho) = 9 = 3 hvee`.
* **Indice de Dynkin entero.**  `I2(a,b) = dim(a,b) * 3C2(a,b) / 12`
  es entero en los 15 dominantes (`0` residuos) y en la caja
  `0 <= a`, `0 <= b`, `a + b <= 4`; la aditividad tensorial da
  `3 x 3b = 8 + 1` y `3 x 3 = 6 + 3b`, ambas `6 = 6`.
* **Euler celular.**  En los cuatro parches `V - E + F = 2 - b` y
  `sum L(df) = 2 Ei + Eb`: H14 y CORONA son anillos (`chi = 0`, `2`
  ciclos) y H15 y H14 \ {57} son discos (`chi = 1`, `1` ciclo).  La
  escision de una cara pasa `chi = 1` a `chi - 1 = 0`.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace IndiceDynkinEulerA2H30

set_option maxRecDepth 100000

open WeylCasimirA2H28

/-! ## 1. Formula extraña de Freudenthal-de Vries -/

def hvee : Int := 3
def rho2 : Int := 2

/-- **Formula extraña**: `12 (rho,rho) = hvee dim(8) = 24` y
`3C2(rho) = 3 hvee`. -/
theorem freudenthal_de_vries_a2 :
    12 * rho2 = 24 ∧ (24:Int) = hvee * weylDim 1 1 ∧
    casimir3 1 1 = 9 ∧ (9:Int) = 3 * hvee ∧
    weylDim 1 1 = 8 := by decide

/-! ## 2. Segundo indice de Dynkin -/

/-- `I2(a,b) = dim(a,b) * 3C2(a,b) / 12`. -/
def indiceDynkin (a b : Int) : Int := weylDim a b * casimir3 a b / 12

/-- **Integralidad en los 15 dominantes**: `12 | dim * 3C2`. -/
theorem indice_dynkin_dominantes :
    dominantes.all (fun w => 12 ∣ weylDim w.1 w.2 * casimir3 w.1 w.2) = true := by
  decide

/-- **Tabla de los 15 indices** `I2`. -/
theorem indice_dynkin_tabla :
    dominantes.map (fun w => indiceDynkin w.1 w.2) =
      [0, 1, 1, 5, 5, 6, 15, 15, 20, 20, 35, 35, 50, 50, 54] := by decide

/-- **Integralidad en la caja** `0 <= a`, `0 <= b`, `a + b <= 4`. -/
theorem indice_dynkin_caja (a b : Int) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hs : a + b ≤ 4) : 12 ∣ weylDim a b * casimir3 a b := by
  have ha4 : a ≤ 4 := by omega
  have hb4 : b ≤ 4 := by omega
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Aditividad tensorial**: `3 x 3b = 8 + 1` y `3 x 3 = 6 + 3b`. -/
theorem dynkin_aditividad_tensorial :
    indiceDynkin 1 0 * weylDim 0 1 + indiceDynkin 0 1 * weylDim 1 0 =
      indiceDynkin 1 1 + indiceDynkin 0 0 ∧
    indiceDynkin 1 0 * weylDim 1 0 + indiceDynkin 1 0 * weylDim 1 0 =
      indiceDynkin 2 0 + indiceDynkin 0 1 := by decide

/-! ## 3. Escision y Euler celular -/

/-- **Escision**: un disco (`chi = 1`) menos una cara da `chi = 0`. -/
theorem euler_escision_tesela (V E F : Int) (h : V - E + F = 1) :
    V - E + (F - 1) = 0 := by omega

theorem euler_h14 : (526:Int) - 603 + 77 = 0 ∧
    (0:Int) = 2 - 2 := by decide

theorem euler_h15 : (530:Int) - 606 + 77 = 1 ∧
    (1:Int) = 2 - 1 := by decide

theorem euler_limpio : (519:Int) - 594 + 76 = 1 ∧
    (1:Int) = 2 - 1 := by decide

theorem euler_corona : (790:Int) - 891 + 101 = 0 ∧
    (0:Int) = 2 - 2 := by decide

/-- **Suma de Euler**: cuatro parches de genero `0` dan `8 - 6 = 2`. -/
theorem euler_suma :
    ((526:Int) - 603 + 77) +
    ((530:Int) - 606 + 77) +
    ((519:Int) - 594 + 76) +
    ((790:Int) - 891 + 101) = 2 ∧
    (2:Int) = 2 * 4 - 6 := by decide

/-- **Incidencia**: `sum L(df) = 2 Ei + Eb`. -/
theorem incidencia_h14 : (1039:Int) = 2 * 436 + 167 := by decide
theorem incidencia_h15 : (1038:Int) = 2 * 432 + 174 := by decide
theorem incidencia_limpio : (1025:Int) = 2 * 431 + 163 := by decide
theorem incidencia_corona : (1351:Int) = 2 * 460 + 431 := by decide

theorem incidencia_total :
    (1039:Int) + 1038 + 1025 + 1351 =
      2 * (436 + 432 + 431 + 460) +
      (167 + 174 + 163 + 431) := by decide

#print axioms freudenthal_de_vries_a2
#print axioms indice_dynkin_dominantes
#print axioms indice_dynkin_tabla
#print axioms indice_dynkin_caja
#print axioms dynkin_aditividad_tensorial
#print axioms euler_escision_tesela
#print axioms euler_suma
#print axioms incidencia_total

end IndiceDynkinEulerA2H30
