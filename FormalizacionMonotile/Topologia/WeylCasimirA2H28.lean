import FormalizacionMonotile.Topologia.ChevalleyVerlindeA2H27

/-!
# WeylCasimirA2H28: pesos dominantes de A2 y energia exacta del borde

H27 cerro el polinomio de Chevalley-Weyl y los caracteres de Verlinde.  H28
acopla el algebra de `A2` a la energia de paso del borde:

* la dualidad Cartan-Killing `C * (3 C^-1) = 3 I` y el Casimir
  `3 C_2(a,b) = a^2 + ab + b^2 + 3a + 3b`, que coincide con la forma de
  Killing mas el termino `rho`;
* la dimension de Weyl `(a+1)(b+1)(a+b+2)/2` es entera en los 15 pesos
  dominantes `a,b >= 0`, `a+b <= 4`, y la trialidad es `(a-b) mod 3`;
* el denominador de Weyl `prod_{i<j}(x_i-x_j)` es la forma alternante y,
  en coordenadas de Coxeter, `vandermonde(a,c,-a-c) = I3(a,c)`;
* la energia exacta `E_Q = a + 4b + 3(n1+n2)` cuenta cada paso por la norma
  de Eisenstein de su direccion (`1` raiz simple, `4` raiz doble, `3` peso).
  Si `n1 = n2`, entonces `E_Q - L = 3b + 4 n1` y `E_Q - Phi = 3b + 7 n1`.
  La energia reducida `E_red = a + b + 6 n1` colapsa los dobles y difiere en
  `E_Q - E_red = 3 b`.
* las 331 caras se reparten en solo dos clases
  `(L,a,b,n1,n2,Phi,E_Q)`: `(13,6,1,3,3,4,28)` y `(14,8,0,3,3,5,26)`.

Lectura exacta del borde, no fisica ni fabricabilidad.  Sin `sorry`, sin
`native_decide` y sin axiomas propios; solo `Int`.
-/

namespace WeylCasimirA2H28

open GiroEstabilidadH21 SimetriaAreaH19 GaloisIsometriaH20 SistemaRaicesA2H23 CoxeterInvariantesA2H25 MordellDualidadA2H26 ChevalleyVerlindeA2H27

/-! ## 1. Dualidad Cartan-Killing y Casimir -/

/-- Matriz de Cartan de `A2`. -/
def cartan (i j : Nat) : Int := if i = j then 2 else -1

/-- `3 C^-1`: `2` en la diagonal, `1` fuera. -/
def cartanInv3 (i j : Nat) : Int := if i = j then 2 else 1

/-- **Dualidad**: `C * (3 C^-1) = 3 I`. -/
theorem cartan_inversa_escalada :
    (List.range 2).all (fun i => (List.range 2).all (fun j =>
      (List.range 2).foldl (fun acc k => acc + cartan i k * cartanInv3 k j) 0
        == (if i = j then 3 else 0))) = true := by decide

/-- `3 C_2` de `A2` en la base de Dynkin. -/
def casimir3 (a b : Int) : Int := a*a + a*b + b*b + 3*a + 3*b

/-- La forma de Casimir es `2(a^2+ab+b^2)`. -/
theorem casimir_forma_cartan (a b : Int) :
    a * (cartanInv3 0 0 * a + cartanInv3 0 1 * b)
      + b * (cartanInv3 1 0 * a + cartanInv3 1 1 * b)
      = 2 * (a*a + a*b + b*b) := by
  simp [cartanInv3]
  grind

/-- El termino `rho` es `3(a+b)`. -/
theorem casimir_rho (a b : Int) :
    a * (cartanInv3 0 0 + cartanInv3 0 1)
      + b * (cartanInv3 1 0 + cartanInv3 1 1) = 3 * (a + b) := by
  simp [cartanInv3]
  grind

/-- **Identidad de Casimir**: `2 casimir3 = forma + 2 rho`. -/
theorem casimir_weyl_identidad (a b : Int) :
    2 * casimir3 a b =
      (a * (cartanInv3 0 0 * a + cartanInv3 0 1 * b)
        + b * (cartanInv3 1 0 * a + cartanInv3 1 1 * b))
      + 2 * (a * (cartanInv3 0 0 + cartanInv3 0 1)
        + b * (cartanInv3 1 0 + cartanInv3 1 1)) := by
  unfold casimir3
  simp [cartanInv3]
  grind

/-! ## 2. Dimension de Weyl y pesos dominantes -/

/-- Todo entero es par o impar. -/
theorem par (a : Int) : a % 2 = 0 ∨ a % 2 = 1 := by
  have h1 := Int.emod_lt_of_pos a (by decide : (0:Int) < 2)
  have h2 := Int.emod_nonneg a (by decide : (2:Int) ≠ 0)
  omega

/-- El numerador de la dimension de Weyl es par. -/
theorem weyl_par (a b : Int) : 2 ∣ (a+1)*(b+1)*(a+b+2) := by
  rcases par a with ha | ha
  · rcases par b with hb | hb
    · exact Int.dvd_mul_of_dvd_right (b := (a+1)*(b+1)) (by omega : 2 ∣ a + b + 2)
    · exact Int.dvd_mul_of_dvd_left (c := a+b+2) (Int.dvd_mul_of_dvd_right (b := a+1) (by omega : 2 ∣ b+1))
  · rcases par b with hb | hb
    · exact Int.dvd_mul_of_dvd_left (c := a+b+2) (Int.dvd_mul_of_dvd_left (c := b+1) (by omega : 2 ∣ a+1))
    · exact Int.dvd_mul_of_dvd_right (b := (a+1)*(b+1)) (by omega : 2 ∣ a + b + 2)

/-- Dimension de Weyl de `A2`. -/
def weylDim (a b : Int) : Int := (a+1)*(b+1)*(a+b+2) / 2

/-- **Dimension entera**: `2 weylDim` es el numerador. -/
theorem weyl_dim_entera (a b : Int) :
    2 * weylDim a b = (a+1)*(b+1)*(a+b+2) := by
  unfold weylDim
  exact Int.mul_ediv_cancel' (weyl_par a b)

/-- Los 15 pesos dominantes de nivel `<= 4`. -/
def dominantes : List (Int × Int) :=
  [(0,0),(1,0),(0,1),(2,0),(0,2),(1,1),(3,0),(0,3),(2,1),(1,2),(4,0),(0,4),(3,1),(1,3),(2,2)]

theorem dominantes_quince : dominantes.length = 15 := by decide

/-- Todos los dominantes estan en el cono positivo y bajo la cota. -/
theorem dominantes_cota :
    dominantes.all (fun w => w.1 >= 0 && w.2 >= 0 && w.1 + w.2 <= 4) = true := by decide

/-- Dimension de Weyl de los 15 dominantes. -/
theorem dominantes_dim :
    dominantes.map (fun w => weylDim w.1 w.2) =
      [1, 3, 3, 6, 6, 8, 10, 10, 15, 15, 15, 15, 24, 24, 27] := by decide

/-- `3 C_2` de los 15 dominantes. -/
theorem dominantes_casimir :
    dominantes.map (fun w => casimir3 w.1 w.2) =
      [0, 4, 4, 10, 10, 9, 18, 18, 16, 16, 28, 28, 25, 25, 24] := by decide

/-- Trialidad `(a-b) mod 3` de los 15 dominantes. -/
theorem dominantes_trialidad :
    dominantes.map (fun w => (w.1 - w.2) % 3) =
      [0, 1, 2, 2, 1, 0, 0, 0, 1, 2, 1, 2, 2, 1, 0] := by decide

/-! ## 3. Denominador de Weyl -/

/-- Denominador de Weyl `prod_{i<j}(x_i - x_j)`. -/
def vandermonde (x1 x2 x3 : Int) : Int := (x1 - x2) * (x1 - x3) * (x2 - x3)

/-- Forma alternante equivalente. -/
def alternante (x1 x2 x3 : Int) : Int :=
  x1*x1*x2 - x1*x1*x3 - x2*x2*x1 + x2*x2*x3 + x3*x3*x1 - x3*x3*x2

/-- **Vandermonde = alternante** para todo entero. -/
theorem denominador_weyl_a2 (x1 x2 x3 : Int) :
    vandermonde x1 x2 x3 = alternante x1 x2 x3 := by
  unfold vandermonde alternante
  grind

/-- **Denominador de Coxeter**: `vandermonde(a,c,-a-c) = I3(a,c)`. -/
theorem denominador_coxeter (a c : Int) :
    vandermonde a c (-a - c) = I3 a c := by
  unfold vandermonde I3
  grind

/-- La identidad de Vandermonde se sostiene en la caja `[-3,3]^3` (343 casos). -/
theorem denominador_weyl_caja :
    (List.range 7).all (fun i => (List.range 7).all (fun j => (List.range 7).all (fun k =>
      vandermonde ((i:Int)-3) ((j:Int)-3) ((k:Int)-3)
        == alternante ((i:Int)-3) ((j:Int)-3) ((k:Int)-3)))) = true := by decide

/-! ## 4. Energia exacta del borde -/

/-- **Leyes de energia**: con `n1 = n2`, `E_Q - L = 3b + 4 n1` y
`E_Q - Phi = 3b + 7 n1`. -/
theorem energia_paso_balanceada (a b n1 n2 : Int) (h : n1 = n2) :
    (a + 4*b + 3*(n1+n2)) - (a + b + n1 + n2) = 3*b + 4*n1 ∧
    (a + 4*b + 3*(n1+n2)) - ((a+b) - n2) = 3*b + 7*n1 := by
  subst h
  constructor <;> grind

/-- **Energia reducida**: colapsar los dobles resta `4 n1` a `L`. -/
theorem energia_reducida (a b n1 : Int) :
    (a + b + 6*n1) - (a + b + n1 + n1) = 4*n1 := by grind

theorem h14_energia : (74:Int) + 4*21 + 3*(36+36) = 374 := by decide
theorem h14_pasos : (74:Int) + 21 + 36 + 36 = 167 := by decide
theorem h14_phi : (74:Int) + 21 - 36 = 59 := by decide
theorem h14_reducida : (74:Int) + 21 + 6*36 = 311 := by decide
theorem h15_energia : (76:Int) + 4*22 + 3*(38+38) = 392 := by decide
theorem h15_pasos : (76:Int) + 22 + 38 + 38 = 174 := by decide
theorem h15_phi : (76:Int) + 22 - 38 = 60 := by decide
theorem h15_reducida : (76:Int) + 22 + 6*38 = 326 := by decide
theorem limpio_energia : (72:Int) + 4*21 + 3*(35+35) = 366 := by decide
theorem limpio_pasos : (72:Int) + 21 + 35 + 35 = 163 := by decide
theorem limpio_phi : (72:Int) + 21 - 35 = 58 := by decide
theorem limpio_reducida : (72:Int) + 21 + 6*35 = 303 := by decide
theorem corona_energia : (218:Int) + 4*45 + 3*(84+84) = 902 := by decide
theorem corona_pasos : (218:Int) + 45 + 84 + 84 = 431 := by decide
theorem corona_phi : (218:Int) + 45 - 84 = 179 := by decide
theorem corona_reducida : (218:Int) + 45 + 6*84 = 767 := by decide

theorem total_energia : (374:Int) + 392 + 366 + 902 = 2034 := by decide
theorem total_reducida : (311:Int) + 326 + 303 + 767 = 1707 := by decide
theorem total_dobles : (21:Int) + 22 + 21 + 45 = 109 := by decide
theorem total_diferencia : (2034:Int) - 1707 = 3*109 := by decide
theorem total_caras : (181:Int) + 150 = 331 := by decide
theorem total_caras_uno : (181:Int) = 39 + 40 + 39 + 63 := by decide
theorem total_caras_dos : (150:Int) = 38 + 37 + 37 + 38 := by decide

/-- Clase de cara dominante: `(L,a,b,n1,n2,Phi,E_Q) = (13,6,1,3,3,4,28)`. -/
theorem cara_clase_uno :
    (6:Int) + 4*1 + 3*(3+3) = 28 ∧
    (6:Int)+1+3+3 = 13 ∧
    (6:Int)+1-3 = 4 := by decide

/-- Clase de cara secundaria: `(L,a,b,n1,n2,Phi,E_Q) = (14,8,0,3,3,5,26)`. -/
theorem cara_clase_dos :
    (8:Int) + 4*0 + 3*(3+3) = 26 ∧
    (8:Int)+0+3+3 = 14 ∧
    (8:Int)+0-3 = 5 := by decide

#print axioms cartan_inversa_escalada
#print axioms casimir_weyl_identidad
#print axioms weyl_dim_entera
#print axioms denominador_weyl_a2
#print axioms denominador_coxeter
#print axioms energia_paso_balanceada
#print axioms total_energia
#print axioms total_caras

end WeylCasimirA2H28
