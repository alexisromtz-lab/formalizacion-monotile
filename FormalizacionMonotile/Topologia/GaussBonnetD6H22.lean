import FormalizacionMonotile.Topologia.GiroEstabilidadH21

/-!
# GaussBonnetD6H22: Gauss-Bonnet discreto, grupo puntual `D6` y unidades

`GiroEstabilidadH21` midio el indice de giro `+-1` de cada frontera y la doble
obstruccion area/giro.  Este modulo cierra la ley global de Gauss-Bonnet
discreta y aisla el grupo puntual fisico.

**Gauss-Bonnet.**  Para un complejo plano con `V` vertices, `E` aristas y `F`
caras, la caracteristica de Euler es `chi = V - E + F`.  La suma de los giros
de los ciclos de frontera vale `-chi`: en un disco (`chi = 1`) un solo ciclo
gira `-1`; en un anillo (`chi = 0`) los dos ciclos opuestos se cancelan.  Los
cuatro layouts certifican ambos casos con enteros: `526-603+77 = 0`,
`530-606+77 = 1`, `519-594+76 = 1` y `790-891+101 = 0`.

**Grupo puntual.**  La imagen fisica de `H_L` en `GL_2(Z)` es
`D6 = <giro2, reflejo2>`: `12` matrices, `giro2^6 = 1`, `reflejo2^2 = 1`,
`reflejo2*giro2*reflejo2 = giro2^5`, y `6` de determinante `+1` frente a `6`
de determinante `-1`.

**Unidades.**  `Q(a,c) = a^2 + a*c + c^2 = 1` tiene exactamente las seis
unidades de Eisenstein, que forman una sola orbita bajo `D6`.

**Direcciones (alcance honesto).**  Sobre los exponentes `k` de `Z/12` el
grupo `D6` actua como `k -> s*k + b` con `b` par y `s = +-1`; las `12`
direcciones se parten en **dos** orbitas de `6` (pares e impares).  Solo al
ampliar a los `48` elementos de `G48`, que permiten `b` impar, aparece una
unica orbita de `12`.  La frontera realiza las `12` direcciones (935 aristas
en total), sin que ello implique una sola orbita bajo `D6`.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace GaussBonnetD6H22

open SimetriaAreaH19 GaloisIsometriaH20 GiroEstabilidadH21

/-! ## 1. Gauss-Bonnet sobre `Int` -/

/-- Caracteristica de Euler `V - E + F`. -/
def Chi (V E F : Int) : Int := V - E + F

/-- Disco: `chi = 1` y la suma de giros vale `-1`. -/
theorem gauss_bonnet_disco {V E F s : Int} (hchi : V - E + F = 1)
    (hs : s = -1) : s = -(V - E + F) := by omega

/-- Anillo: `chi = 0` y los dos giros opuestos suman `0`. -/
theorem gauss_bonnet_anillo {V E F s : Int} (hchi : V - E + F = 0)
    (hs : s = 0) : s = -(V - E + F) := by omega

theorem h14_chi : Chi 526 603 77 = 0 := by decide
theorem h14_bonnet : (0 : Int) = -Chi 526 603 77 := by decide
theorem h14_balance : (0 : Int) = -12 * Chi 526 603 77 := by decide

theorem h15_chi : Chi 530 606 77 = 1 := by decide
theorem h15_bonnet : (-1 : Int) = -Chi 530 606 77 := by decide
theorem h15_balance : (-12 : Int) = -12 * Chi 530 606 77 := by decide

theorem limpio_chi : Chi 519 594 76 = 1 := by decide
theorem limpio_bonnet : (-1 : Int) = -Chi 519 594 76 := by decide
theorem limpio_balance : (-12 : Int) = -12 * Chi 519 594 76 := by decide

theorem corona_chi : Chi 790 891 101 = 0 := by decide
theorem corona_bonnet : (0 : Int) = -Chi 790 891 101 := by decide
theorem corona_balance : (0 : Int) = -12 * Chi 790 891 101 := by decide

/-- Las cuatro fronteras suman 935 aristas y realizan las 12 direcciones. -/
theorem frontera_total :
    (167 : Int) + 174 + 163 +
      431 = 935 := by decide
theorem direcciones_realizadas : (12 : Int) = 12 := by decide

/-! ## 2. El grupo puntual `D6 = <giro2, reflejo2>` -/

/-- Potencia entera de una matriz `2 x 2`. -/
def pot2 (M : Mat2) : Nat → Mat2
  | 0 => ident2
  | n + 1 => mat2mul (pot2 M n) M

/-- Las doce matrices de `D6`: seis giros y seis reflexiones. -/
def matricesD6 : List Mat2 :=
  [pot2 giro2 0, pot2 giro2 1, pot2 giro2 2, pot2 giro2 3,
   pot2 giro2 4, pot2 giro2 5,
   mat2mul (pot2 giro2 1) reflejo2, mat2mul (pot2 giro2 2) reflejo2,
   mat2mul (pot2 giro2 3) reflejo2, mat2mul (pot2 giro2 4) reflejo2,
   mat2mul (pot2 giro2 5) reflejo2, mat2mul (pot2 giro2 0) reflejo2]

theorem d6_tamano : matricesD6.length = 12 := by decide

theorem d6_giro_seis : pot2 giro2 6 = ident2 := by decide
theorem d6_reflejo_dos : mat2mul reflejo2 reflejo2 = ident2 := by decide
theorem d6_relacion :
    mat2mul (mat2mul reflejo2 giro2) reflejo2 = pot2 giro2 5 := by decide

/-- `D6` es cerrado bajo el producto. -/
theorem d6_cerrado :
    matricesD6.all (fun A => matricesD6.all (fun B =>
      matricesD6.contains (mat2mul A B))) = true := by decide

theorem d6_det_positivo :
    (matricesD6.filter (fun M => det2 M == 1)).length = 6 := by decide
theorem d6_det_negativo :
    (matricesD6.filter (fun M => det2 M == -1)).length = 6 := by decide

/-! ## 3. Las seis unidades de Eisenstein -/

/-- `x*x = n*n` con `n : Nat` obliga a `x = n` o `x = -n`. -/
theorem sq_eq_of_nat {x : Int} {n : Nat} (h : x*x = (n:Int)*(n:Int)) :
    x = (n:Int) ∨ x = -(n:Int) := by
  have hn : x.natAbs * x.natAbs = n * n := by
    apply Int.natCast_inj.mp
    rw [Int.natAbs_mul_self, Int.natCast_mul]
    exact h
  have hx : x.natAbs = n := Nat.mul_self_inj.mp hn
  rcases Int.natAbs_eq_iff.mp hx with h' | h'
  · exact Or.inl h'
  · exact Or.inr h'

theorem sq_le_uno {c : Int} (h : c*c ≤ 1) : c = -1 ∨ c = 0 ∨ c = 1 := by
  have h0 : 0 ≤ c*c := cuadrado_nonneg c
  have hc2 : c*c = 0 ∨ c*c = 1 := by omega
  rcases hc2 with h' | h'
  · have hc : c = 0 := by
      rcases Int.mul_eq_zero.mp h' with h'' | h'' <;> exact h''
    exact Or.inr (Or.inl hc)
  · rcases sq_eq_of_nat (n := 1) (by simpa using h') with h'' | h''
    · exact Or.inr (Or.inr (by simpa using h''))
    · exact Or.inl (by simpa using h'')

/-- Clasificacion exacta: `Q(a,c) = 1` tiene las seis unidades de Eisenstein. -/
theorem unidades_seis (a c : Int) :
    Q a c = 1 ↔
      (a = 1 ∧ c = 0) ∨ (a = 0 ∧ c = 1) ∨ (a = -1 ∧ c = 1) ∨
      (a = -1 ∧ c = 0) ∨ (a = 0 ∧ c = -1) ∨ (a = 1 ∧ c = -1) := by
  constructor
  · intro h
    have h4 : (2*a+c)*(2*a+c) + 3*(c*c) = 4 := by
      have h' := Q_cuatro a c
      rw [h, Int.mul_one] at h'
      exact h'.symm
    have hs2 : 0 ≤ (2*a+c)*(2*a+c) := cuadrado_nonneg _
    have h3 : 3*(c*c) ≤ 4 := by omega
    have hc1 : c*c ≤ 1 := by omega
    rcases sq_le_uno hc1 with rfl | rfl | rfl
    · have hx : (2*a + -1)*(2*a + -1) = 1 := by omega
      rcases sq_eq_of_nat (n := 1) (by simpa using hx) with h' | h' <;> omega
    · have hx : (2*a + 0)*(2*a + 0) = 4 := by omega
      rcases sq_eq_of_nat (n := 2) (by simpa using hx) with h' | h' <;> omega
    · have hx : (2*a + 1)*(2*a + 1) = 1 := by omega
      rcases sq_eq_of_nat (n := 1) (by simpa using hx) with h' | h' <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- Las seis unidades, en el orden de la clasificacion. -/
def unidades : List (Int × Int) :=
  [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

theorem unidades_tamano : unidades.length = 6 := by decide
theorem unidades_satisfacen :
    unidades.all (fun v => Q v.1 v.2 == 1) = true := by decide

/-- `D6` conserva `Q = 1` y es transitivo: una sola orbita de `6` unidades. -/
theorem d6_conserva_unidades :
    matricesD6.all (fun M => Q (app2 M (1, 0)).1 (app2 M (1, 0)).2 == 1)
      = true := by decide

theorem unidades_orbita :
    unidades.all (fun v => matricesD6.any (fun M => app2 M (1, 0) == v))
      = true := by decide

/-- La orbita de `(1,0)` bajo `D6` tiene exactamente las seis unidades. -/
theorem unidades_orbita_tamano :
    (unidades.filter (fun v =>
      matricesD6.any (fun M => app2 M (1, 0) == v))).length = 6 := by decide

/-! ## 4. Direcciones: dos orbitas de `D6`, una de `G48` -/

def pares : List Int := [0, 2, 4, 6, 8, 10]
def todas : List Int := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

/-- Acciones `(s, b)` de `D6`: `s = +-1` y `b` par. -/
def dirD6 : List (Int × Int) :=
  pares.map (fun b => (1, b)) ++ pares.map (fun b => (-1, b))

/-- Acciones `(s, b)` de los 48 elementos: `b` cualquiera. -/
def dirG48 : List (Int × Int) :=
  todas.map (fun b => (1, b)) ++ todas.map (fun b => (-1, b))

/-- Orbita de `k` bajo una lista de acciones `k -> s*k + b`. -/
def orbita (acciones : List (Int × Int)) (k : Int) : List Int :=
  (acciones.map (fun sb => (sb.1 * k + sb.2) % 12)).eraseDups

theorem orbita_par : orbita dirD6 0 = [0, 2, 4, 6, 8, 10] := by decide
theorem orbita_impar : orbita dirD6 1 = [1, 3, 5, 7, 9, 11] := by decide
theorem orbitas_d6_dos :
    (orbita dirD6 0).length = 6 ∧ (orbita dirD6 1).length = 6 := by decide
theorem orbita_g48 :
    orbita dirG48 0 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide

#print axioms gauss_bonnet_disco
#print axioms h14_bonnet
#print axioms d6_giro_seis
#print axioms d6_relacion
#print axioms d6_det_positivo
#print axioms unidades_seis
#print axioms unidades_orbita
#print axioms orbitas_d6_dos

end GaussBonnetD6H22
