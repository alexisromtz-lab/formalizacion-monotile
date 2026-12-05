import FormalizacionMonotile.Topologia.MordellDualidadA2H26

/-!
# ChevalleyVerlindeA2H27: polinomio de Chevalley-Weyl y caracteres de Verlinde

H26 cerro la dualidad de las cubicas `I3` y `J3`.  H27 sube un piso: el
polinomio de Chevalley-Weyl

  `P(t) = t^3 - Q(a,c) t + J3(a,c)`

tiene por raices exactamente las coordenadas de Coxeter `(a, c, -a-c)`, y su
discriminante es `I3^2`.  En las raices (`Q = 1`) es `t^3 - t = t(t-1)(t+1)`;
en los pesos (`Q = 3`) tiene una raiz doble: `t^3-3t-2 = (t-2)(t+1)^2` y
`t^3-3t+2 = (t+2)(t-1)^2`.  El color `Z/3` de H24 se organiza con la matriz de
caracteres de Verlinde `S[j][k] = omega^(jk)` en `Z[omega]`, `omega = zeta12^4`:
`S conj(S) = 3I` y `N_c S = S diag(...)` diagonaliza las matrices de fusion.
El caracter de borde `Phi = n0 + n1 w + n2 w^2` es real porque cada ciclo y
cada cara tienen `n1 = n2`.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace ChevalleyVerlindeA2H27

open GiroEstabilidadH21 SimetriaAreaH19 GaloisIsometriaH20 SistemaRaicesA2H23 CoxeterInvariantesA2H25 MordellDualidadA2H26

/-! ## 1. Polinomio de Chevalley-Weyl -/

/-- Polinomio de Chevalley-Weyl `P(t) = t^3 - Q t + J3`. -/
def P (t a c : Int) : Int := t * t * t - Q a c * t + J3 a c

/-- **Factorizacion**: las raices son las coordenadas de Coxeter `a`, `c`, `-a-c`. -/
theorem chevalley_factorizacion (t a c : Int) :
    P t a c = (t - a) * (t - c) * (t + a + c) := by
  unfold P Q J3
  grind

/-- Las tres coordenadas de Coxeter anulan `P`. -/
theorem chevalley_raices (a c : Int) :
    P a a c = 0 ∧ P c a c = 0 ∧ P (-a - c) a c = 0 := by
  unfold P Q J3
  constructor
  · grind
  constructor
  · grind
  · grind

/-- **Discriminante**: `4Q^3 - 27J3^2 = I3^2`. -/
theorem chevalley_discriminante (a c : Int) :
    4 * Q a c * Q a c * Q a c - 27 * J3 a c * J3 a c
      = I3 a c * I3 a c := by
  have h := mordell_eisenstein a c
  grind

/-- En las raices `P(t) = t^3 - t = t(t-1)(t+1)`, tres raices simples. -/
theorem chevalley_factor_raices (t : Int) :
    t * t * t - t = t * (t - 1) * (t + 1) := by
  grind

/-- En los pesos de color `1` (`J3 = -2`): `t^3-3t-2 = (t-2)(t+1)^2`. -/
theorem chevalley_factor_peso1 (t : Int) :
    t * t * t - 3 * t - 2 = (t - 2) * (t + 1) * (t + 1) := by
  grind

/-- En los pesos de color `2` (`J3 = +2`): `t^3-3t+2 = (t+2)(t-1)^2`. -/
theorem chevalley_factor_peso2 (t : Int) :
    t * t * t - 3 * t + 2 = (t + 2) * (t - 1) * (t - 1) := by
  grind

/-- Pesos de color `1` (donde `J3 = -2`). -/
def colorUno : List (Int × Int) := pesos.filter (fun w => J3 w.1 w.2 == -2)

/-- Pesos de color `2` (donde `J3 = +2`). -/
def colorDos : List (Int × Int) := pesos.filter (fun w => J3 w.1 w.2 == 2)

/-- **Raiz doble = espejo**: los pesos de color `1` tienen doble raiz `-1` y
simple `2`; los de color `2`, doble `1` y simple `-2`. -/
theorem chevalley_pesos_dobles :
    colorUno.length = 3 ∧ colorDos.length = 3 ∧
    colorUno.all (fun w => P (-1) w.1 w.2 == 0 && P 2 w.1 w.2 == 0) = true ∧
    colorDos.all (fun w => P 1 w.1 w.2 == 0 && P (-2) w.1 w.2 == 0) = true := by
  decide

/-- En las seis raices (`Q = 1`, `J3 = 0`) las raices son `-1, 0, 1`. -/
theorem chevalley_raices_simples :
    raices.all (fun r => P (-1) r.1 r.2 == 0 && P 0 r.1 r.2 == 0 &&
      P 1 r.1 r.2 == 0) = true := by
  decide

/-! ## 2. Caracteres de Verlinde sobre `Z/3` en `Z[omega]` -/

/-- `Z[omega]` como pares `u + v w` con `w^2 = -1 - w`. -/
def wadd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)

/-- Producto exacto en `Z[omega]`. -/
def wmul (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Conjugacion en `Z[omega]`: `conj(u+vw) = u + v w^2`. -/
def wconj (x : Int × Int) : Int × Int := (x.1 - x.2, -x.2)

/-- Suma de una lista en `Z[omega]`. -/
def wsum (xs : List (Int × Int)) : Int × Int := xs.foldr wadd (0, 0)

/-- `omega^e` como par entero. -/
def wp (e : Int) : Int × Int :=
  if e % 3 = 0 then (1, 0) else if e % 3 = 1 then (0, 1) else (-1, -1)

/-- Matriz de caracteres de Verlinde `S[j][k] = omega^(j k)`. -/
def S (j k : Nat) : Int × Int := wp (((j * k : Nat) : Int))

/-- Matriz de fusion por color `c` en `Z/3`. -/
def Nf (c a b : Nat) : Int := if a = (b + c) % 3 then 1 else 0

/-- **Ortogonalidad de caracteres**: `S conj(S) = 3 I`. -/
theorem verlinde_ortogonalidad :
    (List.range 3).all (fun j => (List.range 3).all (fun k =>
      wsum ((List.range 3).map (fun l => wmul (S j l) (wconj (S k l))))
        == (if j = k then ((3 : Int), 0) else (0, 0)))) = true := by
  decide

/-- **Anillo de fusion**: `N_c N_d = N_(c+d)` en `Z/3`. -/
theorem verlinde_fusion :
    (List.range 3).all (fun c => (List.range 3).all (fun d =>
      (List.range 3).all (fun a => (List.range 3).all (fun b =>
        (List.range 3).foldl (fun acc x => acc + Nf c a x * Nf d x b) 0
          == Nf ((c + d) % 3) a b)))) = true := by
  decide

/-- **Diagonalizacion**: `N_c S = S diag(omega^(-c k))`. -/
theorem verlinde_diagonal :
    (List.range 3).all (fun c => (List.range 3).all (fun a =>
      (List.range 3).all (fun k =>
        wsum ((List.range 3).map (fun b =>
          wmul (((Nf c a b, 0)) : Int × Int) (S b k)))
          == wmul (S a k) (wconj (S c k))))) = true := by
  decide

/-! ## 3. Caracter de borde real -/

/-- `Phi = n0 + n1 w + n2 w^2 = (n0-n2) + (n1-n2) w` en `Z[omega]`. -/
def phi (n0 n1 n2 : Int) : Int × Int := (n0 - n2, n1 - n2)

/-- **Caracter real**: si `n1 = n2`, la componente `w` de `Phi` es nula. -/
theorem caracter_borde_real (n0 n1 n2 : Int) (h : n1 = n2) :
    (phi n0 n1 n2).2 = 0 := by
  unfold phi
  simp [h]

theorem caracter_h14 :
    phi 95 36 36 = (59, 0) := by decide
theorem caracter_h15 :
    phi 98 38 38 = (60, 0) := by decide
theorem caracter_limpio :
    phi 93 35 35 = (58, 0) := by decide
theorem caracter_corona :
    phi 263 84 84 = (179, 0) := by decide
theorem total_caracter :
    phi 549 193 193 = (356, 0) := by decide
theorem total_caras_reales :
    (77 : Int) + 77 + 76 + 101 = 331 := by decide

#print axioms chevalley_factorizacion
#print axioms chevalley_raices
#print axioms chevalley_discriminante
#print axioms chevalley_factor_raices
#print axioms chevalley_factor_peso1
#print axioms chevalley_factor_peso2
#print axioms chevalley_pesos_dobles
#print axioms verlinde_ortogonalidad
#print axioms verlinde_fusion
#print axioms verlinde_diagonal
#print axioms caracter_borde_real
#print axioms total_caracter

end ChevalleyVerlindeA2H27
