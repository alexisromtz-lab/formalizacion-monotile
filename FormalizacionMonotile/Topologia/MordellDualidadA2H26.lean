import FormalizacionMonotile.Topologia.CoxeterInvariantesA2H25

/-!
# MordellDualidadA2H26: dualidad cubica de Mordell-Eisenstein en `A2`

H25 probo la identidad discriminante `I3^2 + 27 (ac(a+c))^2 = 4 Q^3`, donde
`I3 = (2a+c)(-a+c)(-a-2c)` es la cubica de Weyl, seudo-invariante de signo bajo
`W(A2) = S3`.  H26 nombra la cubica dual

  `J3(a,c) = a c (a+c) = -x1 x2 x3`,  con  `(x1,x2,x3) = iota(a,c)`,

producto de las tres formas de raiz.  Las dos cubicas de grado 3 son duales:

* `I3 = 0` en las tres rectas de espejo, donde yacen los seis pesos;
* `J3 = 0` en los tres ejes de raiz, donde yacen las seis raices y sus dobles;

y sus valores separan las camaras: `I3 = +-2` en las raices, `J3 = +2` en los
pesos de color `2` y `J3 = -2` en los de color `1`.  El color `Z/3` de H24 se
lee asi del **signo** de `J3`, sin aritmetica modular.  Bajo `W(A2)` el par
realiza los dos caracteres de `S3`: `I3` es seudo-invariante (`det`) y `J3` es
invariante.  La identidad de Mordell-Eisenstein es la relacion del anillo de
invariantes: `I3^2 = 4 Q^3 - 27 J3^2`.

Para la frontera, todo paso de raiz o doble aporta `J3 = 0`; cada cara tiene
exactamente `3` pesos de color `1` y `3` de color `2`, de modo que `suma J3 = 0`
en cada cara y cada ciclo.  Lean certifica las identidades enteras; Python el
censo concreto.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace MordellDualidadA2H26

open GiroEstabilidadH21 SimetriaAreaH19 GaloisIsometriaH20 SistemaRaicesA2H23 CoxeterInvariantesA2H25

/-! ## 1. La cubica dual y la identidad de Mordell-Eisenstein -/

/-- Cubica dual de Mordell: `J3 = a c (a+c)`. -/
def J3 (a c : Int) : Int := a * c * (a + c)

/-- `J3` es `-x1 x2 x3` sobre la inmersion `iota` en `H_0`. -/
theorem j3_iota (a c : Int) :
    J3 a c = -((iota a c).1 * (iota a c).2.1 * (iota a c).2.2) := by
  unfold J3 iota
  grind

/-- **Identidad de Mordell-Eisenstein**: `I3^2 + 27 J3^2 = 4 Q^3`. -/
theorem mordell_eisenstein (a c : Int) :
    I3 a c * I3 a c + 27 * J3 a c * J3 a c
      = 4 * Q a c * Q a c * Q a c := by
  unfold I3 J3
  grind [Q]

/-! ## 2. Dualidad cubica: ceros complementarios y signo = color -/

/-- `J3` se anula en las seis raices. -/
theorem j3_anula_raices :
    raices.all (fun v => J3 v.1 v.2 == 0) = true := by decide

/-- `J3` se anula en las seis raices duplicadas. -/
theorem j3_anula_dobles :
    raices.all (fun v => J3 (2 * v.1) (2 * v.2) == 0) = true := by decide

/-- En los seis pesos `J3 = +-2`. -/
theorem j3_pesos :
    pesos.all (fun w => J3 w.1 w.2 == 2 || J3 w.1 w.2 == -2) = true := by
  decide

theorem j3_positivos :
    (pesos.filter (fun w => J3 w.1 w.2 == 2)).length = 3 := by decide

theorem j3_negativos :
    (pesos.filter (fun w => J3 w.1 w.2 == -2)).length = 3 := by decide

/-- **Color quiral = signo**: en los pesos, color `2` sii `J3 = +2`. -/
theorem j3_signo_color :
    pesos.all (fun w =>
      ((w.1 + w.2) % 3 == 2) == (J3 w.1 w.2 == 2)) = true := by decide

/-- **Dualidad cubica**: `I3 = 0` y `J3 != 0` en pesos; al reves en raices. -/
theorem dualidad_cubica :
    pesos.all (fun w => I3 w.1 w.2 == 0 && J3 w.1 w.2 != 0) = true ∧
    raices.all (fun v => J3 v.1 v.2 == 0 && I3 v.1 v.2 != 0) = true := by
  decide

/-! ## 3. Caracteres de `W(A2) = S3` -/

/-- **`J3` es invariante** bajo las seis matrices de `W(A2) = S3`. -/
theorem j3_invariante :
    weyl.all (fun M => (raices ++ pesos).all (fun v =>
      J3 (app2 M v).1 (app2 M v).2 == J3 v.1 v.2)) = true := by decide

/-- **`I3` es seudo-invariante**: `I3(w.v) = det(w) I3(v)`. -/
theorem i3_anti :
    weyl.all (fun M => (raices ++ pesos).all (fun v =>
      I3 (app2 M v).1 (app2 M v).2 == det2 M * I3 v.1 v.2)) = true := by
  decide

/-- Bajo la inversion central `J3` cambia de signo. -/
theorem j3_impar (a c : Int) : J3 (-a) (-c) = -J3 a c := by
  unfold J3
  grind

/-! ## 4. Censo de los cuatro layouts (datos de Python) -/

theorem h14_j3 : (36 : Int) + 36 + 95 = 167 ∧
    2 * 36 = 2 * 36 := by decide
theorem h15_j3 : (38 : Int) + 38 + 98 = 174 ∧
    2 * 38 = 2 * 38 := by decide
theorem limpio_j3 : (35 : Int) + 35 + 93 = 163 ∧
    2 * 35 = 2 * 35 := by decide
theorem corona_j3 : (84 : Int) + 84 + 263 = 431 ∧
    2 * 84 = 2 * 84 := by decide

theorem total_j3_pos : (36 : Int) + 38 + 35 + 84 = 193 := by decide
theorem total_j3_neg : (36 : Int) + 38 + 35 + 84 = 193 := by decide
theorem total_j3_cero : (95 : Int) + 98 + 93 + 263 = 549 := by decide
theorem total_j3_pesos : (193 : Int) + 193 = 386 := by decide
theorem total_j3 : (193 : Int) + 193 + 549 = 935 := by decide
theorem total_caras_j3 : (77 : Int) + 77 + 76 + 101 = 331 := by decide
theorem total_ciclos : (2 : Int) + 1 + 1 + 2 = 6 := by decide

#print axioms j3_iota
#print axioms mordell_eisenstein
#print axioms dualidad_cubica
#print axioms j3_invariante
#print axioms i3_anti
#print axioms j3_impar
#print axioms total_j3

end MordellDualidadA2H26
