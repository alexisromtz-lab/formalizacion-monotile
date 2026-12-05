import FormalizacionMonotile.Topologia.FusionPesosA2H24

/-!
# CoxeterInvariantesA2H25: inmersion de Coxeter en `H_0` y cubica de Weyl `I3`

El reticulado `A2` se sumerge isometricamente en el plano de traza cero
`H_0 = {x en Z^3 : x.1 + x.2 + x.3 = 0}` de dos maneras:

* `iota(a,c) = (a, c, -a-c)`, con `|iota|^2 = a^2 + c^2 + (a+c)^2 = 2 Q`;
* coordenadas de Weyl `y(a,c) = (2a+c, -a+c, -a-2c)`, con `|y|^2 = 6 Q`.

La **cubica de Weyl** `I3 = y1 y2 y3 = (2a+c)(-a+c)(-a-2c)` es el producto de
las tres formas de espejo.  Sus ceros son exactamente las tres rectas de
espejo; por eso `I3 = 0` en los seis pesos (que yacen en los espejos) y
`I3 = +-2` en las seis raices (que yacen en las camaras).  Las raices
duplicadas (`Q = 4`) dan `I3 = +-16`.  Bajo `W(A2) = S3` es seudo-invariante
de signo: `I3(w.v) = det(w) I3(v)`, de modo que una rotacion de `120` grados
lo conserva y una reflexion lo cambia de signo.  La identidad discriminante
`I3^2 + 27 (a c (a+c))^2 = 4 Q^3` liga la cubica con la forma cuadratica.

Para la frontera de los cuatro layouts, cada cara tiene exactamente seis
pasos de espejo; los ciclos y caras reparten las raices minimas (`+-2`), las
duplicadas (`+-16`) y los espejos (`0`), con `440 + 109 = 549` raices y
`549 + 386 = 935` pasos de frontera.  Lean certifica las identidades enteras;
Python verifica el censo concreto.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace CoxeterInvariantesA2H25

open GiroEstabilidadH21 SimetriaAreaH19 GaloisIsometriaH20 SistemaRaicesA2H23

/-! ## 1. Inmersion de Coxeter en `H_0` y coordenadas de Weyl -/

/-- Cubica de Weyl `I3 = (2a+c)(-a+c)(-a-2c)`. -/
def I3 (a c : Int) : Int := (2 * a + c) * (-a + c) * (-a - 2 * c)

/-- Inmersion de Coxeter en `H_0 = {x : x.1 + x.2 + x.3 = 0}`. -/
def iota (a c : Int) : Int × Int × Int := (a, c, -a - c)

/-- Coordenadas de Weyl: las tres formas de espejo. -/
def ydual (a c : Int) : Int × Int × Int := (2 * a + c, -a + c, -a - 2 * c)

/-- **Inmersion isometrica**: `|iota|^2 = 2 Q`. -/
theorem coxeter_norma_exacta (a c : Int) :
    (iota a c).1 * (iota a c).1 + (iota a c).2.1 * (iota a c).2.1
      + (iota a c).2.2 * (iota a c).2.2 = 2 * Q a c := by
  unfold iota
  grind [Q]

/-- **Norma de Weyl**: `|y|^2 = 6 Q`. -/
theorem weyl_norma_dual (a c : Int) :
    (ydual a c).1 * (ydual a c).1 + (ydual a c).2.1 * (ydual a c).2.1
      + (ydual a c).2.2 * (ydual a c).2.2 = 6 * Q a c := by
  unfold ydual
  grind [Q]

/-- La cubica es el producto de las tres coordenadas de Weyl. -/
theorem i3_factores (a c : Int) :
    I3 a c = (ydual a c).1 * (ydual a c).2.1 * (ydual a c).2.2 := by
  unfold I3 ydual
  rfl

/-- **Identidad discriminante**: `I3^2 + 27 (ac(a+c))^2 = 4 Q^3`. -/
theorem discriminante (a c : Int) :
    I3 a c * I3 a c + 27 * (a * c * (a + c)) * (a * c * (a + c))
      = 4 * Q a c * Q a c * Q a c := by
  unfold I3
  grind [Q]

/-! ## 2. Espejos, camaras y raices duplicadas -/

/-- Las tres formas de espejo `2a+c`, `-a+c`, `-a-2c`. -/
def mirrores : List (Int × Int) := [(2, 1), (-1, 1), (-1, -2)]

theorem espejos_tres : mirrores.eraseDups.length = 3 := by decide

/-- Los seis pesos yacen en los espejos: `I3 = 0`. -/
theorem espejos_exactos :
    pesos.all (fun w => I3 w.1 w.2 == 0) = true := by decide

/-- La cubica se factoriza por las tres formas de espejo. -/
theorem espejos_lineas :
    pesos.all (fun w => (2 * w.1 + w.2) * (-w.1 + w.2) * (-w.1 - 2 * w.2)
      == 0) = true := by decide

/-- `I3` se anula si y solo si el vector esta en una de las tres rectas. -/
theorem espejos_cero (a c : Int) :
    I3 a c = 0 ↔ (2 * a + c = 0 ∨ -a + c = 0 ∨ -a - 2 * c = 0) := by
  unfold I3
  constructor
  · intro h
    have h' : (2 * a + c) * ((-a + c) * (-a - 2 * c)) = 0 := by
      rw [← Int.mul_assoc]; exact h
    rcases Int.mul_eq_zero.mp h' with h1 | h2
    · exact Or.inl h1
    · rcases Int.mul_eq_zero.mp h2 with h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h2)
  · rintro (h | h | h) <;> simp [h]

/-- Las seis raices (camaras) tienen `I3 = +-2`. -/
theorem camaras_raices :
    raices.all (fun v => I3 v.1 v.2 == 2 || I3 v.1 v.2 == -2) = true := by
  decide

theorem camaras_positivas :
    (raices.filter (fun v => I3 v.1 v.2 == 2)).length = 3 := by decide

theorem camaras_negativas :
    (raices.filter (fun v => I3 v.1 v.2 == -2)).length = 3 := by decide

/-- Las raices duplicadas (`Q = 4`) tienen `I3 = +-16`. -/
theorem dobles_raices :
    raices.all (fun v => I3 (2 * v.1) (2 * v.2) == 16
      || I3 (2 * v.1) (2 * v.2) == -16) = true := by decide

theorem dobles_positivas :
    (raices.filter (fun v => I3 (2 * v.1) (2 * v.2) == 16)).length = 3 := by
  decide

theorem dobles_negativas :
    (raices.filter (fun v => I3 (2 * v.1) (2 * v.2) == -16)).length = 3 := by
  decide

/-! ## 3. Seudo-invariancia bajo `W(A2) = S3` -/

/-- Una reflexion cambia el signo de `I3`. -/
theorem reflexion_anti (a c : Int) : I3 c a = -I3 a c := by
  unfold I3
  grind

/-- **Seudo-invariancia**: `I3(w.v) = det(w) I3(v)` en raices y pesos. -/
theorem weyl_s3_accion_coxeter :
    weyl.all (fun M => (raices ++ pesos).all (fun v =>
      I3 (app2 M v).1 (app2 M v).2 == det2 M * I3 v.1 v.2)) = true := by
  decide

theorem weyl_det_signo :
    (weyl.filter (fun M => det2 M == 1)).length = 3 ∧
    (weyl.filter (fun M => det2 M == -1)).length = 3 := by decide

/-! ## 4. Censo de los cuatro layouts (datos de Python) -/

theorem h14_raices : (42 : Int) + 32 + 8 + 13 = 95 := by decide
theorem h14_frontera : (95 : Int) + 72 = 167 := by decide
theorem h14_caras : (38 : Int) + 17 + 22 = 77 := by decide
theorem h14_i3 : (42 : Int) + 8 = 50 ∧ 32 + 13 = 45 := by decide
theorem h14_suma : 2 * (42 : Int) - 2 * 32 + 16 * 8 - 16 * 13 = -60 := by decide

theorem h15_raices : (44 : Int) + 32 + 8 + 14 = 98 := by decide
theorem h15_frontera : (98 : Int) + 76 = 174 := by decide
theorem h15_caras : (37 : Int) + 17 + 23 = 77 := by decide
theorem h15_i3 : (44 : Int) + 8 = 52 ∧ 32 + 14 = 46 := by decide
theorem h15_suma : 2 * (44 : Int) - 2 * 32 + 16 * 8 - 16 * 14 = -72 := by decide

theorem limpio_raices : (41 : Int) + 31 + 8 + 13 = 93 := by decide
theorem limpio_frontera : (93 : Int) + 70 = 163 := by decide
theorem limpio_caras : (37 : Int) + 17 + 22 = 76 := by decide
theorem limpio_i3 : (41 : Int) + 8 = 49 ∧ 31 + 13 = 44 := by decide
theorem limpio_suma : 2 * (41 : Int) - 2 * 31 + 16 * 8 - 16 * 13 = -60 := by decide

theorem corona_raices : (138 : Int) + 80 + 8 + 37 = 263 := by decide
theorem corona_frontera : (263 : Int) + 168 = 431 := by decide
theorem corona_caras : (38 : Int) + 17 + 46 = 101 := by decide
theorem corona_i3 : (138 : Int) + 8 = 146 ∧ 80 + 37 = 117 := by decide
theorem corona_suma : 2 * (138 : Int) - 2 * 80 + 16 * 8 - 16 * 37 = -348 := by decide

theorem total_raices : (95 : Int) + 98 + 93 + 263 = 549 := by decide
theorem total_pesos : (72 : Int) + 76 + 70 + 168 = 386 := by decide
theorem total_frontera : (549 : Int) + 386 = 935 := by decide
theorem total_minimas : (265 : Int) + 175 = 440 := by decide
theorem total_dobles : (32 : Int) + 77 = 109 := by decide
theorem total_raices_2 : (440 : Int) + 109 = 549 := by decide
theorem total_caras : (77 : Int) + 77 + 76 + 101 = 331 := by decide
theorem total_equilibradas : (38 : Int) + 37 + 37 + 38 = 150 := by decide
theorem total_positivas : (17 : Int) + 17 + 17 + 17 = 68 := by decide
theorem total_negativas : (22 : Int) + 23 + 22 + 46 = 113 := by decide
theorem total_caras_reparto : (150 : Int) + 68 + 113 = 331 := by decide
theorem total_i3_pos : (265 : Int) + 32 = 297 := by decide
theorem total_i3_neg : (175 : Int) + 77 = 252 := by decide
theorem total_i3 : (297 : Int) + 252 + 386 = 935 := by decide
theorem total_suma : (-60 : Int) + -72 + -60 + -348 = -540 := by decide
theorem total_ciclos : (2 : Int) + 1 + 1 + 2 = 6 := by decide

#print axioms coxeter_norma_exacta
#print axioms weyl_norma_dual
#print axioms discriminante
#print axioms espejos_exactos
#print axioms espejos_cero
#print axioms camaras_raices
#print axioms dobles_raices
#print axioms weyl_s3_accion_coxeter
#print axioms total_frontera

end CoxeterInvariantesA2H25
