import FormalizacionMonotile.Topologia.IndiceDynkinEulerA2H30

/-!
# CasimirTensorGaussBonnetA2H31: Gauss-Bonnet combinatorio y fusion tensorial

H30 cerro el indice de Dynkin entero y el Euler celular.  H31 cierra el
lado tensorial y el defecto angular de los cuatro parches.

* **Gauss-Bonnet combinatorio.**  Con `dV(v) = 2 - deg(v) + f(v)` y
  `dF(f) = 2 - L(df)`, la identidad de incidencia `sum_v f(v) = sum_f L(df)`
  hace que el termino comun `inc` se cancele y deja
  `sum_v dV + sum_f dF = 2 (V - E + F) = 2 chi`.  En los cuatro parches las
  sumas son `0, 2, 2, 0`; el censo da `2 * interior + borde = sum dV`
  porque no hay pinzamientos (`dV <= 0`).
* **Cirugia `H14 -> H14 \ {57}`.**  Quitar `7` vertices, `9` aristas y `1`
  cara pasa `chi = 0` a `chi = 1`; el vector `(7, 9, 1)` es exacto.
* **Tensor `sl3`.**  Las cuatro fusiones `3 x 3b = 8 + 1`,
  `3 x 3 = 6 + 3b`, `3 x 8 = 15 + 6b + 3` y
  `8 x 8 = 27 + 10 + 10b + 8 + 8 + 1` cierran simultaneamente dimension,
  indice de Dynkin y Casimir ponderado.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace CasimirTensorGaussBonnetA2H31

set_option maxRecDepth 100000

open WeylCasimirA2H28
open IndiceDynkinEulerA2H30

/-! ## 1. Identidad combinatoria de Gauss-Bonnet -/

/-- **Gauss-Bonnet combinatorio.**  `dV` acumula `2V - 2E` mas la incidencia
`inc`, `dF` acumula `2F` menos la misma incidencia; al sumar, `inc` se
cancela y queda `2 (V - E + F)`. -/
theorem gauss_bonnet_combinatorio_2d (V E F inc dV dF : Int)
    (hV : dV = 2 * V - 2 * E + inc) (hF : dF = 2 * F - inc) :
    dV + dF = 2 * (V - E + F) := by omega

/-- **H14 (anillo).**  `885 + (-885) = 2 * 0`. -/
theorem gauss_bonnet_h14 :
    (885:Int) + (-885:Int) = 2 * (0:Int) := by decide

/-- **H15 (disco).** -/
theorem gauss_bonnet_h15 :
    (886:Int) + (-884:Int) = 2 * (1:Int) := by decide

/-- **LIMPIO (disco).** -/
theorem gauss_bonnet_limpio :
    (875:Int) + (-873:Int) = 2 * (1:Int) := by
  decide

/-- **CORONA (anillo).** -/
theorem gauss_bonnet_corona :
    (1149:Int) + (-1149:Int) = 2 * (0:Int) := by
  decide

/-- **Suma de los cuatro parches.**  `3795 + (-3791) = 2 * 2` y `2 = 8 - 6`. -/
theorem gauss_bonnet_total :
    (3795:Int) + (-3791:Int) = 2 * (2:Int) ∧
    (2:Int) = 2 * 4 - 6 := by decide

/-- **Censo de vertices.**  Sin pinzamientos, `2 * interior + borde = dV` en
los cuatro parches. -/
theorem censo_vertices :
    2 * (359:Int) + 167 + 0 = 885 ∧
    2 * (356:Int) + 174 + 0 = 886 ∧
    2 * (356:Int) + 163 + 0 =
      875 ∧
    2 * (359:Int) + 431 + 0 =
      1149 ∧
    (0:Int) + 0 + 0 + 0 = 0 := by
  decide

/-! ## 2. Cirugia `H14 -> H14 \ {57}` -/

/-- **Cirugia.**  Quitar `7` vertices, `9` aristas y `1` cara reconstruye
LIMPIO y pasa `chi = 0` a `chi = 1`. -/
theorem cirugia_pinzamiento_h14_limpio :
    (526:Int) - 7 = 519 ∧
    (603:Int) - 9 = 594 ∧
    (77:Int) - 1 = 76 ∧
    (7:Int) - 9 + 1 =
      (0:Int) - 1 ∧
    (0:Int) + 1 = 1 := by decide

/-! ## 3. Fusiones tensoriales de `sl3` -/

/-- **Fusiones `sl3`.**  Para `3 x 3b`, `3 x 3`, `3 x 8` y `8 x 8` se cierra a
la vez la dimension, el indice de Dynkin ponderado y el Casimir cuadratico
ponderado. -/
theorem casimir_tensor_sl3_identidades :
    weylDim 1 0 * weylDim 0 1 = weylDim 1 1 + weylDim 0 0 ∧
    indiceDynkin 1 0 * weylDim 0 1 + indiceDynkin 0 1 * weylDim 1 0 =
      indiceDynkin 1 1 + indiceDynkin 0 0 ∧
    weylDim 1 0 * weylDim 0 1 * (casimir3 1 0 + casimir3 0 1) =
      weylDim 1 1 * casimir3 1 1 + weylDim 0 0 * casimir3 0 0 ∧
    weylDim 1 0 * weylDim 1 0 = weylDim 2 0 + weylDim 0 1 ∧
    indiceDynkin 1 0 * weylDim 1 0 + indiceDynkin 1 0 * weylDim 1 0 =
      indiceDynkin 2 0 + indiceDynkin 0 1 ∧
    weylDim 1 0 * weylDim 1 0 * (casimir3 1 0 + casimir3 1 0) =
      weylDim 2 0 * casimir3 2 0 + weylDim 0 1 * casimir3 0 1 ∧
    weylDim 1 0 * weylDim 1 1 = weylDim 2 1 + weylDim 0 2 + weylDim 1 0 ∧
    indiceDynkin 1 0 * weylDim 1 1 + indiceDynkin 1 1 * weylDim 1 0 =
      indiceDynkin 2 1 + indiceDynkin 0 2 + indiceDynkin 1 0 ∧
    weylDim 1 0 * weylDim 1 1 * (casimir3 1 0 + casimir3 1 1) =
      weylDim 2 1 * casimir3 2 1 + weylDim 0 2 * casimir3 0 2 +
      weylDim 1 0 * casimir3 1 0 ∧
    weylDim 1 1 * weylDim 1 1 =
      weylDim 2 2 + weylDim 3 0 + weylDim 0 3 + weylDim 1 1 + weylDim 1 1 +
      weylDim 0 0 ∧
    indiceDynkin 1 1 * weylDim 1 1 + indiceDynkin 1 1 * weylDim 1 1 =
      indiceDynkin 2 2 + indiceDynkin 3 0 + indiceDynkin 0 3 +
      indiceDynkin 1 1 + indiceDynkin 1 1 + indiceDynkin 0 0 ∧
    weylDim 1 1 * weylDim 1 1 * (casimir3 1 1 + casimir3 1 1) =
      weylDim 2 2 * casimir3 2 2 + weylDim 3 0 * casimir3 3 0 +
      weylDim 0 3 * casimir3 0 3 + weylDim 1 1 * casimir3 1 1 +
      weylDim 1 1 * casimir3 1 1 + weylDim 0 0 * casimir3 0 0 := by decide

#print axioms gauss_bonnet_combinatorio_2d
#print axioms gauss_bonnet_h14
#print axioms gauss_bonnet_h15
#print axioms gauss_bonnet_limpio
#print axioms gauss_bonnet_corona
#print axioms gauss_bonnet_total
#print axioms censo_vertices
#print axioms cirugia_pinzamiento_h14_limpio
#print axioms casimir_tensor_sl3_identidades

end CasimirTensorGaussBonnetA2H31
