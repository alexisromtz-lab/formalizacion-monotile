import FormalizacionMonotile.Hat.P0
import FormalizacionMonotile.Hat.P1_Kernel
import FormalizacionMonotile.Hat.P1_Reescala
import FormalizacionMonotile.Hat.P1_Poda_BBox
import FormalizacionMonotile.Hat.P2_Sustitucion

/-! # P3 — Interfaz pública: un solo nombre para todo lo certificado

Este módulo no demuestra matemática nueva: **ensambla**. Su valor es que un
tercero (o un PR futuro a Mathlib) puede importar `HatP3` y consumir en un solo
objeto lo que hoy vive repartido en cuatro módulos, sin tener que leerlos.

Lo que `certificado` reúne, con su procedencia:

* `referencia_p0` (fuera del bundle) — P0: el parche verifica bajo la
  comprobación **débil** original. Desde H12 no usa `native_decide` —sus
  axiomas son `[propext, Classical.choice, Quot.sound]`—, pero sigue **fuera**
  de `Certificado` porque `check` no afirma interiores disjuntos: su refutación
  formal es `Hat.P1_Exacto`.
* `p1_kernel` — P1: la misma afirmación decidida por el kernel, sin axiomas de
  compilación.
* `puente_xy` — P1: los 77 tiles son la imagen exacta de los de P0 bajo
  `(X, Y) = (2·x_u, 2·y_v)`, y ningún vértice pierde información.
* `signo_en_zsqrt3` — P1_Reescala: el signo del producto cruz entero coincide
  con el del cruz en ℤ[√3] sobre todos los vértices del parche. Cierra el salto
  semántico de P1.
* `poda_arista` — P1_Poda_BBox: si las cajas envolventes de dos aristas son
  disjuntas, `properCross` es falso. La poda por caja de arista deja de ser una
  medición de Python y pasa a ser un teorema del kernel, sin racionales.
* `separacion_cerrada` — P1_Poda_BBox: cajas estrictamente disjuntas ⇒ los dos
  segmentos cerrados no comparten ningún punto. Es más fuerte que `poda_arista`
  (cubre extremos, uniones en T y colinealidad) y se prueba con `omega`: la poda
  no puede esconder una intersección de ningún tipo.
* `sustitucion_*`, `autovector_*`, `cota_*`, `crecimiento` — P2: álgebra de
  sustitución de los cuatro metatiles, autovector exacto en ℤ[√5], y las cotas
  racionales de `φ⁴`.

En el mismo archivo, `huecos` declara lo que **no** está certificado. Un
manifiesto sin su lista de huecos es propaganda.
-/
namespace HatP3

/-- El puente de P1_Reescala, con nombre propio y sin hipótesis extra: la
limpieza de los vértices ya la cobra P1. -/
def DisjuntosZSqrt3 : Prop :=
  ∀ (a b c d : HatP0.Pt),
    a ∈ (HatP0.tiles.map (fun t => t.verts)).flatten →
    b ∈ (HatP0.tiles.map (fun t => t.verts)).flatten →
    c ∈ (HatP0.tiles.map (fun t => t.verts)).flatten →
    d ∈ (HatP0.tiles.map (fun t => t.verts)).flatten →
    HatP0.properCross a b c d =
      HatP1.properCross (HatP1.toXY a) (HatP1.toXY b) (HatP1.toXY c) (HatP1.toXY d)

theorem disjuntos_zsqrt3 : DisjuntosZSqrt3 :=
  fun a b c d ha hb hc hd => HatP1b.bridge_en_el_parche a b c d ha hb hc hd

/-- Sonoridad de la poda por caja de **arista**, la que `pairOK` necesita dentro
del producto 13 × 13: cajas disjuntas implican cruce propio falso. Es la deuda
que antes medía Python; ahora es un teorema citable del kernel. -/
def PodaArista : Prop :=
  ∀ (a b c d : HatP1.Pt),
    HatP1.boxDisj (HatP1.bbox [a, b]) (HatP1.bbox [c, d]) = true →
      HatP1.properCross a b c d = false

theorem poda_arista : PodaArista :=
  fun a b c d h =>
    HatP1.properCross_false_of_boxDisj (a := a) (b := b) (c := c) (d := d) h

/-- Separación de conjuntos **cerrados**: cajas estrictamente disjuntas implican que
los segmentos `[a,b]` y `[c,d]` no comparten ningún punto. Cubre el contacto en
extremos, la unión en T y la colinealidad, que `properCross` no mira. -/
def SeparacionCerrada : Prop :=
  ∀ (a b c d : HatP1.Pt),
    HatP1.boxDisj (HatP1.bbox [a, b]) (HatP1.bbox [c, d]) = true →
      ¬ ∃ p : HatP1.Pt, HatP1.onSeg a b p ∧ HatP1.onSeg c d p

theorem separacion_cerrada : SeparacionCerrada :=
  fun a b c d h =>
    HatP1.not_exists_onSeg_of_boxDisj (a := a) (b := b) (c := c) (d := d) h

/-- El autovector de `φ⁴` es estrictamente positivo en ℤ[√5]. -/
def AutovectorPos : Prop :=
  HatP2.z5sign (HatP2.w.getD 0 HatP2.z50) = 1 ∧
    HatP2.z5sign (HatP2.w.getD 1 HatP2.z50) = 1 ∧
      HatP2.z5sign (HatP2.w.getD 2 HatP2.z50) = 1 ∧
        HatP2.z5sign (HatP2.w.getD 3 HatP2.z50) = 1

theorem autovector_pos : AutovectorPos := HatP2.perron_w_pos

/-- P0 como referencia histórica: desde H12 certifica el `check` débil sin
`native_decide`, pero no afirma interiores disjuntos (`Hat.P1_Exacto`). Por eso
**no** entra en `Certificado`. -/
theorem referencia_p0 : HatP0.check HatP0.tiles = true := HatP0.patch_disjoint

/-- Lo certificado hoy, en un objeto, con la frontera de confianza limpia. -/
structure Certificado where
  /-- Cuántos sombreros de media escala tiene el parche. -/
  sombreros : Nat
  h_sombreros : sombreros = 77
  p1_kernel : HatP1.Disjuntos
  puente_xy : HatP1.Mapeo ∧ HatP1.Cero
  signo_en_zsqrt3 : DisjuntosZSqrt3
  poda_arista : PodaArista
  separacion_cerrada : SeparacionCerrada
  autovector_perron : HatP2.Eigen
  autovector_positivo : AutovectorPos
  cota_inferior : HatP2.z5sign (⟨-67, 30⟩ : HatP2.Z5) = 1
  cota_superior : HatP2.z5sign (⟨168, -75⟩ : HatP2.Z5) = 1
  crecimiento : ((List.range 11).all (fun k => decide ((6 : Int) ^ k ≤ HatP2.totalHats k))) = true

def certificado : Certificado where
  sombreros := 77
  h_sombreros := rfl
  p1_kernel := HatP1.patch_disjoint_kernel
  puente_xy := HatP1.puente
  signo_en_zsqrt3 := disjuntos_zsqrt3
  poda_arista := HatP3.poda_arista
  separacion_cerrada := HatP3.separacion_cerrada
  autovector_perron := HatP2.perron_eigen
  autovector_positivo := autovector_pos
  cota_inferior := HatP2.perron_lower
  cota_superior := HatP2.perron_upper
  crecimiento := HatP2.hats_growth_10

/-- Lo que **no** está certificado, por nombre. No son teoremas: son deudas. -/
def huecos : List String :=
  [ "crecimiento ∀ k: pide matPow_add y distributividad del producto de matrices",
    "semántica del decisor `pairOK`: que `pairOK = true` implique interiores disjuntos no está demostrado en Lean y es **falso** en el parche de referencia: `pairOK_exacto t55 t57 = false` (H11) lo refuta formalmente y `pairOK_exacto` es el predicado que sí describe las 77 fichas; la completitud del criterio exacto de cuatro cláusulas invoca Jordan para polígonos. La poda por caja NO tiene este hueco: `not_exists_onSeg_of_boxDisj` la cierra para toda noción de intersección",
    "Perron–Frobenius como teorema: se certifican sus hipótesis, no el teorema",
    "aperiodicidad del parche: no se afirma; el factor de inflación no entero no la implica",
    "que la tabla de sustitucion de hatviz este completa: reclama 22 de 29 hijos" ]

#print axioms HatP3.certificado
#print axioms HatP3.disjuntos_zsqrt3
#print axioms HatP3.poda_arista
#print axioms HatP3.separacion_cerrada
#print axioms HatP3.autovector_pos

end HatP3
