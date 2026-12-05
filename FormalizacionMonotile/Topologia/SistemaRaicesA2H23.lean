import FormalizacionMonotile.Topologia.GaussBonnetD6H22

/-!
# SistemaRaicesA2H23: raices A2, grupo de Weyl y reticulo de pesos

Las seis unidades de Eisenstein son las raices de `A2` (`G = ((2,1),(1,2))`,
norma `2`, productos en `{-2,-1,1,2}`, Cartan de determinante `3`).  Las seis
raices dan solo **tres** reflexiones (involuciones de determinante `-1`) y
generan `W(A2) = S3` de orden `6`, regular sobre las raices y con las seis
permutaciones sobre las tres rectas.  `D6 = W union (-W)` tiene orden `12` y
coincide con las doce matrices de `H22`.  El reticulo de pesos `P = Q^*`
contiene a `Q = L = Z^2` con indice `3`; sus seis minimales (`Q = 3`) tienen
colores `1,1,1,2,2,2`.  Raices y pesos explican las dos orbitas de direcciones
de `H22` (pares e impares) y el reparto `549 + 386 = 935` de la frontera de
los cuatro layouts.  La completitud de la lista de seis pesos se verifica en
Python; Lean certifica que esos seis son soluciones minimales con sus colores.

Sin `sorry`, sin `native_decide` y sin axiomas propios; solo `Int`.
-/

namespace SistemaRaicesA2H23

open SimetriaAreaH19 GaloisIsometriaH20 GiroEstabilidadH21 GaussBonnetD6H22

/-! ## 1. La forma de `A2` y las seis raices -/
/-- Forma bilineal de `A2` en la carta `(a, c)`: `v^T G w`, `G = ((2,1),(1,2))`. -/
def gforma (v w : Int × Int) : Int :=
  2 * v.1 * w.1 + v.1 * w.2 + v.2 * w.1 + 2 * v.2 * w.2

/-- Las seis raices: las unidades de Eisenstein. -/
def raices : List (Int × Int) :=
  [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

theorem raices_tamano : raices.length = 6 := by decide

theorem raices_norma : raices.all (fun v => gforma v v == 2) = true := by decide

theorem productos_internos :
    raices.all (fun v => raices.all (fun w =>
      let k := gforma v w
      k == -2 || k == -1 || k == 1 || k == 2)) = true := by decide

/-- Matriz de Cartan de los simples `(1,0)` y `(-1,1)`: `[[2,-1],[-1,2]]`. -/
theorem cartan_diagonal :
    gforma (1, 0) (1, 0) = 2 ∧ gforma (-1, 1) (-1, 1) = 2 := by decide
theorem cartan_cruzada :
    gforma (1, 0) (-1, 1) = -1 ∧ gforma (-1, 1) (1, 0) = -1 := by decide
theorem cartan_det : 2 * 2 - (-1) * (-1) = (3 : Int) := by decide

/-! ## 2. Reflexiones `s_alfa` -/
/-- Reflexion `s_alfa(v) = v - <v,alfa> alfa`. -/
def reflex (al v : Int × Int) : Int × Int :=
  (v.1 - gforma v al * al.1, v.2 - gforma v al * al.2)

/-- Matriz de `s_alfa` en la base `(1, zeta6)`. -/
def matrizReflex (al : Int × Int) : Mat2 :=
  ((reflex al (1, 0)).1, (reflex al (0, 1)).1,
   (reflex al (1, 0)).2, (reflex al (0, 1)).2)

/-- Las **tres** reflexiones distintas que producen las seis raices. -/
def matricesReflex : List Mat2 :=
  [(-1, -1, 0, 1), (0, 1, 1, 0), (1, 0, -1, -1)]

theorem reflexiones_tres :
    raices.all (fun al => matricesReflex.contains (matrizReflex al)) = true := by
  decide

theorem reflexiones_distintas : matricesReflex.eraseDups.length = 3 := by decide

theorem reflexiones_involucion :
    matricesReflex.all (fun M => mat2mul M M == ident2 && det2 M == -1) = true := by
  decide

theorem reflexiones_permutan :
    matricesReflex.all (fun M => raices.all (fun v =>
      raices.contains (app2 M v))) = true := by decide

theorem reflexion_alfa :
    raices.all (fun al => reflex al al == (-al.1, -al.2)) = true := by decide

theorem reflexion_signo :
    raices.all (fun al =>
      matrizReflex (-al.1, -al.2) == matrizReflex al) = true := by decide

/-! ## 3. Ordenes de los productos de reflexiones -/
theorem productos_orden3 :
    raices.all (fun al => raices.all (fun be =>
      if gforma al be == 1 || gforma al be == -1 then
        let M := mat2mul (matrizReflex al) (matrizReflex be)
        (M != ident2) && (mat2mul (mat2mul M M) M == ident2)
      else true)) = true := by decide

theorem productos_identidad :
    raices.all (fun al => raices.all (fun be =>
      if gforma al be == 2 || gforma al be == -2 then
        mat2mul (matrizReflex al) (matrizReflex be) == ident2
      else true)) = true := by decide

theorem pares_orden3 :
    (raices.map (fun al =>
      (raices.filter (fun be =>
        gforma al be == 1 || gforma al be == -1)).length)).sum = 24 := by
  decide

theorem pares_identidad :
    (raices.map (fun al =>
      (raices.filter (fun be =>
        gforma al be == 2 || gforma al be == -2)).length)).sum = 12 := by
  decide

/-! ## 4. `W(A2) = S3` de orden `6` -/
/-- Las seis matrices de `W(A2)`. -/
def weyl : List Mat2 :=
  [(1, 0, 0, 1), (-1, -1, 0, 1), (-1, -1, 1, 0),
   (0, 1, -1, -1), (0, 1, 1, 0), (1, 0, -1, -1)]

theorem weyl_orden_seis : weyl.length = 6 := by decide
theorem weyl_distintos : weyl.eraseDups.length = 6 := by decide

theorem weyl_contiene_generadores :
    matricesReflex.all (fun B => weyl.contains B) = true := by decide

theorem weyl_cerrado :
    weyl.all (fun A => matricesReflex.all (fun B =>
      weyl.contains (mat2mul A B) && weyl.contains (mat2mul B A))) = true := by
  decide

theorem weyl_determinantes :
    (weyl.filter (fun M => det2 M == 1)).length = 3 ∧
    (weyl.filter (fun M => det2 M == -1)).length = 3 := by decide

/-- Recta `{v, -v}` con representante lexicografico minimo. -/
def linea (v : Int × Int) : Int × Int :=
  if v.1 < 0 then v
  else if 0 < v.1 then (-v.1, -v.2)
  else if v.2 < 0 then v
  else (-v.1, -v.2)

/-- Las tres rectas de raices. -/
def lineas : List (Int × Int) := [(-1, 0), (-1, 1), (0, -1)]

theorem lineas_tres : lineas.eraseDups.length = 3 := by decide

theorem lineas_raices :
    raices.all (fun v => lineas.contains (linea v)) = true := by decide

theorem weyl_permuta_rectas :
    weyl.all (fun M =>
      (lineas.map (fun l => linea (app2 M l))).eraseDups.length == 3) = true := by
  decide

theorem weyl_seis_permutaciones :
    (weyl.map (fun M => lineas.map (fun l => linea (app2 M l)))).eraseDups.length
      = 6 := by decide

theorem weyl_orbita_raices :
    (weyl.map (fun M => app2 M (1, 0))).eraseDups.length = 6 := by decide

theorem weyl_transitiva :
    raices.all (fun v => weyl.any (fun M => app2 M (1, 0) == v)) = true := by
  decide

/-! ## 5. `D6 = W union (-W)` -/
/-- Signo global de una matriz. -/
def negM (M : Mat2) : Mat2 := (-M.1, -M.2.1, -M.2.2.1, -M.2.2.2)

/-- `D6` como `W` junto con `-W`. -/
def d6 : List Mat2 := weyl ++ weyl.map negM

theorem d6_doce : d6.eraseDups.length = 12 := by decide

theorem weyl_sin_negativos :
    weyl.all (fun M => !(weyl.contains (negM M))) = true := by decide

theorem d6_coincide_con_matricesD6 :
    d6.all (fun M => matricesD6.contains M) = true := by decide

theorem d6_simetria_raices :
    d6.all (fun M => raices.all (fun v =>
      raices.contains (app2 M v))) = true := by decide

theorem d6_transitiva_raices :
    raices.all (fun v => d6.any (fun M => app2 M (1, 0) == v)) = true := by
  decide

/-! ## 6. Reticulo de pesos `P = Q^*` -/
/-- Los seis pesos minimales de `A2` (norma `3`). -/
def pesos : List (Int × Int) :=
  [(1, 1), (-1, 2), (2, -1), (-1, -1), (1, -2), (-2, 1)]

theorem pesos_tamano : pesos.length = 6 := by decide
theorem pesos_norma : pesos.all (fun w => Q w.1 w.2 == 3) = true := by decide
theorem pesos_en_P : pesos.all (fun w => (w.1 - w.2) % 3 == 0) = true := by decide

theorem pesos_colores :
    (pesos.filter (fun w => (w.1 + w.2) % 3 == 1)).length = 3 ∧
    (pesos.filter (fun w => (w.1 + w.2) % 3 == 2)).length = 3 := by decide

/-! ## 7. Direcciones pares (raices) e impares (pesos) -/
/-- Exponentes de las seis direcciones de raiz. -/
def dirsRaices : List Int := [0, 2, 4, 6, 8, 10]

/-- Exponentes de las seis direcciones de peso. -/
def dirsPesos : List Int := [1, 3, 5, 7, 9, 11]

theorem dirs_raices_pares : dirsRaices.all (fun k => k % 2 == 0) = true := by
  decide

theorem dirs_pesos_impares : dirsPesos.all (fun k => k % 2 == 1) = true := by
  decide

theorem dirs_raices_orbita : dirsRaices = orbita dirD6 0 := by decide
theorem dirs_pesos_orbita : dirsPesos = orbita dirD6 1 := by decide

theorem dirs_particion :
    (dirsRaices ++ dirsPesos).eraseDups.length = 12 := by decide

/-! ## 8. Censo de los cuatro layouts -/
theorem h14_reparto : (95 : Int) + 72 = 167 := by decide
theorem h15_reparto : (98 : Int) + 76 = 174 := by decide
theorem limpio_reparto : (93 : Int) + 70 = 163 := by decide
theorem corona_reparto : (263 : Int) + 168 = 431 := by decide

theorem frontera_total :
    (167 : Int) + 174 + 163 + 431 = 935 := by decide
theorem raices_total : (95 : Int) + 98 + 93 + 263 = 549 := by decide
theorem pesos_total : (72 : Int) + 76 + 70 + 168 = 386 := by decide
theorem vertices_en_Q : (526 : Int) + 530 + 519 + 790 = 2365 := by decide

#print axioms raices_norma
#print axioms cartan_det
#print axioms reflexiones_tres
#print axioms reflexiones_involucion
#print axioms productos_orden3
#print axioms weyl_orden_seis
#print axioms weyl_seis_permutaciones
#print axioms d6_doce
#print axioms pesos_colores

end SistemaRaicesA2H23
