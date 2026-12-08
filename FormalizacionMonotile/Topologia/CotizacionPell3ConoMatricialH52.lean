import FormalizacionMonotile.Topologia.AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51

/-!
# CotizacionPell3ConoMatricialH52

H52 abre la segunda mitad del ciclo H51--H60 con cuatro piezas exactas y
encadenadas, todas sobre `Int` y sin Mathlib:

* **Cotizacion racional exacta de `sqrt 3`.**  Con `a_n + b_n sqrt 3 =
  (2 + sqrt 3)^n`, el extremo inferior `a_n/b_n - 1/(b_n (a_n + b_n))` y el
  superior `a_n/b_n - 1/(b_n (a_n + 2 b_n))` encierran `sqrt 3`; la prueba es
  la identidad entera que mide el hueco: el cuadrado del numerador inferior
  dista del triple del cuadrado del denominador exactamente `2 b_n^2`, y el
  superior exactamente `b_n^2`.  El ancho de la cotizacion es
  `1/((a_n + b_n)(a_n + 2 b_n))`, que cabe en `1/b_n^2`.

* **Rigidez del centralizador de `D12` en rango 4.**  Toda matriz `M` que
  conmuta con los dos generadores `rotM`, `conjM` es de la forma
  `M = u I + v J` con `J = M_Spec - 2 I`; la representacion es unica y
  `(u I + v J)^2 = (u^2 + 3 v^2) I + 2 u v J`, con
  `det(u I + v J) = (u^2 - 3 v^2)^2`.  El unico nilpotente es `0` y, por
  tanto, **toda diferencial equivariante de rango 4 con `d^2 = 0` es nula**.

* **Cono de la aplicacion matricial.**  Para `F = u I + v J` se definen las
  tres diferenciales del cono `Cone(F)` y se prueba `d_1 d_2 = 0`,
  `d_2 d_3 = 0`, la equivariancia bajo todo `g` que conmute con `F` (las `24`
  simetrias de `D12` y todas las unidades `+-M_Spec^{+-n}`) y la aciclicidad
  con inversa entera explicita: si `G F = I = F G`, el cono es aciclico en
  los cuatro grados.

* **Naturalidad de la sucesion exacta corta.**  `0 -> D -> Cone(F) -> C[1]
  -> 0` es exacta, escindida y natural: inclusion `i(y) = (y, 0)`, proyeccion
  `p(y, x) = x`, seccion `s(x) = (0, x)`, y todo cuadrado conmutativo
  `u F = F' v` induce un mapa de complejos que conmuta con `i`, con `p` y con
  las tres diferenciales.

La cotizacion racional y la rigidez del centralizador se auditan ademas con
`scripts/cotizacion_pell3_cono_matricial_h52.py`, que recalcula todo desde
cero sin importar `homologia_z12` ni este modulo.
-/

set_option maxHeartbeats 1000000

namespace CotizacionPell3ConoMatricialH52

open AnomaliaCubicaHodgeNormaZ12H32
open InflacionSpectreZ12EulerHodgeH35
open ReticuloHermiticoConoDiferencialH39
open DiedralD12ConectorConoAdicionSpectreH41
open CayleyHamiltonSpectreNaturalidadConoPellH43
open GeneradorHiperbolicoSpectreExactaConoCatalanPellH47
open CentralizadorSpectreSucesionConoPellH42
open Pell3CartanKillingSpectreH36
open AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51

/-! ## 1. Cotizacion racional exacta de `sqrt 3` -/

/-- Un cuadrado de entero nunca es negativo. -/
theorem int_cuadrado_no_negativo (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    rw [← Int.neg_mul_neg a a]
    exact Int.mul_nonneg h' h'

/-- **Positividad de los convergentes**: `a_n > 0` y `b_n >= 0`. -/
theorem parMu_pos (n : Nat) : 0 < (parMu n).1 ∧ 0 ≤ (parMu n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [parMu_succ]
      constructor <;> omega

/-- **El denominador es positivo** a partir del primer paso. -/
theorem parMu_b_pos (n : Nat) : 0 < (parMu (n + 1)).2 := by
  rw [parMu_succ]
  have h := parMu_pos n
  omega

/-- **Extremo inferior de la cotizacion.**  El cuadrado de
`(a c - 1)` queda por debajo de `3 (b c)^2` con `c = a + b`: el hueco vale
exactamente `2 b^2`. -/
theorem cotizacion_inferior (n : Nat) :
    let a := (parMu (n + 1)).1
    let b := (parMu (n + 1)).2
    let c := a + b
    (a * c - 1) * (a * c - 1) < 3 * ((b * c) * (b * c)) := by
  intro a b c
  have hp : a * a - 3 * (b * b) = 1 := pell3_invariante_inflacion (n + 1)
  have hb : 0 < b := parMu_b_pos n
  have hid : 3 * ((b * c) * (b * c)) - (a * c - 1) * (a * c - 1) =
      2 * (b * b) := by
    grind
  have hpos : 0 < 2 * (b * b) := by
    have hbb : 0 < b * b := Int.mul_pos hb hb
    omega
  omega

/-- **Extremo superior de la cotizacion.**  El cuadrado de `(a c - 1)` supera
a `3 (b c)^2` con `c = a + 2 b`: el hueco vale exactamente `b^2`. -/
theorem cotizacion_superior (n : Nat) :
    let a := (parMu (n + 1)).1
    let b := (parMu (n + 1)).2
    let c := a + 2 * b
    3 * ((b * c) * (b * c)) < (a * c - 1) * (a * c - 1) := by
  intro a b c
  have hp : a * a - 3 * (b * b) = 1 := pell3_invariante_inflacion (n + 1)
  have hb : 0 < b := parMu_b_pos n
  have hid : (a * c - 1) * (a * c - 1) - 3 * ((b * c) * (b * c)) =
      b * b := by
    grind
  have hpos : 0 < b * b := Int.mul_pos hb hb
  omega

/-- **Ancho de la cotizacion.**  Los denominadores de los dos extremos son
`b (a + b)` y `b (a + 2 b)`; el ancho `1/((a+b)(a+2b))` cabe en `1/b^2`
porque `b^2 < (a+b)(a+2b)`. -/
theorem ancho_cotizacion (n : Nat) :
    let a := (parMu (n + 1)).1
    let b := (parMu (n + 1)).2
    b * b < (a + b) * (a + 2 * b) := by
  intro a b
  have ha : 0 < a := (parMu_pos (n + 1)).1
  have hbp : 0 < b := parMu_b_pos n
  have hpq : 0 < a * b := Int.mul_pos ha hbp
  have hq : 0 < b * b := Int.mul_pos hbp hbp
  have hr : 0 ≤ a * a := int_cuadrado_no_negativo a
  grind

/-- Los convergentes de Pell-3 son una cotizacion de `sqrt 3` cuyo ancho cabe
en `1/b_n^2`: las tres desigualdades anteriores, empaquetadas. -/
theorem cotizacion_pell3 (n : Nat) :
    (let a := (parMu (n + 1)).1
     let b := (parMu (n + 1)).2
     let c := a + b
     (a * c - 1) * (a * c - 1) < 3 * ((b * c) * (b * c))) ∧
    (let a := (parMu (n + 1)).1
     let b := (parMu (n + 1)).2
     let c := a + 2 * b
     3 * ((b * c) * (b * c)) < (a * c - 1) * (a * c - 1)) ∧
    (let a := (parMu (n + 1)).1
     let b := (parMu (n + 1)).2
     b * b < (a + b) * (a + 2 * b)) :=
  ⟨cotizacion_inferior n, cotizacion_superior n, ancho_cotizacion n⟩

/-! ## 2. Rigidez del centralizador de `D12` -/

/-- **El centralizador de `D12` es `{u I + v J}`.**  Toda matriz `4 x 4` que
conmuta con los dos generadores del grupo diedral es combinacion entera de la
identidad y del generador hiperbolico `J = M_Spec - 2 I`.  La prueba extrae
las 16 entradas y resuelve el sistema lineal por `omega`: no interviene
ninguna nocion de dimension ni de espacio vectorial. -/
theorem centralizador_forma (M : M4)
    (hrot : mulM4 M rotM = mulM4 rotM M)
    (hconj : mulM4 M conjM = mulM4 conjM M) :
    ∃ u v : Int, M = combinacionJ u v := by
  obtain ⟨a00, a01, a02, a03, a10, a11, a12, a13,
          a20, a21, a22, a23, a30, a31, a32, a33⟩ := M
  refine ⟨a00, a01, ?_⟩
  simp [mulM4, rotM, conjM, combinacionJ, combinacionM4, sumaM4,
    escalaM4, idM4, specM] at hrot hconj ⊢
  omega

/-- **La representacion es unica.**  `u I + v J = 0` solo si `u = v = 0`;
las entradas `(0,0)` y `(0,1)` de la combinacion son exactamente `u` y `v`. -/
theorem centralizador_libre (u v : Int) :
    combinacionJ u v = ceroM4 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have h00 := congrArg (fun M : M4 => M.a00) h
    have h01 := congrArg (fun M : M4 => M.a01) h
    simp [combinacionJ, combinacionM4, sumaM4, escalaM4, idM4, specM,
      ceroM4] at h00 h01
    omega
  · rintro ⟨rfl, rfl⟩
    decide

/-- **Cuadrado en el anillo `Z[J]`**: `(u I + v J)^2 =
(u^2 + 3 v^2) I + 2 u v J`. -/
theorem cuadrado_forma (u v : Int) :
    mulM4 (combinacionJ u v) (combinacionJ u v) =
      combinacionJ (u * u + 3 * (v * v)) (2 * u * v) := by
  rw [combinacionJ_mul]
  congr 1 <;> grind

/-- **Determinante de la forma general**: `det(u I + v J) = (u^2 - 3 v^2)^2`. -/
theorem det_forma (u v : Int) :
    detM4 (combinacionJ u v) =
      (u * u - 3 * (v * v)) * (u * u - 3 * (v * v)) := by
  have hid : (u - 2 * v) * (u - 2 * v) + 4 * (u - 2 * v) * v + v * v =
      u * u - 3 * (v * v) := by grind
  rw [combinacionJ, det_combinacion, hid]

/-- **No hay nilpotentes no nulos**: `(u I + v J)^2 = 0` implica `u = v = 0`.
La entrada `(0,0)` del cuadrado es `u^2 + 3 v^2`, suma de cuadrados no
negativos. -/
theorem nilpotente_forma (u v : Int)
    (h : mulM4 (combinacionJ u v) (combinacionJ u v) = ceroM4) :
    u = 0 ∧ v = 0 := by
  rw [cuadrado_forma] at h
  have h00 := congrArg (fun M : M4 => M.a00) h
  have h00' : u * u + 3 * (v * v) = 0 := by
    simp [combinacionJ, combinacionM4, sumaM4, escalaM4, idM4, specM,
      ceroM4] at h00
    grind
  have hu : 0 ≤ u * u := int_cuadrado_no_negativo u
  have hv : 0 ≤ v * v := int_cuadrado_no_negativo v
  have hu0 : u * u = 0 := by omega
  have hv0 : v * v = 0 := by omega
  constructor
  · rcases Int.mul_eq_zero.mp hu0 with h | h <;> exact h
  · rcases Int.mul_eq_zero.mp hv0 with h | h <;> exact h

/-- **Obstruccion de rango 4.**  Toda diferencial equivariante sobre `Z^4`
—esto es, toda `d` que conmuta con `D12`— con `d^2 = 0` es necesariamente
nula: no hay complejos equivariantes no triviales de rango 4 sobre este
reticulo. -/
theorem obstruccion_diferencial (d : M4)
    (hrot : mulM4 d rotM = mulM4 rotM d)
    (hconj : mulM4 d conjM = mulM4 conjM d)
    (hd : mulM4 d d = ceroM4) : d = ceroM4 := by
  obtain ⟨u, v, rfl⟩ := centralizador_forma d hrot hconj
  have h := nilpotente_forma u v hd
  rw [h.1, h.2]
  decide

/-! ## 3. Cono de la aplicacion matricial -/

/-- Accion diagonal de `(u, v)` sobre `Z^4 + Z^4`. -/
def actDiag (u v : M4) (p : Z12 × Z12) : Z12 × Z12 :=
  (actM4 u p.1, actM4 v p.2)

/-- Accion diagonal de un solo `g` sobre `Z^4 + Z^4`. -/
def actPar (g : M4) (p : Z12 × Z12) : Z12 × Z12 := actDiag g g p

/-- Primera diferencial del cono: `(y, x) -> F x`. -/
def dc1 (F : M4) (p : Z12 × Z12) : Z12 := actM4 F p.2

/-- Segunda diferencial del cono: `(z, y) -> (F y, 0)`. -/
def dc2 (F : M4) (p : Z12 × Z12) : Z12 × Z12 := (actM4 F p.2, ceroZ)

/-- Tercera diferencial del cono: `x -> (F x, 0)`. -/
def dc3 (F : M4) (v : Z12) : Z12 × Z12 := (actM4 F v, ceroZ)

/-- `d_1 d_2 = 0`. -/
theorem dc1_dc2 (F : M4) (p : Z12 × Z12) : dc1 F (dc2 F p) = ceroZ := by
  simp [dc1, dc2, actM4, ceroZ]

/-- `d_2 d_3 = 0`. -/
theorem dc2_dc3 (F : M4) (v : Z12) : dc2 F (dc3 F v) = (ceroZ, ceroZ) := by
  simp [dc2, dc3, actM4, ceroZ]

/-- El complejo del cono es un complejo: las dos composiciones se anulan. -/
theorem dc_dos_nulo (F : M4) :
    (∀ p : Z12 × Z12, dc1 F (dc2 F p) = ceroZ) ∧
    (∀ v : Z12, dc2 F (dc3 F v) = (ceroZ, ceroZ)) :=
  ⟨dc1_dc2 F, dc2_dc3 F⟩

/-- **Equivariancia del cono**: si `g` conmuta con `F`, conmuta con las tres
diferenciales. -/
theorem dc_equivariantes (F g : M4) (h : mulM4 g F = mulM4 F g)
    (p : Z12 × Z12) (v : Z12) :
    actM4 g (dc1 F p) = dc1 F (actPar g p) ∧
    actPar g (dc2 F p) = dc2 F (actPar g p) ∧
    actPar g (dc3 F v) = dc3 F (actM4 g v) := by
  have h1 : actM4 g (actM4 F p.2) = actM4 F (actM4 g p.2) := by
    calc actM4 g (actM4 F p.2) = actM4 (mulM4 g F) p.2 := by rw [act_mulM4]
      _ = actM4 (mulM4 F g) p.2 := by rw [h]
      _ = actM4 F (actM4 g p.2) := by rw [act_mulM4]
  have h2 : actM4 g (actM4 F v) = actM4 F (actM4 g v) := by
    calc actM4 g (actM4 F v) = actM4 (mulM4 g F) v := by rw [act_mulM4]
      _ = actM4 (mulM4 F g) v := by rw [h]
      _ = actM4 F (actM4 g v) := by rw [act_mulM4]
  refine ⟨?_, ?_, ?_⟩
  · show actM4 g (actM4 F p.2) = actM4 F (actM4 g p.2)
    exact h1
  · refine Prod.ext ?_ ?_
    · show actM4 g (actM4 F p.2) = actM4 F (actM4 g p.2)
      exact h1
    · show actM4 g ceroZ = ceroZ
      simp [actM4, ceroZ]
  · refine Prod.ext ?_ ?_
    · show actM4 g (actM4 F v) = actM4 F (actM4 g v)
      exact h2
    · show actM4 g ceroZ = ceroZ
      simp [actM4, ceroZ]

/-- **El anillo `Z[J]` es conmutativo** en `M_4(Z)`. -/
theorem combinacionJ_conmuta (u v u' v' : Int) :
    mulM4 (combinacionJ u v) (combinacionJ u' v') =
      mulM4 (combinacionJ u' v') (combinacionJ u v) := by
  rw [combinacionJ_mul, combinacionJ_mul]
  congr 1 <;> grind

/-- `J` conmuta con las `24` simetrias de `D12`, luego toda la forma
`u I + v J` tambien. -/
theorem combinacionJ_conmuta_mem_d12M (u v : Int) (M : M4) (h : M ∈ d12M) :
    mulM4 (combinacionJ u v) M = mulM4 M (combinacionJ u v) :=
  combinacionM4_conmuta_mem_d12M (u - 2 * v) v M h

/-- **Equivariancia bajo `D12`** del cono `Cone(u I + v J)`. -/
theorem dc_equivariantes_d12 (u v : Int) (M : M4) (h : M ∈ d12M)
    (p : Z12 × Z12) (w : Z12) :
    actM4 M (dc1 (combinacionJ u v) p) =
        dc1 (combinacionJ u v) (actPar M p) ∧
    actPar M (dc2 (combinacionJ u v) p) =
        dc2 (combinacionJ u v) (actPar M p) ∧
    actPar M (dc3 (combinacionJ u v) w) =
        dc3 (combinacionJ u v) (actM4 M w) :=
  dc_equivariantes (combinacionJ u v) M
    (combinacionJ_conmuta_mem_d12M u v M h).symm p w

/-- **Equivariancia bajo las potencias del Spectre**, que son unidades del
mismo anillo `Z[J]`. -/
theorem dc_equivariantes_espectre (u v : Int) (n : Nat)
    (p : Z12 × Z12) (w : Z12) :
    actM4 (potenciaM4 specM n) (dc1 (combinacionJ u v) p) =
        dc1 (combinacionJ u v) (actPar (potenciaM4 specM n) p) ∧
    actPar (potenciaM4 specM n) (dc2 (combinacionJ u v) p) =
        dc2 (combinacionJ u v) (actPar (potenciaM4 specM n) p) ∧
    actPar (potenciaM4 specM n) (dc3 (combinacionJ u v) w) =
        dc3 (combinacionJ u v) (actM4 (potenciaM4 specM n) w) := by
  have h : mulM4 (potenciaM4 specM n) (combinacionJ u v) =
      mulM4 (combinacionJ u v) (potenciaM4 specM n) := by
    rw [potencia_specM_combinacionJ]
    exact combinacionJ_conmuta (parMu n).1 (parMu n).2 u v
  exact dc_equivariantes (combinacionJ u v) (potenciaM4 specM n) h p w

/-- **Inyectividad de `d_3`** cuando `F` tiene inversa `G`. -/
theorem dc3_inyectiva (F G : M4) (hGF : mulM4 G F = idM4)
    (u v : Z12) (h : dc3 F u = dc3 F v) : u = v := by
  have h1 : actM4 F u = actM4 F v := congrArg Prod.fst h
  calc u = actM4 idM4 u := by simp [actM4, idM4]
    _ = actM4 (mulM4 G F) u := by rw [hGF]
    _ = actM4 G (actM4 F u) := by rw [act_mulM4]
    _ = actM4 G (actM4 F v) := by rw [h1]
    _ = actM4 (mulM4 G F) v := by rw [act_mulM4]
    _ = actM4 idM4 v := by rw [hGF]
    _ = v := by simp [actM4, idM4]

/-- **`d_1` es sobreyectiva** cuando `F G = I`. -/
theorem dc1_sobre (F G : M4) (hFG : mulM4 F G = idM4) (y : Z12) :
    ∃ p : Z12 × Z12, dc1 F p = y := by
  refine ⟨(ceroZ, actM4 G y), ?_⟩
  simp only [dc1]
  calc actM4 F (actM4 G y) = actM4 (mulM4 F G) y := by rw [act_mulM4]
    _ = actM4 idM4 y := by rw [hFG]
    _ = y := by simp [actM4, idM4]

/-- **Exactitud en `Cone_1`**: el nucleo de `d_1` es la imagen de `d_2`. -/
theorem dc1_exacto (F G : M4) (hFG : mulM4 F G = idM4)
    (hGF : mulM4 G F = idM4)
    (p : Z12 × Z12) (h : dc1 F p = ceroZ) :
    ∃ q : Z12 × Z12, dc2 F q = p := by
  obtain ⟨p1, p2⟩ := p
  have hp : actM4 F p2 = ceroZ := h
  have h2 : p2 = ceroZ := by
    calc p2 = actM4 idM4 p2 := by simp [actM4, idM4]
      _ = actM4 (mulM4 G F) p2 := by rw [hGF]
      _ = actM4 G (actM4 F p2) := by rw [act_mulM4]
      _ = actM4 G ceroZ := by rw [hp]
      _ = ceroZ := by simp [actM4, ceroZ]
  have hG : actM4 F (actM4 G p1) = p1 := by
    calc actM4 F (actM4 G p1) = actM4 (mulM4 F G) p1 := by rw [act_mulM4]
      _ = actM4 idM4 p1 := by rw [hFG]
      _ = p1 := by simp [actM4, idM4]
  exact ⟨(ceroZ, actM4 G p1), by simp [dc2, h2, hG]⟩

/-- **Exactitud en `Cone_2`**: el nucleo de `d_2` es la imagen de `d_3`. -/
theorem dc2_exacto (F G : M4) (hFG : mulM4 F G = idM4)
    (hGF : mulM4 G F = idM4)
    (p : Z12 × Z12) (h : dc2 F p = (ceroZ, ceroZ)) :
    ∃ x : Z12, dc3 F x = p := by
  obtain ⟨p1, p2⟩ := p
  have hp : actM4 F p2 = ceroZ := congrArg Prod.fst h
  have h2 : p2 = ceroZ := by
    calc p2 = actM4 idM4 p2 := by simp [actM4, idM4]
      _ = actM4 (mulM4 G F) p2 := by rw [hGF]
      _ = actM4 G (actM4 F p2) := by rw [act_mulM4]
      _ = actM4 G ceroZ := by rw [hp]
      _ = ceroZ := by simp [actM4, ceroZ]
  have hG : actM4 F (actM4 G p1) = p1 := by
    calc actM4 F (actM4 G p1) = actM4 (mulM4 F G) p1 := by rw [act_mulM4]
      _ = actM4 idM4 p1 := by rw [hFG]
      _ = p1 := by simp [actM4, idM4]
  exact ⟨actM4 G p1, by simp [dc3, h2, hG]⟩

/-- **El cono de una aplicacion invertible es aciclico.**  Con inversa entera
explicita `G` de `F`, los cuatro grupos de homologia del cono se anulan:
`d_1` es sobreyectiva, su nucleo es la imagen de `d_2`, el nucleo de `d_2` es
la imagen de `d_3`, y `d_3` es inyectiva. -/
theorem cono_aciclico (F G : M4)
    (hFG : mulM4 F G = idM4) (hGF : mulM4 G F = idM4) :
    (∀ y : Z12, ∃ p : Z12 × Z12, dc1 F p = y) ∧
    (∀ p : Z12 × Z12, dc1 F p = ceroZ → ∃ q, dc2 F q = p) ∧
    (∀ p : Z12 × Z12, dc2 F p = (ceroZ, ceroZ) → ∃ x, dc3 F x = p) ∧
    (∀ u v : Z12, dc3 F u = dc3 F v → u = v) :=
  ⟨dc1_sobre F G hFG, dc1_exacto F G hFG hGF, dc2_exacto F G hFG hGF,
    dc3_inyectiva F G hGF⟩

/-- **El cono del Spectre es aciclico** con inversa entera `2 I - J`. -/
theorem cono_espectre_aciclico :
    (∀ y : Z12, ∃ p : Z12 × Z12, dc1 specM p = y) ∧
    (∀ p : Z12 × Z12, dc1 specM p = ceroZ → ∃ q, dc2 specM q = p) ∧
    (∀ p : Z12 × Z12, dc2 specM p = (ceroZ, ceroZ) → ∃ x, dc3 specM x = p) ∧
    (∀ u v : Z12, dc3 specM u = dc3 specM v → u = v) := by
  have h := inversa_spectre_bilateral
  exact cono_aciclico specM inversaSpec h.1 h.2

/-! ## 4. Naturalidad de la sucesion exacta corta -/

/-- Inclusion `i(y) = (y, 0)` de `D` en el cono. -/
def incluir (y : Z12) : Z12 × Z12 := (y, ceroZ)

/-- Proyeccion `p(y, x) = x` del cono sobre `C[1]`. -/
def proyectar (p : Z12 × Z12) : Z12 := p.2

/-- Seccion `s(x) = (0, x)` de la sucesion escindida. -/
def seccion (x : Z12) : Z12 × Z12 := (ceroZ, x)

/-- La composicion `p i` es nula. -/
theorem proyeccion_inclusion (y : Z12) : proyectar (incluir y) = ceroZ := rfl

/-- La seccion escinde la proyeccion: `p s = id`. -/
theorem proyeccion_seccion (x : Z12) : proyectar (seccion x) = x := rfl

/-- La inclusion es inyectiva. -/
theorem inclusion_inyectiva (y y' : Z12) (h : incluir y = incluir y') : y = y' :=
  congrArg Prod.fst h

/-- **Exactitud en el termino medio**: el nucleo de la proyeccion es la imagen
de la inclusion. -/
theorem exacta_en_el_medio (p : Z12 × Z12) (h : proyectar p = ceroZ) :
    ∃ y : Z12, incluir y = p := by
  obtain ⟨y, x⟩ := p
  refine ⟨y, ?_⟩
  simp only [proyectar] at h
  subst h
  rfl

/-- **Naturalidad de las diferenciales**: un cuadrado conmutativo
`u F = F' v` induce un mapa de conos que conmuta con `d_1`, `d_2` y `d_3`. -/
theorem naturalidad_diferenciales (u v F F' : M4)
    (h : mulM4 u F = mulM4 F' v)
    (p : Z12 × Z12) (w : Z12) :
    actM4 u (dc1 F p) = dc1 F' (actDiag u v p) ∧
    actDiag u v (dc2 F p) = dc2 F' (actDiag u v p) ∧
    actDiag u v (dc3 F w) = dc3 F' (actM4 v w) := by
  have h1 : actM4 u (actM4 F p.2) = actM4 F' (actM4 v p.2) := by
    calc actM4 u (actM4 F p.2) = actM4 (mulM4 u F) p.2 := by rw [act_mulM4]
      _ = actM4 (mulM4 F' v) p.2 := by rw [h]
      _ = actM4 F' (actM4 v p.2) := by rw [act_mulM4]
  have h2 : actM4 u (actM4 F w) = actM4 F' (actM4 v w) := by
    calc actM4 u (actM4 F w) = actM4 (mulM4 u F) w := by rw [act_mulM4]
      _ = actM4 (mulM4 F' v) w := by rw [h]
      _ = actM4 F' (actM4 v w) := by rw [act_mulM4]
  refine ⟨?_, ?_, ?_⟩
  · simpa [dc1, actDiag] using h1
  · refine Prod.ext ?_ ?_
    · simpa [dc2, actDiag] using h1
    · simp [dc2, actDiag, actM4, ceroZ]
  · refine Prod.ext ?_ ?_
    · simpa [dc3, actDiag] using h2
    · simp [dc3, actDiag, actM4, ceroZ]

/-- La inclusion es natural. -/
theorem naturalidad_inclusion (u v : M4) (y : Z12) :
    actDiag u v (incluir y) = incluir (actM4 u y) := by
  simp [incluir, actDiag, ceroZ, actM4]

/-- La proyeccion es natural. -/
theorem naturalidad_proyeccion (u v : M4) (p : Z12 × Z12) :
    actM4 v (proyectar p) = proyectar (actDiag u v p) := rfl

/-- **La sucesion exacta corta `0 -> D -> Cone(F) -> C[1] -> 0` es exacta,
escindida y natural**: incluye la exactitud en el termino medio, la escision
`p s = id` y la naturalidad de `i`, `p` y las tres diferenciales. -/
theorem ses_exacta_y_natural (u v F F' : M4) (h : mulM4 u F = mulM4 F' v)
    (p : Z12 × Z12) (w y : Z12) :
    (∀ q : Z12 × Z12, proyectar q = ceroZ → ∃ z : Z12, incluir z = q) ∧
    proyectar (seccion w) = w ∧
    proyectar (incluir y) = ceroZ ∧
    actM4 u (dc1 F p) = dc1 F' (actDiag u v p) ∧
    actDiag u v (dc2 F p) = dc2 F' (actDiag u v p) ∧
    actDiag u v (dc3 F w) = dc3 F' (actM4 v w) := by
  refine ⟨exacta_en_el_medio, proyeccion_seccion w, proyeccion_inclusion y,
    ?_⟩
  exact naturalidad_diferenciales u v F F' h p w

/-! ## 5. Sello del hito H52 -/

/-- **Cierre H52**: cotizacion racional exacta de `sqrt 3`, rigidez del
centralizador con la obstruccion de rango 4, cono matricial aciclico y
naturalidad de la sucesion exacta corta, en un solo certificado. -/
theorem cierre_h52 (M d u v u' v' : M4) (n : Nat)
    (hrot : mulM4 M rotM = mulM4 rotM M)
    (hconj : mulM4 M conjM = mulM4 conjM M)
    (hrot' : mulM4 d rotM = mulM4 rotM d)
    (hconj' : mulM4 d conjM = mulM4 conjM d)
    (hd : mulM4 d d = ceroM4)
    (hinv : mulM4 u v = idM4) (hinv' : mulM4 v u = idM4)
    (hcuad : mulM4 u' M = mulM4 M v') (p : Z12 × Z12) (w y : Z12) :
    (∃ a b : Int, M = combinacionJ a b) ∧
    d = ceroM4 ∧
    (let a := (parMu (n + 1)).1
     let b := (parMu (n + 1)).2
     let c := a + b
     (a * c - 1) * (a * c - 1) < 3 * ((b * c) * (b * c))) ∧
    (∀ q : Z12 × Z12, dc2 u q = (ceroZ, ceroZ) → ∃ x, dc3 u x = q) ∧
    actDiag u' v' (dc2 M p) = dc2 M (actDiag u' v' p) := by
  exact ⟨centralizador_forma M hrot hconj,
    obstruccion_diferencial d hrot' hconj' hd,
    cotizacion_inferior n,
    (cono_aciclico u v hinv hinv').2.2.1,
    (naturalidad_diferenciales u' v' M M hcuad p w).2.1⟩

/-! ## 6. Certificado de axiomas -/

#print axioms parMu_pos
#print axioms parMu_b_pos
#print axioms cotizacion_inferior
#print axioms cotizacion_superior
#print axioms ancho_cotizacion
#print axioms cotizacion_pell3
#print axioms int_cuadrado_no_negativo
#print axioms centralizador_forma
#print axioms centralizador_libre
#print axioms cuadrado_forma
#print axioms det_forma
#print axioms nilpotente_forma
#print axioms obstruccion_diferencial
#print axioms dc1_dc2
#print axioms dc2_dc3
#print axioms dc_dos_nulo
#print axioms dc_equivariantes
#print axioms combinacionJ_conmuta
#print axioms combinacionJ_conmuta_mem_d12M
#print axioms dc_equivariantes_d12
#print axioms dc_equivariantes_espectre
#print axioms dc3_inyectiva
#print axioms dc1_sobre
#print axioms dc1_exacto
#print axioms dc2_exacto
#print axioms cono_aciclico
#print axioms cono_espectre_aciclico
#print axioms proyeccion_inclusion
#print axioms proyeccion_seccion
#print axioms inclusion_inyectiva
#print axioms exacta_en_el_medio
#print axioms naturalidad_diferenciales
#print axioms naturalidad_inclusion
#print axioms naturalidad_proyeccion
#print axioms ses_exacta_y_natural
#print axioms cierre_h52

end CotizacionPell3ConoMatricialH52
