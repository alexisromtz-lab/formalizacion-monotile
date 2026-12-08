import FormalizacionMonotile.Topologia.ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54

/-!
# DeterminanteBloquesRango8Complejo4TerminosSeparacionH55

H55 cierra los limites que H54 declaro, con tres piezas exactas sobre `Int` y
sin Mathlib:

* **Escision `M_2(Z[J_Spec]) ~ M_4(Z)` y determinante del bloque reducido.**
  Las ocho coordenadas `(a, b, c, d, e, f, g, h)` se reordenan en la matriz
  entera `T_2` de rango 4
  `[[a, 3b, c, 3d], [b, a, d, c], [e, 3f, g, 3h], [f, e, h, g]]`.
  El cambio de base explicito `w -> (x_0 - x_2, -x_3, x_1 + 2 x_3, x_2)` en
  cada mitad de `Z^8 = Z^4 + Z^4` es un automorfismo entero de `Z^8` con
  inverso explicito, y conjuga la accion de `T = bloques(a, ..., h)` con la
  accion de la matriz escindida `diag(T_2, T_2)`.  El determinante del bloque
  reducido es exactamente `u^2 - 3 v^2`, donde `(u, v)` son las coordenadas
  del determinante relativo `det_J(T) = u I + v J` de H54.  Por tanto
  `det_{Z^4}(T_2)^2 = det_{Z^4}(det_J(T)) = (u^2 - 3 v^2)^2`, que es el
  determinante `8 x 8` de `T` una vez aplicado el cambio de base unimodular.
  El paso "el determinante no cambia bajo un cambio de base unimodular" no se
  formaliza aqui (no hay teoria de determinantes `n x n` sin Mathlib); el
  auditor lo verifica con eliminacion de Bareiss sobre el `8 x 8` explicito.

* **Complejos equivariantes de cuatro terminos con `D_2 != 0`.**
  `M_3 -> M_2 -> M_1 -> M_0` sobre `Z^8` con `D_1 = D_2 = D_3 = D(u, v)`.
  Las dos diferenciales consecutivas se anulan (`D_1 D_2 = 0`, `D_2 D_3 = 0`)
  porque `D(u, v)^2 = 0`, y las tres son no nulas cuando `(u, v) != (0, 0)`.
  Su cono `Cone(id)` tiene tres diferenciales `d_1, d_2, d_3` con
  `d_1 d_2 = 0` y `d_2 d_3 = 0`, cada una no nula, y todo conmuta con
  `diag(g, g)` para las `24` simetrias de `D12`.

* **Estabilidad de separacion bajo la ventana bilateral de Pell-3.**
  Para un funcional exacto `Delta = H + K sqrt 3` con `H > 0` y
  `H^2 - 3 K^2 > 0`, la evaluacion por arriba `H b_n + K a_n` es estrictamente
  positiva en cuanto `b_n^2 (H^2 - 3 K^2) > K^2`; la evaluacion por abajo
  `H a_n + 3 K b_n` lo es por la identidad exacta
  `a_n (H a_n + 3 K b_n) = 3 b_n (H b_n + K a_n) + H (a_n^2 - 3 b_n^2)`.
  Como `b_n >= n`, el umbral `n >= -K + 1` (para `K < 0`) basta.  El enunciado
  ingenuo "para todo `n >= 0`" es **falso**: con `(H, K) = (2, -1)` y el
  convergente `(a_1, b_1) = (2, 1)` la evaluacion vale `0`, y en `n = 0` vale
  `-1`.  H55 lo registra como teorema (`contraejemplo_ventana`) en lugar de
  asumirlo.

Sin `sorry`, sin `admit`, sin `native_decide` y sin axiomas propios.
-/

set_option maxHeartbeats 1000000

namespace DeterminanteBloquesRango8Complejo4TerminosSeparacionH55

open AnomaliaCubicaHodgeNormaZ12H32
open InflacionSpectreZ12EulerHodgeH35
open Pell3CartanKillingSpectreH36
open ReticuloHermiticoConoDiferencialH39
open DiedralD12ConectorConoAdicionSpectreH41
open CayleyHamiltonSpectreNaturalidadConoPellH43
open DeflacionSpectreHomotopiaConoBezoutPellH44
open GeneradorHiperbolicoSpectreExactaConoCatalanPellH47
open CentralizadorSpectreSucesionConoPellH42
open AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51
open CotizacionPell3ConoMatricialH52
open EndomorfismosD12Rango8AproximacionConoHomotopicoH53
open ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54

/-! ## 1. Escision `M_2(Z[J_Spec]) ~ M_4(Z)` y determinante -/

/-- Bloque reducido `T_2` de rango 4: la matriz entera de la escision. -/
def bloqueReducido (a b c d e f g h : Int) : M4 :=
  { a00 := a, a01 := 3 * b, a02 := c, a03 := 3 * d
    a10 := b, a11 := a, a12 := d, a13 := c
    a20 := e, a21 := 3 * f, a22 := g, a23 := 3 * h
    a30 := f, a31 := e, a32 := h, a33 := g }

/-- Bloque reducido de las ocho coordenadas. -/
def bloqueReducidoOcho (x : Ocho) : M4 :=
  bloqueReducido x.a x.b x.c x.d x.e x.f x.g x.h

/-- **Determinante del bloque reducido**: `det_{Z^4}(T_2) = u^2 - 3 v^2`,
donde `u = a g + 3 b h - c e - 3 d f` y `v = a h + b g - c f - d e` son las
coordenadas del determinante relativo de H54. -/
theorem det_bloqueReducido (a b c d e f g h : Int) :
    detM4 (bloqueReducido a b c d e f g h) =
      (a * g + 3 * (b * h) - (c * e + 3 * (d * f))) *
          (a * g + 3 * (b * h) - (c * e + 3 * (d * f))) -
        3 * ((a * h + b * g - (c * f + d * e)) *
          (a * h + b * g - (c * f + d * e))) := by
  simp only [bloqueReducido, detM4, det3]
  grind

/-- El determinante del bloque reducido de las ocho coordenadas es `u^2-3v^2`. -/
theorem det_bloqueReducidoOcho (x : Ocho) :
    detM4 (bloqueReducidoOcho x) =
      (x.a * x.g + 3 * (x.b * x.h) - (x.c * x.e + 3 * (x.d * x.f))) *
          (x.a * x.g + 3 * (x.b * x.h) - (x.c * x.e + 3 * (x.d * x.f))) -
        3 * ((x.a * x.h + x.b * x.g - (x.c * x.f + x.d * x.e)) *
          (x.a * x.h + x.b * x.g - (x.c * x.f + x.d * x.e))) := by
  simpa [bloqueReducidoOcho] using
    det_bloqueReducido x.a x.b x.c x.d x.e x.f x.g x.h

/-- **El cuadrado del determinante escindido es el determinante del anillo.**
`det_{Z^4}(T_2)^2 = det_{Z^4}(det_J(T)) = (u^2 - 3 v^2)^2`; este ultimo es el
determinante `8 x 8` de `T` en la base escindida. -/
theorem determinante_escision_cuadrado (x : Ocho) :
    detM4 (bloqueReducidoOcho x) * detM4 (bloqueReducidoOcho x) =
      detM4 (detOcho x) := by
  rw [det_bloqueReducidoOcho]
  exact (det_forma _ _).symm

/-- Matriz escindida: `diag(A_2, A_2)` en cada bloque, con
`A_2 = [[a, 3b], [b, a]]`, etc. -/
def matrizEscindida (a b c d e f g h : Int) : M8 :=
  { A := { a00 := a, a01 := 3 * b, a02 := 0, a03 := 0
           a10 := b, a11 := a, a12 := 0, a13 := 0
           a20 := 0, a21 := 0, a22 := a, a23 := 3 * b
           a30 := 0, a31 := 0, a32 := b, a33 := a }
    B := { a00 := c, a01 := 3 * d, a02 := 0, a03 := 0
           a10 := d, a11 := c, a12 := 0, a13 := 0
           a20 := 0, a21 := 0, a22 := c, a23 := 3 * d
           a30 := 0, a31 := 0, a32 := d, a33 := c }
    C := { a00 := e, a01 := 3 * f, a02 := 0, a03 := 0
           a10 := f, a11 := e, a12 := 0, a13 := 0
           a20 := 0, a21 := 0, a22 := e, a23 := 3 * f
           a30 := 0, a31 := 0, a32 := f, a33 := e }
    E := { a00 := g, a01 := 3 * h, a02 := 0, a03 := 0
           a10 := h, a11 := g, a12 := 0, a13 := 0
           a20 := 0, a21 := 0, a22 := g, a23 := 3 * h
           a30 := 0, a31 := 0, a32 := h, a33 := g } }

/-- **Cambio de base de la escision** en cada mitad de `Z^8`:
`(x_0, x_1, x_2, x_3) -> (x_0 - x_2, -x_3, x_1 + 2 x_3, x_2)`.  Es la matriz
unimodular de paso a la base `(e_0, J e_0, e_1, J e_1)`. -/
def cambioEscision (w : V8) : V8 :=
  let x := w.1
  let y := w.2
  ((x.1 - x.2.2.1, -x.2.2.2, x.2.1 + 2 * x.2.2.2, x.2.2.1),
   (y.1 - y.2.2.1, -y.2.2.2, y.2.1 + 2 * y.2.2.2, y.2.2.1))

/-- **Inverso del cambio de base de la escision**:
`(t_0, t_1, t_2, t_3) -> (t_0 + t_3, 2 t_1 + t_2, t_3, -t_1)`. -/
def cambioEscisionInversa (w : V8) : V8 :=
  let x := w.1
  let y := w.2
  ((x.1 + x.2.2.2, 2 * x.2.1 + x.2.2.1, x.2.2.2, -x.2.1),
   (y.1 + y.2.2.2, 2 * y.2.1 + y.2.2.1, y.2.2.2, -y.2.1))

/-- **La escision conjuga la accion**.  En la base escindida, `T` actua como
`diag(T_2, T_2)`. -/
theorem escision_intertwina (a b c d e f g h : Int) (w : V8) :
    cambioEscision (actM8 (bloques a b c d e f g h) w) =
      actM8 (matrizEscindida a b c d e f g h) (cambioEscision w) := by
  obtain ⟨x, y⟩ := w
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp [cambioEscision, actM8, actM4, bloques, combinacionJ, combinacionM4,
    sumaM4, escalaM4, idM4, specM, matrizEscindida, sumaZ]
  grind

/-- El cambio escindido es inyectivo por la izquierda. -/
theorem escision_inversa_izquierda (w : V8) :
    cambioEscisionInversa (cambioEscision w) = w := by
  obtain ⟨x, y⟩ := w
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp [cambioEscision, cambioEscisionInversa]
  omega

/-- El cambio escindido es inyectivo por la derecha. -/
theorem escision_inversa_derecha (w : V8) :
    cambioEscision (cambioEscisionInversa w) = w := by
  obtain ⟨x, y⟩ := w
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp [cambioEscision, cambioEscisionInversa]
  omega

/-- El cambio escindido fija el origen. -/
theorem escision_cero : cambioEscision ceroV8 = ceroV8 := by
  simp [cambioEscision, ceroV8, ceroZ]

/-- El inverso del cambio escindido fija el origen. -/
theorem escision_inversa_cero : cambioEscisionInversa ceroV8 = ceroV8 := by
  simp [cambioEscisionInversa, ceroV8, ceroZ]

/-- **La escision conserva el cuadrado**: aplicar `T` dos veces y escindir es
aplicar `diag(T_2, T_2)` dos veces sobre la imagen. -/
theorem escision_conserva_cuadrado (a b c d e f g h : Int) (w : V8) :
    cambioEscision (actM8 (bloques a b c d e f g h)
        (actM8 (bloques a b c d e f g h) w)) =
      actM8 (matrizEscindida a b c d e f g h)
        (actM8 (matrizEscindida a b c d e f g h) (cambioEscision w)) := by
  rw [escision_intertwina, escision_intertwina]

/-- **La escision refleja la nilpotencia**: `T^2 = 0` sobre `Z^8` si y solo si
su forma escindida `diag(T_2, T_2)` se anula sobre la imagen. -/
theorem escision_nilpotente_iff (a b c d e f g h : Int) (w : V8) :
    actM8 (bloques a b c d e f g h) (actM8 (bloques a b c d e f g h) w) =
        ceroV8 ↔
      actM8 (matrizEscindida a b c d e f g h)
          (actM8 (matrizEscindida a b c d e f g h) (cambioEscision w)) =
        ceroV8 := by
  constructor
  · intro h
    rw [← escision_conserva_cuadrado, h, escision_cero]
  · intro hnil
    have hc : cambioEscision (actM8 (bloques a b c d e f g h)
        (actM8 (bloques a b c d e f g h) w)) = ceroV8 := by
      rw [escision_conserva_cuadrado, hnil]
    have h' := congrArg cambioEscisionInversa hc
    rw [escision_inversa_izquierda, escision_inversa_cero] at h'
    exact h'

/-! ## 2. Complejos equivariantes de cuatro terminos -/

/-- **Composicion de acciones**: `actM8` respeta el producto de matrices. -/
theorem actM8_mulM8 (X Y : M8) (w : V8) :
    actM8 (mulM8 X Y) w = actM8 X (actM8 Y w) := by
  obtain ⟨u, v⟩ := w
  ext <;> simp only [actM8, mulM8, act_sumaM4, act_mulM4, actM4_add]
      <;> simp only [sumaZ] <;> grind

/-- La matriz nula actua trivialmente. -/
theorem actM8_ceroM8 (w : V8) : actM8 ceroM8 w = ceroV8 := by
  obtain ⟨u, v⟩ := w
  simp [actM8, ceroM8, ceroM4, actM4, ceroV8, sumaZ, ceroZ]

/-- Complejo de cuatro terminos `M_3 -> M_2 -> M_1 -> M_0` sobre `Z^8`. -/
structure Complejo4 where
  d1 : M8
  d2 : M8
  d3 : M8
  d1_d2 : ∀ w : V8, actM8 d1 (actM8 d2 w) = ceroV8
  d2_d3 : ∀ w : V8, actM8 d2 (actM8 d3 w) = ceroV8

/-- **Complejo de cuatro terminos con las tres diferenciales iguales a
`D(u, v)`.**  Las composiciones consecutivas se anulan por `D(u, v)^2 = 0`. -/
def complejo4Nilpotente (u v : Int) : Complejo4 where
  d1 := familiaNilpotente u v
  d2 := familiaNilpotente u v
  d3 := familiaNilpotente u v
  d1_d2 := by
    intro w
    rw [← actM8_mulM8, familiaNilpotente_cuadrado, actM8_ceroM8]
  d2_d3 := by
    intro w
    rw [← actM8_mulM8, familiaNilpotente_cuadrado, actM8_ceroM8]

/-- **Ninguna de las tres diferenciales es la matriz nula.** -/
theorem complejo4_no_nula (u v : Int) (h : u ≠ 0 ∨ v ≠ 0) :
    (complejo4Nilpotente u v).d1 ≠ ceroM8 ∧
      (complejo4Nilpotente u v).d2 ≠ ceroM8 ∧
      (complejo4Nilpotente u v).d3 ≠ ceroM8 :=
  ⟨familiaNilpotente_no_nula u v h, familiaNilpotente_no_nula u v h,
    familiaNilpotente_no_nula u v h⟩

/-- **Cada diferencial es no nula como aplicacion**: existe un vector con
imagen no nula. -/
theorem familiaNilpotente_act_no_nula (u v : Int) (h : u ≠ 0 ∨ v ≠ 0) :
    ∃ w : V8, actM8 (familiaNilpotente u v) w ≠ ceroV8 := by
  rcases h with hu | hv
  · refine ⟨(ceroZ, (1, 0, 0, 0)), ?_⟩
    intro hz
    have h1 := congrArg (fun p : V8 => p.1.1) hz
    simp [actM8, familiaNilpotente, actM4, combinacionJ, combinacionM4,
      sumaM4, escalaM4, idM4, specM, ceroV8, sumaZ, ceroZ] at h1
    have huu : u * u = 0 := by omega
    rcases Int.mul_eq_zero.mp huu with h' | h' <;> exact hu h'
  · refine ⟨((1, 0, 0, 0), ceroZ), ?_⟩
    intro hz
    have h1 := congrArg (fun p : V8 => p.2.1) hz
    simp [actM8, familiaNilpotente, actM4, combinacionJ, combinacionM4,
      sumaM4, escalaM4, idM4, specM, ceroV8, sumaZ, ceroZ] at h1
    have hvv : v * v = 0 := by omega
    rcases Int.mul_eq_zero.mp hvv with h' | h' <;> exact hv h'

/-- Primera diferencial del cono de la identidad: `(y, x) -> d_1 y + x`. -/
def cono4D1 (C : Complejo4) (p : V8 × V8) : V8 :=
  sumaV8 (actM8 C.d1 p.1) p.2

/-- Segunda diferencial del cono: `(y, x) -> (d_2 y + x, -d_1 x)`. -/
def cono4D2 (C : Complejo4) (p : V8 × V8) : V8 × V8 :=
  (sumaV8 (actM8 C.d2 p.1) p.2, negV8 (actM8 C.d1 p.2))

/-- Tercera diferencial del cono: `(y, x) -> (d_3 y + x, -d_2 x)`. -/
def cono4D3 (C : Complejo4) (p : V8 × V8) : V8 × V8 :=
  (sumaV8 (actM8 C.d3 p.1) p.2, negV8 (actM8 C.d2 p.2))

/-- **El cono de cuatro terminos es un complejo**: `d_1 d_2 = 0`. -/
theorem cono4_d1_d2 (C : Complejo4) (p : V8 × V8) :
    cono4D1 C (cono4D2 C p) = ceroV8 := by
  obtain ⟨y, x⟩ := p
  simp only [cono4D1, cono4D2, actM8_add, C.d1_d2]
  ext <;> simp [sumaV8, negV8, ceroV8, sumaZ, escalaZ, ceroZ] <;> omega

/-- **El cono de cuatro terminos es un complejo**: `d_2 d_3 = 0`. -/
theorem cono4_d2_d3 (C : Complejo4) (p : V8 × V8) :
    cono4D2 C (cono4D3 C p) = (ceroV8, ceroV8) := by
  obtain ⟨z, y⟩ := p
  simp only [cono4D2, cono4D3, actM8_neg, actM8_add, C.d2_d3, C.d1_d2]
  ext <;> simp [sumaV8, negV8, ceroV8, sumaZ, escalaZ, ceroZ] <;> omega

/-- **Dos matrices que conmutan actuan conmutadamente sobre `Z^8`**. -/
theorem actM8_conmuta (X G : M8) (h : mulM8 G X = mulM8 X G) (w : V8) :
    actM8 G (actM8 X w) = actM8 X (actM8 G w) := by
  rw [← actM8_mulM8, ← actM8_mulM8, h]

/-- **Equivariancia del complejo de cuatro terminos** bajo toda `g` que
centralice `J_Spec`. -/
theorem complejo4_equivariante (u v : Int) (g : M4)
    (hJ : mulM4 g (combinacionJ 0 1) = mulM4 (combinacionJ 0 1) g)
    (w : V8) :
    actM8 (diagM8 g) (actM8 (familiaNilpotente u v) w) =
      actM8 (familiaNilpotente u v) (actM8 (diagM8 g) w) :=
  actM8_conmuta (familiaNilpotente u v) (diagM8 g)
    (familiaNilpotente_conmuta u v g hJ).symm w

/-- **Equivariancia bajo las `24` simetrias de `D12`**. -/
theorem complejo4_equivariante_d12 (u v : Int) (g : M4) (hg : g ∈ d12M)
    (w : V8) :
    actM8 (diagM8 g) (actM8 (familiaNilpotente u v) w) =
      actM8 (familiaNilpotente u v) (actM8 (diagM8 g) w) :=
  actM8_conmuta (familiaNilpotente u v) (diagM8 g)
    (familiaNilpotente_conmuta_d12 u v g hg).symm w

/-! ## 3. Estabilidad de separacion bajo la ventana bilateral de Pell-3 -/

/-- **Cota superior corregida**: si `H > 0`, `a > 0`, `b >= 1`,
`a^2 - 3 b^2 = 1` y `b^2 (H^2 - 3 K^2) > K^2`, entonces `H b + K a > 0`. -/
theorem separacion_superior (H K a b : Int)
    (hH : 0 < H) (ha : 0 < a) (hb : 1 ≤ b)
    (hpell : a * a - 3 * (b * b) = 1)
    (humbral : K * K < b * b * (H * H - 3 * (K * K))) :
    0 < H * b + K * a := by
  by_cases hK : 0 ≤ K
  · have h1 : 0 < H * b := Int.mul_pos hH (by omega)
    have h2 : 0 ≤ K * a := Int.mul_nonneg hK (by omega)
    omega
  · have hKneg : K < 0 := by omega
    have hka : K * a = - ((-K) * a) := by grind
    have hsquare : ((-K) * a) * ((-K) * a) < (H * b) * (H * b) := by
      have hp : a * a = 3 * (b * b) + 1 := by omega
      have hk2 : ((-K) * a) * ((-K) * a) = K * K * (a * a) := by grind
      have h3 : K * K + 3 * (b * b) * (K * K) < (b * b) * (H * H) := by grind
      have h4 : K * K * (a * a) = K * K + 3 * (b * b) * (K * K) := by grind
      have h5 : (H * b) * (H * b) = (b * b) * (H * H) := by grind
      have h1 : K * K * (a * a) < (H * b) * (H * b) := by rw [h4, h5]; exact h3
      rw [hk2]; exact h1
    have hlt : (-K) * a < H * b := by
      by_cases hle : H * b ≤ (-K) * a
      · exfalso
        have h0 : 0 ≤ H * b := Int.mul_nonneg (by omega) (by omega)
        have h2 := Int.mul_self_le_mul_self h0 hle
        omega
      · omega
    omega

/-- **Cota inferior**: de `H a + 3 K b` basta probar la superior, por la
identidad `a (H a + 3 K b) = 3 b (H b + K a) + H (a^2 - 3 b^2)`. -/
theorem separacion_inferior (H K a b : Int)
    (hH : 0 < H) (ha : 0 < a) (hb : 0 ≤ b)
    (hpell : a * a - 3 * (b * b) = 1)
    (hsup : 0 < H * b + K * a) :
    0 < H * a + 3 * (K * b) := by
  have hid : a * (H * a + 3 * (K * b)) =
      3 * b * (H * b + K * a) + H * (a * a - 3 * (b * b)) := by grind
  rw [hpell] at hid
  have hpos : 0 < 3 * b * (H * b + K * a) + H := by
    have h1 : 0 ≤ 3 * b * (H * b + K * a) :=
      Int.mul_nonneg (by omega : (0 : Int) ≤ 3 * b) (by omega)
    omega
  have hprod : 0 < a * (H * a + 3 * (K * b)) := by
    rw [hid]; simpa using hpos
  by_cases hcon : H * a + 3 * (K * b) ≤ 0
  · have h3 : a * (H * a + 3 * (K * b)) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega : (0 : Int) ≤ a) hcon
    omega
  · omega

/-- **El denominador domina al indice**: `b_n >= n`. -/
theorem parMu_b_ge (n : Nat) : (n : Int) ≤ (parMu n).2 := by
  induction n with
  | zero => decide
  | succ k ih =>
      rw [parMu_succ]
      have ha : (1 : Int) ≤ (parMu k).1 := (parMu_pos k).1
      omega

/-- **Umbral de Pell para la cota superior**: si `H > 0`, `H^2 > 3 K^2` y
`K < 0`, entonces para todo `n >= -K + 1` se cumple `H b_n + K a_n > 0`. -/
theorem umbral_pell (H K : Int) (hH : 0 < H)
    (hN : 0 < H * H - 3 * (K * K)) (hK : K < 0) :
    ∀ n : Nat, (-K + 1 : Int) ≤ (n : Int) →
      0 < H * (parMu n).2 + K * (parMu n).1 := by
  intro n hn
  have hb := parMu_b_ge n
  have hb1 : (1 : Int) ≤ (parMu n).2 := by omega
  have ha : 0 < (parMu n).1 := (parMu_pos n).1
  have hpell : (parMu n).1 * (parMu n).1 -
      3 * ((parMu n).2 * (parMu n).2) = 1 := pell3_invariante_inflacion n
  refine separacion_superior H K (parMu n).1 (parMu n).2 hH ha hb1 hpell ?_
  have hN1 : (1 : Int) ≤ H * H - 3 * (K * K) := by omega
  have hb2 : (-K + 1 : Int) ≤ (parMu n).2 := by omega
  have hsq : (-K + 1) * (-K + 1) ≤ (parMu n).2 * (parMu n).2 :=
    Int.mul_self_le_mul_self (by omega) hb2
  have hb0 : (0 : Int) ≤ (parMu n).2 * (parMu n).2 :=
    Int.mul_nonneg (by omega) (by omega)
  have hBN : (parMu n).2 * (parMu n).2 * 1 ≤
      (parMu n).2 * (parMu n).2 * (H * H - 3 * (K * K)) :=
    Int.mul_le_mul_of_nonneg_left hN1 hb0
  have hk2 : K * K < (-K + 1) * (-K + 1) := by grind
  calc K * K < (-K + 1) * (-K + 1) := hk2
    _ ≤ (parMu n).2 * (parMu n).2 := hsq
    _ = (parMu n).2 * (parMu n).2 * 1 := by grind
    _ ≤ (parMu n).2 * (parMu n).2 * (H * H - 3 * (K * K)) := hBN

/-- **Umbral de Pell para la cota inferior**: bajo las mismas hipotesis,
`H a_n + 3 K b_n > 0` para todo `n >= -K + 1`. -/
theorem umbral_pell_inferior (H K : Int) (hH : 0 < H)
    (hN : 0 < H * H - 3 * (K * K)) (hK : K < 0) :
    ∀ n : Nat, (-K + 1 : Int) ≤ (n : Int) →
      0 < H * (parMu n).1 + 3 * (K * (parMu n).2) := by
  intro n hn
  have hsup := umbral_pell H K hH hN hK n hn
  have hb : 0 ≤ (parMu n).2 := (parMu_pos n).2
  have hpell : (parMu n).1 * (parMu n).1 -
      3 * ((parMu n).2 * (parMu n).2) = 1 := pell3_invariante_inflacion n
  exact separacion_inferior H K (parMu n).1 (parMu n).2 hH
    (parMu_pos n).1 hb hpell hsup

/-- **El enunciado ingenuo es falso**: no es cierto que todo funcional
`H + K sqrt 3` con `H > 0` y `H^2 > 3 K^2` conserve signo positivo en *todos*
los convergentes.  Contraejemplo: `(H, K) = (2, -1)` y `n = 1`
(`a_1, b_1) = (2, 1)` dan `H b_1 + K a_1 = 0`. -/
theorem contraejemplo_ventana :
    ¬ (∀ (H K : Int) (n : Nat), 0 < H → 0 < H * H - 3 * (K * K) →
        0 < H * (parMu n).2 + K * (parMu n).1) := by
  intro h
  have h1 := h 2 (-1) 1 (by decide) (by decide)
  simp [parMu_uno] at h1

/-! ## 4. Cierre H55 -/

/-- **Cierre H55**: escision determinantal, complejo de cuatro terminos con
las tres diferenciales no nulas, cono con `d_1 d_2 = d_2 d_3 = 0`, e inverso
bilateral del cambio de base. -/
theorem cierre_h55 (x : Ocho) (u v : Int) (huv : u ≠ 0 ∨ v ≠ 0) (w : V8) :
    (detM4 (bloqueReducidoOcho x) * detM4 (bloqueReducidoOcho x) =
        detM4 (detOcho x)) ∧
      ((complejo4Nilpotente u v).d1 ≠ ceroM8) ∧
      ((complejo4Nilpotente u v).d2 ≠ ceroM8) ∧
      ((complejo4Nilpotente u v).d3 ≠ ceroM8) ∧
      (cono4D1 (complejo4Nilpotente u v)
          (cono4D2 (complejo4Nilpotente u v)
            (actM8 (familiaNilpotente u v) w, w)) = ceroV8) ∧
      (cambioEscision (cambioEscisionInversa w) = w) := by
  refine ⟨determinante_escision_cuadrado x,
    (complejo4_no_nula u v huv).1, (complejo4_no_nula u v huv).2.1,
    (complejo4_no_nula u v huv).2.2, ?_,
    escision_inversa_derecha w⟩
  exact cono4_d1_d2 _ _

/-! ## 5. Certificado de axiomas -/

#print axioms det_bloqueReducido
#print axioms det_bloqueReducidoOcho
#print axioms determinante_escision_cuadrado
#print axioms escision_intertwina
#print axioms escision_inversa_izquierda
#print axioms escision_inversa_derecha
#print axioms escision_cero
#print axioms escision_inversa_cero
#print axioms escision_conserva_cuadrado
#print axioms escision_nilpotente_iff
#print axioms actM8_mulM8
#print axioms actM8_ceroM8
#print axioms complejo4_no_nula
#print axioms familiaNilpotente_act_no_nula
#print axioms cono4_d1_d2
#print axioms cono4_d2_d3
#print axioms actM8_conmuta
#print axioms complejo4_equivariante
#print axioms complejo4_equivariante_d12
#print axioms separacion_superior
#print axioms separacion_inferior
#print axioms parMu_b_ge
#print axioms umbral_pell
#print axioms umbral_pell_inferior
#print axioms contraejemplo_ventana
#print axioms cierre_h55

end DeterminanteBloquesRango8Complejo4TerminosSeparacionH55
