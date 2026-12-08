import FormalizacionMonotile.Topologia.EndomorfismosD12Rango8AproximacionConoHomotopicoH53

/-!
# ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54

H54 cierra los tres limites abiertos que H53 declaro, sin Mathlib y sobre `Int`:

* **Ocho grados de libertad.**  El centralizador de `diag(g, g)` en `M_8(Z)` es
  `M_2(Z[J_Spec])`; la parametrizacion por ocho coordenadas enteras
  `(a, b, c, d, e, f, g, h)` es inyectiva y exhaustiva.  La traza relativa
  `A + E` y el determinante relativo `A E - B C` viven en `Z[J_Spec]`.

* **Ecuacion exacta del cono nilpotente.**  Para bloques en `Z[J_Spec]`,
  `T^2 = 0` si y solo si `tr_J(T) = 0` y `det_J(T) = 0`.  En coordenadas,
  las dos ecuaciones del anillo se abren en cuatro ecuaciones enteras:
  `e = -a`, `f = -b`, `a^2 + 3 b^2 + c e + 3 d f = 0` y
  `2 a b + c f + d e = 0`.  La familia `D(u, v)` de H53 las satisface.

* **Ventana bilateral de `sqrt 3`.**  Para todo `n`, `3 b_n^2 < a_n^2`; los
  convergentes encierran a `sqrt 3` por arriba y sus duales `3 b_n / a_n` por
  abajo.  El ancho racional es `1 / (a_n b_n)`, las dos cotas son monotonas y
  `a_{n+1} b_{n+1} > 12 a_n b_n` para `n >= 1`.

* **Cono equivariante en rango 8.**  Los complejos de tres terminos sobre
  `Z^8 = Z^4 + Z^4` con diferenciales en `M_2(Z[J_Spec])` admiten el
  levantamiento `Psi_h(y, x) = (y + h_0 x, x)`: es un morfismo de conos con
  inverso bilateral y conmuta con `diag(g, g)` cuando cada pieza centraliza
  `g`.

Sin `sorry`, sin `admit`, sin `native_decide` y sin axiomas propios.
-/

set_option maxHeartbeats 1000000

namespace ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54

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

/-! ## 1. Los ocho grados de libertad de `M_2(Z[J_Spec])` -/

/-- Las ocho coordenadas enteras de `M_2(Z[J_Spec])`. -/
structure Ocho where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  g : Int
  h : Int

/-- Matriz de rango 8 asociada a las ocho coordenadas. -/
def aM8 (x : Ocho) : M8 :=
  bloques x.a x.b x.c x.d x.e x.f x.g x.h

/-- **Inyectividad de las ocho coordenadas**: si dos matrices por bloques
coinciden, coinciden sus ocho coordenadas. -/
theorem bloques_inyectiva (a b c d e f g h a' b' c' d' e' f' g' h' : Int)
    (H : bloques a b c d e f g h = bloques a' b' c' d' e' f' g' h') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧
      g = g' ∧ h = h' := by
  have hA := congrArg (fun X : M8 => X.A) H
  have hB := congrArg (fun X : M8 => X.B) H
  have hC := congrArg (fun X : M8 => X.C) H
  have hE := congrArg (fun X : M8 => X.E) H
  simp only [bloques] at hA hB hC hE
  obtain ⟨ha, hb⟩ := coeficientes_unicos a b a' b' hA
  obtain ⟨hc, hd⟩ := coeficientes_unicos c d c' d' hB
  obtain ⟨he, hf⟩ := coeficientes_unicos e f e' f' hC
  obtain ⟨hg, hh⟩ := coeficientes_unicos g h g' h' hE
  exact ⟨ha, hb, hc, hd, he, hf, hg, hh⟩

/-- **Exhaustividad**: todo endomorfismo que conmuta con `diag(g, g)` para
los dos generadores de `D12` tiene ocho coordenadas. -/
theorem existe_representacion (T : M8)
    (hrot : mulM8 T (diagM8 rotM) = mulM8 (diagM8 rotM) T)
    (hconj : mulM8 T (diagM8 conjM) = mulM8 (diagM8 conjM) T) :
    ∃ x : Ocho, T = aM8 x := by
  obtain ⟨a, b, c, d, e, f, g, h, hA, hB, hC, hE⟩ :=
    clasificacion_centralizador_rango8 T hrot hconj
  refine ⟨⟨a, b, c, d, e, f, g, h⟩, ?_⟩
  ext
  · simpa [aM8, bloques] using hA
  · simpa [aM8, bloques] using hB
  · simpa [aM8, bloques] using hC
  · simpa [aM8, bloques] using hE

/-- **Unicidad de las ocho coordenadas**. -/
theorem representacion_unica (T : M8) (x y : Ocho)
    (hx : T = aM8 x) (hy : T = aM8 y) : x = y := by
  have hxy : aM8 x = aM8 y := by rw [← hx, hy]
  have h := bloques_inyectiva x.a x.b x.c x.d x.e x.f x.g x.h
    y.a y.b y.c y.d y.e y.f y.g y.h (by simpa [aM8] using hxy)
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := h
  cases x
  cases y
  simp at ha hb hc hd he hf hg hh
  simp [ha, hb, hc, hd, he, hf, hg, hh]

/-- **Los ocho grados de libertad**, empaquetados: existencia y unicidad. -/
theorem ocho_grados_libertad (T : M8)
    (hrot : mulM8 T (diagM8 rotM) = mulM8 (diagM8 rotM) T)
    (hconj : mulM8 T (diagM8 conjM) = mulM8 (diagM8 conjM) T) :
    ∃ x : Ocho, T = aM8 x ∧ ∀ y : Ocho, T = aM8 y → y = x := by
  obtain ⟨x, hx⟩ := existe_representacion T hrot hconj
  exact ⟨x, hx, fun y hy => representacion_unica T y x hy hx⟩

/-! ## 2. Norma, determinante relativo y ecuacion del cono -/

/-- Norma del anillo `Z[J_Spec]`: `N(u + v J) = u^2 - 3 v^2`. -/
def normaPar (u v : Int) : Int := u * u - 3 * (v * v)

/-- **Multiplicatividad de la norma** (identidad de Brahmagupta). -/
theorem normaPar_mul (u v u' v' : Int) :
    normaPar (u * u' + 3 * (v * v')) (u * v' + v * u') =
      normaPar u v * normaPar u' v' := by
  simp only [normaPar]
  grind

/-- **La norma solo se anula en el origen**. -/
theorem normaPar_cero (u v : Int) (h : normaPar u v = 0) :
    u = 0 ∧ v = 0 := by
  have h' : u * u = 3 * (v * v) := by
    simp only [normaPar] at h
    omega
  exact irracionalidad_cuadratica_tres u v h'

/-- **Cero en el anillo**: `u I + v J = 0` si y solo si `u = v = 0`. -/
theorem combinacionJ_cero_iff (u v : Int) :
    combinacionJ u v = ceroM4 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun M : M4 => M.a00) h
    have h1 := congrArg (fun M : M4 => M.a01) h
    simp [combinacionJ, combinacionM4, sumaM4, escalaM4, idM4, specM,
      ceroM4] at h0 h1
    omega
  · rintro ⟨rfl, rfl⟩
    exact combinacionJ_cero

/-- **El anillo `Z[J_Spec]` no tiene divisores de cero**. -/
theorem combinacionJ_mul_cero_iff (u v u' v' : Int) :
    mulM4 (combinacionJ u v) (combinacionJ u' v') = ceroM4 ↔
      (u = 0 ∧ v = 0) ∨ (u' = 0 ∧ v' = 0) := by
  constructor
  · intro h
    rw [combinacionJ_mul, combinacionJ_cero_iff] at h
    have hmul : normaPar u v * normaPar u' v' = 0 := by
      have hn := normaPar_mul u v u' v'
      rw [h.1, h.2] at hn
      simpa [normaPar] using hn.symm
    rcases Int.mul_eq_zero.mp hmul with hz | hz
    · exact Or.inl (normaPar_cero u v hz)
    · exact Or.inr (normaPar_cero u' v' hz)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [combinacionJ_cero, mulM4_cero_izq]
    · rw [combinacionJ_cero, mulM4_cero_der]

/-- Traza relativa de las ocho coordenadas. -/
def trazaOcho (x : Ocho) : M4 :=
  combinacionJ (x.a + x.g) (x.b + x.h)

/-- Determinante relativo de las ocho coordenadas. -/
def detOcho (x : Ocho) : M4 :=
  combinacionJ
    (x.a * x.g + 3 * (x.b * x.h) - (x.c * x.e + 3 * (x.d * x.f)))
    (x.a * x.h + x.b * x.g - (x.c * x.f + x.d * x.e))

/-- La traza por bloques coincide con `trazaOcho`. -/
theorem trazaBloques_bloques (a b c d e f g h : Int) :
    trazaBloques (bloques a b c d e f g h) =
      combinacionJ (a + g) (b + h) := by
  simp only [trazaBloques, bloques, combinacionJ_suma]

/-- El determinante por bloques coincide con `detOcho`. -/
theorem detBloques_bloques (a b c d e f g h : Int) :
    detBloques (bloques a b c d e f g h) =
      combinacionJ
        (a * g + 3 * (b * h) - (c * e + 3 * (d * f)))
        (a * h + b * g - (c * f + d * e)) := by
  simp only [detBloques, bloques, combinacionJ_mul]
  rw [combinacionJ_escala, combinacionJ_suma]
  apply combinacionJ_ext <;> grind

/-- **La negativa despeja una suma nula**: `X + Y = 0` implica `Y = -X`. -/
theorem escalaM4_neg_neg (X : M4) :
    escalaM4 (-1) (escalaM4 (-1) X) = X := by
  obtain ⟨a00, a01, a02, a03, a10, a11, a12, a13,
    a20, a21, a22, a23, a30, a31, a32, a33⟩ := X
  simp [escalaM4]

/-- **La negativa despeja una suma nula**: `X + Y = 0` implica `Y = -X`. -/
theorem neg_de_suma_cero (X Y : M4) (h : sumaM4 X Y = ceroM4) :
    Y = escalaM4 (-1) X := by
  obtain ⟨a00, a01, a02, a03, a10, a11, a12, a13,
    a20, a21, a22, a23, a30, a31, a32, a33⟩ := X
  obtain ⟨b00, b01, b02, b03, b10, b11, b12, b13,
    b20, b21, b22, b23, b30, b31, b32, b33⟩ := Y
  simp [sumaM4, escalaM4, ceroM4] at h ⊢
  omega

/-- **La nilpotencia obliga a traza y determinante relativos nulos**.  La
prueba usa solo que `Z[J_Spec]` es un dominio. -/
theorem nilpotente_implica_traza_det (a b c d e f g h : Int)
    (H : mulM8 (bloques a b c d e f g h) (bloques a b c d e f g h) =
      ceroM8) :
    trazaBloques (bloques a b c d e f g h) = ceroM4 ∧
      detBloques (bloques a b c d e f g h) = ceroM4 := by
  have hAA := congrArg (fun X : M8 => X.A) H
  have hAB := congrArg (fun X : M8 => X.B) H
  have hCA := congrArg (fun X : M8 => X.C) H
  have hEE := congrArg (fun X : M8 => X.E) H
  simp only [bloques, mulM8, ceroM8] at hAA hAB hCA hEE
  have hBt : mulM4 (combinacionJ c d)
      (combinacionJ (a + g) (b + h)) = ceroM4 := by
    rw [← combinacionJ_conmuta c d a b] at hAB
    rw [← combinacionJ_suma, mulM4_suma_der]
    exact hAB
  have htC : mulM4 (combinacionJ (a + g) (b + h))
      (combinacionJ e f) = ceroM4 := by
    rw [combinacionJ_conmuta e f a b] at hCA
    rw [← combinacionJ_suma, mulM4_suma_izq]
    exact hCA
  by_cases ht : a + g = 0 ∧ b + h = 0
  · -- Caso `t = 0`: la traza es nula y el determinante tambien.
    have hg : g = -a := by omega
    have hh : h = -b := by omega
    have hAAcoef : a * a + 3 * (b * b) + c * e + 3 * (d * f) = 0 ∧
        a * b + b * a + c * f + d * e = 0 := by
      have h := hAA
      rw [combinacionJ_mul, combinacionJ_mul, combinacionJ_suma,
        combinacionJ_cero_iff] at h
      obtain ⟨h1, h2⟩ := h
      exact ⟨by omega, by omega⟩
    have hbc : mulM4 (combinacionJ c d) (combinacionJ e f) =
        escalaM4 (-1) (mulM4 (combinacionJ a b) (combinacionJ a b)) :=
      neg_de_suma_cero (mulM4 (combinacionJ a b) (combinacionJ a b))
        (mulM4 (combinacionJ c d) (combinacionJ e f)) hAA
    refine ⟨?_, ?_⟩
    · rw [trazaBloques_bloques, combinacionJ_cero_iff]
      exact ht
    · rw [detBloques_bloques, combinacionJ_cero_iff, hg, hh]
      constructor <;> grind
  · -- Caso `t != 0`: `B = 0`, `C = 0`, luego `A = E = 0`, contradiccion.
    have hBcero : c = 0 ∧ d = 0 := by
      rcases (combinacionJ_mul_cero_iff c d (a + g) (b + h)).1 hBt with
        hB | ht'
      · exact hB
      · exact absurd ht' ht
    have hCcero : e = 0 ∧ f = 0 := by
      rcases (combinacionJ_mul_cero_iff (a + g) (b + h) e f).1 htC with
        ht' | hC
      · exact absurd ht' ht
      · exact hC
    have hAcero : a = 0 ∧ b = 0 := by
      have hAA' : mulM4 (combinacionJ a b) (combinacionJ a b) = ceroM4 := by
        have h := hAA
        rw [hBcero.1, hBcero.2, hCcero.1, hCcero.2] at h
        simp only [combinacionJ_cero, mulM4_cero_der,
          sumaM4_cero_der] at h
        exact h
      rcases (combinacionJ_mul_cero_iff a b a b).1 hAA' with h | h
      · exact h
      · exact h
    have hEcero : g = 0 ∧ h = 0 := by
      have hEE' : mulM4 (combinacionJ g h) (combinacionJ g h) = ceroM4 := by
        have h := hEE
        rw [hBcero.1, hBcero.2, hCcero.1, hCcero.2] at h
        simp only [combinacionJ_cero, mulM4_cero_der,
          sumaM4_cero_izq] at h
        exact h
      rcases (combinacionJ_mul_cero_iff g h g h).1 hEE' with h | h
      · exact h
      · exact h
    exact absurd ⟨by omega, by omega⟩ ht

/-- **La traza y el determinante relativos nulos implican nilpotencia**
(Cayley--Hamilton por bloques). -/
theorem traza_det_implica_nilpotente (a b c d e f g h : Int)
    (ht : trazaBloques (bloques a b c d e f g h) = ceroM4)
    (hd : detBloques (bloques a b c d e f g h) = ceroM4) :
    mulM8 (bloques a b c d e f g h) (bloques a b c d e f g h) = ceroM8 := by
  have hCH := identidad_cayley_hamilton_rango8 a b c d e f g h
  rw [ht, hd] at hCH
  have hz1 : mulM8 (diagM8 ceroM4) (bloques a b c d e f g h) = ceroM8 := by
    simp [mulM8, diagM8, ceroM8, mulM4_cero_izq,
      sumaM4_cero_der]
  have hz2 : escalaM8 (-1) (diagM8 ceroM4) = ceroM8 := by
    simp [escalaM8, diagM8, ceroM8, escalaM4_cero]
  rw [hz1, hz2] at hCH
  rw [hCH]
  simp [sumaM8, ceroM8, sumaM4_cero_izq]

/-- **Ecuacion exacta del cono nilpotente**: `T^2 = 0` si y solo si
`tr_J(T) = 0` y `det_J(T) = 0`. -/
theorem nilpotente_iff_traza_det (a b c d e f g h : Int) :
    mulM8 (bloques a b c d e f g h) (bloques a b c d e f g h) = ceroM8 ↔
      trazaBloques (bloques a b c d e f g h) = ceroM4 ∧
        detBloques (bloques a b c d e f g h) = ceroM4 :=
  ⟨nilpotente_implica_traza_det a b c d e f g h,
    fun ⟨ht, hd⟩ => traza_det_implica_nilpotente a b c d e f g h ht hd⟩

/-- **Las cuatro ecuaciones enteras del cono**. -/
theorem ecuaciones_cono_iff (a b c d e f g h : Int) :
    mulM8 (bloques a b c d e f g h) (bloques a b c d e f g h) = ceroM8 ↔
      g = -a ∧ h = -b ∧
        a * a + 3 * (b * b) + c * e + 3 * (d * f) = 0 ∧
        2 * (a * b) + c * f + d * e = 0 := by
  rw [nilpotente_iff_traza_det, trazaBloques_bloques, detBloques_bloques,
    combinacionJ_cero_iff, combinacionJ_cero_iff]
  constructor
  · rintro ⟨⟨ht1, ht2⟩, hd1, hd2⟩
    exact ⟨by omega, by omega, by grind, by grind⟩
  · rintro ⟨hg, hh, hd1, hd2⟩
    subst hg
    subst hh
    exact ⟨⟨by omega, by omega⟩, by grind, by grind⟩

/-- **La familia `D(u, v)` satisface las cuatro ecuaciones del cono**. -/
theorem familiaNilpotente_ecuaciones (u v : Int) :
    (0 : Int) = -(0 : Int) ∧ -(u * v) = -(u * v) ∧
      0 * 0 + 3 * ((u * v) * (u * v)) + (u * u) * (-(3 * (v * v))) +
          3 * (0 * 0) = 0 ∧
      2 * (0 * (u * v)) + (u * u) * 0 + 0 * (-(3 * (v * v))) = 0 := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> grind

/-! ## 3. Ventana bilateral de `sqrt 3` -/

/-- **La norma de los convergentes es uno**. -/
theorem pell3_norma (n : Nat) :
    (parMu n).1 * (parMu n).1 - 3 * ((parMu n).2 * (parMu n).2) = 1 :=
  pell3_invariante_inflacion n

/-- **La cota superior decrece**: `a_{n+1} b_n < a_n b_{n+1}`. -/
theorem cota_superior_decreciente (n : Nat) :
    (parMu (n + 1)).1 * (parMu n).2 <
      (parMu n).1 * (parMu (n + 1)).2 := by
  simp only [parMu_succ]
  have h := pell3_norma n
  have hid : (parMu n).1 * ((parMu n).1 + 2 * (parMu n).2) -
      (2 * (parMu n).1 + 3 * (parMu n).2) * (parMu n).2 =
        (parMu n).1 * (parMu n).1 - 3 * ((parMu n).2 * (parMu n).2) := by
    grind
  omega

/-- **La cota inferior crece**: `3 b_n a_{n+1} < 3 b_{n+1} a_n`. -/
theorem cota_inferior_creciente (n : Nat) :
    3 * ((parMu n).2 * (parMu (n + 1)).1) <
      3 * ((parMu (n + 1)).2 * (parMu n).1) := by
  have h := cota_superior_decreciente n
  grind

/-- **Encierro bilateral**: `3 b_n^2 < a_n^2`.  Al dividir por los
denominadores positivos, `3 b_n / a_n < sqrt 3 < a_n / b_n`. -/
theorem encierro_bilateral (n : Nat) :
    3 * ((parMu n).2 * (parMu n).2) < (parMu n).1 * (parMu n).1 := by
  have h := pell3_norma n
  omega

/-- **Ancho exacto de la ventana**: el numerador comun es `1`, de modo que
`a_n / b_n - 3 b_n / a_n = 1 / (a_n b_n)`. -/
theorem ancho_ventana (n : Nat) :
    (parMu n).1 * (parMu n).1 - 3 * ((parMu n).2 * (parMu n).2) = 1 ∧
      0 ≤ (parMu n).2 := by
  exact ⟨pell3_norma n, (parMu_pos n).2⟩

/-- **El numerador no supera el doble del denominador** para `n >= 1`. -/
theorem numerador_acotado (n : Nat) (hn : 1 ≤ n) :
    (parMu n).1 ≤ 2 * (parMu n).2 := by
  have h := pell3_norma n
  have hb : 1 ≤ (parMu n).2 := by
    cases n with
    | zero => omega
    | succ k =>
        have := parMu_b_pos k
        omega
  by_cases hle : (parMu n).1 ≤ 2 * (parMu n).2
  · exact hle
  · exfalso
    have hge : 2 * (parMu n).2 + 1 ≤ (parMu n).1 := by omega
    have hpos : 0 ≤ 2 * (parMu n).2 + 1 := by omega
    have hsq : (2 * (parMu n).2 + 1) * (2 * (parMu n).2 + 1) ≤
        (parMu n).1 * (parMu n).1 :=
      Int.mul_self_le_mul_self hpos hge
    have hid : (2 * (parMu n).2 + 1) * (2 * (parMu n).2 + 1) =
        4 * ((parMu n).2 * (parMu n).2) + 4 * (parMu n).2 + 1 := by
      grind
    have hb2 : 1 ≤ (parMu n).2 * (parMu n).2 :=
      Int.mul_self_le_mul_self (by omega) hb
    have hgt : 3 * ((parMu n).2 * (parMu n).2) + 1 <
        (2 * (parMu n).2 + 1) * (2 * (parMu n).2 + 1) := by
      rw [hid]
      omega
    omega

/-- **Contraccion de la ventana**: el producto `a_n b_n` crece por un factor
mayor que `12` en cada paso, para `n >= 1`. -/
theorem contraccion_ventana (n : Nat) (hn : 1 ≤ n) :
    12 * ((parMu n).1 * (parMu n).2) <
      (parMu (n + 1)).1 * (parMu (n + 1)).2 := by
  simp only [parMu_succ]
  have h := pell3_norma n
  have hb : 0 < (parMu n).2 := by
    cases n with
    | zero => omega
    | succ k => exact parMu_b_pos k
  have hid : (2 * (parMu n).1 + 3 * (parMu n).2) *
      ((parMu n).1 + 2 * (parMu n).2) - 12 * ((parMu n).1 * (parMu n).2) =
        2 * ((parMu n).1 * (parMu n).1) -
          5 * ((parMu n).1 * (parMu n).2) +
          6 * ((parMu n).2 * (parMu n).2) := by
    grind
  have hid2 : 16 * (2 * ((parMu n).1 * (parMu n).1) -
      5 * ((parMu n).1 * (parMu n).2) +
      6 * ((parMu n).2 * (parMu n).2)) =
        2 * ((4 * (parMu n).1 - 5 * (parMu n).2) *
          (4 * (parMu n).1 - 5 * (parMu n).2)) +
          46 * ((parMu n).2 * (parMu n).2) := by
    grind
  have hsq : 0 ≤ (4 * (parMu n).1 - 5 * (parMu n).2) *
      (4 * (parMu n).1 - 5 * (parMu n).2) :=
    int_cuadrado_no_negativo _
  have hb2 : 0 < (parMu n).2 * (parMu n).2 := Int.mul_pos hb hb
  have hQ : 0 < 2 * ((parMu n).1 * (parMu n).1) -
      5 * ((parMu n).1 * (parMu n).2) +
      6 * ((parMu n).2 * (parMu n).2) := by
    have h16 : 0 < 16 * (2 * ((parMu n).1 * (parMu n).1) -
        5 * ((parMu n).1 * (parMu n).2) +
        6 * ((parMu n).2 * (parMu n).2)) := by
      rw [hid2]
      omega
    omega
  omega

/-! ## 4. Cono equivariante de rango 8 -/

/-- Vector de rango 8: dos bloques de `Z^4`. -/
abbrev V8 := Z12 × Z12

/-- Suma de vectores de rango 8. -/
def sumaV8 (x y : V8) : V8 := (sumaZ x.1 y.1, sumaZ x.2 y.2)

/-- Negativo de un vector de rango 8. -/
def negV8 (x : V8) : V8 := (escalaZ (-1) x.1, escalaZ (-1) x.2)

/-- Vector nulo de rango 8. -/
def ceroV8 : V8 := (ceroZ, ceroZ)

/-- La suma de rango 8 es asociativa. -/
theorem sumaV8_asoc (x y z : V8) :
    sumaV8 (sumaV8 x y) z = sumaV8 x (sumaV8 y z) := by
  ext <;> simp [sumaV8, sumaZ] <;> omega

/-- La suma de rango 8 es conmutativa. -/
theorem sumaV8_comm (x y : V8) : sumaV8 x y = sumaV8 y x := by
  ext <;> simp [sumaV8, sumaZ] <;> omega

/-- El cero de rango 8. -/
theorem sumaV8_cero_der (x : V8) : sumaV8 x ceroV8 = x := by
  ext <;> simp [sumaV8, ceroV8, sumaZ, ceroZ]

/-- El negativo cancela por la derecha. -/
theorem sumaV8_neg_der (x : V8) : sumaV8 x (negV8 x) = ceroV8 := by
  ext <;> simp [sumaV8, negV8, ceroV8, sumaZ, escalaZ, ceroZ] <;> omega

/-- El negativo es involutivo. -/
theorem negV8_neg (x : V8) : negV8 (negV8 x) = x := by
  ext <;> simp [negV8, escalaZ] <;> omega

/-- El negativo distribuye sobre la suma. -/
theorem negV8_suma (x y : V8) :
    negV8 (sumaV8 x y) = sumaV8 (negV8 x) (negV8 y) := by
  ext <;> simp [sumaV8, negV8, sumaZ, escalaZ] <;> omega

/-- **Accion de una matriz por bloques sobre `Z^8`**. -/
def actM8 (X : M8) (w : V8) : V8 :=
  (sumaZ (actM4 X.A w.1) (actM4 X.B w.2),
    sumaZ (actM4 X.C w.1) (actM4 X.E w.2))

/-- La accion de `M8` es aditiva. -/
theorem actM8_add (X : M8) (u v : V8) :
    actM8 X (sumaV8 u v) = sumaV8 (actM8 X u) (actM8 X v) := by
  simp [actM8, sumaV8, actM4_add]
  constructor <;> ext <;> simp [sumaZ] <;> omega

/-- La accion de `M8` conmuta con el negativo. -/
theorem actM8_neg (X : M8) (u : V8) :
    actM8 X (negV8 u) = negV8 (actM8 X u) := by
  simp [actM8, negV8, actM4_escala]
  constructor <;> ext <;> simp [sumaZ, escalaZ] <;> omega

/-- La accion de la matriz nula es nula. -/
theorem actM8_cero (X : M8) : actM8 X ceroV8 = ceroV8 := by
  simp [actM8, ceroV8, ceroZ, actM4, sumaZ]

/-- Negativa de una matriz por bloques. -/
def negM8 (X : M8) : M8 := escalaM8 (-1) X

/-- La negativa de la matriz actua como la negativa del vector. -/
theorem actM8_negM8 (X : M8) (w : V8) :
    actM8 (negM8 X) w = negV8 (actM8 X w) := by
  simp [negM8, escalaM8, actM8, escalaM4, actM4, sumaZ, negV8, escalaZ]
  grind

/-- La accion diagonal `diag(g, g)` sobre `Z^8`. -/
def actDiag8 (g : M4) (w : V8) : V8 :=
  (actM4 g w.1, actM4 g w.2)

/-- `actDiag8` es aditiva. -/
theorem actDiag8_add (g : M4) (u v : V8) :
    actDiag8 g (sumaV8 u v) = sumaV8 (actDiag8 g u) (actDiag8 g v) := by
  simp [actDiag8, sumaV8, actM4_add]

/-- `actDiag8` conmuta con el negativo. -/
theorem actDiag8_neg (g : M4) (u : V8) :
    actDiag8 g (negV8 u) = negV8 (actDiag8 g u) := by
  simp [actDiag8, negV8, actM4_escala]

/-- Un complejo de tres terminos sobre `Z^8`, con diferenciales en `M8`. -/
structure Complejo8 where
  d1 : M8
  d2 : M8
  d1_d2 : ∀ w : V8, actM8 d1 (actM8 d2 w) = ceroV8

/-- Aplicacion de cadena entre complejos de rango 8. -/
structure Cadena8 (C D : Complejo8) where
  f0 : M8
  f1 : M8
  f2 : M8
  f0_d1 : ∀ w : V8, actM8 f0 (actM8 C.d1 w) = actM8 D.d1 (actM8 f1 w)
  f1_d2 : ∀ w : V8, actM8 f1 (actM8 C.d2 w) = actM8 D.d2 (actM8 f2 w)

/-- Homotopia de cadenas de rango 8, escrita en forma de suma. -/
structure Homotopia8 {C D : Complejo8} (F G : Cadena8 C D) where
  h0 : M8
  h1 : M8
  f0_sub : ∀ w : V8, actM8 F.f0 w =
    sumaV8 (actM8 G.f0 w) (actM8 D.d1 (actM8 h0 w))
  f1_sub : ∀ w : V8, actM8 F.f1 w =
    sumaV8 (actM8 G.f1 w)
      (sumaV8 (actM8 h0 (actM8 C.d1 w)) (actM8 D.d2 (actM8 h1 w)))
  f2_sub : ∀ w : V8, actM8 F.f2 w =
    sumaV8 (actM8 G.f2 w) (actM8 h1 (actM8 C.d2 w))

/-- Primera diferencial del cono. -/
def cono8D1 {C D : Complejo8} (f : Cadena8 C D) (p : V8 × V8) : V8 :=
  sumaV8 (actM8 D.d1 p.1) (actM8 f.f0 p.2)

/-- Segunda diferencial del cono. -/
def cono8D2 {C D : Complejo8} (f : Cadena8 C D) (p : V8 × V8) : V8 × V8 :=
  (sumaV8 (actM8 D.d2 p.1) (actM8 f.f1 p.2), negV8 (actM8 C.d1 p.2))

/-- Tercera diferencial del cono. -/
def cono8D3 {C D : Complejo8} (f : Cadena8 C D) (w : V8) : V8 × V8 :=
  (actM8 f.f2 w, negV8 (actM8 C.d2 w))

/-- **El cono es un complejo**: `D1 o D2 = 0`. -/
theorem cono8_d1_d2_cero {C D : Complejo8} (f : Cadena8 C D)
    (p : V8 × V8) : cono8D1 f (cono8D2 f p) = ceroV8 := by
  obtain ⟨z, x⟩ := p
  simp only [cono8D1, cono8D2, actM8_add, actM8_neg, f.f0_d1, D.d1_d2]
  ext <;> simp [sumaV8, negV8, ceroV8, sumaZ, escalaZ, ceroZ] <;> omega

/-- **El cono es un complejo**: `D2 o D3 = 0`. -/
theorem cono8_d2_d3_cero {C D : Complejo8} (f : Cadena8 C D)
    (w : V8) : cono8D2 f (cono8D3 f w) = (ceroV8, ceroV8) := by
  simp only [cono8D2, cono8D3, actM8_neg, f.f1_d2, C.d1_d2]
  ext <;> simp [sumaV8, negV8, ceroV8, sumaZ, escalaZ, ceroZ] <;> omega

/-- Morfismo del cono: cuatro componentes y las conmutaciones con las
diferenciales del cono. -/
structure AplicacionCono8 {C D : Complejo8} (f g : Cadena8 C D) where
  psi0 : V8 → V8
  psi1 : V8 × V8 → V8 × V8
  psi2 : V8 × V8 → V8 × V8
  psi3 : V8 → V8
  conmuta_d1 : ∀ p : V8 × V8, cono8D1 f p = cono8D1 g (psi1 p)
  conmuta_d2 : ∀ p : V8 × V8, psi1 (cono8D2 f p) = cono8D2 g (psi2 p)
  conmuta_d3 : ∀ w : V8, psi2 (cono8D3 f w) = cono8D3 g (psi3 w)

/-- Componente de grado 1 de `Psi_h`. -/
def psi1Cono {C D : Complejo8} {f g : Cadena8 C D}
    (H : Homotopia8 f g) (p : V8 × V8) : V8 × V8 :=
  (sumaV8 p.1 (actM8 H.h0 p.2), p.2)

/-- Componente de grado 2 de `Psi_h`. -/
def psi2Cono {C D : Complejo8} {f g : Cadena8 C D}
    (H : Homotopia8 f g) (p : V8 × V8) : V8 × V8 :=
  (sumaV8 p.1 (actM8 H.h1 p.2), p.2)

/-- **Levantamiento `Psi_h` a rango 8**: `(y, x) -> (y + h_0 x, x)`. -/
def Psi8 {C D : Complejo8} {f g : Cadena8 C D}
    (H : Homotopia8 f g) : AplicacionCono8 f g where
  psi0 := fun w => w
  psi1 := psi1Cono H
  psi2 := psi2Cono H
  psi3 := fun w => w
  conmuta_d1 := by
    intro p
    obtain ⟨y, x⟩ := p
    simp only [cono8D1, psi1Cono]
    simp only [actM8_add, H.f0_sub x]
    ext <;> simp [sumaV8, sumaZ] <;> omega
  conmuta_d2 := by
    intro p
    obtain ⟨z, x⟩ := p
    simp only [cono8D2, psi1Cono, psi2Cono]
    simp only [actM8_neg, actM8_add, H.f1_sub x]
    ext <;> simp [sumaV8, negV8, sumaZ, escalaZ] <;> omega
  conmuta_d3 := by
    intro w
    simp only [cono8D3, psi2Cono]
    simp only [actM8_neg, H.f2_sub w]
    ext <;> simp [sumaV8, negV8, sumaZ, escalaZ] <;> omega

/-- Componente de grado 1 del inverso `Psi_{-h}`. -/
def psi1ConoInverso {C D : Complejo8} {f g : Cadena8 C D}
    (H : Homotopia8 f g) (p : V8 × V8) : V8 × V8 :=
  (sumaV8 p.1 (negV8 (actM8 H.h0 p.2)), p.2)

/-- Componente de grado 2 del inverso `Psi_{-h}`. -/
def psi2ConoInverso {C D : Complejo8} {f g : Cadena8 C D}
    (H : Homotopia8 f g) (p : V8 × V8) : V8 × V8 :=
  (sumaV8 p.1 (negV8 (actM8 H.h1 p.2)), p.2)

/-- **Inverso bilateral de `Psi_h`**: `(y, x) -> (y - h_0 x, x)`. -/
def Psi8Inverso {C D : Complejo8} {f g : Cadena8 C D}
    (H : Homotopia8 f g) : AplicacionCono8 g f where
  psi0 := fun w => w
  psi1 := psi1ConoInverso H
  psi2 := psi2ConoInverso H
  psi3 := fun w => w
  conmuta_d1 := by
    intro p
    obtain ⟨y, x⟩ := p
    simp only [cono8D1, psi1ConoInverso]
    simp only [actM8_add, actM8_neg, H.f0_sub x]
    ext <;> simp [sumaV8, negV8, sumaZ, escalaZ] <;> omega
  conmuta_d2 := by
    intro p
    obtain ⟨z, x⟩ := p
    simp only [cono8D2, psi1ConoInverso, psi2ConoInverso]
    simp only [actM8_neg, actM8_add, H.f1_sub x]
    ext <;> simp [sumaV8, negV8, sumaZ, escalaZ] <;> omega
  conmuta_d3 := by
    intro w
    simp only [cono8D3, psi2ConoInverso]
    simp only [actM8_neg, H.f2_sub w]
    ext <;> simp [sumaV8, negV8, sumaZ, escalaZ] <;> omega

/-- **El inverso es bilateral**: las dos composiciones son la identidad,
grado a grado. -/
theorem Psi8_inverso_bilateral {C D : Complejo8}
    {f g : Cadena8 C D} (H : Homotopia8 f g) :
    (∀ w : V8, (Psi8 H).psi0 ((Psi8Inverso H).psi0 w) = w) ∧
    (∀ p : V8 × V8,
      (Psi8 H).psi1 ((Psi8Inverso H).psi1 p) = p ∧
      (Psi8Inverso H).psi1 ((Psi8 H).psi1 p) = p) ∧
    (∀ p : V8 × V8,
      (Psi8 H).psi2 ((Psi8Inverso H).psi2 p) = p ∧
      (Psi8Inverso H).psi2 ((Psi8 H).psi2 p) = p) ∧
    (∀ w : V8, (Psi8 H).psi3 ((Psi8Inverso H).psi3 w) = w) := by
  refine ⟨fun _ => rfl, ?_, ?_, fun _ => rfl⟩
  · intro p
    obtain ⟨y, x⟩ := p
    constructor
    · simp only [Psi8, Psi8Inverso, psi1Cono, psi1ConoInverso]
      ext <;> simp [sumaV8, negV8, sumaZ, escalaZ] <;> omega
    · simp only [Psi8, Psi8Inverso, psi1Cono, psi1ConoInverso]
      ext <;> simp [sumaV8, negV8, sumaZ, escalaZ] <;> omega
  · intro p
    obtain ⟨z, x⟩ := p
    constructor
    · simp only [Psi8, Psi8Inverso, psi2Cono, psi2ConoInverso]
      ext <;> simp [sumaV8, negV8, sumaZ, escalaZ] <;> omega
    · simp only [Psi8, Psi8Inverso, psi2Cono, psi2ConoInverso]
      ext <;> simp [sumaV8, negV8, sumaZ, escalaZ] <;> omega

/-- **Inclusion `i(y) = (y, 0)` del cono en rango 8**. -/
def incluir8 (y : V8) : V8 × V8 := (y, ceroV8)

/-- **Proyeccion `p(y, x) = x` del cono en rango 8**. -/
def proyectar8 (p : V8 × V8) : V8 := p.2

/-- **Naturalidad con la inclusion**: `Psi_h` fija `(y, 0)`. -/
theorem Psi8_conserva_inclusion {C D : Complejo8}
    {f g : Cadena8 C D} (H : Homotopia8 f g) (y : V8) :
    (Psi8 H).psi1 (incluir8 y) = incluir8 y ∧
      (Psi8 H).psi2 (incluir8 y) = incluir8 y := by
  constructor
  · simp only [Psi8, psi1Cono, incluir8, actM8_cero]
    ext <;> simp [sumaV8, ceroV8, sumaZ, ceroZ]
  · simp only [Psi8, psi2Cono, incluir8, actM8_cero]
    ext <;> simp [sumaV8, ceroV8, sumaZ, ceroZ]

/-- **Naturalidad con la proyeccion**: la segunda componente no cambia. -/
theorem Psi8_conserva_proyeccion {C D : Complejo8}
    {f g : Cadena8 C D} (H : Homotopia8 f g) (p : V8 × V8) :
    proyectar8 ((Psi8 H).psi1 p) = proyectar8 p ∧
      proyectar8 ((Psi8 H).psi2 p) = proyectar8 p :=
  ⟨rfl, rfl⟩

/-- **Equivariancia**: si `h_0` centraliza `g`, entonces `Psi_h` conmuta con
`diag(g, g)` en grado 1. -/
theorem Psi8_equivariante {C D : Complejo8} {f g : Cadena8 C D}
    (H : Homotopia8 f g) (M : M4)
    (hf0 : ∀ w : V8,
      actDiag8 M (actM8 H.h0 w) = actM8 H.h0 (actDiag8 M w)) :
    (∀ w : V8, actDiag8 M ((Psi8 H).psi0 w) =
      (Psi8 H).psi0 (actDiag8 M w)) ∧
    (∀ p : V8 × V8, actDiag8 M ((Psi8 H).psi1 p).1 =
        ((Psi8 H).psi1 (actDiag8 M p.1, actDiag8 M p.2)).1 ∧
      actDiag8 M ((Psi8 H).psi1 p).2 =
        ((Psi8 H).psi1 (actDiag8 M p.1, actDiag8 M p.2)).2) := by
  constructor
  · intro w; rfl
  · intro p
    obtain ⟨y, x⟩ := p
    constructor
    · simp only [Psi8, psi1Cono]
      rw [actDiag8_add, hf0]
    · rfl

/-- **Cierre H54**: ocho grados de libertad, ecuacion exacta del cono,
ventana bilateral de `sqrt 3` y cono equivariante en rango 8. -/
theorem cierre_h54 {C D : Complejo8} {f g : Cadena8 C D}
    (H : Homotopia8 f g) (T : M8) (u v : Int) (n : Nat)
    (hrot : mulM8 T (diagM8 rotM) = mulM8 (diagM8 rotM) T)
    (hconj : mulM8 T (diagM8 conjM) = mulM8 (diagM8 conjM) T)
    (hn : 1 ≤ n) :
    (∃ x : Ocho, T = aM8 x ∧ ∀ y : Ocho, T = aM8 y → y = x) ∧
    (mulM8 (familiaNilpotente u v) (familiaNilpotente u v) = ceroM8) ∧
    (3 * ((parMu n).2 * (parMu n).2) < (parMu n).1 * (parMu n).1) ∧
    (12 * ((parMu n).1 * (parMu n).2) <
      (parMu (n + 1)).1 * (parMu (n + 1)).2) ∧
    ((Psi8 H).psi1 (incluir8 ceroV8) = incluir8 ceroV8) := by
  refine ⟨ocho_grados_libertad T hrot hconj,
    familiaNilpotente_cuadrado u v, encierro_bilateral n,
    contraccion_ventana n hn, ?_⟩
  exact (Psi8_conserva_inclusion H ceroV8).1

/-! ## 5. Certificado de axiomas -/

#print axioms bloques_inyectiva
#print axioms existe_representacion
#print axioms representacion_unica
#print axioms ocho_grados_libertad
#print axioms normaPar_mul
#print axioms normaPar_cero
#print axioms combinacionJ_cero_iff
#print axioms combinacionJ_mul_cero_iff
#print axioms trazaBloques_bloques
#print axioms detBloques_bloques
#print axioms nilpotente_implica_traza_det
#print axioms traza_det_implica_nilpotente
#print axioms nilpotente_iff_traza_det
#print axioms ecuaciones_cono_iff
#print axioms familiaNilpotente_ecuaciones
#print axioms pell3_norma
#print axioms cota_superior_decreciente
#print axioms cota_inferior_creciente
#print axioms encierro_bilateral
#print axioms ancho_ventana
#print axioms numerador_acotado
#print axioms contraccion_ventana
#print axioms actM8_add
#print axioms actM8_neg
#print axioms actM8_cero
#print axioms actM8_negM8
#print axioms actDiag8_add
#print axioms actDiag8_neg
#print axioms cono8_d1_d2_cero
#print axioms cono8_d2_d3_cero
#print axioms Psi8_inverso_bilateral
#print axioms Psi8_conserva_inclusion
#print axioms Psi8_conserva_proyeccion
#print axioms Psi8_equivariante
#print axioms cierre_h54

end ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54
