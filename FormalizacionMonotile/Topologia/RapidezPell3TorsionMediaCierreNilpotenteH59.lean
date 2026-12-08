import FormalizacionMonotile.Topologia.BiseccionProfundidadPell3ContraccionComplejo4H58

/-!
# RapidezPell3TorsionMediaCierreNilpotenteH59

H58 cerro la biseccion de `K` y la contraccion del complejo de cuatro terminos.
H59 sube dos escalones mas y los une en un solo enunciado:

* **Rapidez entera de Pell-3.**  En el cono `H^2 - 3 K^2 > 0` con `H > 0`,
  `K < 0`, el signo de la evaluacion `eval H K k = H b_k + K a_k` se decide
  sin cocientes ni logaritmos:

    `0 <= eval H K k  <=>  K^2 <= (H^2 - 3 K^2) b_k^2`,

  y lo analogo estricto.  La prueba usa solo `a_k^2 - 3 b_k^2 = 1`.

* **Factor tres en los pasos negativos.**  Mientras `K' = H + 2 K < 0`, no se
  biseca: se **tritura**,

    `3 (-K') <= (-K) - 1`.

  Es estrictamente mas fuerte que la biseccion de H58 (`2 (-K') <= -K - 1`).

* **Ley de la raya de unidades.**  La raya extremal `(a_n, -b_n)` alcanza
  exactamente el cero en el paso `n` y la unidad en el paso `n + 1`, y vale
  `-1` en `n - 1`.  Es el testigo que satura la cota de caja.

* **Caja exacta.**  Si `H <= a_n`, el funcional ya esta en `K_n >= 0`; si
  `H < a_n`, ya esta en `K_n > 0`.  El paso siguiente `K_{n+1}` es siempre
  positivo en la caja.

* **Aniquilacion de la homologia media por `c = u^2 + 3 v^2`.**  Si el ciclo
  `X` cumple `D X = 0`, la contraccion `S` de H58 lo manda a un borde escalado:
  `D (S X) = c X`.  Para `c = 1` (`(u, v) = (+-1, 0)`) esto es la exactitud
  entera del complejo.

* **Cierre nilpotente de la rotacion de Wick.**  `T = D + c S` satisface
  `T^2 = 0`, porque `D^2 = 0`, `{D, S} = c I` y `S^2 = -I`; en `c = 1` es la
  rotacion de 45 grados del plano hiperbolico.

Sin `sorry`, sin `admit`, sin `native_decide` y sin axiomas propios.
-/

set_option maxHeartbeats 2000000

namespace RapidezPell3TorsionMediaCierreNilpotenteH59

open InflacionSpectreZ12EulerHodgeH35
open Pell3CartanKillingSpectreH36
open ReticuloHermiticoConoDiferencialH39
open DiedralD12ConectorConoAdicionSpectreH41
open CentralizadorSpectreSucesionConoPellH42
open DeflacionSpectreHomotopiaConoBezoutPellH44
open GeneradorHiperbolicoSpectreExactaConoCatalanPellH47
open CotizacionPell3ConoMatricialH52
open EndomorfismosD12Rango8AproximacionConoHomotopicoH53
open VentanaPell3ClasificacionOrbitaUnidadH56
open AutodualidadVentanaPell3DescensoConoH57
open BiseccionProfundidadPell3ContraccionComplejo4H58

/-! ## 1. Comparacion de cuadrados -/

/-- Para enteros no negativos, comparar cuadrados es comparar los numeros. -/
theorem sq_le_sq_iff_nonneg (X Y : Int) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    X * X ≤ Y * Y ↔ X ≤ Y := by
  constructor
  · intro h
    by_cases hle : X ≤ Y
    · exact hle
    · exfalso
      have hlt : Y < X := by omega
      have h2 : Y * Y < X * X := Int.mul_self_lt_mul_self hY hlt
      omega
  · intro h
    exact Int.mul_self_le_mul_self hX h

/-- Version estricta de la comparacion de cuadrados. -/
theorem sq_lt_sq_iff_nonneg (X Y : Int) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    X * X < Y * Y ↔ X < Y := by
  constructor
  · intro h
    by_cases hle : X < Y
    · exact hle
    · exfalso
      have hge : Y ≤ X := by omega
      have h2 : Y * Y ≤ X * X := Int.mul_self_le_mul_self hY hge
      omega
  · intro h
    exact Int.mul_self_lt_mul_self hX h

/-! ## 2. La orbita lee las dos evaluaciones -/

/-- La `k`-esima iteracion de `mu` tiene por coordenadas las dos evaluaciones
del funcional: `(evalInf, eval)`. -/
theorem coord_muIter (H K : Int) (k : Nat) :
    (muIter k (H, K)).1 = evalInf H K k ∧
      (muIter k (H, K)).2 = eval H K k := by
  have h := orbita_lee_evaluaciones H K k
  constructor <;> rw [h]

/-! ## 3. Rapidez entera de Pell-3 -/

/-- **Criterio de signo sin cocientes.**  Para `K < 0`, la evaluacion es no
negativa exactamente cuando `(-K) a_k <= H b_k`. -/
theorem eval_nonneg_iff_ratio (H K : Int) (_hK : K < 0) (k : Nat) :
    0 ≤ eval H K k ↔ (-K) * (parMu k).1 ≤ H * (parMu k).2 := by
  have h1 : K * (parMu k).1 = - ((-K) * (parMu k).1) := by grind
  simp only [eval, h1]
  omega

/-- **Rapidez entera (no negativa).**  En el cono y con `K < 0`, el signo de
la evaluacion lo decide la norma y la coordenada `b_k` del par de Pell-3:

  `0 <= eval H K k  <=>  K^2 <= (H^2 - 3 K^2) b_k^2`.

Todo entero: no hay cocientes ni logaritmos. -/
theorem rapidez_no_negativa (H K : Int) (hH : 0 < H) (hK : K < 0)
    (_hN : 0 < H * H - 3 * (K * K)) (k : Nat) :
    0 ≤ eval H K k ↔
      K * K ≤ (H * H - 3 * (K * K)) * ((parMu k).2 * (parMu k).2) := by
  rw [eval_nonneg_iff_ratio H K hK]
  have ha : 0 < (parMu k).1 := (parMu_pos k).1
  have hb : 0 ≤ (parMu k).2 := (parMu_pos k).2
  have hpell : (parMu k).1 * (parMu k).1 -
      3 * ((parMu k).2 * (parMu k).2) = 1 := pell3_invariante_inflacion k
  have haa : (parMu k).1 * (parMu k).1 =
      3 * ((parMu k).2 * (parMu k).2) + 1 := by omega
  have hX : 0 ≤ (-K) * (parMu k).1 := Int.mul_nonneg (by omega) (by omega)
  have hY : 0 ≤ H * (parMu k).2 := Int.mul_nonneg (by omega) hb
  rw [← sq_le_sq_iff_nonneg ((-K) * (parMu k).1) (H * (parMu k).2) hX hY]
  have e1 : ((-K) * (parMu k).1) * ((-K) * (parMu k).1) =
      (K * K) * ((parMu k).1 * (parMu k).1) := by grind
  have e2 : (H * (parMu k).2) * (H * (parMu k).2) =
      (H * H) * ((parMu k).2 * (parMu k).2) := by grind
  rw [e1, e2, haa]
  grind

/-- **Rapidez entera (estricta).**  Version estricta de la rapidez:
`0 < eval H K k  <=>  K^2 < (H^2 - 3 K^2) b_k^2`. -/
theorem rapidez_positiva (H K : Int) (hH : 0 < H) (hK : K < 0)
    (_hN : 0 < H * H - 3 * (K * K)) (k : Nat) :
    0 < eval H K k ↔
      K * K < (H * H - 3 * (K * K)) * ((parMu k).2 * (parMu k).2) := by
  have hstrict : 0 < eval H K k ↔
      (-K) * (parMu k).1 < H * (parMu k).2 := by
    have h1 : K * (parMu k).1 = - ((-K) * (parMu k).1) := by grind
    simp only [eval, h1]
    omega
  rw [hstrict]
  have ha : 0 < (parMu k).1 := (parMu_pos k).1
  have hb : 0 ≤ (parMu k).2 := (parMu_pos k).2
  have hpell : (parMu k).1 * (parMu k).1 -
      3 * ((parMu k).2 * (parMu k).2) = 1 := pell3_invariante_inflacion k
  have haa : (parMu k).1 * (parMu k).1 =
      3 * ((parMu k).2 * (parMu k).2) + 1 := by omega
  have hX : 0 ≤ (-K) * (parMu k).1 := Int.mul_nonneg (by omega) (by omega)
  have hY : 0 ≤ H * (parMu k).2 := Int.mul_nonneg (by omega) hb
  rw [← sq_lt_sq_iff_nonneg ((-K) * (parMu k).1) (H * (parMu k).2) hX hY]
  have e1 : ((-K) * (parMu k).1) * ((-K) * (parMu k).1) =
      (K * K) * ((parMu k).1 * (parMu k).1) := by grind
  have e2 : (H * (parMu k).2) * (H * (parMu k).2) =
      (H * H) * ((parMu k).2 * (parMu k).2) := by grind
  rw [e1, e2, haa]
  grind

/-! ## 4. Factor tres en los pasos negativos -/

/-- **Trituracion del descenso.**  Con el funcional en el cono, `H > 0`,
`K < 0` y el paso todavia negativo, el valor absoluto se reduce por un factor
al menos tres: `3 (-K') <= (-K) - 1`.  Es la version fuerte de la biseccion de
H58 y se prueba sin analizar casos pequenos: de `H^2 - 3 K^2 > 0` sale
`9 H^2 > 27 K^2 + 9 > 25 K^2`, luego `5 |K| < 3 H`. -/
theorem factor_tres_paso_negativo (H K : Int)
    (hN : 0 < H * H - 3 * (K * K)) (hH : 0 < H) (hK : K < 0)
    (_hK' : H + 2 * K < 0) :
    3 * (-(H + 2 * K)) ≤ (-K) - 1 := by
  have hm : 0 < -K := by omega
  have hkk : (-K) * (-K) = K * K := by grind
  have hk2 : 0 < K * K := cuadrado_pos_de_ne K (by omega)
  have hsq : 25 * ((-K) * (-K)) < 9 * (H * H) := by
    rw [hkk]
    omega
  have h5 : 0 ≤ 5 * (-K) := by omega
  have h3 : 0 ≤ 3 * H := by omega
  have hsq2 : (5 * (-K)) * (5 * (-K)) < (3 * H) * (3 * H) := by
    have e1 : (5 * (-K)) * (5 * (-K)) = 25 * ((-K) * (-K)) := by grind
    have e2 : (3 * H) * (3 * H) = 9 * (H * H) := by grind
    rw [e1, e2]
    exact hsq
  have hlt : 5 * (-K) < 3 * H :=
    (sq_lt_sq_iff_nonneg (5 * (-K)) (3 * H) h5 h3).mp hsq2
  have hle : 5 * (-K) + 1 ≤ 3 * H := by omega
  omega

/-! ## 5. La raya de unidades -/

/-- **Cero exacto en la raya.**  La raya `(a_n, -b_n)` anula la evaluacion en
el paso `n`: es la frontera de la ventana. -/
theorem raya_unidades_cero (n : Nat) :
    eval (parMu n).1 (-(parMu n).2) n = 0 := by
  simp only [eval]
  grind

/-- **Unidad exacta en la raya.**  Un paso despues, la raya vale `+1`. -/
theorem raya_unidades_uno (n : Nat) :
    eval (parMu n).1 (-(parMu n).2) (n + 1) = 1 := by
  simp only [eval]
  have h := ratio_diferencia n
  grind

/-- **Menos uno antes de la raya.**  Un paso antes, la raya vale `-1`: la
profundidad no negativa es exactamente `n`. -/
theorem raya_unidades_anterior (n : Nat) :
    eval (parMu (n + 1)).1 (-(parMu (n + 1)).2) n = -1 := by
  simp only [eval]
  have h := ratio_diferencia n
  grind

/-- **Ley de la raya de unidades.**  Los tres valores consecutivos de la raya
extremal: `-1`, `0`, `+1`. -/
theorem ley_raya_unidades (n : Nat) :
    eval (parMu (n + 1)).1 (-(parMu (n + 1)).2) n = -1 ∧
      eval (parMu (n + 1)).1 (-(parMu (n + 1)).2) (n + 1) = 0 ∧
      eval (parMu (n + 1)).1 (-(parMu (n + 1)).2) (n + 2) = 1 :=
  ⟨raya_unidades_anterior n, raya_unidades_cero (n + 1),
   raya_unidades_uno (n + 1)⟩

/-! ## 6. Caja de la ventana -/

/-- **Cota de caja no negativa.**  Si `H <= a_n`, el funcional ya ha entrado
en `K_n >= 0`.  La prueba es la rapidez entera: `3 K^2 < H^2 <= a_n^2` da
`K^2 <= b_n^2`, y `H^2 - 3 K^2 >= 1` da el factor que falta. -/
theorem caja_no_negativa (H K : Int) (hH : 0 < H) (hK : K < 0)
    (hN : 0 < H * H - 3 * (K * K)) (n : Nat)
    (hbox : H ≤ (parMu n).1) :
    0 ≤ eval H K n := by
  refine (rapidez_no_negativa H K hH hK hN n).mpr ?_
  have hN1 : (1 : Int) ≤ H * H - 3 * (K * K) := by omega
  have hHa : 0 ≤ H := by omega
  have hpell : (parMu n).1 * (parMu n).1 -
      3 * ((parMu n).2 * (parMu n).2) = 1 := pell3_invariante_inflacion n
  have haa : (parMu n).1 * (parMu n).1 =
      3 * ((parMu n).2 * (parMu n).2) + 1 := by omega
  have hs : H * H ≤ (parMu n).1 * (parMu n).1 :=
    Int.mul_self_le_mul_self hHa hbox
  have h3 : 3 * (K * K) < H * H := by omega
  have hK2le : K * K ≤ (parMu n).2 * (parMu n).2 := by omega
  have hb2 : 0 ≤ (parMu n).2 * (parMu n).2 := cuadrado_no_neg _
  have hprod : (parMu n).2 * (parMu n).2 ≤
      (H * H - 3 * (K * K)) * ((parMu n).2 * (parMu n).2) := by
    have h := Int.mul_le_mul_of_nonneg_right hN1 hb2
    simpa using h
  omega

/-- **Caja estricta.**  Si `H < a_n` el funcional esta estrictamente dentro
de `K_n > 0`. -/
theorem caja_positiva (H K : Int) (hH : 0 < H) (hK : K < 0)
    (hN : 0 < H * H - 3 * (K * K)) (n : Nat)
    (hbox : H < (parMu n).1) :
    0 < eval H K n := by
  cases n with
  | zero =>
      exfalso
      simp only [parMu_cero] at hbox
      omega
  | succ m =>
      refine (rapidez_positiva H K hH hK hN (m + 1)).mpr ?_
      have hN1 : (1 : Int) ≤ H * H - 3 * (K * K) := by omega
      have hHa : 0 ≤ H := by omega
      have hpell : (parMu (m + 1)).1 * (parMu (m + 1)).1 -
          3 * ((parMu (m + 1)).2 * (parMu (m + 1)).2) = 1 :=
        pell3_invariante_inflacion (m + 1)
      have haa : (parMu (m + 1)).1 * (parMu (m + 1)).1 =
          3 * ((parMu (m + 1)).2 * (parMu (m + 1)).2) + 1 := by omega
      have hslt : H * H < (parMu (m + 1)).1 * (parMu (m + 1)).1 :=
        Int.mul_self_lt_mul_self hHa hbox
      have hsle : H * H ≤ 3 * ((parMu (m + 1)).2 * (parMu (m + 1)).2) := by
        omega
      have h3 : 3 * (K * K) < H * H := by omega
      have hK2lt : K * K < (parMu (m + 1)).2 * (parMu (m + 1)).2 := by omega
      have hb2 : 0 ≤ (parMu (m + 1)).2 * (parMu (m + 1)).2 := cuadrado_no_neg _
      have hprod : (parMu (m + 1)).2 * (parMu (m + 1)).2 ≤
          (H * H - 3 * (K * K)) *
            ((parMu (m + 1)).2 * (parMu (m + 1)).2) := by
        have h := Int.mul_le_mul_of_nonneg_right hN1 hb2
        simpa using h
      omega

/-- **El paso siguiente ya es positivo.**  En la caja `H <= a_n`, el paso
`n + 1` esta estrictamente en `K > 0`: la profundidad positiva es a lo sumo
`n + 1`. -/
theorem caja_siguiente_positivo (H K : Int) (hH : 0 < H) (hK : K < 0)
    (hN : 0 < H * H - 3 * (K * K)) (n : Nat)
    (hbox : H ≤ (parMu n).1) :
    0 < eval H K (n + 1) := by
  refine (rapidez_positiva H K hH hK hN (n + 1)).mpr ?_
  have hN1 : (1 : Int) ≤ H * H - 3 * (K * K) := by omega
  have hHa : 0 ≤ H := by omega
  have hpell : (parMu n).1 * (parMu n).1 -
      3 * ((parMu n).2 * (parMu n).2) = 1 := pell3_invariante_inflacion n
  have haa : (parMu n).1 * (parMu n).1 =
      3 * ((parMu n).2 * (parMu n).2) + 1 := by omega
  have hs : H * H ≤ (parMu n).1 * (parMu n).1 :=
    Int.mul_self_le_mul_self hHa hbox
  have h3 : 3 * (K * K) < H * H := by omega
  have hK2le : K * K ≤ (parMu n).2 * (parMu n).2 := by omega
  have hbn : 0 ≤ (parMu n).2 := (parMu_pos n).2
  have hmono : (parMu n).2 < (parMu (n + 1)).2 := by
    rw [parMu_succ]
    have ha := (parMu_pos n).1
    omega
  have hsq : (parMu n).2 * (parMu n).2 <
      (parMu (n + 1)).2 * (parMu (n + 1)).2 :=
    Int.mul_self_lt_mul_self hbn hmono
  have hb2 : 0 ≤ (parMu (n + 1)).2 * (parMu (n + 1)).2 := cuadrado_no_neg _
  have hprod : (parMu (n + 1)).2 * (parMu (n + 1)).2 ≤
      (H * H - 3 * (K * K)) *
        ((parMu (n + 1)).2 * (parMu (n + 1)).2) := by
    have h := Int.mul_le_mul_of_nonneg_right hN1 hb2
    simpa using h
  omega

/-! ## 7. Aniquilacion de la homologia media y cierre nilpotente -/

/-- **Asociatividad del producto `8 x 8`.**  No existia en el arbol y se
necesita para mover la contraccion dentro de `D`; se prueba por expansion de
los cuatro bloques. -/
theorem mulM8_asoc (A B C : M8) :
    mulM8 (mulM8 A B) C = mulM8 A (mulM8 B C) := by
  simp only [mulM8]
  apply M8.ext <;> (simp only [sumaM4, mulM4]; grind)

/-- Distributividad del producto `8 x 8` por la izquierda sobre la suma. -/
theorem mulM8_suma_izq (A B C : M8) :
    mulM8 (sumaM8 A B) C = sumaM8 (mulM8 A C) (mulM8 B C) := by
  simp only [mulM8, sumaM8]
  apply M8.ext <;> (simp only [sumaM4, mulM4]; grind)

/-- Distributividad del producto `8 x 8` por la derecha sobre la suma. -/
theorem mulM8_suma_der (A B C : M8) :
    mulM8 A (sumaM8 B C) = sumaM8 (mulM8 A B) (mulM8 A C) := by
  simp only [mulM8, sumaM8]
  apply M8.ext <;> (simp only [sumaM4, mulM4]; grind)

/-- El escalado sale del producto por la izquierda. -/
theorem mulM8_escala_izq (k : Int) (A B : M8) :
    mulM8 (escalaM8 k A) B = escalaM8 k (mulM8 A B) := by
  simp only [mulM8, escalaM8]
  apply M8.ext <;> (simp only [sumaM4, mulM4, escalaM4]; grind)

/-- El escalado sale del producto por la derecha. -/
theorem mulM8_escala_der (k : Int) (A B : M8) :
    mulM8 A (escalaM8 k B) = escalaM8 k (mulM8 A B) := by
  simp only [mulM8, escalaM8]
  apply M8.ext <;> (simp only [sumaM4, mulM4, escalaM4]; grind)

/-- El producto por la identidad `8 x 8` no cambia nada, por la izquierda. -/
theorem mulM8_id_izq (A : M8) : mulM8 idM8 A = A := by
  simp only [mulM8, idM8]
  apply M8.ext <;> (simp only [sumaM4, mulM4, ceroM4, idM4]; grind)

/-- El producto por la matriz nula `8 x 8` es nulo, por la derecha. -/
theorem mulM8_cero_der (A : M8) : mulM8 A ceroM8 = ceroM8 := by
  simp only [mulM8, ceroM8]
  apply M8.ext <;> (simp only [sumaM4, mulM4, ceroM4]; grind)

/-- Componer escalados multiplica los escalares. -/
theorem escalaM8_escala (k l : Int) (X : M8) :
    escalaM8 k (escalaM8 l X) = escalaM8 (k * l) X := by
  simp only [escalaM8]
  apply M8.ext <;> (simp only [escalaM4]; grind)

/-- Sumar dos escalados del mismo elemento suma los escalares. -/
theorem sumaM8_escala (a b : Int) (X : M8) :
    sumaM8 (escalaM8 a X) (escalaM8 b X) = escalaM8 (a + b) X := by
  simp only [sumaM8, escalaM8]
  apply M8.ext <;> (simp only [sumaM4, escalaM4]; grind)

/-- Sumar la matriz nula `8 x 8` no cambia nada, por la derecha. -/
theorem sumaM8_cero_der (X : M8) : sumaM8 X ceroM8 = X := by
  simp only [sumaM8, ceroM8]
  apply M8.ext <;> (simp only [sumaM4_cero_der])

/-- Escalar por `1` no cambia nada. -/
theorem escalaM8_uno (X : M8) : escalaM8 1 X = X := by
  simp only [escalaM8]
  apply M8.ext <;> (simp only [escalaM4]; grind)

/-- **La rotacion de 45 grados tiene cuadrado `-I`.**  `S^2 = -I_8` en
`M_2(Z[J_Spec])`. -/
theorem rotacion_cuadrado :
    mulM8 SContraccion SContraccion = escalaM8 (-1) idM8 := by
  simp only [SContraccion, mulM8, escalaM8, idM8, escalaM4_id_J,
    combinacionJ_mul, combinacionJ_suma, combinacionJ_escala,
    ← combinacionJ_cero]
  apply M8.ext <;> (dsimp only <;> apply combinacionJ_ext <;> grind)

/-- **El ciclo se convierte en borde escalado.**  Si `D X = 0`, entonces
`D (S X) = (u^2 + 3 v^2) X`.  Todo el contenido es `D S + S D = c I` y la
asociatividad. -/
theorem aniquilacion_ciclo_por_c (u v : Int) (X : M8)
    (hX : mulM8 (familiaNilpotente u v) X = ceroM8) :
    mulM8 (familiaNilpotente u v) (mulM8 SContraccion X) =
      escalaM8 (u * u + 3 * (v * v)) X := by
  have hkey :
      sumaM8 (mulM8 (familiaNilpotente u v) (mulM8 SContraccion X))
          (mulM8 SContraccion (mulM8 (familiaNilpotente u v) X)) =
        escalaM8 (u * u + 3 * (v * v)) X := by
    rw [← mulM8_asoc (familiaNilpotente u v) SContraccion X,
      ← mulM8_asoc SContraccion (familiaNilpotente u v) X,
      ← mulM8_suma_izq, contraccion_D_S_suma, mulM8_escala_izq,
      mulM8_id_izq]
  rw [hX, mulM8_cero_der, sumaM8_cero_der] at hkey
  exact hkey

/-- **Exactitud entera en `c = 1`.**  Para `(u, v) = (+-1, 0)` la contraccion
es inversa homotopica exacta del diferencial sobre los ciclos:
`D (S X) = X` si `D X = 0`. -/
theorem exactitud_entera_c_uno (u v : Int) (X : M8)
    (hc : u * u + 3 * (v * v) = 1)
    (hX : mulM8 (familiaNilpotente u v) X = ceroM8) :
    mulM8 (familiaNilpotente u v) (mulM8 SContraccion X) = X := by
  rw [aniquilacion_ciclo_por_c u v X hX, hc, escalaM8_uno]

/-- **Rotacion de Wick.**  `T = D + c S`, con `c = u^2 + 3 v^2`. -/
def rotacionWick (u v : Int) : M8 :=
  sumaM8 (familiaNilpotente u v)
    (escalaM8 (u * u + 3 * (v * v)) SContraccion)

/-- **Cierre nilpotente de la rotacion de Wick.**  `(D + c S)^2 = 0`.  Es la
identidad `D^2 + c{D,S} + c^2 S^2 = 0 + c^2 I - c^2 I = 0`, sin usar ninguna
propiedad analitica. -/
theorem cierre_nilpotente_rotacion_wick (u v : Int) :
    mulM8 (rotacionWick u v) (rotacionWick u v) = ceroM8 := by
  simp only [rotacionWick, familiaNilpotente, SContraccion, mulM8, sumaM8,
    escalaM8, ceroM8, escalaM4_id_J, combinacionJ_mul, combinacionJ_suma,
    combinacionJ_escala, ← combinacionJ_cero]
  apply M8.ext <;> (dsimp only <;> apply combinacionJ_ext <;> grind)

/-- **La rotacion de Wick conmuta con `D12`.**  `T` hereda la equivariancia de
`D` y de `S`: conmuta con `diag(g, g)` para toda simetria `g` del grupo. -/
theorem rotacion_wick_conmuta_d12 (u v : Int) (g : M4) (hg : g ∈ d12M) :
    mulM8 (diagM8 g) (rotacionWick u v) =
      mulM8 (rotacionWick u v) (diagM8 g) := by
  simp only [rotacionWick]
  rw [mulM8_suma_der, mulM8_suma_izq, mulM8_escala_der, mulM8_escala_izq,
    familiaNilpotente_conmuta_d12 u v g hg, contraccion_conmuta_d12 g hg]

/-- **Cierre de H59.**  Reune la rapidez entera, el factor tres, la ley de la
raya, la caja de la ventana, la aniquilacion de la homologia media por
`c = u^2 + 3 v^2` y el cierre nilpotente de la rotacion de Wick. -/
theorem cierre_h59 (H K : Int) (hH : 0 < H) (hK : K < 0)
    (hN : 0 < H * H - 3 * (K * K)) (n : Nat) (u v : Int) (X : M8)
    (hbox : H ≤ (parMu n).1)
    (hX : mulM8 (familiaNilpotente u v) X = ceroM8) :
    (0 ≤ eval H K n) ∧
      (H < (parMu n).1 → 0 < eval H K n) ∧
      (0 < eval H K (n + 1)) ∧
      (eval (parMu n).1 (-(parMu n).2) n = 0) ∧
      (eval (parMu n).1 (-(parMu n).2) (n + 1) = 1) ∧
      (mulM8 (familiaNilpotente u v) (mulM8 SContraccion X) =
        escalaM8 (u * u + 3 * (v * v)) X) ∧
      (mulM8 (rotacionWick u v) (rotacionWick u v) = ceroM8) := by
  refine ⟨caja_no_negativa H K hH hK hN n hbox,
    fun hlt => caja_positiva H K hH hK hN n hlt,
    caja_siguiente_positivo H K hH hK hN n hbox,
    raya_unidades_cero n, raya_unidades_uno n,
    aniquilacion_ciclo_por_c u v X hX,
    cierre_nilpotente_rotacion_wick u v⟩

/-! ## 8. Certificado de axiomas -/

#print axioms sq_le_sq_iff_nonneg
#print axioms sq_lt_sq_iff_nonneg
#print axioms coord_muIter
#print axioms eval_nonneg_iff_ratio
#print axioms rapidez_no_negativa
#print axioms rapidez_positiva
#print axioms factor_tres_paso_negativo
#print axioms raya_unidades_cero
#print axioms raya_unidades_uno
#print axioms raya_unidades_anterior
#print axioms ley_raya_unidades
#print axioms caja_no_negativa
#print axioms caja_positiva
#print axioms caja_siguiente_positivo
#print axioms mulM8_asoc
#print axioms mulM8_suma_izq
#print axioms mulM8_suma_der
#print axioms mulM8_escala_izq
#print axioms mulM8_escala_der
#print axioms mulM8_id_izq
#print axioms mulM8_cero_der
#print axioms escalaM8_escala
#print axioms sumaM8_escala
#print axioms sumaM8_cero_der
#print axioms escalaM8_uno
#print axioms rotacion_cuadrado
#print axioms aniquilacion_ciclo_por_c
#print axioms exactitud_entera_c_uno
#print axioms cierre_nilpotente_rotacion_wick
#print axioms rotacion_wick_conmuta_d12
#print axioms cierre_h59

end RapidezPell3TorsionMediaCierreNilpotenteH59
