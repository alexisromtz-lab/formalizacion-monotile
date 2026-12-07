import FormalizacionMonotile.Topologia.GeneradorHiperbolicoSpectreExactaConoCatalanPellH47

/-!
# SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48

H47 aislo el generador hiperbolico `J_Spec = M_Spec - 2 I` con `J_Spec^2 = 3 I`
y las potencias bilaterales `M_Spec^{±n} = a_n I ± b_n J_Spec`.  H48 explota la
simetria bilateral `M_Spec^{±n}` para descomponer las formas de Gram, aislar la
recurrencia de generacion con coeficiente `14`, escindir el cono mediante una
retraccion y una seccion, y cerrar los puentes y congruencias de Pell-3:

* **Polarizacion bilateral.**  Las formas de Gram de las potencias positivas y
  negativas se reparten segun `Q_H^{(±n)} = a_{2n} GH ± 3 b_{2n} GK` y
  `Q_K^{(±n)} = ±b_{2n} GH + a_{2n} GK`, de modo que la parte simetrica vale
  `2 a_{2n} Q_H` y la antisimetrica `6 b_{2n} Q_K`.
* **Recurrencia de generacion.**  Los indices pares obedecen
  `a_{2(n+2)} = 14 a_{2(n+1)} - a_{2n}` y lo mismo para `b`, con polinomio
  caracteristico `det(t I - J_Spec) = (t^2 - 3)^2 = t^4 - 6 t^2 + 9`; tambien
  a nivel matricial `M_Spec^{2(n+2)} = 14 M_Spec^{2(n+1)} - M_Spec^{2n}`.
* **Escision del cono.**  La retraccion `p |-> p.1` y la seccion
  `y |-> (y, 0)` certifican que el cono se escinde como `D` mas el cono
  desplazado, con compatibilidad exacta con los diferenciales, y el automorfismo
  de signo `Phi` transporta retraccion, seccion y conector.
* **Puentes y congruencias de Pell-3.**  `a_{n+1} - a_n = b_{n+1} + b_n`,
  `a_{n+1} + a_n = 3 (b_{n+1} - b_n)`, `a_{2n+1} = 2 a_n a_{n+1} - 2`,
  `b_{2n+1} = 2 a_{n+1} b_n + 1 = 2 a_n b_{n+1} - 1`, el determinante
  `a_n b_{n+1} - a_{n+1} b_n = 1`, la paridad exacta y la regla `3 | b_n` sii
  `3 | n` con `3` nunca dividiendo a `a_n`.

Todo es aritmetica exacta sobre `Int`; sin `sorry`, sin `native_decide`, sin
Mathlib y sin axiomas propios.
-/

namespace SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48

set_option maxHeartbeats 1000000

open AnomaliaCubicaHodgeNormaZ12H32
open ReticuloHermiticoConoDiferencialH39
open WeylA2DihedroD12PoincareH33
open InflacionSpectreZ12EulerHodgeH35
open Pell3CartanKillingSpectreH36
open DiedralD12ConectorConoAdicionSpectreH41
open CentralizadorSpectreSucesionConoPellH42
open CayleyHamiltonSpectreNaturalidadConoPellH43
open DeflacionSpectreHomotopiaConoBezoutPellH44
open InvarianciaNormaSpectreCincoConoCassiniPellH45
open MinimoPotenciaSpectrePuppeConoPellH46
open GeneradorHiperbolicoSpectreExactaConoCatalanPellH47
open UnificacionMaestraH40

/-! ## 1. Polarizacion de las formas de Gram y simetria bilateral -/

/-- **Polarizacion sobre `GH`**: para `u I + v J_Spec` la forma de Gram es
`(u^2 + 3 v^2) GH + 6 u v GK`. -/
theorem gramM4_combinacionJ_GH (u v : Int) :
    gramM4 GH (combinacionJ u v) =
      sumaM4 (escalaM4 (u * u + 3 * (v * v)) GH)
             (escalaM4 (6 * (u * v)) GK) := by
  simp [gramM4, combinacionJ, combinacionM4, specM, escalaM4, sumaM4,
        mulM4, transposeM4, GH, GK, idM4]
  grind

/-- **Polarizacion sobre `GK`**: para `u I + v J_Spec` la forma de Gram es
`2 u v GH + (u^2 + 3 v^2) GK`. -/
theorem gramM4_combinacionJ_GK (u v : Int) :
    gramM4 GK (combinacionJ u v) =
      sumaM4 (escalaM4 (2 * (u * v)) GH)
             (escalaM4 (u * u + 3 * (v * v)) GK) := by
  simp [gramM4, combinacionJ, combinacionM4, specM, escalaM4, sumaM4,
        mulM4, transposeM4, GH, GK, idM4]
  grind

/-- **Forma `GH` de la potencia positiva**: `Q_H^{(n)} = a_{2n} GH + 3 b_{2n} GK`. -/
theorem gramM4_potencia_GH (n : Nat) :
    gramM4 GH (potenciaM4 specM n) =
      sumaM4 (escalaM4 ((parMu (2 * n)).1) GH)
             (escalaM4 (3 * (parMu (2 * n)).2) GK) := by
  rw [potencia_specM_combinacionJ n, gramM4_combinacionJ_GH]
  have hd := pell_duplicacion n
  have h1 : (parMu n).1 * (parMu n).1 + 3 * ((parMu n).2 * (parMu n).2)
      = (parMu (2 * n)).1 := hd.2.1.symm
  have h2 : 6 * ((parMu n).1 * (parMu n).2) = 3 * (parMu (2 * n)).2 := by
    rw [hd.2.2]; grind
  rw [h1, h2]

/-- **Forma `GH` de la potencia negativa**:
`Q_H^{(-n)} = a_{2n} GH - 3 b_{2n} GK`. -/
theorem gramM4_potencia_inversa_GH (n : Nat) :
    gramM4 GH (potenciaM4 inversaSpec n) =
      sumaM4 (escalaM4 ((parMu (2 * n)).1) GH)
             (escalaM4 (-(3 * (parMu (2 * n)).2)) GK) := by
  rw [potencia_inversa_combinacionJ n, gramM4_combinacionJ_GH]
  have hd := pell_duplicacion n
  have h1 : (parMu n).1 * (parMu n).1 +
        3 * (-(parMu n).2 * -(parMu n).2) = (parMu (2 * n)).1 := by
    rw [hd.2.1]; grind
  have h2 : 6 * ((parMu n).1 * -(parMu n).2) = -(3 * (parMu (2 * n)).2) := by
    rw [hd.2.2]; grind
  rw [h1, h2]

/-- **Forma `GK` de la potencia positiva**: `Q_K^{(n)} = b_{2n} GH + a_{2n} GK`. -/
theorem gramM4_potencia_GK (n : Nat) :
    gramM4 GK (potenciaM4 specM n) =
      sumaM4 (escalaM4 ((parMu (2 * n)).2) GH)
             (escalaM4 ((parMu (2 * n)).1) GK) := by
  rw [potencia_specM_combinacionJ n, gramM4_combinacionJ_GK]
  have hd := pell_duplicacion n
  have h1 : 2 * ((parMu n).1 * (parMu n).2) = (parMu (2 * n)).2 := hd.2.2.symm
  have h2 : (parMu n).1 * (parMu n).1 + 3 * ((parMu n).2 * (parMu n).2)
      = (parMu (2 * n)).1 := hd.2.1.symm
  rw [h1, h2]

/-- **Forma `GK` de la potencia negativa**:
`Q_K^{(-n)} = -b_{2n} GH + a_{2n} GK`. -/
theorem gramM4_potencia_inversa_GK (n : Nat) :
    gramM4 GK (potenciaM4 inversaSpec n) =
      sumaM4 (escalaM4 (-((parMu (2 * n)).2)) GH)
             (escalaM4 ((parMu (2 * n)).1) GK) := by
  rw [potencia_inversa_combinacionJ n, gramM4_combinacionJ_GK]
  have hd := pell_duplicacion n
  have h1 : 2 * ((parMu n).1 * -(parMu n).2) = -((parMu (2 * n)).2) := by
    rw [hd.2.2]; grind
  have h2 : (parMu n).1 * (parMu n).1 +
        3 * (-(parMu n).2 * -(parMu n).2) = (parMu (2 * n)).1 := by
    rw [hd.2.1]; grind
  rw [h1, h2]

/-- **Parte simetrica de `GH`**: `Q_H^{(n)} + Q_H^{(-n)} = 2 a_{2n} GH`. -/
theorem suma_gram_GH_bilateral (n : Nat) :
    sumaM4 (gramM4 GH (potenciaM4 specM n))
           (gramM4 GH (potenciaM4 inversaSpec n)) =
      escalaM4 (2 * (parMu (2 * n)).1) GH := by
  rw [gramM4_potencia_GH n, gramM4_potencia_inversa_GH n]
  simp [sumaM4, escalaM4, GH, GK]
  grind

/-- **Parte antisimetrica de `GH`**:
`Q_H^{(n)} - Q_H^{(-n)} = 6 b_{2n} GK`. -/
theorem diferencia_gram_GH_bilateral (n : Nat) :
    sumaM4 (gramM4 GH (potenciaM4 specM n))
           (escalaM4 (-1) (gramM4 GH (potenciaM4 inversaSpec n))) =
      escalaM4 (6 * (parMu (2 * n)).2) GK := by
  rw [gramM4_potencia_GH n, gramM4_potencia_inversa_GH n]
  simp [sumaM4, escalaM4, GH, GK]
  grind

/-- **Parte simetrica de `GK`**: `Q_K^{(n)} + Q_K^{(-n)} = 2 a_{2n} GK`. -/
theorem suma_gram_GK_bilateral (n : Nat) :
    sumaM4 (gramM4 GK (potenciaM4 specM n))
           (gramM4 GK (potenciaM4 inversaSpec n)) =
      escalaM4 (2 * (parMu (2 * n)).1) GK := by
  rw [gramM4_potencia_GK n, gramM4_potencia_inversa_GK n]
  simp [sumaM4, escalaM4, GH, GK]
  grind

/-- **Parte antisimetrica de `GK`**:
`Q_K^{(n)} - Q_K^{(-n)} = 2 b_{2n} GH`. -/
theorem diferencia_gram_GK_bilateral (n : Nat) :
    sumaM4 (gramM4 GK (potenciaM4 specM n))
           (escalaM4 (-1) (gramM4 GK (potenciaM4 inversaSpec n))) =
      escalaM4 (2 * (parMu (2 * n)).2) GH := by
  rw [gramM4_potencia_GK n, gramM4_potencia_inversa_GK n]
  simp [sumaM4, escalaM4, GH, GK]
  grind

/-! ## 2. Polinomio caracteristico y recurrencia de generacion -/

/-- **Polinomio caracteristico del generador**:
`det(t I - J_Spec)`. -/
def caracteristicoJ (t : Int) : Int :=
  detM4 (sumaM4 (escalaM4 t idM4) (escalaM4 (-1) J_Spec))

/-- **Factorizacion doble**: `det(t I - J_Spec) = (t^2 - 3)^2`. -/
theorem caracteristicoJ_polinomio (t : Int) :
    caracteristicoJ t = (t * t - 3) * (t * t - 3) := by
  simp [caracteristicoJ, detM4, det3, sumaM4, escalaM4, idM4, J_Spec,
        combinacionM4, specM]
  grind

/-- **Forma desarrollada**: `det(t I - J_Spec) = t^4 - 6 t^2 + 9`. -/
theorem caracteristicoJ_expandido (t : Int) :
    caracteristicoJ t = t * t * t * t - 6 * (t * t) + 9 := by
  rw [caracteristicoJ_polinomio]
  grind

/-- **Recurrencia de generacion, parte `a`**:
`a_{2(n+2)} = 14 a_{2(n+1)} - a_{2n}`, coeficiente `14 = 2 * 7`. -/
theorem recurrencia_generacional_a (n : Nat) :
    (parMu (2 * (n + 2))).1 =
      14 * (parMu (2 * (n + 1))).1 - (parMu (2 * n)).1 := by
  have h0 := congrArg Prod.fst (parMu_dos_pasos (2 * n))
  have h1 := congrArg Prod.fst (parMu_dos_pasos (2 * n + 1))
  have h2 := congrArg Prod.fst (parMu_dos_pasos (2 * n + 2))
  have h1' : (parMu (2 * n + 3)).1 =
      4 * (parMu (2 * n + 2)).1 - (parMu (2 * n + 1)).1 := by
    simpa [show 2 * n + 3 = 2 * n + 1 + 2 by omega] using h1
  have h2' : (parMu (2 * n + 4)).1 =
      4 * (parMu (2 * n + 3)).1 - (parMu (2 * n + 2)).1 := by
    simpa [show 2 * n + 4 = 2 * n + 2 + 2 by omega] using h2
  rw [show 2 * (n + 2) = 2 * n + 4 by omega,
      show 2 * (n + 1) = 2 * n + 2 by omega]
  omega

/-- **Recurrencia de generacion, parte `b`**:
`b_{2(n+2)} = 14 b_{2(n+1)} - b_{2n}`. -/
theorem recurrencia_generacional_b (n : Nat) :
    (parMu (2 * (n + 2))).2 =
      14 * (parMu (2 * (n + 1))).2 - (parMu (2 * n)).2 := by
  have h0 := congrArg Prod.snd (parMu_dos_pasos (2 * n))
  have h1 := congrArg Prod.snd (parMu_dos_pasos (2 * n + 1))
  have h2 := congrArg Prod.snd (parMu_dos_pasos (2 * n + 2))
  have h1' : (parMu (2 * n + 3)).2 =
      4 * (parMu (2 * n + 2)).2 - (parMu (2 * n + 1)).2 := by
    simpa [show 2 * n + 3 = 2 * n + 1 + 2 by omega] using h1
  have h2' : (parMu (2 * n + 4)).2 =
      4 * (parMu (2 * n + 3)).2 - (parMu (2 * n + 2)).2 := by
    simpa [show 2 * n + 4 = 2 * n + 2 + 2 by omega] using h2
  rw [show 2 * (n + 2) = 2 * n + 4 by omega,
      show 2 * (n + 1) = 2 * n + 2 by omega]
  omega

/-- **Recurrencia matricial de generacion**:
`M_Spec^{2(n+2)} = 14 M_Spec^{2(n+1)} - M_Spec^{2n}`. -/
theorem potencia_par_recurrencia_catorce (n : Nat) :
    potenciaM4 specM (2 * (n + 2)) =
      sumaM4 (escalaM4 14 (potenciaM4 specM (2 * (n + 1))))
             (escalaM4 (-1) (potenciaM4 specM (2 * n))) := by
  rw [potencia_specM_combinacionJ (2 * (n + 2)),
      potencia_specM_combinacionJ (2 * (n + 1)),
      potencia_specM_combinacionJ (2 * n),
      combinacionJ_escala, combinacionJ_escala, combinacionJ_suma]
  have h1 := recurrencia_generacional_a n
  have h2 := recurrencia_generacional_b n
  congr 1 <;> omega

/-! ## 3. Escision del cono: retraccion y seccion -/

/-- **Retraccion sobre el sumando `D`** en grado `1`. -/
def proyeccionD1 (p : Int × Int) : Int := p.1

/-- **Retraccion sobre el sumando `D`** en grado `2`. -/
def proyeccionD2 (p : Int × Int) : Int := p.1

/-- **Seccion del sumando `D`** en grado `1`, `y |-> (y, 0)`. -/
def seccionD1 (y : Int) : Int × Int := inclusion1 y

/-- **Seccion del sumando `D`** en grado `2`, `z |-> (z, 0)`. -/
def seccionD2 (z : Int) : Int × Int := inclusion2 z

/-- La seccion del grado `1` es una seccion de la retraccion. -/
theorem retraccion_seccion_uno (y : Int) : proyeccionD1 (seccionD1 y) = y := rfl

/-- La seccion del grado `2` es una seccion de la retraccion. -/
theorem retraccion_seccion_dos (z : Int) : proyeccionD2 (seccionD2 z) = z := rfl

/-- **Escision de grados en `1`**: todo ciclo se descompone en su parte `D`
y su parte del cono desplazado. -/
theorem escision_componentes_uno (p : Int × Int) :
    p = (proyeccionD1 p, conector1 p) := rfl

/-- **Escision de grados en `2`**. -/
theorem escision_componentes_dos (p : Int × Int) :
    p = (proyeccionD2 p, conector2 p) := rfl

/-- **Compatibilidad de la seccion con el diferencial en grado `1`**:
`d_1 (y, 0) = D.d1 y`. -/
theorem seccion_diferencial_uno (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (y : Int) : conoD1 C D f (seccionD1 y) = D.d1 y :=
  (inclusion_es_cadena C D f y 0).1

/-- **Compatible con el diferencial en grado `2`**:
`p_1 (d_2 (z, 0)) = D.d2 z`, i.e. la retraccion del diferencial del cono
recupera el diferencial de `D`. -/
theorem seccion_diferencial_dos (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (z : Int) : proyeccionD1 (conoD2 C D f (seccionD2 z)) = D.d2 z := by
  show proyeccionD1 (conoD2 C D f (inclusion2 z)) = D.d2 z
  rw [(inclusion_es_cadena C D f 0 z).2]
  rfl

/-- **Escision completa del cono**: retraccion, seccion, descomposicion de
grados y compatibilidad con los dos diferenciales y el conector. -/
theorem escision_cono (C D : Complejo3Int) (f : AplicacionCadena3 C D) :
    (∀ y : Int, proyeccionD1 (seccionD1 y) = y) ∧
    (∀ z : Int, proyeccionD2 (seccionD2 z) = z) ∧
    (∀ p : Int × Int, p = (proyeccionD1 p, conector1 p)) ∧
    (∀ p : Int × Int, p = (proyeccionD2 p, conector2 p)) ∧
    (∀ y : Int, conoD1 C D f (seccionD1 y) = D.d1 y) ∧
    (∀ z : Int, proyeccionD1 (conoD2 C D f (seccionD2 z)) = D.d2 z) ∧
    (∀ p : Int × Int, conector1 (conoD2 C D f p) = -(C.d1 (conector1 p))) ∧
    (∀ x : Int, conector2 (conoD3 C D f x) = -(C.d2 x)) :=
  ⟨retraccion_seccion_uno, retraccion_seccion_dos,
   escision_componentes_uno, escision_componentes_dos,
   seccion_diferencial_uno C D f, seccion_diferencial_dos C D f,
   conector1_diferencial C D f, conector2_diferencial C D f⟩

/-- **Naturalidad de la retraccion**: `Phi(alpha, beta)` escala la proyeccion
sobre `D` por `alpha`. -/
theorem phi_proyeccion (alpha beta : Bool) (p : Int × Int) :
    proyeccionD1 (Phi alpha beta p) = signo alpha * proyeccionD1 p ∧
    proyeccionD2 (Phi alpha beta p) = signo alpha * proyeccionD2 p := by
  constructor <;> simp [Phi, proyeccionD1, proyeccionD2]

/-- **Naturalidad de la escision**: el automorfismo de signo transporta
retraccion, conector y secciones, con los escalados `alpha` y `beta`. -/
theorem naturalidad_escision (C D : Complejo3Int) (_f : AplicacionCadena3 C D)
    (alpha beta : Bool) :
    (∀ p : Int × Int,
      proyeccionD1 (Phi alpha beta p) = signo alpha * proyeccionD1 p) ∧
    (∀ p : Int × Int,
      conector1 (Phi alpha beta p) = signo beta * conector1 p) ∧
    (∀ y : Int,
      Phi alpha beta (seccionD1 y) = seccionD1 (signo alpha * y)) ∧
    (∀ z : Int,
      Phi alpha beta (seccionD2 z) = seccionD2 (signo alpha * z)) :=
  ⟨fun p => (phi_proyeccion alpha beta p).1,
   fun p => (phi_conector alpha beta p).1,
   fun y => (phi_inclusion alpha beta y 0).1,
   fun z => (phi_inclusion alpha beta 0 z).2⟩

/-! ## 4. Puentes de Pell-3 -/

/-- **Puente `a`-diferencia**: `a_{n+1} - a_n = b_{n+1} + b_n`. -/
theorem puente_a_diferencia (n : Nat) :
    (parMu (n + 1)).1 - (parMu n).1 =
      (parMu (n + 1)).2 + (parMu n).2 := by
  rw [parMu_succ]; omega

/-- **Puente `a`-suma**: `a_{n+1} + a_n = 3 (b_{n+1} - b_n)`. -/
theorem puente_a_suma (n : Nat) :
    (parMu (n + 1)).1 + (parMu n).1 =
      3 * ((parMu (n + 1)).2 - (parMu n).2) := by
  rw [parMu_succ]; omega

/-- **Identidad de producto**: `a_n a_{n+1} - 3 b_n b_{n+1} = 2`. -/
theorem identidad_producto_pell3 (n : Nat) :
    (parMu n).1 * (parMu (n + 1)).1 -
      3 * ((parMu n).2 * (parMu (n + 1)).2) = 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
      show (parMu (n + 1)).1 * (parMu (n + 2)).1 -
        3 * ((parMu (n + 1)).2 * (parMu (n + 2)).2) = 2
      rw [show n + 2 = (n + 1) + 1 by omega, parMu_succ (n + 1), parMu_succ n]
      rw [parMu_succ n] at ih
      grind

/-- **Determinante de Pell-3**: `a_n b_{n+1} - a_{n+1} b_n = 1`. -/
theorem determinante_pell3 (n : Nat) :
    (parMu n).1 * (parMu (n + 1)).2 -
      (parMu (n + 1)).1 * (parMu n).2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
      show (parMu (n + 1)).1 * (parMu (n + 2)).2 -
        (parMu (n + 2)).1 * (parMu (n + 1)).2 = 1
      rw [show n + 2 = (n + 1) + 1 by omega, parMu_succ (n + 1), parMu_succ n]
      rw [parMu_succ n] at ih
      grind

/-- **Indice impar doble**: `a_{2n+1} = 2 a_n a_{n+1} - 2`. -/
theorem a_indice_impar_doble (n : Nat) :
    (parMu (2 * n + 1)).1 = 2 * (parMu n).1 * (parMu (n + 1)).1 - 2 := by
  have h := (pell_adicion n (n + 1)).1
  rw [show n + (n + 1) = 2 * n + 1 by omega] at h
  rw [h]
  have hp := identidad_producto_pell3 n
  grind

/-- **Indice impar de `b` por la izquierda**:
`b_{2n+1} = 2 a_{n+1} b_n + 1`. -/
theorem b_indice_impar_izquierda (n : Nat) :
    (parMu (2 * n + 1)).2 = 2 * (parMu (n + 1)).1 * (parMu n).2 + 1 := by
  have h := (pell_adicion n (n + 1)).2
  rw [show n + (n + 1) = 2 * n + 1 by omega] at h
  rw [h]
  have hd := determinante_pell3 n
  grind

/-- **Indice impar de `b` por la derecha**:
`b_{2n+1} = 2 a_n b_{n+1} - 1`. -/
theorem b_indice_impar_derecha (n : Nat) :
    (parMu (2 * n + 1)).2 = 2 * (parMu n).1 * (parMu (n + 1)).2 - 1 := by
  have h := (pell_adicion n (n + 1)).2
  rw [show n + (n + 1) = 2 * n + 1 by omega] at h
  rw [h]
  have hd := determinante_pell3 n
  grind

/-- **`a` en indice par es impar**. -/
theorem a_par_es_impar (n : Nat) :
    ∃ k : Int, (parMu (2 * n)).1 = 2 * k + 1 := by
  rw [(pell_duplicacion n).1]
  exact ⟨(parMu n).1 * (parMu n).1 - 1, by grind⟩

/-- **`a` en indice impar es par**. -/
theorem a_impar_es_par (n : Nat) :
    ∃ k : Int, (parMu (2 * n + 1)).1 = 2 * k := by
  rw [a_indice_impar_doble]
  exact ⟨(parMu n).1 * (parMu (n + 1)).1 - 1, by grind⟩

/-- **`b` en indice par es par**. -/
theorem b_par_es_par (n : Nat) :
    ∃ k : Int, (parMu (2 * n)).2 = 2 * k := by
  rw [(pell_duplicacion n).2.2]
  exact ⟨(parMu n).1 * (parMu n).2, by grind⟩

/-- **`b` en indice impar es impar**. -/
theorem b_impar_es_impar (n : Nat) :
    ∃ k : Int, (parMu (2 * n + 1)).2 = 2 * k + 1 := by
  rw [b_indice_impar_izquierda]
  exact ⟨(parMu (n + 1)).1 * (parMu n).2, by grind⟩

/-! ## 5. Congruencias modulo 2 y 3 -/

/-- **`3` nunca divide a `a_n`**, gracias a `a_n^2 - 3 b_n^2 = 1`. -/
theorem tres_no_dvd_a (n : Nat) : ¬ (3 : Int) ∣ (parMu n).1 := by
  intro h
  have hp := pell3_invariante_inflacion n
  obtain ⟨c, hc⟩ := h
  have h3 : (3 : Int) ∣ (1 : Int) := by
    refine ⟨3 * (c * c) - (parMu n).2 * (parMu n).2, ?_⟩
    rw [← hp, hc]
    grind
  obtain ⟨d, hd⟩ := h3
  omega

/-- **`b_{3n}` es divisible por `3`**. -/
theorem b_multiplo_de_tres (n : Nat) :
    ∃ k : Int, (parMu (3 * n)).2 = 3 * k := by
  induction n with
  | zero => exact ⟨0, by decide⟩
  | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      have h := (pell_adicion 3 (3 * n)).2
      have ha3 : (parMu 3).1 = 26 := by decide
      have hb3 : (parMu 3).2 = 15 := by decide
      rw [ha3, hb3] at h
      rw [show 3 + 3 * n = 3 * (n + 1) by omega] at h
      rw [h]
      refine ⟨26 * k + 5 * (parMu (3 * n)).1, ?_⟩
      rw [hk]
      grind

/-- **`3` no divide a `b_{3n+1}`**. -/
theorem b_no_multiplo_tres_uno (n : Nat) :
    ¬ (3 : Int) ∣ (parMu (3 * n + 1)).2 := by
  intro h
  obtain ⟨k, hk⟩ := b_multiplo_de_tres n
  obtain ⟨c, hc⟩ := h
  have h1 := (pell_adicion (3 * n) 1).2
  have ha1 : (parMu 1).1 = 2 := by decide
  have hb1 : (parMu 1).2 = 1 := by decide
  rw [ha1, hb1] at h1
  have ha : (3 : Int) ∣ (parMu (3 * n)).1 := by
    refine ⟨c - 2 * k, ?_⟩
    omega
  exact tres_no_dvd_a (3 * n) ha

/-- **`3` no divide a `b_{3n+2}`**. -/
theorem b_no_multiplo_tres_dos (n : Nat) :
    ¬ (3 : Int) ∣ (parMu (3 * n + 2)).2 := by
  intro h
  obtain ⟨k, hk⟩ := b_multiplo_de_tres n
  obtain ⟨c, hc⟩ := h
  have h2 := (pell_adicion (3 * n) 2).2
  have ha2 : (parMu 2).1 = 7 := by decide
  have hb2 : (parMu 2).2 = 4 := by decide
  rw [ha2, hb2] at h2
  have ha : (3 : Int) ∣ (parMu (3 * n)).1 := by
    refine ⟨c - 7 * k - (parMu (3 * n)).1, ?_⟩
    omega
  exact tres_no_dvd_a (3 * n) ha

/-- **Sistema de paridad**: `b_n ≡ n (mod 2)` y `a_n ≡ n + 1 (mod 2)`. -/
theorem paridad_sistema (n : Nat) :
    (2 : Int) ∣ (parMu n).2 - (n : Int) ∧
    (2 : Int) ∣ (parMu n).1 - ((n : Int) + 1) := by
  induction n with
  | zero => constructor <;> decide
  | succ n ih =>
      obtain ⟨hb, ha⟩ := ih
      obtain ⟨k, hk⟩ := hb
      obtain ⟨l, hl⟩ := ha
      constructor
      · rw [parMu_succ]
        refine ⟨(parMu n).2 + l, ?_⟩
        push_cast
        omega
      · rw [parMu_succ]
        refine ⟨(parMu n).1 + (parMu n).2 - 1 + k, ?_⟩
        push_cast
        omega

/-- **`b_n` es par sii `n` es par**. -/
theorem dos_dvd_b_iff (n : Nat) :
    (2 : Int) ∣ (parMu n).2 ↔ (2 : Int) ∣ (n : Int) := by
  obtain ⟨hb, _⟩ := paridad_sistema n
  obtain ⟨k, hk⟩ := hb
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c - k, by omega⟩
  · rintro ⟨c, hc⟩
    exact ⟨c + k, by omega⟩

/-- **`b_n` es divisible por `3` sii `n` lo es**. -/
theorem tres_dvd_b_iff (n : Nat) :
    (3 : Int) ∣ (parMu n).2 ↔ (3 : Int) ∣ (n : Int) := by
  constructor
  · intro hb
    have hn : n = 3 * (n / 3) + n % 3 := by
      have h := Nat.div_add_mod n 3
      omega
    have hbr : (3 : Int) ∣ (parMu (3 * (n / 3) + n % 3)).2 := by
      rw [← hn]
      exact hb
    have hrlt : n % 3 < 3 := Nat.mod_lt n (by decide)
    have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [h0] at hn
      refine ⟨((n / 3 : Nat) : Int), ?_⟩
      rw [hn]
      push_cast
      omega
    · exfalso
      rw [h1] at hbr
      exact b_no_multiplo_tres_uno (n / 3) (by simpa using hbr)
    · exfalso
      rw [h2] at hbr
      exact b_no_multiplo_tres_dos (n / 3) (by simpa using hbr)
  · intro hn
    obtain ⟨c, hc⟩ := hn
    have hc0 : 0 ≤ c := by
      have h0 : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
      omega
    have hn3 : n = 3 * c.toNat := by
      have h2 : (n : Int) = 3 * ((c.toNat : Nat) : Int) := by
        rw [hc, Int.toNat_of_nonneg hc0]
      omega
    rw [hn3]
    exact b_multiplo_de_tres c.toNat

/-! ## 6. Sello conjunto -/

/-- **Cierre H48**: polarizacion bilateral de las formas de Gram bajo
`M_Spec^{±n}`, recurrencia de generacion con coeficiente `14` y polinomio
caracteristico `(t^2 - 3)^2`, escision del cono por retraccion y seccion con
naturalidad bajo `Phi`, puentes de Pell-3 y congruencias modulo `2` y `3`. -/
theorem cierre_h48 (C D : Complejo3Int) (f : AplicacionCadena3 C D) (n : Nat) :
    (∀ t : Int, caracteristicoJ t = (t * t - 3) * (t * t - 3)) ∧
    gramM4 GH (potenciaM4 specM n) =
      sumaM4 (escalaM4 ((parMu (2 * n)).1) GH)
             (escalaM4 (3 * (parMu (2 * n)).2) GK) ∧
    gramM4 GK (potenciaM4 specM n) =
      sumaM4 (escalaM4 ((parMu (2 * n)).2) GH)
             (escalaM4 ((parMu (2 * n)).1) GK) ∧
    sumaM4 (gramM4 GH (potenciaM4 specM n))
           (gramM4 GH (potenciaM4 inversaSpec n)) =
      escalaM4 (2 * (parMu (2 * n)).1) GH ∧
    sumaM4 (gramM4 GH (potenciaM4 specM n))
           (escalaM4 (-1) (gramM4 GH (potenciaM4 inversaSpec n))) =
      escalaM4 (6 * (parMu (2 * n)).2) GK ∧
    sumaM4 (gramM4 GK (potenciaM4 specM n))
           (escalaM4 (-1) (gramM4 GK (potenciaM4 inversaSpec n))) =
      escalaM4 (2 * (parMu (2 * n)).2) GH ∧
    (parMu (2 * (n + 2))).1 =
      14 * (parMu (2 * (n + 1))).1 - (parMu (2 * n)).1 ∧
    potenciaM4 specM (2 * (n + 2)) =
      sumaM4 (escalaM4 14 (potenciaM4 specM (2 * (n + 1))))
             (escalaM4 (-1) (potenciaM4 specM (2 * n))) ∧
    (∀ y : Int, conoD1 C D f (seccionD1 y) = D.d1 y) ∧
    (∀ z : Int, proyeccionD1 (conoD2 C D f (seccionD2 z)) = D.d2 z) ∧
    (∀ p : Int × Int, p = (proyeccionD1 p, conector1 p)) ∧
    (∀ p : Int × Int,
      proyeccionD1 (Phi true false p) = signo true * proyeccionD1 p) ∧
    (∀ y : Int, Phi true false (seccionD1 y) = seccionD1 (signo true * y)) ∧
    (parMu (n + 1)).1 - (parMu n).1 =
      (parMu (n + 1)).2 + (parMu n).2 ∧
    (parMu (n + 1)).1 + (parMu n).1 =
      3 * ((parMu (n + 1)).2 - (parMu n).2) ∧
    (parMu (2 * n + 1)).1 = 2 * (parMu n).1 * (parMu (n + 1)).1 - 2 ∧
    (parMu (2 * n + 1)).2 = 2 * (parMu (n + 1)).1 * (parMu n).2 + 1 ∧
    (parMu n).1 * (parMu (n + 1)).2 -
      (parMu (n + 1)).1 * (parMu n).2 = 1 ∧
    (∃ k : Int, (parMu (2 * n)).1 = 2 * k + 1) ∧
    (∃ k : Int, (parMu (2 * n + 1)).2 = 2 * k + 1) ∧
    (¬ (3 : Int) ∣ (parMu n).1) ∧
    ((2 : Int) ∣ (parMu n).2 ↔ (2 : Int) ∣ (n : Int)) ∧
    ((3 : Int) ∣ (parMu n).2 ↔ (3 : Int) ∣ (n : Int)) :=
  ⟨caracteristicoJ_polinomio,
   gramM4_potencia_GH n,
   gramM4_potencia_GK n,
   suma_gram_GH_bilateral n,
   diferencia_gram_GH_bilateral n,
   diferencia_gram_GK_bilateral n,
   recurrencia_generacional_a n,
   potencia_par_recurrencia_catorce n,
   seccion_diferencial_uno C D f,
   seccion_diferencial_dos C D f,
   escision_componentes_uno,
   fun p => (phi_proyeccion true false p).1,
   fun y => (phi_inclusion true false y 0).1,
   puente_a_diferencia n,
   puente_a_suma n,
   a_indice_impar_doble n,
   b_indice_impar_izquierda n,
   determinante_pell3 n,
   a_par_es_impar n,
   b_impar_es_impar n,
   tres_no_dvd_a n,
   dos_dvd_b_iff n,
   tres_dvd_b_iff n⟩

/-! ## 7. Certificado de axiomas -/

#print axioms gramM4_combinacionJ_GH
#print axioms gramM4_combinacionJ_GK
#print axioms gramM4_potencia_GH
#print axioms gramM4_potencia_inversa_GH
#print axioms gramM4_potencia_GK
#print axioms gramM4_potencia_inversa_GK
#print axioms suma_gram_GH_bilateral
#print axioms diferencia_gram_GH_bilateral
#print axioms suma_gram_GK_bilateral
#print axioms diferencia_gram_GK_bilateral
#print axioms caracteristicoJ_polinomio
#print axioms caracteristicoJ_expandido
#print axioms recurrencia_generacional_a
#print axioms recurrencia_generacional_b
#print axioms potencia_par_recurrencia_catorce
#print axioms retraccion_seccion_uno
#print axioms retraccion_seccion_dos
#print axioms escision_componentes_uno
#print axioms escision_componentes_dos
#print axioms seccion_diferencial_uno
#print axioms seccion_diferencial_dos
#print axioms escision_cono
#print axioms phi_proyeccion
#print axioms naturalidad_escision
#print axioms puente_a_diferencia
#print axioms puente_a_suma
#print axioms identidad_producto_pell3
#print axioms determinante_pell3
#print axioms a_indice_impar_doble
#print axioms b_indice_impar_izquierda
#print axioms b_indice_impar_derecha
#print axioms a_par_es_impar
#print axioms a_impar_es_par
#print axioms b_par_es_par
#print axioms b_impar_es_impar
#print axioms tres_no_dvd_a
#print axioms b_multiplo_de_tres
#print axioms b_no_multiplo_tres_uno
#print axioms b_no_multiplo_tres_dos
#print axioms paridad_sistema
#print axioms dos_dvd_b_iff
#print axioms tres_dvd_b_iff
#print axioms cierre_h48

end SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48
