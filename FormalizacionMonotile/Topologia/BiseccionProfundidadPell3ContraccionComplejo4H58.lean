import FormalizacionMonotile.Topologia.AutodualidadVentanaPell3DescensoConoH57

/-!
# BiseccionProfundidadPell3ContraccionComplejo4H58

H57 demostro que la orbita de `mu = 2 + sqrt 3` sobre un funcional del cono
`H^2 - 3 K^2 > 0` lee sus dos coordenadas y entra en el cuadrante positivo.
Este modulo cierra dos deudas que quedaban abiertas:

* **La biseccion exacta de `K`.**  Mientras el descenso es negativo, cada paso
  de `mu` no solo conserva la norma de Pell-3 y hace descender `K`: **lo corta
  al menos por la mitad**.  Con `K' = H + 2K < 0` se prueba

    `2 (-K') <= (-K) - 1`,

  que es la misma desigualdad de biseccion que gobierna la busqueda binaria
  entera.  La prueba es puramente diofantica: de `H^2 - 3 K^2 > 0` y
  `2 H <= 3 (-K)` se deduce `4 H^2 <= 9 K^2 < 4 H^2`, contradiccion.

* **La cota exponencial de la profundidad.**  Encadenando la biseccion,
  `2^d > -K` obliga a que en a lo sumo `d + 1` pasos de `mu` la segunda
  coordenada ya sea positiva:

    `exists k <= d + 1, (muIter k (H, K)).2 > 0`.

  El caso frontera `H + 2K = 0` no necesita biseccion: alli
  `H = 2 (-K)` y **dos** pasos dan `K_2 = -K > 0`; queda caracterizado como
  la orbita `(2(-K), -K)`.

* **La contraccion explicita del complejo de cuatro terminos.**  El complejo
  de H55 tiene `d1 = d2 = d3 = D(u,v)` y `D^2 = 0`.  El endomorfismo
  `S = [[0, -I], [I, 0]]` en `M_2(Z[J_Spec])` satisface

    `D S + S D = (u^2 + 3 v^2) I_8`,

  de modo que `S_0 = S_1 = S_2 = S` contrae la cadena entera con el mismo
  escalar `c = u^2 + 3 v^2 > 0` para `(u, v) != (0, 0)`.  Ademas `S` conmuta
  con `diag(g, g)` para toda simetria `g` de `D12` y con
  `diag(+- M_Spec^{+-n}, +- M_Spec^{+-n})`, asi que la contraccion es
  equivariante y no rompe ninguna simetria del complejo.

Sin `sorry`, sin `admit`, sin `native_decide` y sin axiomas propios.
-/

set_option maxHeartbeats 1000000

namespace BiseccionProfundidadPell3ContraccionComplejo4H58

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
open DeterminanteBloquesRango8Complejo4TerminosSeparacionH55
open VentanaPell3ClasificacionOrbitaUnidadH56
open AutodualidadVentanaPell3DescensoConoH57

/-! ## 1. Biseccion exacta del descenso -/

/-- **Corte de la coordenada nueva.**  Si el funcional esta en el cono, `H > 0`
y el paso sigue siendo negativo, la primera coordenada del paso cumple
`1 <= 2 H + 3 K`.  Es la forma entera de `2 (-K') <= -K`. -/
theorem muH_pos_paso_negativo (H K : Int)
    (hN : 0 < H * H - 3 * (K * K)) (hH : 0 < H) (hK : K < 0)
    (_hK' : H + 2 * K < 0) : 1 ≤ 2 * H + 3 * K := by
  have hm : 0 < -K := by omega
  have hkk : K * K = (-K) * (-K) := by grind
  have hsq : 3 * ((-K) * (-K)) < H * H := by omega
  by_cases hge : 1 ≤ 2 * H + 3 * K
  · exact hge
  · exfalso
    have hle : 2 * H ≤ 3 * (-K) := by omega
    have h0 : 0 ≤ 2 * H := by omega
    have hsqle : (2 * H) * (2 * H) ≤ (3 * (-K)) * (3 * (-K)) :=
      Int.mul_self_le_mul_self h0 hle
    have e1 : (2 * H) * (2 * H) = 4 * (H * H) := by grind
    have e2 : (3 * (-K)) * (3 * (-K)) = 9 * ((-K) * (-K)) := by grind
    rw [e1, e2] at hsqle
    have hmm : 1 ≤ (-K) * (-K) := Int.mul_self_le_mul_self (by omega) hm
    omega

/-- **Biseccion exacta del descenso.**  Mientras `K' = H + 2K` sigue negativo,
su valor absoluto se reduce al menos a la mitad, con el redondeo entero
`2 (-K') <= (-K) - 1`. -/
theorem biseccion_paso_negativo (H K : Int)
    (hN : 0 < H * H - 3 * (K * K)) (hH : 0 < H) (hK : K < 0)
    (hK' : H + 2 * K < 0) :
    2 * (-(H + 2 * K)) ≤ (-K) - 1 := by
  have h := muH_pos_paso_negativo H K hN hH hK hK'
  omega

/-- **Caracterizacion del cero de la orbita.**  Si el paso se anula,
`H = 2 (-K)`, y dos pasos de `mu` dan exactamente `(2(-K), -K)`, ya en el
cuadrante positivo. -/
theorem caracterizacion_cero_orbita (H K : Int)
    (_hN : 0 < H * H - 3 * (K * K)) (hH : 0 < H) (hcero : H + 2 * K = 0) :
    H = 2 * (-K) ∧ muIter 2 (H, K) = (2 * (-K), -K) ∧
      0 < (muIter 2 (H, K)).2 := by
  have hK : K < 0 := by omega
  have hH2 : H = 2 * (-K) := by omega
  have hpos : 0 < -K := by omega
  refine ⟨hH2, ?_, ?_⟩
  · simp only [muIter, muH, muK, Prod.mk.injEq]
    constructor <;> omega
  · simp only [muIter, muH, muK]
    omega

/-! ## 2. Cota exponencial de la profundidad -/

/-- **Cota en el nivel de las evaluaciones.**  Si `2^d > -K`, entonces alguna
evaluacion de indice `k <= d + 1` es positiva.  La induccion consume un
factor `2` por paso negativo y trata los casos `K' = 0` y `K' > 0` aparte. -/
theorem cota_profundidad_eval (d : Nat) :
    ∀ H K : Int, 0 < H → 0 < H * H - 3 * (K * K) → K < 0 →
      (2 : Int) ^ d > -K →
      ∃ k : Nat, k ≤ d + 1 ∧ 0 < eval H K k := by
  induction d with
  | zero =>
      intro H K hH hN hK hd
      exfalso
      simp only [Int.pow_zero] at hd
      omega
  | succ d ih =>
      intro H K hH hN hK hd
      have hd' : (2 : Int) ^ d.succ > -K := by
        simpa [Nat.succ_eq_add_one] using hd
      rw [Int.pow_succ] at hd'
      by_cases hneg : H + 2 * K < 0
      · have hH' : 0 < muH H K := by
          have hge := muH_pos_paso_negativo H K hN hH hK hneg
          simp only [muH]
          omega
        have hN' : 0 < muH H K * muH H K - 3 * (muK H K * muK H K) := by
          have h := norma_mu H K
          simp only [normaPar] at h
          rw [h]
          exact hN
        have hK' : muK H K < 0 := by simpa [muK] using hneg
        have hd'' : (2 : Int) ^ d > -(muK H K) := by
          have hb := biseccion_paso_negativo H K hN hH hK hneg
          simp only [muK] at hb ⊢
          omega
        obtain ⟨k, hk, hev⟩ := ih (muH H K) (muK H K) hH' hN' hK' hd''
        refine ⟨k + 1, by omega, ?_⟩
        rw [← eval_desplazamiento H K k]
        exact hev
      · have hge : 0 ≤ H + 2 * K := by omega
        by_cases hpos : 0 < H + 2 * K
        · refine ⟨1, by omega, ?_⟩
          have h1 : eval H K 1 = H + 2 * K := by
            simp only [eval, parMu_uno]
            omega
          rw [h1]
          exact hpos
        · have hzero : H + 2 * K = 0 := by omega
          refine ⟨2, by omega, ?_⟩
          have h2 : eval H K 2 = -K := by
            simp only [eval, parMu_dos]
            omega
          rw [h2]
          omega

/-- **Cota exponencial de la profundidad.**  Bajo `2^d > -K` la orbita alcanza
`K > 0` en a lo sumo `d + 1` pasos. -/
theorem cota_exponencial_profundidad (H K : Int) (d : Nat)
    (hN : 0 < H * H - 3 * (K * K)) (hH : 0 < H) (hK : K < 0)
    (hd : (2 : Int) ^ d > -K) :
    ∃ k : Nat, k ≤ d + 1 ∧ 0 < (muIter k (H, K)).2 := by
  obtain ⟨k, hk, hev⟩ := cota_profundidad_eval d H K hH hN hK hd
  exact ⟨k, hk, (signo_orbita H K k).mp hev⟩

/-! ## 3. Contraccion explicita de la cadena -/

/-- La identidad escalar como combinacion: `k I = combinacionJ k 0`. -/
theorem escalaM4_id_J (k : Int) : escalaM4 k idM4 = combinacionJ k 0 := by
  rw [← combinacionJ_uno, combinacionJ_escala]
  apply combinacionJ_ext <;> omega

/-- La contraccion `S = [[0, -I], [I, 0]]` en `M_2(Z[J_Spec])`. -/
def SContraccion : M8 :=
  { A := combinacionJ 0 0, B := combinacionJ (-1) 0,
    C := combinacionJ 1 0, E := combinacionJ 0 0 }

/-- Primer eslabon `S_0` de la contraccion. -/
def S0 : M8 := SContraccion
/-- Segundo eslabon `S_1` de la contraccion. -/
def S1 : M8 := SContraccion
/-- Tercer eslabon `S_2` de la contraccion. -/
def S2 : M8 := SContraccion

/-- **Identidad de contraccion.**  `D S + S D = (u^2 + 3 v^2) I_8`. -/
theorem contraccion_D_S_suma (u v : Int) :
    sumaM8 (mulM8 (familiaNilpotente u v) SContraccion)
        (mulM8 SContraccion (familiaNilpotente u v)) =
      escalaM8 (u * u + 3 * (v * v)) idM8 := by
  simp only [familiaNilpotente, SContraccion, mulM8, sumaM8, escalaM8, idM8,
    escalaM4_id_J, combinacionJ_mul, combinacionJ_suma, combinacionJ_escala,
    ← combinacionJ_cero]
  apply M8.ext <;> (dsimp only <;> apply combinacionJ_ext <;> grind)

/-- **Primer eslabon de la cadena.**  `D_2 S_1 + S_0 D_1 = c I_8`. -/
theorem contraccion_identidad_1 (u v : Int) :
    sumaM8 (mulM8 (complejo4Nilpotente u v).d2 S1)
        (mulM8 S0 (complejo4Nilpotente u v).d1) =
      escalaM8 (u * u + 3 * (v * v)) idM8 := by
  simp only [complejo4Nilpotente, S0, S1]
  exact contraccion_D_S_suma u v

/-- **Segundo eslabon de la cadena.**  `D_3 S_2 + S_1 D_2 = c I_8`. -/
theorem contraccion_identidad_2 (u v : Int) :
    sumaM8 (mulM8 (complejo4Nilpotente u v).d3 S2)
        (mulM8 S1 (complejo4Nilpotente u v).d2) =
      escalaM8 (u * u + 3 * (v * v)) idM8 := by
  simp only [complejo4Nilpotente, S1, S2]
  exact contraccion_D_S_suma u v

/-- **Equivariancia bajo `diag`.**  `S` conmuta con `diag(g, g)` para cualquier
`g` en `M_4`: el bloque `[[0, -I], [I, 0]]` no distingue las dos copias. -/
theorem contraccion_conmuta_diag (g : M4) :
    mulM8 (diagM8 g) SContraccion = mulM8 SContraccion (diagM8 g) := by
  simp only [diagM8, SContraccion, mulM8, combinacionJ_cero,
    ← escalaM4_id_J (-1), ← escalaM4_id_J 1,
    mulM4_cero_der, mulM4_cero_izq, mulM4_escala_izq, mulM4_escala_der,
    mulM4_id_izq, mulM4_id_der, sumaM4_cero_der, sumaM4_cero_izq]
  apply M8.ext <;> rfl

/-- **Equivariancia bajo `D12`.**  La contraccion conmuta con las `24`
simetrias diagonales del grupo dihedral. -/
theorem contraccion_conmuta_d12 (g : M4) (_hg : g ∈ d12M) :
    mulM8 (diagM8 g) SContraccion = mulM8 SContraccion (diagM8 g) :=
  contraccion_conmuta_diag g

/-- **Equivariancia bajo el espectro.**  La contraccion conmuta con
`diag(+- M_Spec^{+-n}, +- M_Spec^{+-n})`. -/
theorem contraccion_conmuta_potencias (n : Nat) :
    (mulM8 (diagM8 (potenciaM4 specM n)) SContraccion =
        mulM8 SContraccion (diagM8 (potenciaM4 specM n))) ∧
    (mulM8 (diagM8 (escalaM4 (-1) (potenciaM4 specM n))) SContraccion =
        mulM8 SContraccion
          (diagM8 (escalaM4 (-1) (potenciaM4 specM n)))) ∧
    (mulM8 (diagM8 (potenciaM4 inversaSpec n)) SContraccion =
        mulM8 SContraccion (diagM8 (potenciaM4 inversaSpec n))) ∧
    (mulM8 (diagM8 (escalaM4 (-1) (potenciaM4 inversaSpec n))) SContraccion =
        mulM8 SContraccion
          (diagM8 (escalaM4 (-1) (potenciaM4 inversaSpec n)))) :=
  ⟨contraccion_conmuta_diag _, contraccion_conmuta_diag _,
   contraccion_conmuta_diag _, contraccion_conmuta_diag _⟩

/-- **Los tres eslabones conmutan con `D12`.** -/
theorem contraccion_eslabones_conmutan_d12 (g : M4) (hg : g ∈ d12M) :
    (mulM8 (diagM8 g) S0 = mulM8 S0 (diagM8 g)) ∧
    (mulM8 (diagM8 g) S1 = mulM8 S1 (diagM8 g)) ∧
    (mulM8 (diagM8 g) S2 = mulM8 S2 (diagM8 g)) :=
  ⟨contraccion_conmuta_d12 g hg, contraccion_conmuta_d12 g hg,
   contraccion_conmuta_d12 g hg⟩

/-- Un cuadrado entero nunca es negativo. -/
theorem cuadrado_no_neg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg h' h'
    have he : (-a) * (-a) = a * a := by grind
    rwa [he] at hmul

/-- Un cuadrado de un entero no nulo es estrictamente positivo. -/
theorem cuadrado_pos_de_ne (a : Int) (h : a ≠ 0) : 0 < a * a := by
  rcases Int.lt_or_gt_of_ne (show (0 : Int) ≠ a by omega) with hlt | hgt
  · exact Int.mul_pos hlt hlt
  · have h' : 0 < -a := by omega
    have hmul : 0 < (-a) * (-a) := Int.mul_pos h' h'
    have he : (-a) * (-a) = a * a := by grind
    rwa [he] at hmul

/-- **Positividad del escalar de contraccion.**  Para `(u, v) != (0, 0)` el
escalar `c = u^2 + 3 v^2` es estrictamente positivo, asi que la contraccion
es una homotopia genuina. -/
theorem contraccion_escalar_pos (u v : Int) (h : u ≠ 0 ∨ v ≠ 0) :
    0 < u * u + 3 * (v * v) := by
  have hu2 : 0 ≤ u * u := cuadrado_no_neg u
  have hv2 : 0 ≤ v * v := cuadrado_no_neg v
  rcases h with hu | hv
  · have hup : 0 < u * u := cuadrado_pos_de_ne u hu
    omega
  · have hvp : 0 < v * v := cuadrado_pos_de_ne v hv
    omega

/-- **Cierre de H58.**  Reune la biseccion, la cota de profundidad, los dos
eslabones de la contraccion y la positividad del escalar. -/
theorem cierre_h58 (H K : Int) (d : Nat) (u v : Int)
    (hN : 0 < H * H - 3 * (K * K)) (hH : 0 < H) (hK : K < 0)
    (huv : u ≠ 0 ∨ v ≠ 0) :
    (H + 2 * K < 0 → muK H K < 0 →
      2 * (-(muK H K)) ≤ (-K) - 1) ∧
      ((2 : Int) ^ d > -K →
        ∃ k : Nat, k ≤ d + 1 ∧ 0 < (muIter k (H, K)).2) ∧
      (sumaM8 (mulM8 (complejo4Nilpotente u v).d2 S1)
          (mulM8 S0 (complejo4Nilpotente u v).d1) =
        escalaM8 (u * u + 3 * (v * v)) idM8) ∧
      (sumaM8 (mulM8 (complejo4Nilpotente u v).d3 S2)
          (mulM8 S1 (complejo4Nilpotente u v).d2) =
        escalaM8 (u * u + 3 * (v * v)) idM8) ∧
      (0 < u * u + 3 * (v * v)) := by
  refine ⟨?_, ?_, contraccion_identidad_1 u v, contraccion_identidad_2 u v,
    contraccion_escalar_pos u v huv⟩
  · intro h1 h2
    have : muK H K = H + 2 * K := rfl
    rw [this] at h2
    exact biseccion_paso_negativo H K hN hH hK h1
  · intro hd
    exact cota_exponencial_profundidad H K d hN hH hK hd

/-! ## 4. Certificado de axiomas -/

#print axioms muH_pos_paso_negativo
#print axioms biseccion_paso_negativo
#print axioms caracterizacion_cero_orbita
#print axioms cota_profundidad_eval
#print axioms cota_exponencial_profundidad
#print axioms escalaM4_id_J
#print axioms contraccion_D_S_suma
#print axioms contraccion_identidad_1
#print axioms contraccion_identidad_2
#print axioms contraccion_conmuta_diag
#print axioms contraccion_conmuta_d12
#print axioms contraccion_conmuta_potencias
#print axioms contraccion_eslabones_conmutan_d12
#print axioms cuadrado_no_neg
#print axioms cuadrado_pos_de_ne
#print axioms contraccion_escalar_pos
#print axioms cierre_h58

end BiseccionProfundidadPell3ContraccionComplejo4H58
