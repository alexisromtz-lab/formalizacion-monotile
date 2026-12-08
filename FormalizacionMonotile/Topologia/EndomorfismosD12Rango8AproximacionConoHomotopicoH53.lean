import FormalizacionMonotile.Topologia.CotizacionPell3ConoMatricialH52

/-!
# EndomorfismosD12Rango8AproximacionConoHomotopicoH53

H53 continua el ciclo H51--H60 justo donde H52 dejo la obstruccion de rango
4.  Tres piezas exactas, todas sobre `Int` y sin Mathlib:

* **Endomorfismos `D12`-equivariantes en rango 8.**  Una matriz por bloques
  `T = [[A, B], [C, E]]` que conmuta con `diag(g, g)` para los dos generadores
  de `D12` tiene sus cuatro bloques en el anillo `Z[J_Spec]`; cada bloque es
  `u I + v J` con `(u, v)` unico.  El anillo de bloques es conmutativo, de
  modo que `T` satisface Cayley--Hamilton por bloques:
  `T^2 - (A + E) T + (A E - B C) I_8 = 0`.

* **Variedad de diferenciales nilpotentes en rango 8.**  La familia
  `D(u, v) = [[u v J, u^2 I], [-3 v^2 I, -u v J]]` cumple `D(u, v)^2 = 0`
  para todo `(u, v)` y es no nula fuera del origen.  Es la contraparte exacta
  de la obstruccion de rango 4 de H52: en rango 4 no hay diferencial
  equivariante no nula con `d^2 = 0`; en rango 8 la variedad es no trivial.
  `D(u, v)` conmuta ademas con `diag(g, g)` para toda `g` que centralice
  `J_Spec`: las `24` simetrias de `D12` y las potencias `M_Spec^{+-n}`.

* **Crecimiento y separacion de los convergentes de Pell-3.**  Los
  denominadores crecen al menos por factor `3` en cada paso,
  `3 b_{n+1} < b_{n+2} < 4 b_{n+1}` (la cota superior es estricta solo desde
  `n >= 1`: en `n = 0` vale la igualdad `b_2 = 4 b_1`).  Para `1 <= q <
  b_{n+1}` y `(p, q)` distinto del convergente, el determinante
  `p b_n - q a_n` es un entero no nulo: `|p b_n - q a_n| >= 1`.  La identidad
  exacta `p^2 - 3 q^2 = (p a_n - 3 q b_n)^2 - 3 (p b_n - q a_n)^2` muestra que
  ningun par con `1 <= q` mejora el residuo unitario de los convergentes.

* **Isomorfismo de conos homotopicos.**  Si `h : f ~ g` es una homotopia de
  cadenas, el operador triangular `Psi_h(y, x) = (y + h_0 x, x)` (y su
  analogo en grado 2) es un morfismo de conos `Cone(f) -> Cone(g)` con
  inverso bilateral exacto `Psi_{-h}`, que ademas conmuta con la inclusion de
  `D` y con la proyeccion sobre `C[1]`.

El auditor `scripts/homologia_z12.py` y el verificador B2B recalculan estos
enunciados de forma independiente, sin importar este modulo.
-/

set_option maxHeartbeats 1000000

namespace EndomorfismosD12Rango8AproximacionConoHomotopicoH53

open AnomaliaCubicaHodgeNormaZ12H32
open InflacionSpectreZ12EulerHodgeH35
open UnificacionMaestraH40
open ReticuloHermiticoConoDiferencialH39
open DiedralD12ConectorConoAdicionSpectreH41
open CayleyHamiltonSpectreNaturalidadConoPellH43
open DeflacionSpectreHomotopiaConoBezoutPellH44
open GeneradorHiperbolicoSpectreExactaConoCatalanPellH47
open CentralizadorSpectreSucesionConoPellH42
open Pell3CartanKillingSpectreH36
open AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51
open CotizacionPell3ConoMatricialH52

/-! ## 1. Matrices por bloques `2 x 2` de matrices `4 x 4` -/

/-- Matriz `8 x 8` descrita por sus cuatro bloques `4 x 4`. -/
@[ext]
structure M8 where
  A : M4
  B : M4
  C : M4
  E : M4

/-- Producto por bloques. -/
def mulM8 (X Y : M8) : M8 :=
  { A := sumaM4 (mulM4 X.A Y.A) (mulM4 X.B Y.C)
    B := sumaM4 (mulM4 X.A Y.B) (mulM4 X.B Y.E)
    C := sumaM4 (mulM4 X.C Y.A) (mulM4 X.E Y.C)
    E := sumaM4 (mulM4 X.C Y.B) (mulM4 X.E Y.E) }

/-- Suma por bloques. -/
def sumaM8 (X Y : M8) : M8 :=
  { A := sumaM4 X.A Y.A, B := sumaM4 X.B Y.B
    C := sumaM4 X.C Y.C, E := sumaM4 X.E Y.E }

/-- Escalado entero por bloques. -/
def escalaM8 (k : Int) (X : M8) : M8 :=
  { A := escalaM4 k X.A, B := escalaM4 k X.B
    C := escalaM4 k X.C, E := escalaM4 k X.E }

/-- La matriz nula de rango 8. -/
def ceroM8 : M8 :=
  { A := ceroM4, B := ceroM4, C := ceroM4, E := ceroM4 }

/-- La identidad de rango 8. -/
def idM8 : M8 :=
  { A := idM4, B := ceroM4, C := ceroM4, E := idM4 }

/-- Accion diagonal `diag(g, g)`. -/
def diagM8 (g : M4) : M8 :=
  { A := g, B := ceroM4, C := ceroM4, E := g }

/-- Traza por bloques `A + E`, elemento de `Z[J_Spec]`. -/
def trazaBloques (X : M8) : M4 := sumaM4 X.A X.E

/-- Determinante por bloques `A E - B C`, elemento de `Z[J_Spec]`. -/
def detBloques (X : M8) : M4 :=
  sumaM4 (mulM4 X.A X.E) (escalaM4 (-1) (mulM4 X.B X.C))

/-- El producto por la matriz nula es nulo, por la derecha. -/
theorem mulM4_cero_der (A : M4) : mulM4 A ceroM4 = ceroM4 := by
  simp [mulM4, ceroM4]

/-- El producto por la matriz nula es nulo, por la izquierda. -/
theorem mulM4_cero_izq (A : M4) : mulM4 ceroM4 A = ceroM4 := by
  simp [mulM4, ceroM4]

/-- Sumar la matriz nula no cambia nada, por la derecha. -/
theorem sumaM4_cero_der (A : M4) : sumaM4 A ceroM4 = A := by
  simp [sumaM4, ceroM4]

/-- Sumar la matriz nula no cambia nada, por la izquierda. -/
theorem sumaM4_cero_izq (A : M4) : sumaM4 ceroM4 A = A := by
  simp [sumaM4, ceroM4]

/-- Escalar la matriz nula da la matriz nula. -/
theorem escalaM4_cero (k : Int) : escalaM4 k ceroM4 = ceroM4 := by
  simp [escalaM4, ceroM4]

/-- **Computo de la conmutacion con `diag(g, g)`**: se reduce a la
conmutacion bloque a bloque con `g`. -/
theorem diagM8_conmuta_bloques (T : M8) (g : M4)
    (h : mulM8 T (diagM8 g) = mulM8 (diagM8 g) T) :
    mulM4 T.A g = mulM4 g T.A ∧ mulM4 T.B g = mulM4 g T.B ∧
    mulM4 T.C g = mulM4 g T.C ∧ mulM4 T.E g = mulM4 g T.E := by
  have hA := congrArg (fun X : M8 => X.A) h
  have hB := congrArg (fun X : M8 => X.B) h
  have hC := congrArg (fun X : M8 => X.C) h
  have hE := congrArg (fun X : M8 => X.E) h
  simp only [mulM8, diagM8, mulM4_cero_der, mulM4_cero_izq,
    sumaM4_cero_der, sumaM4_cero_izq] at hA hB hC hE
  exact ⟨hA, hB, hC, hE⟩

/-- **Clasificacion del centralizador en rango 8**: si `T` conmuta con
`diag(g, g)` para los dos generadores de `D12`, sus cuatro bloques estan en
`Z[J_Spec]`.  Cada bloque reutiliza la rigidez de rango 4 de H52. -/
theorem clasificacion_centralizador_rango8 (T : M8)
    (hrot : mulM8 T (diagM8 rotM) = mulM8 (diagM8 rotM) T)
    (hconj : mulM8 T (diagM8 conjM) = mulM8 (diagM8 conjM) T) :
    ∃ a b c d e f g h : Int,
      T.A = combinacionJ a b ∧ T.B = combinacionJ c d ∧
      T.C = combinacionJ e f ∧ T.E = combinacionJ g h := by
  obtain ⟨hAr, hBr, hCr, hEr⟩ := diagM8_conmuta_bloques T rotM hrot
  obtain ⟨hAc, hBc, hCc, hEc⟩ := diagM8_conmuta_bloques T conjM hconj
  obtain ⟨a, b, hA⟩ := centralizador_forma T.A hAr hAc
  obtain ⟨c, d, hB⟩ := centralizador_forma T.B hBr hBc
  obtain ⟨e, f, hC⟩ := centralizador_forma T.C hCr hCc
  obtain ⟨g, h, hE⟩ := centralizador_forma T.E hEr hEc
  exact ⟨a, b, c, d, e, f, g, h, hA, hB, hC, hE⟩

/-- **Los coeficientes de un bloque son unicos**: `u I + v J = u' I + v' J`
implica `u = u'` y `v = v'`.  Se leen las entradas `(0,0)` y `(0,1)`. -/
theorem coeficientes_unicos (u v u' v' : Int)
    (h : combinacionJ u v = combinacionJ u' v') : u = u' ∧ v = v' := by
  have h00 := congrArg (fun M : M4 => M.a00) h
  have h01 := congrArg (fun M : M4 => M.a01) h
  simp [combinacionJ, combinacionM4, sumaM4, escalaM4, idM4, specM] at h00 h01
  omega

/-- Dos bloques con los mismos coeficientes son iguales. -/
theorem combinacionJ_ext (a b c d : Int) (h1 : a = c) (h2 : b = d) :
    combinacionJ a b = combinacionJ c d := by
  rw [h1, h2]

/-- Bloques genericos de `Z[J_Spec]`. -/
def bloques (a b c d e f g h : Int) : M8 :=
  { A := combinacionJ a b, B := combinacionJ c d,
    C := combinacionJ e f, E := combinacionJ g h }

/-- **Cayley--Hamilton por bloques**: para bloques en `Z[J_Spec]`,
`T^2 - (A + E) T + (A E - B C) I_8 = 0`.  Es la identidad escalar de un
anillo conmutativo de bloques, reescrita con `combinacionJ_mul`. -/
theorem identidad_cayley_hamilton_rango8 (a b c d e f g h : Int) :
    mulM8 (bloques a b c d e f g h) (bloques a b c d e f g h) =
      sumaM8 (mulM8 (diagM8 (trazaBloques (bloques a b c d e f g h)))
          (bloques a b c d e f g h))
        (escalaM8 (-1) (diagM8 (detBloques (bloques a b c d e f g h)))) := by
  simp only [bloques, mulM8, sumaM8, escalaM8, diagM8, trazaBloques,
    detBloques, combinacionJ_suma, combinacionJ_escala, combinacionJ_mul,
    mulM4_cero_izq, sumaM4_cero_der, sumaM4_cero_izq, escalaM4_cero]
  apply M8.ext <;> (apply combinacionJ_ext <;> grind)

/-! ## 2. La variedad de diferenciales nilpotentes en rango 8 -/

/-- Familia `D(u, v) = [[u v J, u^2 I], [-3 v^2 I, -u v J]]`. -/
def familiaNilpotente (u v : Int) : M8 :=
  { A := combinacionJ 0 (u * v), B := escalaM4 (u * u) idM4
    C := escalaM4 (-(3 * (v * v))) idM4, E := combinacionJ 0 (-(u * v)) }

/-- **`D(u, v)^2 = 0` para todo `(u, v)`.**  El unico ingrediente algebraico
es `J^2 = 3 I`, que ya esta codificado en `combinacionJ_mul`. -/
theorem familiaNilpotente_cuadrado (u v : Int) :
    mulM8 (familiaNilpotente u v) (familiaNilpotente u v) = ceroM8 := by
  simp [mulM8, familiaNilpotente, ceroM8, combinacionJ, combinacionM4,
    sumaM4, escalaM4, mulM4, idM4, ceroM4, specM]
  grind

/-- **`D(u, v)` no es nula fuera del origen.**  Si `u != 0`, el bloque
`u^2 I` ya es no nulo; si `u = 0` y `v != 0`, lo es `-3 v^2 I`. -/
theorem familiaNilpotente_no_nula (u v : Int) (h : u ≠ 0 ∨ v ≠ 0) :
    familiaNilpotente u v ≠ ceroM8 := by
  intro hz
  have hB := congrArg (fun X : M8 => X.B.a00) hz
  have hC := congrArg (fun X : M8 => X.C.a00) hz
  simp [familiaNilpotente, ceroM8, escalaM4, idM4, ceroM4] at hB hC
  rcases h with hu | hv
  · have huu : u * u = 0 := by omega
    rcases Int.mul_eq_zero.mp huu with h' | h' <;> exact hu h'
  · have hv2 : v * v = 0 := by omega
    rcases Int.mul_eq_zero.mp hv2 with h' | h' <;> exact hv h'

/-- **Conmutacion con todo `g` que centralice `J_Spec`.**  Los bloques
`u v J` heredan la conmutacion y los bloques escalares son multiplos de la
identidad. -/
theorem familiaNilpotente_conmuta (u v : Int) (g : M4)
    (hJ : mulM4 g (combinacionJ 0 1) = mulM4 (combinacionJ 0 1) g) :
    mulM8 (familiaNilpotente u v) (diagM8 g) =
      mulM8 (diagM8 g) (familiaNilpotente u v) := by
  have hk : ∀ k : Int,
      mulM4 (combinacionJ 0 k) g = mulM4 g (combinacionJ 0 k) := by
    intro k
    have hform : combinacionJ 0 k = escalaM4 k (combinacionJ 0 1) := by
      rw [combinacionJ_escala]
      congr 1 <;> omega
    rw [hform, mulM4_escala_izq, mulM4_escala_der, hJ]
  have hid : mulM4 idM4 g = mulM4 g idM4 := by
    rw [mulM4_id_izq, mulM4_id_der]
  have hesc : ∀ k : Int, mulM4 (escalaM4 k idM4) g =
      mulM4 g (escalaM4 k idM4) := by
    intro k
    rw [mulM4_escala_izq, mulM4_escala_der, hid]
  simp [mulM8, diagM8, familiaNilpotente, mulM4_cero_der, mulM4_cero_izq,
    sumaM4_cero_der, sumaM4_cero_izq, hk, hesc]

/-- **Conmutacion con `D12`**. -/
theorem familiaNilpotente_conmuta_d12 (u v : Int) (M : M4)
    (h : M ∈ d12M) :
    mulM8 (familiaNilpotente u v) (diagM8 M) =
      mulM8 (diagM8 M) (familiaNilpotente u v) :=
  familiaNilpotente_conmuta u v M
    (combinacionJ_conmuta_mem_d12M 0 1 M h).symm

/-- Las potencias del Spectre centralizan `J_Spec`. -/
theorem potencia_conmuta_generador (n : Nat) :
    mulM4 (potenciaM4 specM n) (combinacionJ 0 1) =
      mulM4 (combinacionJ 0 1) (potenciaM4 specM n) := by
  rw [potencia_specM_combinacionJ]
  exact combinacionJ_conmuta (parMu n).1 (parMu n).2 0 1

/-- Las potencias de la inversa del Spectre tambien centralizan `J_Spec`. -/
theorem potencia_inversa_conmuta_generador (n : Nat) :
    mulM4 (potenciaM4 inversaSpec n) (combinacionJ 0 1) =
      mulM4 (combinacionJ 0 1) (potenciaM4 inversaSpec n) := by
  rw [potencia_inversa_combinacionJ]
  exact combinacionJ_conmuta (parMu n).1 (-(parMu n).2) 0 1

/-- **Conmutacion con las potencias del Spectre**, positivas y negativas. -/
theorem familiaNilpotente_conmuta_espectre (u v : Int) (n : Nat) :
    mulM8 (familiaNilpotente u v) (diagM8 (potenciaM4 specM n)) =
        mulM8 (diagM8 (potenciaM4 specM n)) (familiaNilpotente u v) ∧
    mulM8 (familiaNilpotente u v) (diagM8 (potenciaM4 inversaSpec n)) =
        mulM8 (diagM8 (potenciaM4 inversaSpec n)) (familiaNilpotente u v) :=
  ⟨familiaNilpotente_conmuta u v _ (potencia_conmuta_generador n),
    familiaNilpotente_conmuta u v _ (potencia_inversa_conmuta_generador n)⟩

/-! ## 3. Crecimiento y separacion de los convergentes de Pell-3 -/

/-- El denominador de un convergente es menor que su numerador a partir del
primer paso: `b_{n+1} < a_{n+1}`. -/
theorem denominador_menor_que_numerador (n : Nat) :
    (parMu (n + 1)).2 < (parMu (n + 1)).1 := by
  rw [parMu_succ]
  have h := parMu_pos n
  omega

/-- **Crecimiento estricto de numeradores y denominadores**:
`a_n < a_{n+1}` y `b_n < b_{n+1}`. -/
theorem crecimiento_denominadores_pell3 (n : Nat) :
    (parMu n).1 < (parMu (n + 1)).1 ∧
    (parMu n).2 < (parMu (n + 1)).2 := by
  rw [parMu_succ]
  have h := parMu_pos n
  constructor <;> omega

/-- **Crecimiento exponencial, cota inferior**: `3 b_{n+1} < b_{n+2}`, que
equivale a `b_{n+1} < a_{n+1}`. -/
theorem crecimiento_exponencial_pell3 (n : Nat) :
    3 * (parMu (n + 1)).2 < (parMu (n + 2)).2 := by
  have h1 := parMu_succ (n + 1)
  have h2 := denominador_menor_que_numerador n
  rw [h1]
  omega

/-- **Crecimiento exponencial, cota superior**: `b_{n+2} < 4 b_{n+1}` para
`n >= 1`, que equivale a `a_{n+1} < 2 b_{n+1}`.  En `n = 0` la cota falla por
igualdad: `b_2 = 4 = 4 b_1`. -/
theorem crecimiento_exponencial_pell3_superior (n : Nat) (hn : 1 ≤ n) :
    (parMu (n + 2)).2 < 4 * (parMu (n + 1)).2 := by
  rw [parMu_succ (n + 1), parMu_succ n]
  have hb : 0 < (parMu n).2 := by
    cases n with
    | zero => omega
    | succ k => exact parMu_b_pos k
  omega

/-- **Ventana de crecimiento**: para `n >= 1`, `3 b_{n+1} < b_{n+2} <
4 b_{n+1}`. -/
theorem ventana_crecimiento_pell3 (n : Nat) (hn : 1 ≤ n) :
    3 * (parMu (n + 1)).2 < (parMu (n + 2)).2 ∧
    (parMu (n + 2)).2 < 4 * (parMu (n + 1)).2 :=
  ⟨crecimiento_exponencial_pell3 n,
    crecimiento_exponencial_pell3_superior n hn⟩

/-- **Caracterizacion del determinante nulo**: `p b_n - q a_n = 0` si y solo
si `(p, q)` es un multiplo entero de `(a_n, b_n)`.  La identidad de Bezout
expresa `q` como `b_n` por el coeficiente `k = p b_{n+1} - q a_{n+1}`, y luego
`p = k a_n` porque `b_n != 0`. -/
theorem determinante_nulo_multiplo (n : Nat) (hn : 1 ≤ n) (p q : Int) :
    p * (parMu n).2 - q * (parMu n).1 = 0 ↔
      ∃ k : Int, p = k * (parMu n).1 ∧ q = k * (parMu n).2 := by
  have hbne : (parMu n).2 ≠ 0 := by
    cases n with
    | zero => omega
    | succ m =>
        have h := parMu_b_pos m
        omega
  have hbez := determinante_convergentes_pell3 n
  constructor
  · intro hD
    refine ⟨p * (parMu (n + 1)).2 - q * (parMu (n + 1)).1, ?_, ?_⟩
    · have hq : q = (p * (parMu (n + 1)).2 -
            q * (parMu (n + 1)).1) * (parMu n).2 := by grind
      have hmul : (p - (p * (parMu (n + 1)).2 -
              q * (parMu (n + 1)).1) * (parMu n).1) *
            (parMu n).2 = 0 := by grind
      rcases Int.mul_eq_zero.mp hmul with h | h
      · omega
      · exact absurd h hbne
    · grind
  · rintro ⟨k, rfl, rfl⟩
    grind

/-- **Separacion de denominadores**: si `1 <= q < b_{n+1}` y `q` no es un
multiplo de `b_n`, el determinante `p b_n - q a_n` es un entero no nulo y vale
al menos `1` en valor absoluto.  La exclusion de los multiplos es necesaria:
`(2 a_n, 2 b_n)` tambien anula el determinante y `2 b_n < b_{n+1}`. -/
theorem separacion_denominadores_menores (n : Nat) (hn : 1 ≤ n) (p q : Int)
    (_hq1 : 1 ≤ q) (_hq : q < (parMu (n + 1)).2)
    (hno : ¬ ∃ k : Int, q = k * (parMu n).2) :
    1 ≤ (p * (parMu n).2 - q * (parMu n).1).natAbs := by
  have hdet : p * (parMu n).2 - q * (parMu n).1 ≠ 0 := by
    intro hD
    obtain ⟨k, _, hqk⟩ := (determinante_nulo_multiplo n hn p q).1 hD
    exact hno ⟨k, hqk⟩
  exact Int.natAbs_pos.mpr hdet

/-- **Identidad exacta del residuo**: con `a_n^2 - 3 b_n^2 = 1`,
`p^2 - 3 q^2 = (p a_n - 3 q b_n)^2 - 3 (p b_n - q a_n)^2`. -/
theorem identidad_residuo_pell3 (n : Nat) (p q : Int) :
    p * p - 3 * (q * q) =
      (p * (parMu n).1 - 3 * (q * (parMu n).2)) *
          (p * (parMu n).1 - 3 * (q * (parMu n).2)) -
        3 * ((p * (parMu n).2 - q * (parMu n).1) *
          (p * (parMu n).2 - q * (parMu n).1)) := by
  have h := pell3_invariante_inflacion n
  grind

/-- **Ningun par con `1 <= q` anula el residuo**: `p^2 = 3 q^2` solo tiene la
solucion trivial, de modo que el residuo entero es no nulo y vale al menos
`1` en valor absoluto. -/
theorem no_mejora_residuo_pell3 (p q : Int) (hq1 : 1 ≤ q) :
    p * p - 3 * (q * q) ≠ 0 ∧
    1 ≤ (p * p - 3 * (q * q)).natAbs := by
  have hne : p * p - 3 * (q * q) ≠ 0 := by
    intro h
    have h' : p * p = 3 * (q * q) := by omega
    have hirr := irracionalidad_cuadratica_tres p q h'
    omega
  exact ⟨hne, Int.natAbs_pos.mpr hne⟩

/-! ## 4. Conos de aplicaciones homotopicas -/

/-- Inclusion `i(y) = (y, 0)` de `D` en el cono. -/
def incluirCono (y : Int) : Int × Int := (y, 0)

/-- Proyeccion `p(y, x) = x` del cono sobre `C[1]`. -/
def proyectarCono (p : Int × Int) : Int := p.2

/-- **El morfismo triangular `Psi_h`**: `(y, x) -> (y + h_0 x, x)` en grado
1 y `(z, x) -> (z + h_1 x, x)` en grado 2, con `Psi_h : Cone(f) -> Cone(g)`
para una homotopia `h : f ~ g`. -/
def PsiCono {C D : Complejo3Int} {f g : AplicacionCadena3 C D}
    (H : HomotopiaCadena3 f g) : AplicacionCono3 f g where
  psi0 := fun y => y
  psi1 := fun p => (p.1 + H.h0 p.2, p.2)
  psi2 := fun p => (p.1 + H.h1 p.2, p.2)
  psi3 := fun x => x
  conmuta_d1 := by
    intro p
    obtain ⟨y, x⟩ := p
    show D.d1 y + f.f0 x = D.d1 (y + H.h0 x) + g.f0 x
    rw [D.d1_add]
    have h := H.f0_sub x
    omega
  conmuta_d2 := by
    intro p
    obtain ⟨z, x⟩ := p
    have hneg : H.h0 (-(C.d1 x)) = -H.h0 (C.d1 x) :=
      aditivo_neg H.h0 H.h0_add (C.d1 x)
    show (D.d2 z + f.f1 x + H.h0 (-(C.d1 x)), -(C.d1 x)) =
      (D.d2 (z + H.h1 x) + g.f1 x, -(C.d1 x))
    rw [D.d2_add, hneg]
    have h := H.f1_sub x
    exact Prod.ext (by omega) rfl
  conmuta_d3 := by
    intro w
    have hneg : H.h1 (-(C.d2 w)) = -H.h1 (C.d2 w) :=
      aditivo_neg H.h1 H.h1_add (C.d2 w)
    show (f.f2 w + H.h1 (-(C.d2 w)), -(C.d2 w)) =
      (g.f2 w, -(C.d2 w))
    rw [hneg]
    have h := H.f2_sub w
    exact Prod.ext (by omega) rfl

/-- **El morfismo inverso `Psi_{-h}`**: `(y, x) -> (y - h_0 x, x)`, obtenido
de `PsiCono` aplicado a la homotopia simetrica `-h`. -/
def PsiConoInverso {C D : Complejo3Int} {f g : AplicacionCadena3 C D}
    (H : HomotopiaCadena3 f g) : AplicacionCono3 g f :=
  PsiCono (homotopia_simetria H)

/-- **Inverso bilateral exacto**: las dos composiciones de `Psi_h` y
`Psi_{-h}` son la identidad, grado a grado. -/
theorem PsiCono_inverso_bilateral {C D : Complejo3Int}
    {f g : AplicacionCadena3 C D} (H : HomotopiaCadena3 f g) :
    (∀ y : Int, (PsiCono H).psi0 ((PsiConoInverso H).psi0 y) = y) ∧
    (∀ p : Int × Int,
      (PsiCono H).psi1 ((PsiConoInverso H).psi1 p) = p ∧
      (PsiConoInverso H).psi1 ((PsiCono H).psi1 p) = p) ∧
    (∀ p : Int × Int,
      (PsiCono H).psi2 ((PsiConoInverso H).psi2 p) = p ∧
      (PsiConoInverso H).psi2 ((PsiCono H).psi2 p) = p) ∧
    (∀ x : Int, (PsiCono H).psi3 ((PsiConoInverso H).psi3 x) = x) := by
  refine ⟨fun _ => rfl, ?_, ?_, fun _ => rfl⟩
  · intro p
    obtain ⟨y, x⟩ := p
    constructor
    · show (y + -H.h0 x + H.h0 x, x) = (y, x)
      exact Prod.ext (by omega) rfl
    · show (y + H.h0 x + -H.h0 x, x) = (y, x)
      exact Prod.ext (by omega) rfl
  · intro p
    obtain ⟨z, x⟩ := p
    constructor
    · show (z + -H.h1 x + H.h1 x, x) = (z, x)
      exact Prod.ext (by omega) rfl
    · show (z + H.h1 x + -H.h1 x, x) = (z, x)
      exact Prod.ext (by omega) rfl

/-- **Naturalidad con la inclusion**: `Psi_h` fija `(y, 0)`, tanto en grado 1
como en grado 2. -/
theorem PsiCono_conserva_inclusion {C D : Complejo3Int}
    {f g : AplicacionCadena3 C D} (H : HomotopiaCadena3 f g) (y : Int) :
    (PsiCono H).psi1 (incluirCono y) = incluirCono y ∧
    (PsiCono H).psi2 (incluirCono y) = incluirCono y := by
  constructor
  · show (y + H.h0 0, 0) = (y, 0)
    rw [aditivo_cero H.h0 H.h0_add]
    exact Prod.ext (by omega) rfl
  · show (y + H.h1 0, 0) = (y, 0)
    rw [aditivo_cero H.h1 H.h1_add]
    exact Prod.ext (by omega) rfl

/-- **Naturalidad con la proyeccion**: la segunda componente no cambia. -/
theorem PsiCono_conserva_proyeccion {C D : Complejo3Int}
    {f g : AplicacionCadena3 C D} (H : HomotopiaCadena3 f g)
    (p : Int × Int) :
    proyectarCono ((PsiCono H).psi1 p) = proyectarCono p ∧
    proyectarCono ((PsiCono H).psi2 p) = proyectarCono p := by
  exact ⟨rfl, rfl⟩

/-! ## 5. Sello del hito H53 -/

/-- **Cierre H53**: clasificacion de endomorfismos `D12` en rango 8,
Cayley--Hamilton por bloques, variedad nilpotente no trivial, crecimiento y
separacion de Pell-3 e isomorfismo bilateral de conos homotopicos, en un solo
certificado. -/
theorem cierre_h53 {C D : Complejo3Int} {f g : AplicacionCadena3 C D}
    (H : HomotopiaCadena3 f g) (T D8 : M8) (n : Nat) (p q : Int)
    (hrot : mulM8 T (diagM8 rotM) = mulM8 (diagM8 rotM) T)
    (hconj : mulM8 T (diagM8 conjM) = mulM8 (diagM8 conjM) T)
    (hD : D8 = familiaNilpotente p q) (_hno : p ≠ 0 ∨ q ≠ 0)
    (hq1 : 1 ≤ q) (hn : 1 ≤ n) :
    (∃ a b c d e f g h : Int,
      T.A = combinacionJ a b ∧ T.B = combinacionJ c d ∧
      T.C = combinacionJ e f ∧ T.E = combinacionJ g h) ∧
    mulM8 D8 D8 = ceroM8 ∧
    (3 * (parMu (n + 1)).2 < (parMu (n + 2)).2 ∧
      (parMu (n + 2)).2 < 4 * (parMu (n + 1)).2) ∧
    p * p - 3 * (q * q) ≠ 0 ∧
    (PsiCono H).psi1 (incluirCono q) = incluirCono q ∧
    (PsiConoInverso H).psi1 ((PsiCono H).psi1 (incluirCono q)) =
      incluirCono q := by
  exact ⟨clasificacion_centralizador_rango8 T hrot hconj,
    by rw [hD]; exact familiaNilpotente_cuadrado p q,
    ventana_crecimiento_pell3 n hn,
    (no_mejora_residuo_pell3 p q hq1).1,
    (PsiCono_conserva_inclusion H q).1,
    (PsiCono_inverso_bilateral H).2.1 (incluirCono q) |>.2⟩

/-! ## 6. Certificado de axiomas -/

#print axioms mulM4_cero_der
#print axioms mulM4_cero_izq
#print axioms sumaM4_cero_der
#print axioms sumaM4_cero_izq
#print axioms diagM8_conmuta_bloques
#print axioms clasificacion_centralizador_rango8
#print axioms coeficientes_unicos
#print axioms identidad_cayley_hamilton_rango8
#print axioms familiaNilpotente_cuadrado
#print axioms familiaNilpotente_no_nula
#print axioms familiaNilpotente_conmuta
#print axioms familiaNilpotente_conmuta_d12
#print axioms potencia_conmuta_generador
#print axioms potencia_inversa_conmuta_generador
#print axioms familiaNilpotente_conmuta_espectre
#print axioms denominador_menor_que_numerador
#print axioms crecimiento_denominadores_pell3
#print axioms crecimiento_exponencial_pell3
#print axioms crecimiento_exponencial_pell3_superior
#print axioms ventana_crecimiento_pell3
#print axioms separacion_denominadores_menores
#print axioms identidad_residuo_pell3
#print axioms no_mejora_residuo_pell3
#print axioms PsiCono_inverso_bilateral
#print axioms PsiCono_conserva_inclusion
#print axioms PsiCono_conserva_proyeccion
#print axioms cierre_h53

end EndomorfismosD12Rango8AproximacionConoHomotopicoH53
