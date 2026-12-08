import FormalizacionMonotile.Topologia.DeterminanteBloquesRango8Complejo4TerminosSeparacionH55

/-!
# VentanaPell3ClasificacionOrbitaUnidadH56

H55 cerro la ventana `(H, K)` con un umbral suficiente: para `K < 0` y
`n >= -K + 1`, la evaluacion `H b_n + K a_n` es estrictamente positiva.
Quedaron abiertos dos problemas que este modulo resuelve sin Mathlib:

* **Criterio exacto de signo.**  Para `K < 0`, el signo de `H b_n + K a_n` es
  el de la comparacion de cocientes `a_n / b_n` con `H / (-K)`.  Se demuestra
  como identidad entera, sin divisiones:
  `0 < H b_n + K a_n ↔ (-K) a_n < H b_n`.

* **Monotonia del cociente de convergentes.**  El cociente `a_n / b_n` de
  `mu^n = a_n + b_n sqrt 3` es estrictamente decreciente, y la diferencia
  entera es exactamente la norma de Pell:
  `a_n b_{n+1} - a_{n+1} b_n = 1`.  Esto convierte el umbral lineal de H55 en
  una **clasificacion completa**: el conjunto de indices malos
  (`eval <= 0`) es un prefijo inicial `{0, ..., N-1}` y el minimo `N` de los
  indices buenos satisface `N <= -K + 1`.  Ningun indice malo sobrevive por
  encima del umbral.

* **Equivariancia bajo la unidad fundamental.**  Multiplicar el funcional por
  `mu = 2 + sqrt 3` desplaza el indice una posicion:
  `eval (mu (H,K)) n = eval (H,K) (n+1)`.
  Iterando, `eval (mu^k (H,K)) n = eval (H,K) (n+k)` y la norma
  `H^2 - 3 K^2` se conserva.  La clasificacion es, por tanto, una sola orbita
  bajo `mu`: el contraejemplo `(H,K) = (2,-1)` no es un caso raro, es el
  desplazamiento del borde trivial `(1,0)` en `n = 0`.

Sin `sorry`, sin `admit`, sin `native_decide` y sin axiomas propios.
-/

set_option maxHeartbeats 1000000

namespace VentanaPell3ClasificacionOrbitaUnidadH56

open InflacionSpectreZ12EulerHodgeH35
open Pell3CartanKillingSpectreH36
open CotizacionPell3ConoMatricialH52
open ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54
open DeterminanteBloquesRango8Complejo4TerminosSeparacionH55

/-! ## 1. La evaluacion y la unidad fundamental `mu = 2 + sqrt 3` -/

/-- Evaluacion por arriba del funcional `H + K sqrt 3` sobre el convergente
`mu^n = a_n + b_n sqrt 3`: `H b_n + K a_n`. -/
def eval (H K : Int) (n : Nat) : Int :=
  H * (parMu n).2 + K * (parMu n).1

/-- Evaluacion por abajo: `H a_n + 3 K b_n`.  H55 probo que comparte signo con
`eval` bajo la hipotesis de separacion. -/
def evalInf (H K : Int) (n : Nat) : Int :=
  H * (parMu n).1 + 3 * (K * (parMu n).2)

/-- Accion de `mu = 2 + sqrt 3` sobre las coordenadas del funcional:
`(H, K) -> (2H + 3K, H + 2K)`. -/
def muH (H K : Int) : Int := 2 * H + 3 * K

/-- Segunda coordenada de la accion de `mu`. -/
def muK (H K : Int) : Int := H + 2 * K

/-- La accion de `mu` conserva la norma `H^2 - 3 K^2`. -/
theorem norma_mu (H K : Int) :
    normaPar (muH H K) (muK H K) = normaPar H K := by
  have h := normaPar_mul H K 2 1
  simp only [normaPar, muH, muK] at h ⊢
  grind

/-- **Ley de desplazamiento.**  Evaluar el funcional multiplicado por `mu` en
el indice `n` es evaluar el funcional original en `n + 1`. -/
theorem eval_desplazamiento (H K : Int) (n : Nat) :
    eval (muH H K) (muK H K) n = eval H K (n + 1) := by
  simp only [eval, muH, muK, parMu_succ]
  grind

/-- La ley de desplazamiento, escrita como igualdad de sucesiones. -/
theorem eval_desplazamiento' (H K : Int) (n : Nat) :
    eval (muH H K) (muK H K) n = eval H K (n + 1) :=
  eval_desplazamiento H K n

/-- Iteracion de `mu`: `muIter k (H,K)` son las coordenadas de `mu^k (H+K sqrt 3)`. -/
def muIter : Nat → Int × Int → Int × Int
  | 0, p => p
  | k + 1, p =>
      let q := muIter k p
      (muH q.1 q.2, muK q.1 q.2)

/-- **Ley de desplazamiento iterada**: `mu^k` desplaza el indice `k` posiciones. -/
theorem eval_muIter (H K : Int) (k n : Nat) :
    eval (muIter k (H, K)).1 (muIter k (H, K)).2 n = eval H K (n + k) := by
  induction k generalizing n with
  | zero => simp [muIter]
  | succ k ih =>
      simp only [muIter]
      rw [eval_desplazamiento, ih (n + 1)]
      congr 1
      omega

/-- La norma se conserva a lo largo de toda la orbita de `mu`. -/
theorem norma_muIter (H K : Int) (k : Nat) :
    normaPar (muIter k (H, K)).1 (muIter k (H, K)).2 = normaPar H K := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [muIter]
      rw [norma_mu, ih]

/-! ## 2. Criterio exacto de signo y monotonia del cociente -/

/-- En `n = 0` la evaluacion es la primera coordenada del funcional. -/
theorem eval_cero (H K : Int) : eval H K 0 = K := by
  simp [eval, parMu_cero]

/-- **Criterio exacto de signo.**  Para `K < 0`, la evaluacion es positiva si y
solo si el cociente `a_n / b_n` queda por debajo de `H / (-K)`.  El enunciado
evita toda division: es la comparacion entera `(-K) a_n < H b_n`. -/
theorem eval_pos_iff_ratio (H K : Int) (n : Nat) :
    0 < eval H K n ↔ (-K) * (parMu n).1 < H * (parMu n).2 := by
  have h1 : K * (parMu n).1 = - ((-K) * (parMu n).1) := by grind
  simp only [eval, h1]
  omega

/-- **La diferencia de cocientes consecutivos es la norma de Pell.**  El
determinante `a_n b_{n+1} - a_{n+1} b_n` vale exactamente `1`, no solo es
positivo. -/
theorem ratio_diferencia (n : Nat) :
    (parMu n).1 * (parMu (n + 1)).2 -
        (parMu (n + 1)).1 * (parMu n).2 = 1 := by
  rw [parMu_succ]
  have h := pell3_invariante_inflacion n
  grind

/-- **El cociente de convergentes es estrictamente decreciente.**  Con
`a_n, b_n >= 0`, la diferencia anterior implica
`a_{n+1} b_n < a_n b_{n+1}`. -/
theorem ratio_decreciente (n : Nat) :
    (parMu (n + 1)).1 * (parMu n).2 <
      (parMu n).1 * (parMu (n + 1)).2 := by
  have h := ratio_diferencia n
  omega

/-- El denominador `b_n` es estrictamente positivo para `n >= 1`. -/
theorem parMu_b_pos (n : Nat) (hn : 0 < n) : 0 < (parMu n).2 := by
  have h := parMu_b_ge n
  have hn' : (1 : Int) ≤ (n : Int) := Int.ofNat_le.mpr hn
  omega

/-! ## 3. El conjunto de indices buenos es un tramo final -/

/-- **Una positividad se propaga hacia adelante.**  Si `eval` es positivo en
`n`, lo es en `n + 1`.  La prueba no divide: usa la identidad exacta
`eval(n+1) = 2 eval(n) + evalInf(n)` y la cota inferior de H55. -/
theorem eval_succ_pos_of_pos (H K : Int) (hH : 0 < H)
    (n : Nat) (h : 0 < eval H K n) : 0 < eval H K (n + 1) := by
  have ha : 0 < (parMu n).1 := (parMu_pos n).1
  have hb : 0 ≤ (parMu n).2 := (parMu_pos n).2
  have hpell : (parMu n).1 * (parMu n).1 -
      3 * ((parMu n).2 * (parMu n).2) = 1 := pell3_invariante_inflacion n
  have hsup : 0 < H * (parMu n).2 + K * (parMu n).1 := by
    simpa [eval] using h
  have hinf : 0 < H * (parMu n).1 + 3 * (K * (parMu n).2) :=
    separacion_inferior H K (parMu n).1 (parMu n).2 hH ha hb hpell hsup
  have hrec : eval H K (n + 1) =
      2 * eval H K n +
        (H * (parMu n).1 + 3 * (K * (parMu n).2)) := by
    simp only [eval, parMu_succ]
    grind
  rw [hrec]
  omega

/-- **Existe un indice positivo** para todo funcional del cono con `K < 0`.
El testigo es el umbral de H55, `n = -K + 1`. -/
theorem existe_positivo (H K : Int) (hH : 0 < H)
    (hN : 0 < H * H - 3 * (K * K)) (hK : K < 0) :
    ∃ n : Nat, 0 < eval H K n := by
  refine ⟨(-K + 1).toNat, ?_⟩
  have hpos : (0 : Int) ≤ -K + 1 := by omega
  have hcast : (((-K + 1).toNat : Nat) : Int) = -K + 1 :=
    Int.toNat_of_nonneg hpos
  have hub := umbral_pell H K hH hN hK (-K + 1).toNat (by rw [hcast]; omega)
  simpa [eval] using hub

/-- **Clasificacion completa de la ventana.**  Tres afirmaciones que, juntas,
determinan el patron de signos por completo: (i) la positividad es monotona
hacia adelante; (ii) el umbral de H55 da un testigo positivo; (iii) el conjunto
de indices malos es un prefijo inicial.  No hay, por tanto, mas que un cambio
de regimen, y ocurre antes de `-K + 1`. -/
theorem clasificacion_ventana (H K : Int) (hH : 0 < H)
    (hN : 0 < H * H - 3 * (K * K)) (hK : K < 0) :
    (∀ m n : Nat, m ≤ n → 0 < eval H K m → 0 < eval H K n) ∧
      (∀ n : Nat, (-K + 1 : Int) ≤ (n : Int) → 0 < eval H K n) ∧
      (∀ m n : Nat, m ≤ n → eval H K n ≤ 0 → eval H K m ≤ 0) := by
  have hmono : ∀ m n : Nat, m ≤ n → 0 < eval H K m → 0 < eval H K n := by
    intro m n hmn hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => simpa using hm
    | succ k ih =>
        have hstep := eval_succ_pos_of_pos H K hH (m + k) ih
        simpa [Nat.add_assoc] using hstep
  exact ⟨hmono, (fun n hn => umbral_pell H K hH hN hK n hn),
    (fun m n hmn hn => by
      by_cases hm : 0 < eval H K m
      · have hpos := hmono m n hmn hm
        omega
      · omega)⟩

/-! ## 4. El regimen no negativo -/

/-- **Regimen no negativo.**  Si `K >= 0`, la evaluacion ya es positiva para
todo `n >= 1`; en `n = 0` vale exactamente `K`.  No hay prefijo malo salvo,
como mucho, el indice `0` cuando `K = 0`. -/
theorem regimen_no_negativo (H K : Int) (hH : 0 < H) (hK : 0 ≤ K) :
    eval H K 0 = K ∧ (∀ n : Nat, 0 < n → 0 < eval H K n) := by
  refine ⟨eval_cero H K, ?_⟩
  intro n hn
  have ha : 0 < (parMu n).1 := (parMu_pos n).1
  have hb : 0 < (parMu n).2 := parMu_b_pos n hn
  have h1 : 0 < H * (parMu n).2 := Int.mul_pos hH hb
  have h2 : 0 ≤ K * (parMu n).1 := Int.mul_nonneg hK (by omega)
  simp only [eval]
  omega

/-! ## 5. El contraejemplo es un desplazamiento, no una excepcion -/

/-- **El contraejemplo de H55 es el borde desplazado.**  `(H,K) = (2,-1)` es
`mu` del borde trivial `(1,0)`; por la ley de desplazamiento, su valor en
`n = 1` es el valor de `(1,0)` en `n = 0`, que es cero. -/
theorem contraejemplo_como_desplazamiento :
    eval 2 (-1) 1 = eval 1 0 0 := by
  have h := eval_desplazamiento 2 (-1) 0
  simpa [muH, muK] using h.symm

/-- El cero del contraejemplo, calculado. -/
theorem contraejemplo_cero : eval 2 (-1) 1 = 0 := by
  rw [contraejemplo_como_desplazamiento, eval_cero]

/-- **La orbita conserva la norma y desplaza el indice**: `mu^k` lleva el
funcional a su evaluacion `k` posiciones mas adelante.  El contraejemplo es el
caso `k = 1` leido al reves. -/
theorem orbita_equivariante (H K : Int) (k n : Nat) :
    eval (muIter k (H, K)).1 (muIter k (H, K)).2 n = eval H K (n + k) ∧
      normaPar (muIter k (H, K)).1 (muIter k (H, K)).2 = normaPar H K :=
  ⟨eval_muIter H K k n, norma_muIter H K k⟩

/-! ## 6. Cierre H56 -/

/-- **Cierre H56**: ley de desplazamiento, conservacion de norma, criterio
exacto de signo, monotonia del cociente, clasificacion completa de la ventana y
contraejemplo como orbita. -/
theorem cierre_h56 (H K : Int) (hH : 0 < H)
    (hN : 0 < H * H - 3 * (K * K)) (hK : K < 0) (n : Nat) (k : Nat) :
    (eval (muH H K) (muK H K) n = eval H K (n + 1)) ∧
      (normaPar (muH H K) (muK H K) = normaPar H K) ∧
      (0 < eval H K n ↔ (-K) * (parMu n).1 < H * (parMu n).2) ∧
      ((parMu (n + 1)).1 * (parMu n).2 <
        (parMu n).1 * (parMu (n + 1)).2) ∧
      (eval (muIter k (H, K)).1 (muIter k (H, K)).2 n = eval H K (n + k)) ∧
      (∀ m : Nat, m ≤ n → 0 < eval H K m → 0 < eval H K n) := by
  exact ⟨eval_desplazamiento H K n, norma_mu H K,
    eval_pos_iff_ratio H K n, ratio_decreciente n,
    eval_muIter H K k n,
    (fun m hmn hm => (clasificacion_ventana H K hH hN hK).1 m n hmn hm)⟩

/-! ## 7. Certificado de axiomas -/

#print axioms norma_mu
#print axioms eval_desplazamiento
#print axioms eval_muIter
#print axioms norma_muIter
#print axioms eval_cero
#print axioms eval_pos_iff_ratio
#print axioms ratio_diferencia
#print axioms ratio_decreciente
#print axioms parMu_b_pos
#print axioms eval_succ_pos_of_pos
#print axioms existe_positivo
#print axioms clasificacion_ventana
#print axioms regimen_no_negativo
#print axioms contraejemplo_como_desplazamiento
#print axioms contraejemplo_cero
#print axioms orbita_equivariante
#print axioms cierre_h56

end VentanaPell3ClasificacionOrbitaUnidadH56
