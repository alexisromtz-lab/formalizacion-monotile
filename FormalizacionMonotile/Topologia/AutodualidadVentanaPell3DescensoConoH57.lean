import FormalizacionMonotile.Topologia.VentanaPell3ClasificacionOrbitaUnidadH56

/-!
# AutodualidadVentanaPell3DescensoConoH57

H56 dejo la ventana `(H, K)` clasificada como una sola orbita bajo
`mu = 2 + sqrt 3`, con la ley de desplazamiento
`eval (mu (H,K)) n = eval (H,K) (n+1)`.  Este modulo identifica **que lee
exactamente la orbita**: sus dos coordenadas son las dos evaluaciones del
funcional en el indice recorrido,

  `muIter k (H,K) = (evalInf H K k, eval H K k)`.

De ahi salen, sin algebra lineal y sin divisiones:

* **Formula de adicion de Pell-3.**
  `eval H K (n+k) = evalInf H K k * b_n + eval H K k * a_n`.
  Es la identidad de `Z[sqrt 3]` leida como emparejamiento: el funcional
  avanza por `M = [[2,3],[1,2]]` y el convergente por su traspuesta.

* **Autodualidad.**  `emparejamiento (mu p) v = emparejamiento p (muAdj v)`
  con `muAdj` la traspuesta de `mu`: la evaluacion es invariante porque se
  empareja un vector que avanza por `M` con otro que avanza por `M^T`.

* **Descenso al cono.**  En cuanto `eval` es positivo, el funcional
  descendido tiene **ambas** coordenadas positivas: la orbita entra en el
  cuadrante abierto y no vuelve a salir.  La entrada ocurre en `k <= -K + 1`
  por el umbral de H55, lo que da un algoritmo de descenso euclideo con cota
  explicita: todo funcional del cono se reduce, en pasos de `mu`, a `K >= 0`.

Sin `sorry`, sin `admit`, sin `native_decide` y sin axiomas propios.
-/

set_option maxHeartbeats 1000000

namespace AutodualidadVentanaPell3DescensoConoH57

open InflacionSpectreZ12EulerHodgeH35
open Pell3CartanKillingSpectreH36
open CotizacionPell3ConoMatricialH52
open VentanaPell3ClasificacionOrbitaUnidadH56
open DeterminanteBloquesRango8Complejo4TerminosSeparacionH55

/-! ## 1. Las dos recurrencias de evaluacion -/

/-- Recurrencia superior: `eval(n+1) = 2 eval(n) + evalInf(n)`. -/
theorem eval_succ_rec (H K : Int) (n : Nat) :
    eval H K (n + 1) = 2 * eval H K n + evalInf H K n := by
  simp only [eval, evalInf, parMu_succ]
  grind

/-- Recurrencia inferior: `evalInf(n+1) = 3 eval(n) + 2 evalInf(n)`. -/
theorem evalInf_succ_rec (H K : Int) (n : Nat) :
    evalInf H K (n + 1) = 3 * eval H K n + 2 * evalInf H K n := by
  simp only [eval, evalInf, parMu_succ]
  grind

/-- Las dos recurrencias juntas: el par `(eval, evalInf)` avanza por la
traspuesta `[[2,1],[3,2]]` del morfismo `mu`. -/
theorem par_evaluaciones_succ (H K : Int) (n : Nat) :
    (eval H K (n + 1), evalInf H K (n + 1)) =
      (2 * eval H K n + evalInf H K n,
       3 * eval H K n + 2 * evalInf H K n) := by
  rw [eval_succ_rec, evalInf_succ_rec]

/-! ## 2. La orbita de `mu` lee las dos evaluaciones -/

/-- **Teorema estructural.**  El `k`-esimo descendido de `(H, K)` tiene por
coordenadas las dos evaluaciones del funcional original en `k`.  Es decir: la
orbita de la unidad fundamental no aporta informacion nueva, *es* la
evaluacion. -/
theorem orbita_lee_evaluaciones (H K : Int) (k : Nat) :
    muIter k (H, K) = (evalInf H K k, eval H K k) := by
  induction k with
  | zero => simp [muIter, eval, evalInf, parMu_cero]
  | succ k ih =>
      have hstep : muIter (k + 1) (H, K) =
          (muH (evalInf H K k) (eval H K k),
           muK (evalInf H K k) (eval H K k)) := by
        simp only [muIter, ih]
      rw [hstep]
      rw [show evalInf H K (k + 1) = 3 * eval H K k + 2 * evalInf H K k from
            evalInf_succ_rec H K k,
          show eval H K (k + 1) = 2 * eval H K k + evalInf H K k from
            eval_succ_rec H K k]
      simp only [muH, muK, Prod.mk.injEq]
      constructor <;> omega

/-- La segunda coordenada de la orbita es la evaluacion superior. -/
theorem orbita_segunda (H K : Int) (k : Nat) :
    (muIter k (H, K)).2 = eval H K k := by
  rw [orbita_lee_evaluaciones]

/-- La primera coordenada de la orbita es la evaluacion inferior. -/
theorem orbita_primera (H K : Int) (k : Nat) :
    (muIter k (H, K)).1 = evalInf H K k := by
  rw [orbita_lee_evaluaciones]

/-- **El signo de `eval` es el signo de la coordenada `K` de la orbita**: el
patron de signos de la ventana es literalmente el paso de la orbita por el
semiplano `K >= 0`. -/
theorem signo_orbita (H K : Int) (k : Nat) :
    0 < eval H K k ↔ 0 < (muIter k (H, K)).2 := by
  rw [orbita_segunda]

/-! ## 3. Formula de adicion de Pell-3 -/

/-- **Formula de adicion.**  Evaluar en `n + k` es emparejar el funcional
descendido `k` pasos con el convergente `n`.  Es la ley de `Z[sqrt 3]`
`mu^(n+k) = mu^n * mu^k` escrita sin multiplicar unidades. -/
theorem formula_adicion (H K : Int) (n k : Nat) :
    eval H K (n + k) =
      evalInf H K k * (parMu n).2 + eval H K k * (parMu n).1 := by
  rw [← eval_muIter H K k n, orbita_lee_evaluaciones]
  rfl

/-- Caso `n = 0` de la formula de adicion: recupera la definicion. -/
theorem formula_adicion_cero (H K : Int) (k : Nat) :
    eval H K k = evalInf H K k * 0 + eval H K k * 1 := by
  simp

/-! ## 4. Autodualidad: el funcional por `M`, el convergente por `M^T` -/

/-- Vector de convergentes: `(b_n, a_n)`. -/
def vecConvergente (n : Nat) : Int × Int := ((parMu n).2, (parMu n).1)

/-- Traspuesta de `mu` sobre el espacio de convergentes:
`(b, a) -> (2b + a, 3b + 2a)`. -/
def muAdj (v : Int × Int) : Int × Int := (2 * v.1 + v.2, 3 * v.1 + 2 * v.2)

/-- Producto escalar entero entre funcional y convergente. -/
def emparejamiento (p v : Int × Int) : Int := p.1 * v.1 + p.2 * v.2

/-- El convergente avanza por la traspuesta de `mu`. -/
theorem vecConvergente_succ (n : Nat) :
    vecConvergente (n + 1) = muAdj (vecConvergente n) := by
  simp only [vecConvergente, muAdj, parMu_succ, Prod.mk.injEq]
  constructor <;> omega

/-- **Adjuncion.**  Avanzar el funcional por `mu` es avanzar el convergente
por `muAdj`: el emparejamiento es invariante. -/
theorem adjuncion (H K : Int) (v : Int × Int) :
    emparejamiento (muH H K, muK H K) v = emparejamiento (H, K) (muAdj v) := by
  simp only [emparejamiento, muH, muK, muAdj]
  grind

/-- La evaluacion es el emparejamiento del funcional con el convergente. -/
theorem eval_como_emparejamiento (H K : Int) (n : Nat) :
    eval H K n = emparejamiento (H, K) (vecConvergente n) := by
  simp only [eval, emparejamiento, vecConvergente]

/-! ## 5. Descenso al cono -/

/-- **Entrada en el cuadrante.**  Si `eval` es positivo en `k`, el funcional
descendido `k` pasos tiene **ambas** coordenadas positivas: la coordenada
superior es positiva por hipotesis y la inferior por la cota de separacion de
H55.  La orbita no solo cambia de signo: entra en el cono abierto. -/
theorem cono_descendido (H K : Int) (hH : 0 < H)
    (_hN : 0 < H * H - 3 * (K * K)) (k : Nat)
    (h : 0 < eval H K k) :
    0 < (muIter k (H, K)).1 ∧ 0 < (muIter k (H, K)).2 := by
  have ha : 0 < (parMu k).1 := (parMu_pos k).1
  have hb : 0 ≤ (parMu k).2 := (parMu_pos k).2
  have hpell : (parMu k).1 * (parMu k).1 -
      3 * ((parMu k).2 * (parMu k).2) = 1 := pell3_invariante_inflacion k
  have hsup : 0 < H * (parMu k).2 + K * (parMu k).1 := by
    simpa [eval] using h
  have hinf : 0 < evalInf H K k :=
    separacion_inferior H K (parMu k).1 (parMu k).2 hH ha hb hpell hsup
  refine ⟨?_, ?_⟩
  · rw [orbita_primera]; exact hinf
  · rw [orbita_segunda]; exact h

/-- **El descenso termina con cota explicita.**  Todo funcional del cono con
`K < 0` alcanza, en a lo sumo `-K + 1` pasos de `mu`, un punto con ambas
coordenadas positivas.  Es el algoritmo de descenso euclideo de `Z[sqrt 3]`
sobre la ventana, con la cota de H55 como combustible. -/
theorem entrada_al_cono (H K : Int) (hH : 0 < H)
    (hN : 0 < H * H - 3 * (K * K)) (hK : K < 0) :
    ∃ k : Nat, k ≤ (-K + 1).toNat ∧
      0 < (muIter k (H, K)).1 ∧ 0 < (muIter k (H, K)).2 := by
  refine ⟨(-K + 1).toNat, Nat.le_refl _, ?_⟩
  have hpos : (0 : Int) ≤ -K + 1 := by omega
  have hcast : (((-K + 1).toNat : Nat) : Int) = -K + 1 :=
    Int.toNat_of_nonneg hpos
  have hub := umbral_pell H K hH hN hK (-K + 1).toNat (by rw [hcast]; omega)
  exact cono_descendido H K hH hN (-K + 1).toNat (by simpa [eval] using hub)

/-- **Forma canonica del descenso.**  Si `K >= 0`, el funcional ya esta en el
semiplano cerrado: cero pasos.  Con `entrada_al_cono`, todo el cono se reduce
a la forma `K >= 0`, que es donde H56 probo el regimen trivial. -/
theorem ya_en_el_cono (H K : Int) (hK : 0 ≤ K) :
    (muIter 0 (H, K)).2 = K ∧ 0 ≤ (muIter 0 (H, K)).2 := by
  constructor
  · simp [muIter]
  · simpa [muIter] using hK

/-! ## 6. Cierre H57 -/

/-- **Cierre H57**: la orbita lee las evaluaciones, la formula de adicion, la
adjuncion funcional/convergente, la entrada en el cuadrante y el descenso con
cota. -/
theorem cierre_h57 (H K : Int) (hH : 0 < H)
    (hN : 0 < H * H - 3 * (K * K)) (hK : K < 0) (n k : Nat) :
    (muIter k (H, K) = (evalInf H K k, eval H K k)) ∧
      (eval H K (n + k) =
        evalInf H K k * (parMu n).2 + eval H K k * (parMu n).1) ∧
      (emparejamiento (muH H K, muK H K) (vecConvergente n) =
        emparejamiento (H, K) (muAdj (vecConvergente n))) ∧
      (eval H K n = emparejamiento (H, K) (vecConvergente n)) ∧
      (0 < eval H K k → 0 < (muIter k (H, K)).1 ∧ 0 < (muIter k (H, K)).2) ∧
      (∃ j : Nat, j ≤ (-K + 1).toNat ∧
        0 < (muIter j (H, K)).1 ∧ 0 < (muIter j (H, K)).2) := by
  exact ⟨orbita_lee_evaluaciones H K k, formula_adicion H K n k,
    adjuncion H K (vecConvergente n), eval_como_emparejamiento H K n,
    (fun h => cono_descendido H K hH hN k h), entrada_al_cono H K hH hN hK⟩

/-! ## 7. Certificado de axiomas -/

#print axioms eval_succ_rec
#print axioms evalInf_succ_rec
#print axioms par_evaluaciones_succ
#print axioms orbita_lee_evaluaciones
#print axioms orbita_segunda
#print axioms orbita_primera
#print axioms signo_orbita
#print axioms formula_adicion
#print axioms formula_adicion_cero
#print axioms vecConvergente_succ
#print axioms adjuncion
#print axioms eval_como_emparejamiento
#print axioms cono_descendido
#print axioms entrada_al_cono
#print axioms ya_en_el_cono
#print axioms cierre_h57

end AutodualidadVentanaPell3DescensoConoH57
