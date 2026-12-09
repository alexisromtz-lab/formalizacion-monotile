/-
  H64: cota asintotica aguda `7/2` de la profundidad, dominio fundamental de
  `mu = 2 + sqrt 3` y obstruccion mod 3 en `Z[sqrt(-3)]`.

  H61 cerro la efectividad de la profundidad (`2 ^ n <= H`) y dejo abierta la
  constante optima; H62 cerro el anillo de conductor 2 y el coste, pero solo
  como aritmetica del algoritmo.  Este modulo cierra tres piezas algebraicas.

  * **A (cota `7/2`).**  La sucesion `a_n` de `parMu` crece como
    `(2 + sqrt 3)^n`; la cota efectiva exacta la da la holgura
    `razon n = 2 b_n - a_n`:

      - `razon` satisface la recurrencia de dos pasos
        `razon (n+2) = 4 razon (n+1) - razon n` (`razon_paso`);
      - desde `n = 1` es no negativa y no decreciente
        (`razon_no_negativa`, `razon_desde_uno`);
      - por tanto `7 a_n <= 2 a_{n+1}` (`parMu_razon_siete_medios`) y, por
        induccion, `2 * 7^(n-1) <= 2^(n-1) a_n`
        (`parMu_cota_siete_medios`);
      - combinado con `a_n <= H` (H61) se obtiene
        `2 * 7^(n-1) <= 2^(n-1) H` (`profundidad_cota_siete_medios`) y, contra
        la desigualdad `600 * 2^(m+5) < 2 * 7^(m+5)`, la cota uniforme
        `profundidad H K <= 5` para `0 < H <= 600`
        (`profundidad_le_cinco_de_H_le_600`);
      - la cota esta saturada: `(H, K) = (362, -209)` tiene profundidad 5
        (`profundidad_saturada`, `profundidad_cinco_alcanzada`).

  * **B (dominio fundamental).**  `reducirPaso (H, K) = (2H + 3K, H + 2K)` es
    la multiplicacion por `mu = 2 + sqrt 3`; conserva la forma
    `H^2 - 3 K^2` y es invertible con la multiplicacion por `2 - sqrt 3`:

      - `reducirIter k (H, K)` es `mu^k (H, K)`, con formula cerrada
        `(H a_k + 3 K b_k, eval H K k)` (`reducirIter_formula`) y segunda
        coordenada `eval H K k` (`reducirIter_snd`);
      - la iteracion conserva `H^2 - 3 K^2` (`reducirIter_conserva_forma`);
      - si `EsProfundidad H K n`, el representante
        `reducirIter (n-1) (H, K)` cae en el dominio fundamental
        `H > 0, K < 0, H + 2K >= 0` (es el primer indice con `K` no negativa
        leido hacia atras) y conserva la forma (`orbita_fundamental_dominio`);
      - es el unico representante de la orbita en ese dominio
        (`orbita_fundamental_unica`, `dominio_fundamental_unico`).

  * **C (obstruccion mod 3).**  En `Z[sqrt(-3)] = {(u, v)}` con norma
    `normaO (u, v) = u^2 + 3 v^2`:

      - `normaO` es multiplicativa, via el embebimiento `iota` en `Z[omega]` y
        la multiplicatividad de la forma de Eisenstein
        (`normaO_iota`, `normaO_mul`);
      - ningun cuadrado es `2 (mod 3)` (`sq_mod_tres_ne_dos`), luego ningun
        elemento de `Z[sqrt(-3)]` tiene norma `2 (mod 3)`
        (`normaO_mod_tres_ne_dos`).

  Sin `sorry`, sin `admit`, sin `native_decide` y sin axiomas propios.
-/

import FormalizacionMonotile.Topologia.AnilloConductor2EisensteinYLogPellH62

set_option maxHeartbeats 1000000

namespace AsintoticaProfundidadYDominioFundamentalH64

open ProfundidadEfectivaPell3H61
open AnilloConductor2EisensteinYLogPellH62
open VentanaPell3ClasificacionOrbitaUnidadH56
open FraccionContinuaPell3WickEisensteinH60
open InflacionSpectreZ12EulerHodgeH35
open ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54
open GiroEstabilidadH21

/-! ## 1. La holgura `2 b_n - a_n` y la razon `7/2` -/

/-- La holgura entre el doble de `b_n` y `a_n`: `razon n = 2 b_n - a_n`.
Es positiva desde `n = 1` y mide exactamente cuanto sobra para pasar la razon
`a_{n+1} / a_n > 7/2`. -/
def razon (n : Nat) : Int := 2 * (parMu n).2 - (parMu n).1

/-- La sucesion de `parMu` cumple la recurrencia de dos pasos
`v (n+2) = 4 v (n+1) - v n`, consecuencia de `mu^2 = 4 mu - 1`. -/
theorem parMu_dos_pasos (n : Nat) :
    parMu (n + 2) =
      (4 * (parMu (n + 1)).1 - (parMu n).1,
        4 * (parMu (n + 1)).2 - (parMu n).2) := by
  rw [show n + 2 = (n + 1) + 1 by omega, parMu_succ, parMu_succ]
  exact Prod.ext (by omega) (by omega)

/-- La holgura hereda la recurrencia de dos pasos. -/
theorem razon_paso (n : Nat) :
    razon (n + 2) = 4 * razon (n + 1) - razon n := by
  simp only [razon]
  rw [parMu_dos_pasos n]
  omega

/-- Desde `n = 1` la holgura es no negativa y no decreciente. -/
theorem razon_desde_uno (k : Nat) :
    0 ≤ razon (k + 1) ∧ razon (k + 1) ≤ razon (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
      obtain ⟨h0, hmono⟩ := ih
      show 0 ≤ razon (k + 2) ∧ razon (k + 2) ≤ razon (k + 3)
      have hpaso : razon (k + 3) = 4 * razon (k + 2) - razon (k + 1) :=
        razon_paso (k + 1)
      constructor <;> omega

/-- La holgura es no negativa en todo indice positivo. -/
theorem razon_no_negativa (n : Nat) (hn : 1 ≤ n) : 0 ≤ razon n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (razon_desde_uno k).1

/-- La holgura es no decreciente en todo indice positivo. -/
theorem razon_creciente (n : Nat) (hn : 1 ≤ n) : razon n ≤ razon (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (razon_desde_uno k).2

/-- **Ley de razon `7/2`.**  Para `n >= 1`, `7 a_n <= 2 a_{n+1}`.  Equivale a
`a_n <= 2 b_n`, que es la no negatividad de la holgura. -/
theorem parMu_razon_siete_medios (n : Nat) (hn : 1 ≤ n) :
    7 * (parMu n).1 ≤ 2 * (parMu (n + 1)).1 := by
  have hd := razon_no_negativa n hn
  have hsucc : (parMu (n + 1)).1 = 2 * (parMu n).1 + 3 * (parMu n).2 := by
    rw [parMu_succ]
  simp only [razon] at hd
  omega

/-! ## 2. Cota asintotica `2 * 7^(n-1) <= 2^(n-1) H` -/

/-- Forma desplazada de la cota: `2 * 7^k <= 2^k a_{k+1}`. -/
theorem parMu_cota_shift (k : Nat) :
    2 * (7 : Int) ^ k ≤ (2 : Int) ^ k * (parMu (k + 1)).1 := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hr := parMu_razon_siete_medios (k + 1) (by omega)
      have hpos : (0 : Int) ≤ (2 : Int) ^ k :=
        Int.le_of_lt (Int.pow_pos (by decide))
      have hmul : (7 : Int) * (2 * (7 : Int) ^ k) ≤
          (7 : Int) * ((2 : Int) ^ k * (parMu (k + 1)).1) :=
        Int.mul_le_mul_of_nonneg_left ih (by decide)
      have hpaso : (7 : Int) * ((2 : Int) ^ k * (parMu (k + 1)).1) =
          (2 : Int) ^ k * (7 * (parMu (k + 1)).1) := by grind
      have hmul2 : (2 : Int) ^ k * (7 * (parMu (k + 1)).1) ≤
          (2 : Int) ^ k * (2 * (parMu (k + 1 + 1)).1) :=
        Int.mul_le_mul_of_nonneg_left hr hpos
      calc 2 * (7 : Int) ^ (k + 1)
          = (7 : Int) * (2 * (7 : Int) ^ k) := by
            rw [Int.pow_succ]; grind
        _ ≤ (7 : Int) * ((2 : Int) ^ k * (parMu (k + 1)).1) := hmul
        _ = (2 : Int) ^ k * (7 * (parMu (k + 1)).1) := hpaso
        _ ≤ (2 : Int) ^ k * (2 * (parMu (k + 1 + 1)).1) := hmul2
        _ = (2 : Int) ^ (k + 1) * (parMu (k + 1 + 1)).1 := by
            rw [Int.pow_succ]; grind

/-- **Cota aguda base `7/2`.**  Para `n >= 1`,
`2 * 7^(n-1) <= 2^(n-1) a_n`. -/
theorem parMu_cota_siete_medios (n : Nat) (hn : 1 ≤ n) :
    2 * (7 : Int) ^ (n - 1) ≤ (2 : Int) ^ (n - 1) * (parMu n).1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simpa only [Nat.add_sub_cancel] using parMu_cota_shift k

/-- **Cota de la profundidad con razon `7/2`.**  Si `(H, K)` tiene profundidad
`n >= 1` y `H > 0`, entonces `2 * 7^(n-1) <= 2^(n-1) H`. -/
theorem profundidad_cota_siete_medios (H K : Int) (_hH : 0 < H) (n : Nat)
    (hn : 1 ≤ n) (h : EsProfundidad H K n) :
    2 * (7 : Int) ^ (n - 1) ≤ (2 : Int) ^ (n - 1) * H := by
  have hc := parMu_cota_siete_medios n hn
  have hbox := caja_extrema_a H K n hn h
  have hpos : (0 : Int) ≤ (2 : Int) ^ (n - 1) :=
    Int.le_of_lt (Int.pow_pos (by decide))
  exact Int.le_trans hc (Int.mul_le_mul_of_nonneg_left hbox hpos)

/-- La desigualdad que descarta profundidades grandes: para todo `m`,
`600 * 2^(m+5) < 2 * 7^(m+5)`. -/
theorem seiscientos_dos_pow_menor (m : Nat) :
    (600 : Int) * (2 : Int) ^ (m + 5) < 2 * (7 : Int) ^ (m + 5) := by
  induction m with
  | zero => decide
  | succ k ih =>
      rw [show k + 1 + 5 = (k + 5) + 1 by omega, Int.pow_succ, Int.pow_succ]
      have h7pos : (0 : Int) < (7 : Int) ^ (k + 5) := Int.pow_pos (by decide)
      have hA : (600 : Int) * ((2 : Int) ^ (k + 5) * 2) =
          2 * (600 * (2 : Int) ^ (k + 5)) := by grind
      have hB : 2 * (600 * (2 : Int) ^ (k + 5)) <
          2 * (2 * (7 : Int) ^ (k + 5)) :=
        Int.mul_lt_mul_of_pos_left ih (by decide)
      have hC : 2 * (2 * (7 : Int) ^ (k + 5)) <
          2 * ((7 : Int) ^ (k + 5) * 7) := by
        have h := Int.mul_lt_mul_of_pos_right (show (4 : Int) < 14 by decide) h7pos
        grind
      calc (600 : Int) * ((2 : Int) ^ (k + 5) * 2)
          = 2 * (600 * (2 : Int) ^ (k + 5)) := hA
        _ < 2 * (2 * (7 : Int) ^ (k + 5)) := hB
        _ < 2 * ((7 : Int) ^ (k + 5) * 7) := hC

/-- **Cota uniforme `profundidad <= 5` para `0 < H <= 600`.**  La razon `7/2`
implica `(7/2)^(n-1) <= H`; para `n >= 6` el lado izquierdo ya supera `600`. -/
theorem profundidad_le_cinco_de_H_le_600 (H K : Int) (hH : 0 < H)
    (hH600 : H ≤ 600) (n : Nat) (h : EsProfundidad H K n) : n ≤ 5 := by
  cases n with
  | zero => omega
  | succ m =>
      by_cases hm : m + 1 ≤ 5
      · exact hm
      · exfalso
        have hn1 : 1 ≤ m + 1 := by omega
        have hc := profundidad_cota_siete_medios H K hH (m + 1) hn1 h
        have hmul : (2 : Int) ^ (m + 1 - 1) * H ≤
            (2 : Int) ^ (m + 1 - 1) * 600 :=
          Int.mul_le_mul_of_nonneg_left hH600
            (Int.le_of_lt (Int.pow_pos (by decide)))
        have hle : 2 * (7 : Int) ^ m ≤ (2 : Int) ^ (m + 1 - 1) * 600 :=
          Int.le_trans hc hmul
        have hm5 : 5 ≤ m := by omega
        have hd := seiscientos_dos_pow_menor (m - 5)
        have he : m - 5 + 5 = m := by omega
        rw [he] at hd
        have hle' : 2 * (7 : Int) ^ m ≤ 600 * (2 : Int) ^ m := by
          have he2 : m + 1 - 1 = m := by omega
          rw [he2] at hle
          calc 2 * (7 : Int) ^ m ≤ (2 : Int) ^ m * 600 := hle
            _ = 600 * (2 : Int) ^ m := by grind
        omega

/-- **La cota esta saturada.**  `(362, -209)` tiene profundidad 5: es el primer
indice con `eval >= 0` y todos los anteriores son negativos. -/
theorem profundidad_saturada : EsProfundidad 362 (-209) 5 := by
  refine ⟨?_, ?_⟩
  · decide
  · intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

/-- La cota `5` se alcanza dentro del rango `0 < H <= 600`. -/
theorem profundidad_cinco_alcanzada :
    ∃ H K : Int, 0 < H ∧ H ≤ 600 ∧ EsProfundidad H K 5 :=
  ⟨362, -209, by decide, by decide, profundidad_saturada⟩

/-! ## 3. Dominio fundamental de `mu = 2 + sqrt 3` -/

/-- Un paso de reduccion: multiplicar por `mu = 2 + sqrt 3`, escrito en las
coordenadas `H + K sqrt 3`. -/
def reducirPaso (H K : Int) : Int × Int := (2 * H + 3 * K, H + 2 * K)

/-- **La reduccion conserva la forma** `H^2 - 3 K^2`. -/
theorem reducirPaso_conserva_forma (H K : Int) :
    normaPar (reducirPaso H K).1 (reducirPaso H K).2 = normaPar H K := by
  simpa [reducirPaso, muH, muK] using norma_mu H K

/-- **La reduccion es invertible**: multiplicar por `2 - sqrt 3` deshace el
paso. -/
theorem reducirPaso_inversa_paso (H K : Int) :
    (2 * (reducirPaso H K).1 - 3 * (reducirPaso H K).2,
      2 * (reducirPaso H K).2 - (reducirPaso H K).1) = (H, K) := by
  simp only [reducirPaso]
  exact Prod.ext (by grind) (by grind)

/-- Iteracion de la reduccion: `reducirIter k p = mu^k p`. -/
def reducirIter : Nat → Int × Int → Int × Int
  | 0, p => p
  | k + 1, p =>
      let q := reducirIter k p
      reducirPaso q.1 q.2

/-- Un paso de la iteracion. -/
theorem reducirIter_succ (p : Int × Int) (k : Nat) :
    reducirIter (k + 1) p =
      reducirPaso (reducirIter k p).1 (reducirIter k p).2 := rfl

/-- **Formula cerrada de la iteracion.**  La primera coordenada es
`H a_k + 3 K b_k` y la segunda es `eval H K k`. -/
theorem reducirIter_formula (H K : Int) (k : Nat) :
    reducirIter k (H, K) =
      (H * (parMu k).1 + 3 * (K * (parMu k).2), eval H K k) := by
  induction k with
  | zero => simp [reducirIter, parMu_cero, eval_cero]
  | succ k ih =>
      rw [reducirIter_succ, ih]
      simp only [reducirPaso, eval, parMu_succ]
      exact Prod.ext (by grind) (by grind)

/-- La segunda coordenada de la iteracion es `eval H K k`. -/
theorem reducirIter_snd (H K : Int) (k : Nat) :
    (reducirIter k (H, K)).2 = eval H K k := by
  rw [reducirIter_formula]

/-- La segunda coordenada del paso siguiente, en funcion del par actual. -/
theorem reducirIter_snd_succ (H K : Int) (k : Nat) :
    (reducirIter (k + 1) (H, K)).2 =
      (reducirIter k (H, K)).1 + 2 * (reducirIter k (H, K)).2 := by
  rw [reducirIter_succ]
  rfl

/-- **La iteracion conserva la forma** `H^2 - 3 K^2`. -/
theorem reducirIter_conserva_forma (H K : Int) (k : Nat) :
    normaPar (reducirIter k (H, K)).1 (reducirIter k (H, K)).2 = normaPar H K := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [reducirIter_succ, reducirPaso_conserva_forma]
      exact ih

/-- **El representante fundamental existe.**  Si `(H, K)` tiene profundidad
`n >= 1`, entonces `mu^(n-1) (H, K)` esta en el dominio fundamental
`H' > 0`, `K' < 0`, `H' + 2 K' >= 0` y conserva la forma. -/
theorem orbita_fundamental_dominio (H K : Int) (n : Nat) (hn : 1 ≤ n)
    (h : EsProfundidad H K n) :
    0 < (reducirIter (n - 1) (H, K)).1 ∧
      (reducirIter (n - 1) (H, K)).2 < 0 ∧
      0 ≤ (reducirIter (n - 1) (H, K)).1 +
        2 * (reducirIter (n - 1) (H, K)).2 ∧
      normaPar (reducirIter (n - 1) (H, K)).1 (reducirIter (n - 1) (H, K)).2 =
        normaPar H K := by
  have hK : (reducirIter (n - 1) (H, K)).2 < 0 := by
    rw [reducirIter_snd]
    exact h.2 (n - 1) (by omega)
  have hsum : (reducirIter (n - 1) (H, K)).1 +
      2 * (reducirIter (n - 1) (H, K)).2 = eval H K n := by
    have hpaso := reducirIter_snd_succ H K (n - 1)
    have hs2 := reducirIter_snd H K ((n - 1) + 1)
    rw [hs2] at hpaso
    rw [← hpaso, show (n - 1) + 1 = n by omega]
  have hnext : 0 ≤ (reducirIter (n - 1) (H, K)).1 +
      2 * (reducirIter (n - 1) (H, K)).2 := by
    rw [hsum]; exact h.1
  have hpos : 0 < (reducirIter (n - 1) (H, K)).1 := by
    have hid : (reducirIter (n - 1) (H, K)).1 =
        eval H K n - 2 * eval H K (n - 1) := by
      have h2 : (reducirIter (n - 1) (H, K)).2 = eval H K (n - 1) :=
        reducirIter_snd H K (n - 1)
      rw [h2] at hsum
      omega
    have hneg : eval H K (n - 1) < 0 := h.2 (n - 1) (by omega)
    omega
  exact ⟨hpos, hK, hnext, reducirIter_conserva_forma H K (n - 1)⟩

/-- **El representante fundamental es unico.**  Si `mu^m (H, K)` cae en el
dominio fundamental y `(H, K)` tiene profundidad `n`, entonces `m = n - 1`. -/
theorem orbita_fundamental_unica (H K : Int) (n : Nat) (hn : 1 ≤ n)
    (h : EsProfundidad H K n) (m : Nat)
    (_h1 : 0 < (reducirIter m (H, K)).1)
    (h2 : (reducirIter m (H, K)).2 < 0)
    (h3 : 0 ≤ (reducirIter m (H, K)).1 + 2 * (reducirIter m (H, K)).2) :
    m = n - 1 := by
  have hK : K < 0 := by
    have h0 := h.2 0 (by omega)
    rwa [eval_cero] at h0
  have hKm : eval H K m < 0 := by
    rw [← reducirIter_snd]
    exact h2
  have hKm1 : 0 ≤ eval H K (m + 1) := by
    have hpaso := reducirIter_snd_succ H K m
    rw [reducirIter_snd] at hpaso
    rw [hpaso]
    exact h3
  by_cases hm : m < n
  · by_cases hmn : m + 1 = n
    · omega
    · exfalso
      have hlt : m + 1 < n := by omega
      have hneg := h.2 (m + 1) hlt
      omega
  · exfalso
    have hge : n ≤ m := by omega
    have hnonneg : 0 ≤ eval H K m := by
      rcases Nat.eq_or_lt_of_le hge with heq | hlt
      · rw [← heq]; exact h.1
      · exact eval_nonneg_de_menores H K hK m n hlt h.1
    omega

/-- **Dominio fundamental: existencia y unicidad.**  El conjunto de indices `m`
tales que `mu^m (H, K)` cae en `H > 0`, `K < 0`, `H + 2K >= 0` tiene un unico
elemento, `n - 1`. -/
theorem dominio_fundamental_unico (H K : Int) (n : Nat) (hn : 1 ≤ n)
    (h : EsProfundidad H K n) :
    ∃ m : Nat, (0 < (reducirIter m (H, K)).1 ∧
      (reducirIter m (H, K)).2 < 0 ∧
        0 ≤ (reducirIter m (H, K)).1 + 2 * (reducirIter m (H, K)).2) ∧
      ∀ m' : Nat, (0 < (reducirIter m' (H, K)).1 ∧
        (reducirIter m' (H, K)).2 < 0 ∧
          0 ≤ (reducirIter m' (H, K)).1 +
            2 * (reducirIter m' (H, K)).2) → m' = m := by
  obtain ⟨h1, h2, h3, -⟩ := orbita_fundamental_dominio H K n hn h
  refine ⟨n - 1, ⟨h1, h2, h3⟩, ?_⟩
  intro m hm
  exact orbita_fundamental_unica H K n hn h m hm.1 hm.2.1 hm.2.2

/-! ## 4. Multiplicatividad de la norma y obstruccion mod 3 -/

/-- La norma de `Z[sqrt(-3)]` es la forma de Eisenstein de la imagen por
`iota` en `Z[omega]`. -/
theorem normaO_iota (p : Int × Int) :
    normaO p = Q (iota p).1 (iota p).2 := by
  simp only [normaO, iota]
  exact (iota_norma p.1 p.2).symm

/-- **Identidad de Euler-Brahmagupta.**  La norma `u^2 + 3 v^2` es
multiplicativa en `Z[sqrt(-3)]`. -/
theorem normaO_mul (p q : Int × Int) :
    normaO (mulO p q) = normaO p * normaO q := by
  rw [normaO_iota, iota_mul, mulE_Q, ← normaO_iota p, ← normaO_iota q]

/-- Ningun cuadrado entero es `2 (mod 3)`. -/
theorem sq_mod_tres_ne_dos (u : Int) : u * u % 3 ≠ 2 := by
  have h0 : 0 ≤ u % 3 := Int.emod_nonneg u (by decide)
  have h1 : u % 3 < 3 := Int.emod_lt_of_pos u (by decide)
  have hm : u * u % 3 = (u % 3) * (u % 3) % 3 := by rw [Int.mul_emod]
  rw [hm]
  have hr : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases hr with h | h | h <;> rw [h] <;> decide

/-- **Obstruccion mod 3.**  Ningun elemento de `Z[sqrt(-3)]` tiene norma
`2 (mod 3)`: hay inercia total en los primos `p = 2 (mod 3)`. -/
theorem normaO_mod_tres_ne_dos (z : Int × Int) : normaO z % 3 ≠ 2 := by
  have h : normaO z % 3 = (z.1 * z.1) % 3 := by
    simp only [normaO]
    exact Int.add_mul_emod_self_left (z.1 * z.1) 3 (z.2 * z.2)
  rw [h]
  exact sq_mod_tres_ne_dos z.1

/-! ## 5. Cierre -/

/-- **Cierre de H64.**  Las tres piezas en un solo enunciado: la cota `7/2`
(con su corolario uniforme `5` para `H <= 600` y el testigo saturado), el
representante fundamental unico de la orbita de `mu = 2 + sqrt 3`, y la
multiplicatividad de la norma con la obstruccion mod 3. -/
theorem cierre_h64 :
    (∀ n : Nat, 1 ≤ n → 7 * (parMu n).1 ≤ 2 * (parMu (n + 1)).1) ∧
    (∀ n : Nat, 1 ≤ n →
        2 * (7 : Int) ^ (n - 1) ≤ (2 : Int) ^ (n - 1) * (parMu n).1) ∧
    (∀ H K : Int, 0 < H → H ≤ 600 → ∀ n : Nat, EsProfundidad H K n → n ≤ 5) ∧
    EsProfundidad 362 (-209) 5 ∧
    (∀ H K : Int, normaPar (reducirPaso H K).1 (reducirPaso H K).2 = normaPar H K) ∧
    (∀ H K : Int, ∀ n : Nat, 1 ≤ n → EsProfundidad H K n →
        ∃ m : Nat, (0 < (reducirIter m (H, K)).1 ∧
          (reducirIter m (H, K)).2 < 0 ∧
            0 ≤ (reducirIter m (H, K)).1 + 2 * (reducirIter m (H, K)).2) ∧
          ∀ m' : Nat, (0 < (reducirIter m' (H, K)).1 ∧
            (reducirIter m' (H, K)).2 < 0 ∧
              0 ≤ (reducirIter m' (H, K)).1 +
                2 * (reducirIter m' (H, K)).2) → m' = m) ∧
    (∀ p q : Int × Int, normaO (mulO p q) = normaO p * normaO q) ∧
    (∀ z : Int × Int, normaO z % 3 ≠ 2) := by
  refine ⟨parMu_razon_siete_medios, parMu_cota_siete_medios,
    profundidad_le_cinco_de_H_le_600, profundidad_saturada,
    reducirPaso_conserva_forma, dominio_fundamental_unico, normaO_mul,
    normaO_mod_tres_ne_dos⟩

end AsintoticaProfundidadYDominioFundamentalH64
