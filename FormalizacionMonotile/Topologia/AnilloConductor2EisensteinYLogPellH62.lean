/-
  H62: el anillo de conductor 2 y la profundidad en tiempo log-log.

  H61 cerro la profundidad efectiva de Pell-3: el signo de la evaluacion tiene
  un solo cruce y `profundidad` es `O(log H)`.  Este modulo da el paso
  estructural que faltaba y convierte la busqueda lineal en una busqueda
  binaria certificada:

  * **A (conductor 2).**  El anillo de enteros de `sqrt (-3)` es el subanillo
    `Z[sqrt(-3)]` de `Z[omega]` (`omega^2 = omega - 1`).  El embebimiento es
    `iota (u, v) = (u - v, 2 v)`, que envia `u + v sqrt(-3)` a
    `(u - v) + 2 v omega`; su imagen es exactamente el conjunto de pares con
    segunda coordenada par (indice 2).  `iota` respeta producto y suma, es
    inyectivo, y lleva la norma `u^2 + 3 v^2` a la forma de Eisenstein
    `Q a c = a^2 + a c + c^2`.  Las unidades de `Z[omega]` son las seis
    raices sextas; las que caen en la imagen son solo `+-1`, de donde el
    cociente de orden 3.  La rotacion de Wick de H60 es `iota` seguida de la
    unidad `omega^2 = (1, -1)`, y por eso su imagen es el otro subgrupo de
    indice 2, `{a = c (mod 2)}`.

  * **B (duplicacion de Pell).**  `parMu` se puede evaluar por duplicacion:
    `a_{2n} = 2 a_n^2 - 1`, `b_{2n} = 2 a_n b_n`, y la mitad impar por
    `parMu (2n+1) = mu * parMu (n)^2`.  De ahi `pellFast`, que calcula
    `(a_n, b_n)` con `O(log n)` multiplicaciones enteras y satisface
    `pellFast n = parMu n`.

  * **C (profundidad log-log).**  Como `2^n <= a_n <= H`, la profundidad vive
    en `[0, log2 H]`.  La busqueda binaria sobre ese intervalo converge en
    `log2 (log2 H) + 1` pasos; `profundidadRapida` usa exactamente ese
    combustible y devuelve el mismo indice que `profundidad`, con una
    certificacion de primer cruce (`buscarAux_spec_log`): el resultado es no
    negativo y todos los indices menores son negativos.

  Sin `sorry`, sin `admit`, sin `native_decide` y sin axiomas propios.
-/

import FormalizacionMonotile.Topologia.ProfundidadEfectivaPell3H61

set_option maxHeartbeats 1000000

namespace AnilloConductor2EisensteinYLogPellH62

open ProfundidadEfectivaPell3H61
open FraccionContinuaPell3WickEisensteinH60
open VentanaPell3ClasificacionOrbitaUnidadH56
open InflacionSpectreZ12EulerHodgeH35
open UnidadesPell3TorreConosMarkovH49
open Pell3CartanKillingSpectreH36
open GiroEstabilidadH21

/-! ## 1. Busqueda binaria generica -/

/-- Busqueda binaria sobre un predicado monotono.  `buscarAux P fuel lo hi`
devuelve el primer indice `k` de `[lo, hi]` con `P k`, siempre que exista y el
combustible alcance.  La recursion parte el intervalo por la mitad, de modo
que `log2 (hi - lo) + 1` pasos bastan. -/
def buscarAux (P : Nat → Prop) [DecidablePred P] : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi) / 2
        if P mid then buscarAux P fuel lo mid
        else buscarAux P fuel (mid + 1) hi
      else lo

/-- **Especificacion con combustible lineal.**  Si `hi - lo <= fuel`, el
resultado es el primer indice con `P`. -/
theorem buscarAux_spec (P : Nat → Prop) [DecidablePred P]
    (hm : ∀ a b : Nat, a ≤ b → P a → P b) :
    ∀ fuel lo hi, hi - lo ≤ fuel → lo ≤ hi → P hi →
      let r := buscarAux P fuel lo hi
      lo ≤ r ∧ r ≤ hi ∧ P r ∧ ∀ k : Nat, lo ≤ k → k < r → ¬ P k := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo hi hfuel hle hP
      have hEq : hi = lo := by omega
      subst hEq
      simp only [buscarAux]
      exact ⟨Nat.le_refl _, Nat.le_refl _, hP, by omega⟩
  | succ fuel ih =>
      intro lo hi hfuel hle hP
      simp only [buscarAux]
      split
      · rename_i hlt
        split
        · rename_i hmid
          have hmidge : lo ≤ (lo + hi) / 2 := by omega
          have hfuel' : (lo + hi) / 2 - lo ≤ fuel := by omega
          obtain ⟨h1, h2, h3, h4⟩ := ih lo ((lo + hi) / 2) hfuel' hmidge hmid
          exact ⟨h1, by omega, h3, h4⟩
        · rename_i hmid
          have hmidge : lo ≤ (lo + hi) / 2 := by omega
          have hfuel' : hi - ((lo + hi) / 2 + 1) ≤ fuel := by omega
          have hle' : (lo + hi) / 2 + 1 ≤ hi := by omega
          obtain ⟨h1, h2, h3, h4⟩ := ih ((lo + hi) / 2 + 1) hi hfuel' hle' hP
          refine ⟨by omega, h2, h3, ?_⟩
          intro k hk hkr
          by_cases hkm : k ≤ (lo + hi) / 2
          · intro hPk
            exact hmid (hm k ((lo + hi) / 2) hkm hPk)
          · exact h4 k (by omega) hkr
      · have hEq : hi = lo := by omega
        subst hEq
        exact ⟨Nat.le_refl _, Nat.le_refl _, hP, by omega⟩

/-- **Especificacion con combustible logaritmico.**  Basta `hi - lo < 2^fuel`:
cada paso parte el intervalo, asi que el numero de evaluaciones es el
logaritmo del rango. -/
theorem buscarAux_spec_log (P : Nat → Prop) [DecidablePred P]
    (hm : ∀ a b : Nat, a ≤ b → P a → P b) :
    ∀ fuel lo hi, hi - lo < 2 ^ fuel → lo ≤ hi → P hi →
      let r := buscarAux P fuel lo hi
      lo ≤ r ∧ r ≤ hi ∧ P r ∧ ∀ k : Nat, lo ≤ k → k < r → ¬ P k := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo hi hlt hle hP
      have hEq : hi = lo := by omega
      subst hEq
      simp only [buscarAux]
      exact ⟨Nat.le_refl _, Nat.le_refl _, hP, by omega⟩
  | succ fuel ih =>
      intro lo hi hlt hle hP
      simp only [buscarAux]
      split
      · rename_i hlt2
        split
        · rename_i hmid
          have hpow : (2 : Nat) ^ (fuel + 1) = 2 * 2 ^ fuel := by
            rw [Nat.pow_succ]; omega
          have hmidge : lo ≤ (lo + hi) / 2 := by omega
          have hrange : (lo + hi) / 2 - lo < 2 ^ fuel := by omega
          obtain ⟨h1, h2, h3, h4⟩ := ih lo ((lo + hi) / 2) hrange hmidge hmid
          exact ⟨h1, by omega, h3, h4⟩
        · rename_i hmid
          have hpow : (2 : Nat) ^ (fuel + 1) = 2 * 2 ^ fuel := by
            rw [Nat.pow_succ]; omega
          have hmidge : lo ≤ (lo + hi) / 2 := by omega
          have hmidlt : (lo + hi) / 2 < hi := by omega
          have hrange : hi - ((lo + hi) / 2 + 1) < 2 ^ fuel := by omega
          have hle' : (lo + hi) / 2 + 1 ≤ hi := by omega
          obtain ⟨h1, h2, h3, h4⟩ := ih ((lo + hi) / 2 + 1) hi hrange hle' hP
          refine ⟨by omega, h2, h3, ?_⟩
          intro k hk hkr
          by_cases hkm : k ≤ (lo + hi) / 2
          · intro hPk
            exact hmid (hm k ((lo + hi) / 2) hkm hPk)
          · exact h4 k (by omega) hkr
      · rename_i hge
        have hEq : hi = lo := by omega
        subst hEq
        exact ⟨Nat.le_refl _, Nat.le_refl _, hP, by omega⟩

/-- Version empaquetada sobre `[lo, hi]` con combustible `hi - lo`. -/
def buscar (P : Nat → Prop) [DecidablePred P] (lo hi : Nat) : Nat :=
  buscarAux P (hi - lo) lo hi

/-- Especificacion de `buscar`. -/
theorem buscar_spec (P : Nat → Prop) [DecidablePred P]
    (hm : ∀ a b : Nat, a ≤ b → P a → P b) (lo hi : Nat) (hle : lo ≤ hi)
    (hP : P hi) :
    let r := buscar P lo hi
    lo ≤ r ∧ r ≤ hi ∧ P r ∧ ∀ k : Nat, lo ≤ k → k < r → ¬ P k := by
  exact buscarAux_spec P hm (hi - lo) lo hi (by omega) hle hP

/-- El resultado de la busqueda es el primero: ningun testigo anterior puede
existir. -/
theorem buscarAux_es_primero (P : Nat → Prop) [DecidablePred P]
    (hm : ∀ a b : Nat, a ≤ b → P a → P b) (fuel lo hi : Nat)
    (hrange : hi - lo < 2 ^ fuel) (hle : lo ≤ hi) (hP : P hi)
    (n : Nat) (hn : P n) (hnlo : lo ≤ n) :
    buscarAux P fuel lo hi ≤ n := by
  obtain ⟨_, _, _, hleast⟩ := buscarAux_spec_log P hm fuel lo hi hrange hle hP
  by_cases h : n < buscarAux P fuel lo hi
  · exact absurd hn (hleast n hnlo h)
  · omega

/-! ## 2. Duplicacion de Pell y evaluacion rapida -/

/-- **Formula de duplicacion.**  `parMu (2 m)` se calcula con dos productos a
partir de `parMu m`; el termino `2 a^2 - 1` viene de la identidad de Pell. -/
theorem parMu_doble (m : Nat) :
    parMu (2 * m) =
      (2 * ((parMu m).1 * (parMu m).1) - 1,
        2 * ((parMu m).1 * (parMu m).2)) := by
  have h := parMu_mulPar m m
  have hnorm := pell3_invariante_inflacion m
  have hmul : mulPar (parMu m) (parMu m) =
      ((parMu m).1 * (parMu m).1 + 3 * ((parMu m).2 * (parMu m).2),
        (parMu m).1 * (parMu m).2 + (parMu m).2 * (parMu m).1) := rfl
  rw [hmul] at h
  have h1 : (parMu (m + m)).1 = 2 * ((parMu m).1 * (parMu m).1) - 1 := by
    have hf := congrArg Prod.fst h
    simp only at hf
    omega
  have h2 : (parMu (m + m)).2 = 2 * ((parMu m).1 * (parMu m).2) := by
    have hf := congrArg Prod.snd h
    simp only at hf
    rw [Int.mul_comm (parMu m).2 (parMu m).1] at hf
    omega
  rw [show 2 * m = m + m by omega]
  exact Prod.ext h1 h2

/-- `pellFast n` evalua `(a_n, b_n)` por duplicacion: `O(log n)`
multiplicaciones. -/
def pellFast (n : Nat) : Int × Int :=
  if _h : n = 0 then (1, 0)
  else
    let p := pellFast (n / 2)
    let a := p.1
    let b := p.2
    let a2 := 2 * (a * a) - 1
    let b2 := 2 * (a * b)
    if n % 2 = 0 then (a2, b2)
    else (2 * a2 + 3 * b2, a2 + 2 * b2)
termination_by n
decreasing_by
  omega

/-- **Correccion de la duplicacion.**  `pellFast` coincide con `parMu`. -/
theorem pellFast_eq (n : Nat) : pellFast n = parMu n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rw [pellFast]
      split
      · rename_i hn
        subst hn
        rfl
      · rename_i hn
        have hhalf : n / 2 < n := by omega
        rw [ih (n / 2) hhalf]
        split
        · rename_i heven
          have h2 : n = 2 * (n / 2) := by omega
          have hpar : parMu n =
              (2 * ((parMu (n / 2)).1 * (parMu (n / 2)).1) - 1,
                2 * ((parMu (n / 2)).1 * (parMu (n / 2)).2)) := by
            exact (congrArg parMu h2).trans (parMu_doble (n / 2))
          rw [hpar]
        · rename_i hodd
          have h2 : n = 2 * (n / 2) + 1 := by omega
          have hpar : parMu n =
              (2 * (2 * ((parMu (n / 2)).1 * (parMu (n / 2)).1) - 1) +
                  3 * (2 * ((parMu (n / 2)).1 * (parMu (n / 2)).2)),
                (2 * ((parMu (n / 2)).1 * (parMu (n / 2)).1) - 1) +
                  2 * (2 * ((parMu (n / 2)).1 * (parMu (n / 2)).2))) := by
            have hstep : parMu (2 * (n / 2) + 1) =
                (2 * (2 * ((parMu (n / 2)).1 * (parMu (n / 2)).1) - 1) +
                    3 * (2 * ((parMu (n / 2)).1 * (parMu (n / 2)).2)),
                  (2 * ((parMu (n / 2)).1 * (parMu (n / 2)).1) - 1) +
                    2 * (2 * ((parMu (n / 2)).1 * (parMu (n / 2)).2))) := by
              rw [parMu_succ, parMu_doble]
            exact (congrArg parMu h2).trans hstep
          rw [hpar]

/-- Evaluacion de la `H`-caja usando la duplicacion. -/
def evalRapida (H K : Int) (n : Nat) : Int :=
  H * (pellFast n).2 + K * (pellFast n).1

/-- `evalRapida` es exactamente `eval`. -/
theorem evalRapida_eq (H K : Int) (n : Nat) : evalRapida H K n = eval H K n := by
  simp only [evalRapida, eval, pellFast_eq]

/-! ## 3. Anillo de conductor 2: `Z[sqrt(-3)]` dentro de `Z[omega]` -/

/-- Producto en `Z[sqrt(-3)]`, escrito en coordenadas `u + v sqrt(-3)`. -/
def mulO (p q : Int × Int) : Int × Int :=
  (p.1 * q.1 - 3 * (p.2 * q.2), p.1 * q.2 + p.2 * q.1)

/-- Norma en `Z[sqrt(-3)]`: `u^2 + 3 v^2`. -/
def normaO (p : Int × Int) : Int := p.1 * p.1 + 3 * (p.2 * p.2)

/-- Producto en `Z[omega]` con `omega^2 = omega - 1`; la coordenada segunda
del producto lleva el termino `+ c c'`. -/
def mulE (p q : Int × Int) : Int × Int :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1 + p.2 * q.2)

/-- Embebimiento `Z[sqrt(-3)] -> Z[omega]`: `u + v sqrt(-3)` va a
`(u - v) + 2 v omega`. -/
def iota (p : Int × Int) : Int × Int := (p.1 - p.2, 2 * p.2)

/-- La forma de Eisenstein de la imagen es la norma de `Z[sqrt(-3)]`. -/
theorem iota_norma (u v : Int) :
    Q (u - v) (2 * v) = u * u + 3 * (v * v) := by
  simp only [Q]; grind

/-- La forma de Eisenstein es multiplicativa. -/
theorem mulE_Q (p q : Int × Int) :
    Q (mulE p q).1 (mulE p q).2 = Q p.1 p.2 * Q q.1 q.2 := by
  simp only [mulE, Q]; grind

/-- `iota` manda la unidad `1` a la unidad `1`. -/
theorem iota_uno : iota (1, 0) = (1, 0) := by decide

/-- **`iota` es un homomorfismo de anillos.** -/
theorem iota_mul (p q : Int × Int) :
    iota (mulO p q) = mulE (iota p) (iota q) := by
  simp only [iota, mulO, mulE]
  exact Prod.ext (by grind) (by grind)

/-- **`iota` es inyectiva.** -/
theorem iota_inyectiva (p q : Int × Int) (h : iota p = iota q) : p = q := by
  simp only [iota] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  exact Prod.ext (by omega) (by omega)

/-- **Imagen de `iota`.**  Un par `(a, c)` esta en la imagen exactamente
cuando `c` es par: el subanillo tiene indice 2. -/
theorem iota_imagen_iff (a c : Int) :
    (∃ u v : Int, iota (u, v) = (a, c)) ↔ ∃ v : Int, c = 2 * v := by
  constructor
  · rintro ⟨u, v, h⟩
    have h2 := congrArg Prod.snd h
    simp only [iota] at h2
    exact ⟨v, h2.symm⟩
  · rintro ⟨v, rfl⟩
    refine ⟨a + v, v, ?_⟩
    simp only [iota]
    exact Prod.ext (by omega) rfl

/-- **Unidades de `Z[omega]`.**  `Q a c = 1` tiene exactamente las seis
raices sextas de la unidad. -/
theorem Q_unidades (a c : Int) :
    Q a c = 1 ↔
      (a = 1 ∧ c = 0) ∨ (a = -1 ∧ c = 0) ∨
      (a = 0 ∧ c = 1) ∨ (a = -1 ∧ c = 1) ∨
      (a = 1 ∧ c = -1) ∨ (a = 0 ∧ c = -1) := by
  have h4 : 4 * Q a c = (2 * a + c) * (2 * a + c) + 3 * (c * c) := Q_cuatro a c
  constructor
  · intro h
    have h4' : (2 * a + c) * (2 * a + c) + 3 * (c * c) = 4 := by omega
    have hu := unidades_norma_cuatro (2 * a + c) c
    rcases hu.mp h4' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h2⟩))))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- **Unidades dentro de la imagen.**  De las seis unidades de `Z[omega]`,
solo `+-1` caen en `Z[sqrt(-3)]`; el cociente tiene orden `6 / 2 = 3`. -/
theorem unidad_imagen_paridad (a c : Int) (h : Q a c = 1) :
    (∃ v : Int, c = 2 * v) ↔ c = 0 := by
  rcases (Q_unidades a c).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨0, rfl⟩⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨0, rfl⟩⟩
  · constructor
    · rintro ⟨x, hx⟩; omega
    · intro hc; omega
  · constructor
    · rintro ⟨x, hx⟩; omega
    · intro hc; omega
  · constructor
    · rintro ⟨x, hx⟩; omega
    · intro hc; omega
  · constructor
    · rintro ⟨x, hx⟩; omega
    · intro hc; omega

/-- **Relacion con la rotacion de Wick.**  La rotacion `(u, v) -> (u+v, v-u)`
de H60 es `iota` seguida de la unidad `omega^2 = (1, -1)`. -/
theorem iota_wick (u v : Int) :
    mulE (iota (u, v)) (1, -1) = (u + v, v - u) := by
  simp only [iota, mulE]
  exact Prod.ext (by grind) (by grind)

/-- La rotacion de Wick conserva la norma de Eisenstein. -/
theorem Q_mulE_wick (u v : Int) : Q (u + v) (v - u) = Q (u - v) (2 * v) := by
  simp only [Q]; grind

/-! ## 4. Profundidad en tiempo log-log -/

/-- La profundidad no supera `log2 H`: es la cota de escala de H61 leida como
numero de bits. -/
theorem profundidad_le_log2 (H K : Int) (hH : 0 < H) (n : Nat)
    (hd : EsProfundidad H K n) : n ≤ H.toNat.log2 := by
  have h := profundidad_dos_pow_le H K hH n hd
  have hcast : (2 : Int) ^ n = ((2 ^ n : Nat) : Int) :=
    (Int.natCast_pow 2 n).symm
  have h2 : ((2 ^ n : Nat) : Int) ≤ H := by rw [← hcast]; exact h
  have hnat : (2 ^ n : Nat) ≤ H.toNat := Int.toNat_le_toNat h2
  have hpos : H.toNat ≠ 0 := by omega
  exact (Nat.le_log2 hpos).mpr hnat

/-- **Profundidad en tiempo log-log.**  La busqueda binaria sobre
`[0, log2 H]` con combustible `log2 (log2 H) + 1` certifica la profundidad:
es el primer indice no negativo. -/
def profundidadRapida (H K : Int) : Nat :=
  buscarAux (fun m => 0 ≤ evalRapida H K m)
    ((H.toNat.log2).log2 + 1) 0 H.toNat.log2

/-- **Correccion de `profundidadRapida`.**  Bajo `H > 0` y `K < 0`, coincide
con la profundidad de H60/H61. -/
theorem profundidadRapida_eq_profundidad (H K : Int) (n : Nat)
    (hH : 0 < H) (hK : K < 0) (hd : EsProfundidad H K n) :
    profundidadRapida H K = n := by
  unfold profundidadRapida
  let hi := H.toNat.log2
  let fuel := hi.log2 + 1
  change buscarAux (fun m => 0 ≤ evalRapida H K m) fuel 0 hi = n
  have hnle : n ≤ hi := profundidad_le_log2 H K hH n hd
  have hrange : hi - 0 < 2 ^ fuel := by
    have := Nat.lt_log2_self (n := hi)
    simp only [fuel]
    omega
  have hmono : ∀ a b : Nat, a ≤ b →
      (fun m => 0 ≤ evalRapida H K m) a → (fun m => 0 ≤ evalRapida H K m) b := by
    intro a b hab ha
    rcases Nat.eq_or_lt_of_le hab with heq | hlt
    · subst heq; exact ha
    · rw [evalRapida_eq] at ha ⊢
      exact eval_nonneg_de_menores H K hK b a hlt ha
  have hPn : (fun m => 0 ≤ evalRapida H K m) n := by
    show 0 ≤ evalRapida H K n
    rw [evalRapida_eq]; exact hd.1
  have hPhi : (fun m => 0 ≤ evalRapida H K m) hi :=
    hmono n hi hnle hPn
  have hprim := buscarAux_es_primero (fun m => 0 ≤ evalRapida H K m) hmono
    fuel 0 hi hrange (by omega) hPhi n hPn (by omega)
  obtain ⟨_, _, hPr, _⟩ := buscarAux_spec_log (fun m => 0 ≤ evalRapida H K m) hmono
    fuel 0 hi hrange (by omega) hPhi
  have hPr' : 0 ≤ eval H K (buscarAux (fun m => 0 ≤ evalRapida H K m) fuel 0 hi) := by
    rw [← evalRapida_eq]; exact hPr
  by_cases hlt : buscarAux (fun m => 0 ≤ evalRapida H K m) fuel 0 hi < n
  · have h1 : eval H K (buscarAux (fun m => 0 ≤ evalRapida H K m) fuel 0 hi) < 0 :=
      hd.2 _ hlt
    exact absurd h1 (Int.not_lt.mpr hPr')
  · have hle : buscarAux (fun m => 0 ≤ evalRapida H K m) fuel 0 hi ≤ n := hprim
    omega

#print axioms buscarAux_spec
#print axioms buscarAux_spec_log
#print axioms buscar_spec
#print axioms buscarAux_es_primero
#print axioms parMu_doble
#print axioms pellFast_eq
#print axioms evalRapida_eq
#print axioms iota_norma
#print axioms mulE_Q
#print axioms iota_uno
#print axioms iota_mul
#print axioms iota_inyectiva
#print axioms iota_imagen_iff
#print axioms Q_unidades
#print axioms unidad_imagen_paridad
#print axioms iota_wick
#print axioms Q_mulE_wick
#print axioms profundidad_le_log2
#print axioms profundidadRapida_eq_profundidad

end AnilloConductor2EisensteinYLogPellH62
