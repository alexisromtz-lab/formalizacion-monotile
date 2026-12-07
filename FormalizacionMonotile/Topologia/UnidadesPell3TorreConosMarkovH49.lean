import FormalizacionMonotile.Topologia.GeneradorHiperbolicoSpectreExactaConoCatalanPellH47

/-!
# UnidadesPell3TorreConosMarkovH49

H48 cerro la simetria generacional `M_Spec^{+-n}`, la escision del cono y las
congruencias de Pell-3.  H49 vuelve a la estructura multiplicativa del anillo
`Z[sqrt 3]` y completa la teoria de sus unidades:

* **Algebra de pares.**  El producto `(a,b)(c,d) = (ac+3bd, ad+bc)` y la
  norma `N(a,b) = a^2 - 3 b^2` son multiplicativos; `mu = (2,1)` tiene norma
  uno e inversa `(2,-1)`, y `mu^n = (a_n,b_n)` coincide con `parMu n`.
* **Descenso y clasificacion.**  Toda solucion de `x^2 - 3 y^2 = 1` con
  `x > 0` e `y >= 0` se obtiene por descenso iterado desde `(1,0)`:
  `x' = 2x - 3y`, `y' = 2y - x` conserva la norma, mantiene `x' > 0`,
  `y' >= 0` y decrece estrictamente `x' < x`.  Por induccion fuerte en `x`,
  el conjunto de soluciones es exactamente la imagen de `parMu`.
* **Invariantes de Markov y Vieta.**  Las parejas consecutivas satisfacen
  `a_n^2 + a_{n+1}^2 - 4 a_n a_{n+1} = -3` y
  `b_n^2 + b_{n+1}^2 - 4 b_n b_{n+1} = 1`; ademas
  `a_n + a_{n+2} = 4 a_{n+1}`, `a_n a_{n+2} = a_{n+1}^2 + 3` y las analogas
  para `b`, con `b_n b_{n+2} = b_{n+1}^2 - 1`.
* **Coprimalidad.**  `gcd(a_n,b_n) = 1`, porque cualquier divisor comun
  divide a `a_n^2 - 3 b_n^2 = 1`.
* **Divisibilidad fuerte finita.**  El certificado `decide` verifica
  `gcd(b_m,b_n) = b_{gcd(m,n)}` para `0 <= m,n < 13`; no se extrapola fuera
  de ese rango.
* **Cono de la identidad.**  Sobre el complejo trivial, el cono de la
  aplicacion identidad es aciclico y por tanto un cuasi-isomorfismo, lo que
  fija el eslabon base de la torre de conos.

Todo es aritmetica exacta sobre `Int`; sin `sorry`, sin `native_decide`, sin
Mathlib y sin axiomas propios.
-/

namespace UnidadesPell3TorreConosMarkovH49

set_option maxHeartbeats 1000000

open InflacionSpectreZ12EulerHodgeH35
open Pell3CartanKillingSpectreH36
open DiedralD12ConectorConoAdicionSpectreH41
open CentralizadorSpectreSucesionConoPellH42
open CayleyHamiltonSpectreNaturalidadConoPellH43
open GeneradorHiperbolicoSpectreExactaConoCatalanPellH47
open UnificacionMaestraH40

/-! ## 1. Algebra de pares de `Z[sqrt 3]` -/

def mulPar (p q : Int × Int) : Int × Int :=
  (p.1 * q.1 + 3 * (p.2 * q.2), p.1 * q.2 + p.2 * q.1)

def normaPar (p : Int × Int) : Int :=
  p.1 * p.1 - 3 * (p.2 * p.2)

def muPar : Int × Int := (2, 1)

def inversaMuPar : Int × Int := (2, -1)

theorem mulPar_cero_izq (q : Int × Int) : mulPar (0, 0) q = (0, 0) := by
  simp [mulPar]

theorem mulPar_cero_der (p : Int × Int) : mulPar p (0, 0) = (0, 0) := by
  simp [mulPar]

theorem mulPar_uno_izq (q : Int × Int) : mulPar (1, 0) q = q := by
  simp [mulPar]

theorem mulPar_uno_der (p : Int × Int) : mulPar p (1, 0) = p := by
  simp [mulPar]

theorem mulPar_conmutativo (p q : Int × Int) :
    mulPar p q = mulPar q p := by
  simp [mulPar]
  constructor <;> grind

theorem mulPar_asociativo (p q r : Int × Int) :
    mulPar (mulPar p q) r = mulPar p (mulPar q r) := by
  simp [mulPar]
  constructor <;> grind

theorem normaPar_mul (p q : Int × Int) :
    normaPar (mulPar p q) = normaPar p * normaPar q := by
  simp [normaPar, mulPar]
  grind

theorem normaPar_mu : normaPar muPar = 1 := by decide

theorem normaPar_inversa : normaPar inversaMuPar = 1 := by decide

theorem mulPar_mu_inversa : mulPar muPar inversaMuPar = (1, 0) := by
  decide

theorem mulPar_inversa_mu : mulPar inversaMuPar muPar = (1, 0) := by
  decide

theorem normaPar_parMu (n : Nat) : normaPar (parMu n) = 1 :=
  pell3_invariante_inflacion n

def potPar (p : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => mulPar (potPar p n) p

theorem potPar_cero (p : Int × Int) : potPar p 0 = (1, 0) := rfl

theorem potPar_succ (p : Int × Int) (n : Nat) :
    potPar p (n + 1) = mulPar (potPar p n) p := rfl

theorem parMu_mulPar (m n : Nat) :
    mulPar (parMu m) (parMu n) = parMu (m + n) := by
  have h := pell_adicion m n
  simp only [mulPar]
  exact Prod.ext h.1.symm h.2.symm

theorem potPar_mu (n : Nat) : potPar muPar n = parMu n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show mulPar (potPar muPar n) muPar = parMu (n + 1)
      rw [ih]
      have hmu : muPar = parMu 1 := rfl
      rw [hmu, parMu_mulPar]

theorem parMu_norma_multiplicativa (m n : Nat) :
    normaPar (parMu (m + n)) = normaPar (parMu m) * normaPar (parMu n) := by
  rw [← parMu_mulPar, normaPar_mul]

/-! ## 2. Descenso de Pell-3 -/

theorem cuadrado_no_negativo (y : Int) : 0 ≤ y * y := by
  cases Int.le_total 0 y with
  | inl h => exact Int.mul_nonneg h h
  | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem cuadrado_positivo (y : Int) (hy : y ≠ 0) : 0 < y * y := by
  cases Int.lt_or_gt_of_ne hy with
  | inl h => exact Int.mul_pos_of_neg_of_neg h h
  | inr h => exact Int.mul_pos h h

def descensoPar (p : Int × Int) : Int × Int :=
  (2 * p.1 - 3 * p.2, 2 * p.2 - p.1)

theorem descensoPar_aplicado (x y : Int) :
    descensoPar (x, y) = (2 * x - 3 * y, 2 * y - x) := rfl

theorem descensoPar_mulPar (p : Int × Int) :
    descensoPar p = mulPar p inversaMuPar := by
  simp [descensoPar, mulPar, inversaMuPar]
  constructor <;> grind

theorem descenso_norma (x y : Int)
    (h : x * x - 3 * (y * y) = 1) :
    (2 * x - 3 * y) * (2 * x - 3 * y) -
      3 * ((2 * y - x) * (2 * y - x)) = 1 := by
  have h1 : (2 * x - 3 * y) * (2 * x - 3 * y) =
      4 * (x * x) - 12 * (x * y) + 9 * (y * y) := by grind
  have h2 : (2 * y - x) * (2 * y - x) =
      4 * (y * y) - 4 * (x * y) + x * x := by grind
  rw [h1, h2]
  grind

theorem descenso_fst_pos (x y : Int)
    (h : x * x - 3 * (y * y) = 1) (hx : 0 < x) (hy : 1 ≤ y) :
    0 < 2 * x - 3 * y := by
  have h4 : (2 * x - 3 * y) * (2 * x + 3 * y) = 3 * (y * y) + 4 := by
    grind
  have hprod : 0 < (2 * x - 3 * y) * (2 * x + 3 * y) := by
    rw [h4]
    have hyy : 0 ≤ y * y := cuadrado_no_negativo y
    omega
  have hfac : 0 < 2 * x + 3 * y := by omega
  exact Int.pos_of_mul_pos_left hprod hfac

theorem descenso_snd_nonneg (x y : Int)
    (h : x * x - 3 * (y * y) = 1) (hx : 0 < x) (hy : 1 ≤ y) :
    0 ≤ 2 * y - x := by
  have h4 : (2 * y - x) * (2 * y + x) = y * y - 1 := by grind
  have hprod : 0 ≤ (2 * y - x) * (2 * y + x) := by
    rw [h4]
    have hyy : 1 ≤ y * y := by
      have := Int.mul_le_mul hy hy
        (by omega : (0 : Int) ≤ 1) (by omega : (0 : Int) ≤ y)
      simpa using this
    omega
  have hfac : 0 < 2 * y + x := by omega
  exact Int.le_of_not_gt (by
    intro hneg
    have hnegprod : (2 * y - x) * (2 * y + x) < 0 :=
      Int.mul_neg_of_neg_of_pos hneg hfac
    omega)

theorem descenso_fst_lt (x y : Int)
    (h : x * x - 3 * (y * y) = 1) (hx : 0 < x) (hy : 1 ≤ y) :
    2 * x - 3 * y < x := by
  have h4 : (3 * y - x) * (3 * y + x) = 6 * (y * y) - 1 := by grind
  have hprod : 0 < (3 * y - x) * (3 * y + x) := by
    rw [h4]
    have hyy : 1 ≤ y * y := by
      have := Int.mul_le_mul hy hy
        (by omega : (0 : Int) ≤ 1) (by omega : (0 : Int) ≤ y)
      simpa using this
    omega
  have hfac : 0 < 3 * y + x := by omega
  have hlt : 0 < 3 * y - x := Int.pos_of_mul_pos_left hprod hfac
  omega

theorem descenso_parMu (n : Nat) :
    descensoPar (parMu (n + 1)) = parMu n := by
  rw [descensoPar, parMu_succ]
  exact Prod.ext (by omega) (by omega)

theorem clasificacion_pell3 :
    ∀ x y : Int, 0 < x → 0 ≤ y → x * x - 3 * (y * y) = 1 →
      ∃ n : Nat, parMu n = (x, y) := by
  have key : ∀ k : Nat, ∀ x y : Int, x.toNat = k → 0 < x → 0 ≤ y →
      x * x - 3 * (y * y) = 1 → ∃ n : Nat, parMu n = (x, y) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro x y hk hx hy h
        by_cases hy0 : y = 0
        · subst hy0
          have hx1 : x = 1 := by
            have hx2 : x * x = 1 := by grind
            exact Int.eq_one_of_mul_eq_one_right (Int.le_of_lt hx) hx2
          exact ⟨0, by rw [hx1]; rfl⟩
        · have hy1 : 1 ≤ y := by omega
          have hx'pos : 0 < 2 * x - 3 * y :=
            descenso_fst_pos x y h hx hy1
          have hy'nonneg : 0 ≤ 2 * y - x :=
            descenso_snd_nonneg x y h hx hy1
          have hx'lt : 2 * x - 3 * y < x :=
            descenso_fst_lt x y h hx hy1
          have hnorm : (2 * x - 3 * y) * (2 * x - 3 * y) -
              3 * ((2 * y - x) * (2 * y - x)) = 1 :=
            descenso_norma x y h
          have hklt : (2 * x - 3 * y).toNat < k := by
            rw [← hk]
            have hxcast : (x.toNat : Int) = x :=
              Int.toNat_of_nonneg (Int.le_of_lt hx)
            have hx'cast : ((2 * x - 3 * y).toNat : Int) = 2 * x - 3 * y :=
              Int.toNat_of_nonneg (Int.le_of_lt hx'pos)
            have : ((2 * x - 3 * y).toNat : Int) < (x.toNat : Int) := by
              rw [hx'cast, hxcast]
              exact hx'lt
            exact Int.ofNat_lt.mp this
          obtain ⟨n, hn⟩ := ih (2 * x - 3 * y).toNat hklt
            (2 * x - 3 * y) (2 * y - x) rfl hx'pos hy'nonneg hnorm
          refine ⟨n + 1, ?_⟩
          have hrec : (x, y) = mulPar (2 * x - 3 * y, 2 * y - x) muPar := by
            simp [mulPar, muPar]
            constructor <;> omega
          rw [hrec, ← hn]
          have hmu : muPar = parMu 1 := rfl
          rw [hmu, parMu_mulPar]
  intro x y hx hy h
  exact key x.toNat x y rfl hx hy h

/-! ## 3. Invariantes de Markov y Vieta -/

theorem markov_a (n : Nat) :
    (parMu n).1 * (parMu n).1 +
      (parMu (n + 1)).1 * (parMu (n + 1)).1 -
      4 * ((parMu n).1 * (parMu (n + 1)).1) = -3 := by
  rw [parMu_succ]
  have h := pell3_invariante_inflacion n
  have h1 : (2 * (parMu n).1 + 3 * (parMu n).2) *
        (2 * (parMu n).1 + 3 * (parMu n).2) =
      4 * ((parMu n).1 * (parMu n).1) +
        12 * ((parMu n).1 * (parMu n).2) +
        9 * ((parMu n).2 * (parMu n).2) := by grind
  have h2 : 4 * ((parMu n).1 * (2 * (parMu n).1 + 3 * (parMu n).2)) =
      8 * ((parMu n).1 * (parMu n).1) +
        12 * ((parMu n).1 * (parMu n).2) := by grind
  rw [h1, h2]
  omega

theorem markov_b (n : Nat) :
    (parMu n).2 * (parMu n).2 +
      (parMu (n + 1)).2 * (parMu (n + 1)).2 -
      4 * ((parMu n).2 * (parMu (n + 1)).2) = 1 := by
  rw [parMu_succ]
  have h := pell3_invariante_inflacion n
  have h1 : ((parMu n).1 + 2 * (parMu n).2) *
        ((parMu n).1 + 2 * (parMu n).2) =
      (parMu n).1 * (parMu n).1 +
        4 * ((parMu n).1 * (parMu n).2) +
        4 * ((parMu n).2 * (parMu n).2) := by grind
  have h2 : 4 * ((parMu n).2 * ((parMu n).1 + 2 * (parMu n).2)) =
      4 * ((parMu n).1 * (parMu n).2) +
        8 * ((parMu n).2 * (parMu n).2) := by grind
  rw [h1, h2]
  omega

theorem vieta_suma_a (n : Nat) :
    (parMu n).1 + (parMu (n + 2)).1 = 4 * (parMu (n + 1)).1 := by
  rw [parMu_dos_pasos]
  omega

theorem vieta_suma_b (n : Nat) :
    (parMu n).2 + (parMu (n + 2)).2 = 4 * (parMu (n + 1)).2 := by
  rw [parMu_dos_pasos]
  omega

theorem vieta_producto_a (n : Nat) :
    (parMu n).1 * (parMu (n + 2)).1 =
      (parMu (n + 1)).1 * (parMu (n + 1)).1 + 3 := by
  rw [parMu_dos_pasos]
  have h := markov_a n
  have he : (parMu n).1 * (4 * (parMu (n + 1)).1 - (parMu n).1) =
      4 * ((parMu n).1 * (parMu (n + 1)).1) -
        (parMu n).1 * (parMu n).1 := by grind
  rw [he]
  omega

theorem vieta_producto_b (n : Nat) :
    (parMu n).2 * (parMu (n + 2)).2 =
      (parMu (n + 1)).2 * (parMu (n + 1)).2 - 1 := by
  rw [parMu_dos_pasos]
  have h := markov_b n
  have he : (parMu n).2 * (4 * (parMu (n + 1)).2 - (parMu n).2) =
      4 * ((parMu n).2 * (parMu (n + 1)).2) -
        (parMu n).2 * (parMu n).2 := by grind
  rw [he]
  omega

/-! ## 4. Coprimalidad de las coordenadas -/

theorem gcd_pell3 (n : Nat) :
    Int.gcd (parMu n).1 (parMu n).2 = 1 := by
  have hleft := Int.gcd_dvd_left (parMu n).1 (parMu n).2
  have hright := Int.gcd_dvd_right (parMu n).1 (parMu n).2
  have hnorm := pell3_invariante_inflacion n
  have hdvd : (Int.gcd (parMu n).1 (parMu n).2 : Int) ∣ (1 : Int) := by
    obtain ⟨ka, hka⟩ := hleft
    obtain ⟨kb, hkb⟩ := hright
    refine ⟨ka * (parMu n).1 - 3 * (kb * (parMu n).2), ?_⟩
    rw [← hnorm, hka, hkb]
    grind
  exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd)

/-! ## 5. Divisibilidad fuerte en rango finito -/

theorem gcd_escalas_pell3_finito :
    (List.range 13).all (fun m => (List.range 13).all (fun n =>
      Int.gcd (parMu m).2 (parMu n).2 == (parMu (Nat.gcd m n)).2)) = true := by
  decide

theorem gcd_escalas_pell3_rango (m n : Nat) (hm : m < 13) (hn : n < 13) :
    Int.gcd (parMu m).2 (parMu n).2 = (parMu (Nat.gcd m n)).2 := by
  have h1 := (List.all_eq_true.mp gcd_escalas_pell3_finito) m
    (List.mem_range.mpr hm)
  have h2 := (List.all_eq_true.mp h1) n (List.mem_range.mpr hn)
  simpa using h2

/-! ## 6. Cono de la identidad y estabilidad de la torre -/

def complejoTrivial : Complejo3Int where
  d1 := fun _ => 0
  d2 := fun _ => 0
  d1_add := by intro x y; rfl
  d2_add := by intro x y; rfl
  d1_d2 := by intro x; rfl

def identidadCadena :
    AplicacionCadena3 complejoTrivial complejoTrivial where
  f0 := fun x => x
  f1 := fun x => x
  f2 := fun x => x
  f0_add := by intro x y; rfl
  f1_add := by intro x y; rfl
  f2_add := by intro x y; rfl
  f0_d1 := by intro x; rfl
  f1_d2 := by intro x; rfl

theorem cono_identidad_d1 (p : Int × Int) :
    DiedralD12ConectorConoAdicionSpectreH41.conoD1
      complejoTrivial complejoTrivial identidadCadena p = p.2 := by
  simp [DiedralD12ConectorConoAdicionSpectreH41.conoD1,
        complejoTrivial, identidadCadena]

theorem cono_identidad_d2 (p : Int × Int) :
    DiedralD12ConectorConoAdicionSpectreH41.conoD2
      complejoTrivial complejoTrivial identidadCadena p = (p.2, 0) := by
  simp [DiedralD12ConectorConoAdicionSpectreH41.conoD2,
        complejoTrivial, identidadCadena]

theorem cono_identidad_d3 (x : Int) :
    DiedralD12ConectorConoAdicionSpectreH41.conoD3
      complejoTrivial complejoTrivial identidadCadena x = (x, 0) := by
  simp [DiedralD12ConectorConoAdicionSpectreH41.conoD3,
        complejoTrivial, identidadCadena]

theorem cono_identidad_aciclico :
    ConoAciclico (C := complejoTrivial) (D := complejoTrivial)
      (f := identidadCadena) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    exact ⟨(0, z), by rw [cono_identidad_d1]⟩
  · rintro ⟨a, b⟩ hp
    have hb : b = 0 := by
      simpa [cono_identidad_d1] using hp
    exact ⟨(0, a), by rw [cono_identidad_d2]; simp [hb]⟩
  · rintro ⟨a, b⟩ hp
    have hb : b = 0 := by
      simpa [cono_identidad_d2] using congrArg Prod.fst hp
    exact ⟨a, by rw [cono_identidad_d3]; simp [hb]⟩
  · intro x hx
    simpa [cono_identidad_d3] using congrArg Prod.fst hx

theorem identidad_es_cuasi_iso :
    ConoCuasi complejoTrivial complejoTrivial identidadCadena :=
  (cuasi_isomorfismo_ssi_cono_aciclico complejoTrivial complejoTrivial
    identidadCadena).1 cono_identidad_aciclico

theorem torre_conos_estable :
    ConoAciclico (C := complejoTrivial) (D := complejoTrivial)
      (f := identidadCadena) ∧
    ConoCuasi complejoTrivial complejoTrivial identidadCadena :=
  ⟨cono_identidad_aciclico, identidad_es_cuasi_iso⟩

/-! ## 7. Sello conjunto -/

theorem cierre_h49 :
    (∀ n : Nat, normaPar (parMu n) = 1) ∧
    (∀ m n : Nat,
      normaPar (parMu (m + n)) = normaPar (parMu m) * normaPar (parMu n)) ∧
    (mulPar muPar inversaMuPar = (1, 0)) ∧
    (∀ n : Nat, descensoPar (parMu (n + 1)) = parMu n) ∧
    (∀ x y : Int, 0 < x → 0 ≤ y → x * x - 3 * (y * y) = 1 →
      ∃ n : Nat, parMu n = (x, y)) ∧
    (∀ n : Nat,
      (parMu n).1 * (parMu n).1 +
        (parMu (n + 1)).1 * (parMu (n + 1)).1 -
        4 * ((parMu n).1 * (parMu (n + 1)).1) = -3) ∧
    (∀ n : Nat,
      (parMu n).2 * (parMu n).2 +
        (parMu (n + 1)).2 * (parMu (n + 1)).2 -
        4 * ((parMu n).2 * (parMu (n + 1)).2) = 1) ∧
    (∀ n : Nat, Int.gcd (parMu n).1 (parMu n).2 = 1) ∧
    (∀ m n : Nat, m < 13 → n < 13 →
      Int.gcd (parMu m).2 (parMu n).2 = (parMu (Nat.gcd m n)).2) ∧
    ConoAciclico (C := complejoTrivial) (D := complejoTrivial)
      (f := identidadCadena) ∧
    ConoCuasi complejoTrivial complejoTrivial identidadCadena :=
  ⟨normaPar_parMu,
   parMu_norma_multiplicativa,
   mulPar_mu_inversa,
   descenso_parMu,
   clasificacion_pell3,
   markov_a,
   markov_b,
   gcd_pell3,
   gcd_escalas_pell3_rango,
   cono_identidad_aciclico,
   identidad_es_cuasi_iso⟩

#print axioms mulPar_asociativo
#print axioms normaPar_mul
#print axioms potPar_mu
#print axioms parMu_mulPar
#print axioms descenso_norma
#print axioms descenso_fst_pos
#print axioms descenso_snd_nonneg
#print axioms descenso_fst_lt
#print axioms descenso_parMu
#print axioms clasificacion_pell3
#print axioms markov_a
#print axioms markov_b
#print axioms vieta_suma_a
#print axioms vieta_suma_b
#print axioms vieta_producto_a
#print axioms vieta_producto_b
#print axioms gcd_pell3
#print axioms gcd_escalas_pell3_finito
#print axioms gcd_escalas_pell3_rango
#print axioms cono_identidad_aciclico
#print axioms identidad_es_cuasi_iso
#print axioms torre_conos_estable
#print axioms cierre_h49

end UnidadesPell3TorreConosMarkovH49
