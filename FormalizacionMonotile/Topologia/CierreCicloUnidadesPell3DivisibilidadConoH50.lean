import FormalizacionMonotile.Topologia.UnidadesPell3TorreConosMarkovH49

/-!
# CierreCicloUnidadesPell3DivisibilidadConoH50

H49 cerro la teoria de unidades de `Z[sqrt 3]` con tres limites explicitos: la
obstruccion `x^2 - 3 y^2 = -1`, la clasificacion total de unidades solo en el
cuadrante positivo, la divisibilidad fuerte `gcd(b_m,b_n) = b_{gcd(m,n)}` solo
para `0 <= m,n < 13`, y la aciclicidad del cono solo para la identidad.  H50
levanta esos tres limites y cierra el ciclo H41--H50:

* **Pell-3 negativa imposible.**  Si `x^2 - 3 y^2 = -1`, entonces
  `x^2 = 2 (mod 3)`, pero los cuadrados modulo `3` son `0` o `1`.
* **Clasificacion total.**  Toda solucion de `x^2 - 3 y^2 = 1` es una de las
  cuatro ramas firmadas `(+-a_n, +-b_n)`, porque el valor absoluto reduce al
  caso positivo de H49 y los signos se eligen de forma independiente.
* **Simetria firmada.**  Las cuatro matrices `+-M_Spec^{+-n}` son exactamente
  las cuatro combinaciones `combinacionJ (+-a_n) (+-b_n)` y conservan la norma
  ciclotomica, tanto en la rama positiva como en la deflacion.
* **Divisibilidad fuerte universal.**  `b_n | b_{q n}` por la ley de adicion
  de Pell-3, y el paso euclideo `gcd(b_{q n + r}, b_n) = gcd(b_r, b_n)` usa que
  `a_{q n}` es coprimo con `b_n`.  Por recursion de Euclides se obtiene
  `gcd(b_m,b_n) = b_{gcd(m,n)}` para todos `m,n : Nat`.
* **Cono contractil general.**  Para un isomorfismo de cadena `(f,g)` entre
  complejos de tres terminos, las formulas `s0 d = (0, g0 d)`,
  `s1(d,c) = (0, g1 d)` y `s2(d,c) = g2 d` son una contraccion explicita del
  cono de `f`; en particular `Cone(f)` es aciclico.
* **Sello del ciclo.**  `cierre_ciclo_h41_h50` reune la obstruccion, la
  clasificacion, la simetria firmada, la divisibilidad universal, los
  invariantes de H49 y la contractibilidad general del cono.

Todo es aritmetica exacta sobre `Int`; sin `sorry`, sin `native_decide`, sin
Mathlib y sin axiomas propios.
-/

namespace CierreCicloUnidadesPell3DivisibilidadConoH50

set_option maxHeartbeats 1000000

open AnomaliaCubicaHodgeNormaZ12H32
open InflacionSpectreZ12EulerHodgeH35
open ReticuloHermiticoConoDiferencialH39
open DiedralD12ConectorConoAdicionSpectreH41
open CayleyHamiltonSpectreNaturalidadConoPellH43
open HermiticaZ12DeflacionSpectreConoH38
open CentralizadorSpectreSucesionConoPellH42
open GeneradorHiperbolicoSpectreExactaConoCatalanPellH47
open InvarianciaNormaSpectreCincoConoCassiniPellH45
open UnificacionMaestraH40
open UnidadesPell3TorreConosMarkovH49

theorem cuadrado_mod_tres (x : Int) : x * x % 3 = 0 ∨ x * x % 3 = 1 := by
  have hr0 : 0 ≤ x % 3 := Int.emod_nonneg x (by decide)
  have hr3 : x % 3 < 3 := Int.emod_lt_of_pos x (by decide)
  have hm : x * x % 3 = ((x % 3) * (x % 3)) % 3 := Int.mul_emod x x 3
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h|h|h
  · left; rw [h] at hm; rw [hm]; decide
  · right; rw [h] at hm; rw [hm]; decide
  · right; rw [h] at hm; rw [hm]; decide

theorem no_solucion_pell3_negativa (x y : Int) :
    x * x - 3 * (y * y) ≠ -1 := by
  intro h
  have hx : x * x % 3 = 2 := by
    have h' : x * x = 3 * (y * y) - 1 := by omega
    rw [h']
    have h2 : 3 * (y * y) - 1 = 2 + 3 * (y * y - 1) := by omega
    rw [h2, Int.add_mul_emod_self_left]
    decide
  rcases cuadrado_mod_tres x with h0 | h1 <;> omega

/-! ## 2. No negatividad de las coordenadas -/

theorem parMu_nonneg (n : Nat) : 0 ≤ (parMu n).1 ∧ 0 ≤ (parMu n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [parMu_succ]
      constructor <;> omega

def aN (n : Nat) : Nat := (parMu n).1.natAbs

def bN (n : Nat) : Nat := (parMu n).2.natAbs

theorem aN_cast (n : Nat) : ((aN n : Nat) : Int) = (parMu n).1 :=
  Int.natAbs_of_nonneg (parMu_nonneg n).1

theorem bN_cast (n : Nat) : ((bN n : Nat) : Int) = (parMu n).2 :=
  Int.natAbs_of_nonneg (parMu_nonneg n).2

/-! ## 3. Clasificacion total de unidades -/

theorem clasificacion_unidades_pell3 (x y : Int)
    (h : x * x - 3 * (y * y) = 1) :
    ∃ n : Nat,
      (x = (parMu n).1 ∧ y = (parMu n).2) ∨
      (x = -((parMu n).1) ∧ y = -((parMu n).2)) ∨
      (x = (parMu n).1 ∧ y = -((parMu n).2)) ∨
      (x = -((parMu n).1) ∧ y = (parMu n).2) := by
  let X := x.natAbs
  let Y := y.natAbs
  have hX : ((X : Int) * (X : Int)) = x * x := by
    have := Int.natAbs_mul_self (a := x)
    dsimp [X]
    push_cast
    exact this
  have hY : ((Y : Int) * (Y : Int)) = y * y := by
    have := Int.natAbs_mul_self (a := y)
    dsimp [Y]
    push_cast
    exact this
  have hnorm : (X : Int) * (X : Int) - 3 * ((Y : Int) * (Y : Int)) = 1 := by
    rw [hX, hY]; exact h
  have hYnn : (0 : Int) ≤ (Y : Int) := by exact_mod_cast Nat.zero_le Y
  have hYsq : 0 ≤ (Y : Int) * (Y : Int) := by
    exact Int.mul_nonneg hYnn hYnn
  have hXsq : 1 ≤ (X : Int) * (X : Int) := by omega
  have hXne : X ≠ 0 := by
    intro h0
    have hx0 : (X : Int) = 0 := by exact_mod_cast h0
    rw [hx0] at hXsq
    simp at hXsq
  have hXpos : 0 < X := Nat.pos_of_ne_zero hXne
  obtain ⟨n, hn⟩ := clasificacion_pell3 (X : Int) (Y : Int) (by exact_mod_cast hXpos) hYnn hnorm
  have hxa : (parMu n).1 = (X : Int) := by rw [hn]
  have hya : (parMu n).2 = (Y : Int) := by rw [hn]
  have hxs : x = (X : Int) ∨ x = -((X : Int)) := by
    have := Int.natAbs_eq x
    dsimp [X]
    exact this
  have hys : y = (Y : Int) ∨ y = -((Y : Int)) := by
    have := Int.natAbs_eq y
    dsimp [Y]
    exact this
  rcases hxs with hx | hx <;> rcases hys with hy | hy
  · exact ⟨n, Or.inl ⟨by rw [hx, hxa], by rw [hy, hya]⟩⟩
  · exact ⟨n, Or.inr (Or.inr (Or.inl ⟨by rw [hx, hxa], by rw [hy, hya]⟩))⟩
  · exact ⟨n, Or.inr (Or.inr (Or.inr ⟨by rw [hx, hxa], by rw [hy, hya]⟩))⟩
  · exact ⟨n, Or.inr (Or.inl ⟨by rw [hx, hxa], by rw [hy, hya]⟩)⟩


/-! ## 4. Aritmetica de `aN` y `bN` -/

theorem bN_cero : bN 0 = 0 := by decide

theorem bN_adicion (m n : Nat) :
    bN (m + n) = aN m * bN n + bN m * aN n := by
  apply Int.ofNat_inj.mp
  rw [bN_cast (m + n)]
  push_cast
  rw [aN_cast m, bN_cast n, bN_cast m, aN_cast n]
  exact (pell_adicion m n).2

theorem gcd_pell3_nat (n : Nat) : (aN n).gcd (bN n) = 1 := by
  have h := gcd_pell3 n
  rw [← aN_cast n, ← bN_cast n, Int.gcd_natCast_natCast] at h
  exact_mod_cast h

/-! ## 5. Lema de cancelacion de coprimos -/

theorem gcd_mul_coprime_izq {A X M : Nat} (hA : A.Coprime M) :
    (A * X).gcd M = X.gcd M := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have hdM : (A * X).gcd M ∣ M := Nat.gcd_dvd_right (A * X) M
      have hcop : ((A * X).gcd M).Coprime A := by
        have h1 : A.Coprime ((A * X).gcd M) :=
          Nat.Coprime.coprime_dvd_right hdM hA
        exact Nat.Coprime.symm h1
      exact Nat.Coprime.dvd_of_dvd_mul_left hcop
        (Nat.gcd_dvd_left (A * X) M)
    · exact Nat.gcd_dvd_right (A * X) M
  · apply Nat.dvd_gcd
    · exact Nat.dvd_trans (Nat.gcd_dvd_left X M) (Nat.dvd_mul_left X A)
    · exact Nat.gcd_dvd_right X M


theorem bN_dvd_mul (q n : Nat) : bN n ∣ bN (q * n) := by
  induction q with
  | zero => rw [Nat.zero_mul, bN_cero]; exact Nat.dvd_zero _
  | succ q ih =>
      rw [Nat.succ_mul, bN_adicion (q * n) n]
      apply Nat.dvd_add
      · exact Nat.dvd_mul_left (bN n) (aN (q * n))
      · exact Nat.dvd_trans ih (Nat.dvd_mul_right (bN (q * n)) (aN n))

theorem coprime_aN_qn_bN (q n : Nat) : (aN (q * n)).Coprime (bN n) := by
  have h := gcd_pell3_nat (q * n)
  have hc : (aN (q * n)).Coprime (bN (q * n)) :=
    Nat.coprime_iff_gcd_eq_one.mpr h
  exact Nat.Coprime.coprime_dvd_right (bN_dvd_mul q n) hc

theorem paso_euclides (q n r : Nat) :
    (bN (q * n + r)).gcd (bN n) = (bN r).gcd (bN n) := by
  rw [bN_adicion (q * n) r]
  obtain ⟨t, ht⟩ := bN_dvd_mul q n
  rw [Nat.gcd_comm (aN (q * n) * bN r + bN (q * n) * aN r) (bN n)]
  rw [ht, Nat.mul_assoc, Nat.mul_comm (bN n) (t * aN r)]
  rw [Nat.gcd_add_mul_right_right (bN n) (aN (q * n) * bN r) (t * aN r)]
  rw [Nat.gcd_comm]
  rw [gcd_mul_coprime_izq (A := aN (q * n)) (X := bN r) (M := bN n)
        (coprime_aN_qn_bN q n)]

theorem gcd_bN (m n : Nat) : (bN m).gcd (bN n) = bN (Nat.gcd m n) := by
  refine Nat.gcd.induction m n ?_ ?_
  · intro n
    rw [bN_cero, Nat.gcd_zero_left, Nat.gcd_zero_left]
  · intro m n hm ih
    let q := n / m
    let r := n % m
    have hn : n = q * m + r := by
      calc n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
        _ = (n / m) * m + n % m := by rw [Nat.mul_comm]
    calc (bN m).gcd (bN n)
        = (bN m).gcd (bN (q * m + r)) := by rw [hn]
      _ = (bN (q * m + r)).gcd (bN m) := Nat.gcd_comm _ _
      _ = (bN r).gcd (bN m) := paso_euclides q m r
      _ = bN (Nat.gcd (n % m) m) := ih
      _ = bN (Nat.gcd m n) := (congrArg bN (Nat.gcd_rec m n)).symm

theorem divisibilidad_fuerte_universal_b_pell3 (m n : Nat) :
    Int.gcd (parMu m).2 (parMu n).2 = (parMu (Nat.gcd m n)).2 := by
  rw [← bN_cast m, ← bN_cast n, ← bN_cast (Nat.gcd m n),
      Int.gcd_natCast_natCast, gcd_bN]

theorem inversaSpec_act (v : Z12) :
    actM4 inversaSpec v = mulZ12 muConjugado v := by
  simp [actM4, inversaSpec, combinacionM4, sumaM4, escalaM4, idM4, specM,
        muConjugado, mulZ12]
  grind

theorem actM4_potencia_inversaSpec (n : Nat) (v : Z12) :
    actM4 (potenciaM4 inversaSpec n) v =
      mulZ12 (potenciaZ12 n muConjugado) v := by
  induction n with
  | zero =>
      simp [potenciaM4, potenciaZ12, actM4, idM4, unoZ, mulZ12]
  | succ n ih =>
      show actM4 (mulM4 inversaSpec (potenciaM4 inversaSpec n)) v =
        mulZ12 (potenciaZ12 (n + 1) muConjugado) v
      rw [act_mulM4, inversaSpec_act, ih]
      show mulZ12 muConjugado (mulZ12 (potenciaZ12 n muConjugado) v) =
        mulZ12 (mulZ12 muConjugado (potenciaZ12 n muConjugado)) v
      exact (mul_asoc muConjugado (potenciaZ12 n muConjugado) v).symm

theorem invariancia_norma_deflacion (n : Nat) (v : Z12) :
    normaPunto (actM4 (potenciaM4 inversaSpec n) v) = normaPunto v := by
  rw [actM4_potencia_inversaSpec, ← deflacion_es_potencia]
  rw [norma_multiplicativa, norma_deflacion]
  simp


theorem escala_neg_combinacionJ (u v : Int) :
    escalaM4 (-1) (combinacionJ u v) = combinacionJ (-u) (-v) := by
  rw [combinacionJ_escala]
  congr 1 <;> omega

theorem escala_neg_combinacionJ_inv (u v : Int) :
    escalaM4 (-1) (combinacionJ u (-v)) = combinacionJ (-u) v := by
  rw [combinacionJ_escala]
  congr 1 <;> omega

theorem firmas_matriciales (n : Nat) :
    potenciaM4 specM n = combinacionJ (parMu n).1 (parMu n).2 ∧
    potenciaM4 inversaSpec n = combinacionJ (parMu n).1 (-((parMu n).2)) ∧
    escalaM4 (-1) (potenciaM4 specM n) =
      combinacionJ (-((parMu n).1)) (-((parMu n).2)) ∧
    escalaM4 (-1) (potenciaM4 inversaSpec n) =
      combinacionJ (-((parMu n).1)) ((parMu n).2) := by
  refine ⟨potencia_specM_combinacionJ n,
          potencia_inversa_combinacionJ n, ?_, ?_⟩
  · rw [potencia_specM_combinacionJ n, escala_neg_combinacionJ]
  · rw [potencia_inversa_combinacionJ n, escala_neg_combinacionJ_inv]

theorem invariancia_norma_firmada (n : Nat) (v : Z12) :
    normaPunto (actM4 (potenciaM4 specM n) v) = normaPunto v ∧
    normaPunto (actM4 (potenciaM4 inversaSpec n) v) = normaPunto v :=
  ⟨invariancia_norma_spectre n v, invariancia_norma_deflacion n v⟩

abbrev cono1 := DiedralD12ConectorConoAdicionSpectreH41.conoD1
abbrev cono2 := DiedralD12ConectorConoAdicionSpectreH41.conoD2
abbrev cono3 := DiedralD12ConectorConoAdicionSpectreH41.conoD3

def sumaPar (p q : Int × Int) : Int × Int := (p.1 + q.1, p.2 + q.2)

theorem sumaPar_cero_der (p : Int × Int) : sumaPar p (0, 0) = p := by
  simp [sumaPar]

theorem sumaPar_cero_izq (p : Int × Int) : sumaPar (0, 0) p = p := by
  simp [sumaPar]

structure IsomorfismoCadena3 (C D : Complejo3Int) where
  f : AplicacionCadena3 C D
  g : AplicacionCadena3 D C
  fg0 : ∀ x : Int, f.f0 (g.f0 x) = x
  fg1 : ∀ x : Int, f.f1 (g.f1 x) = x
  fg2 : ∀ x : Int, f.f2 (g.f2 x) = x
  gf0 : ∀ x : Int, g.f0 (f.f0 x) = x
  gf1 : ∀ x : Int, g.f1 (f.f1 x) = x
  gf2 : ∀ x : Int, g.f2 (f.f2 x) = x

structure ContratacionCono3 (C D : Complejo3Int) (f : AplicacionCadena3 C D) where
  s0 : Int → Int × Int
  s1 : Int × Int → Int × Int
  s2 : Int × Int → Int
  s0_cero : s0 0 = (0, 0)
  s1_cero : s1 (0, 0) = (0, 0)
  s2_cero : s2 (0, 0) = 0
  hom0 : ∀ d : Int, cono1 C D f (s0 d) = d
  hom1 : ∀ p : Int × Int, sumaPar (cono2 C D f (s1 p)) (s0 (cono1 C D f p)) = p
  hom2 : ∀ p : Int × Int, sumaPar (cono3 C D f (s2 p)) (s1 (cono2 C D f p)) = p
  hom3 : ∀ x : Int, s2 (cono3 C D f x) = x

theorem contratacion_aciclico {C D : Complejo3Int} {f : AplicacionCadena3 C D}
    (h : ContratacionCono3 C D f) :
    ConoAciclico (C := C) (D := D) (f := f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    exact ⟨h.s0 z, h.hom0 z⟩
  · intro p hp
    refine ⟨h.s1 p, ?_⟩
    have hp' : cono1 C D f p = 0 := hp
    have hh := h.hom1 p
    rw [hp', h.s0_cero, sumaPar_cero_der] at hh
    exact hh
  · intro p hp
    refine ⟨h.s2 p, ?_⟩
    have hp' : cono2 C D f p = (0, 0) := hp
    have hh := h.hom2 p
    rw [hp', h.s1_cero, sumaPar_cero_der] at hh
    exact hh
  · intro x hx
    have hx' : cono3 C D f x = (0, 0) := hx
    have hh := h.hom3 x
    rw [hx', h.s2_cero] at hh
    exact hh.symm

def contraS0 {C D : Complejo3Int} (I : IsomorfismoCadena3 C D) :
    Int → Int × Int :=
  fun d => (0, I.g.f0 d)

def contraS1 {C D : Complejo3Int} (I : IsomorfismoCadena3 C D) :
    Int × Int → Int × Int :=
  fun p => (0, I.g.f1 p.1)

def contraS2 {C D : Complejo3Int} (I : IsomorfismoCadena3 C D) :
    Int × Int → Int :=
  fun p => I.g.f2 p.1

def contratacion_de_iso {C D : Complejo3Int} (I : IsomorfismoCadena3 C D) :
    ContratacionCono3 C D I.f where
  s0 := contraS0 I
  s1 := contraS1 I
  s2 := contraS2 I
  s0_cero := by
    show ((0 : Int), I.g.f0 0) = (0, 0)
    rw [aditivo_cero I.g.f0 I.g.f0_add]
  s1_cero := by
    show ((0 : Int), I.g.f1 (0 : Int)) = (0, 0)
    rw [aditivo_cero I.g.f1 I.g.f1_add]
  s2_cero := by
    show I.g.f2 (0 : Int) = 0
    exact aditivo_cero I.g.f2 I.g.f2_add
  hom0 := by
    intro d
    show cono1 C D I.f (contraS0 I d) = d
    simp [contraS0, cono1, DiedralD12ConectorConoAdicionSpectreH41.conoD1,
          UnificacionMaestraH40.d1_cero, I.fg0 d]
  hom1 := by
    intro p
    obtain ⟨d, c⟩ := p
    show sumaPar (cono2 C D I.f (contraS1 I (d, c)))
        (contraS0 I (cono1 C D I.f (d, c))) = (d, c)
    simp only [sumaPar, contraS1, contraS0, cono1, cono2,
      DiedralD12ConectorConoAdicionSpectreH41.conoD1,
      DiedralD12ConectorConoAdicionSpectreH41.conoD2]
    rw [I.fg1, UnificacionMaestraH40.d2_cero D, I.g.f0_add, I.g.f0_d1, I.gf0]
    exact Prod.ext (by omega) (by omega)
  hom2 := by
    intro p
    obtain ⟨d, c⟩ := p
    show sumaPar (cono3 C D I.f (contraS2 I (d, c)))
        (contraS1 I (cono2 C D I.f (d, c))) = (d, c)
    simp only [sumaPar, contraS2, contraS1, cono2, cono3,
      DiedralD12ConectorConoAdicionSpectreH41.conoD2,
      DiedralD12ConectorConoAdicionSpectreH41.conoD3]
    rw [I.fg2, I.g.f1_add, I.g.f1_d2, I.gf1]
    exact Prod.ext (by omega) (by omega)
  hom3 := by
    intro x
    show contraS2 I (cono3 C D I.f x) = x
    simp only [contraS2, cono3,
      DiedralD12ConectorConoAdicionSpectreH41.conoD3]
    rw [I.gf2]

def cono_contractil_general {C D : Complejo3Int}
    (I : IsomorfismoCadena3 C D) :
    ContratacionCono3 C D I.f :=
  contratacion_de_iso I

theorem cono_iso_aciclico {C D : Complejo3Int}
    (I : IsomorfismoCadena3 C D) :
    ConoAciclico (C := C) (D := D) (f := I.f) :=
  contratacion_aciclico (contratacion_de_iso I)


/-! ## 6. Sello del ciclo H41--H50 -/

/-- **Cierre del ciclo H41--H50.**  Reune los tres limites levantados de H49
(obstruccion negativa, clasificacion total y divisibilidad fuerte universal),
la simetria firmada de las cuatro matrices `+-M_Spec^{+-n}`, la contractibilidad
general de `Cone(f)` para todo isomorfismo de cadena, y los invariantes clasicos
de la torre de Pell-3. -/
theorem cierre_ciclo_h41_h50 :
    (∀ x y : Int, x * x - 3 * (y * y) ≠ -1) ∧
    (∀ x y : Int, x * x - 3 * (y * y) = 1 →
      ∃ n : Nat,
        (x = (parMu n).1 ∧ y = (parMu n).2) ∨
        (x = -((parMu n).1) ∧ y = -((parMu n).2)) ∨
        (x = (parMu n).1 ∧ y = -((parMu n).2)) ∨
        (x = -((parMu n).1) ∧ y = (parMu n).2)) ∧
    (∀ n : Nat,
      potenciaM4 specM n = combinacionJ (parMu n).1 (parMu n).2 ∧
      potenciaM4 inversaSpec n = combinacionJ (parMu n).1 (-((parMu n).2)) ∧
      escalaM4 (-1) (potenciaM4 specM n) =
        combinacionJ (-((parMu n).1)) (-((parMu n).2)) ∧
      escalaM4 (-1) (potenciaM4 inversaSpec n) =
        combinacionJ (-((parMu n).1)) ((parMu n).2)) ∧
    (∀ (n : Nat) (v : Z12),
      normaPunto (actM4 (potenciaM4 specM n) v) = normaPunto v ∧
      normaPunto (actM4 (potenciaM4 inversaSpec n) v) = normaPunto v) ∧
    (∀ m n : Nat,
      Int.gcd (parMu m).2 (parMu n).2 = (parMu (Nat.gcd m n)).2) ∧
    (∀ (C D : Complejo3Int) (I : IsomorfismoCadena3 C D),
      ConoAciclico (C := C) (D := D) (f := I.f)) ∧
    (∀ n : Nat, normaPar (parMu n) = 1) ∧
    (∀ n : Nat, Int.gcd (parMu n).1 (parMu n).2 = 1) :=
  ⟨no_solucion_pell3_negativa,
   clasificacion_unidades_pell3,
   firmas_matriciales,
   invariancia_norma_firmada,
   divisibilidad_fuerte_universal_b_pell3,
   fun _ _ I => cono_iso_aciclico I,
   normaPar_parMu,
   gcd_pell3⟩

#print axioms cuadrado_mod_tres
#print axioms no_solucion_pell3_negativa
#print axioms parMu_nonneg
#print axioms clasificacion_unidades_pell3
#print axioms bN_adicion
#print axioms gcd_pell3_nat
#print axioms gcd_mul_coprime_izq
#print axioms bN_dvd_mul
#print axioms coprime_aN_qn_bN
#print axioms paso_euclides
#print axioms gcd_bN
#print axioms divisibilidad_fuerte_universal_b_pell3
#print axioms inversaSpec_act
#print axioms actM4_potencia_inversaSpec
#print axioms invariancia_norma_deflacion
#print axioms escala_neg_combinacionJ
#print axioms firmas_matriciales
#print axioms invariancia_norma_firmada
#print axioms sumaPar_cero_der
#print axioms contratacion_aciclico
#print axioms contratacion_de_iso
#print axioms cono_iso_aciclico
#print axioms cierre_ciclo_h41_h50

end CierreCicloUnidadesPell3DivisibilidadConoH50
