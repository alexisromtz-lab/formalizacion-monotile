/-
  H67: resonancias, clase cero y la reciprocidad de la escalera.

  H65 cerro el orden `tau(C_n [] K_2) = n (a_n - 1)` y H66 subio al kernel
  las paridades y la obstruccion de tres sumandos.  Quedaba abierta una
  pregunta que H66 declaraba fuera del kernel: para que primos `p` divide
  `p` a la escalera `c_m`, y con que periodo resonan.  Este modulo cierra la
  parte algebraica exacta de esa pregunta y deja el resto a un certificado
  computacional honesto.

  ## 1. La identidad que une cero y periodo

  La matriz de transferencia `M = [[2,3],[1,2]]` cumple
  `M^n = [[a_n, 3 b_n],[b_n, a_n]]`, y la escalera es `c_m = b_(m+1) + b_m`.
  Las dos identidades exactas del modulo son

  * `b_(2m+1) = c_m (a_m + b_m)` (`b_impar_eq`), y
  * `a_(2m+1) - 1 = c_m^2` (`a_impar_menos_uno`, ya en H65).

  De ellas se sigue el puente central: si `p | c_m` entonces
  `M^(2m+1) = 1 (mod p)` componente a componente (`cero_es_periodo`).  Un
  cero de la escalera **es** un periodo impar de `mu`.  Esto explica por que
  la paridad del periodo es el invariante correcto: un periodo impar no se
  puede partir en dos, y la clase cero es unica.

  ## 2. Periodo y reduccion de la clase cero

  Si `T` es un periodo (`p | a_T - 1` y `p | b_T`), entonces la escalera es
  `T`-periodica modulo `p` (`escalera_suma`).  Por tanto la clase cero solo
  depende de `m mod T` (`periodo_reduce`), y si en un periodo completo hay
  un unico residuo `r` con `p | c_r`, entonces

      `p | c_m  <->  m = r (mod T)`   (`cero_clase`),

  mientras que si no hay ninguno, `p` nunca divide a la escalera
  (`cero_nunca`).  La unicidad del residuo y la minimalidad de `T` no se
  demuestran aqui: se certifican primo a primo en el JSON, porque exigirian
  teoria de orden y reciprocidad cuadratica fuera del kernel puro.

  ## 3. La ley de resonancia

  Una resonancia es `p | n` y `p | c_((n-1)/2)`.  Con la clase cero unica
  `m = (T-1)/2 (mod T)`, escribir `m = (T-1)/2 + k T` da
  `n = 2m+1 = T (1 + 2k)`, y `p | n` fuerza `1 + 2k = p (1 + 2j)`, es decir

      `n = p T (1 + 2j)`,

  o sea `n = p T (mod 2 p T)`.  El modulo demuestra la direccion universal:
  la progresion entera `m + T p j` vuelve a resonar (`resonancia_familia`);
  que no haya otras resonancias es el certificado exacto hasta `100000`.

  ## 4. La reciprocidad que falla y la que se salva

  El lema tentador `T` impar `<->` `(6/p) = +1` **es falso**: hay `124`
  primos `< 6000` con `(6/p) = +1` y periodo par (`67, 73, 97, ...`).  Lo
  que si vale, y se certifica, es la implicacion necesaria
  `T` impar `=>` `p = 1, 5, 19, 23 (mod 24)`.  La paridad de `T` no es un
  caracter cuadratico: es una condicion 2-adica superior, y por eso los tres
  subcuerpos reales de `Q(zeta_24)` controlan el "mod 2" pero no el "2-adico".
  La refutacion queda como dato, no como teorema.

  Los ocho primos con periodo impar declarados aqui (`5, 19, 23, 29, 43,
  47, 53, 71`) y los tres con periodo par sin cero (`7, 11, 13`) son
  `decide` sobre enteros exactos.  No hay `sorry`, ni `admit`, ni
  `native_decide`, ni axiomas propios.
-/
import FormalizacionMonotile.Topologia.LeyTresSumandosAntiprismaH66
import FormalizacionMonotile.Topologia.AnilloConductor2EisensteinYLogPellH62

set_option maxHeartbeats 1000000

namespace ReciprocidadResonanciasH67

open PrismasDodecagonalH65
open InflacionSpectreZ12EulerHodgeH35
open AsintoticaProfundidadYDominioFundamentalH64
open UnidadesPell3TorreConosMarkovH49
open AnilloConductor2EisensteinYLogPellH62
open LeyTresSumandosAntiprismaH66

/-! ## 0. Periodo de `mu` modulo `p` -/

/-- `p` es un periodo de `mu` modulo `p`: `M^T = 1`, escrito en las dos
coordenadas.  No exige que `T` sea el orden minimal. -/
def EsPeriodo (p T : Nat) : Prop :=
  (p : Int) ∣ (parMu T).1 - 1 ∧ (p : Int) ∣ (parMu T).2

/-! ## 1. La identidad impar y el puente cero-periodo -/

/-- **Coordenada impar de `mu`.**  `b_(2m+1) = c_m (a_m + b_m)`.  Se deduce
de `M^(2m+1) = M^(2m) M` y de la duplicacion `b_(2m) = 2 a_m b_m`; el paso
final usa la norma `a_m^2 - 3 b_m^2 = 1`. -/
theorem b_impar_eq (m : Nat) :
    (parMu (2 * m + 1)).2 =
      escalera m * ((parMu m).1 + (parMu m).2) := by
  have hmul := parMu_mulPar (2 * m) 1
  have h1 : parMu 1 = (2, 1) := rfl
  have hb : (parMu (2 * m + 1)).2 =
      (parMu (2 * m)).1 + 2 * (parMu (2 * m)).2 := by
    have hf := congrArg Prod.snd hmul
    rw [h1] at hf
    simp only [mulPar] at hf
    omega
  have ha : (parMu (2 * m)).1 = 2 * ((parMu m).1 * (parMu m).1) - 1 := by
    have := congrArg Prod.fst (parMu_doble m); simpa using this
  have hb2 : (parMu (2 * m)).2 = 2 * ((parMu m).1 * (parMu m).2) := by
    have := congrArg Prod.snd (parMu_doble m); simpa using this
  have hc : escalera m = (parMu m).1 + 3 * (parMu m).2 := by
    unfold escalera
    rw [parMu_succ]
    omega
  have hn : (parMu m).1 * (parMu m).1 - 3 * ((parMu m).2 * (parMu m).2) = 1 := by
    have := normaPar_parMu m; simpa [normaPar] using this
  rw [hb, ha, hb2, hc]
  grind

/-- **Reescritura exacta del cero:** `p` divide a `a_(2m+1) - 1` syss `p`
divide a `c_m^2`.  Es la identidad `a_(2m+1) - 1 = c_m^2` leida como
divisibilidad. -/
theorem dv_a_iff_dv_cuadrado (p m : Nat) :
    ((p : Int) ∣ (parMu (2 * m + 1)).1 - 1) ↔
      ((p : Int) ∣ escalera m * escalera m) := by
  rw [a_impar_menos_uno]

/-- Un cero de la escalera hace `a` congruente con `1`. -/
theorem dv_c_imp_dv_a (p m : Nat) (h : (p : Int) ∣ escalera m) :
    (p : Int) ∣ (parMu (2 * m + 1)).1 - 1 := by
  rw [a_impar_menos_uno]
  obtain ⟨c, hc⟩ := h
  exact ⟨c * escalera m, by rw [hc]; grind⟩

/-- Un cero de la escalera hace `b` congruente con `0`. -/
theorem dv_c_imp_dv_b (p m : Nat) (h : (p : Int) ∣ escalera m) :
    (p : Int) ∣ (parMu (2 * m + 1)).2 := by
  rw [b_impar_eq]
  obtain ⟨c, hc⟩ := h
  exact ⟨c * ((parMu m).1 + (parMu m).2), by rw [hc]; grind⟩

/-- **Cero = periodo impar.**  Si `p | c_m`, entonces `2m+1` es un periodo
de `mu` modulo `p`. -/
theorem cero_es_periodo (p m : Nat) (h : (p : Int) ∣ escalera m) :
    EsPeriodo p (2 * m + 1) :=
  ⟨dv_c_imp_dv_a p m h, dv_c_imp_dv_b p m h⟩

/-- El primo `2` nunca divide a la escalera: `c_m` es impar.  Es el filtro
2-adico visto desde la resonancia. -/
theorem dos_no_divide (m : Nat) : ¬ ((2 : Int) ∣ escalera m) := by
  intro h
  have h2 : escalera m % 2 = 0 := by
    rw [Int.dvd_iff_emod_eq_zero] at h
    exact h
  rw [escalera_impar m] at h2
  exact absurd h2 (by decide)

/-! ## 2. Desplazamiento por un periodo y reduccion -/

/-- Si `T` es periodo, `mu^(m+T) = mu^m mu^T` conserva `a` y `b` modulo `p`
componente a componente. -/
theorem parMu_suma (p T m : Nat) (hp : EsPeriodo p T) :
    (p : Int) ∣ (parMu (m + T)).1 - (parMu m).1 ∧
    (p : Int) ∣ (parMu (m + T)).2 - (parMu m).2 := by
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  have hm : parMu (m + T) = mulPar (parMu m) (parMu T) :=
    (parMu_mulPar m T).symm
  have h1' : (parMu T).1 = (p : Int) * c1 + 1 := by omega
  constructor
  · rw [hm]
    simp only [mulPar]
    exact ⟨(parMu m).1 * c1 + 3 * ((parMu m).2 * c2),
      by rw [h1', hc2]; grind⟩
  · rw [hm]
    simp only [mulPar]
    exact ⟨(parMu m).1 * c2 + (parMu m).2 * c1,
      by rw [h1', hc2]; grind⟩

/-- La escalera es `T`-periodica modulo `p` cuando `T` es periodo. -/
theorem escalera_suma (p T m : Nat) (hp : EsPeriodo p T) :
    (p : Int) ∣ escalera (T + m) - escalera m := by
  have h1 := (parMu_suma p T (m + 1) hp).2
  rw [show (m + 1) + T = T + m + 1 by omega] at h1
  have h2 := (parMu_suma p T m hp).2
  rw [show m + T = T + m by omega] at h2
  have e : escalera (T + m) - escalera m =
      ((parMu (T + m + 1)).2 - (parMu (m + 1)).2) +
      ((parMu (T + m)).2 - (parMu m).2) := by
    unfold escalera
    grind
  rw [e]
  exact Int.dvd_add h1 h2

theorem dvd_iff_of_dvd_sub {q a b : Int} (h : q ∣ a - b) : (q ∣ a ↔ q ∣ b) := by
  constructor
  · intro ha
    have : a - (a - b) = b := by grind
    rw [← this]
    exact Int.dvd_sub ha h
  · intro hb
    have : b + (a - b) = a := by grind
    rw [← this]
    exact Int.dvd_add hb h

/-- **Reduccion de la clase cero:** con periodo `T`, `p | c_m` depende solo
de `m mod T`. -/
theorem periodo_reduce (p T m : Nat) (hp : EsPeriodo p T) :
    ((p : Int) ∣ escalera m ↔ (p : Int) ∣ escalera (m % T)) := by
  have hdecomp : T * (m / T) + m % T = m := Nat.div_add_mod m T
  have hmain : ∀ k : Nat,
      (p : Int) ∣ escalera (T * k + m % T) - escalera (m % T) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hidx : T * (k + 1) + m % T = T + (T * k + m % T) := by
          rw [Nat.mul_succ]
          omega
        rw [hidx]
        have hs := escalera_suma p T (T * k + m % T) hp
        have e : escalera (T + (T * k + m % T)) - escalera (m % T) =
            (escalera (T + (T * k + m % T)) - escalera (T * k + m % T)) +
            (escalera (T * k + m % T) - escalera (m % T)) := by grind
        rw [e]
        exact Int.dvd_add hs ih
  have hm : (p : Int) ∣ escalera m - escalera (m % T) := by
    have := hmain (m / T)
    rwa [hdecomp] at this
  exact dvd_iff_of_dvd_sub hm

/-- Si en un periodo completo hay un unico residuo `r` con `p | c_r`, la
clase cero es exactamente `m = r (mod T)`. -/
theorem cero_clase (p T r : Nat) (hp : EsPeriodo p T) (hT : 0 < T)
    (h : ∀ j : Fin T, ((p : Int) ∣ escalera j.val ↔ j.val = r)) :
    ∀ m, ((p : Int) ∣ escalera m ↔ m % T = r) := by
  intro m
  rw [periodo_reduce p T m hp]
  exact h ⟨m % T, Nat.mod_lt m hT⟩

/-- Si en un periodo completo no hay ningun cero, `p` nunca divide a la
escalera. -/
theorem cero_nunca (p T : Nat) (hp : EsPeriodo p T) (hT : 0 < T)
    (h : ∀ j : Fin T, ¬ ((p : Int) ∣ escalera j.val)) :
    ∀ m, ¬ ((p : Int) ∣ escalera m) := by
  intro m hc
  rw [periodo_reduce p T m hp] at hc
  exact h ⟨m % T, Nat.mod_lt m hT⟩ hc

/-! ## 3. La progresion de resonancias -/

/-- Iterar el desplazamiento por `T`: `p | c_(T k + m) - c_m`. -/
theorem escalera_suma_multiplo (p T m : Nat) (hp : EsPeriodo p T) (k : Nat) :
    (p : Int) ∣ escalera (T * k + m) - escalera m := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hidx : T * (k + 1) + m = T + (T * k + m) := by
        rw [Nat.mul_succ]
        omega
      rw [hidx]
      have hs := escalera_suma p T (T * k + m) hp
      have e : escalera (T + (T * k + m)) - escalera m =
          (escalera (T + (T * k + m)) - escalera (T * k + m)) +
          (escalera (T * k + m) - escalera m) := by grind
      rw [e]
      exact Int.dvd_add hs ih

/-- `p` divide al salto `2 T p j`. -/
theorem divisibilidad_dos_p (p T j : Nat) :
    (p : Int) ∣ ((2 * (T * p * j) : Nat) : Int) := by
  rw [show 2 * (T * p * j) = p * (2 * T * j) by grind]
  exact ⟨((2 * T * j : Nat) : Int), (Int.natCast_mul p (2 * T * j)).symm⟩

/-- **Familia de resonancias.**  Si `p | c_m` y `p | 2m+1`, entonces para
todo `j` el indice `m + T p j` vuelve a tener `p` como divisor de la escalera
y `p | 2 (m + T p j) + 1`.  Es la direccion universal de `n = p T (mod 2pT)`:
cada resonancia arrastra la progresion entera. -/
theorem resonancia_familia (p T m : Nat) (hp : EsPeriodo p T)
    (hc : (p : Int) ∣ escalera m)
    (hn : (p : Int) ∣ ((2 * m + 1 : Nat) : Int)) :
    ∀ j : Nat,
      (p : Int) ∣ ((2 * (m + T * p * j) + 1 : Nat) : Int) ∧
      (p : Int) ∣ escalera (m + T * p * j) := by
  intro j
  constructor
  · have hd := divisibilidad_dos_p p T j
    have hsum : 2 * (m + T * p * j) + 1 = (2 * m + 1) + 2 * (T * p * j) := by
      grind
    rw [hsum, Int.natCast_add]
    exact Int.dvd_add hn hd
  · have hs := escalera_suma_multiplo p T m hp (p * j)
    have hidx : T * (p * j) + m = m + T * p * j := by grind
    rw [hidx] at hs
    exact (dvd_iff_of_dvd_sub hs).2 hc

/-! ## 4. Certificados `decide`: periodos, clases cero y primos inertes

  Cada bloque fija un primo y su periodo.  `periodo_*` comprueba
  `M^T = 1 (mod p)`; `*_cero` calcula la clase cero con `cero_clase`, y
  `*_nunca` refuta todo cero con `cero_nunca`.  Los periodos pares no pueden
  tener clase cero (`7, 11, 13` son los testigos). -/

theorem periodo_cinco : EsPeriodo 5 3 := by unfold EsPeriodo; decide

/-- `p = 5`: periodo `3`, clase cero `m = 1 (mod 3)`; resonancia
`n = 15 (mod 30)`. -/
theorem cinco_cero : ∀ m, ((5 : Int) ∣ escalera m ↔ m % 3 = 1) :=
  cero_clase 5 3 1 periodo_cinco (by decide) (by decide)

theorem periodo_siete : EsPeriodo 7 8 := by unfold EsPeriodo; decide

/-- `p = 7`: periodo par `8`, ningun cero. -/
theorem siete_nunca : ∀ m, ¬ ((7 : Int) ∣ escalera m) :=
  cero_nunca 7 8 periodo_siete (by decide) (by decide)

theorem periodo_once : EsPeriodo 11 10 := by unfold EsPeriodo; decide

/-- `p = 11`: periodo par `10`, ningun cero. -/
theorem once_nunca : ∀ m, ¬ ((11 : Int) ∣ escalera m) :=
  cero_nunca 11 10 periodo_once (by decide) (by decide)

theorem periodo_trece : EsPeriodo 13 12 := by unfold EsPeriodo; decide

/-- `p = 13`: periodo par `12`, ningun cero. -/
theorem trece_nunca : ∀ m, ¬ ((13 : Int) ∣ escalera m) :=
  cero_nunca 13 12 periodo_trece (by decide) (by decide)

theorem periodo_diecinueve : EsPeriodo 19 5 := by unfold EsPeriodo; decide

/-- `p = 19`: periodo `5`, clase cero `m = 2 (mod 5)`. -/
theorem diecinueve_cero : ∀ m, ((19 : Int) ∣ escalera m ↔ m % 5 = 2) :=
  cero_clase 19 5 2 periodo_diecinueve (by decide) (by decide)

theorem periodo_veintitres : EsPeriodo 23 11 := by unfold EsPeriodo; decide

/-- `p = 23`: periodo `11`, clase cero `m = 5 (mod 11)`; resonancia
`n = 253 (mod 506)`. -/
theorem veintitres_cero : ∀ m, ((23 : Int) ∣ escalera m ↔ m % 11 = 5) :=
  cero_clase 23 11 5 periodo_veintitres (by decide) (by decide)

theorem periodo_veintinueve : EsPeriodo 29 15 := by unfold EsPeriodo; decide

/-- `p = 29`: periodo `15`, clase cero `m = 7 (mod 15)`. -/
theorem veintinueve_cero : ∀ m, ((29 : Int) ∣ escalera m ↔ m % 15 = 7) :=
  cero_clase 29 15 7 periodo_veintinueve (by decide) (by decide)

theorem periodo_cuarenta_y_tres : EsPeriodo 43 11 := by unfold EsPeriodo; decide

/-- `p = 43`: periodo `11`, clase cero `m = 5 (mod 11)`. -/
theorem cuarenta_y_tres_cero : ∀ m, ((43 : Int) ∣ escalera m ↔ m % 11 = 5) :=
  cero_clase 43 11 5 periodo_cuarenta_y_tres (by decide) (by decide)

theorem periodo_cuarenta_y_siete : EsPeriodo 47 23 := by unfold EsPeriodo; decide

/-- `p = 47`: periodo `23`, clase cero `m = 11 (mod 23)`. -/
theorem cuarenta_y_siete_cero : ∀ m, ((47 : Int) ∣ escalera m ↔ m % 23 = 11) :=
  cero_clase 47 23 11 periodo_cuarenta_y_siete (by decide) (by decide)

theorem periodo_cincuenta_y_tres : EsPeriodo 53 9 := by unfold EsPeriodo; decide

/-- `p = 53`: periodo `9`, clase cero `m = 4 (mod 9)`. -/
theorem cincuenta_y_tres_cero : ∀ m, ((53 : Int) ∣ escalera m ↔ m % 9 = 4) :=
  cero_clase 53 9 4 periodo_cincuenta_y_tres (by decide) (by decide)

theorem periodo_setenta_y_uno : EsPeriodo 71 7 := by unfold EsPeriodo; decide

/-- `p = 71`: periodo `7`, clase cero `m = 3 (mod 7)`. -/
theorem setenta_y_uno_cero : ∀ m, ((71 : Int) ∣ escalera m ↔ m % 7 = 3) :=
  cero_clase 71 7 3 periodo_setenta_y_uno (by decide) (by decide)

end ReciprocidadResonanciasH67
