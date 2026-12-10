import FormalizacionMonotile.Topologia.DefectoIndependenciaH75

/-!
  H76: anatomia del grafo de colisiones.  Clasificacion de aristas y el
  conector como torsion de orden dos.

  H75 midio que el defecto de independencia es el `gcd` por pares y que el
  grafo `gcd(m_p, m_q) > 1` sobre los primos `p <= 5000` es una sola
  componente.  Aqui se clasifica *que* conecta cada arista.

  ## 1. El periodo como `lcm`

  `periodo p a = lcm(p, a)` divide a `p * a`, y `r | periodo p a` obliga a
  `r | p * a`.  Puesto que `r | lcm(p,a) <-> r | p` y `r | a` para `r` primo,
  todo conector atraviesa por un factor comun.

  ## 2. Las aristas se crean con un factor comun

  Si `r > 1` divide a los dos rangos, hay arista (`colision_cruzada`); si
  divide a `p` y al rango del otro primo, tambien (`colision_directa`).  Las
  dos construcciones son incondicionales.

  ## 3. Clasificacion exhaustiva para primos

  `Primo n` se define como `1 < n`, la propiedad de Euclides
  (`n | a*b -> n | a` o `n | b`) y la de divisores (`d | n -> d = 1` o
  `d = n`).  Con esas tres propiedades, toda arista entre `p != q` tiene una
  de tres formas: `r = p` y `p | b`, o `r = q` y `q | a`, o `r | a` y `r | b`.
  No hay una cuarta: no existe un conector que no venga de `p`, de `q` o del
  `gcd` de los dos rangos.

  ## 4. Lo que se mide y no se demuestra

  La primalidad de los `669` nodos la comprueba la criba del auditor, no el
  kernel; por eso `clasificacion_arista` lleva `Primo` como hipotesis.  La
  ley de aparicion `z(p) | p +- 1` (de donde `q = +-1 mod r` para todo
  conector `r != q`, es decir `q^2 = 1 mod r` y el conector es torsion de
  orden dos) es literatura contrastada, no un teorema del arbol.  La
  conexidad del grafo para todo primo sigue sin demostrarse: se mide hasta
  `p <= 20000`.
-/

open Antiprisma2AdicoH71
open RangoAparicionH72
open LeyTresSumandosAntiprismaH66
open ResonanciaCompuestaH73
open CriterioRangoResonanciaH74
open DefectoIndependenciaH75

namespace AnatomiaColisionesH76

/-! ## 1. El periodo como `lcm` -/

/-- Periodo conjunto de un primo `p` y su rango `a`: `m_p = lcm(p, a)`. -/
def periodo (p a : Nat) : Nat := Nat.lcm p a

/-- `m_p | n` syss `p | n` y `alpha_p | n`: el `lcm` es la interseccion. -/
theorem periodo_dvd_iff (p a n : Nat) : periodo p a ∣ n ↔ p ∣ n ∧ a ∣ n :=
  Nat.lcm_dvd_iff

/-- El periodo divide al producto `p * a`: es la razon de que todo factor del
periodo venga de `p` o de `a`. -/
theorem periodo_dvd_mul (p a : Nat) : periodo p a ∣ p * a :=
  Nat.lcm_dvd (Nat.dvd_mul_right p a) (Nat.dvd_mul_left a p)

/-- Un periodo con entradas positivas es positivo. -/
theorem periodo_pos (p a : Nat) (hp : 0 < p) (ha : 0 < a) : 0 < periodo p a :=
  Nat.lcm_pos hp ha

/-- Todo divisor del periodo divide al producto `p * a`. -/
theorem factor_periodo (p a r : Nat) (h : r ∣ periodo p a) : r ∣ p * a :=
  Nat.dvd_trans h (periodo_dvd_mul p a)

/-! ## 2. Las aristas se crean con un factor comun -/

/-- Un factor comun `r > 1` de los dos rangos crea arista: es la arista
cruzada, la que no toca ni a `p` ni a `q` por su valor. -/
theorem colision_cruzada (p q a b r : Nat) (hp : 0 < p) (ha0 : 0 < a)
    (_hq : 0 < q) (_hb0 : 0 < b) (hr : 1 < r) (ha : r ∣ a) (hb : r ∣ b) :
    Colisiona (periodo p a) (periodo q b) := by
  unfold Colisiona
  have h1 : r ∣ periodo p a := Nat.dvd_trans ha (Nat.dvd_lcm_right p a)
  have h2 : r ∣ periodo q b := Nat.dvd_trans hb (Nat.dvd_lcm_right q b)
  have hg : r ∣ Nat.gcd (periodo p a) (periodo q b) := Nat.dvd_gcd h1 h2
  have hpos : 0 < Nat.gcd (periodo p a) (periodo q b) :=
    Nat.gcd_pos_of_pos_left _ (periodo_pos p a hp ha0)
  exact Nat.lt_of_lt_of_le hr (Nat.le_of_dvd hpos hg)

/-- Un factor `r > 1` de `p` que divide al rango del otro primo tambien crea
arista: es la arista directa. -/
theorem colision_directa (p q a b r : Nat) (hp : 0 < p) (ha0 : 0 < a)
    (_hq : 0 < q) (_hb0 : 0 < b) (hr : 1 < r) (hp' : r ∣ p) (hb : r ∣ b) :
    Colisiona (periodo p a) (periodo q b) := by
  unfold Colisiona
  have h1 : r ∣ periodo p a := Nat.dvd_trans hp' (Nat.dvd_lcm_left p a)
  have h2 : r ∣ periodo q b := Nat.dvd_trans hb (Nat.dvd_lcm_right q b)
  have hg : r ∣ Nat.gcd (periodo p a) (periodo q b) := Nat.dvd_gcd h1 h2
  have hpos : 0 < Nat.gcd (periodo p a) (periodo q b) :=
    Nat.gcd_pos_of_pos_left _ (periodo_pos p a hp ha0)
  exact Nat.lt_of_lt_of_le hr (Nat.le_of_dvd hpos hg)

/-! ## 3. Clasificacion exhaustiva para primos -/

/-- Un numero es primo si es mayor que `1`, cumple la propiedad de Euclides y
solo tiene los divisores triviales.  Las tres cosas se necesitan en la
clasificacion. -/
def Primo (n : Nat) : Prop :=
  1 < n ∧ (∀ a b : Nat, n ∣ a * b → n ∣ a ∨ n ∣ b) ∧
    (∀ d : Nat, d ∣ n → d = 1 ∨ d = n)

/-- De `Primo n` sale `1 < n`. -/
theorem primo_uno_lt (n : Nat) (h : Primo n) : 1 < n := h.1

/-- De `Primo n` sale Euclides. -/
theorem primo_dvd_mul (n a b : Nat) (h : Primo n) (hd : n ∣ a * b) :
    n ∣ a ∨ n ∣ b :=
  h.2.1 a b hd

/-- De `Primo n` sale la lista de divisores triviales. -/
theorem primo_dvd_self (n d : Nat) (h : Primo n) (hd : d ∣ n) :
    d = 1 ∨ d = n :=
  h.2.2 d hd

/-- Toda arista entre primos distintos viene de `p`, de `q` o del `gcd` de
los dos rangos.  No hay una cuarta forma de conectar dos nodos. -/
theorem clasificacion_arista (r p q a b : Nat)
    (hr : Primo r) (hp : Primo p) (hq : Primo q) (hpq : p ≠ q)
    (h1 : r ∣ periodo p a) (h2 : r ∣ periodo q b) :
    (r = p ∧ r ∣ b) ∨ (r = q ∧ r ∣ a) ∨ (r ∣ a ∧ r ∣ b) := by
  have hr1 : 1 < r := hr.1
  have h1' : r ∣ p * a := factor_periodo p a r h1
  have h2' : r ∣ q * b := factor_periodo q b r h2
  rcases primo_dvd_mul r p a hr h1' with hrp | hra
  · have hreq : r = p := by
      rcases primo_dvd_self p r hp hrp with h | h
      · exact absurd h (Nat.ne_of_gt hr1)
      · exact h
    have hpb : r ∣ b := by
      rcases primo_dvd_mul r q b hr h2' with hrq | hrb
      · have hrq' : r = q := by
          rcases primo_dvd_self q r hq hrq with h | h
          · exact absurd h (Nat.ne_of_gt hr1)
          · exact h
        exact absurd (Eq.trans hreq.symm hrq') hpq
      · exact hrb
    exact Or.inl ⟨hreq, hpb⟩
  · rcases primo_dvd_mul r q b hr h2' with hrq | hrb
    · have hreq : r = q := by
        rcases primo_dvd_self q r hq hrq with h | h
        · exact absurd h (Nat.ne_of_gt hr1)
        · exact h
      exact Or.inr (Or.inl ⟨hreq, hra⟩)
    · exact Or.inr (Or.inr ⟨hra, hrb⟩)

/-! ## 4. Testigos del grafo medido -/

/-- `m_2 = lcm(2, 3) = 6`. -/
theorem periodo_dos : periodo 2 3 = 6 := by decide

/-- `m_3 = lcm(3, 2) = 6`. -/
theorem periodo_tres : periodo 3 2 = 6 := by decide

/-- `m_5 = lcm(5, 5) = 5`. -/
theorem periodo_cinco : periodo 5 5 = 5 := by decide

/-- `m_7 = lcm(7, 4) = 28`. -/
theorem periodo_siete : periodo 7 4 = 28 := by decide

/-- `m_11 = lcm(11, 5) = 55`. -/
theorem periodo_once : periodo 11 5 = 55 := by decide

/-- `m_13 = lcm(13, 7) = 91`. -/
theorem periodo_trece : periodo 13 7 = 91 := by decide

/-- `m_17 = lcm(17, 9) = 153`. -/
theorem periodo_diecisiete : periodo 17 9 = 153 := by decide

/-- `m_19 = lcm(19, 9) = 171`. -/
theorem periodo_diecinueve : periodo 19 9 = 171 := by decide

/-- Arista directa: `7 = m_7 / 4` divide a `m_13 = 91`. -/
theorem arista_siete_trece : Colisiona (periodo 7 4) (periodo 13 7) := by
  decide

/-- Arista cruzada: `3` divide a los dos rangos `alpha_2 = 3` y `alpha_17 = 9`. -/
theorem arista_cruzada_dos_diecisiete :
    Colisiona (periodo 2 3) (periodo 17 9) := by
  decide

/-- La arista `(2, 3)` es la unica mutua de las primeras ocho: `2 | m_3` y
`3 | m_2` a la vez. -/
theorem mutua_dos_tres : 2 ∣ periodo 3 2 ∧ 3 ∣ periodo 2 3 := by decide

/-- `5` y `7` no se conectan: en la ventana pequena el grafo no es conexo. -/
theorem sin_arista_cinco_siete :
    ¬ Colisiona (periodo 5 5) (periodo 7 4) := by decide

/-- Los periodos de los ocho primeros primos. -/
def m8 : Nat → Nat
  | 2 => 6
  | 3 => 6
  | 5 => 5
  | 7 => 28
  | 11 => 55
  | 13 => 91
  | 17 => 153
  | 19 => 171
  | _ => 0

/-- Las `28` parejas de los ocho primeros primos. -/
def paresOcho : List (Nat × Nat) :=
  [(2, 3), (2, 5), (2, 7), (2, 11), (2, 13), (2, 17), (2, 19),
   (3, 5), (3, 7), (3, 11), (3, 13), (3, 17), (3, 19),
   (5, 7), (5, 11), (5, 13), (5, 17), (5, 19),
   (7, 11), (7, 13), (7, 17), (7, 19),
   (11, 13), (11, 17), (11, 19),
   (13, 17), (13, 19), (17, 19)]

/-- Entre los ocho primeros primos hay `10` aristas, no `28`: la mitad de las
parejas no comparten factor. -/
theorem aristas_ocho :
    (paresOcho.filter
      (fun pr => decide (1 < Nat.gcd (m8 pr.1) (m8 pr.2)))).length = 10 := by
  decide

/-- `5` solo tiene una arista entre los ocho primeros (`5 - 11`): el grafo
pequeno consta de dos componentes. -/
theorem cinco_una_arista :
    (paresOcho.filter
      (fun pr => decide (1 < Nat.gcd (m8 pr.1) (m8 pr.2) ∧
        (pr.1 = 5 ∨ pr.2 = 5)))).length = 1 := by
  decide

end AnatomiaColisionesH76
