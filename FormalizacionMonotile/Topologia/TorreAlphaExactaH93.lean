import FormalizacionMonotile.Topologia.PuenteAlphaTorreH92
import FormalizacionMonotile.Topologia.CriterioNormaProfundidadH91

/-!
  H93: el rango de aparicion como cociente del orden de `phi`, y su torre.

  H92 probo el puente `q | F_(2n) <==> phi^(4n) = 1 (mod q)` para todo modulo.
  H89 y H91 estudiaron el orden de `phi` en `Z[phi]/(q^k)` como un dato
  (`EsOrdenMod`).  Aqui se juntan las dos cosas: el minimo `n` con
  `q | F_(2n)` es exactamente `ord_q(phi) / gcd(ord_q(phi), 4)`.  La prueba no
  vuelve a medir nada; solo convierte una congruencia en una divisibilidad y
  cancela un `gcd` en `Nat`.

  ## 1. La aritmetica de `Nat`

  La unica cuenta nueva es

      d | 4 n   <==>   d / gcd(d,4) | n        (d > 0).

  Se hace con `Nat.coprime_div_gcd_div_gcd`: el cociente `d/gcd(d,4)` es coprimo
  con `4/gcd(d,4)`, y esa coprimalidad es justo lo que permite cancelar el `4`
  sin reciprocidad cuadratica ni Fermat.

  ## 2. El rango de aparicion es el orden partido por `gcd(.,4)`

  Con `hord : EsOrdenMod q phi d`, `phi^(4n) = 1 (mod q)` equivale a `d | 4n`
  —la ida es la minimalidad del orden, la vuelta es `phi^(d k) = (phi^d)^k`—
  y por tanto, via H92,

      q | F_(2n)   <==>   (d / gcd(d,4)) | n.

  En particular el minimo `n` es `d / gcd(d,4)` y no hay que invertir `sqrt 5`.
  El enunciado se da como equivalencia de divisibilidad, que es la forma fuerte:
  fija el numero, no solo su existencia.

  ## 3. La torre

  Aplicado a `q = p^k` con `ord` la escalera de H89/H91, el rango de aparicion
  en el nivel `k` es `ord k / gcd(ord k, 4)`.  Y como `ord k = ord 1 * p^(k-s)`
  (`escalera_desde_profundidad` de H91) y `p^(k-s)` es impar, el `gcd` con `4`
  no cambia de nivel en nivel (`gcd_mul_coprimo_dos`).  Sale la formula de la
  torre completa

      alpha_(p^k) = alpha_p * p^(k - s)          (p impar),

  con `alpha_p = ord 1 / gcd(ord 1, 4)` y la meseta de altura `s` absorbida por
  la resta truncada de `Nat`.

  ## Lo que queda probado y lo que no

  Probado: la formula exacta de `alpha_q` para todo `q >= 1` donde el orden
  existe, y la formula de la torre bajo las mismas hipotesis de H91 (`hord`,
  primos impares, defecto de profundidad `s`).  Ademas, que la congruencia de
  Frobenius —`phi^(p-1) = 1` o `phi^(p+1) = -1` modulo `p`— ya implica
  `p | F_(p-1)` o `p | F_(p+1)`: de las dos mitades de H77, la deductiva queda
  cerrada aqui y solo falta la congruencia misma.

  No probado, y no se insinua:

  - que el orden `d` exista: sigue entrando como dato (`EsOrdenMod`), igual que
    en H89--H91;
  - que `d | p -+ 1` (la mitad aritmetica de H77, `alpha_p | p - (5/p)`): es el
    paso de Frobenius/Euler, que necesita el teorema de Fermat en `F_p` y sigue
    fuera de este arbol;
  - el caso `q = 2`: la formula general lo incluye, pero la meseta 2-adica de
    H86 no se usa aqui y no se reclama nada nuevo sobre ella.
-/

set_option maxHeartbeats 1000000

namespace TorreAlphaExactaH93

open LevantamientoBinomialH86
open BaseImparRamificacionH87
open EscaleraImparH88
open PuenteOrdenImparH89
open CriterioNormaProfundidadH91
open PuenteAlphaTorreH92
open AnatomiaColisionesH76
open LeyTresSumandosAntiprismaH66

/-! ## 1. La aritmetica de `Nat`: cancelar el `4` -/

/-- `p^(k-s)` es impar cuando `p = 2m+1`: su gcd con `2` es `1`.  Se prueba
restando `m` veces `2` a `2m+1`, que da `1`. -/
theorem coprime_dos_impar (m : Nat) : ((2 * m + 1).Coprime 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hrec := Nat.gcd_rec 2 (2 * m + 1)
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  rw [Nat.gcd_comm (2 * m + 1) 2, hrec, hmod]
  decide

/-- **Un factor coprimo con `2` no mueve el `gcd` con `4`.**  Si `m` es
coprimo con `2`, entonces `gcd(a m, 4) = gcd(a, 4)`: el `4` solo ve la parte
par, y `m` no tiene ninguna. -/
theorem gcd_mul_coprimo_dos (a m : Nat) (hm : m.Coprime 2) :
    Nat.gcd (a * m) 4 = Nat.gcd a 4 := by
  have h2m : (2 : Nat).Coprime m := Nat.coprime_comm.mp hm
  have h4m : (4 : Nat).Coprime m := by
    have h := Nat.Coprime.pow_left 2 h2m
    simpa using h
  have hle : Nat.gcd a 4 ∣ Nat.gcd (a * m) 4 :=
    Nat.dvd_gcd
      (Nat.dvd_trans (Nat.gcd_dvd_left a 4) (Nat.dvd_mul_right a m))
      (Nat.gcd_dvd_right a 4)
  have hgm : Nat.gcd (a * m) 4 ∣ a :=
    Nat.Coprime.dvd_of_dvd_mul_right
      (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right (a * m) 4) h4m)
      (Nat.gcd_dvd_left (a * m) 4)
  have hge : Nat.gcd (a * m) 4 ∣ Nat.gcd a 4 :=
    Nat.dvd_gcd hgm (Nat.gcd_dvd_right (a * m) 4)
  exact Nat.dvd_antisymm hge hle

/-- **La cancelacion del `4`.**  Para `d > 0`,

    `d | 4 n  <==>  d / gcd(d,4) | n`.

  Es el unico paso aritmetico de la formula: la ida cancela `gcd(d,4)` y usa
  que los dos cocientes son coprimos; la vuelta recompone `d` y `4` con sus
  cocientes. -/
theorem dvd_cuatro_iff_div (d n : Nat) (hd : 0 < d) :
    d ∣ 4 * n ↔ d / Nat.gcd d 4 ∣ n := by
  generalize hg : Nat.gcd d 4 = g
  have hg4 : g ∣ 4 := by rw [← hg]; exact Nat.gcd_dvd_right d 4
  have hgd : g ∣ d := by rw [← hg]; exact Nat.gcd_dvd_left d 4
  have hgpos : 0 < g := by rw [← hg]; exact Nat.gcd_pos_of_pos_left 4 hd
  have hcop : (d / g).Coprime (4 / g) := by
    simpa [hg] using
      (Nat.coprime_div_gcd_div_gcd (m := d) (n := 4) (by rw [hg]; exact hgpos))
  have hdd : d = g * (d / g) := (Nat.mul_div_cancel' hgd).symm
  have h4 : 4 = g * (4 / g) := (Nat.mul_div_cancel' hg4).symm
  constructor
  · intro h
    have h1 : g * (d / g) ∣ g * (4 / g * n) := by
      have hh : g * (d / g) ∣ g * (4 / g) * n := by
        rw [← hdd, ← h4]
        exact h
      rwa [Nat.mul_assoc] at hh
    have h2 : d / g ∣ 4 / g * n := (Nat.mul_dvd_mul_iff_left hgpos).mp h1
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop h2
  · intro h
    have h1 : d ∣ g * n := (Nat.div_dvd_iff_dvd_mul hgd hgpos).mp h
    obtain ⟨c, hc⟩ := h1
    refine ⟨c * (4 / g), ?_⟩
    calc 4 * n = g * (4 / g) * n := by conv => lhs; rw [h4]
      _ = (g * n) * (4 / g) := by
          rw [Nat.mul_assoc g (4 / g) n, Nat.mul_comm (4 / g) n,
            ← Nat.mul_assoc g n (4 / g)]
      _ = (d * c) * (4 / g) := by rw [hc]
      _ = d * (c * (4 / g)) := Nat.mul_assoc d c (4 / g)

/-! ## 2. El rango de aparicion es el orden partido por `gcd(.,4)` -/

/-- `pot k uno = uno`: la unidad es fija para todas las potencias. -/
theorem pot_uno_pot (k : Nat) : pot k uno = uno := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pot_succ, ih, uno_por]

/-- **La potencia cuarta se lee como divisibilidad del orden.**  Con el orden
de `phi` modulo `q` en la mano, `phi^(4n) = 1 (mod q)` es `d | 4n`.  La ida es
la minimalidad (`orden_minimo`), la vuelta usa `pot_mul` de H88 y que la
congruencia respeta potencias (`cong_pot`). -/
theorem pot_cuatro_iff_orden (q d n : Nat) (hord : EsOrdenMod q phi d) :
    CongZPhi q (pot (4 * n) phi) uno ↔ d ∣ 4 * n := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn, Nat.mul_zero]
      exact ⟨0, by rw [Nat.mul_zero]⟩
    · exact orden_minimo q phi d hord (4 * n) (Nat.mul_pos (by decide) hn) h
  · intro h
    obtain ⟨k, hk⟩ := h
    have hpot : pot (4 * n) phi = pot k (pot d phi) := by
      rw [hk, Nat.mul_comm d k, EscaleraImparH88.pot_mul]
    rw [hpot]
    have h1 : CongZPhi q (pot k (pot d phi)) uno := by
      have hh := cong_pot q k (pot d phi) uno (orden_cong q phi d hord)
      rwa [pot_uno_pot] at hh
    exact h1

/-- **La formula del rango de aparicion.**  Para todo `q >= 1` y todo `n`,

    `q | F_(2n)  <==>  (d / gcd(d,4)) | n`,

  donde `d` es el orden de `phi` modulo `q`.  En particular el minimo `n` es
  `d / gcd(d,4)`: la formula `alpha_q = ord_q(phi) / gcd(ord_q(phi), 4)`, ahora
  como teorema y sin invertir `sqrt 5`. -/
theorem fib_iff_alfa (q d : Nat) (_hq : 0 < q) (hord : EsOrdenMod q phi d) (n : Nat) :
    (q : Int) ∣ fib (2 * n) ↔ d / Nat.gcd d 4 ∣ n := by
  rw [fib_iff_pot_cuatro q n, pot_cuatro_iff_orden q d n hord,
    dvd_cuatro_iff_div d n (orden_pos q phi d hord)]

/-- El rango de aparicion divide al exponente si y solo si lo hace su `gcd`
libre: la forma multiplicativa de `fib_iff_alfa`, util para componer con H76. -/
theorem alfa_dvd_iff (q d : Nat) (hq : 0 < q) (hord : EsOrdenMod q phi d) (n : Nat) :
    (q : Int) ∣ fib (2 * n) ↔
      d / Nat.gcd d 4 ∣ n :=
  fib_iff_alfa q d hq hord n

/-! ## 3. La torre `p`-adica -/

/-- **El rango de aparicion en el nivel `k`.**  Para `p` primo y `ord` la
escalera del orden, el rango de aparicion modulo `p^k` es
`ord k / gcd(ord k, 4)`.  Es `fib_iff_alfa` con `q = p^k`; la primalidad no se
usa aqui, solo que la potencia sea positiva. -/
theorem alfa_nivel (m : Nat) (ord : Nat → Nat)
    (hord : ∀ k, 1 ≤ k → EsOrdenMod ((2 * m + 1) ^ k) phi (ord k))
    (k n : Nat) (hk : 1 ≤ k) :
    (((2 * m + 1) ^ k : Nat) : Int) ∣ fib (2 * n) ↔
      ord k / Nat.gcd (ord k) 4 ∣ n := by
  have hpos : 0 < (2 * m + 1) ^ k := Nat.pow_pos (show 0 < 2 * m + 1 by omega)
  exact fib_iff_alfa ((2 * m + 1) ^ k) (ord k) hpos (hord k hk) n

/-- **La formula de la torre.**  Con `p = 2m+1` primo, la escalera de H91
`ord k = ord 1 * p^(k-s)` y el `gcd` con `4` que no cambia de nivel dan

    `alpha_(p^k) = alpha_p * p^(k - s)`,   `alpha_p = ord 1 / gcd(ord 1, 4)`.

  La meseta de altura `s` queda dentro de la resta truncada: en `k <= s` el
  factor es `p^0 = 1` y el rango de aparicion no se mueve. -/
theorem alfa_escalera (m : Nat) (hm : Primo (2 * m + 1)) (ord : Nat → Nat)
    (s : Nat) (α : ZPhi)
    (hord : ∀ k, 1 ≤ k → EsOrdenMod ((2 * m + 1) ^ k) phi (ord k))
    (hprof : ProfundidadDefecto (2 * m + 1) phi (ord 1) s α) :
    ∀ k, 1 ≤ k → ord k / Nat.gcd (ord k) 4 =
      (ord 1 / Nat.gcd (ord 1) 4) * (2 * m + 1) ^ (k - s) := by
  intro k hk
  have he := escalera_desde_profundidad m hm phi ord s α hord hprof k hk
  have hcop : ((2 * m + 1) ^ (k - s)).Coprime 2 :=
    Nat.Coprime.pow_left _ (coprime_dos_impar m)
  have hgcd := gcd_mul_coprimo_dos (ord 1) ((2 * m + 1) ^ (k - s)) hcop
  have hg : Nat.gcd (ord 1) 4 ∣ ord 1 := Nat.gcd_dvd_left _ _
  calc ord k / Nat.gcd (ord k) 4
      = (ord 1 * (2 * m + 1) ^ (k - s)) /
          Nat.gcd (ord 1 * (2 * m + 1) ^ (k - s)) 4 := by rw [he]
    _ = (ord 1 * (2 * m + 1) ^ (k - s)) / Nat.gcd (ord 1) 4 := by rw [hgcd]
    _ = ((2 * m + 1) ^ (k - s) * ord 1) / Nat.gcd (ord 1) 4 := by
        rw [Nat.mul_comm (ord 1) ((2 * m + 1) ^ (k - s))]
    _ = (2 * m + 1) ^ (k - s) * (ord 1 / Nat.gcd (ord 1) 4) :=
        Nat.mul_div_assoc _ hg
    _ = (ord 1 / Nat.gcd (ord 1) 4) * (2 * m + 1) ^ (k - s) :=
        Nat.mul_comm _ _

/-- **El rango de aparicion de la torre, ya sea formula.**  La version util
para `H76`/`H77`: para todo nivel `k >= 1` y todo `n`,

    `p^k | F_(2n)  <==>  (alpha_p * p^(k-s)) | n`.

  Junta `alfa_nivel` con `alfa_escalera`; es la lectura de la torre como
  inclusion de indices, no solo como igualdad de numeros. -/
theorem fib_torre_iff (m : Nat) (hm : Primo (2 * m + 1)) (ord : Nat → Nat)
    (s : Nat) (α : ZPhi)
    (hord : ∀ k, 1 ≤ k → EsOrdenMod ((2 * m + 1) ^ k) phi (ord k))
    (hprof : ProfundidadDefecto (2 * m + 1) phi (ord 1) s α)
    (k n : Nat) (hk : 1 ≤ k) :
    (((2 * m + 1) ^ k : Nat) : Int) ∣ fib (2 * n) ↔
      (ord 1 / Nat.gcd (ord 1) 4) * (2 * m + 1) ^ (k - s) ∣ n := by
  rw [alfa_nivel m ord hord k n hk, alfa_escalera m hm ord s α hord hprof k hk]

/-! ## 4. De la congruencia de `phi` a la divisibilidad de `F` -/

/-- **Si `phi` vuelve a `1`, el Fibonacci correspondiente es divisible.**  Con
`p - 1 = 2m`, la hipotesis `phi^(p-1) = 1 (mod q)` da, al elevarla al cuadrado,
`phi^(4m) = 1` y H92 traduce: `q | F_(2m) = F_(p-1)`.  Es la mitad deductiva del
input aritmetico de H77 que no necesita Frobenius: la congruencia entra como
hipotesis, la divisibilidad sale como teorema. -/
theorem fib_de_cong_uno (q m : Nat)
    (h : CongZPhi q (pot (2 * m) phi) uno) : (q : Int) ∣ fib (2 * m) := by
  have hsq : CongZPhi q (pot (4 * m) phi) uno := by
    have hh : pot (2 * m) phi ⊠ pot (2 * m) phi = pot (4 * m) phi := by
      rw [PuenteAlphaTorreH92.pot_mul]
      congr 1
      omega
    have hc := cong_por q (pot (2 * m) phi) uno (pot (2 * m) phi) uno h h
    rw [uno_por] at hc
    rwa [← hh]
  exact (fib_iff_pot_cuatro q m).2 hsq

/-- **Si `phi` vuelve a `-1`, tambien.**  Con `p + 1 = 2m`, `phi^(p+1) = -1`
al cuadrado da `phi^(2(p+1)) = 1`, y como `(-1)^2 = 1` en el anillo, H92 da
`q | F_(p+1)`.  Las dos congruencias de Frobenius —la escindida y la inerte—
producen divisibilidad de Fibonacci por el mismo argumento. -/
theorem fib_de_cong_menos_uno (q m : Nat)
    (h : CongZPhi q (pot (2 * m) phi) (esc (-1) uno)) : (q : Int) ∣ fib (2 * m) := by
  have hsq : CongZPhi q (pot (4 * m) phi) uno := by
    have hh : pot (2 * m) phi ⊠ pot (2 * m) phi = pot (4 * m) phi := by
      rw [PuenteAlphaTorreH92.pot_mul]
      congr 1
      omega
    have h2 : esc (-1) uno ⊠ esc (-1) uno = uno := by decide
    have hc := cong_por q (pot (2 * m) phi) (esc (-1) uno)
      (pot (2 * m) phi) (esc (-1) uno) h h
    rw [h2] at hc
    rwa [← hh]
  exact (fib_iff_pot_cuatro q m).2 hsq

/-! ## 5. Testigos -/

/-- `gcd(8,4) = 4` y `8 | 4 n` equivale a `2 | n`: la cancelacion del `4` en un
caso con `4 | d`. -/
theorem dvd_ocho_ejemplo (n : Nat) : (8 : Nat) ∣ 4 * n ↔ (2 : Nat) ∣ n := by
  have h := dvd_cuatro_iff_div 8 n (by decide)
  rwa [show Nat.gcd 8 4 = 4 from by decide] at h

/-- `gcd(6,4) = 2` y `6 | 4 n` equivale a `3 | n`: el caso `d = 2 d'` con `d'`
impar, donde el `2` sobrante tampoco pasa. -/
theorem dvd_seis_ejemplo (n : Nat) : (6 : Nat) ∣ 4 * n ↔ (3 : Nat) ∣ n := by
  have h := dvd_cuatro_iff_div 6 n (by decide)
  rwa [show Nat.gcd 6 4 = 2 from by decide] at h

/-- `gcd(5,4) = 1`: con `d` impar no se cancela nada y `5 | 4 n` es `5 | n`. -/
theorem dvd_cinco_ejemplo (n : Nat) : (5 : Nat) ∣ 4 * n ↔ (5 : Nat) ∣ n := by
  have h := dvd_cuatro_iff_div 5 n (by decide)
  rwa [show Nat.gcd 5 4 = 1 from by decide] at h

/-- `2^(2) = 4` es coprimo con `1`, asi que el factor de la torre no cambia el
`gcd` con `4`: testigo de `gcd_mul_coprimo_dos` en el nivel `k = 2`, `s = 0`. -/
theorem gcd_mul_ejemplo (a : Nat) :
    Nat.gcd (a * 9) 4 = Nat.gcd a 4 := by
  have hcop : (9 : Nat).Coprime 2 := by decide
  exact gcd_mul_coprimo_dos a 9 hcop

end TorreAlphaExactaH93
