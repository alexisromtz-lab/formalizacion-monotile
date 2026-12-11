import FormalizacionMonotile.Topologia.TorrePotenciasPrimoH99

/-!
  H100: el rango de aparicion de un modulo compuesto, sin teorema chino.

  H98 cerro el rango en los primos y H99 en toda la torre `p^k`.  Las dos cosas
  son enunciados sobre un solo factor.  Un compuesto `m` no entra por ninguna
  de las dos puertas, y H77 lo pedia justamente para `m` compuesto: la cota
  `f m < m` que hacia descender el grafo de colisiones.

  Aqui se cierra la composicion.  La observacion es que el rango de aparicion
  **no** se define por un orden minimo sino por una divisibilidad:

      `EsRango m a`   <=>   `m | F_(2n)`  <==>  `a | n`  para todo `n`.

  Con esa forma, componer modulos es componer intersecciones de conjuntos de
  multiplos, y la interseccion es el `lcm`:

      `EsRango a alfa_a`  ->  `EsRango b alfa_b`  ->  `Coprime a b`
          ->  `EsRango (a * b) (lcm alfa_a alfa_b)`.

  No hace falta teorema chino de los restos, ni isomorfismo `Z/m = Z/a x Z/b`,
  ni conocer el orden de `phi` modulo `a*b`: basta la cancelacion de un factor
  coprimo en `Nat` (`Coprime.dvd_of_dvd_mul_left`).  La unica traduccion nueva
  es entre `(m : Int) | F` y `m | F.natAbs`, porque `fib` es entero y la
  factorizacion se hace en `Nat`.

  ## 1. El rango como caracterizacion

  `EsRango` es la propiedad, no el numero.  Las dos islas ya probadas la
  satisfacen sin trabajo extra:

  * `esRangoTorre`: `p^k` tiene rango `alfaTorre p k` (H99, `fib_alfa_torre`);
  * `esRangoPrimo`: el nivel `1` recupera `rango p` (H98).

  ## 2. El motor de composicion

  `esRangoMul` hace la composicion de dos factores coprimos.  La ida lee
  `a | F` y `b | F` de `a b | F` y aplica la caracterizacion; la vuelta junta
  `a | F.natAbs` y `b | F.natAbs` en `a b | F.natAbs` cancelando el factor
  coprimo, y devuelve el entero.

  ## 3. La cota, que es para lo que sirve

  `lcm_menor_mul`: si `alfa_a < a` y `alfa_b <= b` (con los dos rangos
  positivos) entonces `lcm alfa_a alfa_b < a b`.  La prueba es la cuenta de
  siempre, `lcm | alfa_a alfa_b <= alfa_a b < a b`, sin aritmetica de orden.

  Con `alfaTorre_menor_primo` de H99, dos torres de primos fuera de `{2, 5}`
  dan `alfa_(p^k q^l) < p^k q^l`.  Es la primera vez en el arbol que la cota
  estricta se enuncia de un modulo con **dos** primos, y el `25` de H99 deja de
  ser un obstaculo: `alfa_25 = 25` es compatible con la desigualdad del
  producto, porque es su vecino el que aporta el margen.

  ## 4. Lo que queda abierto, y por que

  El motor compone **dos** factores.  Para un `m` arbitrario hay que iterar,
  y para iterar hay que partirlo en potencias de primos coprimos dos a dos.
  Eso necesita dos piezas mas:

  * la descomposicion `m = p^k * m'` con `p` primo y `p` no dividiendo a `m'`
    (la parte `p`-adica de `m`), que no esta construida en el arbol;
  * la ley de Euclides para `Primo`, que **si** esta (`primo_dvd_mul`, H76),
    pero que aqui no se usa.

  No se insinua que el caso general sea consecuencia formal de H100: el motor
  es el paso de induccion, no la induccion.  Tampoco se toca nada sobre
  `ProfundidadDefecto`: cuando el rango de un nivel es `alfa_p` y no
  `alfa_p p^(k-1)`, H100 sigue dando la cota, no la igualdad exacta.
-/

set_option maxHeartbeats 1000000

namespace CierreCompuestoH100

open LeyTresSumandosAntiprismaH66
open AnatomiaColisionesH76
open TorrePotenciasPrimoH99
open CotaAlphaIncondicionalH98
open TorreAlphaExactaH93

/-! ## 1. El rango como caracterizacion de divisibilidad -/

/-- `EsRango m a` dice que `a` es el rango de aparicion de `m`: `m` divide a
`F_(2n)` exactamente cuando `a` divide a `n`. -/
def EsRango (m a : Nat) : Prop := ∀ n, ((m : Int) ∣ fib (2 * n)) ↔ a ∣ n

/-- Los conjuntos de multiplos del rango son exactamente los indices de
aparicion: es la misma caracterizacion leida al reves. -/
theorem multiplos_del_rango (m a : Nat) (h : EsRango m a) (n : Nat) :
    a ∣ n ↔ ((m : Int) ∣ fib (2 * n)) :=
  (h n).symm

/-! ## 2. La traduccion entre la divisibilidad entera y la de `Nat` -/

/-- De la divisibilidad en `Int` a la del valor absoluto. -/
theorem nat_dvd_natAbs {m : Nat} {F : Int} (h : (m : Int) ∣ F) : m ∣ F.natAbs := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c.natAbs, ?_⟩
  rw [hc, Int.natAbs_mul]
  simp

/-- Y de vuelta: dividir al valor absoluto es dividir al entero.  `fib` puede
ser negativo, y el signo solo cambia el testigo. -/
theorem int_dvd_of_nat_dvd {m : Nat} {F : Int} (h : m ∣ F.natAbs) : (m : Int) ∣ F := by
  obtain ⟨c, hc⟩ := h
  rcases Int.natAbs_eq F with he | he
  · refine ⟨(c : Int), ?_⟩
    rw [he, hc]
    simp
  · refine ⟨-(c : Int), ?_⟩
    rw [he, hc]
    simp [Int.mul_neg]

/-! ## 3. El motor: composicion de dos factores coprimos -/

/-- **El rango de un producto coprimo es el `lcm` de los rangos.**
Si `a` aparece en los indices `alfa_a` y `b` en los `alfa_b`, y `a` y `b` son
coprimos, entonces `a b` aparece exactamente en los multiplos de
`lcm alfa_a alfa_b`.  Sin teorema chino: solo la cancelacion de un factor
coprimo. -/
theorem esRangoMul (a b αa αb : Nat) (hcop : Nat.Coprime a b)
    (ha : EsRango a αa) (hb : EsRango b αb) :
    EsRango (a * b) (Nat.lcm αa αb) := by
  intro n
  have hab : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by simp
  constructor
  · intro h
    have hdiva : (a : Int) ∣ ((a * b : Nat) : Int) := ⟨(b : Int), by rw [hab]⟩
    have hdivb : (b : Int) ∣ ((a * b : Nat) : Int) :=
      ⟨(a : Int), by rw [hab, Int.mul_comm]⟩
    exact Nat.lcm_dvd (ha n |>.1 (Int.dvd_trans hdiva h))
      (hb n |>.1 (Int.dvd_trans hdivb h))
  · intro h
    have hαa : αa ∣ n := Nat.dvd_trans (Nat.dvd_lcm_left αa αb) h
    have hαb : αb ∣ n := Nat.dvd_trans (Nat.dvd_lcm_right αa αb) h
    have hFa : a ∣ (fib (2 * n)).natAbs := nat_dvd_natAbs ((ha n).2 hαa)
    have hFb : b ∣ (fib (2 * n)).natAbs := nat_dvd_natAbs ((hb n).2 hαb)
    have hprod : a * b ∣ (fib (2 * n)).natAbs := by
      obtain ⟨m, hm⟩ := hFa
      have hbm : b ∣ m :=
        hcop.symm.dvd_of_dvd_mul_left (by rw [← hm]; exact hFb)
      obtain ⟨k, hk⟩ := hbm
      refine ⟨k, ?_⟩
      rw [hm, hk, Nat.mul_assoc]
    exact int_dvd_of_nat_dvd hprod

/-! ## 4. La cota del rango compuesto -/

/-- **El `lcm` de dos rangos que bajan, baja.**  Con `αa < a` y `αb <= b` (y los
dos rangos positivos) el `lcm` es estrictamente menor que el producto: el `lcm`
divide al producto de los rangos, y ese producto cabe en la caja `a b`. -/
theorem lcm_menor_mul {a b αa αb : Nat} (h0a : 0 < αa) (h0b : 0 < αb)
    (ha : αa < a) (hb : αb ≤ b) : Nat.lcm αa αb < a * b := by
  have hb0 : 0 < b := Nat.lt_of_lt_of_le h0b hb
  have hdvd : Nat.lcm αa αb ∣ αa * αb :=
    Nat.lcm_dvd (Nat.dvd_mul_right αa αb) (Nat.dvd_mul_left αb αa)
  have hprod : 0 < αa * αb := Nat.mul_pos h0a h0b
  have hle : Nat.lcm αa αb ≤ αa * αb := Nat.le_of_dvd hprod hdvd
  have h1 : αa * αb ≤ αa * b := Nat.mul_le_mul_left αa hb
  have h2 : αa * b < a * b := Nat.mul_lt_mul_of_pos_right ha hb0
  omega

/-! ## 5. Primos distintos son coprimos -/

/-- **Dos primos distintos son coprimos.**  El `gcd` divide a los dos, y la
lista de divisores de un primo solo tiene `1` y el propio primo: quitar el caso
`p` deja `1`.  Es `primo_dvd_self` de H76, sin aritmetica nueva. -/
theorem coprimo_de_distintos (p q : Nat) (hp : Primo p) (hq : Primo q) (hpq : p ≠ q) :
    Nat.Coprime p q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hp1 : 1 < p := hp.1
  rcases primo_dvd_self p (Nat.gcd p q) hp (Nat.gcd_dvd_left p q) with h1 | h1
  · exact h1
  · exfalso
    have hgp : p ∣ q := h1 ▸ Nat.gcd_dvd_right p q
    rcases primo_dvd_self q p hq hgp with h2 | h2
    · omega
    · exact hpq h2

/-! ## 6. Las dos islas entran en la caracterizacion -/

/-- Cada potencia de primo ya tiene rango, y es el de H99. -/
theorem esRangoTorre (p : Nat) (hp : Primo p) (k : Nat) (hk : 1 ≤ k) :
    EsRango (p ^ k) (alfaTorre p k) :=
  fun n => fib_alfa_torre p hp k n hk

/-- El nivel `1` de la torre es el `rango p` de H98: las dos islas coinciden. -/
theorem esRangoPrimo (p : Nat) (hp : Primo p) : EsRango p (rango p) := by
  have h := esRangoTorre p hp 1 (by decide)
  simpa [EsRango, alfaTorre_uno] using h

/-- La cota no estricta del nivel `k`, que es lo que hace falta del segundo
factor: `alfa_(p^k) <= p^k`. -/
theorem alfaTorre_le (p : Nat) (hp : Primo p) (h2 : p ≠ 2) (h5 : p ≠ 5)
    (k : Nat) (hk : 1 ≤ k) : alfaTorre p k ≤ p ^ k :=
  Nat.le_of_lt (alfaTorre_menor_primo p hp h2 h5 k hk)

/-! ## 7. El compuesto con dos primos -/

/-- **El rango de `p^k q^l`.**  Para primos distintos, el rango del producto de
dos torres es el `lcm` de los dos rangos.  Es la primera vez que el arbol
enuncia el rango de un modulo con dos primos. -/
theorem esRango_dos_torres (p q : Nat) (hp : Primo p) (hq : Primo q) (hpq : p ≠ q)
    (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    EsRango (p ^ k * q ^ l) (Nat.lcm (alfaTorre p k) (alfaTorre q l)) :=
  esRangoMul (p ^ k) (q ^ l) (alfaTorre p k) (alfaTorre q l)
    ((coprimo_de_distintos p q hp hq hpq).pow k l)
    (esRangoTorre p hp k hk) (esRangoTorre q hq l hl)

/-- **La cota de H77 en un compuesto de dos primos.**
`alfa_(p^k q^l) = lcm(alfa_(p^k), alfa_(q^l)) < p^k q^l` para primos fuera de
`{2, 5}`.  El `25` de H99 no estorba: `alfa_25 = 25` y aun asi `lcm` con el
rango del otro primo se queda corto. -/
theorem alfa_compuesta_menor (p q : Nat) (hp : Primo p) (hq : Primo q) (_hpq : p ≠ q)
    (h2p : p ≠ 2) (h5p : p ≠ 5) (h2q : q ≠ 2) (h5q : q ≠ 5)
    (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    Nat.lcm (alfaTorre p k) (alfaTorre q l) < p ^ k * q ^ l :=
  lcm_menor_mul (alfaTorre_pos p hp k hk) (alfaTorre_pos q hq l hl)
    (alfaTorre_menor_primo p hp h2p h5p k hk)
    (alfaTorre_le q hq h2q h5q l hl)

/-- **El cierre compuesto.**  Las dos caras juntas: el rango del producto de dos
torres es su `lcm`, y ese `lcm` baja estrictamente del producto de los modulos.
Es el paso de induccion del caso general, con el enunciado completo. -/
theorem cierre_compuesto (p q : Nat) (hp : Primo p) (hq : Primo q) (hpq : p ≠ q)
    (h2p : p ≠ 2) (h5p : p ≠ 5) (h2q : q ≠ 2) (h5q : q ≠ 5)
    (k l : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    EsRango (p ^ k * q ^ l) (Nat.lcm (alfaTorre p k) (alfaTorre q l)) ∧
      Nat.lcm (alfaTorre p k) (alfaTorre q l) < p ^ k * q ^ l :=
  ⟨esRango_dos_torres p q hp hq hpq k l hk hl,
    alfa_compuesta_menor p q hp hq hpq h2p h5p h2q h5q k l hk hl⟩

/-! ## 8. Los valores, para que el auditor vea el motor en marcha -/

/-- `alfa_9 = 6` y `alfa_5 = 5`: el `lcm` del compuesto `45` es `30`, y
`30 < 45`.  El primer factor baja (`6 < 9`) y el segundo no (`5 = 5`): la cota
compuesta no necesita que **los dos** bajen. -/
theorem lcm_nueve_cinco : Nat.lcm (alfaTorre 3 2) (alfaTorre 5 1) = 30 := by
  rw [alfaTorre_tres_cuadrado, alfaTorre_uno]
  decide

/-- `30 < 45`: el compuesto `9 * 5 = 45` tiene rango estricto pese a que el
factor `5` este en el borde. -/
theorem lcm_nueve_cinco_menor : Nat.lcm (alfaTorre 3 2) (alfaTorre 5 1) < 9 * 5 := by
  rw [lcm_nueve_cinco]
  decide

/-- `alfa_9 = 6` y `alfa_25 = 25`: el `lcm` del compuesto `225` es `150`, y
`150 < 225`.  Es el caso que H99 marcaba como borde: el primo ramificado da
igualdad en su torre y aun asi el producto baja. -/
theorem lcm_nueve_veinticinco : Nat.lcm (alfaTorre 3 2) (alfaTorre 5 2) = 150 := by
  rw [alfaTorre_tres_cuadrado, alfaTorre_cinco_cuadrado]
  decide

/-- `150 < 225`: la cota estricta en el compuesto de dos torres del mismo par de
primos que bloqueaba H77. -/
theorem lcm_nueve_veinticinco_menor :
    Nat.lcm (alfaTorre 3 2) (alfaTorre 5 2) < 9 * 25 := by
  rw [lcm_nueve_veinticinco]
  decide

end CierreCompuestoH100
