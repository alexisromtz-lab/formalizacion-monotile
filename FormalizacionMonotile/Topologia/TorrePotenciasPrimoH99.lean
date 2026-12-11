import FormalizacionMonotile.Topologia.CotaAlphaIncondicionalH98

/-!
  H99: la torre de potencias deja de entrar como dato.

  H84--H93 describieron el orden de `phi` modulo `p^k` con una escalera que
  entraba como hipotesis: `hord : forall k, EsOrdenMod (p^k) phi (ord k)`.
  H98 cerro el nivel `k = 1` para todo primo, con el testigo uniforme
  `techo p = p (p-1) (p+1)`.  Aqui se cierra el resto de la torre con un solo
  paso de anillo: si `phi^M = 1 (mod p^k)` entonces
  `phi^(M p) = 1 (mod p^(k+1))`.  Iterado, el testigo del nivel 1 sirve en
  todos los niveles:

      `phi^(techo p * p^(k-1)) = 1 (mod p^k)`   para todo `k >= 1`.

  ## 1. El levantamiento

  `pot_desplazado` de H86 dice `(1 + x)^q = 1 + q x + x^2 b`.  Con
  `x = p^k alpha` el termino lineal es `p^(k+1) alpha` y el error es
  `p^(2k) (alpha^2 b)`, que ya es multiplo de `p^(k+1)` porque `2k >= k + 1`
  en cuanto `k >= 1`.  No hace falta el binomio, ni la primalidad de `p`, ni el
  coeficiente `C(p,2)`: es el mismo argumento de `levantamiento_alto`, con un
  peldano menos de exigencia.  La unica traduccion previa es leer la
  congruencia como igualdad desplazada, `x = 1 + p^k alpha`
  (`cong_desplazado`).

  ## 2. El orden en cada nivel

  `ordenDe` de H94 convierte el testigo levantado en el orden minimo, y con el
  `fib_iff_alfa` de H93 la formula del rango de aparicion vale en el nivel `k`:

      `p^k | F_(2n)  <==>  alfaTorre p k | n`,
      `alfaTorre p k = ordenDe (p^k) (techo p * p^(k-1)) / gcd(., 4)`.

  El nivel `1` coincide con el `rango` de H98 (`alfaTorre_uno`).

  ## 3. La cota que H77 pedia, ahora en toda la torre

  `orden_minimo` da `alfaTorre p k | rango p * p^(k-1)`: el orden del nivel `k`
  divide al orden del nivel 1 levantado, y el `gcd` con `4` no cambia nada
  porque `p^(k-1)` es impar.  De ahi

      `alfa_(p^k) <= alfa_p * p^(k-1)`,

  y si `alfa_p < p` (H98, todo primo fuera de `{2, 5}`) entonces
  `alfa_(p^k) < p^k`.  Es la desigualdad de H77 (`f n < n`) valida en toda la
  torre de potencias, no solo en los primos.

  ## El caso `25`, que es el que bloqueaba H77

  En `p = 5` la cota es `alfa_(5^k) <= 5^k` y es exacta en `k = 2`:
  `alfa_25 = 25` (`alfaTorre_cinco_cuadrado`).  No es un contraejemplo a la
  cota: es la igualdad que H77 no podia absorber porque pedia `<` para todo
  compuesto.  `5` es el primo ramificado (`5 = (2 phi - 1)^2`), el unico donde
  `alfa_p = p`, y por eso el descenso de H98 se hace sobre primos y no sobre
  todos los enteros.  El kernel confirma las dos caras: `alfa_9 = 6 < 9` y
  `alfa_25 = 25`.

  ## Lo que queda probado y lo que no

  Probado: el levantamiento del orden de un peldano a otro sin binomio, el
  orden y el rango de aparicion en **todo** nivel `p^k` como teorema (no como
  dato), la compatibilidad con el nivel 1, y las cotas
  `alfa_(p^k) <= alfa_p p^(k-1)` y `alfa_(p^k) < p^k` para `p != 2, 5`.

  No probado, y no se insinua: nada sobre `ProfundidadDefecto` (la meseta de
  H91 sigue entrando como dato cuando se quiere la forma exacta
  `alfa_(p^k) = alfa_p p^(k-s)`); nada de homologia; y la cota superior de la
  torre es una desigualdad, no una igualdad: el cociente
  `alfa_p p^(k-1) / alfa_(p^k)` puede ser `p` (caso escindido) o `1`.
-/

set_option maxHeartbeats 1000000

namespace TorrePotenciasPrimoH99

open LevantamientoBinomialH86
open EscaleraImparH88
open AnatomiaColisionesH76
open OrdenConstructivoH94
open PuenteOrdenImparH89
open TorreAlphaExactaH93
open CotaAlphaIncondicionalH98
open LeyTresSumandosAntiprismaH66

/-! ## 1. El levantamiento de un peldano -/

/-- **Leer la congruencia como desplazamiento.**  Si `x` es congruente con `1`
modulo `m`, existe `alpha` con `x = 1 + m alpha`.  Es la forma que necesita
`pot_desplazado`; las dos componentes se leen por separado. -/
theorem cong_desplazado (m : Nat) (x : ZPhi) (h : CongZPhi m x uno) :
    ∃ α : ZPhi, x = uno ⊞ esc (m : Int) α := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  simp only [uno] at ha hb
  refine ⟨⟨a, b⟩, ?_⟩
  ext <;> simp only [mas, esc, uno] <;> omega

/-- **Sumar algo congruente con `0`** a algo congruente con `1` deja la clase
en `1`.  Es la composicion de `cong_mas_der` con el representante desplazado. -/
theorem cong_mas_cero (m : Nat) (x y : ZPhi) (hx : CongZPhi m x uno)
    (hy : CongZPhi m y cero) : CongZPhi m (x ⊞ y) uno := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hy
  refine ⟨⟨a + c, ?_⟩, ⟨b + d, ?_⟩⟩ <;>
    simp only [mas, uno, cero, Int.mul_add] at ha hb hc hd ⊢ <;> omega

/-- **El peldano de la torre.**  Si `phi^M = 1 (mod p^k)` con `k >= 1`,
entonces `phi^(M p) = 1 (mod p^(k+1))`.  El termino lineal del binomio sube un
peldano y el cuadratico ya estaba un peldano mas arriba. -/
theorem levantamiento_escalera (q k : Nat) (hk : 1 ≤ k) (x : ZPhi)
    (h : CongZPhi (q ^ k) x uno) :
    CongZPhi (q ^ (k + 1)) (pot q x) uno := by
  obtain ⟨α, hx⟩ := cong_desplazado (q ^ k) x h
  rw [hx]
  show CongZPhi (q ^ (k + 1)) (pot q (uno ⊞ esc ((q : Int) ^ k) α)) uno
  obtain ⟨b, hb⟩ := pot_desplazado q (esc ((q : Int) ^ k) α)
  have h1 : esc ((q : Int)) (esc ((q : Int) ^ k) α) = esc ((q : Int) ^ (k + 1)) α := by
    rw [esc_comp, Int.mul_comm ((q : Int)) ((q : Int) ^ k), ← Int.pow_succ]
  have h2 : cuad (esc ((q : Int) ^ k) α) ⊠ b =
      esc (((q : Int) ^ k) * ((q : Int) ^ k)) (cuad α ⊠ b) := by
    rw [cuad_esc, ← esc_por]
  have hdiv : ((q : Int) ^ (k + 1)) ∣ ((q : Int) ^ k) * ((q : Int) ^ k) := by
    rw [← Int.pow_add]
    exact ⟨(q : Int) ^ (k + k - (k + 1)), by
      rw [← Int.pow_add]
      congr 1
      omega⟩
  rw [hb, h1, h2]
  have hA : CongZPhi (q ^ (k + 1)) (uno ⊞ esc ((q : Int) ^ (k + 1)) α) uno := by
    rw [cong_mas_der (q ^ (k + 1)) uno (esc ((q : Int) ^ (k + 1)) α)]
    exact cong_esc_cero (q ^ (k + 1)) _ _ ⟨1, by simp [Int.pow_succ]⟩
  have hB : CongZPhi (q ^ (k + 1)) (esc (((q : Int) ^ k) * ((q : Int) ^ k))
      (cuad α ⊠ b)) cero :=
    cong_esc_cero (q ^ (k + 1)) _ _ hdiv
  exact cong_mas_cero (q ^ (k + 1)) _ _ hA hB

/-! ## 2. El testigo uniforme en toda la torre -/

/-- `p^k = p * p^(k-1)` para `k >= 1`: la forma que hace avanzar el peldano. -/
theorem pow_escalon (p k : Nat) (hk : 1 ≤ k) : p ^ k = p * p ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  show p ^ (j + 1) = p * p ^ j
  rw [Nat.pow_succ, Nat.mul_comm]

/-- **El testigo del nivel 1 sirve en todo nivel.**  De
`phi^M = 1 (mod p)` sale `phi^(M p^(k-1)) = 1 (mod p^k)` por induccion en `k`,
multiplicando el exponente por `p` en cada paso. -/
theorem cong_torre_aux (p M : Nat) (h : CongZPhi p (pot M phi) uno) :
    ∀ j, CongZPhi (p ^ (j + 1)) (pot (M * p ^ j) phi) uno := by
  intro j
  induction j with
  | zero => simpa using h
  | succ j ih =>
      have hstep := levantamiento_escalera p (j + 1) (by omega)
        (pot (M * p ^ j) phi) ih
      have hexp : pot (M * p ^ (j + 1)) phi =
          pot p (pot (M * p ^ j) phi) := by
        rw [← pot_mul]
        congr 1
        rw [Nat.pow_succ]
        ac_rfl
      exact hexp ▸ hstep

theorem cong_torre (p M : Nat) (h : CongZPhi p (pot M phi) uno) :
    ∀ k, 1 ≤ k → CongZPhi (p ^ k) (pot (M * p ^ (k - 1)) phi) uno := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact cong_torre_aux p M h j

/-! ## 3. El orden y el rango de aparicion en el nivel `k` -/

/-- El orden de `phi` modulo `p^k`, con el testigo levantado del nivel 1. -/
def ordTorre (p k : Nat) : Nat :=
  ordenDe (p ^ k) (techo p * p ^ (k - 1))

/-- El rango de aparicion en el nivel `k`: `alpha_(p^k)`. -/
def alfaTorre (p k : Nat) : Nat :=
  ordTorre p k / Nat.gcd (ordTorre p k) 4

/-- **El orden existe en todo nivel.**  El testigo levantado es positivo y
devuelve `1`, asi que `ordenDe` cumple la definicion completa de `EsOrdenMod`.
Esto descarga la hipotesis `hord` de H84--H93 en el caso de potencias de primo. -/
theorem esOrdenTorre (p : Nat) (hp : Primo p) (k : Nat) (hk : 1 ≤ k) :
    EsOrdenMod (p ^ k) phi (ordTorre p k) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hM : 0 < techo p * p ^ (k - 1) :=
    Nat.mul_pos (techo_pos p hp) (Nat.pow_pos hp0)
  exact esOrdenMod_ordenDe (p ^ k) (techo p * p ^ (k - 1)) hM
    (cong_torre p (techo p) (cong_techo p hp) k hk)

/-- **La formula del rango de aparicion en el nivel `k`.**  `p^k` divide a
`F_(2n)` exactamente cuando `alfa_(p^k)` divide a `n`, sin hipotesis de orden. -/
theorem fib_alfa_torre (p : Nat) (hp : Primo p) (k n : Nat) (hk : 1 ≤ k) :
    (((p ^ k : Nat)) : Int) ∣ fib (2 * n) ↔ alfaTorre p k ∣ n := by
  have hp0 : 0 < p := by have := hp.1; omega
  exact fib_iff_alfa (p ^ k) (ordTorre p k) (Nat.pow_pos hp0)
    (esOrdenTorre p hp k hk) n

/-- El rango de la torre es positivo en todo nivel. -/
theorem alfaTorre_pos (p : Nat) (hp : Primo p) (k : Nat) (hk : 1 ≤ k) :
    0 < alfaTorre p k := by
  have hd := orden_pos (p ^ k) phi (ordTorre p k) (esOrdenTorre p hp k hk)
  have hg : 0 < Nat.gcd (ordTorre p k) 4 := Nat.gcd_pos_of_pos_left 4 hd
  exact Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left (ordTorre p k) 4)) hg

/-! ## 4. La cota del rango en la torre -/

/-- **El orden del nivel `k` divide al del nivel 1 levantado.**
`alfa_(p^k) | alfa_p * p^(k-1)`: el `gcd` con `4` no ve el factor impar
`p^(k-1)`, y la cancelacion del `4` es `dvd_cuatro_iff_div` de H93. -/
theorem alfaTorre_dvd (p : Nat) (hp : Primo p) (k : Nat) (hk : 1 ≤ k) :
    alfaTorre p k ∣ rango p * p ^ (k - 1) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hord := ordPhi_spec p hp
  have hdpos : 0 < ordTorre p k :=
    orden_pos (p ^ k) phi (ordTorre p k) (esOrdenTorre p hp k hk)
  have hcong : CongZPhi (p ^ k) (pot (ordPhi p * p ^ (k - 1)) phi) uno :=
    cong_torre p (ordPhi p) (orden_cong p phi (ordPhi p) hord) k hk
  have hexppos : 0 < ordPhi p * p ^ (k - 1) :=
    Nat.mul_pos (orden_pos p phi (ordPhi p) hord) (Nat.pow_pos hp0)
  have hdvd : ordTorre p k ∣ ordPhi p * p ^ (k - 1) :=
    orden_minimo (p ^ k) phi (ordTorre p k) (esOrdenTorre p hp k hk)
      (ordPhi p * p ^ (k - 1)) hexppos hcong
  have hg : Nat.gcd (ordPhi p) 4 ∣ ordPhi p := Nat.gcd_dvd_left (ordPhi p) 4
  have hfac : ordPhi p = Nat.gcd (ordPhi p) 4 * rango p := by
    unfold rango
    exact (Nat.mul_div_cancel' hg).symm
  have hkey : Nat.gcd (ordPhi p) 4 * (rango p * p ^ (k - 1)) =
      ordPhi p * p ^ (k - 1) := by
    rw [← Nat.mul_assoc, ← hfac]
  have hdg : ordTorre p k ∣ Nat.gcd (ordPhi p) 4 * (rango p * p ^ (k - 1)) := by
    rw [hkey]
    exact hdvd
  have hgX : Nat.gcd (ordPhi p) 4 * (rango p * p ^ (k - 1)) ∣
      4 * (rango p * p ^ (k - 1)) :=
    Nat.mul_dvd_mul_right (Nat.gcd_dvd_right (ordPhi p) 4) _
  have h4 : ordTorre p k ∣ 4 * (rango p * p ^ (k - 1)) :=
    Nat.dvd_trans hdg hgX
  exact (dvd_cuatro_iff_div (ordTorre p k) (rango p * p ^ (k - 1)) hdpos).1 h4

/-- **La cota de H77 en toda la torre.**
`alfa_(p^k) <= alfa_p * p^(k-1)`; con `alfa_p < p` el rango del nivel `k` es
estrictamente menor que `p^k`. -/
theorem alfaTorre_menor (p : Nat) (hp : Primo p) (k : Nat) (hk : 1 ≤ k)
    (hlt : rango p < p) : alfaTorre p k < p ^ k := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hppos : 0 < p ^ (k - 1) := Nat.pow_pos hp0
  have hle : alfaTorre p k ≤ rango p * p ^ (k - 1) :=
    Nat.le_of_dvd (Nat.mul_pos (rango_pos p hp) hppos) (alfaTorre_dvd p hp k hk)
  have hpk : rango p * p ^ (k - 1) < p * p ^ (k - 1) :=
    Nat.mul_lt_mul_of_pos_right hlt hppos
  have hpeq : p * p ^ (k - 1) = p ^ k := (pow_escalon p k hk).symm
  omega

/-- **La cota, para todo primo fuera de `{2, 5}`.**  Es la desigualdad de H77
(`f n < n`) sobre toda la torre de potencias, no solo en los primos. -/
theorem alfaTorre_menor_primo (p : Nat) (hp : Primo p) (h2 : p ≠ 2) (h5 : p ≠ 5)
    (k : Nat) (hk : 1 ≤ k) : alfaTorre p k < p ^ k :=
  alfaTorre_menor p hp k hk (rango_menor p hp h2 h5)

/-! ## 5. Compatibilidad con el nivel 1 -/

/-- En `k = 1` el orden de la torre es el de H98. -/
theorem ordTorre_uno (p : Nat) : ordTorre p 1 = ordPhi p := by
  unfold ordTorre ordPhi
  rw [Nat.pow_one, Nat.pow_zero, Nat.mul_one]

/-- En `k = 1` el rango de la torre es el `rango p` de H98: la torre extiende
la definicion del nivel 1, no la cambia. -/
theorem alfaTorre_uno (p : Nat) : alfaTorre p 1 = rango p := by
  unfold alfaTorre rango
  rw [ordTorre_uno]

/-- La cota de la torre recupera `rango p < p` en `k = 1`. -/
theorem alfaTorre_uno_menor (p : Nat) (hp : Primo p) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    alfaTorre p 1 < p := by
  rw [alfaTorre_uno]
  exact rango_menor p hp h2 h5

/-! ## 6. Los dos testigos: la cota es estricta en `3` y exacta en `25` -/

/-- `alfa_9 = 6`: el nivel `2` de `3` es `6 = alpha_3 * 3`, y `6 < 9`.  La cota
`alfa_(p^k) <= alfa_p p^(k-1)` es exacta aqui. -/
theorem alfaTorre_tres_cuadrado : alfaTorre 3 2 = 6 := by
  unfold alfaTorre ordTorre
  decide

/-- `alfa_25 = 25`: el primo ramificado iguala la cota, `5^2 = 25`.  Es el caso
que H77 no podia absorber pidiendo `<` para todo compuesto. -/
theorem alfaTorre_cinco_cuadrado : alfaTorre 5 2 = 25 := by
  unfold alfaTorre ordTorre
  decide

/-- La desigualdad estricta en el caso no ramificado, ya calculada. -/
theorem alfaTorre_tres_menor : alfaTorre 3 2 < 3 ^ 2 := by
  rw [alfaTorre_tres_cuadrado]
  decide

/-- En el primo ramificado la cota se cumple con igualdad: `alfa_25 = 25`. -/
theorem alfaTorre_cinco_igual : alfaTorre 5 2 = 5 ^ 2 := by
  rw [alfaTorre_cinco_cuadrado]

end TorrePotenciasPrimoH99
