import FormalizacionMonotile.Topologia.BaseImparRamificacionH87

/-!
  H88: el levantamiento para todo impar y todo `k`, la escalera de `q^j` y la
  ramificacion de `5` en todos los niveles.

  H86 probo el levantamiento `(1 + q^k alpha)^q = 1 + q^(k+1) alpha
  (mod q^(k+2))` para `k >= 2` y todo `q`; H87 probo el escalon `k = 1` para
  todo `q = 2m+1` impar.  Las dos mitades se juntan aqui en un solo teorema
  (`levantamiento_impar`), sin casos sueltos: el unico caso que hay que separar
  es el que la aritmetica impone, `k = 1` (expansion de orden 3, `tri q`) frente
  a `k >= 2` (el error ya es `q^(2k)`).

  Con el levantamiento en la mano se itera.  La escalera es

      (1 + q^k alpha)^(q^j) = 1 + q^(k+j) alpha   (mod q^(k+j+1))

  para todo impar `q`, todo `k >= 1` y todo `j` (`escalera_impar`): cada paso
  de Frobenius sube exactamente un escalon de valoracion, y no mas.  El paso
  inductivo no es una composicion ciega de congruencias — eso solo daria el
  mismo modulo — hace falta absorber el error: de
  `x = 1 + q^(k+j) alpha + q^(k+j+1) gamma` se sigue
  `x^q = (1 + q^(k+j)(alpha + q gamma))^q`, el levantamiento actua sobre
  `alpha + q gamma` y el termino nuevo `q^(k+j+2) gamma` ya es invisible modulo
  `q^(k+j+2)`.  Esa absorcion es `cong_sube_escalon`.

  La segunda mitad es la ramificacion.  `pi5 = 2 phi - 1` cumple `pi5^2 = 5`
  (H87), asi que en `Z[phi]` **todos** los `5^k` son cuadrados,
  `pi5^(2k) = 5^k` (`pot_pi5`), y `5` no deja de ramificarse al subir de nivel:
  `pi5^(2k)` es `0 (mod 5^k)` pero `pi5` no es invertible modulo `5^k` para
  ningun `k` (`pi5_no_unidad_nivel`).  Si lo fuera, multiplicar por `pi5`
  daria `5^k u = pi5 (mod 5^k)` y, bajando a modulo `5`, `0 = pi5 (mod 5)`, que
  es falso porque las componentes de `pi5` son `-1` y `2`.

  ## Lo que estos teoremas son y lo que no son

  Son cuentas exactas en `Z[phi]` sobre `Int`: levantamiento, iteracion y
  ramificacion.  Lo que no se demuestra aqui — ni se insinua — es que el orden
  del grupo de unidades de `Z[phi]/(q^k)` siga la escalera de H84; eso sigue
  entrando como `hesc` y sigue siendo medicion.  La escalera de aqui es la del
  **levantamiento de valoracion** (cuanto sube el exponente de `q` al elevar a
  `q`), que es la mitad aritmetica de la torre; la mitad de grupo no esta.

  El falsador que acompaño esta formalizacion (modelo exacto de `Z[phi]` con
  enteros puros, efimero y no versionado) midio la escalera en `7020` casos
  (`q` impar de `3` a `79`, `k` de `1` a `5`, `j` de `0` a `8`, coeficientes
  aleatorios) sin encontrar discrepancias, comprobo `pi5^(2k) = 5^k` exacto
  hasta `k = 60`, la nilpotencia hasta `k = 8` y barrio el anillo entero para
  descartar que `pi5` sea invertible modulo `5^k` con `k = 1, 2, 3`.  Tambien
  midio que el exponente `+1` es exacto: en `q = 3`, `k = 1`, `j = 1`, `3` de
  `5` testigos rompen el enunciado un escalon mas arriba, asi que la cota no se
  puede apretar sin hipotesis sobre `alpha`.
-/

set_option maxHeartbeats 1000000

namespace EscaleraImparH88

open LevantamientoBinomialH86
open BaseImparRamificacionH87

/-! ## 1. Debilitar el modulo, invertir la congruencia y potencia de sumas -/

/-- Si `x = y (mod m)` y `d | m`, entonces `x = y (mod d)`. -/
theorem cong_mod_menor (d m : Nat) (x y : ZPhi) (h : CongZPhi m x y)
    (hdiv : (d : Int) ∣ (m : Int)) : CongZPhi d x y :=
  ⟨Int.dvd_trans hdiv h.1, Int.dvd_trans hdiv h.2⟩

/-- Una congruencia es una igualdad salvo un multiplo escalar: de
`x = y (mod m)` se saca el testigo `g` con `x = y + m g`, que es la forma que
necesita la absorcion de la escalera. -/
theorem eq_of_cong (m : Nat) (x y : ZPhi) (h : CongZPhi m x y) :
    ∃ g : ZPhi, x = y ⊞ esc (m : Int) g := by
  obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩ := h
  refine ⟨⟨c1, c2⟩, ?_⟩
  ext <;> simp only [mas, esc] <;> omega

/-- La potencia es aditiva en el exponente. -/
theorem pot_add (i j : Nat) (x : ZPhi) : pot (i + j) x = pot i x ⊠ pot j x := by
  induction j with
  | zero =>
      rw [Nat.add_zero]
      exact (por_uno (pot i x)).symm
  | succ j ih =>
      rw [show i + (j + 1) = (i + j) + 1 from by omega]
      rw [pot_succ, ih, pot_succ, por_assoc]

/-- La potencia es multiplicativa en el exponente: iterar `j` veces el paso de
`i` es elevar a `i * j`. -/
theorem pot_mul (i j : Nat) (x : ZPhi) : pot (i * j) x = pot i (pot j x) := by
  induction i with
  | zero =>
      rw [Nat.zero_mul]
      rfl
  | succ i ih =>
      rw [Nat.succ_mul]
      rw [pot_add]
      rw [pot_succ]
      rw [ih]

/-- `5` divide a `5^k` para `k >= 1` (en `k = 0` es falso, y por eso la
hipotesis). -/
theorem cinco_dvd_pot (k : Nat) (hk : 1 ≤ k) : (5 : Int) ∣ ((5 ^ k : Nat) : Int) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.pow_succ, Int.natCast_mul]
  exact ⟨((5 : Nat) ^ j : Int), by int_ring⟩

/-- `(m) * 1` como elemento del anillo es congruente con `0` modulo `m`. -/
theorem esc_self_cero (m : Nat) : CongZPhi m (esc (m : Int) uno) cero :=
  cong_esc_cero m (m : Int) uno ⟨1, by rw [Int.mul_one]⟩

/-! ## 2. El levantamiento para todo impar y todo `k >= 1` -/

/-- **El levantamiento completo.**  Para todo impar `q = 2m+1` y todo `k >= 1`,

    (1 + q^k alpha)^q = 1 + q^(k+1) alpha   (mod q^(k+2))

Las dos mitades ya estaban: `k = 1` es la expansion de orden 3 de H87 (donde
`tri q = q m` mata el `q` sobrante) y `k >= 2` es el error `q^(2k)` de H86.
Aqui solo se juntan; el `k` sigue siendo el mismo en las dos. -/
theorem levantamiento_impar (m k : Nat) (hk : 1 ≤ k) (alpha : ZPhi) :
    CongZPhi ((2 * m + 1) ^ (k + 2))
      (pot (2 * m + 1) (uno ⊞ esc (((2 * m + 1 : Nat) : Int) ^ k) alpha))
      (uno ⊞ esc (((2 * m + 1 : Nat) : Int) ^ (k + 1)) alpha) := by
  rcases Nat.eq_or_lt_of_le hk with h1 | h2
  · have hk1 : k = 1 := h1.symm
    subst hk1
    rw [show (1 + 2 : Nat) = 3 from rfl, Int.pow_one]
    rw [show (1 + 1 : Nat) = 2 from rfl, ← natCast_pot (2 * m + 1) 2]
    exact levantamiento_base_impar m alpha
  · exact levantamiento_alto (2 * m + 1) k h2 alpha

/-! ## 3. La escalera: cada paso de Frobenius sube un escalon -/

/-- **La absorcion del error.**  Si `x` ya esta en el escalon `s`,
`x = 1 + q^s alpha (mod q^(s+1))`, entonces `x^q` esta en el escalon `s+1`,
`x^q = 1 + q^(s+1) alpha (mod q^(s+2))`.  El testigo `g` del error entra en el
desplazamiento (`alpha + q g`) y su aporte `q^(s+2) g` desaparece justo en el
modulo nuevo. -/
theorem cong_sube_escalon (m s : Nat) (hs : 1 ≤ s) (x alpha : ZPhi)
    (h : CongZPhi ((2 * m + 1) ^ (s + 1)) x
      (uno ⊞ esc (((2 * m + 1 : Nat) : Int) ^ s) alpha)) :
    CongZPhi ((2 * m + 1) ^ (s + 2)) (pot (2 * m + 1) x)
      (uno ⊞ esc (((2 * m + 1 : Nat) : Int) ^ (s + 1)) alpha) := by
  obtain ⟨g, hg⟩ := eq_of_cong ((2 * m + 1) ^ (s + 1)) x _ h
  have h1 : esc ((((2 * m + 1) ^ (s + 1) : Nat) : Int)) g
      = esc (((2 * m + 1 : Nat) : Int) ^ s) (esc (((2 * m + 1 : Nat) : Int)) g) := by
    rw [natCast_pot, Int.pow_succ, ← esc_comp]
  have h2 : (uno ⊞ esc (((2 * m + 1 : Nat) : Int) ^ s) alpha) ⊞
        esc (((2 * m + 1 : Nat) : Int) ^ s) (esc (((2 * m + 1 : Nat) : Int)) g)
      = uno ⊞ esc (((2 * m + 1 : Nat) : Int) ^ s) (alpha ⊞ esc (((2 * m + 1 : Nat) : Int)) g) := by
    rw [mas_assoc, ← esc_mas]
  rw [hg, h1, h2]
  have hl := levantamiento_impar m s hs (alpha ⊞ esc (((2 * m + 1 : Nat) : Int)) g)
  refine cong_trans ((2 * m + 1) ^ (s + 2)) _ _ _ hl ?_
  have h3 : esc (((2 * m + 1 : Nat) : Int) ^ (s + 1))
        (alpha ⊞ esc (((2 * m + 1 : Nat) : Int)) g)
      = esc (((2 * m + 1 : Nat) : Int) ^ (s + 1)) alpha ⊞
        esc ((((2 * m + 1) ^ (s + 2) : Nat) : Int)) g := by
    rw [esc_mas, esc_comp, natCast_pot, ← Int.pow_succ]
  rw [h3]
  have h4 : CongZPhi ((2 * m + 1) ^ (s + 2)) (esc ((((2 * m + 1) ^ (s + 2) : Nat) : Int)) g) cero :=
    cong_esc_cero _ _ _ ⟨1, by rw [Int.mul_one]⟩
  have h5 : CongZPhi ((2 * m + 1) ^ (s + 2))
      (uno ⊞ (esc (((2 * m + 1 : Nat) : Int) ^ (s + 1)) alpha ⊞
        esc ((((2 * m + 1) ^ (s + 2) : Nat) : Int)) g))
      (uno ⊞ esc (((2 * m + 1 : Nat) : Int) ^ (s + 1)) alpha) := by
    have hz : CongZPhi ((2 * m + 1) ^ (s + 2))
        (esc (((2 * m + 1 : Nat) : Int) ^ (s + 1)) alpha ⊞
          esc ((((2 * m + 1) ^ (s + 2) : Nat) : Int)) g)
        (esc (((2 * m + 1 : Nat) : Int) ^ (s + 1)) alpha) := by
      have hh := cong_mas ((2 * m + 1) ^ (s + 2))
        (esc (((2 * m + 1 : Nat) : Int) ^ (s + 1)) alpha)
        (esc (((2 * m + 1 : Nat) : Int) ^ (s + 1)) alpha)
        (esc ((((2 * m + 1) ^ (s + 2) : Nat) : Int)) g) cero
        (cong_refl _ _) h4
      rwa [mas_cero] at hh
    exact cong_mas ((2 * m + 1) ^ (s + 2)) uno uno _ _ (cong_refl _ _) hz
  exact h5

/-- **La escalera.**  Para todo impar `q = 2m+1`, todo `k >= 1` y todo `j`,

    (1 + q^k alpha)^(q^j) = 1 + q^(k+j) alpha   (mod q^(k+j+1))

Cada iteracion sube exactamente un escalon de valoracion: la cota es la
correcta, no una mas floja. -/
theorem escalera_impar (m k j : Nat) (hk : 1 ≤ k) (alpha : ZPhi) :
    CongZPhi ((2 * m + 1) ^ (k + j + 1))
      (pot ((2 * m + 1) ^ j) (uno ⊞ esc (((2 * m + 1 : Nat) : Int) ^ k) alpha))
      (uno ⊞ esc (((2 * m + 1 : Nat) : Int) ^ (k + j)) alpha) := by
  induction j with
  | zero =>
      rw [Nat.pow_zero, pot_uno]
      exact cong_refl _ _
  | succ j ih =>
      have hmod : k + (j + 1) + 1 = k + j + 2 := by omega
      have hexp : k + (j + 1) = k + j + 1 := by omega
      rw [hmod, hexp]
      rw [show (2 * m + 1) ^ (j + 1) = (2 * m + 1) * (2 * m + 1) ^ j from by
        rw [Nat.pow_succ, Nat.mul_comm]]
      rw [pot_mul]
      exact cong_sube_escalon m (k + j) (by omega) _ alpha ih

/-! ## 4. La ramificacion de `5` en todos los niveles -/

/-- **Todos los `5^j` son cuadrados.**  `pi5^(2j) = 5^j`: la ramificacion de
H87 no se queda en el nivel 1, sube con `k`. -/
theorem pot_pi5 (j : Nat) : pot (2 * j) pi5 = esc ((5 : Int) ^ j) uno := by
  induction j with
  | zero =>
      rw [Nat.mul_zero, Int.pow_zero, esc_uno]
      rfl
  | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 2 from by omega]
      rw [pot_add, ih, pot_dos, show cuad pi5 = esc 5 uno from ramificacion_cinco,
        esc_por_esc, uno_por, ← Int.pow_succ]

/-- La forma cuadrada del nivel `k`: `(pi5^k)^2 = 5^k`. -/
theorem cinco_es_cuadrado_nivel (k : Nat) :
    cuad (pot k pi5) = esc (((5 ^ k : Nat) : Int)) uno := by
  show pot k pi5 ⊠ pot k pi5 = esc (((5 ^ k : Nat) : Int)) uno
  rw [← pot_add]
  rw [show k + k = 2 * k from by omega]
  rw [pot_pi5, natCast_pot]
  rfl

/-- `pi5^(2k)` es `0` modulo `5^k`: en el cociente, `pi5` es nilpotente de orden
`2k`. -/
theorem pi5_nilpotente_nivel (k : Nat) :
    CongZPhi (5 ^ k) (pot (2 * k) pi5) cero := by
  rw [pot_pi5]
  exact cong_esc_cero (5 ^ k) ((5 : Int) ^ k) uno ⟨1, by
    rw [Int.mul_one]
    exact (natCast_pot 5 k).symm⟩

/-- **`5` sigue ramificado en todo nivel.**  `pi5` no es una unidad modulo `5^k`
para ningun `k >= 1`: no existe `u` con `pi5 u = 1 (mod 5^k)`.  Si existiera,
multiplicar por `pi5` daria `5 u = pi5 (mod 5^k)` y, bajando a modulo `5`,
`0 = pi5`, que es falso. -/
theorem pi5_no_unidad_nivel (k : Nat) (hk : 1 ≤ k) (u : ZPhi) :
    ¬ CongZPhi (5 ^ k) (pi5 ⊠ u) uno := by
  intro h
  have hL : pi5 ⊠ (pi5 ⊠ u) = esc 5 u := by
    rw [← por_assoc, ramificacion_cinco, ← esc_por, uno_por]
  have h1 : CongZPhi (5 ^ k) (esc 5 u) pi5 := by
    have hh := cong_por (5 ^ k) pi5 pi5 (pi5 ⊠ u) uno (cong_refl _ _) h
    rwa [hL, por_uno] at hh
  have h2 : CongZPhi 5 (esc 5 u) cero :=
    cong_esc_cero 5 (5 : Int) u ⟨1, Int.mul_one 5⟩
  have h3 : CongZPhi 5 (esc 5 u) pi5 :=
    cong_mod_menor 5 (5 ^ k) _ _ h1 (cinco_dvd_pot k hk)
  have h4 : (5 : Int) ∣ (0 : Int) - pi5.re := (cong_trans 5 _ _ _ (cong_symm 5 _ _ h2) h3).1
  have h5 : (5 : Int) ∣ (0 : Int) - (-1 : Int) := by
    rwa [show pi5.re = (-1 : Int) from rfl] at h4
  obtain ⟨c, hc⟩ := h5
  omega

end EscaleraImparH88
