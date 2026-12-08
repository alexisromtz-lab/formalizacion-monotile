/-
  H63: multiplicidad de Eisenstein y coste logaritmico de `pellFast`.

  H62 dejo dos preguntas abiertas y este modulo las cierra por separado.

  * **A (multiplicidad).**  La forma de Eisenstein `Q a c = a^2 + a c + c^2`
    cuenta representaciones de dos maneras: todas las parejas `(a, c)` y solo
    las de segunda coordenada par, que es la imagen de `iota` (el anillo de
    conductor 2).  Se demuestra, sin recuentos a mano:

      - `Q a c` es par si y solo si `a` y `c` son pares, y entonces `4 | Q a c`
        (`Q_par_iff_ambos_pares`, `Q_par_cuatro`,
        `Q_dos_mod_cuatro_imposible`); por tanto no hay representaciones de un
        `m = 2 (mod 4)`;
      - si `m` es par, toda representacion tiene segunda coordenada par, de
        modo que las dos cuentas coinciden (`r_Q = r`);
      - si `m` es impar, la rotacion por las unidades de `Z[omega]` reparte las
        representaciones en orbitas de seis elementos: las seis imagenes
        `+-1`, `+-omega`, `+-omega^2` de una pareja testigo.  De las seis,
        exactamente dos tienen segunda coordenada par (el testigo y su
        opuesto), y la asignacion `(testigo, k) -> rot_k testigo` con
        `k = 0, 1, 2` es una biyeccion entre los testigos (segunda par) por
        tres rotaciones y todas las representaciones.  Luego `r_Q = 3 r`
        (`orbita_impar`, `rotK`, `sexto_inyectiva`,
        `biyeccion_multiplicidad`, `ley_multiplicidad_impar`).

  * **B (coste).**  `pellFast` se define por duplicacion: para `n >= 1` llama
    a `pellFast (n / 2)` y combina.  El numero de llamadas anidadas es
    `pasosPellFast n`, que se define con el mismo esquema y se acota a la vez
    por abajo y por arriba con potencias de dos:

      - `n < 2 ^ pasosPellFast n` y `2 ^ pasosPellFast n <= 2 n`
        (`pasosPellFast_menor`, `pasosPellFast_bound`), de donde
        `pasosPellFast n = n.log2 + 1` para `n >= 1`
        (`pasosPellFast_eq_log2`): el coste es exactamente `O(log n)` y no
        `O(n)`;
      - `pasosPellFast` itera la division por dos hasta cero
        (`pasosPellFast_itera`), que es la cadena real de llamadas de
        `pellFast`;
      - la busqueda binaria de H62 gasta a lo sumo su combustible
        `log2 (log2 H) + 1` (`costeBuscarAux_le`,
        `costeProfundidadRapida_le`, `costeProfundidadRapida_cota`): coste
        `O(log log H)`.

  Sin `sorry`, sin `admit`, sin `native_decide` y sin axiomas propios.
-/

import FormalizacionMonotile.Topologia.AnilloConductor2EisensteinYLogPellH62

set_option maxHeartbeats 1000000

namespace MultiplicidadEisensteinYCosteLogPellH63

open AnilloConductor2EisensteinYLogPellH62
open GiroEstabilidadH21

/-! ## 1. Paridad de la forma de Eisenstein -/

/-- Descomposicion de `Q` en parte par mas el residuo de las coordenadas:
`Q a c = 2 t + Q (a % 2) (c % 2)`.  Reduce la paridad de `Q` al caso de `0`
y `1` sin discutir productos cruzados. -/
theorem Q_decomp (a c : Int) :
    ∃ t : Int, Q a c = 2 * t + Q (a % 2) (c % 2) := by
  have ha : a = 2 * (a / 2) + a % 2 := by
    have := Int.mul_ediv_add_emod a 2; omega
  have hc : c = 2 * (c / 2) + c % 2 := by
    have := Int.mul_ediv_add_emod c 2; omega
  refine ⟨2 * (a / 2) * (a / 2) + 2 * (a / 2) * (a % 2) +
      2 * (a / 2) * (c / 2) + (a / 2) * (c % 2) + (c / 2) * (a % 2) +
      2 * (c / 2) * (c / 2) + 2 * (c / 2) * (c % 2), ?_⟩
  rw [ha, hc]
  simp only [Q]
  grind

/-- La paridad de `Q` solo depende de la paridad de las coordenadas. -/
theorem Q_mod2 (a c : Int) : Q a c % 2 = Q (a % 2) (c % 2) % 2 := by
  obtain ⟨t, ht⟩ := Q_decomp a c
  rw [ht]; omega

/-- **`Q` es par si y solo si las dos coordenadas son pares.** -/
theorem Q_par_iff_ambos_pares (a c : Int) :
    Q a c % 2 = 0 ↔ a % 2 = 0 ∧ c % 2 = 0 := by
  have ha01 := Int.emod_two_eq a
  have hc01 := Int.emod_two_eq c
  rw [Q_mod2]
  simp only [Q]
  rcases ha01 with ha | ha <;> rcases hc01 with hc | hc <;>
    rw [ha, hc] <;> decide

/-- Si `Q a c` es par, entonces es divisible por `4`: la forma solo toma los
residuos `0` y `1` modulo `4` (nunca `2`). -/
theorem Q_par_cuatro (a c : Int) (h : Q a c % 2 = 0) : Q a c % 4 = 0 := by
  obtain ⟨h1, h2⟩ := (Q_par_iff_ambos_pares a c).mp h
  obtain ⟨A, hA⟩ : ∃ A, a = 2 * A := ⟨a / 2, by omega⟩
  obtain ⟨C, hC⟩ : ∃ C, c = 2 * C := ⟨c / 2, by omega⟩
  rw [hA, hC]
  have hfac : Q (2 * A) (2 * C) = 4 * (A * A + A * C + C * C) := by
    simp only [Q]; grind
  rw [hfac]; omega

/-- **No hay representaciones con `Q a c = 2 (mod 4)`.** -/
theorem Q_dos_mod_cuatro_imposible (a c : Int) : Q a c % 4 ≠ 2 := by
  intro h
  have hq : Q a c = 4 * (Q a c / 4) + 2 := by
    have := Int.mul_ediv_add_emod (Q a c) 4; omega
  have hpar : Q a c % 2 = 0 := by
    rw [hq]; omega
  have hcuatro := Q_par_cuatro a c hpar
  rw [h] at hcuatro
  omega

/-- Un multiplo impar de la forma no puede ser cero salvo en el origen: se usa
para que las orbitas de las unidades no degeneren. -/
theorem Q_impar_no_cero (a c : Int) (h : Q a c % 2 = 1) : ¬(a = 0 ∧ c = 0) := by
  rintro ⟨rfl, rfl⟩
  simp only [Q] at h
  omega

/-- De una paridad se extrae un testigo de divisibilidad. -/
theorem par_impar_dos (n : Int) (h : n % 2 = 1) : ∃ A, n = 2 * A + 1 :=
  ⟨n / 2, by have := Int.mul_ediv_add_emod n 2; omega⟩

/-- De una paridad par se extrae un testigo de divisibilidad. -/
theorem par_par_dos (n : Int) (h : n % 2 = 0) : ∃ A, n = 2 * A :=
  ⟨n / 2, by have := Int.mul_ediv_add_emod n 2; omega⟩

/-! ## 2. La biyeccion par: la imagen de `iota` -/

/-- Inversa de `iota`: `(a, c)` con `c` par va a `(a + c/2, c/2)`. -/
def iotaInv (a c : Int) : Int × Int := (a + c / 2, c / 2)

/-- `iota` lleva la norma de `Z[sqrt(-3)]` a la forma de Eisenstein. -/
theorem iota_normaO (p : Int × Int) : Q (iota p).1 (iota p).2 = normaO p := by
  obtain ⟨u, v⟩ := p
  exact iota_norma u v

/-- `iota` seguida de `iotaInv` es la identidad sobre los pares de segunda
coordenada par. -/
theorem iota_iotaInv (a c : Int) (hc : c % 2 = 0) : iota (iotaInv a c) = (a, c) := by
  obtain ⟨v, hv⟩ := Int.dvd_of_emod_eq_zero hc
  have hdiv : c / 2 = v := by omega
  simp only [iota, iotaInv, hdiv]
  exact Prod.ext (by omega) (by omega)

/-- `iotaInv` seguida de `iota` es la identidad: `iota` es inyectiva y su
inversa explicita funciona en todo el plano. -/
theorem iotaInv_iota (u v : Int) : iotaInv (iota (u, v)).1 (iota (u, v)).2 = (u, v) := by
  have h : 2 * v / 2 = v := by
    rw [Int.mul_comm]
    exact Int.mul_ediv_cancel v (by decide : (2 : Int) ≠ 0)
  simp only [iota, iotaInv, h]
  exact Prod.ext (by omega) rfl

/-- La inversa tambien conserva la norma. -/
theorem normaO_iotaInv (a c : Int) (hc : c % 2 = 0) :
    normaO (iotaInv a c) = Q a c := by
  obtain ⟨v, hv⟩ := Int.dvd_of_emod_eq_zero hc
  have hdiv : c / 2 = v := by omega
  simp only [iotaInv, normaO, hdiv, Q]
  grind

/-- **Biyeccion par de conductor 2.**  Las parejas de norma `m` se corresponden
con las parejas de segunda coordenada par y misma forma `Q = m`, mediante
`iota` y su inversa explicita. -/
theorem biyeccion_par_conductor2 (m : Int) :
    (∀ p : Int × Int, normaO p = m →
        Q (iota p).1 (iota p).2 = m ∧ (iota p).2 % 2 = 0) ∧
    (∀ a c : Int, c % 2 = 0 → Q a c = m → normaO (iotaInv a c) = m) ∧
    (∀ p : Int × Int, normaO p = m → iotaInv (iota p).1 (iota p).2 = p) ∧
    (∀ a c : Int, c % 2 = 0 → Q a c = m → iota (iotaInv a c) = (a, c)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨?_, ?_⟩
    · rw [iota_normaO]; exact hp
    · obtain ⟨u, v⟩ := p
      exact Int.mul_emod_right 2 v
  · intro a c hc hQ
    rw [normaO_iotaInv a c hc]; exact hQ
  · intro p _hp
    exact iotaInv_iota p.1 p.2
  · intro a c hc _hQ
    exact iota_iotaInv a c hc

/-! ## 3. Rotaciones por las unidades de `Z[omega]` -/

/-- La rotacion por la unidad `omega = (0, 1)`: `(a, c) -> (-c, a + c)`. -/
def rot1 (p : Int × Int) : Int × Int := (-p.2, p.1 + p.2)

/-- La rotacion por la unidad `omega^2 = (-1, 1)`: `(a, c) -> (-a - c, a)`. -/
def rot2 (p : Int × Int) : Int × Int := (-p.1 - p.2, p.1)

/-- La negacion (la unidad `-1`): `(a, c) -> (-a, -c)`. -/
def negP (p : Int × Int) : Int × Int := (-p.1, -p.2)

/-- `rot1` es multiplicar por la unidad `omega`. -/
theorem rot1_mulE (p : Int × Int) : rot1 p = mulE p (0, 1) := by
  obtain ⟨a, c⟩ := p
  simp only [rot1, mulE]
  exact Prod.ext (by grind) (by grind)

/-- `rot2` es multiplicar por la unidad `omega^2`. -/
theorem rot2_mulE (p : Int × Int) : rot2 p = mulE p (-1, 1) := by
  obtain ⟨a, c⟩ := p
  simp only [rot2, mulE]
  exact Prod.ext (by grind) (by grind)

/-- `negP` es multiplicar por la unidad `-1`. -/
theorem negP_mulE (p : Int × Int) : negP p = mulE p (-1, 0) := by
  obtain ⟨a, c⟩ := p
  simp only [negP, mulE]
  exact Prod.ext (by grind) (by grind)

/-- Las rotaciones conservan la forma de Eisenstein: son multiplicaciones por
unidades, y `mulE_Q` mas `Q(omega) = 1` lo dicen todo. -/
theorem rot1_Q (p : Int × Int) : Q (rot1 p).1 (rot1 p).2 = Q p.1 p.2 := by
  rw [rot1_mulE, mulE_Q]
  have h : Q (0 : Int) 1 = 1 := by decide
  rw [h, Int.mul_one]

/-- `rot2` conserva la forma. -/
theorem rot2_Q (p : Int × Int) : Q (rot2 p).1 (rot2 p).2 = Q p.1 p.2 := by
  rw [rot2_mulE, mulE_Q]
  have h : Q (-1 : Int) 1 = 1 := by decide
  rw [h, Int.mul_one]

/-- La negacion conserva la forma. -/
theorem negP_Q (p : Int × Int) : Q (negP p).1 (negP p).2 = Q p.1 p.2 := by
  rw [negP_mulE, mulE_Q]
  have h : Q (-1 : Int) 0 = 1 := by decide
  rw [h, Int.mul_one]

/-- Las rotaciones forman el grupo ciclico de orden `6`: `rot1 (rot1 p) = rot2 p`. -/
theorem rot1_rot1 (p : Int × Int) : rot1 (rot1 p) = rot2 p := by
  obtain ⟨a, c⟩ := p
  simp only [rot1, rot2]
  exact Prod.ext (by grind) (by grind)

/-- `rot2 (rot2 p)` es la negacion de `rot1 p` (pues `omega^3 = -1`). -/
theorem rot2_rot2 (p : Int × Int) : rot2 (rot2 p) = negP (rot1 p) := by
  obtain ⟨a, c⟩ := p
  simp only [rot1, rot2, negP]
  exact Prod.ext (by grind) (by grind)

/-- `rot1` seguida de `rot2` es la negacion. -/
theorem rot1_rot2 (p : Int × Int) : rot1 (rot2 p) = negP p := by
  obtain ⟨a, c⟩ := p
  simp only [rot1, rot2, negP]
  exact Prod.ext (by grind) (by grind)

/-- `rot2` seguida de `rot1` es la negacion. -/
theorem rot2_rot1 (p : Int × Int) : rot2 (rot1 p) = negP p := by
  obtain ⟨a, c⟩ := p
  simp only [rot1, rot2, negP]
  exact Prod.ext (by grind) (by grind)

/-- La negacion es una involucion. -/
theorem negP_negP (p : Int × Int) : negP (negP p) = p := by
  obtain ⟨a, c⟩ := p
  simp only [negP]
  exact Prod.ext (by grind) (by grind)

/-- La negacion conmuta con `rot1`. -/
theorem rot1_negP (p : Int × Int) : rot1 (negP p) = negP (rot1 p) := by
  obtain ⟨a, c⟩ := p
  simp only [rot1, negP]
  exact Prod.ext (by grind) (by grind)

/-- La negacion conmuta con `rot2`. -/
theorem rot2_negP (p : Int × Int) : rot2 (negP p) = negP (rot2 p) := by
  obtain ⟨a, c⟩ := p
  simp only [rot2, negP]
  exact Prod.ext (by grind) (by grind)

/-- `rot1` es inyectiva. -/
theorem rot1_inyectiva (p q : Int × Int) (h : rot1 p = rot1 q) : p = q := by
  obtain ⟨a, c⟩ := p
  obtain ⟨b, d⟩ := q
  simp only [rot1, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

/-- `rot2` es inyectiva. -/
theorem rot2_inyectiva (p q : Int × Int) (h : rot2 p = rot2 q) : p = q := by
  obtain ⟨a, c⟩ := p
  obtain ⟨b, d⟩ := q
  simp only [rot2, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

/-! ## 4. Las seis imagenes de una pareja -/

/-- Las seis imagenes de `p` por las unidades de `Z[omega]`, indexadas por
`0, 1, ..., 5`: `1, omega, omega^2, -1, -omega, -omega^2`. -/
def sexto (i : Nat) (p : Int × Int) : Int × Int :=
  match i with
  | 0 => p
  | 1 => rot1 p
  | 2 => rot2 p
  | 3 => negP p
  | 4 => negP (rot1 p)
  | _ => negP (rot2 p)

/-- **Las seis imagenes son distintas** salvo en el origen.  La prueba es un
doble conteo de los 36 pares de indices: en los 30 pares no diagonales, la
igualdad obliga a `p = 0`. -/
theorem sexto_inyectiva (p : Int × Int) (h : ¬(p.1 = 0 ∧ p.2 = 0)) :
    ∀ i j : Nat, i < 6 → j < 6 → sexto i p = sexto j p → i = j := by
  intro i j hi hj hij
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  obtain rfl | rfl | rfl | rfl | rfl | rfl := hi' <;>
    obtain rfl | rfl | rfl | rfl | rfl | rfl := hj' <;>
    first
    | rfl
    | (exfalso
       have e1 := congrArg Prod.fst hij
       have e2 := congrArg Prod.snd hij
       simp only [sexto, rot1, rot2, negP] at e1 e2
       exact h ⟨by omega, by omega⟩)

/-- Si `Q a c` es impar, exactamente una de las tres segundas coordenadas
`c`, `a + c`, `a` correspondientes a `1`, `omega`, `omega^2` es par. -/
theorem rot_unica_segunda_par (a c : Int) (h : Q a c % 2 = 1) :
    (c % 2 = 0 ∧ (a + c) % 2 = 1 ∧ a % 2 = 1) ∨
      ((a + c) % 2 = 0 ∧ c % 2 = 1 ∧ a % 2 = 1) ∨
      (a % 2 = 0 ∧ c % 2 = 1 ∧ (a + c) % 2 = 1) := by
  have hsum : (a + c) % 2 = (a % 2 + c % 2) % 2 := Int.add_emod a c 2
  have ha01 := Int.emod_two_eq a
  have hc01 := Int.emod_two_eq c
  rw [Q_mod2] at h
  simp only [Q] at h
  rcases ha01 with ha | ha <;> rcases hc01 with hc | hc <;>
    rw [ha, hc] at h hsum ⊢ <;> omega

/-- De una representacion impar con segunda coordenada par se sigue que la
primera coordenada es impar. -/
theorem primera_impar (a c : Int) (h : Q a c % 2 = 1) (hc : c % 2 = 0) :
    a % 2 = 1 := by
  have ha01 := Int.emod_two_eq a
  rcases ha01 with ha | ha
  · exfalso
    have : Q a c % 2 = 0 := (Q_par_iff_ambos_pares a c).mpr ⟨ha, hc⟩
    omega
  · exact ha

/-- Las segundas coordenadas de `rot1` y `rot2` son impares sobre un testigo de
segunda par: solo el testigo y su opuesto caen en la imagen de `iota`. -/
theorem segundas_impares (a c : Int) (h : Q a c % 2 = 1) (hc : c % 2 = 0) :
    (rot1 (a, c)).2 % 2 = 1 ∧ (rot2 (a, c)).2 % 2 = 1 ∧
      (negP (a, c)).2 % 2 = 0 ∧ (negP (rot1 (a, c))).2 % 2 = 1 ∧
      (negP (rot2 (a, c))).2 % 2 = 1 := by
  have ha : a % 2 = 1 := primera_impar a c h hc
  have hsum : (a + c) % 2 = (a % 2 + c % 2) % 2 := Int.add_emod a c 2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (a + c) % 2 = 1
    rw [hsum, ha, hc]; decide
  · show a % 2 = 1
    exact ha
  · show (-c) % 2 = 0
    rw [Int.neg_emod_two]; exact hc
  · show (-(a + c)) % 2 = 1
    rw [Int.neg_emod_two]
    rw [hsum, ha, hc]; decide
  · show (-a) % 2 = 1
    rw [Int.neg_emod_two]; exact ha

/-- Las paridades de las seis imagenes: las posiciones `0` y `3` (testigo y
opuesto) son las unicas con segunda coordenada par. -/
theorem sexto_paridades (p : Int × Int) (h : Q p.1 p.2 % 2 = 1)
    (hp : p.2 % 2 = 0) :
    (sexto 0 p).2 % 2 = 0 ∧ (sexto 1 p).2 % 2 = 1 ∧
      (sexto 2 p).2 % 2 = 1 ∧ (sexto 3 p).2 % 2 = 0 ∧
      (sexto 4 p).2 % 2 = 1 ∧ (sexto 5 p).2 % 2 = 1 := by
  obtain ⟨a, c⟩ := p
  obtain ⟨s1, s2, s3, s4, s5⟩ := segundas_impares a c h hp
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [sexto] using s1
  · simpa only [sexto] using s2
  · simpa only [sexto] using s3
  · simpa only [sexto] using s4
  · simpa only [sexto] using s5

/-- **Reduccion a un testigo de segunda par.**  Toda representacion impar es una
de las seis imagenes de una representacion con segunda coordenada par. -/
theorem orbita_impar (m : Int) (hm : m % 2 = 1) (p : Int × Int)
    (hp : Q p.1 p.2 = m) :
    ∃ x : Int × Int, Q x.1 x.2 = m ∧ x.2 % 2 = 0 ∧
      (p = x ∨ p = negP x ∨ p = rot1 x ∨ p = negP (rot1 x) ∨
        p = rot2 x ∨ p = negP (rot2 x)) := by
  have hpar : Q p.1 p.2 % 2 = 1 := by rw [hp]; exact hm
  obtain ⟨a, c⟩ := p
  obtain ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ :=
    rot_unica_segunda_par a c hpar
  · -- `c` par: el propio `p` es testigo.
    exact ⟨(a, c), hp, h1, Or.inl rfl⟩
  · -- `a + c` par: el testigo es `rot1 p`, y `p = -rot2(rot1 p)`.
    refine ⟨rot1 (a, c), ?_, ?_,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩
    · rw [rot1_Q]; exact hp
    · show (a + c) % 2 = 0; exact h1
    · have := congrArg negP (rot2_rot1 (a, c)).symm
      simpa [negP_negP] using this
  · -- `a` par: el testigo es `rot2 p`, y `p = -rot1(rot2 p)`.
    refine ⟨rot2 (a, c), ?_, ?_,
      Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    · rw [rot2_Q]; exact hp
    · show a % 2 = 0; exact h1
    · have := congrArg negP (rot1_rot2 (a, c)).symm
      simpa [negP_negP] using this

/-- **Las tres rotaciones de un testigo son distintas.** -/
theorem rot_tres_distintas (a c : Int) (h : Q a c % 2 = 1) :
    (a, c) ≠ rot1 (a, c) ∧ (a, c) ≠ rot2 (a, c) ∧
      rot1 (a, c) ≠ rot2 (a, c) := by
  have hnc := Q_impar_no_cero a c h
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    simp only [rot1] at e1 e2
    exact hnc ⟨by omega, by omega⟩
  · intro he
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    simp only [rot2] at e1 e2
    exact hnc ⟨by omega, by omega⟩
  · intro he
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    simp only [rot1, rot2] at e1 e2
    exact hnc ⟨by omega, by omega⟩

/-! ## 5. La ley `r_Q = 3 r` en `m` impar -/

/-- La `k`-esima rotacion, `k = 0, 1, 2`, por las unidades de orden `3` modulo
el signo. -/
def rotK (k : Nat) (p : Int × Int) : Int × Int :=
  if k = 0 then p else if k = 1 then rot1 p else rot2 p

/-- `rotK 0 = id`. -/
theorem rotK_zero (p : Int × Int) : rotK 0 p = p := by
  simp [rotK]

/-- `rotK 1 = rot1`. -/
theorem rotK_uno (p : Int × Int) : rotK 1 p = rot1 p := by
  simp [rotK]

/-- `rotK 2 = rot2`. -/
theorem rotK_dos (p : Int × Int) : rotK 2 p = rot2 p := by
  simp [rotK]

/-- Las rotaciones conservan la forma. -/
theorem rotK_Q (k : Nat) (p : Int × Int) (hk : k < 3) :
    Q (rotK k p).1 (rotK k p).2 = Q p.1 p.2 := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  obtain rfl | rfl | rfl := hk'
  · rw [rotK_zero]
  · rw [rotK_uno]; exact rot1_Q p
  · rw [rotK_dos]; exact rot2_Q p

/-- **Toda representacion impar es una rotacion de un testigo de segunda par.**
El testigo es `x` o `negP x`, y la rotacion es una de las tres que no cambian
el signo. -/
theorem orbita_rotaciones (m : Int) (hm : m % 2 = 1) (p : Int × Int)
    (hp : Q p.1 p.2 = m) :
    ∃ y : Int × Int, Q y.1 y.2 = m ∧ y.2 % 2 = 0 ∧
      ∃ k : Nat, k < 3 ∧ rotK k y = p := by
  obtain ⟨x, hxQ, hxe, hcases⟩ := orbita_impar m hm p hp
  rcases hcases with h | h | h | h | h | h
  · exact ⟨x, hxQ, hxe, ⟨0, by decide, by rw [rotK_zero]; exact h.symm⟩⟩
  · refine ⟨negP x, ?_, ?_, ⟨0, by decide, ?_⟩⟩
    · rw [negP_Q]; exact hxQ
    · simp only [negP]; rw [Int.neg_emod_two]; exact hxe
    · rw [rotK_zero]; exact h.symm
  · exact ⟨x, hxQ, hxe, ⟨1, by decide, by rw [rotK_uno]; exact h.symm⟩⟩
  · refine ⟨negP x, ?_, ?_, ⟨1, by decide, ?_⟩⟩
    · rw [negP_Q]; exact hxQ
    · simp only [negP]; rw [Int.neg_emod_two]; exact hxe
    · rw [rotK_uno, rot1_negP]; exact h.symm
  · exact ⟨x, hxQ, hxe, ⟨2, by decide, by rw [rotK_dos]; exact h.symm⟩⟩
  · refine ⟨negP x, ?_, ?_, ⟨2, by decide, ?_⟩⟩
    · rw [negP_Q]; exact hxQ
    · simp only [negP]; rw [Int.neg_emod_two]; exact hxe
    · rw [rotK_dos, rot2_negP]; exact h.symm

/-- **Inyectividad de la parametrizacion por testigo y rotacion.**  Si `x` e
`y` son testigos (segunda coordenada par) de la misma representacion impar y
las rotaciones `k`, `j` dan el mismo par, entonces `k = j` y `x = y`.  La
prueba separa `k, j` en `{0, 1, 2}` y usa la paridad de las coordenadas. -/
theorem rotK_inyectiva (m : Int) (hm : m % 2 = 1)
    (x y : Int × Int) (hx : Q x.1 x.2 = m) (hxe : x.2 % 2 = 0)
    (hy : Q y.1 y.2 = m) (hye : y.2 % 2 = 0)
    (k j : Nat) (hk : k < 3) (hj : j < 3)
    (h : rotK k x = rotK j y) : k = j ∧ x = y := by
  have hxpar : Q x.1 x.2 % 2 = 1 := by rw [hx]; exact hm
  have hypar : Q y.1 y.2 % 2 = 1 := by rw [hy]; exact hm
  have hx1 : x.1 % 2 = 1 := primera_impar x.1 x.2 hxpar hxe
  have hy1 : y.1 % 2 = 1 := primera_impar y.1 y.2 hypar hye
  obtain ⟨A, hA⟩ := par_par_dos x.2 hxe
  obtain ⟨B, hB⟩ := par_impar_dos x.1 hx1
  obtain ⟨C, hC⟩ := par_par_dos y.2 hye
  obtain ⟨D, hD⟩ := par_impar_dos y.1 hy1
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  obtain rfl | rfl | rfl := hk' <;> obtain rfl | rfl | rfl := hj' <;>
    simp only [rotK_zero, rotK_uno, rotK_dos] at h
  · exact ⟨rfl, h⟩
  · exfalso
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only [rot1] at e1 e2
    omega
  · exfalso
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only [rot2] at e1 e2
    omega
  · exfalso
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only [rot1] at e1 e2
    omega
  · exact ⟨rfl, rot1_inyectiva x y h⟩
  · exfalso
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only [rot1, rot2] at e1 e2
    omega
  · exfalso
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only [rot2] at e1 e2
    omega
  · exfalso
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only [rot1, rot2] at e1 e2
    omega
  · exact ⟨rfl, rot2_inyectiva x y h⟩

/-- **Biyeccion de multiplicidad.**  Para `m` impar, la asignacion
`(testigo, k) -> rotK k testigo`, con `k < 3`, es sobreyectiva e inyectiva: el
numero de representaciones de `m` es exactamente tres veces el de
representaciones con segunda coordenada par.  Es la ley `r_Q(m) = 3 r(m)`
leida como biyeccion, sin recurrir a cardinalidades. -/
theorem biyeccion_multiplicidad (m : Int) (hm : m % 2 = 1) :
    (∀ p : Int × Int, Q p.1 p.2 = m →
        ∃ y : Int × Int, Q y.1 y.2 = m ∧ y.2 % 2 = 0 ∧
          ∃ k : Nat, k < 3 ∧ rotK k y = p) ∧
    (∀ x y : Int × Int, Q x.1 x.2 = m → x.2 % 2 = 0 →
        Q y.1 y.2 = m → y.2 % 2 = 0 →
        ∀ k j : Nat, k < 3 → j < 3 → rotK k x = rotK j y → k = j ∧ x = y) :=
  ⟨orbita_rotaciones m hm,
   fun x y hx hxe hy hye k j hk hj h =>
     rotK_inyectiva m hm x y hx hxe hy hye k j hk hj h⟩

/-- **Ley de multiplicidad en `m` impar.**  Las representaciones se organizan
en orbitas de seis elementos (`sexto_inyectiva`), de las cuales exactamente dos
(testigo y opuesto) tienen segunda coordenada par (`sexto_paridades`), y toda
representacion proviene de un testigo por una de las tres rotaciones
(`biyeccion_multiplicidad`).  Luego `r_Q(m) = 3 r(m)`. -/
theorem ley_multiplicidad_impar (m : Int) (hm : m % 2 = 1) :
    (∀ p : Int × Int, Q p.1 p.2 = m →
        ∃ y : Int × Int, Q y.1 y.2 = m ∧ y.2 % 2 = 0 ∧
          ∃ k : Nat, k < 3 ∧ rotK k y = p) ∧
    (∀ x : Int × Int, Q x.1 x.2 = m → x.2 % 2 = 0 →
        (∀ i j : Nat, i < 6 → j < 6 → sexto i x = sexto j x → i = j) ∧
          ((sexto 0 x).2 % 2 = 0 ∧ (sexto 1 x).2 % 2 = 1 ∧
            (sexto 2 x).2 % 2 = 1 ∧ (sexto 3 x).2 % 2 = 0 ∧
            (sexto 4 x).2 % 2 = 1 ∧ (sexto 5 x).2 % 2 = 1)) ∧
    (∀ x y : Int × Int, Q x.1 x.2 = m → x.2 % 2 = 0 →
        Q y.1 y.2 = m → y.2 % 2 = 0 →
        ∀ k j : Nat, k < 3 → j < 3 → rotK k x = rotK j y → k = j ∧ x = y) := by
  refine ⟨(biyeccion_multiplicidad m hm).1, ?_, (biyeccion_multiplicidad m hm).2⟩
  intro x hx hxe
  have hpar : Q x.1 x.2 % 2 = 1 := by rw [hx]; exact hm
  have hnc : ¬(x.1 = 0 ∧ x.2 = 0) := Q_impar_no_cero x.1 x.2 hpar
  exact ⟨sexto_inyectiva x hnc, sexto_paridades x hpar hxe⟩

/-! ## 6. La ley `r_Q = r` en `m` par -/

/-- **En `m` par toda representacion tiene las dos coordenadas pares.** -/
theorem multiplicidad_par (m : Int) (hm : m % 2 = 0) (p : Int × Int)
    (hp : Q p.1 p.2 = m) : p.1 % 2 = 0 ∧ p.2 % 2 = 0 := by
  have h : Q p.1 p.2 % 2 = 0 := by rw [hp]; exact hm
  exact (Q_par_iff_ambos_pares p.1 p.2).mp h

/-- **Un `m` par representado es divisible por `4`.** -/
theorem cuatro_dvide_representacion (m : Int) (hm : m % 2 = 0) (p : Int × Int)
    (hp : Q p.1 p.2 = m) : 4 ∣ m := by
  have h : Q p.1 p.2 % 2 = 0 := by rw [hp]; exact hm
  have h4 := Q_par_cuatro p.1 p.2 h
  exact Int.dvd_of_emod_eq_zero (by rw [← hp]; exact h4)

/-- **`r_Q = r` en `m` par:** las representaciones con segunda coordenada par
son todas. -/
theorem r_par_igual (m : Int) (hm : m % 2 = 0) :
    (∃ p : Int × Int, Q p.1 p.2 = m) ↔
      (∃ p : Int × Int, Q p.1 p.2 = m ∧ p.2 % 2 = 0) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, hp, (multiplicidad_par m hm p hp).2⟩
  · rintro ⟨p, hp, _⟩
    exact ⟨p, hp⟩

/-- **Si `m = 2 (mod 4)`, no hay representaciones.** -/
theorem sin_representacion_dos_mod_cuatro (m : Int) (hm : m % 4 = 2) :
    ∀ p : Int × Int, Q p.1 p.2 ≠ m := by
  intro p hp
  have h := Q_dos_mod_cuatro_imposible p.1 p.2
  rw [hp] at h
  exact h hm

/-! ## 7. Coste de `pellFast`: exactamente `log2 n + 1` pasos -/

/-- Numero de llamadas anidadas de `pellFast` sobre `n`: mismo esquema de
recursion `n -> n / 2`, contando una llamada por nivel. -/
def pasosPellFast : Nat → Nat
  | 0 => 0
  | n + 1 => pasosPellFast ((n + 1) / 2) + 1
termination_by n => n
decreasing_by omega

/-- Ecuacion de recurrencia, tal como la usa `pellFast` en `n >= 1`. -/
theorem pasosPellFast_paso (n : Nat) (hn : n ≠ 0) :
    pasosPellFast n = pasosPellFast (n / 2) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pasosPellFast]

/-- En cero no hay llamadas. -/
theorem pasosPellFast_zero : pasosPellFast 0 = 0 := by
  simp [pasosPellFast]

/-- En uno hay una llamada. -/
theorem pasosPellFast_one : pasosPellFast 1 = 1 := by
  rw [pasosPellFast]
  rw [show (0 + 1) / 2 = 0 from Nat.div_eq_of_lt (by decide)]
  rw [pasosPellFast_zero]

/-- **Cota inferior exacta:** `n < 2 ^ pasosPellFast n`. -/
theorem pasosPellFast_menor (n : Nat) : n < 2 ^ pasosPellFast n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [pasosPellFast_zero]; decide
    | 1 => rw [pasosPellFast_one]; decide
    | k + 2 =>
      have hlt : (k + 2) / 2 < k + 2 := by omega
      have hpos : k + 2 ≠ 0 := by omega
      have hrec : pasosPellFast (k + 2) = pasosPellFast ((k + 2) / 2) + 1 :=
        pasosPellFast_paso (k + 2) hpos
      have hih : (k + 2) / 2 < 2 ^ pasosPellFast ((k + 2) / 2) := ih _ hlt
      rw [hrec, Nat.pow_succ]
      omega

/-- **Cota superior:** `2 ^ pasosPellFast n <= 2 n` para `n >= 1`. -/
theorem pasosPellFast_bound (n : Nat) (hn : 1 ≤ n) :
    2 ^ pasosPellFast n ≤ 2 * n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => rw [pasosPellFast_one]; decide
    | k + 2 =>
      have hlt : (k + 2) / 2 < k + 2 := by omega
      have hge : 1 ≤ (k + 2) / 2 := by omega
      have hpos : k + 2 ≠ 0 := by omega
      have hrec : pasosPellFast (k + 2) = pasosPellFast ((k + 2) / 2) + 1 :=
        pasosPellFast_paso (k + 2) hpos
      have hih := ih ((k + 2) / 2) hlt hge
      rw [hrec, Nat.pow_succ]
      omega

/-- La cota logaritmica directa: `pasosPellFast n <= log2 n + 1`. -/
theorem pasosPellFast_le_log2 (n : Nat) (hn : 1 ≤ n) :
    pasosPellFast n ≤ n.log2 + 1 := by
  have hne : n ≠ 0 := by omega
  have h2ne : 2 * n ≠ 0 := by omega
  have hb := pasosPellFast_bound n hn
  have hle : pasosPellFast n ≤ (2 * n).log2 := (Nat.le_log2 h2ne).mpr hb
  rwa [Nat.log2_two_mul hne] at hle

/-- La cota inferior como cota de `log2`: `log2 n < pasosPellFast n`. -/
theorem log2_lt_pasosPellFast (n : Nat) (hn : 1 ≤ n) :
    n.log2 < pasosPellFast n := by
  have hne : n ≠ 0 := by omega
  exact (Nat.log2_lt hne).mpr (pasosPellFast_menor n)

/-- **El coste es exactamente `log2 n + 1`:** ni un paso de mas ni de menos. -/
theorem pasosPellFast_eq_log2 (n : Nat) (hn : 1 ≤ n) :
    pasosPellFast n = n.log2 + 1 := by
  have h1 := pasosPellFast_le_log2 n hn
  have h2 := log2_lt_pasosPellFast n hn
  omega

/-- La iteracion de la division por dos conmuta con un paso mas. -/
theorem repeat_comp (f : Nat → Nat) : ∀ (m a : Nat),
    Nat.repeat f m (f a) = f (Nat.repeat f m a) := by
  intro m
  induction m with
  | zero => intro a; rfl
  | succ m ih => intro a; rw [Nat.repeat, ih, Nat.repeat]

/-- El esquema de recursion aplica la division por dos `pasosPellFast n` veces y
llega a cero: es la cadena real de llamadas de `pellFast`. -/
theorem pasosPellFast_itera (n : Nat) :
    Nat.repeat (fun m => m / 2) (pasosPellFast n) n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      rw [pasosPellFast_zero]
      simp [Nat.repeat]
    | 1 =>
      rw [pasosPellFast_one]
      simp [Nat.repeat]
    | k + 2 =>
      have hlt : (k + 2) / 2 < k + 2 := by omega
      have hpos : k + 2 ≠ 0 := by omega
      have hrec : pasosPellFast (k + 2) = pasosPellFast ((k + 2) / 2) + 1 :=
        pasosPellFast_paso (k + 2) hpos
      rw [hrec, Nat.repeat]
      rw [← repeat_comp (fun m => m / 2) (pasosPellFast ((k + 2) / 2)) (k + 2)]
      exact ih ((k + 2) / 2) hlt

/-! ## 8. Coste de la busqueda binaria: `O(log log H)` -/

/-- Numero de llamadas anidadas de `buscarAux` sobre el mismo arbol de
decisiones: una llamada por nivel, siguiendo la rama que dicta `P`. -/
def costeBuscarAux (P : Nat → Prop) [DecidablePred P] : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi) / 2
        if P mid then costeBuscarAux P fuel lo mid + 1
        else costeBuscarAux P fuel (mid + 1) hi + 1
      else 0

/-- El coste nunca supera el combustible: cada nivel gasta exactamente uno. -/
theorem costeBuscarAux_le (P : Nat → Prop) [DecidablePred P] :
    ∀ fuel lo hi, costeBuscarAux P fuel lo hi ≤ fuel
  | 0, _, _ => by simp [costeBuscarAux]
  | fuel + 1, lo, hi => by
      rw [costeBuscarAux]
      dsimp only
      split
      · split
        · have h1 := costeBuscarAux_le P fuel lo ((lo + hi) / 2)
          omega
        · have h1 := costeBuscarAux_le P fuel ((lo + hi) / 2 + 1) hi
          omega
      · omega

/-- Coste de `profundidadRapida`: el esquema de `buscarAux` con su combustible
`log2 (log2 H) + 1` sobre el intervalo `[0, log2 H]`. -/
def costeProfundidadRapida (H K : Int) : Nat :=
  costeBuscarAux (fun m => 0 ≤ evalRapida H K m)
    ((H.toNat.log2).log2 + 1) 0 H.toNat.log2

/-- **Coste `O(log log H)`:** la busqueda binaria de la profundidad gasta a lo
sumo `log2 (log2 H) + 1` niveles. -/
theorem costeProfundidadRapida_le (H K : Int) :
    costeProfundidadRapida H K ≤ (H.toNat.log2).log2 + 1 :=
  costeBuscarAux_le _ _ _ _

/-- Auxiliar: `log2` de una potencia de dos acotada por el exponente. -/
theorem log2_le_of_le_pow (n k : Nat) (hn : n ≠ 0) (h : n ≤ 2 ^ k) :
    n.log2 ≤ k := by
  have hlt : n < 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    omega
  exact Nat.lt_succ_iff.mp ((Nat.log2_lt hn).mpr hlt)

/-- Una cota uniforme en funcion del tamano: si `H.toNat <= 2 ^ (2 ^ k)`,
el coste es a lo sumo `k + 1`. -/
theorem costeProfundidadRapida_cota (H K : Int) (k : Nat) (hH : 0 < H)
    (hk : H.toNat ≤ 2 ^ (2 ^ k)) :
    costeProfundidadRapida H K ≤ k + 1 := by
  have hle := costeProfundidadRapida_le H K
  have hHne : H.toNat ≠ 0 := by omega
  have hlog1 : H.toNat.log2 ≤ 2 ^ k :=
    log2_le_of_le_pow H.toNat (2 ^ k) hHne hk
  by_cases hm0 : H.toNat.log2 = 0
  · rw [hm0] at hle
    rw [Nat.log2_zero] at hle
    omega
  · have hlog2 : (H.toNat.log2).log2 ≤ k :=
      log2_le_of_le_pow (H.toNat.log2) k hm0 hlog1
    omega

/-- **Coste `O(log H)` de `pellFast`** bajo la misma cota de tamano: si
`H.toNat <= 2 ^ (2 ^ k)`, los pasos son a lo sumo `2 ^ k + 1`. -/
theorem pasosPellFast_cota (H : Int) (k : Nat) (hH : 0 < H)
    (hk : H.toNat ≤ 2 ^ (2 ^ k)) :
    pasosPellFast H.toNat ≤ 2 ^ k + 1 := by
  have hHne : 1 ≤ H.toNat := by omega
  have hbits := pasosPellFast_le_log2 H.toNat hHne
  have hne : H.toNat ≠ 0 := by omega
  have hlog1 : H.toNat.log2 ≤ 2 ^ k :=
    log2_le_of_le_pow H.toNat (2 ^ k) hne hk
  omega

/-- **Coste global.**  Si `H <= 2^(2^k)` entonces `profundidadRapida` se
decide con `k + 1` niveles y `pellFast` con a lo sumo `2^k + 1`
duplicaciones: `O(log log H)` para la busqueda y `O(log H)` para la
evaluacion. -/
theorem coste_global_log_log (H K : Int) (k : Nat) (hH : 0 < H)
    (hk : H.toNat ≤ 2 ^ (2 ^ k)) :
    costeProfundidadRapida H K ≤ k + 1 ∧
      pasosPellFast H.toNat ≤ 2 ^ k + 1 :=
  ⟨costeProfundidadRapida_cota H K k hH hk,
   pasosPellFast_cota H k hH hk⟩

/-! ## 9. Cierre -/

/-- **Cierre de H63.**  Multiplicidad (`r_Q = r` en par y `r_Q = 3 r` en impar,
con la biyeccion testigo-rotacion), ausencia de representaciones en
`m = 2 (mod 4)`, coste exacto de `pellFast` (`log2 n + 1`) y coste
`O(log log H)` de la busqueda de profundidad. -/
theorem cierre_h63 :
    (∀ m : Int, m % 2 = 0 → (∃ p : Int × Int, Q p.1 p.2 = m) →
        ∃ p : Int × Int, Q p.1 p.2 = m ∧ p.1 % 2 = 0 ∧ p.2 % 2 = 0) ∧
    (∀ m : Int, m % 4 = 2 → ∀ p : Int × Int, Q p.1 p.2 ≠ m) ∧
    (∀ m : Int, m % 2 = 1 → ∀ p : Int × Int, Q p.1 p.2 = m →
        ∃ y : Int × Int, Q y.1 y.2 = m ∧ y.2 % 2 = 0 ∧
          ∃ k : Nat, k < 3 ∧ rotK k y = p) ∧
    (∀ n : Nat, 1 ≤ n → pasosPellFast n = n.log2 + 1) ∧
    (∀ n : Nat, Nat.repeat (fun m => m / 2) (pasosPellFast n) n = 0) ∧
    (∀ H K : Int, costeProfundidadRapida H K ≤ (H.toNat.log2).log2 + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm ⟨p, hp⟩
    exact ⟨p, hp, multiplicidad_par m hm p hp⟩
  · intro m hm
    exact sin_representacion_dos_mod_cuatro m hm
  · intro m hm p hp
    exact (biyeccion_multiplicidad m hm).1 p hp
  · intro n hn
    exact pasosPellFast_eq_log2 n hn
  · intro n
    exact pasosPellFast_itera n
  · intro H K
    exact costeProfundidadRapida_le H K

end MultiplicidadEisensteinYCosteLogPellH63
