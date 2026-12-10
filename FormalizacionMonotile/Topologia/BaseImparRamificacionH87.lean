import FormalizacionMonotile.Topologia.LevantamientoBinomialH86

/-!
  H87: el arranque en `k = 1` para todo impar y la ramificacion de `5`.

  H86 dejo el anillo `Z[phi]` a kernel y probo el levantamiento

      (1 + q^k alpha)^q = 1 + q^(k+1) alpha   (mod q^(k+2))     (k >= 2)

  para todo `q`, sin primalidad, con el error `x^2 * b` acumulado de forma
  existencial.  Quedaron dos piezas: el escalon `k = 1`, donde el error solo
  aporta `q^2` y hace falta el coeficiente cuadratico, y el origen de `c_5 = 1`
  en `q = 5`.  Este modulo cierra las dos dentro del anillo, sin cocientes por
  ideales, sin `Nat.choose` y sin primalidad.

  ## 1. El escalon `k = 1`: expansion de orden 3

  El coeficiente cuadratico de `(1 + x)^j` es el numero triangular
  `tri j = j (j-1) / 2`, y se lleva por induccion con `tri (j+1) = tri j + j`.
  Con el termino cubico tambien existencial:

      (1 + x)^j = 1 + j x + (tri j) x^2 + x^3 c

  El paso usa `b' = j * 1 + b + b x` (identidad de anillo `paso_binomial_tres`,
  con el nucleo `nucleo_tres`).  Para un impar `q = 2 m + 1` se tiene

      tri q = q * m

  — el triangulo de un impar es multiplo de ese impar, que es exactamente la
  razon por la que `q | C(q,2)` y el escalon `k = 1` no se rompe.  Con
  `x = q alpha`:

      (1 + q alpha)^q = 1 + q^2 alpha + q^3 (m alpha^2 + alpha^3 c)

  y el error es divisible por `q^3`: `levantamiento_base_impar`.  No entra la
  primalidad de `q` ni ningun coeficiente binomial explicito; solo la
  identidad `tri (2 m + 1) = (2 m + 1) m`, que es aritmetica de `Nat`.

  ## 2. La ramificacion `5 = (2 phi - 1)^2`

  `pi5 = -1 + 2 phi` cumple `pi5 * pi5 = 5`, con las dos componentes enteras:
  la ramificacion de `5` queda dentro del anillo y no hay que cocientar por
  ideales.  Ademas `phi^5 = 3 + 5 phi` (el quinto Fibonacci), asi que modulo
  `5` el Frobenius del anillo es

      u = a + b phi   ==>   u^5 = (a + 3 b) + 0 phi   (mod 5)

  `frobenius_cinco`.  La prueba no desarrolla un grado 5 simbolico: reduce las
  dos componentes de `u` a sus residuos modulo `5` (`u` congruente con
  `⟨u.re % 5, u.im % 5⟩`, y la congruencia es compatible con `pot`, por
  `cong_pot`), comprueba las `25` clases residuales por evaluacion en kernel
  (`cinco_residuo`, `decide` sobre `Fin 5`) y vuelve por transitividad.  Todo
  con `Int`, cero `Float`.

  De ahi el criterio: `u^5` es congruente con `u` modulo `5` exactamente cuando
  `5 | u.im` (`criterio_c5_fijo`).  En una unidad modulo `5` eso es

      u^4 = 1   (mod 5)   <==>   5 | u.im

  (`unidad_c5`): la componente no nula en la direccion `2 phi - 1` absorbe un
  factor `5` en el orden, y por eso `c_5 = 1`.  Los testigos concretos:
  `phi` no cumple (`no_cinco_phi`, su orden base mod `5` no divide a `4`) y
  `⟨2, 5⟩` si (`si_cinco_dos_cinco`, componente racional).

  ## Lo que estos teoremas son y lo que no son

  Son cuentas exactas en `Z[phi]`: triangulo, expansion de orden 3, ramificacion
  y Frobenius modulo `5`.  Lo que no se demuestra aqui es que el orden del grupo
  de unidades de `Z[phi]/(q^k)` siga la escalera de H84 — eso entra como
  `hesc` y sigue siendo medicion — ni el criterio de unidades modulo `q^k` para
  `k >= 2`; `c_5` se fija solo modulo `5`.  El levantamiento de H86 para `k >= 2`
  y el arranque de aqui para `k = 1` son las dos mitades que la torre necesita.

  El falsador que acompaño esta formalizacion (aritmetica exacta sobre enteros,
  efimero y no versionado) midio las tres afirmaciones y no encontro
  discrepancias: `tri (2 m + 1) = (2 m + 1) m` y el levantamiento en `k = 1`
  para `q` impar; `pi5^2 = 5`; y, en los `25` residuos de `Z[phi]/(5)` y en las
  `20` unidades, `u^5 = u (mod 5)` exactamente cuando `5 | u.im`.
-/

set_option maxHeartbeats 1000000

namespace BaseImparRamificacionH87

open LevantamientoBinomialH86

/-! ## 1. La congruencia como relacion de ideal -/

/-- La congruencia es reflexiva. -/
theorem cong_refl (m : Nat) (x : ZPhi) : CongZPhi m x x := by
  refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩ <;> rw [Int.sub_self, Int.mul_zero]

/-- La congruencia es simetrica. -/
theorem cong_symm (m : Nat) (x y : ZPhi) (h : CongZPhi m x y) : CongZPhi m y x := by
  obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩ := h
  refine ⟨⟨-c1, ?_⟩, ⟨-c2, ?_⟩⟩ <;> rw [Int.mul_neg] <;> omega

/-- La congruencia es transitiva. -/
theorem cong_trans (m : Nat) (x y z : ZPhi) (h1 : CongZPhi m x y) (h2 : CongZPhi m y z) :
    CongZPhi m x z := by
  obtain ⟨⟨c1, h1a⟩, ⟨c2, h1b⟩⟩ := h1
  obtain ⟨⟨d1, h2a⟩, ⟨d2, h2b⟩⟩ := h2
  refine ⟨⟨c1 + d1, ?_⟩, ⟨c2 + d2, ?_⟩⟩ <;> rw [Int.mul_add] <;> omega

/-- La suma de dos congruencias. -/
theorem cong_mas (m : Nat) (x y z w : ZPhi) (h1 : CongZPhi m x y) (h2 : CongZPhi m z w) :
    CongZPhi m (x ⊞ z) (y ⊞ w) := by
  obtain ⟨⟨c1, h1a⟩, ⟨c2, h1b⟩⟩ := h1
  obtain ⟨⟨d1, h2a⟩, ⟨d2, h2b⟩⟩ := h2
  refine ⟨⟨c1 + d1, ?_⟩, ⟨c2 + d2, ?_⟩⟩ <;> simp only [mas] at * <;> rw [Int.mul_add] <;> omega

/-- El producto de dos congruencias: `m` divide a las dos componentes de las
diferencias, y el producto de las diferencias se descompone en
`(x - y) z + y (z - w)`. -/
theorem cong_por (m : Nat) (x y z w : ZPhi) (h1 : CongZPhi m x y) (h2 : CongZPhi m z w) :
    CongZPhi m (x ⊠ z) (y ⊠ w) := by
  obtain ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩ := h1
  obtain ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := h2
  have e1 : x.re = y.re + (m : Int) * p1 := by omega
  have e2 : x.im = y.im + (m : Int) * p2 := by omega
  have e3 : z.re = w.re + (m : Int) * q1 := by omega
  have e4 : z.im = w.im + (m : Int) * q2 := by omega
  refine ⟨⟨p1 * z.re + y.re * q1 + p2 * z.im + y.im * q2, ?_⟩,
    ⟨p1 * z.im + y.re * q2 + p2 * z.re + y.im * q1 + (p2 * z.im + y.im * q2), ?_⟩⟩
  · show (x.re * z.re + x.im * z.im) - (y.re * w.re + y.im * w.im) = (m : Int) * _
    rw [e1, e2, e3, e4]
    int_ring
  · show (x.re * z.im + x.im * z.re + x.im * z.im) -
      (y.re * w.im + y.im * w.re + y.im * w.im) = (m : Int) * _
    rw [e1, e2, e3, e4]
    int_ring

/-- La suma de dos cosas congruentes con `0` es congruente con `0`. -/
theorem cong_cero_mas (m : Nat) (x y : ZPhi) (hx : CongZPhi m x cero)
    (hy : CongZPhi m y cero) : CongZPhi m (x ⊞ y) cero := by
  obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩ := hx
  obtain ⟨⟨d1, e1⟩, ⟨d2, e2⟩⟩ := hy
  refine ⟨⟨c1 + d1, ?_⟩, ⟨c2 + d2, ?_⟩⟩ <;>
    simp only [mas, cero] at * <;>
    rw [Int.mul_add] <;>
    omega

/-- Un multiplo de algo congruente con `0` sigue siendo congruente con `0`. -/
theorem cong_cero_por (m : Nat) (x y : ZPhi) (h : CongZPhi m x cero) :
    CongZPhi m (x ⊠ y) cero := by
  have h' := cong_por m x cero y y h (cong_refl m y)
  rwa [show cero ⊠ y = cero from cero_por y] at h'

/-- La congruencia pasa a las potencias. -/
theorem cong_pot (m : Nat) (j : Nat) (x y : ZPhi) (h : CongZPhi m x y) :
    CongZPhi m (pot j x) (pot j y) := by
  induction j with
  | zero => exact cong_refl m uno
  | succ j ih =>
      show CongZPhi m (pot j x ⊠ x) (pot j y ⊠ y)
      exact cong_por m _ _ _ _ ih h

/-! ## 2. El triangulo y la expansion de orden 3 -/

/-- `tri j = 0 + 1 + ... + (j-1) = j (j-1) / 2`, sin division: la recurrencia
`tri (j+1) = tri j + j`. -/
def tri : Nat → Int
  | 0 => 0
  | j + 1 => tri j + ↑j

theorem tri_succ (j : Nat) : tri (j + 1) = tri j + ↑j := rfl

/-- El triangulo de un impar es multiplo del impar: `tri (2m+1) = (2m+1) m`.
Es la razon por la que `q | C(q,2)` en `q` impar. -/
theorem tri_impar (m : Nat) : tri (2 * m + 1) = (↑(2 * m + 1) : Int) * ↑m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      show tri (2 * m + 2 + 1) = _
      rw [show tri (2 * m + 2 + 1) = tri (2 * m + 1) + ↑(2 * m + 1) + ↑(2 * m + 2) from rfl,
        ih]
      have hc1 : (↑(2 * m + 1) : Int) = 2 * ↑m + 1 := by omega
      have hc2 : (↑(2 * m + 2) : Int) = 2 * ↑m + 2 := by omega
      have hc3 : (↑(2 * (m + 1) + 1) : Int) = 2 * ↑m + 3 := by omega
      have hc4 : (↑(m + 1) : Int) = ↑m + 1 := by omega
      rw [hc1, hc2, hc3, hc4]
      simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
      omega

/-- La forma divisoria del triangulo impar, sin el cociente explicito. -/
theorem tri_impar_dvd (m : Nat) : ∃ k : Int, tri (2 * m + 1) = (↑(2 * m + 1) : Int) * k :=
  ⟨↑m, tri_impar m⟩

/-- `x^3` es `x^2 * x` en el anillo. -/
theorem pot_tres (x : ZPhi) : pot 3 x = cuad x ⊠ x := by
  show por (pot 2 x) x = por (por x x) x
  rw [pot_dos]
  rfl

/-- Reagrupacion del nucleo del paso: los cinco sumandos de orden `<= 3` se
reordenan en `esc (j + T) 1` mas `x` por el factor de orden 2. -/
theorem nucleo_tres (j : Nat) (T : Int) (x c : ZPhi) :
    (esc (↑j) uno ⊞ (esc T uno ⊞ (x ⊠ c))) ⊞ ((esc T uno ⊠ x) ⊞ ((x ⊠ c) ⊠ x))
      = esc (↑j + T) uno ⊞ (x ⊠ ((c ⊞ esc T uno) ⊞ (c ⊠ x))) := by
  rw [por_mas x (c ⊞ esc T uno) (c ⊠ x), por_mas x c (esc T uno),
    ← mas_esc (↑j) T uno, por_comm (esc T uno) x, por_assoc x c x]
  mas_ac

/-- **El paso de orden 3.**  Multiplicar `1 + j x + tri j x^2 + x^3 c` por
`1 + x` da `1 + (j+1) x + (tri j + j) x^2 + x^3 c'` con
`c' = c + tri j + c x`: los coeficientes no se calculan, se acumulan. -/
theorem paso_binomial_tres (j : Nat) (x b : ZPhi) :
    ((uno ⊞ esc (↑j) x) ⊞ (cuad x ⊠ b)) ⊠ (uno ⊞ x) =
      (uno ⊞ (esc (↑j) x ⊞ x)) ⊞ (cuad x ⊠ ((esc (↑j) uno ⊞ b) ⊞ (b ⊠ x))) := by
  rw [mas_por (uno ⊞ esc (↑j) x) (cuad x ⊠ b) (uno ⊞ x)]
  rw [por_mas (uno ⊞ esc (↑j) x) uno x]
  rw [por_mas (cuad x ⊠ b) uno x]
  rw [por_uno (uno ⊞ esc (↑j) x), por_uno (cuad x ⊠ b)]
  rw [mas_por uno (esc (↑j) x) x, uno_por x]
  rw [show esc (↑j) x ⊠ x = cuad x ⊠ esc (↑j) uno from by
    rw [← esc_por]
    exact esc_uno_por _ _]
  rw [por_assoc (cuad x) b x]
  rw [por_mas (cuad x) (esc (↑j) uno ⊞ b) (b ⊠ x)]
  rw [por_mas (cuad x) (esc (↑j) uno) b]
  mas_ac

/-- El paso ya con el coeficiente triangular: `tri (j+1) = tri j + j` entra por
`mas_esc` y el factor de orden 2 se reordena en `nucleo_tres`. -/
theorem paso_tres (j : Nat) (x c : ZPhi) :
    ((uno ⊞ esc (↑j) x) ⊞ (cuad x ⊠ (esc (tri j) uno ⊞ (x ⊠ c)))) ⊠ (uno ⊞ x)
      = (uno ⊞ esc (↑j + 1) x) ⊞
        (cuad x ⊠ (esc (↑j + tri j) uno ⊞ (x ⊠ ((c ⊞ esc (tri j) uno) ⊞ (c ⊠ x))))) := by
  rw [paso_binomial_tres (j) x (esc (tri j) uno ⊞ (x ⊠ c))]
  rw [show esc (↑j) x ⊞ x = esc (↑j + 1) x from by
    rw [← mas_esc (↑j) 1 x, esc_uno]]
  rw [mas_por (esc (tri j) uno) (x ⊠ c) x]
  rw [nucleo_tres j (tri j) x c]

/-- **La potencia con los dos primeros coeficientes.**  Para todo `j` existe
`c` con

    (1 + x)^j = 1 + j x + (tri j) x^2 + x^3 c

Los coeficientes `j` y `tri j` quedan explicitos — son los que hacen falta en
`k = 1` — y solo el resto es existencial. -/
theorem pot_desplazado_tres (j : Nat) (x : ZPhi) :
    ∃ c : ZPhi, pot j (uno ⊞ x) =
      (uno ⊞ esc (↑j) x) ⊞ (cuad x ⊠ (esc (tri j) uno ⊞ (x ⊠ c))) := by
  induction j with
  | zero =>
      refine ⟨cero, ?_⟩
      show uno = (uno ⊞ esc (0 : Int) x) ⊞ (cuad x ⊠ (esc (0 : Int) uno ⊞ (x ⊠ cero)))
      simp only [esc_cero, por_cero, mas_cero]
  | succ j ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨(c ⊞ esc (tri j) uno) ⊞ (c ⊠ x), ?_⟩
      rw [pot_succ, hc, paso_tres (j) x c]
      rw [show (↑j + 1 : Int) = ↑(j + 1) from by omega]
      rw [show tri (j + 1) = ↑j + tri j from by rw [tri_succ, Int.add_comm]]

/-! ## 3. El escalon `k = 1` para todo impar -/

/-- La potencia de `Nat` y la de `Int` coinciden bajo el cast. -/
theorem natCast_pot (n j : Nat) : ((n ^ j : Nat) : Int) = (n : Int) ^ j := by
  induction j with
  | zero => rw [Nat.pow_zero, Int.pow_zero]; rfl
  | succ j ih => rw [Nat.pow_succ, Int.natCast_mul, ih, Int.pow_succ]

theorem natCast_cuad (q : Nat) : ((q ^ 2 : Nat) : Int) = (q : Int) * (q : Int) := by
  rw [natCast_pot, show (2 : Nat) = 1 + 1 from rfl, Int.pow_add, Int.pow_one]

theorem natCast_cubo (q : Nat) :
    ((q ^ 3 : Nat) : Int) = (q : Int) * (q : Int) * (q : Int) := by
  rw [natCast_pot, show (3 : Nat) = 1 + 1 + 1 from rfl, Int.pow_add, Int.pow_add,
    Int.pow_one]

/-- **El arranque en `k = 1` para todo impar `q = 2m + 1`.**  Con
`x = q alpha`, la expansion de orden 3 da error `q^2 (alpha^2 tri q + ...)`, y
`q | tri q` mata un `q` de los dos que ya trae `q^2`: el error queda en `q^3`.
Sin primalidad, sin `Nat.choose` y sin cocientes. -/
theorem levantamiento_base_impar (m : Nat) (alpha : ZPhi) :
    CongZPhi ((2 * m + 1) ^ 3) (pot (2 * m + 1) (uno ⊞ esc (↑(2 * m + 1)) alpha))
      (uno ⊞ esc (((2 * m + 1) ^ 2 : Nat) : Int) alpha) := by
  obtain ⟨c, hc⟩ := pot_desplazado_tres (2 * m + 1) (esc (↑(2 * m + 1)) alpha)
  rw [hc]
  rw [natCast_cuad]
  rw [show esc (↑(2 * m + 1)) (esc (↑(2 * m + 1)) alpha)
      = esc (↑(2 * m + 1) * ↑(2 * m + 1)) alpha from esc_comp _ _ _]
  rw [cong_mas_der]
  rw [cuad_esc]
  rw [por_mas (esc (↑(2 * m + 1) * ↑(2 * m + 1)) (cuad alpha))
    (esc (tri (2 * m + 1)) uno) (esc (↑(2 * m + 1)) alpha ⊠ c)]
  rw [show esc (↑(2 * m + 1) * ↑(2 * m + 1)) (cuad alpha) ⊠ esc (tri (2 * m + 1)) uno
      = esc (↑(2 * m + 1) * ↑(2 * m + 1) * tri (2 * m + 1)) (cuad alpha) from by
    rw [esc_por_esc, por_uno]]
  rw [← por_assoc (esc (↑(2 * m + 1) * ↑(2 * m + 1)) (cuad alpha))
    (esc (↑(2 * m + 1)) alpha) c]
  rw [esc_por_esc]
  rw [← esc_por]
  have hdiv1 : (((2 * m + 1) ^ 3 : Nat) : Int) ∣
      ↑(2 * m + 1) * ↑(2 * m + 1) * tri (2 * m + 1) := by
    rw [natCast_cubo, tri_impar]
    exact ⟨↑m, by int_ring⟩
  have hdiv2 : (((2 * m + 1) ^ 3 : Nat) : Int) ∣
      ↑(2 * m + 1) * ↑(2 * m + 1) * ↑(2 * m + 1) := by
    rw [natCast_cubo]
    exact ⟨1, by int_ring⟩
  exact cong_cero_mas ((2 * m + 1) ^ 3) _ _
    (cong_esc_cero ((2 * m + 1) ^ 3) _ _ hdiv1)
    (cong_esc_cero ((2 * m + 1) ^ 3) _ _ hdiv2)

/-! ## 4. La ramificacion de `5` y el Frobenius del anillo -/

/-- `2 phi - 1`, la direccion ramificada en `5`. -/
def pi5 : ZPhi := ⟨-1, 2⟩

/-- **La ramificacion.**  `(2 phi - 1)^2 = 5`, con las dos componentes enteras:
no hace falta cocientar por ideales para ver que `5` es un cuadrado en `Z[phi]`. -/
theorem ramificacion_cinco : pi5 ⊠ pi5 = esc 5 uno := by
  show por pi5 pi5 = esc 5 uno
  decide

/-- `phi^5 = 3 + 5 phi`: el quinto Fibonacci, que es lo que hace que el Frobenius
modulo `5` caiga en la parte racional con coeficiente `3`. -/
theorem phi_pot_cinco : pot 5 phi = ⟨3, 5⟩ := by decide

/-- Las `25` clases residuales de `Z[phi]/(5)`: en todas, `u^5 = u.re + 3 u.im`. -/
theorem cinco_residuo : ∀ r s : Fin 5,
    CongZPhi 5 (pot 5 ⟨(r : Int), (s : Int)⟩) ⟨(r : Int) + 3 * (s : Int), 0⟩ := by
  decide

/-- **El Frobenius modulo `5`.**  `u^5` es congruente con `u.re + 3 u.im`, que es
racional.  Se prueba reduciendo `u` a sus residuos (la congruencia es compatible
con `pot`), evaluando las `25` clases y volviendo por transitividad. -/
theorem frobenius_cinco (u : ZPhi) :
    CongZPhi 5 (pot 5 u) ⟨u.re + 3 * u.im, 0⟩ := by
  have hr : (0 : Int) ≤ u.re % 5 := Int.emod_nonneg u.re (by omega)
  have hr5 : u.re % 5 < 5 := Int.emod_lt_of_pos u.re (by omega)
  have hs : (0 : Int) ≤ u.im % 5 := Int.emod_nonneg u.im (by omega)
  have hs5 : u.im % 5 < 5 := Int.emod_lt_of_pos u.im (by omega)
  have e1 : (((u.re % 5).toNat : Int)) = u.re % 5 := Int.toNat_of_nonneg hr
  have e2 : (((u.im % 5).toNat : Int)) = u.im % 5 := Int.toNat_of_nonneg hs
  have h1 : (u.re % 5).toNat < 5 := by omega
  have h2 : (u.im % 5).toNat < 5 := by omega
  have hred : CongZPhi 5 u ⟨(((u.re % 5).toNat : Int)), (((u.im % 5).toNat : Int))⟩ := by
    refine ⟨⟨u.re / 5, ?_⟩, ⟨u.im / 5, ?_⟩⟩
    · show u.re - ((u.re % 5).toNat : Int) = (5 : Int) * (u.re / 5)
      rw [e1]
      have := Int.emod_add_mul_ediv u.re 5
      omega
    · show u.im - ((u.im % 5).toNat : Int) = (5 : Int) * (u.im / 5)
      rw [e2]
      have := Int.emod_add_mul_ediv u.im 5
      omega
  have hp := cong_pot 5 5 u _ hred
  have hres : CongZPhi 5 (pot 5 ⟨(((u.re % 5).toNat : Int)), (((u.im % 5).toNat : Int))⟩)
      ⟨((u.re % 5).toNat : Int) + 3 * ((u.im % 5).toNat : Int), 0⟩ :=
    cinco_residuo ⟨(u.re % 5).toNat, h1⟩ ⟨(u.im % 5).toNat, h2⟩
  refine cong_trans 5 _ _ _ hp (cong_trans 5 _ _ _ hres ?_)
  show (5 : Int) ∣ ((u.re % 5).toNat : Int) + 3 * ((u.im % 5).toNat : Int) -
      (u.re + 3 * u.im) ∧ (5 : Int) ∣ (0 : Int) - 0
  refine ⟨?_, ?_⟩
  · rw [e1, e2]
    have k1 := Int.emod_add_mul_ediv u.re 5
    have k2 := Int.emod_add_mul_ediv u.im 5
    omega
  · exact ⟨0, by rw [Int.sub_zero, Int.mul_zero]⟩

/-! ## 5. El criterio de `c_5` -/

/-- **El criterio.**  `u^5 = u (mod 5)` exactamente cuando `u.im` es multiplo de
`5`: la componente en la direccion ramificada `2 phi - 1` es lo unico que impide
que `u` caiga en el cuerpo primo. -/
theorem criterio_c5_fijo (u : ZPhi) :
    CongZPhi 5 (pot 5 u) u ↔ (5 : Int) ∣ u.im := by
  have h := frobenius_cinco u
  constructor
  · intro hu
    have h2 : CongZPhi 5 ⟨u.re + 3 * u.im, 0⟩ u :=
      cong_trans 5 _ _ _ (cong_symm 5 _ _ h) hu
    have hb : (5 : Int) ∣ (0 : Int) - u.im := h2.2
    obtain ⟨c, hc⟩ := hb
    refine ⟨-c, ?_⟩
    rw [Int.mul_neg]
    omega
  · intro hb
    have h3 : CongZPhi 5 ⟨u.re + 3 * u.im, 0⟩ u := by
      obtain ⟨c, hc⟩ := hb
      refine ⟨⟨3 * c, ?_⟩, ⟨-c, ?_⟩⟩
      · show (u.re + 3 * u.im) - u.re = (5 : Int) * (3 * c)
        rw [hc]
        int_ring
      · show (0 : Int) - u.im = (5 : Int) * -c
        rw [hc, Int.mul_neg]
        omega
    exact cong_trans 5 _ _ _ h h3

/-- **El criterio en unidades modulo `5`.**  Si `u v = 1 (mod 5)`, entonces
`u^4 = 1 (mod 5)` exactamente cuando `5 | u.im`.  Es la forma en que `c_5 = 1`
entra en la escalera: la unidad `phi`, con componente no nula en `2 phi - 1`,
absorbe un factor `5` en el orden. -/
theorem unidad_c5 (u v : ZPhi) (h : CongZPhi 5 (u ⊠ v) uno) :
    CongZPhi 5 (pot 4 u) uno ↔ (5 : Int) ∣ u.im := by
  constructor
  · intro hu
    have h5 : CongZPhi 5 (pot 5 u) u := by
      show CongZPhi 5 (pot 4 u ⊠ u) u
      have h1 : CongZPhi 5 (pot 4 u ⊠ u) (uno ⊠ u) := cong_por 5 _ _ _ _ hu (cong_refl 5 u)
      have h2 : CongZPhi 5 (uno ⊠ u) u := by
        rw [uno_por]
        exact cong_refl 5 u
      exact cong_trans 5 _ _ _ h1 h2
    exact (criterio_c5_fijo u).mp h5
  · intro hb
    have h5 : CongZPhi 5 (pot 5 u) u := (criterio_c5_fijo u).mpr hb
    have h1 : CongZPhi 5 (pot 4 u ⊠ (u ⊠ v)) (pot 4 u) := by
      have := cong_por 5 (pot 4 u) (pot 4 u) (u ⊠ v) uno (cong_refl 5 (pot 4 u)) h
      rwa [por_uno] at this
    have h2 : CongZPhi 5 ((pot 4 u ⊠ u) ⊠ v) (u ⊠ v) :=
      cong_por 5 _ _ _ _ h5 (cong_refl 5 v)
    have h4 : CongZPhi 5 (pot 4 u ⊠ (u ⊠ v)) (u ⊠ v) := by
      rw [← por_assoc (pot 4 u) u v]
      exact h2
    exact cong_trans 5 _ _ _ (cong_symm 5 _ _ h1) (cong_trans 5 _ _ _ h4 h)

/-- `phi` es una unidad modulo `5`: `phi * (phi - 1) = 1`. -/
theorem unidad_phi : CongZPhi 5 (phi ⊠ ⟨-1, 1⟩) uno := by decide

/-- **`c_5 = 1` en `phi`.**  La unidad `phi` no cumple `u^4 = 1` modulo `5`: su
orden base absorbe el factor ramificado. -/
theorem no_cinco_phi : ¬ CongZPhi 5 (pot 4 phi) uno := by
  rw [unidad_c5 phi ⟨-1, 1⟩ unidad_phi]
  show ¬ ((5 : Int) ∣ (1 : Int))
  intro h
  obtain ⟨c, hc⟩ := h
  omega

/-- **`c_5 = 0` en la parte racional.**  `⟨2, 5⟩` es una unidad modulo `5` (es
`2` en el cuerpo primo) y su cuarta potencia ya es `1`: no absorbe ningun `5`. -/
theorem si_cinco_dos_cinco : CongZPhi 5 (pot 4 ⟨2, 5⟩) uno := by
  rw [unidad_c5 ⟨2, 5⟩ ⟨3, 0⟩ (by decide)]
  show (5 : Int) ∣ (5 : Int)
  exact ⟨1, by omega⟩

end BaseImparRamificacionH87
