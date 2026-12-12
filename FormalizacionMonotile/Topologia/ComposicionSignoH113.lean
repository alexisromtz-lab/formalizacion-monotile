import FormalizacionMonotile.Topologia.SignoLocalH112

/-!
  H113: el signo compuesto por `CRT`, y por que el tercer caso es heterogeneidad.

  H112 cerro el signo **local**: en toda potencia de primo impar el escalar
  `c_m = F_(2a-1)` solo puede ser `+1` o `-1`.  H111 mostro que en un modulo
  compuesto puede aparecer un tercer caso: `c^2 = 1`, `c != +-1`.  Este modulo
  explica la diferencia con una sola ley de composicion.

  ## 1. La ley de composicion

  Si `j | m`, y `alpha`, `a` son los rangos de `j` y `m`, entonces
  `alpha | a` (H107) y, escribiendo `a = alpha * t`,

      phi^(2a) = (phi^(2 alpha))^t.

  La primera coordenada de esa identidad es exactamente

      F_(2a-1) = (F_(2 alpha-1))^t   (mod j).

  Ese es `signo_componente`: el signo global proyectado a un bloque es **la
  potencia `t` del signo del bloque**.  No se usa `EsFamilia` ni la existencia
  de un orden: solo `pot_par_escalar` (H108), `alfa_dvd_de_dvd` (H107) y
  `cong_pot`/`cong_mod_menor`.

  La version con signo `eps` (`signo_bloque`) es la que se aplica: si el bloque
  ve `c_alpha = eps`, el modulo ve `eps^t`.  Basta el lema elemental
  `dvd_pot_sub` (`m | x - y ==> m | x^q - y^q`).

  ## 2. Corolario de bloques impares

  Sea `j = p^k` con `p` impar y `p^k | m`.  Por H112, `c_alpha` es `+1` o `-1`
  modulo `j`; entonces `eps^t` tambien es `+1` o `-1`, y por tanto

      p^k | F_(2a-1) - 1   o   p^k | F_(2a-1) + 1.

  Es el contenido preciso de "el tercer caso no es local": **ningun bloque de
  potencia de primo impar puede producir un escalar distinto de `+-1`**.  La
  ambiguedad nace al combinar bloques por `CRT`, o en la torre de `2`.

  ## 3. El tercer caso es heterogeneidad (`tercer_caso_iff`)

  Para `u, v` coprimos la congruencia modulo `u v` se reparte:

      (u v | c - 1 o u v | c + 1)  <=>  (los dos bloques ven el mismo signo).

  La direccion `<=` usa que dos divisibilidades coprimas se multiplican
  (`signo_uniforme_sube`, via `natAbs`, sin `Classical.choice`).  Su
  contrarreciproco es la lectura de H111: si `c_m` no es `+-1`, los bloques no
  pueden tener el mismo signo.  Como cada bloque impar solo ve `+-1`, eso ya es
  heterogeneidad estricta.

  ## 4. Los testigos `15`, `21` y `24`

  Con los rangos exactos (H105/H106/H109 y `rango_7 = 4` calculado aqui):

  | `m`  | `a` | bloques     | exponentes | signo por bloque | `c_m` |
  |------|-----|-------------|------------|------------------|-------|
  | `15` | 10  | `3`, `5`    | `5`, `2`   | `-1`, `+1`       | `11`  |
  | `21` | 4   | `3`, `7`    | `2`, `1`   | `+1`, `-1`       | `13`  |
  | `24` | 6   | `8`, `3`    | `2`, `3`   | `+1` tras elevar, `-1` | `17` |

  En los tres casos `c_m` no es `+-1` modulo `m` (tercer caso de H111), y en los
  tres la causa es la heterogeneidad de los signos de los bloques.  Para `24`
  el bloque `8` ni siquiera es localmente `+-1` (`c_8 = 5`): su cuadrado es
  `+1`, y el exponente `t = 2` lo convierte en el signo `+1` del CRT.

  Axiomas: el modulo queda en `[propext, Quot.sound]`; no entra
  `Classical.choice` ni `grind`.
-/

set_option maxHeartbeats 1000000

namespace ComposicionSignoH113

open LevantamientoBinomialH86
open PuenteAlphaTorreH92
open UnidadesNormaZPhiH90
open BaseImparRamificacionH87
open EscaleraImparH88
open ColapsoProyectivoH108
open CassiniOrbitasH109
open OrdenExactoOrbitaH110
open SimetriaCentralH111
open SignoLocalH112
open FrobeniusPhiH97
open CierreCompuestoH100
open CotaAlphaIncondicionalH98
open OrdenConstructivoH94
open AnatomiaColisionesH76
open LeyTresSumandosAntiprismaH66
open PotenciasDosH106
open PotenciasCincoH105
open ClasificacionExcepcionesH107
open TorrePotenciasPrimoH99
open PrimosConcretosH104

/-! ## 1. Potencias de una diferencia -/

/-- **Si `m | x - y`, entonces `m | x^q - y^q`.**  La identidad usada es
`x^(q+1) - y^(q+1) = (x^q - y^q) x + (x - y) y^q`; no hace falta que `y` sea
invertible ni que `x, y` sean unidades. -/
theorem dvd_pot_sub (m : Nat) (x y : Int) (h : (m : Int) ∣ x - y) (q : Nat) :
    (m : Int) ∣ x ^ q - y ^ q := by
  induction q with
  | zero =>
      refine ⟨0, ?_⟩
      rw [Int.pow_zero, Int.pow_zero, Int.sub_self, Int.mul_zero]
  | succ q ih =>
      have e : x ^ (q + 1) - y ^ (q + 1) =
          (x ^ q - y ^ q) * x + (x - y) * y ^ q := by
        rw [Int.pow_succ, Int.pow_succ, Int.sub_mul, Int.sub_mul]
        int_ring
      rw [e]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left (c := x) ih)
        (Int.dvd_mul_of_dvd_left (c := y ^ q) h)

/-! ## 2. La ley de composicion del signo -/

/-- **El signo global proyectado a un bloque es una potencia del signo del
bloque.**  Con `j | m`, `EsRango j alpha` y `EsRango m a`, se tiene
`alpha | a` (H107); escribiendo `a = alpha t` y elevando `phi^(2 alpha) = c_alpha`

    F_(2a-1) = (F_(2alpha-1))^t   (mod j).

Es el puente exacto entre la clasificacion local (H112) y el escalar de un
modulo compuesto (H108/H111). -/
theorem signo_componente (j m alpha a : Nat) (hj : EsRango j alpha)
    (hm : EsRango m a) (hdiv : j ∣ m) (halpha : 1 ≤ alpha) (ha : 1 ≤ a) :
    (j : Int) ∣ fib (2 * a - 1) - fib (2 * alpha - 1) ^ (a / alpha) := by
  have halpha_a : alpha ∣ a := alfa_dvd_de_dvd hj hm hdiv
  obtain ⟨t, ht⟩ := halpha_a
  have halpha_pos : 0 < alpha := by omega
  have hjInt : (j : Int) ∣ (m : Int) := by
    obtain ⟨c, hc⟩ := hdiv
    exact ⟨(c : Int), by rw [hc]; simp⟩
  -- `phi^(2a) = c_m` modulo `m`, y por tanto modulo `j`.
  have hcm : CongZPhi m (pot (2 * a) phi) (esc (fib (2 * a - 1)) uno) :=
    pot_par_escalar m a hm ha
  have hcj : CongZPhi j (pot (2 * a) phi) (esc (fib (2 * a - 1)) uno) :=
    cong_mod_menor j m _ _ hcm hjInt
  -- `phi^(2a) = (phi^(2 alpha))^t`.
  have hkey : pot (2 * a) phi = pot t (pot (2 * alpha) phi) := by
    rw [pot_pot]
    congr 1
    rw [ht]
    ac_rfl
  -- Elevar `phi^(2 alpha) = c_alpha` a `t`.
  have halpha_cong : CongZPhi j (pot (2 * alpha) phi) (esc (fib (2 * alpha - 1)) uno) :=
    pot_par_escalar j alpha hj halpha
  have hpot := cong_pot j t _ _ halpha_cong
  rw [← hkey] at hpot
  have hpot' : CongZPhi j (pot (2 * a) phi) (esc (fib (2 * alpha - 1) ^ t) uno) := by
    have hesc : pot t (esc (fib (2 * alpha - 1)) uno) = esc (fib (2 * alpha - 1) ^ t) uno := by
      rw [pot_esc, pot_uno_uno]
    rwa [hesc] at hpot
  -- Igualar las dos expresiones de `phi^(2a)`.
  have hboth : CongZPhi j (esc (fib (2 * a - 1)) uno)
      (esc (fib (2 * alpha - 1) ^ t) uno) :=
    cong_trans j _ _ _ (cong_symm j _ _ hcj) hpot'
  have h1 := hboth.1
  simp only [esc, uno] at h1
  rw [Int.mul_one, Int.mul_one] at h1
  have htdiv : a / alpha = t := by
    rw [ht]
    exact Nat.mul_div_cancel_left t halpha_pos
  rwa [htdiv]

/-- **Version con signo.**  Si el bloque `j` ve `c_alpha = eps`, el modulo ve
`eps^(a/alpha)`.  Es `signo_componente` mas `dvd_pot_sub`. -/
theorem signo_bloque (j m alpha a : Nat) (eps : Int) (hj : EsRango j alpha)
    (hm : EsRango m a) (hdiv : j ∣ m) (halpha : 1 ≤ alpha) (ha : 1 ≤ a)
    (hc : (j : Int) ∣ fib (2 * alpha - 1) - eps) :
    (j : Int) ∣ fib (2 * a - 1) - eps ^ (a / alpha) := by
  have hcomp := signo_componente j m alpha a hj hm hdiv halpha ha
  have hp := dvd_pot_sub j (fib (2 * alpha - 1)) eps hc (a / alpha)
  have hd := Int.dvd_add hcomp hp
  rwa [show fib (2 * a - 1) - fib (2 * alpha - 1) ^ (a / alpha) +
      (fib (2 * alpha - 1) ^ (a / alpha) - eps ^ (a / alpha)) =
      fib (2 * a - 1) - eps ^ (a / alpha) from by omega] at hd

/-! ## 3. Ningun bloque impar produce el tercer caso -/

/-- `(-1)^t` es `1` o `-1`.  Es toda la aritmetica de signos que necesita el
corolario de bloques. -/
theorem neguno_pot_signo (t : Nat) :
    (-1 : Int) ^ t = 1 ∨ (-1 : Int) ^ t = -1 := by
  induction t with
  | zero => exact Or.inl (Int.pow_zero (-1))
  | succ t ih =>
      rw [Int.pow_succ]
      rcases ih with h | h
      · right
        rw [h, Int.one_mul]
      · left
        rw [h]
        decide

/-- **Todo bloque de potencia de primo impar ve `c_m` como `+-1`.**  Si
`p^k | m` con `p` impar, entonces `p^k | F_(2a-1) - 1` o
`p^k | F_(2a-1) + 1`.  Por H112 el signo del bloque es `+-1`; elevado a
`t = a / alpha_(p^k)` sigue siendo `+-1`.  El tercer caso de H111 no puede
originarse en un bloque impar. -/
theorem bloque_impar_signo (p k m a : Nat) (hp : Primo p) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (hm : EsRango m a) (hdiv : p ^ k ∣ m) (ha : 1 ≤ a) :
    (((p ^ k : Nat) : Int) ∣ fib (2 * a - 1) - 1) ∨
      (((p ^ k : Nat) : Int) ∣ fib (2 * a - 1) + 1) := by
  have halpha : 1 ≤ alfaTorre p k := by
    have := alfaTorre_pos p hp k hk
    omega
  have hj : EsRango (p ^ k) (alfaTorre p k) := esRangoTorre p hp k hk
  rcases signo_potencia_impar p k (alfaTorre p k) hp hp2 hk hj halpha with hc | hc
  · left
    have h := signo_bloque (p ^ k) m (alfaTorre p k) a 1 hj hm hdiv halpha ha hc
    simpa [Int.one_pow] using h
  · have hc' : (((p ^ k : Nat) : Int)) ∣ fib (2 * alfaTorre p k - 1) - (-1) := by
      simpa using hc
    have h := signo_bloque (p ^ k) m (alfaTorre p k) a (-1) hj hm hdiv halpha ha hc'
    rcases neguno_pot_signo (a / alfaTorre p k) with hsign | hsign
    · left
      rw [hsign] at h
      exact h
    · right
      rw [hsign] at h
      simpa using h

/-! ## 4. La separacion `CRT` del tercer caso -/

/-- **Un signo uniforme en dos bloques coprimos sube al producto.**  Se pasa a
`natAbs` (como H100) para multiplicar las dos divisibilidades coprimas sin
`Classical.choice`, y se vuelve a `Int`. -/
theorem signo_uniforme_sube (u v a : Nat) (eps : Int) (hcop : Nat.Coprime u v)
    (hu : (u : Int) ∣ fib (2 * a - 1) - eps)
    (hv : (v : Int) ∣ fib (2 * a - 1) - eps) :
    ((u * v : Nat) : Int) ∣ fib (2 * a - 1) - eps := by
  have hNu : u ∣ (fib (2 * a - 1) - eps).natAbs := nat_dvd_natAbs hu
  have hNv : v ∣ (fib (2 * a - 1) - eps).natAbs := nat_dvd_natAbs hv
  have hprod : u * v ∣ (fib (2 * a - 1) - eps).natAbs := by
    obtain ⟨m, hm⟩ := hNu
    have hvm : v ∣ m := hcop.symm.dvd_of_dvd_mul_left (by rw [← hm]; exact hNv)
    obtain ⟨k, hk⟩ := hvm
    exact ⟨k, by rw [hm, hk, Nat.mul_assoc]⟩
  exact int_dvd_of_nat_dvd hprod

/-- **El tercer caso es exactamente la heterogeneidad entre dos bloques
coprimos.**  Para `u, v` coprimos, `u v` no ve `+-1` si y solo si los dos
bloques no ven el mismo signo.  Es la dicotomia de H111 leida como fenomeno de
composicion: el escalar no trivial no vive en un bloque, vive en el desacuerdo
entre bloques. -/
theorem tercer_caso_iff (u v a : Nat) (hcop : Nat.Coprime u v) :
    (¬ ((u * v : Nat) : Int) ∣ fib (2 * a - 1) - 1 ∧
        ¬ ((u * v : Nat) : Int) ∣ fib (2 * a - 1) + 1) ↔
      ¬ (((u : Int) ∣ fib (2 * a - 1) - 1 ∧ (v : Int) ∣ fib (2 * a - 1) - 1) ∨
        ((u : Int) ∣ fib (2 * a - 1) + 1 ∧ (v : Int) ∣ fib (2 * a - 1) + 1)) := by
  have hdivu : (u : Int) ∣ ((u * v : Nat) : Int) := by
    refine ⟨(v : Int), ?_⟩
    simp [Int.natCast_mul]
  have hdivv : (v : Int) ∣ ((u * v : Nat) : Int) := by
    refine ⟨(u : Int), ?_⟩
    simp [Int.natCast_mul, Int.mul_comm]
  constructor
  · rintro ⟨h1, h2⟩
    rintro (⟨hu1, hv1⟩ | ⟨hu2, hv2⟩)
    · exact h1 (signo_uniforme_sube u v a 1 hcop hu1 hv1)
    · have hsub := signo_uniforme_sube u v a (-1) hcop (by simpa using hu2)
        (by simpa using hv2)
      exact h2 (by simpa using hsub)
  · intro h
    refine ⟨?_, ?_⟩
    · intro hc
      exact h (Or.inl ⟨Int.dvd_trans hdivu hc, Int.dvd_trans hdivv hc⟩)
    · intro hc
      exact h (Or.inr ⟨Int.dvd_trans hdivu hc, Int.dvd_trans hdivv hc⟩)

/-! ## 5. Los rangos de los testigos -/

/-- `alpha_7 = 4`: el orden de `phi` modulo `7` es `16` y el `gcd` con `4` deja
`4`.  Mismo calculo que `rango_dos`/`rango_cinco` de H98, sin teoria nueva. -/
theorem rango_siete : rango 7 = 4 := by
  have htecho : techo 7 = 336 := by decide
  have h16 : ordenDe 7 336 = 16 := by decide
  unfold rango ordPhi
  rw [htecho, h16]
  decide

/-- `EsRango 7 4`: `7 | F_(2n) <-> 4 | n`. -/
theorem esRango_siete : EsRango 7 4 := by
  have h := esRangoPrimo 7 primo_siete
  rwa [rango_siete] at h

/-- `EsRango 15 10`: `lcm(alpha_3, alpha_5) = lcm(2,5) = 10`. -/
theorem esRango_quince : EsRango 15 10 := by
  have h := esRangoMul 3 5 2 5
    (coprimo_de_distintos 3 5 primo_tres primo_cinco (by decide))
    CassiniOrbitasH109.rango_tres (esRango_cinco_exacto 1 (by decide))
  have hc : Nat.lcm 2 5 = 10 := by decide
  simpa [hc] using h

/-- `EsRango 21 4`: `lcm(alpha_3, alpha_7) = lcm(2,4) = 4`. -/
theorem esRango_veintiuno : EsRango 21 4 := by
  have h := esRangoMul 3 7 2 4
    (coprimo_de_distintos 3 7 primo_tres primo_siete (by decide))
    CassiniOrbitasH109.rango_tres esRango_siete
  have hc : Nat.lcm 2 4 = 4 := by decide
  simpa [hc] using h

/-- `EsRango 8 3`, la fila plana `alpha_2 = alpha_4 = alpha_8 = 3` de H106. -/
theorem esRango_ocho : EsRango 8 3 := by
  simpa using esRango_dos_exacto 3 (by decide)

/-- `EsRango 24 6`: `lcm(alpha_8, alpha_3) = lcm(3,2) = 6`. -/
theorem esRango_veinticuatro : EsRango 24 6 := by
  have h := esRangoMul 8 3 3 2
    ((coprimo_de_distintos 2 3 primo_dos primo_tres (by decide)).pow 3 1)
    esRango_ocho CassiniOrbitasH109.rango_tres
  have hc : Nat.lcm 3 2 = 6 := by decide
  simpa [hc] using h

/-! ## 6. El testigo `15`: `-1` en `3`, `+1` en `5` -/

/-- La componente `3` de `15`: el signo de `3` es `-1` y el exponente `5` lo
conserva. -/
theorem quince_mod_tres : (3 : Int) ∣ fib (2 * 10 - 1) + 1 := by
  have h := signo_bloque 3 15 2 10 (-1) CassiniOrbitasH109.rango_tres esRango_quince
    (by decide) (by decide) (by decide)
    (by simpa using (by decide : (3 : Int) ∣ fib (2 * 2 - 1) + 1))
  have hsign : (-1 : Int) ^ (10 / 2) = -1 := by decide
  rw [hsign] at h
  rwa [show fib (2 * 10 - 1) - (-1) = fib (2 * 10 - 1) + 1 from by omega] at h

/-- La componente `5` de `15`: el signo de `5` es `-1` y el exponente `2` lo
convierte en `+1`. -/
theorem quince_mod_cinco : (5 : Int) ∣ fib (2 * 10 - 1) - 1 := by
  have h := signo_bloque 5 15 5 10 (-1) (esRango_cinco_exacto 1 (by decide))
    esRango_quince (by decide) (by decide) (by decide)
    (by simpa using (by decide : (5 : Int) ∣ fib (2 * 5 - 1) + 1))
  have hsign : (-1 : Int) ^ (10 / 5) = 1 := by decide
  rw [hsign] at h
  simpa using h

/-- `15` es tercer caso: `c_15 = F_19 = 4181 = 11 (mod 15)`, y `11` no es
`+-1`.  Los dos bloques discrepan (`-1` en `3`, `+1` en `5`). -/
theorem quince_tercer_caso :
    EsRango 15 10 ∧
      (15 : Int) ∣ fib (2 * 10 - 1) - 11 ∧
      ¬ (15 : Int) ∣ fib (2 * 10 - 1) - 1 ∧
      ¬ (15 : Int) ∣ fib (2 * 10 - 1) + 1 :=
  ⟨esRango_quince, by decide, by decide, by decide⟩

/-! ## 7. El testigo `21`: `+1` en `3`, `-1` en `7` -/

/-- La componente `3` de `21`: signo `-1` con exponente `2`, luego `+1`. -/
theorem veintiuno_mod_tres : (3 : Int) ∣ fib (2 * 4 - 1) - 1 := by
  have h := signo_bloque 3 21 2 4 (-1) CassiniOrbitasH109.rango_tres esRango_veintiuno
    (by decide) (by decide) (by decide)
    (by simpa using (by decide : (3 : Int) ∣ fib (2 * 2 - 1) + 1))
  have hsign : (-1 : Int) ^ (4 / 2) = 1 := by decide
  rw [hsign] at h
  simpa using h

/-- La componente `7` de `21`: signo `-1` con exponente `1`, luego `-1`. -/
theorem veintiuno_mod_siete : (7 : Int) ∣ fib (2 * 4 - 1) + 1 := by
  have h := signo_bloque 7 21 4 4 (-1) esRango_siete esRango_veintiuno
    (by decide) (by decide) (by decide)
    (by simpa using (by decide : (7 : Int) ∣ fib (2 * 4 - 1) + 1))
  have hsign : (-1 : Int) ^ (4 / 4) = -1 := by decide
  rw [hsign] at h
  rwa [show fib (2 * 4 - 1) - (-1) = fib (2 * 4 - 1) + 1 from by omega] at h

/-- `21` es tercer caso: `c_21 = F_7 = 13`, y `13` no es `+-1` modulo `21`.
Los bloques discrepan (`+1` en `3`, `-1` en `7`). -/
theorem veintiuno_tercer_caso :
    EsRango 21 4 ∧
      (21 : Int) ∣ fib (2 * 4 - 1) - 13 ∧
      ¬ (21 : Int) ∣ fib (2 * 4 - 1) - 1 ∧
      ¬ (21 : Int) ∣ fib (2 * 4 - 1) + 1 :=
  ⟨esRango_veintiuno, by decide, by decide, by decide⟩

/-! ## 8. El testigo `24`: el bloque `8` no es localmente `+-1` -/

/-- La componente `8` de `24`: el signo local es `c_8 = F_5 = 5`, que no es
`+-1`, pero `5^2 = 1 (mod 8)` y el exponente `t = 6/3 = 2` lo convierte en
`+1`.  Es `signo_componente` sin pasar por `signo_bloque`. -/
theorem veinticuatro_mod_ocho :
    (8 : Int) ∣ fib (2 * 6 - 1) - fib (2 * 3 - 1) ^ (6 / 3) :=
  signo_componente 8 24 3 6 esRango_ocho esRango_veinticuatro
    (by decide) (by decide) (by decide)

/-- La componente `3` de `24`: signo `-1` con exponente `3`, luego `-1`. -/
theorem veinticuatro_mod_tres : (3 : Int) ∣ fib (2 * 6 - 1) + 1 := by
  have h := signo_bloque 3 24 2 6 (-1) CassiniOrbitasH109.rango_tres esRango_veinticuatro
    (by decide) (by decide) (by decide)
    (by simpa using (by decide : (3 : Int) ∣ fib (2 * 2 - 1) + 1))
  have hsign : (-1 : Int) ^ (6 / 2) = -1 := by decide
  rw [hsign] at h
  rwa [show fib (2 * 6 - 1) - (-1) = fib (2 * 6 - 1) + 1 from by omega] at h

/-- **El levantamiento `CRT` de `24`.**  `(+1 mod 8, -1 mod 3)` es `17`, y
`c_24 = F_11 = 89 = 17 (mod 24)`.  La primera congruencia es exacta
(`8 | 17 - 1`), la segunda tambien (`3 | 17 + 1`). -/
theorem veinticuatro_levantamiento :
    (24 : Int) ∣ fib (2 * 6 - 1) - 17 ∧
      (8 : Int) ∣ (17 : Int) - 1 ∧
      (3 : Int) ∣ (17 : Int) + 1 :=
  ⟨by decide, by decide, by decide⟩

/-- `24` es tercer caso: `c_24 = 89`, y `89` no es `+-1` modulo `24`.  Aqui la
heterogeneidad es entre el `+1` que produce el bloque `8` tras elevar al
cuadrado y el `-1` del bloque `3`. -/
theorem veinticuatro_tercer_caso :
    EsRango 24 6 ∧
      (24 : Int) ∣ fib (2 * 6 - 1) - 17 ∧
      ¬ (24 : Int) ∣ fib (2 * 6 - 1) - 1 ∧
      ¬ (24 : Int) ∣ fib (2 * 6 - 1) + 1 :=
  ⟨esRango_veinticuatro, by decide, by decide, by decide⟩

/-! ## 9. Cierre -/

/-- **Cierre H113.**  La ley de composicion del signo por bloques, el corolario
de que ningun bloque de potencia de primo impar produce el tercer caso, la
separacion `CRT` del tercer caso (uniformidad <=> `+-1` modulo el producto), y
los tres testigos `15`, `21`, `24` con sus rangos, sus valores `c_m` y la
prueba de que no son `+-1`. -/
theorem cierre_h113 :
    (∀ j m alpha a : Nat, EsRango j alpha → EsRango m a → j ∣ m →
      1 ≤ alpha → 1 ≤ a →
      (j : Int) ∣ fib (2 * a - 1) - fib (2 * alpha - 1) ^ (a / alpha)) ∧
    (∀ j m alpha a : Nat, (eps : Int) → EsRango j alpha → EsRango m a → j ∣ m →
      1 ≤ alpha → 1 ≤ a → (j : Int) ∣ fib (2 * alpha - 1) - eps →
      (j : Int) ∣ fib (2 * a - 1) - eps ^ (a / alpha)) ∧
    (∀ p k m a : Nat, Primo p → p ≠ 2 → 1 ≤ k → EsRango m a → p ^ k ∣ m →
      1 ≤ a → (((p ^ k : Nat) : Int) ∣ fib (2 * a - 1) - 1) ∨
        (((p ^ k : Nat) : Int) ∣ fib (2 * a - 1) + 1)) ∧
    (∀ u v a : Nat, Nat.Coprime u v →
      ((¬ ((u * v : Nat) : Int) ∣ fib (2 * a - 1) - 1 ∧
          ¬ ((u * v : Nat) : Int) ∣ fib (2 * a - 1) + 1) ↔
        ¬ (((u : Int) ∣ fib (2 * a - 1) - 1 ∧
            (v : Int) ∣ fib (2 * a - 1) - 1) ∨
          ((u : Int) ∣ fib (2 * a - 1) + 1 ∧
            (v : Int) ∣ fib (2 * a - 1) + 1)))) ∧
    (EsRango 15 10 ∧ (15 : Int) ∣ fib (2 * 10 - 1) - 11 ∧
      ¬ (15 : Int) ∣ fib (2 * 10 - 1) - 1 ∧
      ¬ (15 : Int) ∣ fib (2 * 10 - 1) + 1) ∧
    (EsRango 21 4 ∧ (21 : Int) ∣ fib (2 * 4 - 1) - 13 ∧
      ¬ (21 : Int) ∣ fib (2 * 4 - 1) - 1 ∧
      ¬ (21 : Int) ∣ fib (2 * 4 - 1) + 1) ∧
    (EsRango 24 6 ∧ (24 : Int) ∣ fib (2 * 6 - 1) - 17 ∧
      ¬ (24 : Int) ∣ fib (2 * 6 - 1) - 1 ∧
      ¬ (24 : Int) ∣ fib (2 * 6 - 1) + 1) :=
  ⟨signo_componente, fun j m alpha a eps => signo_bloque j m alpha a eps,
    bloque_impar_signo, tercer_caso_iff,
    quince_tercer_caso, veintiuno_tercer_caso, veinticuatro_tercer_caso⟩

end ComposicionSignoH113
