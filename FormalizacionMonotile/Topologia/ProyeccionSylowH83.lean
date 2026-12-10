import FormalizacionMonotile.Topologia.CorrimientoValuacionH82

/-!
  H83a: proyeccion primaria del periodo (extincion, ortogonalidad, sombra).

  H82 dejo una sola resta: `vq q (a / gcd a m) = vq q a - vq q m`.  Si el
  exponente es una potencia del propio primo, `m = q^k`, esa resta se lee como
  una escalera truncada, y la escalera tiene tres consecuencias exactas:

  1. **Extincion.**  Pasada la altura `vq q a`, el periodo pierde toda su
     `q`-parte: `vq q (a / gcd a (q^k)) = 0` para `k >= vq q a`, y `q` ya no
     divide a lo que queda.  La «quietud» de un primo agotado no es una
     anomalia medida: es la saturacion de `x - k` en `Nat`.

  2. **Ortogonalidad.**  Un primo `r ≠ q` no se entera del cambio de
     exponente: `vq r (a / gcd a (q^k)) = vq r a` para todo `k`.  Multiplicar
     el exponente por `q^k` mueve una sola coordenada del periodo.

  3. **Sombra residual.**  Escrito `a = q^e * R` con `e = vq q a` y
     `R = parteResidual q a`, el residuo `R` es coprimo con `q` en toda
     potencia (`Nat.Coprime (q^k) R`), es exactamente el periodo que sobrevive
     a los `e` escalones (`a / gcd a (q^e) = R`), y si el periodo divide a
     `M * q^e` con `q` fuera de `M`, entonces `R` divide ya a `M`.

  ## Lo que estos teoremas son y lo que no son

  Son aritmetica de `Nat`: una valoracion, un `gcd` y una division.  No
  contienen ningun grupo, ninguna accion, ningun isomorfismo de componentes.
  La lectura de «proyector» o de «componente de Sylow» es una interpretacion
  del enunciado, igual que `hOrd` en H81/H82: si `a` es el orden de `u`, el
  orden de `u^m` es `a / gcd a m`, y eso entra como hipotesis, no se demuestra
  aqui.  En particular:

  - No se demuestra que `a` divida a `(q^2 - 1) * q^(2(k-1))` en la torre
    `Z[phi]/(q^k)`; el corolario `divisor_sombra_residual` solo dice que, *si*
    el periodo divide a un numero de esa forma, la sombra residual divide a la
    parte coprima con `q`.  El teorema del orden del grupo de unidades de la
    torre es medicion, no kernel.
  - No se demuestra que elevar a `q^e` sea un isomorfismo en las componentes
    `r`-primarias.  `ortogonalidad_primos` dice solo que la valoracion `r` no
    cambia; que el orden se conserve entero es `orden_potencia` con
    `gcd a (q^k) = q^k`, es decir, el mismo enunciado numerico.
  - No se demuestra la existencia de `u` ni de su orden, ni que `u^q` sea el
    elemento de la recurrencia vecina.
-/

set_option maxHeartbeats 800000

namespace ProyeccionSylowH83

open AnatomiaColisionesH76
open UniversalidadH81
open CorrimientoValuacionH82

/-! ## 1. La valoracion de la potencia del propio primo -/

/-- **`vq q (q^k) = k`.**  Solo `k` copias del primo: la valoracion cuenta
copias, y `vq q q = 1`.  Es el unico dato nuevo que la escalera necesita de H81;
todo lo demas es H82. -/
theorem vq_pot_self (q k : Nat) (hq : Primo q) : vq q (q ^ k) = k := by
  have hq0 : q ≠ 0 := by have := primo_uno_lt q hq; omega
  rw [vq_pow_primo q q k hq hq0, vq_self q hq, Nat.mul_one]

/-! ## 2. Extincion finita -/

/-- **La escalera truncada.**  La forma cerrada que resume la extincion y el
corrimiento en una sola linea: subir `k` escalones de `q` baja la valoracion `k`
unidades mientras quede altura, y despues ya no baja mas. -/
theorem escalera (q a k : Nat) (hq : Primo q) (ha : a ≠ 0) :
    vq q (a / Nat.gcd a (q ^ k)) =
      if k ≤ vq q a then vq q a - k else 0 := by
  have hq0 : 0 < q := by have := primo_uno_lt q hq; omega
  have hm : q ^ k ≠ 0 := Nat.ne_of_gt (Nat.pow_pos hq0)
  rw [corrimiento q a (q ^ k) hq ha hm, vq_pot_self q k hq]
  by_cases h : k ≤ vq q a
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    omega

/-- **Extincion de la `q`-parte.**  Para `k >= vq q a` el periodo de `u^(q^k)`
ya no tiene ningun factor `q`: la escalera `vq q a - k` toco el suelo. -/
theorem extincion_potencia (q a k : Nat) (hq : Primo q) (ha : a ≠ 0)
    (hk : vq q a ≤ k) :
    vq q (a / Nat.gcd a (q ^ k)) = 0 := by
  have hq0 : 0 < q := by have := primo_uno_lt q hq; omega
  have hm : q ^ k ≠ 0 := Nat.ne_of_gt (Nat.pow_pos hq0)
  rw [corrimiento q a (q ^ k) hq ha hm, vq_pot_self q k hq]
  omega

/-- **Y ya no divide.**  La forma en divisibilidad de la extincion: cuando el
exponente agota la altura `vq q a`, `q` no divide al periodo resultante. -/
theorem extincion_no_dvd (q a k : Nat) (hq : Primo q) (ha : a ≠ 0)
    (hk : vq q a ≤ k) : ¬ q ∣ a / Nat.gcd a (q ^ k) := by
  have hq2 : 2 ≤ q := by have := primo_uno_lt q hq; omega
  have hga : Nat.gcd a (q ^ k) ∣ a := Nat.gcd_dvd_left a (q ^ k)
  have hgpos : 0 < Nat.gcd a (q ^ k) := Nat.gcd_pos_of_pos_left (q ^ k) (Nat.pos_of_ne_zero ha)
  have hq0' : 0 < a / Nat.gcd a (q ^ k) := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hga) hgpos
  have hcero : vq q (a / Nat.gcd a (q ^ k)) = 0 := extincion_potencia q a k hq ha hk
  intro hd
  have h1 : q ^ 1 ∣ a / Nat.gcd a (q ^ k) := by rwa [Nat.pow_one]
  have h2 : 1 ≤ vq q (a / Nat.gcd a (q ^ k)) :=
    (vq_dvd_iff q (a / Nat.gcd a (q ^ k)) 1 hq2 (Nat.ne_of_gt hq0')).mp h1
  omega

/-! ## 3. Ortogonalidad de los primos -/

/-- **Un primo no se entera de la potencia de otro.**  `r ≠ q` primo, entonces
`vq r (q^k) = 0` y el corrimiento de H82 no mueve la coordenada `r`: la
valoracion `r`-adica del periodo es la misma para todo `k`. -/
theorem ortogonalidad_primos (q r a k : Nat) (hq : Primo q) (hr : Primo r)
    (hqr : q ≠ r) (ha : a ≠ 0) :
    vq r (a / Nat.gcd a (q ^ k)) = vq r a := by
  have hr2 : 2 ≤ r := by have := primo_uno_lt r hr; omega
  have hq1 : 1 < q := primo_uno_lt q hq
  have hq0 : q ≠ 0 := by omega
  have hrq : ¬ r ∣ q := by
    intro hd
    rcases primo_dvd_self q r hq hd with h1 | h1
    · have := primo_uno_lt r hr; omega
    · exact hqr h1.symm
  have hcero : vq r q = 0 := vq_cero_of_no_dvd r q hr2 hq0 hrq
  have hpot : vq r (q ^ k) = 0 := by
    rw [vq_pow_primo r q k hr hq0, hcero, Nat.mul_zero]
  have hqk0 : q ^ k ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega))
  rw [corrimiento r a (q ^ k) hr ha hqk0, hpot, Nat.sub_zero]

/-! ## 4. La sombra residual -/

/-- **La parte residual del periodo.**  El periodo sin su `q`-parte: lo que
queda cuando se han subido los `vq q a` escalones de la torre. -/
noncomputable def parteResidual (q a : Nat) : Nat := a / q ^ vq q a

/-- **Descomposicion del periodo.**  `a = q^e * R` con `e = vq q a` y `q` sin
dividir a `R`: el analogo para el periodo de lo que `vq_descomp` hace con
cualquier numero.  Las dos mitades se leen de la descomposicion de `vq`. -/
theorem parte_residual_descomp (q a : Nat) (hq : Primo q) (ha : a ≠ 0) :
    a = q ^ vq q a * parteResidual q a ∧ ¬ q ∣ parteResidual q a := by
  have hq2 : 2 ≤ q := by have := primo_uno_lt q hq; omega
  have hq0 : 0 < q := by omega
  obtain ⟨o, hno, ho⟩ := vq_descomp q a hq2 ha
  have hpos : 0 < q ^ vq q a := Nat.pow_pos hq0
  -- el cociente y `o` coinciden: al multiplicar los dos por `q^e` se obtiene `a`
  have hmul : q ^ vq q a * parteResidual q a = a := by
    unfold parteResidual
    exact Nat.mul_div_cancel' (vq_spec q a hq2 ha).1
  have hdiv : parteResidual q a = o :=
    Nat.eq_of_mul_eq_mul_left hpos (hmul.trans hno)
  constructor
  · rw [hdiv]; exact hno
  · rw [hdiv]; exact ho

/-- **El residuo es coprimo con toda potencia del primo.**  Se apoya en
`gcd_primo` de H82 (`gcd n q` solo vale `1` o `q`) y sube a `q^k` con
`Nat.Coprime.pow_left`. -/
theorem coprime_pot_of_no_dvd (q n k : Nat) (hq : Primo q) (h : ¬ q ∣ n) :
    Nat.Coprime (q ^ k) n := by
  have h1 : Nat.Coprime q n := by
    show Nat.gcd q n = 1
    rw [Nat.gcd_comm, gcd_primo n q hq, ite_eq_right h]
  exact h1.pow_left k

/-- **El residuo es coprimo con toda potencia del primo.**  `q` no divide a la
sombra, luego `gcd q R = 1`, y subir a `q^k` conserva la coprimalidad. -/
theorem parte_residual_coprima (q a k : Nat) (hq : Primo q) (ha : a ≠ 0) :
    Nat.Coprime (q ^ k) (parteResidual q a) := by
  obtain ⟨-, hno⟩ := parte_residual_descomp q a hq ha
  exact coprime_pot_of_no_dvd q (parteResidual q a) k hq hno

/-- **El residuo es el periodo que sobrevive.**  Con `k = vq q a` el `gcd` es
`q^e` entero (porque `q^e` divide a `a`) y el cociente de `orden_potencia` es
exactamente `parteResidual q a`. -/
theorem orden_potencia_residual (q a : Nat) (hq : Primo q) (ha : a ≠ 0) :
    a / Nat.gcd a (q ^ vq q a) = parteResidual q a := by
  have hq2 : 2 ≤ q := by have := primo_uno_lt q hq; omega
  have hd : q ^ vq q a ∣ a := (vq_spec q a hq2 ha).1
  rw [Nat.gcd_eq_right hd]
  unfold parteResidual
  rfl

/-- **La sombra divide a la parte coprima.**  Si el periodo divide a
`M * q^e`, la sombra residual divide ya a `M`: es la forma en `Nat` del «el
periodo residual divide a `q^2 - 1`» de la torre.  No hace falta suponer que `q`
no divida a `M`: la coprimalidad de la sombra con `q^e` ya lo fuerza. -/
theorem divisor_sombra_residual (q a M e : Nat) (hq : Primo q) (ha : a ≠ 0)
    (hd : a ∣ M * q ^ e) : parteResidual q a ∣ M := by
  obtain ⟨hdes, hno⟩ := parte_residual_descomp q a hq ha
  have hR : parteResidual q a ∣ a := by
    refine ⟨q ^ vq q a, ?_⟩
    rw [Nat.mul_comm]
    exact hdes
  have hcop : Nat.Coprime (parteResidual q a) (q ^ e) :=
    (coprime_pot_of_no_dvd q (parteResidual q a) e hq hno).symm
  have hd' : parteResidual q a ∣ q ^ e * M := by
    rw [Nat.mul_comm]
    exact Nat.dvd_trans hR hd
  exact hcop.dvd_of_dvd_mul_left hd'

end ProyeccionSylowH83
