import FormalizacionMonotile.Topologia.TorreAfinH84

/-!
  H85: el corrimiento de la potencia — `delta = vq q l` en toda la torre.

  H84 dejo la torre afin del periodo base: `vq q (ord k) = (k - k0) + c` y la
  sombra residual `S` invariante en `k`.  Falta el paso que la medicion de H81
  ya usaba sin teorema: pasar de `u` a `u^l`.  La regla del grupo es
  `ord (u^l) = ord u / gcd (ord u) l`, y H82 ya midio su valoracion
  (`corrimiento`: `vq q (a / gcd a m) = vq q a - vq q m`).

  ## 1. El exponente de la potencia

  Componiendo `corrimiento` con `exponente_afin_desde` de H84:

      vq q (ord (u^l)) = ((k - k0) + c) - vq q l          (k >= k0)

  El corrimiento `delta` de la medicion es exactamente `vq q l`: para `l = 3`
  en `q = 2` vale `0` y las celdas coinciden con las de `fib`; para `l = 2^m`
  vale `m` y la escalera baja `m` peldanos.  La resta esta truncada en `0`, que
  es lo que produce la saturacion: si el corrimiento iguala la altura, la
  `q`-parte se extingue.

  ## 2. La sombra de la potencia

  Con `l = q^d * L` (`L` la parte residual de `l`, coprima con `q`), el `gcd`
  con `q^E * S` es `q^min(E,d) * gcd S L`, y el cociente queda

      parteResidual q (ord (u^l)) = S / gcd S l

  constante en toda la torre e independiente de `k`: subir la torre alarga la
  `q`-parte, la potencia recorta `vq q l`, y la sombra solo pierde el `gcd` con
  `l`.  Para `l` coprimo con `q` el `gcd` es `1` y la sombra es la del periodo
  base: el caso `l = 3`, `l = 5` de la 2-adica.

  ## Lo que estos teoremas son y lo que no son

  Son aritmetica de `Nat`: el periodo de `u^l` es un cociente por un `gcd`, y no
  se necesita el grupo.  Que ese cociente sea el orden de `u^l` en
  `Z[phi]/(q^k)` es `orden_potencia` de H81, que entra como hipotesis cuando
  hace falta (`orden_potencia_primo`, `orden_potencia_mul` de H82).  Las
  predicciones sobre `fib^2`, `fib^4` y `fib^5` son medicion hecha con la
  maquina de `scripts/universalidad_h81.py` (falsador efimero, no versionado),
  no kernel.
-/

set_option maxHeartbeats 800000

namespace CorrimientoPotenciasH85

open AnatomiaColisionesH76
open UniversalidadH81
open CorrimientoValuacionH82
open ProyeccionSylowH83
open TorreAfinH84

/-! ## 0. El periodo de la potencia -/

/-- **El periodo de `u^l`.**  Si `u` tiene periodo `a`, el de `u^l` es
`a / gcd a l`: la regla de los grupos escrita en `Nat`, sin el grupo.  Es la
misma cantidad que `orden_potencia` de H81 calcula en el anillo, y la que H82
llama `a / gcd a m` en `corrimiento`. -/
noncomputable def ordenPotencia (a l : Nat) : Nat := a / Nat.gcd a l

/-! ## 1. El `gcd` de dos potencias por sus sombras -/

/-- **El `gcd` cuando la potencia de `l` no supera a la de `a`.**  Con
`d <= E`, `q` primo y ni `S` ni `L` divisibles por `q`,
`gcd (q^E S) (q^d L) = q^d * gcd S L`: la `q`-parte del `gcd` es la del factor
mas corto y las sombras se cruzan solas.  Sale de `Nat.gcd_mul_left` y de
`Coprime.gcd_mul_left_cancel` con la coprimalidad de `q^(E-d)` con `L`. -/
theorem gcd_pot_mul_le (q E d S L : Nat) (hq : Primo q) (h : d ≤ E)
    (hL : ¬ q ∣ L) :
    Nat.gcd (q ^ E * S) (q ^ d * L) = q ^ d * Nat.gcd S L := by
  have h1 := Nat.gcd_mul_left (q ^ d) (q ^ (E - d) * S) L
  have h2 : q ^ d * (q ^ (E - d) * S) = q ^ E * S := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le h]
  have h3 : Nat.gcd (q ^ (E - d) * S) L = Nat.gcd S L :=
    Nat.Coprime.gcd_mul_left_cancel S (coprime_pot_of_no_dvd q L (E - d) hq hL)
  rwa [h2, h3] at h1

/-- **El `gcd` de dos potencias, sin comparar exponentes.**  El caso general:
la `q`-parte del `gcd` es `q` elevado al minimo y las sombras se cruzan.  Los
dos casos se reducen a `gcd_pot_mul_le` por `Nat.gcd_comm`. -/
theorem gcd_pot_mul (q E d S L : Nat) (hq : Primo q) (hS : ¬ q ∣ S)
    (hL : ¬ q ∣ L) :
    Nat.gcd (q ^ E * S) (q ^ d * L) = q ^ Nat.min E d * Nat.gcd S L := by
  by_cases h : d ≤ E
  · rw [show Nat.min E d = d from Nat.min_eq_right h]
    exact gcd_pot_mul_le q E d S L hq h hL
  · have h' : E ≤ d := by omega
    rw [show Nat.min E d = E from Nat.min_eq_left h', Nat.gcd_comm,
      Nat.gcd_comm S L]
    exact gcd_pot_mul_le q d E L S hq h' hS

/-- **La sombra sobrevive a la potencia.**  Escrito `q^n * R` con `q` fuera de
`R`, la parte residual es `R`: la `q`-parte se cancela entera.  Es la version
con exponente de `parte_residual_descomp` de H83, y necesita `R` no nulo. -/
theorem parteResidual_pot_mul (q n R : Nat) (hq : Primo q) (hR : R ≠ 0)
    (hnd : ¬ q ∣ R) : parteResidual q (q ^ n * R) = R := by
  have hq0 : 0 < q := by have := primo_uno_lt q hq; omega
  unfold parteResidual
  rw [vq_pot_mul_coprimo q n R hq hR hnd,
    Nat.mul_div_cancel_left R (Nat.pow_pos hq0)]

/-! ## 2. El exponente afin de la potencia -/

/-- **El corrimiento de la torre es `vq q l`.**  Bajo la torre afin de H84,
el periodo de `u^l` tiene valoracion `((k - k0) + c) - vq q l` para todo
`k >= k0`: el corrimiento `delta` de la medicion es la valoracion de la
potencia.  Es `corrimiento` de H82 compuesto con `exponente_afin_desde`. -/
theorem exponente_afin_potencia (q c S : Nat) (hq : Primo q) (ord : Nat → Nat)
    (k0 : Nat) (hS : S ≠ 0) (hnd : ¬ q ∣ S) (hbase : ord k0 = q ^ c * S)
    (hesc : ∀ k, k0 ≤ k → ord (k + 1) = q * ord k) :
    ∀ k l, k0 ≤ k → l ≠ 0 →
      vq q (ordenPotencia (ord k) l) = ((k - k0) + c) - vq q l := by
  have hq0 : 0 < q := by have := primo_uno_lt q hq; omega
  intro k l hk hl
  have hb0 : ord k0 ≠ 0 := by
    rw [hbase]
    exact Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos hq0) (Nat.pos_of_ne_zero hS))
  have hdes : ord k = q ^ (k - k0) * ord k0 :=
    periodo_escalera_desde q ord k0 hesc k hk
  have hk0 : ord k ≠ 0 := by
    rw [hdes]
    exact Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos hq0) (Nat.pos_of_ne_zero hb0))
  unfold ordenPotencia
  rw [corrimiento q (ord k) l hq hk0 hl,
    exponente_afin_desde q c S hq ord k0 hS hnd hbase hesc k hk]

/-- **La saturacion en el suelo.**  Si el corrimiento `vq q l` alcanza la
altura de la torre, la `q`-parte de la potencia se extingue: la valoracion es
`0`.  Es la mitad que explica por que `fib^4` deja de crecer en `k = 3` y las
celdas de `l = 2^m` bajan `m` peldanos. -/
theorem extincion_potencia_afin (q c S : Nat) (hq : Primo q) (ord : Nat → Nat)
    (k0 : Nat) (hS : S ≠ 0) (hnd : ¬ q ∣ S) (hbase : ord k0 = q ^ c * S)
    (hesc : ∀ k, k0 ≤ k → ord (k + 1) = q * ord k) :
    ∀ k l, k0 ≤ k → l ≠ 0 → (k - k0) + c ≤ vq q l →
      vq q (ordenPotencia (ord k) l) = 0 := by
  intro k l hk hl hle
  rw [exponente_afin_potencia q c S hq ord k0 hS hnd hbase hesc k l hk hl,
    Nat.sub_eq_zero_of_le hle]

/-- **La invariancia de la coprimalidad.**  Si `l` es coprimo con `q` —los
`l = 3`, `l = 5` de la 2-adica, o cualquier impar en `q = 2`— el corrimiento es
`0` y la valoracion de `u^l` es la de `u` en toda la torre: las celdas son las
mismas, no una ley nueva. -/
theorem invariancia_coprima_escalera (q c S : Nat) (hq : Primo q) (ord : Nat → Nat)
    (k0 : Nat) (hS : S ≠ 0) (hnd : ¬ q ∣ S) (hbase : ord k0 = q ^ c * S)
    (hesc : ∀ k, k0 ≤ k → ord (k + 1) = q * ord k) :
    ∀ k l, k0 ≤ k → l ≠ 0 → Nat.Coprime q l →
      vq q (ordenPotencia (ord k) l) = vq q (ord k) := by
  have hq2 : 2 ≤ q := by have := primo_uno_lt q hq; omega
  intro k l hk hl hcop
  have hndl : ¬ q ∣ l := by
    intro hdvd
    have hgcd : q ∣ Nat.gcd q l := Nat.dvd_gcd (Nat.dvd_refl q) hdvd
    rw [hcop.gcd_eq_one] at hgcd
    have := Nat.le_of_dvd (by omega : 0 < 1) hgcd
    omega
  rw [exponente_afin_potencia q c S hq ord k0 hS hnd hbase hesc k l hk hl,
    vq_cero_of_no_dvd q l hq2 hl hndl, Nat.sub_zero,
    exponente_afin_desde q c S hq ord k0 hS hnd hbase hesc k hk]

/-! ## 3. La sombra de la potencia -/

/-- **La sombra de `u^l` no depende de la altura.**  En toda la torre, la parte
residual del periodo de `u^l` es `S / gcd S l`: la potencia solo le quita a la
sombra su `gcd` con `l`.  Para `l` coprimo con `q` es la sombra del periodo
base; para `l = 2^m` en `q = 2` es `S` partido por una potencia de `2`, que es
el unico sitio donde la 2-adica puede perder la sombra. -/
theorem sombra_potencia_torre (q c S : Nat) (hq : Primo q) (ord : Nat → Nat)
    (k0 : Nat) (hS : S ≠ 0) (hnd : ¬ q ∣ S) (hbase : ord k0 = q ^ c * S)
    (hesc : ∀ k, k0 ≤ k → ord (k + 1) = q * ord k) :
    ∀ k l, k0 ≤ k → l ≠ 0 →
      parteResidual q (ordenPotencia (ord k) l) = S / Nat.gcd S l := by
  have hq0 : 0 < q := by have := primo_uno_lt q hq; omega
  intro k l hk hl
  obtain ⟨hldes, hLnd⟩ := parte_residual_descomp q l hq hl
  have hdes : ord k = q ^ ((k - k0) + c) * S := by
    rw [periodo_escalera_desde q ord k0 hesc k hk, hbase, ← Nat.mul_assoc,
      ← Nat.pow_add]
  -- (1) el `gcd` del periodo con `l` es `q^min(E,d) * gcd S L`
  have hgcd : Nat.gcd (ord k) l =
      q ^ Nat.min ((k - k0) + c) (vq q l) * Nat.gcd S (parteResidual q l) := by
    have h := gcd_pot_mul q ((k - k0) + c) (vq q l) S (parteResidual q l)
      hq hnd hLnd
    rwa [← hdes, ← hldes] at h
  -- (2) la `q`-parte de `l` no aporta al `gcd` de la sombra
  have hgg : Nat.gcd S l = Nat.gcd S (parteResidual q l) := by
    have h := Nat.Coprime.gcd_mul_left_cancel_right (parteResidual q l)
      (coprime_pot_of_no_dvd q S (vq q l) hq hnd)
    rwa [← hldes] at h
  -- (3) el exponente que sobrevive al corrimiento
  have hEd : (k - k0) + c - Nat.min ((k - k0) + c) (vq q l) =
      (k - k0) + c - vq q l := by
    by_cases h : vq q l ≤ (k - k0) + c
    · rw [show Nat.min ((k - k0) + c) (vq q l) = vq q l from
        Nat.min_eq_right h]
    · rw [show Nat.min ((k - k0) + c) (vq q l) = (k - k0) + c from
          Nat.min_eq_left (by omega),
        Nat.sub_self, Nat.sub_eq_zero_of_le (by omega)]
  have hgS : Nat.gcd S (parteResidual q l) ∣ S :=
    Nat.gcd_dvd_left S (parteResidual q l)
  have hdiv : S / Nat.gcd S (parteResidual q l) *
      Nat.gcd S (parteResidual q l) = S := Nat.div_mul_cancel hgS
  have hR0 : S / Nat.gcd S (parteResidual q l) ≠ 0 := by
    rintro h0
    rw [h0, Nat.zero_mul] at hdiv
    exact hS hdiv.symm
  -- la sombra recortada sigue siendo coprima con `q`
  have hRnd : ¬ q ∣ S / Nat.gcd S (parteResidual q l) := by
    rintro hdvd
    obtain ⟨j, hj⟩ := hdvd
    have h2 : q ∣ S / Nat.gcd S (parteResidual q l) *
        Nat.gcd S (parteResidual q l) :=
      ⟨j * Nat.gcd S (parteResidual q l), by rw [hj, Nat.mul_assoc]⟩
    rw [hdiv] at h2
    exact hnd h2
  -- (4) el periodo de `u^l`: la potencia del corrimiento por la sombra nueva
  have hb : ordenPotencia (ord k) l =
      q ^ ((k - k0) + c - vq q l) * (S / Nat.gcd S (parteResidual q l)) := by
    unfold ordenPotencia
    rw [hgcd, hdes]
    have hE : q ^ ((k - k0) + c) * S =
        q ^ Nat.min ((k - k0) + c) (vq q l) *
          (q ^ ((k - k0) + c - Nat.min ((k - k0) + c) (vq q l)) * S) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add,
        Nat.add_sub_of_le (Nat.min_le_left ((k - k0) + c) (vq q l))]
    rw [hE, Nat.mul_div_mul_left (m := q ^ Nat.min ((k - k0) + c) (vq q l))
      _ _ (Nat.pow_pos hq0), hEd, Nat.mul_div_assoc _ hgS]
  rw [hb, hgg]
  exact parteResidual_pot_mul q ((k - k0) + c - vq q l)
    (S / Nat.gcd S (parteResidual q l)) hq hR0 hRnd

/-- **La sombra de la potencia divide a la base.**  Con `k0 = 1` y el periodo
base dividiendo a `M`, la sombra de `u^l` divide a `M`: es `S / gcd S l`
dividiendo a `S` (por `Nat.div_dvd_of_dvd`) y `S` dividiendo a `M` (por
`sombra_divide_base` de H84).  La potencia solo puede recortar la sombra. -/
theorem sombra_potencia_divide_base (q M : Nat) (hq : Primo q) (ord : Nat → Nat)
    (h0 : ord 1 ≠ 0) (hd : ord 1 ∣ M)
    (hesc : ∀ k, 1 ≤ k → ord (k + 1) = q * ord k) :
    ∀ k l, 1 ≤ k → l ≠ 0 → parteResidual q (ordenPotencia (ord k) l) ∣ M := by
  intro k l hk hl
  obtain ⟨hS0, hSnd⟩ := parte_residual_descomp q (ord 1) hq h0
  have hbase : ord 1 = q ^ vq q (ord 1) * parteResidual q (ord 1) := hS0
  have hR1 : parteResidual q (ord 1) ≠ 0 := by
    rintro h
    rw [h, Nat.mul_zero] at hbase
    exact h0 hbase
  have htorre := sombra_potencia_torre q (vq q (ord 1)) (parteResidual q (ord 1))
    hq ord 1 hR1 hSnd hbase hesc k l hk hl
  have hconst := sombra_constante_torre q (vq q (ord 1)) (parteResidual q (ord 1))
    hq ord 1 hR1 hSnd hbase hesc k hk
  have hSM : parteResidual q (ord 1) ∣ M := by
    rw [← hconst]
    exact sombra_divide_base q M hq ord h0 hd hesc k hk
  rw [htorre]
  exact Nat.dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) hSM

end CorrimientoPotenciasH85
