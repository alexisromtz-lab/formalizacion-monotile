import FormalizacionMonotile.Topologia.ProyeccionSylowH83

/-!
  H84a: la torre afin — umbral, exponente y sombra constante.

  H83 escribio la ley del periodo para el arranque `k = 1`, pero la medicion de
  H81 encontro tres regimenes y ese arranque solo cubre dos:

  - primos no ramificados (`q != 5`): `vq q (ord k) = k - 1` (`k0 = 1`, `c = 0`);
  - `q = 5`, ramificado: el factor `5` ya esta en el periodo base y
    `vq 5 (ord k) = k` (`k0 = 1`, `c = 1`);
  - `q = 2` con `u = 1 (mod 2)`: hay un escalon plano y la escalera arranca en
    `k0 = 3`, con `vq 2 (ord k) = k - 3`.

  Los tres son el mismo enunciado si la escalera se engancha en un umbral
  `k0 >= 1` con altura inicial `c` (`ord k0 = q^c * S`, `q` sin dividir a `S`):

      ord (k+1) = q * ord k         (k >= k0)
      ord k0    = q^c * S           (q no divide a S, S no nulo)
      -------------------------------------------------------
      ord k                = q^(k-k0) * ord k0
      vq q (ord k)         = (k - k0) + c
      parteResidual q (ord k) = S

  ## 1. La escalera desde el umbral

  La forma cerrada `ord k = q^(k-k0) * ord k0` por induccion sobre el numero de
  escalones.  No usa la primalidad de `q` ni que el periodo base sea no nulo: es
  solo la recurrencia telescopada, y por eso vale igual para el arranque
  retrasado 2-adico (`k0 = 3`).

  ## 2. El exponente afin

  Con la forma cerrada y `ord k0 = q^c * S` sin `q` en `S`, la valoracion es una
  recta de pendiente `1` en `k`: `(k - k0) + c`.  El unico dato de H81/H83 que
  entra es la aditividad `vq_mul_primo` y `vq_pot_self`; el `0` de `vq q S` es
  `vq_cero_of_no_dvd` de H82.

  ## 3. La sombra constante

  `parteResidual q (ord k)` es `ord k` dividido entre su propia `q`-parte, y con
  el exponente afin ese cociente es `S` para todo `k >= k0`: la sombra residual
  es invariante en toda la torre.  Es la version con umbral del «la sombra mide
  lo que la torre conserva» de H83.

  ## 4. La cota ajustada y la conexion con H83

  Para `k0 = 1` y `ord 1 | M`, la forma cerrada da `ord k | M * q^(k-1)`.
  Combinado con `divisor_sombra_residual` de H83 en `e = k - 1` —y no en
  `e = 2(k-1)` como decia el comentario de H83— la sombra divide ya a `M` sin
  usar la coprimalidad de `M` con `q`: la fuerza la coprimalidad de la sombra.

  ## Lo que estos teoremas son y lo que no son

  Son aritmetica de `Nat`: una recurrencia, una valoracion y un cociente.  La
  torre `Z[phi]/(q^k)`, la existencia de `u` y su orden entran como hipotesis
  (`hesc`, `hbase`), nunca como teorema: que el orden del grupo de unidades de
  la torre siga esa escalera es medicion (`scripts/universalidad_h81.py`,
  `scripts/clases_dos_adicas_h79.py`), no kernel.  En particular no se
  demuestra que `ord 1` divida a `q^2 - 1`, ni que la sombra `S` sea ese `q^2-1`
  partido por su `q`-parte: eso es el dato medido que `M` representa.
-/

set_option maxHeartbeats 800000

namespace TorreAfinH84

open AnatomiaColisionesH76
open UniversalidadH81
open CorrimientoValuacionH82
open ProyeccionSylowH83

/-! ## 1. La escalera desde el umbral -/

/-- **La escalera telescopada.**  Con la recurrencia `ord (k+1) = q * ord k` a
partir de `k0`, el periodo en `k` es el de `k0` multiplicado por `q` una vez por
escalon.  Vale para cualquier umbral, incluido el arranque retrasado
2-adico de la medicion (`k0 = 3`). -/
theorem periodo_escalera_desde (q : Nat) (ord : Nat → Nat) (k0 : Nat)
    (hesc : ∀ k, k0 ≤ k → ord (k + 1) = q * ord k) :
    ∀ k, k0 ≤ k → ord k = q ^ (k - k0) * ord k0 := by
  have haux : ∀ m, ord (k0 + m) = q ^ m * ord k0 := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      have hstep : ord (k0 + (j + 1)) = q * ord (k0 + j) := by
        have h := hesc (k0 + j) (by omega)
        rwa [Nat.add_succ] at h
      calc ord (k0 + (j + 1)) = q * ord (k0 + j) := hstep
        _ = q * (q ^ j * ord k0) := by rw [ih]
        _ = (q * q ^ j) * ord k0 := (Nat.mul_assoc q (q ^ j) (ord k0)).symm
        _ = (q ^ j * q) * ord k0 := by rw [Nat.mul_comm q (q ^ j)]
        _ = q ^ (j + 1) * ord k0 := by rw [Nat.pow_succ]
  intro k hk
  have h1 := haux (k - k0)
  have hk' : k0 + (k - k0) = k := by omega
  rwa [hk'] at h1

/-! ## 2. El exponente afin -/

/-- **La valoracion de `q^e * S` con `q` fuera de `S`.**  Es `e`: la potencia
aporta `e` copias del primo y la sombra ninguna.  La coprimalidad entra por
`vq_cero_of_no_dvd` de H82. -/
theorem vq_pot_mul_coprimo (q e S : Nat) (hq : Primo q) (hS : S ≠ 0)
    (hnd : ¬ q ∣ S) : vq q (q ^ e * S) = e := by
  have hq0 : 0 < q := by have := primo_uno_lt q hq; omega
  have hq2 : 2 ≤ q := by have := primo_uno_lt q hq; omega
  have hpot : q ^ e ≠ 0 := Nat.ne_of_gt (Nat.pow_pos hq0)
  rw [vq_mul_primo q (q ^ e) S hq hpot hS, vq_pot_self q e hq,
    vq_cero_of_no_dvd q S hq2 hS hnd, Nat.add_zero]

/-- **El exponente es afin en la altura.**  Si la escalera arranca en `k0` con
`ord k0 = q^c * S` y `q` no divide a `S`, entonces
`vq q (ord k) = (k - k0) + c` para todo `k >= k0`.  Es el enunciado unico de los
tres regimenes medidos: `k0 = 1, c = 0` (primos no ramificados),
`k0 = 1, c = 1` (`q = 5`) y `k0 = 3, c = 0` (2-adico con `u = 1 (mod 2)`). -/
theorem exponente_afin_desde (q c S : Nat) (hq : Primo q) (ord : Nat → Nat) (k0 : Nat)
    (hS : S ≠ 0) (hnd : ¬ q ∣ S) (hbase : ord k0 = q ^ c * S)
    (hesc : ∀ k, k0 ≤ k → ord (k + 1) = q * ord k) :
    ∀ k, k0 ≤ k → vq q (ord k) = (k - k0) + c := by
  have hq0 : 0 < q := by have := primo_uno_lt q hq; omega
  have hbase0 : ord k0 ≠ 0 := by
    rw [hbase]
    exact Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos hq0) (Nat.pos_of_ne_zero hS))
  intro k hk
  have hdes : ord k = q ^ (k - k0) * ord k0 :=
    periodo_escalera_desde q ord k0 hesc k hk
  have hqk : q ^ (k - k0) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos hq0)
  rw [hdes, vq_mul_primo q (q ^ (k - k0)) (ord k0) hq hqk hbase0,
    vq_pot_self q (k - k0) hq, hbase, vq_pot_mul_coprimo q c S hq hS hnd]

/-! ## 3. La sombra constante -/

/-- **La sombra residual no depende de la altura.**  Escrito el periodo como
`q^(vq q (ord k))` por su parte residual, la parte residual es la misma `S` del
arranque para todo `k >= k0`: subir la torre solo alarga la `q`-parte.  Es la
version con umbral de `parte_residual_descomp` de H83. -/
theorem sombra_constante_torre (q c S : Nat) (hq : Primo q) (ord : Nat → Nat) (k0 : Nat)
    (hS : S ≠ 0) (hnd : ¬ q ∣ S) (hbase : ord k0 = q ^ c * S)
    (hesc : ∀ k, k0 ≤ k → ord (k + 1) = q * ord k) :
    ∀ k, k0 ≤ k → parteResidual q (ord k) = S := by
  have hq0 : 0 < q := by have := primo_uno_lt q hq; omega
  intro k hk
  have hdes : ord k = q ^ ((k - k0) + c) * S := by
    rw [periodo_escalera_desde q ord k0 hesc k hk, hbase, ← Nat.mul_assoc,
      ← Nat.pow_add]
  unfold parteResidual
  rw [exponente_afin_desde q c S hq ord k0 hS hnd hbase hesc k hk, hdes,
    Nat.mul_div_cancel_left S (Nat.pow_pos hq0)]

/-! ## 4. La cota ajustada y la conexion con H83 -/

/-- **El exponente baja de `2(k-1)` a `k-1`.**  Con la escalera desde `k0 = 1`,
el periodo en `k` divide a `M * q^(k-1)` siempre que el periodo base divida a
`M`.  Es la identificacion exacta de `S` con la parte coprima de `M`: la torre
solo aporta la potencia `q^(k-1)`, no su cuadrado. -/
theorem cota_ajustada_orden (q M : Nat) (ord : Nat → Nat)
    (hd : ord 1 ∣ M) (hesc : ∀ k, 1 ≤ k → ord (k + 1) = q * ord k) :
    ∀ k, 1 ≤ k → ord k ∣ M * q ^ (k - 1) := by
  intro k hk
  have hdes : ord k = q ^ (k - 1) * ord 1 :=
    periodo_escalera_desde q ord 1 (by omega) k hk
  obtain ⟨t, ht⟩ := hd
  rw [hdes, ht]
  refine ⟨t, ?_⟩
  rw [Nat.mul_comm (ord 1 * t) (q ^ (k - 1)), Nat.mul_assoc]

/-- **La sombra divide a la base.**  La conexion con H83 en el exponente
correcto: `divisor_sombra_residual` con `e = k - 1` sobre la cota ajustada dice
que la parte residual del periodo divide ya a `M`, sin suponer que `q` no divida
a `M`.  Es el «`S | q^2 - 1`» de la medicion, ahora como teorema condicionado a
la escalera. -/
theorem sombra_divide_base (q M : Nat) (hq : Primo q) (ord : Nat → Nat)
    (h0 : ord 1 ≠ 0) (hd : ord 1 ∣ M)
    (hesc : ∀ k, 1 ≤ k → ord (k + 1) = q * ord k) :
    ∀ k, 1 ≤ k → parteResidual q (ord k) ∣ M := by
  have hq0 : 0 < q := by have := primo_uno_lt q hq; omega
  intro k hk
  have hdes : ord k = q ^ (k - 1) * ord 1 :=
    periodo_escalera_desde q ord 1 (by omega) k hk
  have hk0 : ord k ≠ 0 := by
    rw [hdes]
    exact Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos hq0) (Nat.pos_of_ne_zero h0))
  exact divisor_sombra_residual q (ord k) M (k - 1) hq hk0
    (cota_ajustada_orden q M ord hd hesc k hk)

end TorreAfinH84
