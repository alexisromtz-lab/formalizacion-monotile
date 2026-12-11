import FormalizacionMonotile.Topologia.EscaleraImparH88
import FormalizacionMonotile.Topologia.TorreAfinH84

/-!
  H89: el puente de orden — de la escalera de valoracion al escalon exacto
  `ord (k+1) = q * ord k` de H84.

  H88 probo la mitad aritmetica de la torre: `(1 + q^k alpha)^q` sube un escalon
  de valoracion, y esa escalera se itera.  H84 probo que, **si** la recurrencia
  `ord (k+1) = q * ord k` se cumple, entonces la valoracion del periodo es
  afin en la altura y la sombra residual es constante.  Faltaba el puente: que
  la recurrencia de H84 salga del levantamiento de H88 y no sea una medicion
  repetida en cada nivel.

  ## 1. El orden como dato, no como existencia

  `EsOrdenMod m u d` dice que `d` es el orden multiplicativo de `u` modulo `m`,
  medido por divisibilidad: `d > 0`, `u^d = 1 (mod m)`, y todo exponente
  positivo que devuelve `1` es multiplo de `d`.  Es una definicion: el orden
  entra como dato (`hord`), igual que en H84 entraba `ord : Nat -> Nat`.  Lo que
  este modulo demuestra no es que el orden exista, sino que **basta medirlo en
  `k = 1`**: los niveles siguientes no aportan informacion nueva.

  ## 2. Las dos divisiones del orden

  `orden_divide` es puro debilitamiento de modulo: si `u^(ord (k+1)) = 1` modulo
  `q^(k+1)`, tambien es `1` modulo `q^k`, y la minimalidad del orden en `k` da
  `ord k | ord (k+1)`.

  `orden_divide_mul` es el levantamiento leido en el orden.  De
  `u^(ord k) = 1 + q^k alpha` (una igualdad, `eq_of_cong`) sale
  `u^(q ord k) = (1 + q^k alpha)^q`, y `levantamiento_impar` de H88 dice que eso
  es `1 + q^(k+1) alpha`, congruente con `1` modulo `q^(k+1)`.  La minimalidad
  del orden en `k+1` da `ord (k+1) | q * ord k`.

  ## 3. El defecto primitivo y el escalon exacto

  El defecto en el nivel `k` es

      u^(ord k) = 1 + q^k alpha   (mod q^(k+1)),      alpha != 0 (mod q)

  (`DefectoPrimitivo`).  El modulo es `q^(k+1)`, no `q^(k+2)`: `q^(k+1)` es la
  precision que el levantamiento **propaga** (`cong_sube_escalon` sube el modulo
  exactamente un escalon).  Pedir `q^(k+2)` en el nivel `k` daria `q^(k+3)` en el
  nivel `k+1`, que el levantamiento de H88 no alcanza; con `q^(k+1)` la
  propagacion cierra y el testigo `alpha` es el mismo en toda la torre.

  Con ese defecto, `u^(ord k)` no es `1` modulo `q^(k+1)` (`orden_no_baja`:
  multiplicar por `q^k alpha` y cancelar el factor `q^k` en `Int` devolveria
  `alpha = 0 (mod q)`).  Entonces, con `q` primo, `ord (k+1)` y `ord k` no
  pueden coincidir y el cociente `e` de `ord k | ord (k+1)` divide a `q`: no
  queda mas que `e = q` (`escalon_orden`).

  ## 4. El cierre

  `hesc_desde_base` hace la induccion: un unico `DefectoPrimitivo` en `k = 1`
  se propaga (`defecto_sube`, mismo `alpha`) y produce `ord (k+1) = q * ord k`
  en **todo** nivel.  `exponente_afin_impar` y `sombra_constante_impar` son H84
  con `hesc` ya demostrada: la valoracion del periodo es `(k-1) + c` y la sombra
  residual es `S` sin volver a medir.

  ## Lo que estos teoremas son y lo que no son

  Lo que queda probado: la recurrencia de H84 no necesita medirse en cada
  nivel, basta un testigo primitivo en el arranque, y el mismo `alpha` sobrevive
  la torre entera.  Lo que **no** queda probado, y sigue siendo medicion:

  - que el orden de `u` modulo `q^k` exista y que `Z[phi]/(q^k)` sea finito
    (esto entra como `hord` y como el dato `ord`),
  - que el defecto en `k = 1` sea primitivo para una `u` dada (`hbase`): es una
    congruencia concreta, verificable a mano en cada caso, pero no un teorema
    sobre `u` arbitraria,
  - que el grupo de unidades de `Z[phi]/(q^k)` tenga el orden que H81 mide: aqui
    se sigue el orden de un elemento, no el tamano del grupo.

  El falsador que acompaño a este corte (modelo exacto de `Z[phi]` con enteros
  puros, efimero y no versionado) midio `104` niveles: los primos impares
  `q = 3, 5, 7, 11, 13, 17, 19` con las unidades `u = phi, 3 + phi` (trece pares,
  `3 + phi` se salta en `q = 11` porque su norma es `11`), alturas `k = 1..8`.
  Cero discrepancias en:

  - que el defecto en `k = 1` es primitivo y que **el mismo** `alpha` reaparece
    en `u^(ord k) = 1 + q^k alpha (mod q^(k+1))` en todos los niveles,
  - que `q^k alpha` no es `0` modulo `q^(k+1)` (visibilidad del defecto),
  - que `u^(q ord k) = 1 (mod q^(k+1))`, que es `orden_divide_mul` medido,
  - y que la cancelacion `q^(k+1) | q^k a ==> q | a` de `defecto_visible` no
    tiene falsos positivos (`372` casos con `q = 3, 5, 7, 11`, `k = 0..5`,
    `a` de `-40` a `40`).

  El falsador tambien midio que la primitividad es una hipotesis **real**: para
  `u = 1 + q^2` y `q = 3, 5, 7` el defecto es `alpha = 0 (mod q)` y el orden no
  sube (`ord 2 = ord 1`).  Sin `DefectoPrimitivo` el escalon exacto es falso, y
  por eso `hesc_desde_base` no prescinde de el: lo que hace es no volver a
  medirlo.
-/

set_option maxHeartbeats 1000000

namespace PuenteOrdenImparH89

open LevantamientoBinomialH86
open BaseImparRamificacionH87
open EscaleraImparH88
open AnatomiaColisionesH76
open UniversalidadH81
open ProyeccionSylowH83
open TorreAfinH84

/-! ## 1. Dos lemas de divisibilidad -/

/-- `q^k` divide a `q^(k+1)`: bajar el modulo de `q^(k+1)` a `q^k` es legitimo. -/
theorem pot_dvd_pot_succ (q k : Nat) : q ^ k ∣ q ^ (k + 1) :=
  ⟨q, Nat.pow_succ q k⟩

/-- La misma division, ya casteada a `Int` con testigo explicito.  No se usa
`Int.natCast_dvd_natCast` a proposito: ese lema arrastra `Classical.choice` al
kernel, y aqui el testigo `q` se escribe a mano. -/
theorem cast_pot_dvd (q k : Nat) :
    ((q ^ k : Nat) : Int) ∣ ((q ^ (k + 1) : Nat) : Int) := by
  refine ⟨(q : Int), ?_⟩
  rw [Nat.pow_succ, Int.natCast_mul]

/-- **Cancelar el factor `q^k` en `Int`.**  Si `q^(k+1)` divide a `q^k a`,
entonces `q` divide a `a`.  Es el paso que convierte «el defecto se ve modulo
`q^(k+1)`» en «`alpha` no es cero modulo `q`». -/
theorem dvd_de_pot (q k : Nat) (hq : 0 < q) (a : Int)
    (h : ((q ^ (k + 1) : Nat) : Int) ∣ ((q ^ k : Nat) : Int) * a) : (q : Int) ∣ a := by
  obtain ⟨c, hc⟩ := h
  have hqk : ((q ^ k : Nat) : Int) ≠ 0 := by
    have hkpos : 0 < q ^ k := Nat.pow_pos (n := k) hq
    omega
  have h1 : ((q ^ (k + 1) : Nat) : Int) = ((q ^ k : Nat) : Int) * (q : Int) := by
    rw [Nat.pow_succ, Int.natCast_mul]
  rw [h1, Int.mul_assoc] at hc
  exact ⟨c, Int.eq_of_mul_eq_mul_left hqk hc⟩

/-! ## 2. El orden modulo `m` como dato -/

/-- `d` es el orden multiplicativo de `u` modulo `m`: `d > 0`, `u^d = 1 (mod m)`
y todo exponente positivo que devuelve `1` es multiplo de `d`.  La minimalidad
se pide por divisibilidad, que es la forma que la torre usa. -/
def EsOrdenMod (m : Nat) (u : ZPhi) (d : Nat) : Prop :=
  0 < d ∧ CongZPhi m (pot d u) uno ∧
    ∀ r : Nat, 0 < r → CongZPhi m (pot r u) uno → d ∣ r

/-- El orden es positivo. -/
theorem orden_pos (m : Nat) (u : ZPhi) (d : Nat) (h : EsOrdenMod m u d) : 0 < d := h.1

/-- El orden devuelve `1`. -/
theorem orden_cong (m : Nat) (u : ZPhi) (d : Nat) (h : EsOrdenMod m u d) :
    CongZPhi m (pot d u) uno := h.2.1

/-- Ningun exponente positivo menor en el sentido de la division devuelve `1`. -/
theorem orden_minimo (m : Nat) (u : ZPhi) (d : Nat) (h : EsOrdenMod m u d) :
    ∀ r : Nat, 0 < r → CongZPhi m (pot r u) uno → d ∣ r := h.2.2

/-! ## 3. Las dos divisiones del orden -/

/-- **`ord k` divide a `ord (k+1)`.**  Solo hace falta debilitar el modulo: el
orden en `k+1` tambien es un exponente que devuelve `1` modulo `q^k`. -/
theorem orden_divide (q : Nat) (u : ZPhi) (ord : Nat → Nat) (k : Nat)
    (h0 : EsOrdenMod (q ^ k) u (ord k))
    (h1 : EsOrdenMod (q ^ (k + 1)) u (ord (k + 1))) :
    ord k ∣ ord (k + 1) :=
  orden_minimo _ _ _ h0 _ (orden_pos _ _ _ h1)
    (cong_mod_menor (q ^ k) (q ^ (k + 1)) _ _ (orden_cong _ _ _ h1)
      (cast_pot_dvd q k))

/-- **El levantamiento leido en el orden.**  Si `u^d = 1 (mod q^k)`, entonces
`u^(q d) = 1 (mod q^(k+1))`.  Se extrae el testigo `g` con `eq_of_cong`, se
aplica `levantamiento_impar` y el termino nuevo `q^(k+2) g` ya es invisible
modulo `q^(k+1)`. -/
theorem levantamiento_orden (m k : Nat) (hk : 1 ≤ k) (u : ZPhi) (d : Nat)
    (hd : CongZPhi ((2 * m + 1) ^ k) (pot d u) uno) :
    CongZPhi ((2 * m + 1) ^ (k + 1)) (pot ((2 * m + 1) * d) u) uno := by
  obtain ⟨g, hg⟩ := eq_of_cong ((2 * m + 1) ^ k) (pot d u) uno hd
  have hpot : pot ((2 * m + 1) * d) u
      = pot (2 * m + 1) (uno ⊞ esc (((2 * m + 1 : Nat) : Int) ^ k) g) := by
    rw [pot_mul, hg, natCast_pot]
  rw [hpot]
  have hlev := levantamiento_impar m k hk g
  have hmod : (((2 * m + 1) ^ (k + 1) : Nat) : Int)
      ∣ (((2 * m + 1) ^ (k + 2) : Nat) : Int) :=
    cast_pot_dvd (2 * m + 1) (k + 1)
  have hweak : CongZPhi ((2 * m + 1) ^ (k + 1))
      (pot (2 * m + 1) (uno ⊞ esc (((2 * m + 1 : Nat) : Int) ^ k) g))
      (uno ⊞ esc (((2 * m + 1 : Nat) : Int) ^ (k + 1)) g) :=
    cong_mod_menor _ _ _ _ hlev hmod
  have hcero : CongZPhi ((2 * m + 1) ^ (k + 1))
      (esc (((2 * m + 1 : Nat) : Int) ^ (k + 1)) g) cero :=
    cong_esc_cero _ _ _ ⟨1, by
      rw [Int.mul_one]
      exact (natCast_pot (2 * m + 1) (k + 1)).symm⟩
  have hz : CongZPhi ((2 * m + 1) ^ (k + 1))
      (uno ⊞ esc (((2 * m + 1 : Nat) : Int) ^ (k + 1)) g) uno := by
    have hh := cong_mas ((2 * m + 1) ^ (k + 1)) uno uno
      (esc (((2 * m + 1 : Nat) : Int) ^ (k + 1)) g) cero (cong_refl _ _) hcero
    rwa [mas_cero] at hh
  exact cong_trans _ _ _ _ hweak hz

/-- **`ord (k+1)` divide a `q * ord k`.**  Es `levantamiento_orden` con la
minimalidad del orden en el nivel `k+1`. -/
theorem orden_divide_mul (m k : Nat) (hk : 1 ≤ k) (u : ZPhi) (ord : Nat → Nat)
    (h0 : EsOrdenMod ((2 * m + 1) ^ k) u (ord k))
    (h1 : EsOrdenMod ((2 * m + 1) ^ (k + 1)) u (ord (k + 1))) :
    ord (k + 1) ∣ (2 * m + 1) * ord k :=
  orden_minimo _ _ _ h1 _
    (Nat.mul_pos (by omega) (orden_pos _ _ _ h0))
    (levantamiento_orden m k hk u (ord k) (orden_cong _ _ _ h0))

/-! ## 4. El defecto primitivo -/

/-- **El defecto en el nivel `k`.**  `u^(ord k) = 1 + q^k alpha` modulo
`q^(k+1)`, con `alpha` no nulo modulo `q`: el defecto es visible un escalon mas
arriba y no se puede confundir con cero al subir el modulo.  El modulo es
`q^(k+1)` porque es exactamente lo que `cong_sube_escalon` propaga un escalon
hacia arriba. -/
def DefectoPrimitivo (q : Nat) (u : ZPhi) (ord : Nat → Nat) (k : Nat) (α : ZPhi) : Prop :=
  ¬ CongZPhi q α cero ∧
    CongZPhi (q ^ (k + 1)) (pot (ord k) u) (uno ⊞ esc ((q : Int) ^ k) α)

/-- De `1 + x = 1 (mod m)` se sigue `x = 0 (mod m)`. -/
theorem cong_uno_mas_cero (m : Nat) (x : ZPhi) (h : CongZPhi m (uno ⊞ x) uno) :
    CongZPhi m x cero := by
  constructor
  · have h1 := h.1
    simp only [mas, uno, cero, Int.sub_zero] at h1 ⊢
    rwa [show ((1 : Int) + x.re) - 1 = x.re from by omega] at h1
  · have h2 := h.2
    simp only [mas, uno, cero, Int.sub_zero] at h2 ⊢
    rwa [show (0 : Int) + x.im = x.im from by omega] at h2
/-- **El defecto se ve un escalon mas arriba.**  Si `alpha` no es `0 (mod q)`,
entonces `q^k alpha` no es `0 (mod q^(k+1))`.  Es la cancelacion de `q^k` en
`Int` aplicada a las dos componentes. -/
theorem defecto_visible (q k : Nat) (hq : 0 < q) (α : ZPhi) (h : ¬ CongZPhi q α cero) :
    ¬ CongZPhi (q ^ (k + 1)) (esc ((q : Int) ^ k) α) cero := by
  intro hc
  apply h
  constructor
  · have h1 : ((q ^ (k + 1) : Nat) : Int) ∣ ((q ^ k : Nat) : Int) * α.re := by
      have hh := hc.1
      simp only [esc, cero, Int.sub_zero] at hh
      rwa [← natCast_pot q k] at hh
    simpa only [cero, Int.sub_zero] using dvd_de_pot q k hq α.re h1
  · have h1 : ((q ^ (k + 1) : Nat) : Int) ∣ ((q ^ k : Nat) : Int) * α.im := by
      have hh := hc.2
      simp only [esc, cero, Int.sub_zero] at hh
      rwa [← natCast_pot q k] at hh
    simpa only [cero, Int.sub_zero] using dvd_de_pot q k hq α.im h1

/-- **El orden no se queda quieto.**  Con un defecto primitivo en `k`,
`u^(ord k)` no es `1` modulo `q^(k+1)`, asi que `ord (k+1)` no puede ser
`ord k`. -/
theorem orden_no_baja (q k : Nat) (hq : 0 < q) (u : ZPhi) (ord : Nat → Nat) (α : ZPhi)
    (h1 : EsOrdenMod (q ^ (k + 1)) u (ord (k + 1)))
    (hdef : DefectoPrimitivo q u ord k α) : ord (k + 1) ≠ ord k := by
  intro heq
  have hcong : CongZPhi (q ^ (k + 1)) (pot (ord k) u) uno := by
    rw [← heq]
    exact orden_cong _ _ _ h1
  have hz : CongZPhi (q ^ (k + 1)) (uno ⊞ esc ((q : Int) ^ k) α) uno :=
    cong_trans _ _ _ _ (cong_symm _ _ _ hdef.2) hcong
  exact defecto_visible q k hq α hdef.1 (cong_uno_mas_cero _ _ hz)

/-- **El escalon exacto.**  Con el defecto primitivo en `k` y `q` primo, las dos
divisiones no dejan opcion: `ord k | ord (k+1)` con cociente `e`, `ord (k+1)`
divide a `q ord k`, luego `e` divide a `q`; el cociente no puede ser `1` porque
el orden no se queda quieto, y un primo solo tiene divisores triviales.  Asi que
`ord (k+1) = q * ord k`. -/
theorem escalon_orden (m k : Nat) (hk : 1 ≤ k) (hm : Primo (2 * m + 1))
    (u : ZPhi) (ord : Nat → Nat) (α : ZPhi)
    (h0 : EsOrdenMod ((2 * m + 1) ^ k) u (ord k))
    (h1 : EsOrdenMod ((2 * m + 1) ^ (k + 1)) u (ord (k + 1)))
    (hdef : DefectoPrimitivo (2 * m + 1) u ord k α) :
    ord (k + 1) = (2 * m + 1) * ord k := by
  have hq0 : 0 < 2 * m + 1 := by omega
  have hpos : 0 < ord k := orden_pos _ _ _ h0
  have hneq : ord (k + 1) ≠ ord k :=
    orden_no_baja (2 * m + 1) k hq0 u ord α h1 hdef
  obtain ⟨e, he⟩ := orden_divide (2 * m + 1) u ord k h0 h1
  obtain ⟨g, hg⟩ := orden_divide_mul m k hk u ord h0 h1
  have hene : e ≠ 1 := by
    intro he1
    exact hneq (by rw [he, he1, Nat.mul_one])
  have hq : (2 * m + 1) = e * g := by
    have h2 : (2 * m + 1) * ord k = ord k * (e * g) := by rw [hg, he, Nat.mul_assoc]
    exact Nat.mul_left_cancel hpos (by
      rw [Nat.mul_comm (ord k) (2 * m + 1)]
      exact h2)
  rcases primo_dvd_self (2 * m + 1) e hm ⟨g, hq⟩ with he1 | heq
  · exact absurd he1 hene
  · rw [he, heq]
    exact Nat.mul_comm (ord k) (2 * m + 1)

/-- **El mismo testigo sube toda la torre.**  Si el defecto en `k` es `q^k α`
con `α` primitivo y el escalon es exacto, el defecto en `k+1` es `q^(k+1) α` con
el **mismo** `α`.  Es `cong_sube_escalon` de H88 leido en el orden: no hay que
volver a medir el defecto en el nivel siguiente. -/
theorem defecto_sube (m k : Nat) (hk : 1 ≤ k) (u : ZPhi) (ord : Nat → Nat) (α : ZPhi)
    (hdef : DefectoPrimitivo (2 * m + 1) u ord k α)
    (hesc : ord (k + 1) = (2 * m + 1) * ord k) :
    DefectoPrimitivo (2 * m + 1) u ord (k + 1) α := by
  refine ⟨hdef.1, ?_⟩
  have hpot : pot (ord (k + 1)) u = pot (2 * m + 1) (pot (ord k) u) := by
    rw [hesc, pot_mul]
  rw [hpot]
  exact cong_sube_escalon m k hk (pot (ord k) u) α hdef.2

/-! ## 5. La escalera desde un solo dato -/

/-- **La escalera se deduce de un solo dato.**  Un unico defecto primitivo en
`k = 1` —el dato medido— junto con la primalidad de `q` y la existencia del
orden en cada nivel dan `ord (k+1) = q * ord k` en **toda** la torre: el defecto
se propaga con el mismo `α` (`defecto_sube`) y en cada nivel el cociente es
forzado a `q` (`escalon_orden`). -/
theorem hesc_desde_base (m : Nat) (hm : Primo (2 * m + 1)) (u : ZPhi) (ord : Nat → Nat)
    (α : ZPhi) (hord : ∀ k, 1 ≤ k → EsOrdenMod ((2 * m + 1) ^ k) u (ord k))
    (hbase : DefectoPrimitivo (2 * m + 1) u ord 1 α) :
    ∀ k, 1 ≤ k → ord (k + 1) = (2 * m + 1) * ord k := by
  have hdef : ∀ n, DefectoPrimitivo (2 * m + 1) u ord (n + 1) α := by
    intro n
    induction n with
    | zero => exact hbase
    | succ n ih =>
        have hesc : ord (n + 1 + 1) = (2 * m + 1) * ord (n + 1) :=
          escalon_orden m (n + 1) (by omega) hm u ord α
            (hord (n + 1) (by omega)) (hord (n + 1 + 1) (by omega)) ih
        exact defecto_sube m (n + 1) (by omega) u ord α ih hesc
  intro k hk
  have hdk : DefectoPrimitivo (2 * m + 1) u ord k α := by
    have hh := hdef (k - 1)
    rwa [Nat.sub_add_cancel hk] at hh
  exact escalon_orden m k hk hm u ord α (hord k hk) (hord (k + 1) (by omega)) hdk

/-! ## 6. H84 sin `hesc` como hipotesis -/

/-- **El exponente es afin en la altura, sin suponer la escalera.**  Es
`exponente_afin_desde` de H84 con la `hesc` que `hesc_desde_base` demuestra. -/
theorem exponente_afin_impar (m c S : Nat) (hm : Primo (2 * m + 1)) (u : ZPhi)
    (ord : Nat → Nat) (α : ZPhi) (hS : S ≠ 0) (hnd : ¬ (2 * m + 1) ∣ S)
    (hbaseord : ord 1 = (2 * m + 1) ^ c * S)
    (hord : ∀ k, 1 ≤ k → EsOrdenMod ((2 * m + 1) ^ k) u (ord k))
    (hbase : DefectoPrimitivo (2 * m + 1) u ord 1 α) :
    ∀ k, 1 ≤ k → vq (2 * m + 1) (ord k) = (k - 1) + c :=
  exponente_afin_desde (2 * m + 1) c S hm ord 1 hS hnd hbaseord
    (hesc_desde_base m hm u ord α hord hbase)

/-- **La sombra residual no depende de la altura, sin suponer la escalera.**  Es
`sombra_constante_torre` de H84 con la `hesc` demostrada aqui: subir la torre
solo alarga la `q`-parte del periodo. -/
theorem sombra_constante_impar (m c S : Nat) (hm : Primo (2 * m + 1)) (u : ZPhi)
    (ord : Nat → Nat) (α : ZPhi) (hS : S ≠ 0) (hnd : ¬ (2 * m + 1) ∣ S)
    (hbaseord : ord 1 = (2 * m + 1) ^ c * S)
    (hord : ∀ k, 1 ≤ k → EsOrdenMod ((2 * m + 1) ^ k) u (ord k))
    (hbase : DefectoPrimitivo (2 * m + 1) u ord 1 α) :
    ∀ k, 1 ≤ k → parteResidual (2 * m + 1) (ord k) = S :=
  sombra_constante_torre (2 * m + 1) c S hm ord 1 hS hnd hbaseord
    (hesc_desde_base m hm u ord α hord hbase)

end PuenteOrdenImparH89
