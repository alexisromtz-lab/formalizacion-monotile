import FormalizacionMonotile.Topologia.ComposicionSignoH113

/-!
  H123a: el tercer caso entre dos bloques, con **exponentes**.

  H113 cerro el caso en que cada bloque ya ve su signo final: `u v | c - 1` o
  `u v | c + 1` si y solo si los dos bloques ven el mismo `eps`.  Pero el signo
  que ve un bloque no es su escalar local: es su potencia `t = a / alpha`
  (`signo_componente`).  Este modulo separa las dos capas.

  ## 1. El nucleo aritmetico (`tercer_caso_dos_bloques`)

  El enunciado no menciona Fibonacci: para `u, v` coprimos, `3 <= u`,
  `3 <= v`, y `c` con

      u | c - su,      v | c - sv,      su, sv in {+1, -1},

  se tiene

      (u v no ve +-1)  <=>  su != sv.

  La direccion `=>` es `signo_uniforme_sube` generalizada a un `c` cualquiera
  (`uniforme_sube_gen`).  La direccion `<=` solo usa que `3 <= u`: si
  `u v | c - 1` entonces `u | c - 1` y `u | c - su`, luego `u | su - 1`; con
  `su = -1` quedaria `u | 2`, imposible porque `u >= 3`.  Lo mismo para
  `c + 1`.  Es decir: **un bloque de tamano al menos `3` fija el representante
  `+-1` de `c`**, y por eso el tercer caso es exactamente el desacuerdo.

  El umbral `3` no es cosmetico.  En `u = 2` los dos representantes coinciden
  (`1 = -1 mod 2`) y el bloque no fija nada: es la razon por la que `6` no es
  tercer caso aunque su bloque `3` vea `-1`.

  ## 2. La version con rangos (`tercer_caso_exponentes`)

  Con `EsRango u au`, `EsRango v av`, `EsRango (u v) a` y los signos locales
  `eu`, `ev` (`u | c_au - eu`, `v | c_av - ev`), `signo_bloque` da

      u | c_a - eu^(a/au),      v | c_a - ev^(a/av),

  y el nucleo aritmetico concluye

      (u v no ve +-1)  <=>  eu^(a/au) != ev^(a/av).

  El exponente puede **cambiar el signo**: en `15` los dos bloques ven `-1`
  localmente, pero `(-1)^5 = -1` y `(-1)^2 = +1`.  Sin el exponente, `15`
  pareceria uniforme; con el, es tercer caso (`quince_exponentes`).  Lo mismo
  en `21`, con exponentes `2` y `1` (`veintiuno_exponentes`).

  ## 3. Lo que falta para H123b

  La torre de `2` no cabe aqui: `c_8 = 5` no es `+-1`.  Ese bloque lo aporta
  H122 (`c_(2^k) = 2^(k-1) + 1`), y con el la regla queda cerrada:

  * `k <= 1`: el bloque `2` no distingue (`+-1` coinciden), manda la parte
    impar;
  * `k = 2`: el bloque `4` siempre ve `+1`;
  * `k >= 3`: el bloque `2^k` ve `+1` si `a / a(2^k)` es par, y no es `+-1` si
    es impar (entonces el tercer caso es automatico).

  La tabla completa esta sellada como oraculo en `EVIDENCIA_TERCER_CASO.json`
  (H125), con cero discrepancias hasta `10^4`.

  Axiomas: el modulo queda en `[propext, Quot.sound]`; no entra
  `Classical.choice` ni `grind`.
-/

set_option maxHeartbeats 1000000

namespace TercerCasoExponentesH123

open CierreCompuestoH100
open ComposicionSignoH113
open LeyTresSumandosAntiprismaH66
open PotenciasCincoH105
open PotenciasDosH106
open CassiniOrbitasH109
open ClasificacionExcepcionesH107
open PrimosConcretosH104

/-! ## 1. Uniformidad para un valor cualquiera -/

/-- **Un signo uniforme en dos bloques coprimos sube al producto**, sin
suponer que el valor sea un `F_(2a-1)`.  Misma prueba que
`signo_uniforme_sube` (paso por `natAbs`), con `c` libre. -/
theorem uniforme_sube_gen (u v : Nat) (c eps : Int) (hcop : Nat.Coprime u v)
    (hu : (u : Int) ∣ c - eps) (hv : (v : Int) ∣ c - eps) :
    ((u * v : Nat) : Int) ∣ c - eps := by
  have hNu : u ∣ (c - eps).natAbs := nat_dvd_natAbs hu
  have hNv : v ∣ (c - eps).natAbs := nat_dvd_natAbs hv
  have hprod : u * v ∣ (c - eps).natAbs := by
    obtain ⟨m, hm⟩ := hNu
    have hvm : v ∣ m := hcop.symm.dvd_of_dvd_mul_left (by rw [← hm]; exact hNv)
    obtain ⟨k, hk⟩ := hvm
    exact ⟨k, by rw [hm, hk, Nat.mul_assoc]⟩
  exact int_dvd_of_nat_dvd hprod

/-! ## 2. Un bloque de tamano `>= 3` no divide a `2` -/

/-- **`u >= 3` no divide a `2`.**  Se pasa a `natAbs` y se aplica
`Nat.le_of_dvd`. -/
theorem no_dvd_dos (u : Nat) (h3 : 3 ≤ u) (h : (u : Int) ∣ (2 : Int)) : False := by
  have hnat : u ∣ (2 : Int).natAbs := nat_dvd_natAbs h
  have h2 : (2 : Int).natAbs = 2 := rfl
  rw [h2] at hnat
  have hle : u ≤ 2 := Nat.le_of_dvd (by decide) hnat
  omega

/-- La variante con `-2`, que es la que aparece al restar `c - su` de
`c - 1` cuando `su = -1`. -/
theorem no_dvd_neg_dos (u : Nat) (h3 : 3 ≤ u) (h : (u : Int) ∣ (-2 : Int)) : False := by
  have h' : (u : Int) ∣ -(2 : Int) := by simpa using h
  exact no_dvd_dos u h3 (Int.dvd_neg.mp h')

/-- `e^t` sigue siendo `+-1` si `e` lo era. -/
theorem pot_signo (e : Int) (he : e = 1 ∨ e = -1) (t : Nat) :
    e ^ t = 1 ∨ e ^ t = -1 := by
  rcases he with rfl | rfl
  · exact Or.inl Int.one_pow
  · exact neguno_pot_signo t

/-! ## 3. El nucleo: el tercer caso es el desacuerdo de signos -/

/-- **Dos bloques coprimos de tamano `>= 3` no ven `+-1` exactamente cuando
sus signos difieren.**  No hay Fibonacci en el enunciado: solo las dos
congruencias y el umbral. -/
theorem tercer_caso_dos_bloques (u v : Nat) (c su sv : Int)
    (hcop : Nat.Coprime u v) (hu3 : 3 ≤ u) (hv3 : 3 ≤ v)
    (hu : (u : Int) ∣ c - su) (hv : (v : Int) ∣ c - sv)
    (hsu : su = 1 ∨ su = -1) (hsv : sv = 1 ∨ sv = -1) :
    (¬ ((u * v : Nat) : Int) ∣ c - 1 ∧ ¬ ((u * v : Nat) : Int) ∣ c + 1) ↔
      su ≠ sv := by
  have hdivu : (u : Int) ∣ ((u * v : Nat) : Int) := by
    refine ⟨(v : Int), ?_⟩
    simp [Int.natCast_mul]
  have hdivv : (v : Int) ∣ ((u * v : Nat) : Int) := by
    refine ⟨(u : Int), ?_⟩
    simp [Int.natCast_mul, Int.mul_comm]
  constructor
  · rintro ⟨h1, h2⟩ heq
    rcases hsu with h | h
    · have hsv1 : sv = 1 := by rw [← heq, h]
      have hprod := uniforme_sube_gen u v c 1 hcop
        (by simpa [h] using hu) (by simpa [hsv1] using hv)
      exact h1 (by simpa using hprod)
    · have hsv1 : sv = -1 := by rw [← heq, h]
      have hprod := uniforme_sube_gen u v c (-1) hcop
        (by simpa [h] using hu) (by simpa [hsv1] using hv)
      exact h2 (by simpa using hprod)
  · intro hne
    constructor
    · -- `u v | c - 1` obliga a `su = sv = 1`.
      intro hd
      have hu1 : (u : Int) ∣ c - 1 := Int.dvd_trans hdivu hd
      have hv1 : (v : Int) ∣ c - 1 := Int.dvd_trans hdivv hd
      have hsu1 : (u : Int) ∣ su - 1 := by
        have := Int.dvd_sub hu1 hu
        rwa [show c - 1 - (c - su) = su - 1 from by omega] at this
      have hsu_eq : su = 1 := by
        rcases hsu with h | h
        · exact h
        · exfalso
          apply no_dvd_neg_dos u hu3
          have h2 : su - 1 = (-2 : Int) := by rw [h]; omega
          rwa [h2] at hsu1
      have hsv1 : (v : Int) ∣ sv - 1 := by
        have := Int.dvd_sub hv1 hv
        rwa [show c - 1 - (c - sv) = sv - 1 from by omega] at this
      have hsv_eq : sv = 1 := by
        rcases hsv with h | h
        · exact h
        · exfalso
          apply no_dvd_neg_dos v hv3
          have h2 : sv - 1 = (-2 : Int) := by rw [h]; omega
          rwa [h2] at hsv1
      exact hne (hsu_eq.trans hsv_eq.symm)
    · -- `u v | c + 1` obliga a `su = sv = -1`.
      intro hd
      have hu1 : (u : Int) ∣ c + 1 := Int.dvd_trans hdivu hd
      have hv1 : (v : Int) ∣ c + 1 := Int.dvd_trans hdivv hd
      have hsu1 : (u : Int) ∣ su + 1 := by
        have := Int.dvd_sub hu1 hu
        rwa [show c + 1 - (c - su) = su + 1 from by omega] at this
      have hsu_eq : su = -1 := by
        rcases hsu with h | h
        · exfalso
          have h2 : su + 1 = (2 : Int) := by rw [h]; omega
          have h3 := hsu1
          rw [h2] at h3
          exact no_dvd_dos u hu3 h3
        · exact h
      have hsv1 : (v : Int) ∣ sv + 1 := by
        have := Int.dvd_sub hv1 hv
        rwa [show c + 1 - (c - sv) = sv + 1 from by omega] at this
      have hsv_eq : sv = -1 := by
        rcases hsv with h | h
        · exfalso
          have h2 : sv + 1 = (2 : Int) := by rw [h]; omega
          have h3 := hsv1
          rw [h2] at h3
          exact no_dvd_dos v hv3 h3
        · exact h
      exact hne (hsu_eq.trans hsv_eq.symm)

/-! ## 4. La version con rangos y exponentes -/

/-- **El tercer caso entre dos bloques coprimos es el desacuerdo de los
signos elevados a los exponentes de rango.**  `signo_bloque` lleva cada signo
local a su potencia `a / alpha`, y `tercer_caso_dos_bloques` compara. -/
theorem tercer_caso_exponentes (u v a au av : Nat) (eu ev : Int)
    (hcop : Nat.Coprime u v) (hu : EsRango u au) (hv : EsRango v av)
    (hm : EsRango (u * v) a) (hu3 : 3 ≤ u) (hv3 : 3 ≤ v)
    (hau : 1 ≤ au) (hav : 1 ≤ av) (ha : 1 ≤ a)
    (heu : (u : Int) ∣ fib (2 * au - 1) - eu)
    (hev : (v : Int) ∣ fib (2 * av - 1) - ev)
    (hsu : eu = 1 ∨ eu = -1) (hsv : ev = 1 ∨ ev = -1) :
    (¬ ((u * v : Nat) : Int) ∣ fib (2 * a - 1) - 1 ∧
        ¬ ((u * v : Nat) : Int) ∣ fib (2 * a - 1) + 1) ↔
      eu ^ (a / au) ≠ ev ^ (a / av) := by
  have hbu : (u : Int) ∣ fib (2 * a - 1) - eu ^ (a / au) :=
    signo_bloque u (u * v) au a eu hu hm (Nat.dvd_mul_right u v) hau ha heu
  have hbv : (v : Int) ∣ fib (2 * a - 1) - ev ^ (a / av) :=
    signo_bloque v (u * v) av a ev hv hm (Nat.dvd_mul_left v u) hav ha hev
  exact tercer_caso_dos_bloques u v (fib (2 * a - 1))
    (eu ^ (a / au)) (ev ^ (a / av)) hcop hu3 hv3 hbu hbv
    (pot_signo eu hsu _) (pot_signo ev hsv _)

/-! ## 5. Testigos: el exponente cambia el signo -/

/-- `15`: los dos bloques ven `-1` localmente, pero `(-1)^5 = -1` y
`(-1)^2 = +1`; por tanto `15` no ve `+-1`.  Sin el exponente el enunciado
seria falso. -/
theorem quince_exponentes :
    ¬ (15 : Int) ∣ fib (2 * 10 - 1) - 1 ∧
      ¬ (15 : Int) ∣ fib (2 * 10 - 1) + 1 := by
  have h := tercer_caso_exponentes 3 5 10 2 5 (-1) (-1)
    (coprimo_de_distintos 3 5 primo_tres primo_cinco (by decide))
    CassiniOrbitasH109.rango_tres (esRango_cinco_exacto 1 (by decide))
    esRango_quince (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simpa using (by decide : (3 : Int) ∣ fib (2 * 2 - 1) + 1))
    (by simpa using (by decide : (5 : Int) ∣ fib (2 * 5 - 1) + 1))
    (Or.inr rfl) (Or.inr rfl)
  have hp : (-1 : Int) ^ (10 / 2) ≠ (-1 : Int) ^ (10 / 5) := by decide
  simpa using h.mpr hp

/-- `21`: `(-1)^2 = +1` en el bloque `3`, `(-1)^1 = -1` en el `7`; tercer
caso. -/
theorem veintiuno_exponentes :
    ¬ (21 : Int) ∣ fib (2 * 4 - 1) - 1 ∧
      ¬ (21 : Int) ∣ fib (2 * 4 - 1) + 1 := by
  have h := tercer_caso_exponentes 3 7 4 2 4 (-1) (-1)
    (coprimo_de_distintos 3 7 primo_tres primo_siete (by decide))
    CassiniOrbitasH109.rango_tres esRango_siete esRango_veintiuno
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simpa using (by decide : (3 : Int) ∣ fib (2 * 2 - 1) + 1))
    (by simpa using (by decide : (7 : Int) ∣ fib (2 * 4 - 1) + 1))
    (Or.inr rfl) (Or.inr rfl)
  have hp : (-1 : Int) ^ (4 / 2) ≠ (-1 : Int) ^ (4 / 4) := by decide
  simpa using h.mpr hp

/-- `15` y `21` son tercer caso por una razon que el enunciado sin exponentes
no ve.  El cierre empaqueta el nucleo y los dos testigos. -/
theorem cierre_h123a :
    (∀ u v : Nat, (c su sv : Int) → Nat.Coprime u v → 3 ≤ u → 3 ≤ v →
      (u : Int) ∣ c - su → (v : Int) ∣ c - sv →
      (su = 1 ∨ su = -1) → (sv = 1 ∨ sv = -1) →
      ((¬ ((u * v : Nat) : Int) ∣ c - 1 ∧ ¬ ((u * v : Nat) : Int) ∣ c + 1) ↔
        su ≠ sv)) ∧
    (∀ u v a au av : Nat, (eu ev : Int) → Nat.Coprime u v →
      EsRango u au → EsRango v av → EsRango (u * v) a → 3 ≤ u → 3 ≤ v →
      1 ≤ au → 1 ≤ av → 1 ≤ a →
      (u : Int) ∣ fib (2 * au - 1) - eu →
      (v : Int) ∣ fib (2 * av - 1) - ev →
      (eu = 1 ∨ eu = -1) → (ev = 1 ∨ ev = -1) →
      ((¬ ((u * v : Nat) : Int) ∣ fib (2 * a - 1) - 1 ∧
          ¬ ((u * v : Nat) : Int) ∣ fib (2 * a - 1) + 1) ↔
        eu ^ (a / au) ≠ ev ^ (a / av))) ∧
    (¬ (15 : Int) ∣ fib (2 * 10 - 1) - 1 ∧
      ¬ (15 : Int) ∣ fib (2 * 10 - 1) + 1) ∧
    (¬ (21 : Int) ∣ fib (2 * 4 - 1) - 1 ∧
      ¬ (21 : Int) ∣ fib (2 * 4 - 1) + 1) :=
  ⟨fun u v c su sv => tercer_caso_dos_bloques u v c su sv,
   fun u v a au av eu ev => tercer_caso_exponentes u v a au av eu ev,
   quince_exponentes, veintiuno_exponentes⟩

end TercerCasoExponentesH123
