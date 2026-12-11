import FormalizacionMonotile.Topologia.PotenciasDosH106
import FormalizacionMonotile.Topologia.PotenciasCincoH105
import FormalizacionMonotile.Topologia.FactorizacionGeneralH102

/-!
  H107: la direccion `=>` de la clasificacion.

  H104--H106 dejaron certificadas las tres familias que no bajan
  (`5^k`, `2 * 5^k`, `6 * 5^k`) y las dos torres excepcionales dentro de una
  familia coprima.  Lo que faltaba era el **pegado**: para un `m` arbitrario,
  escribir `m = 2^e * (5^f * s)` con `s` coprimo con `10` y decidir si el
  rango de `m` cabe en `m`.

  ## Lo que no se hace

  No se define un `alfaGen` ni se extrae la factorizacion con una funcion de
  eleccion.  El proyecto ya tiene el motor (`partirP` de H102, que devuelve
  exponente y resto por recursion estructural) y el principio de composicion
  (`esRangoMul` de H100).  La pieza nueva es la **unicidad** del segundo
  argumento de `EsRango`: con ella, cualquier descomposicion calculada a mano
  fija el rango de `m` sin ambiguedad.  Es el paso que el plan daba por hecho
  y que el arbol no tenia.

  ## La estrategia, en tres piezas

  * **Cota `2/3` fuera de `{2, 5}`.**  Para un primo `p >= 3`, `p != 5`,
    `dos_alfaTorre_le` (H103) da `3 alfa_(p^k) <= 2 p^k`, porque
    `3(p+1) <= 4p` es exactamente `p >= 3`.  Por induccion fuerte en `m` (no
    sobre la lista de H102, para no duplicarla) se propaga a todo `m` con
    `2, 5` fuera: `3 alfa_m <= 2 m`.  Si ademas `3` esta fuera, la
    desigualdad es **estricta**, porque cada primo que entra es `>= 7` y
    `3(p+1) < 4p` deja holgura.
  * **Las tres familias excepcionales, exactas.**  `5^b`, `2 * 5^b` y
    `6 * 5^b` se leen de H105 y de la unicidad: el rango es `5^b`, `3 * 5^b`
    y `6 * 5^b`.  La primera iguala, la segunda supera y la tercera iguala al
    modulo.
  * **El pegado por casos en `e`.**  `e = 0`: el `5^f` no estorba
    (`lcm(5^f, alfa_s) <= 5^f alfa_s < 5^f s`).  `e = 1`: el `3` de `2` es el
    unico que aprieta, y solo sobrevive `s = 3` (la familia `6 * 5^b`); si
    `3` no divide a `alfa_s` se usa la cota estricta, y si divide, el `lcm`
    se lo come el propio rango.  `e >= 2`: `alfa_(2^e) < 2^e` (H106) y el
    resto no estorba.

  ## Una correccion al plan

  Para `e >= 2` no sirve multiplicar la cota de la torre por la del resto:
  `3 alfa_4 = 9 > 4 = 2^2`.  Lo que se usa es la desigualdad **estricta**
  `alfa_(2^e) < 2^e` factor a factor, que deja pasar `e = 2` y todos los
  demas.

  ## Lo que se cierra

  * `esRango_uniq`: el rango de `m` es unico;
  * `alfa_dvd_de_dvd`: si `j | m`, el rango de `j` divide al de `m`;
  * `tres_alfa_le_dos` y `tres_alfa_menos_dos`: cotas `2/3`, debil y estricta;
  * `descomp_dos_cinco`: `m = 2^e * (5^f * s)` con `s` coprimo con `10`;
  * `alfa_excepcion_cinco/dos_cinco/seis_cinco`: los valores exactos;
  * `clasificacion_excepciones`: `alfa_m < m` si y solo si `m` no es de las
    tres familias.

  Sin `sorry`.  Los axiomas no son uniformes y conviene decirlo: la unicidad
  (`esRango_uniq`), la divisibilidad del rango (`alfa_dvd_de_dvd`), las dos
  cotas de la torre y la descomposicion `2^e (5^f s)` se quedan en
  `[propext, Quot.sound]`; todo lo que pasa por `existe_primo_dvd` (H78) o por
  `existe_familia`/`dos_le_alfa_de_todo_m` (H102) arrastra su
  `Classical.choice`, que ya estaba en el arbol antes de este modulo.  La
  clasificacion hereda ese `Classical.choice`; no introduce uno nuevo.
-/

set_option maxHeartbeats 1000000

namespace ClasificacionExcepcionesH107

open LeyTresSumandosAntiprismaH66
open AnatomiaColisionesH76
open LucasDescensoH78
open TorrePotenciasPrimoH99
open CotaAlphaIncondicionalH98
open CierreCompuestoH100
open CierreFinitoH101
open FactorizacionGeneralH102
open CotaMitadH103
open PrimosConcretosH104
open PotenciasCincoH105
open PotenciasDosH106

/-! ## 1. La unicidad del rango -/

/-- **El rango de `m` es unico.**  `EsRango m a` dice que los `n` con
`m | F_(2n)` son exactamente los multiplos de `a`; dos `a` con esa propiedad
se dividen mutuamente.  Es lo que permite fijar el rango de `m` desde una
descomposicion calculada a mano, sin definir una funcion de eleccion. -/
theorem esRango_uniq {m a b : Nat} (ha : EsRango m a) (hb : EsRango m b) : a = b := by
  refine Nat.dvd_antisymm ?_ ?_
  · exact (ha b).mp ((hb b).mpr (Nat.dvd_refl b))
  · exact (hb a).mp ((ha a).mpr (Nat.dvd_refl a))

/-- **El rango baja por divisibilidad.**  Si `j` divide a `m`, el rango de `j`
divide al de `m`: `m | F_(2n)` implica `j | F_(2n)`, asi que todo `n` que
anula el rango de `m` anula el de `j`. -/
theorem alfa_dvd_de_dvd {j m aj am : Nat} (hj : EsRango j aj) (hm : EsRango m am)
    (h : j ∣ m) : aj ∣ am := by
  have hjdiv : (j : Int) ∣ (m : Int) := by
    obtain ⟨c, hc⟩ := h
    exact ⟨(c : Int), by rw [hc]; simp⟩
  exact (hj am).mp (Int.dvd_trans hjdiv ((hm am).mpr (Nat.dvd_refl am)))

/-- Si `a` divide a `b`, el `lcm` es `b`: el `lcm` solo sube hasta el mayor. -/
theorem lcm_eq_derecha {a b : Nat} (h : a ∣ b) : Nat.lcm a b = b :=
  Nat.dvd_antisymm (Nat.lcm_dvd h (Nat.dvd_refl b)) (Nat.dvd_lcm_right a b)

/-! ## 2. La cota `2/3` en las torres -/

/-- Un primo no es `4`: `2` es un divisor propio. -/
theorem primo_no_cuatro (p : Nat) (hp : Primo p) : p ≠ 4 := by
  intro h
  have h2p : 2 ∣ p := by rw [h]; exact (by decide : 2 ∣ 4)
  have := hp.2.2 2 h2p
  omega

/-- Un primo no es `6`: `2` es un divisor propio. -/
theorem primo_no_seis (p : Nat) (hp : Primo p) : p ≠ 6 := by
  intro h
  have h2p : 2 ∣ p := by rw [h]; exact (by decide : 2 ∣ 6)
  have := hp.2.2 2 h2p
  omega

/-- **`3 alfa_(p^k) <= 2 p^k` para todo primo `p >= 3`, `p != 5`.**  Se apoya
en `dos_alfaTorre_le` (H103): `2 alfa <= (p+1) p^(k-1)`, y `3(p+1) <= 4p`
porque `p >= 3`. -/
theorem tres_alfaTorre_le_dos (p k : Nat) (hp : Primo p) (h2 : p ≠ 2) (h5 : p ≠ 5)
    (hk : 1 ≤ k) : 3 * alfaTorre p k ≤ 2 * p ^ k := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hbase := dos_alfaTorre_le p k hp h2 h5 hk
  have hes : p * p ^ (k - 1) = p ^ k := (pow_escalon p k hk).symm
  have hcoef : 3 * (p + 1) ≤ 4 * p := by omega
  have h1 : 3 * (2 * alfaTorre p k) ≤ 3 * ((p + 1) * p ^ (k - 1)) :=
    Nat.mul_le_mul_left 3 hbase
  have h2' : 3 * ((p + 1) * p ^ (k - 1)) ≤ (4 * p) * p ^ (k - 1) := by
    have := Nat.mul_le_mul_right (p ^ (k - 1)) hcoef
    calc 3 * ((p + 1) * p ^ (k - 1)) = (3 * (p + 1)) * p ^ (k - 1) := by
          rw [Nat.mul_assoc]
      _ ≤ (4 * p) * p ^ (k - 1) := this
  have h3 : (4 * p) * p ^ (k - 1) = 4 * p ^ k := by
    calc (4 * p) * p ^ (k - 1) = 4 * (p * p ^ (k - 1)) := Nat.mul_assoc 4 p _
      _ = 4 * p ^ k := by rw [hes]
  omega

/-- **La cota estricta `3 alfa_(p^k) < 2 p^k` para `p >= 7`.**  Ahora
`3(p+1) < 4p`, asi que la holgura es de al menos uno: es la forma que necesita
el caso `e = 1` de la clasificacion. -/
theorem tres_alfaTorre_menos_dos (p k : Nat) (hp : Primo p) (h7 : 7 ≤ p)
    (hk : 1 ≤ k) : 3 * alfaTorre p k < 2 * p ^ k := by
  have h2 : p ≠ 2 := by omega
  have h5 : p ≠ 5 := by omega
  have hbase := dos_alfaTorre_le p k hp h2 h5 hk
  have hes : p * p ^ (k - 1) = p ^ k := (pow_escalon p k hk).symm
  have hcoef : 3 * (p + 1) < 4 * p := by omega
  have hP : 0 < p ^ (k - 1) := Nat.pow_pos (by omega)
  have h1 : 3 * (2 * alfaTorre p k) ≤ 3 * ((p + 1) * p ^ (k - 1)) :=
    Nat.mul_le_mul_left 3 hbase
  have h2' : 3 * ((p + 1) * p ^ (k - 1)) < (4 * p) * p ^ (k - 1) := by
    have := Nat.mul_lt_mul_of_pos_right hcoef hP
    calc 3 * ((p + 1) * p ^ (k - 1)) = (3 * (p + 1)) * p ^ (k - 1) := by
          rw [Nat.mul_assoc]
      _ < (4 * p) * p ^ (k - 1) := this
  have h3 : (4 * p) * p ^ (k - 1) = 4 * p ^ k := by
    calc (4 * p) * p ^ (k - 1) = 4 * (p * p ^ (k - 1)) := Nat.mul_assoc 4 p _
      _ = 4 * p ^ k := by rw [hes]
  omega

/-! ## 3. La cota `2/3` en todo `m` coprimo con `10` -/

/-- **`3 alfa_m <= 2 m` para todo `m >= 3` con `2` y `5` fuera.**  Induccion
fuerte en `m`: se saca un primo `p` que divide (`existe_primo_dvd`), se parte
`m = p^k * s` con `partirP` (H102), y el rango es el `lcm` de los dos trozos
(`esRangoMul` + `esRango_uniq`).  La cota del trozo `p^k` es la torre; la de
`s` es la hipotesis inductiva. -/
theorem tres_alfa_le_dos (m : Nat) (hm : 3 ≤ m) (h2 : ¬ 2 ∣ m) (h5 : ¬ 5 ∣ m) :
    ∀ a, EsRango m a → 3 * a ≤ 2 * m := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro a ha
    obtain ⟨p, hp, hpd⟩ := existe_primo_dvd m (by omega)
    have hp1 : 1 < p := hp.1
    have hp2 : p ≠ 2 := fun he => h2 (he ▸ hpd)
    have hp5 : p ≠ 5 := fun he => h5 (he ▸ hpd)
    obtain ⟨k, s, hks⟩ : ∃ k s, partirP p m m = (k, s) := ⟨_, _, rfl⟩
    have hspec := partirP_spec p hp1 m m k s (by omega) (Nat.le_refl m) hks
    have hk1 : 1 ≤ k :=
      partirP_exp_pos p k s m m hp1 (by omega) (Nat.le_refl m) hks hpd
    have hslt : s < m :=
      partirP_resto_lt p k s m m hp1 (by omega) (Nat.le_refl m) hks hk1
    have hsp : ¬ p ∣ s := hspec.2
    have h2s : ¬ 2 ∣ s := by
      intro hh
      apply h2
      rw [← hspec.1]
      obtain ⟨c, hc⟩ := hh
      exact ⟨p ^ k * c, by rw [hc]; ac_rfl⟩
    have h5s : ¬ 5 ∣ s := by
      intro hh
      apply h5
      rw [← hspec.1]
      obtain ⟨c, hc⟩ := hh
      exact ⟨p ^ k * c, by rw [hc]; ac_rfl⟩
    have hAreg : EsRango (p ^ k) (alfaTorre p k) := esRangoTorre p hp k hk1
    by_cases hs1 : s = 1
    · subst hs1
      have hmk : m = p ^ k := by rw [← hspec.1, Nat.mul_one]
      subst hmk
      have heq := esRango_uniq ha hAreg
      rw [heq]
      exact tres_alfaTorre_le_dos p k hp hp2 hp5 hk1
    · have hs3 : 3 ≤ s := by
        have hs0 : 0 < s := partirP_resto_pos p k s m m hp1 (by omega) (Nat.le_refl m) hks
        have hsne2 : s ≠ 2 := fun he => h2s (he ▸ (by decide : 2 ∣ 2))
        omega
      obtain ⟨aS, hsr, haS2⟩ := dos_le_alfa_de_todo_m s (by omega)
      have hcop : Nat.Coprime (p ^ k) s := coprimo_pot_resto p s k hp hk1 hsp
      have hmul : EsRango (p ^ k * s) (Nat.lcm (alfaTorre p k) aS) :=
        esRangoMul (p ^ k) s (alfaTorre p k) aS hcop hAreg hsr
      have hmk : p ^ k * s = m := hspec.1
      have heq : a = Nat.lcm (alfaTorre p k) aS := by
        rw [← hmk] at ha
        exact esRango_uniq ha hmul
      rw [heq]
      have hIH : 3 * aS ≤ 2 * s := ih s hslt hs3 h2s h5s aS hsr
      have hA0 : 0 < alfaTorre p k := alfaTorre_pos p hp k hk1
      have hB0 : 0 < aS := by omega
      have hBle : aS ≤ s := by omega
      have hlcm : Nat.lcm (alfaTorre p k) aS ≤ alfaTorre p k * aS :=
        lcm_le_mul (alfaTorre p k) aS hA0 hB0
      calc 3 * Nat.lcm (alfaTorre p k) aS
          ≤ 3 * (alfaTorre p k * aS) := Nat.mul_le_mul_left 3 hlcm
        _ = (3 * alfaTorre p k) * aS := by rw [Nat.mul_assoc]
        _ ≤ (2 * p ^ k) * aS :=
            Nat.mul_le_mul_right aS (tres_alfaTorre_le_dos p k hp hp2 hp5 hk1)
        _ ≤ (2 * p ^ k) * s := Nat.mul_le_mul_left _ hBle
        _ = 2 * (p ^ k * s) := by rw [Nat.mul_assoc]
        _ = 2 * m := by rw [hmk]

/-- **La cota estricta `3 alfa_m < 2 m`.**  Con `2`, `3` y `5` fuera de `m`,
todo primo que entra es `>= 7`, y la torre deja holgura
(`tres_alfaTorre_menos_dos`).  Misma induccion fuerte que la cota debil, pero
la estricta de la cabeza se propaga al `lcm`. -/
theorem tres_alfa_menos_dos (m : Nat) (hm : 5 ≤ m) (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m)
    (h5 : ¬ 5 ∣ m) : ∀ a, EsRango m a → 3 * a < 2 * m := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro a ha
    obtain ⟨p, hp, hpd⟩ := existe_primo_dvd m (by omega)
    have hp1 : 1 < p := hp.1
    have hp7 : 7 ≤ p := by
      have hne2 : p ≠ 2 := fun he => h2 (he ▸ hpd)
      have hne3 : p ≠ 3 := fun he => h3 (he ▸ hpd)
      have hne5 : p ≠ 5 := fun he => h5 (he ▸ hpd)
      have hne4 : p ≠ 4 := primo_no_cuatro p hp
      have hne6 : p ≠ 6 := primo_no_seis p hp
      have hp2 : 2 ≤ p := hp.1
      omega
    obtain ⟨k, s, hks⟩ : ∃ k s, partirP p m m = (k, s) := ⟨_, _, rfl⟩
    have hspec := partirP_spec p hp1 m m k s (by omega) (Nat.le_refl m) hks
    have hk1 : 1 ≤ k :=
      partirP_exp_pos p k s m m hp1 (by omega) (Nat.le_refl m) hks hpd
    have hslt : s < m :=
      partirP_resto_lt p k s m m hp1 (by omega) (Nat.le_refl m) hks hk1
    have hsp : ¬ p ∣ s := hspec.2
    have h2s : ¬ 2 ∣ s := by
      intro hh
      apply h2
      rw [← hspec.1]
      obtain ⟨c, hc⟩ := hh
      exact ⟨p ^ k * c, by rw [hc]; ac_rfl⟩
    have h3s : ¬ 3 ∣ s := by
      intro hh
      apply h3
      rw [← hspec.1]
      obtain ⟨c, hc⟩ := hh
      exact ⟨p ^ k * c, by rw [hc]; ac_rfl⟩
    have h5s : ¬ 5 ∣ s := by
      intro hh
      apply h5
      rw [← hspec.1]
      obtain ⟨c, hc⟩ := hh
      exact ⟨p ^ k * c, by rw [hc]; ac_rfl⟩
    have hAreg : EsRango (p ^ k) (alfaTorre p k) := esRangoTorre p hp k hk1
    by_cases hs1 : s = 1
    · subst hs1
      have hmk : m = p ^ k := by rw [← hspec.1, Nat.mul_one]
      subst hmk
      have heq := esRango_uniq ha hAreg
      rw [heq]
      exact tres_alfaTorre_menos_dos p k hp hp7 hk1
    · have hs5 : 5 ≤ s := by
        have hs0 : 0 < s := partirP_resto_pos p k s m m hp1 (by omega) (Nat.le_refl m) hks
        have hsne2 : s ≠ 2 := fun he => h2s (he ▸ (by decide : 2 ∣ 2))
        have hsne4 : s ≠ 4 := fun he => h2s (he ▸ (by decide : 2 ∣ 4))
        omega
      obtain ⟨aS, hsr, haS2⟩ := dos_le_alfa_de_todo_m s (by omega)
      have hcop : Nat.Coprime (p ^ k) s := coprimo_pot_resto p s k hp hk1 hsp
      have hmul : EsRango (p ^ k * s) (Nat.lcm (alfaTorre p k) aS) :=
        esRangoMul (p ^ k) s (alfaTorre p k) aS hcop hAreg hsr
      have hmk : p ^ k * s = m := hspec.1
      have heq : a = Nat.lcm (alfaTorre p k) aS := by
        rw [← hmk] at ha
        exact esRango_uniq ha hmul
      rw [heq]
      have hIH : 3 * aS < 2 * s := ih s hslt hs5 h2s h3s h5s aS hsr
      have hA0 : 0 < alfaTorre p k := alfaTorre_pos p hp k hk1
      have hB0 : 0 < aS := by omega
      have hBle : aS ≤ s := by
        have hw := tres_alfa_le_dos s (by omega) h2s h5s aS hsr
        omega
      have hlcm : Nat.lcm (alfaTorre p k) aS ≤ alfaTorre p k * aS :=
        lcm_le_mul (alfaTorre p k) aS hA0 hB0
      have hkey : 3 * Nat.lcm (alfaTorre p k) aS < 2 * (p ^ k * s) := by
        have hstrict : 3 * alfaTorre p k < 2 * p ^ k :=
          tres_alfaTorre_menos_dos p k hp hp7 hk1
        calc 3 * Nat.lcm (alfaTorre p k) aS
            ≤ 3 * (alfaTorre p k * aS) := Nat.mul_le_mul_left 3 hlcm
          _ = (3 * alfaTorre p k) * aS := by rw [Nat.mul_assoc]
          _ < (2 * p ^ k) * aS := Nat.mul_lt_mul_of_pos_right hstrict hB0
          _ ≤ (2 * p ^ k) * s := Nat.mul_le_mul_left _ hBle
          _ = 2 * (p ^ k * s) := by rw [Nat.mul_assoc]
      omega

/-! ## 4. El rango de la parte `2^k` y de la parte `5^k` -/

/-- Rango de `2^a` con el exponente cero incluido: en `0` vale `1` (es
`EsRango 1 1`), y fuera de `0` es la torre de H106. -/
def alfaPot2 : Nat → Nat
  | 0 => 1
  | a + 1 => alfaTorre 2 (a + 1)

/-- Rango de `5^b` con el exponente cero incluido. -/
def alfaPot5 : Nat → Nat
  | 0 => 1
  | b + 1 => alfaTorre 5 (b + 1)

theorem alfaPot2_pos : ∀ a, 0 < alfaPot2 a
  | 0 => by simp [alfaPot2]
  | a + 1 => alfaTorre_pos 2 primo_dos (a + 1) (by omega)

theorem alfaPot5_pos : ∀ b, 0 < alfaPot5 b
  | 0 => by simp [alfaPot5]
  | b + 1 => alfaTorre_pos 5 primo_cinco (b + 1) (by omega)

/-- `2^a` tiene rango `alfaPot2 a` en **todo** nivel, incluido `a = 0`. -/
theorem esRango_pot2 : ∀ a, EsRango (2 ^ a) (alfaPot2 a)
  | 0 => by simpa [alfaPot2] using esRango_uno
  | a + 1 => by
      simpa [alfaPot2] using PotenciasDosH106.esRango_dos (a + 1) (by omega)

/-- `5^b` tiene rango `alfaPot5 b` en todo nivel. -/
theorem esRango_pot5 : ∀ b, EsRango (5 ^ b) (alfaPot5 b)
  | 0 => by simpa [alfaPot5] using esRango_uno
  | b + 1 => by simpa [alfaPot5] using esRangoTorre 5 primo_cinco (b + 1) (by omega)

/-- `alfaPot5 b = 5^b`: la familia `5` no baja en ningun nivel. -/
theorem alfaPot5_eq : ∀ b, alfaPot5 b = 5 ^ b
  | 0 => by simp [alfaPot5]
  | b + 1 => by
      have h : alfaTorre 5 (b + 1) = 5 ^ (b + 1) := alfaTorre_cinco (b + 1) (by omega)
      simpa [alfaPot5] using h

/-- `alfaPot2 a` es la torre de `2` en cuanto `a >= 1`. -/
theorem alfaPot2_eq (a : Nat) (ha : 1 ≤ a) : alfaPot2 a = alfaTorre 2 a := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  rfl

/-- `alfa_(2^a) < 2^a` para `a >= 2`: es `alfaTorre_dos_menor` (H106). -/
theorem alfaPot2_menor (a : Nat) (ha : 2 ≤ a) : alfaPot2 a < 2 ^ a := by
  rw [alfaPot2_eq a (by omega)]
  exact alfaTorre_dos_menor a ha

/-! ## 5. La descomposicion `m = 2^e (5^f s)` -/

/-- **Toda `m >= 1` se parte en `2^e * (5^f * s)` con `s` coprimo con `10`.**
Dos llamadas a `partirP` (H102), que es recursion estructural, no eleccion: no
aparece `Classical.choice`. -/
theorem descomp_dos_cinco (m : Nat) (hm : 1 ≤ m) :
    ∃ e f s, m = 2 ^ e * (5 ^ f * s) ∧ ¬ 2 ∣ s ∧ ¬ 5 ∣ s := by
  obtain ⟨e, r, har⟩ : ∃ e r, partirP 2 m m = (e, r) := ⟨_, _, rfl⟩
  have hspec := partirP_spec 2 (by decide) m m e r hm (Nat.le_refl m) har
  have hr0 : 0 < r := by
    by_cases h0 : r = 0
    · rw [h0, Nat.mul_zero] at hspec
      omega
    · omega
  obtain ⟨f, s, hfs⟩ : ∃ f s, partirP 5 r r = (f, s) := ⟨_, _, rfl⟩
  have hspec5 := partirP_spec 5 (by decide) r r f s hr0 (Nat.le_refl r) hfs
  have h2s : ¬ 2 ∣ s := by
    intro hh
    apply hspec.2
    rw [← hspec5.1]
    obtain ⟨c, hc⟩ := hh
    exact ⟨5 ^ f * c, by rw [hc]; ac_rfl⟩
  refine ⟨e, f, s, ?_, h2s, hspec5.2⟩
  rw [← hspec.1, ← hspec5.1]

/-- **La potencia de `p` y lo que no es divisible por `p` son coprimos**, en
todo exponente.  En `0` la potencia es `1`; fuera de `0` es
`coprimo_pot_resto` (H102). -/
theorem coprime_pot_de_not_dvd (p k n : Nat) (hp : Primo p) (h : ¬ p ∣ n) :
    Nat.Coprime (p ^ k) n := by
  cases k with
  | zero => simpa using Nat.coprime_one_left n
  | succ k => exact coprimo_pot_resto p n (k + 1) hp (by omega) h

/-- **El rango estricto de la parte coprima con `10`.**  Para `m >= 3` con `2`
y `5` fuera, existe `a` con `EsRango m a` y `a < m`: sale de `cotaFamilia`
(H101) aplicada a la familia de `existe_familia` (H102). -/
theorem existe_alfa_menor (m : Nat) (hm : 3 ≤ m) (h2 : ¬ 2 ∣ m) (h5 : ¬ 5 ∣ m) :
    ∃ a, EsRango m a ∧ a < m := by
  obtain ⟨l, ⟨hmod, hpair, hpos, hrec⟩, hstr⟩ := existe_familia m (by omega)
  refine ⟨alfaFamilia l, ?_, ?_⟩
  · have : EsRango (moduloFamilia l) (alfaFamilia l) :=
      esRangoFamilia l (fun x hx => ⟨(hpos x hx).1, (hpos x hx).2.1⟩) hpair hrec
    rwa [hmod] at this
  · have hlt : alfaFamilia l < moduloFamilia l := by
      cases l with
      | nil => simp [moduloFamilia] at hmod; omega
      | cons x t =>
        exact cotaFamilia (x :: t) (fun y hy => (hpos y hy).2.1)
          (fun y hy => Nat.le_of_lt (hstr h2 h5 y hy))
          ⟨x, by simp, hstr h2 h5 x (by simp)⟩
    rw [← hmod]
    exact hlt

/-! ## 6. El caso `e = 0`: el `5^f` no estorba -/

/-- **`alfa_(5^f s) < 5^f s` para `s >= 3` coprimo con `10`.**  El rango de la
parte `5` es el propio `5^f`, que se queda por debajo de `5^f s` en cuanto
`alfa_s < s`. -/
theorem alfa_menor_cinco (f s a0 : Nat) (hs : 3 ≤ s) (h2s : ¬ 2 ∣ s)
    (h5s : ¬ 5 ∣ s) (h : EsRango (5 ^ f * s) a0) : a0 < 5 ^ f * s := by
  obtain ⟨aS, hsr, haS2⟩ := dos_le_alfa_de_todo_m s (by omega)
  have hcop : Nat.Coprime (5 ^ f) s := coprime_pot_de_not_dvd 5 f s primo_cinco h5s
  have hmul : EsRango (5 ^ f * s) (Nat.lcm (alfaPot5 f) aS) :=
    esRangoMul (5 ^ f) s (alfaPot5 f) aS hcop (esRango_pot5 f) hsr
  have heq : a0 = Nat.lcm (alfaPot5 f) aS := esRango_uniq h hmul
  rw [heq]
  have hBlt : aS < s := by
    obtain ⟨b, hb, hblt⟩ := existe_alfa_menor s hs h2s h5s
    rw [esRango_uniq hsr hb]
    exact hblt
  have hA0 : 0 < alfaPot5 f := alfaPot5_pos f
  have hB0 : 0 < aS := by omega
  have hpos : 0 < 5 ^ f := Nat.pow_pos (by decide)
  calc Nat.lcm (alfaPot5 f) aS
      ≤ alfaPot5 f * aS := lcm_le_mul _ _ hA0 hB0
    _ = 5 ^ f * aS := by rw [alfaPot5_eq f]
    _ < 5 ^ f * s := Nat.mul_lt_mul_of_pos_left hBlt hpos

/-! ## 7. El caso `e = 1`: el `3` de `2` -/

/-- Si `3` no divide al rango de `s`, el `3` de `2` no se funde:
`3 alfa_s < 2s` para `s >= 5` coprimo con `10` y con `3` fuera del rango. -/
theorem tres_alfa_estricto (s aS : Nat) (hs : 5 ≤ s) (h2s : ¬ 2 ∣ s)
    (h3a : ¬ 3 ∣ aS) (h5s : ¬ 5 ∣ s) (hsr : EsRango s aS) : 3 * aS < 2 * s := by
  by_cases h3s : 3 ∣ s
  · obtain ⟨k, t, hkt⟩ : ∃ k t, partirP 3 s s = (k, t) := ⟨_, _, rfl⟩
    have hspec := partirP_spec 3 (by decide) s s k t (by omega) (Nat.le_refl s) hkt
    have hk1 : 1 ≤ k :=
      partirP_exp_pos 3 k t s s (by decide) (by omega) (Nat.le_refl s) hkt h3s
    have htlt : t < s :=
      partirP_resto_lt 3 k t s s (by decide) (by omega) (Nat.le_refl s) hkt hk1
    have h3t : ¬ 3 ∣ t := hspec.2
    have hk1' : k = 1 := by
      by_cases hk : k = 1
      · exact hk
      · exfalso
        apply h3a
        have h96 : EsRango 9 6 := by
          have h := esRango_tres_pot 2 (by omega)
          simpa [alfaTorre_tres_cuadrado] using h
        have h9k : 9 ∣ 3 ^ k := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
          rw [show j + 2 = 2 + j from by omega, Nat.pow_add]
          exact ⟨3 ^ j, by rw [Nat.mul_comm]⟩
        have h9s : 9 ∣ s := by
          rw [← hspec.1]
          obtain ⟨c, hc⟩ := h9k
          exact ⟨c * t, by rw [hc]; ac_rfl⟩
        exact Nat.dvd_trans (by decide : 3 ∣ 6) (alfa_dvd_de_dvd h96 hsr h9s)
    obtain rfl : k = 1 := hk1'
    have hs3 : s = 3 * t := by rw [← hspec.1, Nat.pow_one]
    subst hs3
    have h2t : ¬ 2 ∣ t := by
      intro hh
      apply h2s
      obtain ⟨c, hc⟩ := hh
      exact ⟨3 * c, by rw [hc]; ac_rfl⟩
    have h5t : ¬ 5 ∣ t := by
      intro hh
      apply h5s
      obtain ⟨c, hc⟩ := hh
      exact ⟨3 * c, by rw [hc]; ac_rfl⟩
    have ht3 : 3 ≤ t := by
      have hne1 : t ≠ 1 := by
        intro he
        rw [he, Nat.mul_one] at hs
        omega
      have hne2 : t ≠ 2 := fun he => h2t (he ▸ (by decide : 2 ∣ 2))
      have ht0 : 0 < t := partirP_resto_pos 3 1 t (3 * t) (3 * t) (by decide)
        (by omega) (Nat.le_refl (3 * t)) hkt
      omega
    obtain ⟨aT, hTr, haT2⟩ := dos_le_alfa_de_todo_m t (by omega)
    have hATlt : aT < t := by
      obtain ⟨b, hb, hblt⟩ := existe_alfa_menor t ht3 h2t h5t
      rw [esRango_uniq hTr hb]
      exact hblt
    have hcop : Nat.Coprime 3 t := by
      have h := coprime_pot_de_not_dvd 3 1 t primo_tres (by simpa using h3t)
      simpa using h
    have hA3 : alfaTorre 3 1 = 2 := by rw [alfaTorre_uno, rango_tres]
    have hmul : EsRango (3 * t) (Nat.lcm 2 aT) := by
      have h := esRangoMul (3 ^ 1) t (alfaTorre 3 1) aT hcop
        (esRangoTorre 3 primo_tres 1 (by omega)) hTr
      rw [Nat.pow_one, hA3] at h
      exact h
    have heq : aS = Nat.lcm 2 aT := esRango_uniq hsr hmul
    rw [heq]
    have hl : Nat.lcm 2 aT ≤ 2 * aT := lcm_le_mul 2 aT (by decide) (by omega)
    have h6 : 6 * aT < 6 * t := Nat.mul_lt_mul_of_pos_left hATlt (by decide)
    have hal : 3 * (2 * aT) = 6 * aT := by omega
    have hm6 : 2 * (3 * t) = 6 * t := by omega
    have hchain : 3 * Nat.lcm 2 aT ≤ 3 * (2 * aT) := Nat.mul_le_mul_left 3 hl
    omega
  · exact tres_alfa_menos_dos s (by omega) h2s h3s h5s aS hsr

/-- **`alfa_(2 * (5^f s)) < 2 * (5^f s)` para `s >= 5` coprimo con `10`.**  El
unico punto delicado es el `3` de `2`: si `3` divide al rango de `s`, el `lcm`
lo absorbe; si no, `3 alfa_s < 2s` (`tres_alfa_estricto`) da la holgura. -/
theorem alfa_menor_dos_cinco (f s a0 : Nat) (hs : 5 ≤ s) (h2s : ¬ 2 ∣ s)
    (h5s : ¬ 5 ∣ s) (h : EsRango (2 * (5 ^ f * s)) a0) :
    a0 < 2 * (5 ^ f * s) := by
  obtain ⟨aS, hsr, haS2⟩ := dos_le_alfa_de_todo_m s (by omega)
  have hcop5 : Nat.Coprime (5 ^ f) s := coprime_pot_de_not_dvd 5 f s primo_cinco h5s
  have hsR : EsRango (5 ^ f * s) (Nat.lcm (alfaPot5 f) aS) :=
    esRangoMul (5 ^ f) s (alfaPot5 f) aS hcop5 (esRango_pot5 f) hsr
  have h25 : Nat.Coprime 2 (5 ^ f) := by
    have h := (coprimo_de_distintos 2 5 primo_dos primo_cinco (by decide)).pow 1 f
    simpa using h
  have h2s' : Nat.Coprime 2 s := by
    have h := coprime_pot_de_not_dvd 2 1 s primo_dos (by simpa using h2s)
    simpa using h
  have hcop2 : Nat.Coprime 2 (5 ^ f * s) := h25.mul_right h2s'
  have h2r : EsRango 2 3 := PotenciasCincoH105.esRango_dos
  have hmul : EsRango (2 * (5 ^ f * s)) (Nat.lcm 3 (Nat.lcm (alfaPot5 f) aS)) :=
    esRangoMul 2 (5 ^ f * s) 3 (Nat.lcm (alfaPot5 f) aS) hcop2 h2r hsR
  have heq : a0 = Nat.lcm 3 (Nat.lcm (alfaPot5 f) aS) := esRango_uniq h hmul
  rw [heq]
  have hA0 : 0 < alfaPot5 f := alfaPot5_pos f
  have hB0 : 0 < aS := by omega
  have hpos : 0 < 5 ^ f := Nat.pow_pos (by decide)
  have hC : 0 < 5 ^ f * s := Nat.mul_pos hpos (by omega)
  have hLle : Nat.lcm (alfaPot5 f) aS ≤ 5 ^ f * aS := by
    calc Nat.lcm (alfaPot5 f) aS ≤ alfaPot5 f * aS := lcm_le_mul _ _ hA0 hB0
      _ = 5 ^ f * aS := by rw [alfaPot5_eq f]
  by_cases h3a : 3 ∣ aS
  · have h3L : 3 ∣ Nat.lcm (alfaPot5 f) aS :=
      Nat.dvd_trans h3a (Nat.dvd_lcm_right (alfaPot5 f) aS)
    have hle : Nat.lcm 3 (Nat.lcm (alfaPot5 f) aS) ≤ Nat.lcm (alfaPot5 f) aS := by
      rw [lcm_eq_derecha h3L]
      exact Nat.le_refl _
    have hweak : 3 * aS ≤ 2 * s := tres_alfa_le_dos s (by omega) h2s h5s aS hsr
    have hstep1 : 3 * Nat.lcm (alfaPot5 f) aS ≤ 3 * (5 ^ f * aS) :=
      Nat.mul_le_mul_left 3 hLle
    have hstep2 : 3 * (5 ^ f * aS) = 5 ^ f * (3 * aS) := by ac_rfl
    have hstep3 : 5 ^ f * (3 * aS) ≤ 5 ^ f * (2 * s) := Nat.mul_le_mul_left _ hweak
    have hstep4 : 5 ^ f * (2 * s) = 2 * (5 ^ f * s) := by ac_rfl
    have hlt : Nat.lcm (alfaPot5 f) aS < 2 * (5 ^ f * s) := by omega
    exact Nat.lt_of_le_of_lt hle hlt
  · have hstrict : 3 * aS < 2 * s := tres_alfa_estricto s aS hs h2s h3a h5s hsr
    have hL0 : 0 < Nat.lcm (alfaPot5 f) aS := Nat.lcm_pos hA0 hB0
    have hl : Nat.lcm 3 (Nat.lcm (alfaPot5 f) aS) ≤ 3 * Nat.lcm (alfaPot5 f) aS :=
      lcm_le_mul 3 _ (by decide) hL0
    have h3 : 3 * Nat.lcm (alfaPot5 f) aS ≤ 3 * (5 ^ f * aS) :=
      Nat.mul_le_mul_left 3 hLle
    have he : 3 * (5 ^ f * aS) = 5 ^ f * (3 * aS) := by ac_rfl
    have hst : 5 ^ f * (3 * aS) < 5 ^ f * (2 * s) :=
      Nat.mul_lt_mul_of_pos_left hstrict hpos
    have he2 : 5 ^ f * (2 * s) = 2 * (5 ^ f * s) := by ac_rfl
    calc Nat.lcm 3 (Nat.lcm (alfaPot5 f) aS)
        ≤ 3 * Nat.lcm (alfaPot5 f) aS := hl
      _ ≤ 3 * (5 ^ f * aS) := h3
      _ = 5 ^ f * (3 * aS) := he
      _ < 5 ^ f * (2 * s) := hst
      _ = 2 * (5 ^ f * s) := he2

/-! ## 8. El caso `e >= 2`: la torre de `2` ya baja -/

/-- **`alfa_(2^e (5^f s)) < 2^e (5^f s)` para `e >= 2`.**  La desigualdad
estricta `alfa_(2^e) < 2^e` (H106) se usa factor a factor: es lo que hace
pasar `e = 2`, donde `3 alfa_4 = 9 > 4`. -/
theorem alfa_menor_dos_pot (e f s a0 : Nat) (he : 2 ≤ e) (hs0 : 1 ≤ s)
    (h2s : ¬ 2 ∣ s) (h5s : ¬ 5 ∣ s) (h : EsRango (2 ^ e * (5 ^ f * s)) a0) :
    a0 < 2 ^ e * (5 ^ f * s) := by
  obtain ⟨aS, hsr, haS1⟩ : ∃ aS, EsRango s aS ∧ 1 ≤ aS := by
    rcases Nat.lt_or_ge s 2 with h1 | h2
    · have hs1 : s = 1 := by omega
      subst hs1
      exact ⟨1, esRango_uno, by omega⟩
    · obtain ⟨a, ha, h2a⟩ := dos_le_alfa_de_todo_m s h2
      exact ⟨a, ha, by omega⟩
  have hBle : aS ≤ s := by
    rcases Nat.lt_or_ge s 2 with h1 | h2
    · have hs1 : s = 1 := by omega
      subst hs1
      have hu := esRango_uniq hsr esRango_uno
      omega
    · have hw := tres_alfa_le_dos s (by omega) h2s h5s aS hsr
      omega
  have hcop5 : Nat.Coprime (5 ^ f) s := coprime_pot_de_not_dvd 5 f s primo_cinco h5s
  have hsR : EsRango (5 ^ f * s) (Nat.lcm (alfaPot5 f) aS) :=
    esRangoMul (5 ^ f) s (alfaPot5 f) aS hcop5 (esRango_pot5 f) hsr
  have h25 : Nat.Coprime (2 ^ e) (5 ^ f) :=
    (coprimo_de_distintos 2 5 primo_dos primo_cinco (by decide)).pow e f
  have h2s' : Nat.Coprime (2 ^ e) s := by
    refine coprime_pot_de_not_dvd 2 e s primo_dos ?_
    intro hh
    apply h2s
    obtain ⟨c, hc⟩ := hh
    exact ⟨c, hc⟩
  have hcop2 : Nat.Coprime (2 ^ e) (5 ^ f * s) := h25.mul_right h2s'
  have hmul : EsRango (2 ^ e * (5 ^ f * s))
      (Nat.lcm (alfaPot2 e) (Nat.lcm (alfaPot5 f) aS)) :=
    esRangoMul (2 ^ e) (5 ^ f * s) (alfaPot2 e) (Nat.lcm (alfaPot5 f) aS) hcop2
      (esRango_pot2 e) hsR
  have heq : a0 = Nat.lcm (alfaPot2 e) (Nat.lcm (alfaPot5 f) aS) := esRango_uniq h hmul
  rw [heq]
  have hA0 : 0 < alfaPot2 e := alfaPot2_pos e
  have hA2pos : 0 < Nat.lcm (alfaPot5 f) aS :=
    Nat.lcm_pos (alfaPot5_pos f) (by omega)
  have hA2 : Nat.lcm (alfaPot5 f) aS ≤ 5 ^ f * aS := by
    calc Nat.lcm (alfaPot5 f) aS ≤ alfaPot5 f * aS :=
          lcm_le_mul _ _ (alfaPot5_pos f) (by omega)
      _ = 5 ^ f * aS := by rw [alfaPot5_eq f]
  have hAlt : alfaPot2 e < 2 ^ e := alfaPot2_menor e he
  have hpos : 0 < 5 ^ f := Nat.pow_pos (by decide)
  have hsP : 0 < s := by omega
  have hlcm := lcm_le_mul (alfaPot2 e) (Nat.lcm (alfaPot5 f) aS) hA0 hA2pos
  calc Nat.lcm (alfaPot2 e) (Nat.lcm (alfaPot5 f) aS)
      ≤ alfaPot2 e * Nat.lcm (alfaPot5 f) aS := hlcm
    _ ≤ alfaPot2 e * (5 ^ f * aS) := Nat.mul_le_mul_left _ hA2
    _ = 5 ^ f * (alfaPot2 e * aS) := by ac_rfl
    _ ≤ 5 ^ f * (alfaPot2 e * s) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBle)
    _ < 5 ^ f * (2 ^ e * s) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hAlt hsP) hpos
    _ = 2 ^ e * (5 ^ f * s) := by ac_rfl

/-! ## 9. Los valores exactos de las tres familias excepcionales -/

/-- **`alfa_(5^b) = 5^b`.**  La familia `5` no baja: el rango iguala al
modulo. -/
theorem alfa_excepcion_cinco (b a : Nat) (hb : 1 ≤ b) (h : EsRango (5 ^ b) a) :
    a = 5 ^ b :=
  esRango_uniq h (esRango_cinco_exacto b hb)

/-- **`alfa_(2 * 5^b) = 3 * 5^b`.**  El `3` de `2` se multiplica por la torre
`5`: el rango **supera** al modulo. -/
theorem alfa_excepcion_dos_cinco (b a : Nat) (h : EsRango (2 * 5 ^ b) a) :
    a = 3 * 5 ^ b := by
  cases b with
  | zero => simpa using esRango_uniq h PotenciasCincoH105.esRango_dos
  | succ b => exact esRango_uniq h (esRango_dos_cinco (b + 1) (by omega))

/-- **`alfa_(6 * 5^b) = 6 * 5^b`.**  El `lcm` de `3` y el `2` de `3` vuelve a
dar `6`: el rango **iguala** al modulo sin bajar. -/
theorem alfa_excepcion_seis_cinco (b a : Nat) (h : EsRango (6 * 5 ^ b) a) :
    a = 6 * 5 ^ b := by
  cases b with
  | zero => simpa using esRango_uniq h PotenciasCincoH105.esRango_seis
  | succ b => exact esRango_uniq h (esRango_seis_cinco (b + 1) (by omega))

/-! ## 10. La clasificacion -/

/-- **`alfa_m < m` si `m` no es de las tres familias excepcionales.**  Es la
direccion `=>` de la clasificacion, por casos en el exponente de `2` de
`m = 2^e (5^f s)`. -/
theorem clasificacion_menor (m a : Nat) (hm : 2 ≤ m) (h : EsRango m a)
    (hexc : ¬ (∃ b, m = 5 ^ b ∨ m = 2 * 5 ^ b ∨ m = 6 * 5 ^ b)) : a < m := by
  obtain ⟨e, f, s, hdec, h2s, h5s⟩ := descomp_dos_cinco m (by omega)
  by_cases he0 : e = 0
  · subst he0
    have hmf : m = 5 ^ f * s := by rw [hdec, Nat.pow_zero, Nat.one_mul]
    have hs1 : s ≠ 1 := by
      intro hs1
      apply hexc
      exact ⟨f, Or.inl (by rw [hmf, hs1, Nat.mul_one])⟩
    have hs3 : 3 ≤ s := by
      have h0 : s ≠ 0 := by
        intro h0
        rw [h0, Nat.mul_zero] at hmf
        omega
      have hsne2 : s ≠ 2 := fun he => h2s (he ▸ (by decide : 2 ∣ 2))
      omega
    subst hmf
    exact alfa_menor_cinco f s a hs3 h2s h5s h
  · by_cases he1 : e = 1
    · subst he1
      have hmf : m = 2 * (5 ^ f * s) := by rw [hdec, Nat.pow_one]
      have hs1 : s ≠ 1 := by
        intro hs1
        apply hexc
        exact ⟨f, Or.inr (Or.inl (by rw [hmf, hs1, Nat.mul_one]))⟩
      have hs3 : s ≠ 3 := by
        intro hs3'
        apply hexc
        refine ⟨f, Or.inr (Or.inr ?_)⟩
        rw [hmf, hs3']
        have h6 : (6 : Nat) = 2 * 3 := by decide
        rw [h6]
        ac_rfl
      have hs5 : 5 ≤ s := by
        have h0 : s ≠ 0 := by
          intro h0
          rw [h0, Nat.mul_zero, Nat.mul_zero] at hmf
          omega
        have hsne2 : s ≠ 2 := fun he => h2s (he ▸ (by decide : 2 ∣ 2))
        have hsne4 : s ≠ 4 := fun he => h2s (he ▸ (by decide : 2 ∣ 4))
        omega
      subst hmf
      exact alfa_menor_dos_cinco f s a hs5 h2s h5s h
    · have he2 : 2 ≤ e := by omega
      have hs0 : 1 ≤ s := by
        have h0 : s ≠ 0 := by
          intro h0
          rw [h0, Nat.mul_zero, Nat.mul_zero] at hdec
          omega
        omega
      subst hdec
      exact alfa_menor_dos_pot e f s a he2 hs0 h2s h5s h

/-- **La clasificacion de las excepciones de H77.**  Para todo `m >= 2` y todo
`a` con `EsRango m a`:

    `a < m`  si y solo si  `m` no es `5^b`, ni `2 * 5^b`, ni `6 * 5^b`.

La direccion `=>` es `clasificacion_menor`; la `<=` usa los valores exactos:
`5^b` y `6 * 5^b` igualan al modulo, y `2 * 5^b` lo supera.  No queda ninguna
hipotesis sin descargar: el enunciado solo habla de `EsRango`, que existe para
todo `m >= 1` (H102). -/
theorem clasificacion_excepciones (m a : Nat) (hm : 2 ≤ m) (h : EsRango m a) :
    a < m ↔ ¬ (∃ b, m = 5 ^ b ∨ m = 2 * 5 ^ b ∨ m = 6 * 5 ^ b) := by
  constructor
  · intro hlt hexc
    obtain ⟨b, hb | hb | hb⟩ := hexc
    · subst hb
      have hb1 : 1 ≤ b := by
        by_cases hb0 : b = 0
        · subst hb0
          simp at hm
        · omega
      have heq := alfa_excepcion_cinco b a hb1 h
      omega
    · subst hb
      have heq := alfa_excepcion_dos_cinco b a h
      have h5pos : 0 < 5 ^ b := Nat.pow_pos (by decide)
      omega
    · subst hb
      have heq := alfa_excepcion_seis_cinco b a h
      have h5pos : 0 < 5 ^ b := Nat.pow_pos (by decide)
      omega
  · exact clasificacion_menor m a hm h

end ClasificacionExcepcionesH107
