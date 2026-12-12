import FormalizacionMonotile.Topologia.SimetriaCentralH111
import FormalizacionMonotile.Topologia.RangoAparicionH72

/-!
  H112: el signo local del escalar en potencias de primos.

  H111 dejo abierta la clasificacion por potencia de primo del bit
  `c = F_(2a-1)`, con la observacion numerica de que para `p^k` con `p` impar
  siempre se veia `c = +-1`. Aqui eso deja de ser observacion.

  ## 1. Potencias de primos impares: no hay tercer caso

  `escalar_involucion` (H109) da `p^k | c^2 - 1 = (c-1)(c+1)`. Si `p` es
  impar, cualquier divisor comun de `c-1` y `c+1` divide a `2`, luego es
  coprimo con `p^k`. El unico ingrediente aritmetico nuevo es elemental:

      p^k | A B   y   p no divide a B   ==>   p^k | A.

  Se prueba por induccion en `k`: se saca un factor `p` del exponente, se
  aplica la hipotesis inductiva y se usa la ley de Euclides de `Primo` (H76)
  para el ultimo `p`. Con eso, `p | (c-1)(c+1)` reparte el signo y la
  dicotomia local queda:

      p^k | c - 1   (orden 2a, sin antipoda)
      o
      p^k | c + 1   (orden 4a, antipoda en 2a).

  En particular, **ninguna potencia de primo impar cae en el tercer caso de
  H111** (escalar involutivo distinto de `+-1`). Ese caso es fenomeno de la
  torre de `2` y de las combinaciones por `CRT`, no de `p^k` con `p` impar.

  ## 2. Primos inertes: `c = -1` siempre

  La tentacion opuesta —creer que entre los inertes hay signos de los dos
  tipos— se apoya en confundir `a` con el rango de aparicion de `F_n`. En este
  arbol `EsRango p a` significa `p | F_(2n) <-> a | n`; para `p = 47` eso da
  `a = 8` (no `16`), porque `F_16 = 47 * 21`. Con `a = 8` se tiene
  `c = F_15 = 610 = 47 * 13 - 1`, es decir `c = -1`, y `p + 1 = 48 = 2a * 3`.

  El teorema general no necesita Frobenius en una forma nueva: la rama inerte
  de H97 ya da `phi^(p+1) = -1 (mod p)`. De ahi `p | F_(p+1)`, y como
  `p + 1 = 2 (m+1)` con `p = 2m+1`, la definicion de `EsRango` da
  `a | m + 1`. Escribiendo `m + 1 = a t` y elevando `phi^(2a) = c`,

      -1 = phi^(p+1) = (phi^(2a))^t = c^t   (mod p).

  Con `c = +-1` (caso `k = 1` de la seccion 1), `c^t = -1` obliga a `c = -1`.
  Por tanto **todo primo inerte tiene escalar `-1`, orden `4a` y antipoda en
  el tiempo `2a`**; el signo `+1` entre primos aparece solo en la rama
  escindida, y no esta determinado por la inercia.

  ## 3. Frontera

  No se prueba la estabilidad del signo a lo largo de toda la torre
  `p, p^2, p^3, ...`: eso exigiria la igualdad exacta
  `alfa_(p^k) = alfa_p * p^(k-1)`, que H99 no tiene (solo la divisibilidad).
  Tampoco se clasifica el signo en primos escindidos: `11` da `+1` y `41` da
  `-1`, y el bit depende del orden de `phi`, no de una regla de residuos.

  Axiomas: el modulo queda en `[propext, Quot.sound]`; no entra
  `Classical.choice` ni `grind`.
-/

set_option maxHeartbeats 1000000

namespace SignoLocalH112

open LevantamientoBinomialH86
open PuenteAlphaTorreH92
open UnidadesNormaZPhiH90
open BaseImparRamificacionH87
open ColapsoProyectivoH108
open CassiniOrbitasH109
open FrobeniusPhiH97
open CierreCompuestoH100
open PotenciasDosH106
open PotenciasCincoH105
open LeyTresSumandosAntiprismaH66
open OrdenExactoOrbitaH110
open SimetriaCentralH111
open AnatomiaColisionesH76
open TorrePotenciasPrimoH99
open TorreAlphaExactaH93

/-! ## 1. La ley de Euclides en `Int` -/

/-- **Euclides para `Primo`, en `Int`.**  La version de H76 esta en `Nat`;
aqui se transporta por `natAbs`, que es la misma ruta de H72. -/
theorem primo_dvd_mul_int (p : Nat) (hp : Primo p) {A B : Int}
    (h : (p : Int) ∣ A * B) : (p : Int) ∣ A ∨ (p : Int) ∣ B := by
  have hnat : p ∣ (A * B).natAbs := Int.ofNat_dvd_left.mp h
  rw [Int.natAbs_mul] at hnat
  rcases primo_dvd_mul p A.natAbs B.natAbs hp hnat with hA | hB
  · exact Or.inl (Int.ofNat_dvd_left.mpr hA)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hB)

/-- **Cancelar un factor que no contiene a `p`.**  Si `p^k | A B` y `p` no
divide a `B`, entonces `p^k | A`.  La induccion saca un `p` del exponente y
aplica Euclides al ultimo paso; no usa valuaciones ni factorizacion unica. -/
theorem dvd_of_dvd_mul_of_not_dvd (p : Nat) (hp : Primo p) (k : Nat) {A B : Int}
    (h : ((p ^ k : Nat) : Int) ∣ A * B) (hB : ¬ (p : Int) ∣ B) :
    ((p ^ k : Nat) : Int) ∣ A := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hp0 : 0 < p := by have := hp.1; omega
      have hpk_dvd : ((p ^ k : Nat) : Int) ∣ A * B := by
        refine Int.dvd_trans ?_ h
        have hd : p ^ k ∣ p ^ (k + 1) := ⟨p, by rw [Nat.pow_succ]⟩
        exact Int.ofNat_dvd_left.mpr hd
      obtain ⟨t, ht⟩ := ih hpk_dvd
      have hne : ((p ^ k : Nat) : Int) ≠ 0 := by
        have hpos : 0 < p ^ k := Nat.pow_pos hp0
        exact_mod_cast (Nat.ne_of_gt hpos)
      have hsplit : ((p ^ k : Nat) : Int) * (p : Int) ∣
          ((p ^ k : Nat) : Int) * (t * B) := by
        have e1 : ((p ^ (k + 1) : Nat) : Int) =
            ((p ^ k : Nat) : Int) * (p : Int) := by
          rw [Nat.pow_succ]
          push_cast
          rfl
        have e2 : A * B = ((p ^ k : Nat) : Int) * (t * B) := by
          rw [ht]
          rw [Int.mul_assoc]
        rwa [e1, e2] at h
      have hp_dvd : (p : Int) ∣ t * B :=
        Int.dvd_of_mul_dvd_mul_left hne (by simpa [Int.mul_assoc] using hsplit)
      rcases primo_dvd_mul_int p hp hp_dvd with hpt | hpB
      · obtain ⟨u, hu⟩ := hpt
        refine ⟨u, ?_⟩
        rw [ht, hu, Nat.pow_succ]
        push_cast
        rw [Int.mul_assoc]
      · exact absurd hpB hB

/-- **`p` impar no divide a `2`.**  Es el unico dato de paridad que usa la
dicotomia del signo; `p != 2` y `Primo p` bastan. -/
theorem primo_no_dvd_dos (p : Nat) (hp : Primo p) (hp2 : p ≠ 2) :
    ¬ (p : Int) ∣ 2 := by
  intro h
  have hnat : p ∣ 2 := Int.ofNat_dvd_left.mp h
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hnat
  have := hp.1
  omega

/-! ## 2. El signo en `p^k`, con `p` impar -/

/-- **El escalar solo puede ser `+1` o `-1` en una potencia de primo impar.**
Sale de `escalar_involucion` y de repartir el producto `(c-1)(c+1)` con la ley
de Euclides: si `p` dividiera a los dos factores, dividiria a `2`. -/
theorem signo_potencia_impar (p k a : Nat) (hp : Primo p) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (h : EsRango (p ^ k) a) (ha : 1 ≤ a) :
    ((p ^ k : Nat) : Int) ∣ fib (2 * a - 1) - 1 ∨
      ((p ^ k : Nat) : Int) ∣ fib (2 * a - 1) + 1 := by
  have hc := escalar_involucion (p ^ k) a h ha
  have hfac : fib (2 * a - 1) * fib (2 * a - 1) - 1 =
      (fib (2 * a - 1) - 1) * (fib (2 * a - 1) + 1) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  have hprod : ((p ^ k : Nat) : Int) ∣
      (fib (2 * a - 1) - 1) * (fib (2 * a - 1) + 1) := by
    rw [← hfac]
    exact hc
  have hp_dvd_prod : (p : Int) ∣
      (fib (2 * a - 1) - 1) * (fib (2 * a - 1) + 1) := by
    refine Int.dvd_trans ?_ hprod
    have hd : p ∣ p ^ k := ⟨p ^ (k - 1), pow_escalon p k hk⟩
    exact Int.ofNat_dvd_left.mpr hd
  rcases primo_dvd_mul_int p hp hp_dvd_prod with hA | hB
  · refine Or.inl (dvd_of_dvd_mul_of_not_dvd p hp k hprod ?_)
    intro hB'
    exact primo_no_dvd_dos p hp hp2 (by
      have hd := Int.dvd_sub hB' hA
      rwa [show fib (2 * a - 1) + 1 - (fib (2 * a - 1) - 1) = 2 from by omega] at hd)
  · refine Or.inr (dvd_of_dvd_mul_of_not_dvd p hp k
      (A := fib (2 * a - 1) + 1) (B := fib (2 * a - 1) - 1) ?_ ?_)
    · rw [Int.mul_comm]
      exact hprod
    · intro hA'
      exact primo_no_dvd_dos p hp hp2 (by
        have hd := Int.dvd_sub hB hA'
        rwa [show fib (2 * a - 1) + 1 - (fib (2 * a - 1) - 1) = 2 from by omega] at hd)

/-- **`p^k >= 3` para `p` primo impar.**  Es la hipotesis `3 <= m` que H110 y
H111 necesitan para que `2a | o` no tenga la excepcion `m = 2`. -/
theorem tres_le_pot_primo (p k : Nat) (hp : Primo p) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    3 ≤ p ^ k := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hpos : 0 < p ^ (k - 1) := Nat.pow_pos (by omega)
  calc 3 ≤ p := hp3
    _ = p * 1 := (Nat.mul_one p).symm
    _ ≤ p * p ^ (k - 1) := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hpos)
    _ = p ^ k := (pow_escalon p k hk).symm

/-- **Dicotomia local sin tercer caso.**  Para `p^k` con `p` impar, el signo
del escalar es `+1` (orden exacto `2a`, sin antipoda) o `-1` (orden exacto
`4a`, antipoda en `2a`).  No queda la tercera posibilidad de H111, que era un
escalar involutivo distinto de `+-1`. -/
theorem dicotomia_local_impar (p k a : Nat) (hp : Primo p) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (h : EsRango (p ^ k) a) (ha : 1 ≤ a) :
    ((((p ^ k : Nat) : Int) ∣ fib (2 * a - 1) - 1 ∧
        (∀ n, CongZPhi (p ^ k) (pot n phi) uno ↔ 2 * a ∣ n) ∧
        ¬ ∃ n, 1 ≤ n ∧ CongZPhi (p ^ k) (pot n phi) neguno) ∨
      (((p ^ k : Nat) : Int) ∣ fib (2 * a - 1) + 1 ∧
        (∀ n, CongZPhi (p ^ k) (pot n phi) uno ↔ 4 * a ∣ n) ∧
        CongZPhi (p ^ k) (pot (2 * a) phi) neguno)) := by
  have hm := tres_le_pot_primo p k hp hp2 hk
  rcases signo_potencia_impar p k a hp hp2 hk h ha with hc | hc
  · refine Or.inl ⟨hc, ?_, ?_⟩
    · intro n
      exact retornos_dos_a (p ^ k) a n hm h ha hc
    · exact uno_sin_antipoda (p ^ k) a hm h ha hc
  · refine Or.inr ⟨hc, ?_, ?_⟩
    · intro n
      exact retornos_cuatro_a_signo (p ^ k) a n hm h ha hc
    · exact neguno_pot_dos_a (p ^ k) a h ha hc

/-! ## 3. La rama inerte de Frobenius, aislada -/

/-- **`phi^(p+1) = -1` en la rama inerte.**  Es la mitad derecha de
`frobenius_ramas` (H97), extraida con la hipotesis `p | 5^m + 1` en vez de la
disyuncion.  No se anade teoria nueva: se repite el argumento de H97 con
`cong_rama_inerte`. -/
theorem frobenius_inerte (p m : Nat) (hp : Primo p) (hodd : p = 2 * m + 1)
    (hinert : p ∣ 5 ^ m + 1) :
    CongZPhi p (pot (2 * (m + 1)) phi) (esc (-1) uno) := by
  have hbase := frobenius_dos_phi p m hp hodd
  have h2 : CongZPhi (2 * m + 1) (esc 2 (pot (2 * m + 1) phi)) (esc 2 (conj phi)) := by
    have h := cong_trans p _ _ _ hbase (cong_rama_inerte p m hinert)
    rwa [hodd] at h
  have hcancel := cong_dos_cancel m h2
  have hlhs : pot (2 * m + 1) phi ⊠ phi = pot (2 * (m + 1)) phi := by
    have h := pot_mul (2 * m + 1) 1 phi
    rw [pot_uno] at h
    rw [h]
    congr 1
  have hconj : conj phi ⊠ phi = esc (-1) uno := by
    rw [por_comm]
    exact phi_por_conj
  have hstep := cong_por p (pot (2 * m + 1) phi) (conj phi) phi phi
    (by rwa [hodd]) (FrobeniusZPhiH96.cong_refl p phi)
  rw [hlhs, hconj] at hstep
  exact hstep

/-! ## 4. Todo primo inerte tiene escalar `-1` -/

/-- **El signo de todo primo inerte es `-1`.**  Si `p = 2m+1` y `p | 5^m + 1`,
entonces `phi^(p+1) = -1 (mod p)`.  De ahi `p | F_(p+1)`, el rango da
`a | m+1`, y elevando `phi^(2a) = c` a `t = (m+1)/a` queda `c^t = -1`; como
`c = +-1`, necesariamente `c = -1`.

Esto corrige el contraejemplo de `p = 47`: alli `EsRango 47 a` tiene `a = 8`
(no `16`, que es el rango de aparicion de `F_n`), y `F_15 = 610 = 47 * 13 - 1`. -/
theorem inertes_neguno (p m a : Nat) (hp : Primo p)
    (hodd : p = 2 * m + 1) (hinert : p ∣ 5 ^ m + 1)
    (h : EsRango p a) (ha : 1 ≤ a) :
    (p : Int) ∣ fib (2 * a - 1) + 1 := by
  have hp2 : p ≠ 2 := by omega
  have hconj := frobenius_inerte p m hp hodd hinert
  have hfib : (p : Int) ∣ fib (2 * (m + 1)) :=
    fib_de_cong_menos_uno p (m + 1) hconj
  have hdiv : a ∣ m + 1 := (h (m + 1)).1 hfib
  obtain ⟨t, ht⟩ := hdiv
  have hpt : 2 * (m + 1) = 2 * a * t := by
    rw [ht]
    ac_rfl
  have hcong : CongZPhi p (pot (2 * (m + 1)) phi)
      (esc (fib (2 * a - 1) ^ t) uno) := by
    have hkey : pot (2 * (m + 1)) phi = pot t (pot (2 * a) phi) := by
      rw [pot_pot]
      congr 1
      rw [hpt]
      ac_rfl
    rw [hkey]
    have hc := cong_pot p t _ _ (pot_par_escalar p a h ha)
    rwa [pot_esc, pot_uno_uno] at hc
  have hboth : (p : Int) ∣ fib (2 * a - 1) ^ t + 1 := by
    have h3 : CongZPhi p (esc (fib (2 * a - 1) ^ t) uno) neguno :=
      cong_trans p _ _ _ (cong_symm p _ _ hcong) hconj
    exact (cong_esc_neguno p (fib (2 * a - 1) ^ t)).1 h3
  have h1 : EsRango (p ^ 1) a := by simpa using h
  rcases signo_potencia_impar p 1 a hp hp2 (by decide) h1 ha with hc | hc
  · have hc' : (p : Int) ∣ fib (2 * a - 1) - 1 := by simpa using hc
    exfalso
    have hminus : (p : Int) ∣ fib (2 * a - 1) ^ t - 1 :=
      dvd_pot_sub_uno p (fib (2 * a - 1)) hc' t
    have hd := Int.dvd_sub hboth hminus
    have hdos : (p : Int) ∣ (2 : Int) := by
      rwa [show fib (2 * a - 1) ^ t + 1 - (fib (2 * a - 1) ^ t - 1) = 2
        from by omega] at hd
    exact primo_no_dvd_dos p hp hp2 hdos
  · simpa using hc

/-- **Consecuencia para primos inertes: orden `4a` y antipoda en `2a`.**  No
solo el signo: el periodo se dobla por simetria central, no por un escalar
involutivo raro. -/
theorem inertes_orden_cuatro (p m a : Nat) (hp : Primo p)
    (hodd : p = 2 * m + 1) (hinert : p ∣ 5 ^ m + 1)
    (h : EsRango p a) (ha : 1 ≤ a) :
    (∀ n, CongZPhi p (pot n phi) uno ↔ 4 * a ∣ n) ∧
      CongZPhi p (pot (2 * a) phi) neguno := by
  have hp2 : p ≠ 2 := by omega
  have hm : 3 ≤ p := by have := hp.1; omega
  have hc := inertes_neguno p m a hp hodd hinert h ha
  exact ⟨fun n => retornos_cuatro_a_signo p a n hm h ha hc,
    neguno_pot_dos_a p a h ha hc⟩

/-! ## 5. El testigo `47`, con la `a` correcta -/

/-- `47` es primo. -/
theorem primo_47 : Primo 47 :=
  PrimosConcretosH104.primo_de_decide 47 (by decide) (by decide) (by decide)

/-- El rango de `47` en el sentido de este arbol: `47 | F_(2n) <-> 8 | n`. -/
theorem rango_47 : CotaAlphaIncondicionalH98.rango 47 = 8 := by decide

/-- `EsRango 47 8`: la `a` correcta es `8`, no el rango de aparicion `16`. -/
theorem esRango_47 : EsRango 47 8 := by
  have h := esRangoPrimo 47 primo_47
  rwa [rango_47] at h

/-- **`47` es inerte y su escalar es `-1`.**  `5` no es residuo cuadratico
mod `47` (`47 = 2 * 23 + 1` y `47 | 5^23 + 1`), luego
`47 | F_15 + 1 = 611`.  El valor `F_15 = 610 = 47 * 13 - 1` desmiente que la
`a` de `47` sea `16`: con `a = 16` se estaria leyendo `F_31`, no `F_15`. -/
theorem cuarenta_y_siete_inerte :
    (47 : Int) ∣ fib (2 * 8 - 1) + 1 :=
  inertes_neguno 47 23 8 primo_47 (by decide) (by decide)
    esRango_47 (by decide)

/-- **`EsRango 47 16` es falso.**  Si valiera, como `47 | F_16`, la definicion
daria `16 | 8`.  Es el error exacto del contraejemplo que pretendia refutar la
ley de los inertes. -/
theorem cuarenta_y_siete_no_dieciseis : ¬ EsRango 47 16 := by
  intro h
  have hd := (h 8).1 (by decide : (47 : Int) ∣ fib (2 * 8))
  exact absurd hd (by decide)

/-! ## 6. Cierre -/

/-- **Cierre H112.**  Euclides en `Int`, el signo `+-1` en toda potencia de
primo impar, la dicotomia local sin tercer caso, y el teorema de inertes
(`c = -1`, orden `4a`, antipoda) con el testigo `47`/`a = 8` y la refutacion de
`EsRango 47 16`. -/
theorem cierre_h112 :
    (∀ (p : Nat) (_hp : Primo p) {A B : Int},
      (p : Int) ∣ A * B → (p : Int) ∣ A ∨ (p : Int) ∣ B) ∧
    (∀ p k a : Nat, Primo p → p ≠ 2 → 1 ≤ k → EsRango (p ^ k) a → 1 ≤ a →
      (((p ^ k : Nat) : Int) ∣ fib (2 * a - 1) - 1 ∨
        ((p ^ k : Nat) : Int) ∣ fib (2 * a - 1) + 1)) ∧
    (∀ p k a : Nat, Primo p → p ≠ 2 → 1 ≤ k → EsRango (p ^ k) a → 1 ≤ a →
      ((((p ^ k : Nat) : Int) ∣ fib (2 * a - 1) - 1 ∧
          (∀ n, CongZPhi (p ^ k) (pot n phi) uno ↔ 2 * a ∣ n) ∧
          ¬ ∃ n, 1 ≤ n ∧ CongZPhi (p ^ k) (pot n phi) neguno) ∨
        (((p ^ k : Nat) : Int) ∣ fib (2 * a - 1) + 1 ∧
          (∀ n, CongZPhi (p ^ k) (pot n phi) uno ↔ 4 * a ∣ n) ∧
          CongZPhi (p ^ k) (pot (2 * a) phi) neguno))) ∧
    (∀ p m a : Nat, Primo p → p = 2 * m + 1 → p ∣ 5 ^ m + 1 →
      EsRango p a → 1 ≤ a → (p : Int) ∣ fib (2 * a - 1) + 1) ∧
    ((47 : Int) ∣ fib (2 * 8 - 1) + 1) ∧
    ¬ EsRango 47 16 :=
  ⟨fun p hp => primo_dvd_mul_int p hp, signo_potencia_impar,
    dicotomia_local_impar, inertes_neguno, cuarenta_y_siete_inerte,
    cuarenta_y_siete_no_dieciseis⟩

end SignoLocalH112
