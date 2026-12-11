import FormalizacionMonotile.Topologia.FrobeniusZPhiH96
import FormalizacionMonotile.Topologia.TorreAlphaExactaH93

/-!
  H97: Frobenius sobre `zeta = 2 phi - 1` y las dos ramas de la congruencia.

  H96 dejo el enunciado `(1 + x)^p = 1 + x^p` modulo `p` dentro de `Z[phi]`.
  Para leerlo sobre `phi` hace falta un generador cuya potencia sea escalar, y
  ese es `zeta = 2 phi - 1`: su cuadrado es `5`, asi que

      zeta^(2m+1) = 5^m zeta

  es una igualdad exacta, sin congruencias intermedias.  Aplicando Frobenius a
  `x = zeta` y observando que `1 + zeta = 2 phi`, queda

      2 phi^p = 1 + 5^m zeta   (mod p),

  porque `2^p = 2 (mod p)` por Fermat.  El criterio de Euler en la forma
  `cinco_mitad` dice que `5^m` es `1` o `-1` modulo `p` (aqui se usa `p != 5`),
  y cada signo da una rama:

  - `5^m = 1`:  `2 phi^p = 2 phi`, luego `phi^p = phi` y `phi^(p-1) = 1`;
  - `5^m = -1`: `2 phi^p = 2 (1 - phi)`, luego `phi^(p+1) = -1`.

  ## La unica pieza nueva: cancelar el `2`

  Entre la congruencia y su lectura sobre `phi` hay una division por `2` que el
  anillo justifica (`2` es invertible modulo `p` impar) pero que el kernel no
  regala.  `dvd_cancel_dos` la hace con el mismo esqueleto que `dvd_de_pot` de
  H89: de `(2m+1) c = 2 z` sale `c = 2 (z - m c)`, y sustituir deja `2 z`
  igual a `2 ((2m+1) (z - m c))`, de donde `Int.eq_of_mul_eq_mul_left` extrae
  el testigo `z - m c`.  No se invierte nada y no entra `Classical.choice`.

  ## Lo que NO se demuestra aqui

  Nada sobre la existencia del orden ni sobre el rango de aparicion: eso es
  H93/H94.  Este modulo entrega la disyuncion

      phi^(p-1) = 1   o   phi^(p+1) = -1   (mod p)

  y, con `fib_de_cong_uno` y `fib_de_cong_menos_uno` de H93, la consecuencia
  `p | F_(p-1)` o `p | F_(p+1)`, que es la mitad aritmetica que H77 dejaba como
  medicion.  Las hipotesis son `p` primo, `p = 2m+1` y `p != 5`: exactamente la
  base `{2, 5}` de H77, que es donde el argumento tiene que fallar (en `2` no
  se puede dividir, en `5` el `5^m` es cero).
-/

set_option maxHeartbeats 1000000

namespace FrobeniusPhiH97

open LevantamientoBinomialH86
open BinomioUnaVariableH95
open AnatomiaColisionesH76
open PuenteAlphaTorreH92
open TorreAlphaExactaH93
open BaseImparRamificacionH87
open UnidadesNormaZPhiH90
open FrobeniusZPhiH96
open LeyTresSumandosAntiprismaH66

/-! ## 1. El generador `zeta = 2 phi - 1` -/

/-- **`zeta^2 = 5`.**  Es la razon de elegir `zeta` en vez de `phi`: su potencia
par es un escalar, sin coeficientes de `phi` que arrastrar. -/
theorem cuad_zeta : cuad dosPhiMenosUno = esc 5 uno := by decide

/-- La multiplicacion escalar conmuta con las potencias:
`(s x)^n = s^n x^n`.  En `n = 0` ambos lados son `1` porque `s^0 = 1`. -/
theorem pot_esc (n : Nat) (s : Int) (x : ZPhi) :
    pot n (esc s x) = esc (s ^ n) (pot n x) := by
  induction n with
  | zero =>
      show uno = esc (s ^ 0) uno
      rw [Int.pow_zero, esc_uno]
  | succ n ih =>
      show por (pot n (esc s x)) (esc s x) = esc (s ^ (n + 1)) (por (pot n x) x)
      rw [ih, esc_por_esc, Int.pow_succ]

/-- **`zeta^(2m) = 5^m`.**  Por induccion, con `zeta^2 = 5` y el producto de
escalares del anillo. -/
theorem pot_zeta_par (m : Nat) :
    pot (2 * m) dosPhiMenosUno = esc (((5 ^ m : Nat) : Int)) uno := by
  induction m with
  | zero =>
      show uno = esc (((5 ^ 0 : Nat) : Int)) uno
      rw [Nat.pow_zero]
      show uno = esc 1 uno
      rw [esc_uno]
  | succ m ih =>
      have h2 : pot 2 dosPhiMenosUno = esc 5 uno := by
        rw [pot_dos]
        exact cuad_zeta
      have hsplit : pot (2 * (m + 1)) dosPhiMenosUno
          = pot (2 * m) dosPhiMenosUno ⊠ pot 2 dosPhiMenosUno := by
        rw [pot_mul]
        congr 1
      rw [hsplit, ih, h2, esc_por_esc, uno_por]
      congr 1

/-- **`zeta^(2m+1) = 5^m zeta`.**  La igualdad exacta que Frobenius necesita:
el exponente impar no introduce ningun termino nuevo. -/
theorem pot_zeta_impar (m : Nat) :
    pot (2 * m + 1) dosPhiMenosUno
      = esc (((5 ^ m : Nat) : Int)) dosPhiMenosUno := by
  have hsplit : pot (2 * m + 1) dosPhiMenosUno
      = pot (2 * m) dosPhiMenosUno ⊠ dosPhiMenosUno := pot_succ (2 * m) _
  rw [hsplit, pot_zeta_par m, por_comm, ← esc_uno_por]

/-- **`1 + zeta = 2 phi`.**  Es lo que convierte Frobenius sobre `zeta` en una
congruencia sobre `phi`, con un factor `2` de mas. -/
theorem uno_mas_zeta : uno ⊞ dosPhiMenosUno = esc 2 phi := by decide

/-- El conjugado con el factor `2`: la rama inerte lee `-1` como `1 - phi`. -/
theorem esc_dos_conj : esc 2 (conj phi) = (⟨2, -2⟩ : ZPhi) := by decide

/-- `(phi - 1) phi = 1`: el inverso de `phi` es `phi - 1`, su conjugado
cambiado de signo. -/
theorem phi_por_inv : phi ⊠ (⟨-1, 1⟩ : ZPhi) = uno := by decide

/-- `phi (1 - phi) = -1`: la norma de `phi`, en la rama inerte. -/
theorem phi_por_conj : phi ⊠ conj phi = esc (-1) uno := by
  rw [mul_conj]
  have : norma phi = -1 := by decide
  rw [this]

/-! ## 2. La cancelacion del `2` -/

/-- **Cancelar el `2` modulo `2m+1`.**  De `(2m+1) c = 2 z` se sigue
`c = 2 (z - m c)`; sustituyendo, `2 z = 2 ((2m+1) (z - m c))` y el testigo
`z - m c` sale de `Int.eq_of_mul_eq_mul_left`.  Es la version en `2` de
`dvd_de_pot` de H89, con el mismo cuidado: nada de `Classical.choice`. -/
theorem dvd_cancel_dos (m : Nat) (z : Int)
    (h : (((2 * m + 1 : Nat)) : Int) ∣ 2 * z) :
    (((2 * m + 1 : Nat)) : Int) ∣ z := by
  have hcast : (((2 * m + 1 : Nat)) : Int) = 2 * (m : Int) + 1 := by
    rw [Int.natCast_add, Int.natCast_mul]
    rfl
  rw [hcast] at h ⊢
  obtain ⟨c, hc⟩ := h
  have hexp : (2 * (m : Int) + 1) * c = 2 * ((m : Int) * c) + c := by
    rw [Int.add_mul, Int.one_mul, Int.mul_assoc]
  have hc' : c = 2 * (z - (m : Int) * c) := by
    omega
  refine ⟨z - (m : Int) * c, ?_⟩
  have h2 : 2 * z = 2 * ((2 * (m : Int) + 1) * (z - (m : Int) * c)) := by
    calc 2 * z = (2 * (m : Int) + 1) * c := hc
      _ = (2 * (m : Int) + 1) * (2 * (z - (m : Int) * c)) :=
            congrArg (fun t => (2 * (m : Int) + 1) * t) hc'
      _ = 2 * ((2 * (m : Int) + 1) * (z - (m : Int) * c)) :=
            Int.mul_left_comm _ 2 _
  exact Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) h2

/-- **La congruencia por `2` se puede cancelar.**  Si `2x = 2y (mod p)` con `p`
impar, entonces `x = y (mod p)`.  Componente a componente, es
`dvd_cancel_dos`. -/
theorem cong_dos_cancel (m : Nat) {x y : ZPhi}
    (h : CongZPhi (2 * m + 1) (esc 2 x) (esc 2 y)) : CongZPhi (2 * m + 1) x y := by
  constructor
  · have hh := h.1
    simp only [esc] at hh
    have he : (2 : Int) * x.re - 2 * y.re = 2 * (x.re - y.re) := by omega
    rw [he] at hh
    exact dvd_cancel_dos m (x.re - y.re) hh
  · have hh := h.2
    simp only [esc] at hh
    have he : (2 : Int) * x.im - 2 * y.im = 2 * (x.im - y.im) := by omega
    rw [he] at hh
    exact dvd_cancel_dos m (x.im - y.im) hh

/-! ## 3. Frobenius leido sobre `phi` -/

/-- **Frobenius con el factor `2`.**  Para `p = 2m+1` primo,

    2 phi^p = 1 + 5^m zeta   (mod p).

Se compone `frobenius_mod` sobre `zeta` con Fermat para `2^p = 2`. -/
theorem frobenius_dos_phi (p m : Nat) (hp : Primo p) (hodd : p = 2 * m + 1) :
    CongZPhi p (esc 2 (pot p phi))
      (uno ⊞ esc (((5 ^ m : Nat) : Int)) dosPhiMenosUno) := by
  have hpot : pot p (uno ⊞ dosPhiMenosUno) = esc ((2 : Int) ^ p) (pot p phi) := by
    rw [uno_mas_zeta, pot_esc]
  have hzeta : pot p dosPhiMenosUno
      = esc (((5 ^ m : Nat) : Int)) dosPhiMenosUno := by
    rw [hodd]
    exact pot_zeta_impar m
  have hf := frobenius_mod p hp dosPhiMenosUno
  rw [hpot, hzeta] at hf
  obtain ⟨s, hs⟩ := fermat_nat p 2 hp
  have hdvd : (p : Int) ∣ (2 : Int) ^ p - 2 := by
    have h2 : ((2 : Int) ^ p) = 2 + (p : Int) * (s : Int) := by
      calc (2 : Int) ^ p = ((2 ^ p : Nat) : Int) := (Int.natCast_pow 2 p).symm
        _ = ((2 + p * s : Nat) : Int) := by rw [hs]
        _ = 2 + (p : Int) * (s : Int) := by
              rw [Int.natCast_add, Int.natCast_mul]
              rfl
    rw [h2]
    exact ⟨(s : Int), by omega⟩
  have hcong2 : CongZPhi p (esc ((2 : Int) ^ p) (pot p phi)) (esc 2 (pot p phi)) := by
    have hsub : CongZPhi p (esc ((2 : Int) ^ p - 2) (pot p phi)) cero :=
      cong_esc_cero p _ _ hdvd
    have hsum := cong_cero_mas p (b := esc 2 (pot p phi)) hsub
    have heq : esc ((2 : Int) ^ p - 2) (pot p phi) ⊞ esc 2 (pot p phi)
        = esc ((2 : Int) ^ p) (pot p phi) := by
      rw [← esc_add]
      congr 1
      omega
    rwa [heq] at hsum
  exact cong_trans p _ _ _ (cong_symm p _ _ hcong2) hf

/-! ## 4. Las dos ramas -/

/-- **Rama escindida (`5^m = 1`).**  El lado derecho queda congruente con
`2 phi`, y la cancelacion del `2` lo reduce a `2 phi^p = 2 phi`. -/
theorem cong_rama_escindida (p m : Nat) (h : p ∣ 5 ^ m - 1) :
    CongZPhi p (uno ⊞ esc (((5 ^ m : Nat) : Int)) dosPhiMenosUno) (esc 2 phi) := by
  have h1 : (1 : Nat) ≤ 5 ^ m := Nat.one_le_pow m 5 (by decide)
  obtain ⟨s, hs⟩ := h
  have hs' : (((5 ^ m - 1 : Nat)) : Int) = (p : Int) * (s : Int) := by
    rw [hs, Int.natCast_mul]
  rw [Int.ofNat_sub h1] at hs'
  have hX : (((5 ^ m : Nat)) : Int) = (p : Int) * (s : Int) + 1 := by
    omega
  constructor
  · have he : (uno ⊞ esc (((5 ^ m : Nat)) : Int) dosPhiMenosUno).re
        - (esc 2 phi).re = 1 + (((5 ^ m : Nat)) : Int) * (-1) := by
      simp [mas, esc, uno, phi, dosPhiMenosUno]
    rw [he, hX]
    refine ⟨-(s : Int), ?_⟩
    have hm : (p : Int) * (-(s : Int)) = -((p : Int) * (s : Int)) := by rw [Int.mul_neg]
    rw [hm, Int.mul_neg]
    omega
  · have he : (uno ⊞ esc (((5 ^ m : Nat)) : Int) dosPhiMenosUno).im
        - (esc 2 phi).im = (((5 ^ m : Nat)) : Int) * 2 - 2 := by
      simp [mas, esc, uno, phi, dosPhiMenosUno]
    rw [he, hX]
    exact ⟨2 * (s : Int), by rw [Int.mul_left_comm]; omega⟩

/-- **Rama inerte (`5^m = -1`).**  El lado derecho queda congruente con
`2 (1 - phi)`, que es `2` veces el conjugado de `phi`. -/
theorem cong_rama_inerte (p m : Nat) (h : p ∣ 5 ^ m + 1) :
    CongZPhi p (uno ⊞ esc (((5 ^ m : Nat) : Int)) dosPhiMenosUno) (esc 2 (conj phi)) := by
  obtain ⟨s, hs⟩ := h
  have hs' : (((5 ^ m + 1 : Nat)) : Int) = (p : Int) * (s : Int) := by
    rw [hs, Int.natCast_mul]
  rw [Int.natCast_add] at hs'
  have hX : (((5 ^ m : Nat)) : Int) = (p : Int) * (s : Int) - 1 := by
    omega
  rw [esc_dos_conj]
  constructor
  · have he : (uno ⊞ esc (((5 ^ m : Nat)) : Int) dosPhiMenosUno).re
        - (⟨2, -2⟩ : ZPhi).re = 1 + (((5 ^ m : Nat)) : Int) * (-1) - 2 := by
      simp [mas, esc, uno, dosPhiMenosUno]
    rw [he, hX]
    refine ⟨-(s : Int), ?_⟩
    have hm : (p : Int) * (-(s : Int)) = -((p : Int) * (s : Int)) := by rw [Int.mul_neg]
    rw [hm, Int.mul_neg]
    omega
  · have he : (uno ⊞ esc (((5 ^ m : Nat)) : Int) dosPhiMenosUno).im
        - (⟨2, -2⟩ : ZPhi).im = (((5 ^ m : Nat)) : Int) * 2 + 2 := by
      simp [mas, esc, uno, dosPhiMenosUno]
    rw [he, hX]
    exact ⟨2 * (s : Int), by rw [Int.mul_left_comm]; omega⟩

/-! ## 5. El teorema de las dos ramas -/

/-- **Frobenius sobre `phi`, en las dos ramas.**  Para `p = 2m+1` primo con
`p != 5`,

    phi^(p-1) = 1   o   phi^(p+1) = -1   (mod p).

El signo lo elige `5^m`, que es `+-1` por el criterio de Euler (`cinco_mitad`).
Es la congruencia que H94 no podia probar y que H77 usaba como caja negra. -/
theorem frobenius_ramas (p m : Nat) (hp : Primo p) (h5 : p ≠ 5) (hodd : p = 2 * m + 1) :
    CongZPhi p (pot (2 * m) phi) uno ∨
      CongZPhi p (pot (2 * (m + 1)) phi) (esc (-1) uno) := by
  have hbase := frobenius_dos_phi p m hp hodd
  rcases cinco_mitad p m hp h5 hodd with hcase | hcase
  · left
    have h2 : CongZPhi (2 * m + 1) (esc 2 (pot (2 * m + 1) phi)) (esc 2 phi) := by
      have h := cong_trans p _ _ _ hbase (cong_rama_escindida p m hcase)
      rwa [hodd] at h
    have hcancel := cong_dos_cancel m h2
    have hlhs : pot (2 * m + 1) phi ⊠ (⟨-1, 1⟩ : ZPhi) = pot (2 * m) phi := by
      rw [pot_succ (2 * m), por_assoc, phi_por_inv, por_uno]
    have hstep := cong_por p (pot (2 * m + 1) phi) phi
      (⟨-1, 1⟩ : ZPhi) ⟨-1, 1⟩ (by rwa [hodd]) (FrobeniusZPhiH96.cong_refl p _)
    rw [hlhs, phi_por_inv] at hstep
    exact hstep
  · right
    have h2 : CongZPhi (2 * m + 1) (esc 2 (pot (2 * m + 1) phi)) (esc 2 (conj phi)) := by
      have h := cong_trans p _ _ _ hbase (cong_rama_inerte p m hcase)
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

/-- **La mitad aritmetica del puente de H77.**  Con la disyuncion de Frobenius
y H93, el primo divide a `F_(p-1)` o a `F_(p+1)`. -/
theorem fib_ramas (p m : Nat) (hp : Primo p) (h5 : p ≠ 5) (hodd : p = 2 * m + 1) :
    (p : Int) ∣ fib (2 * m) ∨ (p : Int) ∣ fib (2 * (m + 1)) := by
  rcases frobenius_ramas p m hp h5 hodd with h | h
  · exact Or.inl (fib_de_cong_uno p m h)
  · exact Or.inr (fib_de_cong_menos_uno p (m + 1) h)

/-! ## 6. Testigos: una rama de cada signo -/

/-- `p = 11`: `5` es cuadrado mod `11` (`5^5 = 3125 = 11 * 284 + 1`), la rama
escindida.  `F_10 = 55 = 5 * 11`. -/
theorem testigo_escindido : CongZPhi 11 (pot (2 * 5) phi) uno := by decide

/-- `p = 7`: `5` no es cuadrado mod `7` (`5^3 = 125 = 7 * 18 - 1`), la rama
inerte.  `F_8 = 21 = 3 * 7`. -/
theorem testigo_inerte : CongZPhi 7 (pot (2 * 4) phi) (esc (-1) uno) := by decide

end FrobeniusPhiH97
