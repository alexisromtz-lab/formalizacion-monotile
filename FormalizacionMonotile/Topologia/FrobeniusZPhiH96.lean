import FormalizacionMonotile.Topologia.LevantamientoBinomialH86
import FormalizacionMonotile.Topologia.BinomioUnaVariableH95

/-!
  H96: el sueno del novato dentro del anillo — Frobenius en `Z[phi]`.

  H95 cerro el binomio en `Nat`: `(1 + x)^p = 1 + x^p + p s` para `p` primo,
  con los coeficientes centrales divisibles por `p`.  El puente de H77 no vive
  en `Nat`, vive en `Z[phi]/(q)`, asi que hace falta la misma identidad dentro
  del anillo:

      (1 + x)^p = 1 + x^p  (mod p)

  y esa es la unica pieza que este modulo anade.

  ## 1. La suma en el anillo

  `sumaZ f n` es `f 0 + ... + f (n-1)` en `ZPhi`, con la misma recursion que
  `suma` en `Nat`.  Las leyes que necesita el binomio son cuatro: que la suma
  respete igualdades (`sumaZ_cong`), que sume por separado (`sumaZ_add`), que
  se pueda sacar el primer termino (`sumaZ_shift`) y que un factor comun a la
  derecha salga de la suma (`sumaZ_por`).  Todas se prueban por induccion con
  `mas_ac`, que es `zphi` sin la parte de productos: solo reordena sumas.

  ## 2. El binomio en el anillo

  `binomio_Z` es

      (1 + x)^n = sumaZ (fun k => C(n,k) x^k) (n+1),

  la misma induccion que `binomio_uno` pero con `esc (C(n,k))` en vez de un
  factor `Nat`.  El unico punto nuevo es que la suma escalar
  `esc (C(n,k+1) + C(n,k))` hay que partirla en dos, y eso es `esc_mas` para la
  suma de escalares (`esc_add`) y Pascal para los coeficientes.

  ## 3. Frobenius

  Para `p` primo, `pot p (1 + x) = 1 + pot p x` modulo `p`: los terminos
  centrales del binomio llevan `esc (C(p,k))` con `p | C(p,k)`, y un multiplo
  escalar de `p` es congruente con cero (`cong_esc_cero`).  El resultado es la
  congruencia que H77 usaba como caja negra: alli se necesitaba
  `phi^(2p) = 1 + phi^p`, y aqui queda `(1 + phi)^p = 1 + phi^p` con
  `1 + phi = phi^2`.

  ## Lo que este modulo es y lo que no

  Es el traspaso exacto de H95 al anillo, con la congruencia `CongZPhi` de H86.
  Lo que NO se demuestra aqui es el ultimo paso de H77 — de
  `(1 + phi)^p = 1 + phi^p` a `phi^(p-1) = 1` o `phi^(p+1) = 1` — porque ese
  paso usa `zeta = 2 phi - 1`, `zeta^2 = 5` y la cancelacion del `2` con `p`
  impar; esa es la pieza H97.
-/

set_option maxHeartbeats 1000000

namespace FrobeniusZPhiH96

open LevantamientoBinomialH86 BinomioUnaVariableH95 AnatomiaColisionesH76

/-! ## 1. La suma en el anillo -/

/-- `sumaZ f n` es `f 0 + ... + f (n-1)` en `ZPhi`; en `n = 0` vale `cero`. -/
def sumaZ (f : Nat → ZPhi) : Nat → ZPhi
  | 0 => cero
  | n + 1 => sumaZ f n ⊞ f n

theorem sumaZ_cero (f : Nat → ZPhi) : sumaZ f 0 = cero := rfl

theorem sumaZ_succ (f : Nat → ZPhi) (n : Nat) : sumaZ f (n + 1) = sumaZ f n ⊞ f n := rfl

/-- La suma respeta igualdades punto a punto. -/
theorem sumaZ_cong {f g : Nat → ZPhi} (h : ∀ k, f k = g k) : ∀ n, sumaZ f n = sumaZ g n
  | 0 => rfl
  | n + 1 => by
      show sumaZ f n ⊞ f n = sumaZ g n ⊞ g n
      rw [sumaZ_cong h n, h n]

/-- Sumar dos funciones es sumar por separado. -/
theorem sumaZ_add (f g : Nat → ZPhi) : ∀ n,
    sumaZ (fun k => f k ⊞ g k) n = sumaZ f n ⊞ sumaZ g n
  | 0 => by
      show cero = cero ⊞ cero
      rw [mas_cero]
  | n + 1 => by
      show sumaZ (fun k => f k ⊞ g k) n ⊞ (f n ⊞ g n)
        = (sumaZ f n ⊞ f n) ⊞ (sumaZ g n ⊞ g n)
      rw [sumaZ_add f g n]
      mas_ac

/-- Sacar el primer termino de la suma, sin restas. -/
theorem sumaZ_shift (f : Nat → ZPhi) : ∀ n,
    f 0 ⊞ sumaZ (fun k => f (k + 1)) n = sumaZ f (n + 1)
  | 0 => by
      show f 0 ⊞ cero = cero ⊞ f 0
      mas_ac
  | n + 1 => by
      show f 0 ⊞ (sumaZ (fun k => f (k + 1)) n ⊞ f (n + 1))
        = sumaZ f (n + 1) ⊞ f (n + 1)
      rw [← mas_assoc, sumaZ_shift f n]

/-- Un factor comun a la derecha sale de la suma. -/
theorem sumaZ_por (f : Nat → ZPhi) (x : ZPhi) : ∀ n,
    sumaZ (fun k => f k ⊠ x) n = sumaZ f n ⊠ x
  | 0 => by
      show cero = cero ⊠ x
      rw [cero_por]
  | n + 1 => by
      show sumaZ (fun k => f k ⊠ x) n ⊞ (f n ⊠ x) = (sumaZ f n ⊞ f n) ⊠ x
      rw [sumaZ_por f x n, mas_por]

/-- La multiplicacion escalar reparte la suma de escalares. -/
theorem esc_add (m n : Int) (z : ZPhi) : esc (m + n) z = esc m z ⊞ esc n z := by
  zphi

/-! ## 2. El binomio en el anillo -/

/-- **El binomio de una variable en `ZPhi`.**  `(1 + x)^n` es la suma de los
`C(n,k) x^k` con coeficientes enteros.  Se prueba por la misma induccion que
`binomio_uno`; el unico cambio es repartir la suma de escalares con `esc_add`
y la de terminos con `sumaZ_add`. -/
theorem binomio_Z (n : Nat) (x : ZPhi) :
    pot n (uno ⊞ x) = sumaZ (fun k => esc (↑(escoge n k)) (pot k x)) (n + 1) := by
  induction n with
  | zero =>
      show uno = cero ⊞ esc (↑(escoge 0 0)) (pot 0 x)
      rw [escoge_cero]
      show uno = cero ⊞ esc 1 uno
      rw [cero_mas]
      rfl
  | succ n ih =>
      show pot (n + 1) (uno ⊞ x)
        = sumaZ (fun k => esc (↑(escoge (n + 1) k)) (pot k x)) (n + 2)
      have h0 : esc (↑(escoge (n + 1) 0)) (pot 0 x) = uno := by
        rw [escoge_cero]
        rfl
      have hshift : uno
          ⊞ sumaZ (fun k => esc (↑(escoge (n + 1) (k + 1))) (pot (k + 1) x)) (n + 1)
          = sumaZ (fun k => esc (↑(escoge (n + 1) k)) (pot k x)) (n + 2) := by
        have h := sumaZ_shift (fun k => esc (↑(escoge (n + 1) k)) (pot k x)) (n + 1)
        rw [h0] at h
        exact h
      have hsplit : sumaZ (fun k => esc (↑(escoge (n + 1) (k + 1))) (pot (k + 1) x))
            (n + 1)
          = sumaZ (fun k => esc (↑(escoge n (k + 1))) (pot (k + 1) x)
              ⊞ esc (↑(escoge n k)) (pot (k + 1) x)) (n + 1) := by
        apply sumaZ_cong
        intro k
        rw [escoge_pascal, Int.natCast_add, esc_add]
      have hsum : sumaZ (fun k => esc (↑(escoge n (k + 1))) (pot (k + 1) x)
            ⊞ esc (↑(escoge n k)) (pot (k + 1) x)) (n + 1)
          = sumaZ (fun k => esc (↑(escoge n (k + 1))) (pot (k + 1) x)) (n + 1)
            ⊞ sumaZ (fun k => esc (↑(escoge n k)) (pot (k + 1) x)) (n + 1) :=
        sumaZ_add _ _ (n + 1)
      have hAZ : uno
          ⊞ sumaZ (fun k => esc (↑(escoge n (k + 1))) (pot (k + 1) x)) (n + 1)
          = pot n (uno ⊞ x) := by
        have h := sumaZ_shift (fun k => esc (↑(escoge n k)) (pot k x)) (n + 1)
        have h0' : esc (↑(escoge n 0)) (pot 0 x) = uno := by
          rw [escoge_cero]
          rfl
        rw [h0'] at h
        have hz : esc (↑(escoge n (n + 1))) (pot (n + 1) x) = cero := by
          rw [escoge_mas_alla n (n + 1) (Nat.lt_succ_self n)]
          show esc 0 (pot (n + 1) x) = cero
          rw [esc_cero]
        have hg : sumaZ (fun k => esc (↑(escoge n k)) (pot k x)) (n + 1 + 1)
            = pot n (uno ⊞ x) := by
          rw [sumaZ_succ, ih, hz, mas_cero]
        rw [hg] at h
        exact h
      have hBZ : sumaZ (fun k => esc (↑(escoge n k)) (pot (k + 1) x)) (n + 1)
          = pot n (uno ⊞ x) ⊠ x := by
        have hpt : ∀ k, esc (↑(escoge n k)) (pot (k + 1) x)
            = esc (↑(escoge n k)) (pot k x) ⊠ x := by
          intro k
          show esc (↑(escoge n k)) (pot k x ⊠ x) = esc (↑(escoge n k)) (pot k x) ⊠ x
          rw [esc_por]
        rw [sumaZ_cong hpt (n + 1),
          sumaZ_por (fun k => esc (↑(escoge n k)) (pot k x)) x (n + 1), ih]
      have hR : sumaZ (fun k => esc (↑(escoge (n + 1) k)) (pot k x)) (n + 2)
          = uno ⊞ (sumaZ (fun k => esc (↑(escoge n (k + 1))) (pot (k + 1) x)) (n + 1)
              ⊞ sumaZ (fun k => esc (↑(escoge n k)) (pot (k + 1) x)) (n + 1)) := by
        rw [← hshift, hsplit, hsum]
      rw [pot_succ, hR, ← mas_assoc, hAZ, hBZ, por_mas, por_uno]

/-! ## 3. La congruencia como relacion -/

/-- Todo es congruente consigo mismo. -/
theorem cong_refl (m : Nat) (x : ZPhi) : CongZPhi m x x := by
  refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · show x.re - x.re = (m : Int) * 0
    omega
  · show x.im - x.im = (m : Int) * 0
    omega

/-- La congruencia es compatible con la suma. -/
theorem cong_mas (m : Nat) {a a' b b' : ZPhi}
    (h1 : CongZPhi m a a') (h2 : CongZPhi m b b') :
    CongZPhi m (a ⊞ b) (a' ⊞ b') := by
  obtain ⟨ha1, ha2⟩ := h1
  obtain ⟨hb1, hb2⟩ := h2
  obtain ⟨c1, hc1⟩ := ha1
  obtain ⟨c2, hc2⟩ := hb1
  obtain ⟨d1, hd1⟩ := ha2
  obtain ⟨d2, hd2⟩ := hb2
  refine ⟨⟨c1 + c2, ?_⟩, ⟨d1 + d2, ?_⟩⟩
  · have h : (a ⊞ b).re - (a' ⊞ b').re = (a.re - a'.re) + (b.re - b'.re) := by
      simp only [mas]
      omega
    rw [h, hc1, hc2, Int.mul_add]
  · have h : (a ⊞ b).im - (a' ⊞ b').im = (a.im - a'.im) + (b.im - b'.im) := by
      simp only [mas]
      omega
    rw [h, hd1, hd2, Int.mul_add]

/-- Sumar algo congruente con cero no cambia la clase. -/
theorem cong_cero_mas (m : Nat) {a b : ZPhi} (h : CongZPhi m a cero) :
    CongZPhi m (a ⊞ b) b := by
  obtain ⟨ha1, ha2⟩ := h
  refine ⟨?_, ?_⟩
  · have h1 : (a ⊞ b).re - b.re = a.re - cero.re := by
      simp only [mas, cero]
      omega
    rw [h1]
    exact ha1
  · have h2 : (a ⊞ b).im - b.im = a.im - cero.im := by
      simp only [mas, cero]
      omega
    rw [h2]
    exact ha2

/-- Si cada termino hasta `n` es congruente con cero, la suma tambien. -/
theorem cong_sumaZ_cero (m : Nat) (f : Nat → ZPhi) :
    ∀ n, (∀ k, k < n → CongZPhi m (f k) cero) → CongZPhi m (sumaZ f n) cero
  | 0, _ => by
      refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩
      · show (cero : ZPhi).re - cero.re = (m : Int) * 0
        simp only [cero]
        omega
      · show (cero : ZPhi).im - cero.im = (m : Int) * 0
        simp only [cero]
        omega
  | n + 1, h => by
      show CongZPhi m (sumaZ f n ⊞ f n) cero
      have h1 := cong_sumaZ_cero m f n (fun k hk => h k (Nat.lt_succ_of_lt hk))
      have h2 := h n (Nat.lt_succ_self n)
      have h3 := cong_mas m h1 h2
      -- `h3 : CongZPhi m (sumaZ f n ⊞ f n) (cero ⊞ cero)`
      have hz : (cero : ZPhi) ⊞ cero = cero := by
        rw [cero_mas]
      rw [hz] at h3
      exact h3

/-! ## 4. Frobenius -/

/-- De una divisibilidad en `Nat` se pasa a `Int` por la coercion. -/
theorem int_dvd_coe (n k : Nat) (h : n ∣ k) : (n : Int) ∣ (k : Int) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨(c : Int), by rw [hc, Int.natCast_mul]⟩

/-- **Frobenius en `Z[phi]`.**  Para `p` primo, `(1 + x)^p = 1 + x^p` modulo
`p`.  Es el traspaso literal de `binomio_mod` a la suma del anillo: los `p - 1`
terminos centrales llevan `esc (C(p,k))` con `p | C(p,k)`, y por tanto son
congruentes con cero. -/
theorem frobenius_mod (p : Nat) (hp : Primo p) (x : ZPhi) :
    CongZPhi p (pot p (uno ⊞ x)) (uno ⊞ pot p x) := by
  have hp1 : 1 < p := hp.1
  have hsplit1 : uno ⊞ sumaZ (fun k => esc (↑(escoge p (k + 1))) (pot (k + 1) x)) p
      = sumaZ (fun k => esc (↑(escoge p k)) (pot k x)) (p + 1) := by
    have h := sumaZ_shift (fun k => esc (↑(escoge p k)) (pot k x)) p
    have h0 : esc (↑(escoge p 0)) (pot 0 x) = uno := by
      rw [escoge_cero]
      rfl
    rw [h0] at h
    exact h
  have hsplit2 : sumaZ (fun k => esc (↑(escoge p (k + 1))) (pot (k + 1) x)) p
      = sumaZ (fun k => esc (↑(escoge p (k + 1))) (pot (k + 1) x)) (p - 1) ⊞ pot p x := by
    have hp' : p - 1 + 1 = p := by omega
    have h := sumaZ_succ (fun k => esc (↑(escoge p (k + 1))) (pot (k + 1) x)) (p - 1)
    rw [hp'] at h
    rw [h]
    congr 1
    rw [escoge_diag]
    show esc 1 (pot p x) = pot p x
    rw [esc_uno]
  have hm : CongZPhi p
      (sumaZ (fun k => esc (↑(escoge p (k + 1))) (pot (k + 1) x)) (p - 1)) cero := by
    apply cong_sumaZ_cero p _ (p - 1)
    intro k hk
    have h0 : 0 < k + 1 := Nat.succ_pos k
    have hlt : k + 1 < p := by omega
    exact cong_esc_cero p (↑(escoge p (k + 1))) (pot (k + 1) x)
      (int_dvd_coe p (escoge p (k + 1)) (primo_dvd_escoge p (k + 1) hp h0 hlt))
  rw [binomio_Z p x, ← hsplit1, hsplit2]
  exact cong_mas p (cong_refl p uno) (cong_cero_mas p hm)

/-- La relacion que define al anillo: `phi^2 = phi + 1`. -/
theorem cuad_phi : cuad phi = uno ⊞ phi := by decide

/-- **Frobenius en el generador.**  `(phi^2)^p = 1 + phi^p` modulo `p`, que es
la forma en que H77 usa la congruencia: `phi^2 = 1 + phi` y el lado izquierdo
es `phi^(2p)`. -/
theorem frobenius_phi (p : Nat) (hp : Primo p) :
    CongZPhi p (pot p (cuad phi)) (uno ⊞ pot p phi) := by
  have h := frobenius_mod p hp phi
  rwa [← cuad_phi] at h

/-! ## 5. Testigos numericos -/

example : (escoge 5 2 : Nat) = 10 := by decide

example : (cuad phi).re = 1 ∧ (cuad phi).im = 1 := by decide

end FrobeniusZPhiH96
