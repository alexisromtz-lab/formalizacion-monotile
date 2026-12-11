import FormalizacionMonotile.Topologia.AnatomiaColisionesH76

/-!
  H95: el binomio de una variable — `(1 + x)^n` por dentro del kernel.

  H86 y H87 desarrollaron `(1 + x)^j` solo hasta el termino cuadratico, con el
  error existencial (`pot_desplazado`): para la torre basta con que el resto sea
  un multiplo de `x^2`.  H92--H94 dejaron la mitad aritmetica del puente de H77
  reducida a un unico testigo de congruencia, y ese testigo pide mas: el
  *sueno del novato*

      (1 + x)^p = 1 + x^p  (mod p)

  para `p` primo, que es el binomio completo con sus coeficientes a la vista.

  ## 1. La suma y el coeficiente

  `suma f n` es `f 0 + f 1 + ... + f (n-1)`, una recursion sobre `n` sin
  listas y sin `Finset`.  `escoge n k` es `C(n,k)` por la regla de Pascal: cero
  fuera del triangulo, `1` en los bordes y `escoge n (k+1) + escoge n k` dentro.
  Es el unico coeficiente binomial que este toolchain tiene; `Nat.choose` no
  existe aqui.

  ## 2. La absorcion

  La identidad que hace divisible al coeficiente es la de absorcion,

      (k + 1) C(n+1, k+1) = (n + 1) C(n, k),

  que es `escoge_absorb`.  No se demuestra con cocientes ni con factoriales
  —ninguno de los dos existe— sino por induccion doble en `n` y en `k`,
  reescribiendo con `Nat.mul_add`, `Nat.succ_mul` y la Pascal del propio
  `escoge`.  De ella sale `primo_dvd_escoge`: en un primo, `p` divide a todos
  los coeficientes centrales, porque `p` divide a `k C(p,k)` y no divide a `k`
  cuando `0 < k < p` (Euclides y divisores triviales de `Primo`).

  ## 3. El binomio

  `binomio_uno` es `(1 + x)^n = suma (fun k => C(n,k) x^k) (n+1)`.  El paso
  inductivo no reindexa a mano: saca el primer termino con `suma_shift`,
  aplica Pascal dentro de la suma y usa `suma_mul` para convertir el corrimiento
  `sum C(n,k) x^(k+1)` en `x` multiplicando la suma de nivel `n`.  No hay restas
  de `Nat` en la prueba, y por eso no hay casos de borde truncados.

  ## Lo que este modulo es y lo que no

  Es aritmetica de `Nat` cerrada: el binomio de una variable, la divisibilidad
  de los coeficientes centrales, el teorema pequeno de Fermat y el criterio de
  Euler para `5` a nivel de `Nat` — el `5^m = +-1` que decide si `phi^p` cae en
  `phi` o en `1 - phi`.  Lo que NO se demuestra aqui es el traspaso de la
  congruencia al anillo `Z[phi]/(p)` (`H96`): el sueno del novato en `ZPhi`
  necesita su propia suma sobre el anillo, y esa es la pieza siguiente.
-/

set_option maxHeartbeats 1000000

namespace BinomioUnaVariableH95

open AnatomiaColisionesH76

/-! ## 1. La suma acumulada -/

/-- `suma f n` es `f 0 + f 1 + ... + f (n-1)`; en `n = 0` vale `0`. -/
def suma (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => suma f n + f n

theorem suma_cero (f : Nat → Nat) : suma f 0 = 0 := rfl

theorem suma_succ (f : Nat → Nat) (n : Nat) : suma f (n + 1) = suma f n + f n := rfl

/-- La suma respeta igualdades punto a punto. -/
theorem suma_cong {f g : Nat → Nat} (h : ∀ k, f k = g k) : ∀ n, suma f n = suma g n
  | 0 => rfl
  | n + 1 => by
      show suma f n + f n = suma g n + g n
      rw [suma_cong h n, h n]

/-- Sumar dos funciones es sumar por separado. -/
theorem suma_add (f g : Nat → Nat) : ∀ n,
    suma (fun k => f k + g k) n = suma f n + suma g n
  | 0 => rfl
  | n + 1 => by
      show suma (fun k => f k + g k) n + (f n + g n)
        = (suma f n + f n) + (suma g n + g n)
      rw [suma_add f g n]
      omega

/-- Una constante sale de la suma. -/
theorem suma_mul (c : Nat) (f : Nat → Nat) : ∀ n,
    c * suma f n = suma (fun k => c * f k) n
  | 0 => rfl
  | n + 1 => by
      show c * (suma f n + f n) = suma (fun k => c * f k) n + c * f n
      rw [Nat.mul_add, suma_mul c f n]

/-- **El corrimiento del indice.**  Sacar el primer termino de una suma: el
termino `k = 0` mas la cola corrida es la suma hasta `n + 1`.  No se usa resta,
que es lo que permite encadenarlo en el paso del binomio. -/
theorem suma_shift (f : Nat → Nat) : ∀ n,
    f 0 + suma (fun k => f (k + 1)) n = suma f (n + 1)
  | 0 => by
      show f 0 + 0 = 0 + f 0
      omega
  | n + 1 => by
      show f 0 + (suma (fun k => f (k + 1)) n + f (n + 1))
        = suma f (n + 1) + f (n + 1)
      rw [← Nat.add_assoc, suma_shift f n]

/-! ## 2. El coeficiente binomial -/

/-- El coeficiente `C(n,k)` por Pascal: cero fuera del triangulo y la suma de
los dos de arriba dentro. -/
def escoge : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => escoge n (k + 1) + escoge n k

theorem escoge_cero (n : Nat) : escoge n 0 = 1 := by
  cases n <;> rfl

/-- **Pascal**, en la forma que usa el paso inductivo. -/
theorem escoge_pascal (n k : Nat) :
    escoge (n + 1) (k + 1) = escoge n (k + 1) + escoge n k := by
  show escoge (n + 1) (k + 1) = escoge n (k + 1) + escoge n k
  rfl

/-- Fuera del triangulo el coeficiente se anula. -/
theorem escoge_mas_alla (n k : Nat) (h : n < k) : escoge n k = 0 := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => exact absurd h (Nat.lt_irrefl 0)
      | succ k => rfl
  | succ n ih =>
      cases k with
      | zero => exact absurd h (Nat.not_lt_zero (n + 1))
      | succ k =>
          have hnk : n < k := Nat.lt_of_succ_lt_succ h
          show escoge n (k + 1) + escoge n k = 0
          rw [ih (k + 1) (Nat.lt_succ_of_lt hnk), ih k hnk]

/-- La diagonal siempre vale `1`: `C(n,n) = 1`. -/
theorem escoge_diag (n : Nat) : escoge n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show escoge n (n + 1) + escoge n n = 1
      rw [escoge_mas_alla n (n + 1) (Nat.lt_succ_self n), ih]

/-- El segundo coeficiente es el indice: `C(n,1) = n`. -/
theorem escoge_uno (n : Nat) : escoge n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show escoge n 1 + escoge n 0 = n + 1
      rw [ih, escoge_cero]

/-- **La absorcion.**  `(k+1) C(n+1,k+1) = (n+1) C(n,k)`.  Es la identidad que
hace divisible al coeficiente central de un primo, y se demuestra por induccion
en `n` con `k` generalizado, usando solo distributividad y Pascal. -/
theorem escoge_absorb : ∀ (n k : Nat),
    (k + 1) * escoge (n + 1) (k + 1) = (n + 1) * escoge n k
  | 0, 0 => rfl
  | 0, k + 1 => by
      show (k + 2) * (escoge 0 (k + 2) + escoge 0 (k + 1)) = 1 * escoge 0 (k + 1)
      rw [escoge_mas_alla 0 (k + 2) (Nat.succ_pos (k + 1)),
        escoge_mas_alla 0 (k + 1) (Nat.succ_pos k)]
      rw [Nat.add_zero, Nat.mul_zero, Nat.one_mul]
  | n + 1, 0 => by
      show 1 * escoge (n + 2) 1 = (n + 2) * escoge (n + 1) 0
      rw [Nat.one_mul, escoge_uno, escoge_cero, Nat.mul_one]
  | n + 1, k + 1 => by
      show (k + 2) * (escoge (n + 1) (k + 2) + escoge (n + 1) (k + 1))
        = (n + 2) * escoge (n + 1) (k + 1)
      rw [Nat.mul_add, escoge_absorb n (k + 1)]
      rw [show (k + 2) * escoge (n + 1) (k + 1)
            = (k + 1) * escoge (n + 1) (k + 1) + escoge (n + 1) (k + 1) from by
              rw [← Nat.succ_mul]]
      rw [escoge_absorb n k]
      rw [← Nat.add_assoc, ← Nat.mul_add, ← escoge_pascal n k, ← Nat.succ_mul]

/-- **El coeficiente central de un primo es divisible por el primo.**  `p`
divide a `k C(p,k)` por absorcion; no divide a `k` porque `0 < k < p` y los
divisores de un primo son triviales; Euclides separa. -/
theorem primo_dvd_escoge (p k : Nat) (hp : Primo p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ escoge p k := by
  have hp1 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
  have habs : k * escoge p k = p * escoge (p - 1) (k - 1) := by
    have h := escoge_absorb (p - 1) (k - 1)
    have hk : k - 1 + 1 = k := by omega
    have hp' : p - 1 + 1 = p := by omega
    rw [hk, hp'] at h
    exact h
  have hdvd : p ∣ k * escoge p k := ⟨escoge (p - 1) (k - 1), habs⟩
  rcases primo_dvd_mul p k (escoge p k) hp hdvd with hk | hc
  · have hle : p ≤ k := Nat.le_of_dvd hk0 hk
    omega
  · exact hc

/-! ## 3. El binomio de una variable -/

/-- **El binomio de una variable.**  `(1 + x)^n` es la suma de los `C(n,k) x^k`.
El paso inductivo saca el primer termino con `suma_shift`, mete Pascal dentro de
la suma, convierte el corrimiento en un factor `x` con `suma_mul` y cierra con
`a + x a = a (1 + x)`. -/
theorem binomio_uno (n : Nat) (x : Nat) :
    suma (fun k => escoge n k * x ^ k) (n + 1) = (1 + x) ^ n := by
  induction n with
  | zero =>
      show suma (fun k => escoge 0 k * x ^ k) (0 + 1) = (1 + x) ^ 0
      show 0 + escoge 0 0 * x ^ 0 = 1
      rw [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
      rfl
  | succ n ih =>
      show suma (fun k => escoge (n + 1) k * x ^ k) (n + 1 + 1) = (1 + x) ^ (n + 1)
      have hshift : escoge (n + 1) 0 * x ^ 0
          + suma (fun k => escoge (n + 1) (k + 1) * x ^ (k + 1)) (n + 1)
          = suma (fun k => escoge (n + 1) k * x ^ k) (n + 1 + 1) :=
        suma_shift (fun k => escoge (n + 1) k * x ^ k) (n + 1)
      have hsplit : suma (fun k => escoge (n + 1) (k + 1) * x ^ (k + 1)) (n + 1)
          = suma (fun k => escoge n (k + 1) * x ^ (k + 1)
              + escoge n k * x ^ (k + 1)) (n + 1) :=
        suma_cong (fun k => by rw [escoge_pascal, Nat.add_mul]) (n + 1)
      have hsum : suma (fun k => escoge n (k + 1) * x ^ (k + 1)
            + escoge n k * x ^ (k + 1)) (n + 1)
          = suma (fun k => escoge n (k + 1) * x ^ (k + 1)) (n + 1)
            + suma (fun k => escoge n k * x ^ (k + 1)) (n + 1) :=
        suma_add _ _ (n + 1)
      have hzero : escoge n (n + 1) * x ^ (n + 1) = 0 := by
        rw [escoge_mas_alla n (n + 1) (Nat.lt_succ_self n), Nat.zero_mul]
      have hA :
          1 + suma (fun k => escoge n (k + 1) * x ^ (k + 1)) (n + 1)
            = (1 + x) ^ n := by
        have h := suma_shift (fun k => escoge n k * x ^ k) (n + 1)
        have h0 : escoge n 0 * x ^ 0 = 1 := by
          rw [escoge_cero, Nat.pow_zero, Nat.mul_one]
        rw [h0] at h
        have hs : suma (fun k => escoge n k * x ^ k) (n + 1 + 1) = (1 + x) ^ n := by
          rw [suma_succ, ih, hzero, Nat.add_zero]
        rw [hs] at h
        exact h
      have hB :
          suma (fun k => escoge n k * x ^ (k + 1)) (n + 1)
            = x * (1 + x) ^ n := by
        have hpt : ∀ k, x * (escoge n k * x ^ k) = escoge n k * x ^ (k + 1) := by
          intro k
          rw [Nat.pow_succ, Nat.mul_left_comm x (escoge n k) (x ^ k),
            Nat.mul_comm x (x ^ k)]
        rw [← suma_cong hpt (n + 1),
          ← suma_mul x (fun k => escoge n k * x ^ k) (n + 1), ih]
      rw [← hshift, escoge_cero, Nat.pow_zero, Nat.mul_one, hsplit, hsum,
        ← Nat.add_assoc, hA, hB, Nat.pow_succ, Nat.mul_add, Nat.mul_one,
        Nat.mul_comm ((1 + x) ^ n) x]

/-! ## 4. La suma que divisa: terminos todos multiplos -/

/-- Si cada termino hasta `n` es multiplo de `p`, la suma tambien lo es. -/
theorem dvd_suma (p : Nat) (f : Nat → Nat) :
    ∀ n, (∀ k, k < n → p ∣ f k) → p ∣ suma f n
  | 0, _ => Nat.dvd_zero p
  | n + 1, h => by
      show p ∣ suma f n + f n
      exact Nat.dvd_add (dvd_suma p f n (fun k hk => h k (Nat.lt_succ_of_lt hk)))
        (h n (Nat.lt_succ_self n))

/-! ## 5. El sueno del novato -/

/-- **El sueno del novato.**  Para `p` primo, `(1 + x)^p = 1 + x^p + p * s`.  Es
el binomio completo: el primer termino es `1`, el ultimo `x^p` y los `p - 1`
centrales son multiplos de `p` por `primo_dvd_escoge`.  Este es el unico sitio
donde el binomio de una variable se usa entero. -/
theorem binomio_mod (p x : Nat) (hp : Primo p) :
    ∃ s, (1 + x) ^ p = 1 + x ^ p + p * s := by
  have hp1 : 1 < p := hp.1
  have hsplit1 : 1 + suma (fun k => escoge p (k + 1) * x ^ (k + 1)) p
      = suma (fun k => escoge p k * x ^ k) (p + 1) := by
    have h := suma_shift (fun k => escoge p k * x ^ k) p
    have h0 : escoge p 0 * x ^ 0 = 1 := by
      rw [escoge_cero, Nat.pow_zero, Nat.mul_one]
    rw [h0] at h
    exact h
  have hsplit2 : suma (fun k => escoge p (k + 1) * x ^ (k + 1)) p
      = suma (fun k => escoge p (k + 1) * x ^ (k + 1)) (p - 1) + x ^ p := by
    have hp' : p - 1 + 1 = p := by omega
    have h := suma_succ (fun k => escoge p (k + 1) * x ^ (k + 1)) (p - 1)
    rw [hp'] at h
    rw [h]
    congr 1
    rw [escoge_diag, Nat.one_mul]
  have hdvd : p ∣ suma (fun k => escoge p (k + 1) * x ^ (k + 1)) (p - 1) := by
    apply dvd_suma p _ (p - 1)
    intro k hk
    have h0 : 0 < k + 1 := Nat.succ_pos k
    have hlt : k + 1 < p := by omega
    exact Nat.dvd_trans (primo_dvd_escoge p (k + 1) hp h0 hlt)
      (Nat.dvd_mul_right (escoge p (k + 1)) (x ^ (k + 1)))
  rcases hdvd with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  rw [← binomio_uno p x, ← hsplit1, hsplit2, hs]
  rw [Nat.add_comm (p * s) (x ^ p), Nat.add_assoc]

/-! ## 6. Fermat pequeno -/

/-- **El teorema pequeno de Fermat** a nivel de `Nat`: `a^p = a + p * s`.  Se
induce en `a` aplicando el sueno del novato a `x = a`. -/
theorem fermat_nat (p a : Nat) (hp : Primo p) : ∃ s, a ^ p = a + p * s := by
  induction a with
  | zero =>
      refine ⟨0, ?_⟩
      rw [Nat.zero_pow (Nat.lt_trans Nat.zero_lt_one hp.1), Nat.mul_zero, Nat.add_zero]
  | succ a ih =>
      rcases ih with ⟨s, hs⟩
      rcases binomio_mod p a hp with ⟨t, ht⟩
      refine ⟨t + s, ?_⟩
      rw [Nat.add_comm 1 a] at ht
      rw [ht, hs, Nat.mul_add]
      omega

/-! ## 7. La mitad aurea: el criterio de Euler para 5 -/

/-- `(Y+1)^2 = Y (Y+2) + 1`, en la forma que evita toda resta. -/
theorem succ_cuad (Y : Nat) : (Y + 1) * (Y + 1) = Y * ((Y + 1) + 1) + 1 := by
  rw [Nat.mul_succ, Nat.succ_mul, Nat.mul_succ, Nat.mul_succ]
  omega

/-- La diferencia de cuadrados sin resta: `X^2 - 1 = (X - 1)(X + 1)` para
`1 ≤ X`. -/
theorem cuad_menos_uno (X : Nat) (hX : 1 ≤ X) :
    X * X - 1 = (X - 1) * (X + 1) := by
  have hX' : X - 1 + 1 = X := Nat.sub_add_cancel hX
  have key : (X - 1 + 1) * (X - 1 + 1) = (X - 1) * ((X - 1 + 1) + 1) + 1 :=
    succ_cuad (X - 1)
  rw [hX'] at key
  exact Nat.sub_eq_of_eq_add key

/-- **El criterio de Euler para `5`.**  Si `p` es primo impar distinto de `5`,
`5^p = 5 + p s` y `p = 2m + 1`, entonces `p` divide a `5^m - 1` o a
`5^m + 1`: el `5^m` cae en `±1`, que es lo que decide si `phi^p` es `phi` o
`1 - phi`.  El caso `p = 5` se excluye porque ahi `5^2 = 25` no es `±1`. -/
theorem cinco_mitad (p m : Nat) (hp : Primo p) (h5 : p ≠ 5) (hodd : p = 2 * m + 1) :
    p ∣ 5 ^ m - 1 ∨ p ∣ 5 ^ m + 1 := by
  have hpow : 5 ^ (2 * m + 1) = 5 * (5 ^ m) ^ 2 := by
    rw [Nat.pow_succ, Nat.two_mul, Nat.pow_add, ← Nat.pow_two]
    rw [Nat.mul_comm]
  rcases fermat_nat p 5 hp with ⟨s, hs⟩
  have hfive : 5 * (5 ^ m) ^ 2 = 5 + p * s := by
    rw [← hpow, ← hodd]
    exact hs
  have hps : 5 * ((5 ^ m) ^ 2 - 1) = p * s := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, hfive]
    exact Nat.add_sub_cancel_left 5 (p * s)
  have hdvd : p ∣ 5 * ((5 ^ m) ^ 2 - 1) := ⟨s, hps⟩
  rcases primo_dvd_mul p 5 ((5 ^ m) ^ 2 - 1) hp hdvd with hd5 | hd
  · have hdiv5 : p = 1 ∨ p = 5 := by
      have hp1 : 1 < p := hp.1
      have hle : p ≤ 5 := Nat.le_of_dvd (by omega) hd5
      rcases Nat.lt_or_ge p 3 with h3 | h3
      · have hp3 : p = 2 := by omega
        rw [hp3] at hd5
        exact absurd hd5 (by decide)
      rcases Nat.lt_or_ge p 5 with h5' | h5'
      · rcases Nat.lt_or_ge p 4 with h4 | h4
        · have hp4 : p = 3 := by omega
          rw [hp4] at hd5
          exact absurd hd5 (by decide)
        · have hp5 : p = 4 := by omega
          rw [hp5] at hd5
          exact absurd hd5 (by decide)
      · exact Or.inr (by omega)
    rcases hdiv5 with h1 | h5p
    · exact Or.inl ⟨5 ^ m - 1, by rw [h1, Nat.one_mul]⟩
    · exact absurd h5p h5
  · have hfac : (5 ^ m) ^ 2 - 1 = (5 ^ m - 1) * (5 ^ m + 1) := by
      have hle : 1 ≤ 5 ^ m := Nat.one_le_pow m 5 (by omega)
      rw [Nat.pow_two]
      exact cuad_menos_uno (5 ^ m) hle
    rw [hfac] at hd
    exact primo_dvd_mul p (5 ^ m - 1) (5 ^ m + 1) hp hd

/-! ## 8. Testigos numericos -/

example : escoge 7 3 = 35 := by decide

example : escoge 6 2 = 15 := by decide

example : (1 + 2) ^ 7 = 1 + 2 ^ 7 + 7 * 294 := by decide

example : 7 ∣ 5 ^ 3 + 1 := by decide

example : ¬ (7 ∣ 5 ^ 3 - 1) := by decide

example : 7 ∣ 2 ^ 7 - 2 := by decide

end BinomioUnaVariableH95
