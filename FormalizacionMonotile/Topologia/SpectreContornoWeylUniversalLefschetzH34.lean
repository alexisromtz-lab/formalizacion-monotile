import FormalizacionMonotile.Topologia.WeylA2DihedroD12PoincareH33

/-!
# SpectreContornoWeylUniversalLefschetzH34

H33 cerro la accion de `D12` sobre `Z[zeta12]`, la capa unitaria, `W(A2) = S3`
y la dualidad de Poincare en los cinco complejos del repositorio.  H34 sube
esas instancias a identidades **universales** y cierra el contorno del Spectre:

* **Alternancia de Weyl universal.**  La altura `P(m) = m1 m2 (m1 + m2)` cambia
  de signo bajo las dos reflexiones simples `s1, s2`, es invariante bajo
  `s1 s2` y `s2 s1` y vuelve a cambiar de signo bajo `s1 s2 s1 = s2 s1 s2`.
  La forma cuadratica `Q(m) = m1^2 + m1 m2 + m2^2` es invariante bajo los seis
  elementos de `W(A2)`.
* **Universalidad aritmetica.**  El indice de Dynkin y la anomalia cubica de
  `A2` dejan de depender de la ventana de pesos:
  `12 * indiceDynkin p q = weylDim p q * casimir3 p q` y
  `120 * anomaliaCubicaA2 p q = 2 * weylDim p q * (p-q) * (p+2q+3) * (2p+q+3)`
  para todo `p, q : Int`.  La prueba es exacta y constructiva: `3`, `5`, `8` y
  luego `120` dividen el numerador, y `24` divide `denWeyl * casimir3`, de donde
  sale el `12` del indice.
* **Descomposicion en subredes.**  `Z[zeta12] = Lambda_par + Lambda_impar` con
  `Lambda_par = {(a,0,c,0)}` y `Lambda_impar = {(0,b,0,d)}`; en ambas la norma
  ciclotomica es un cuadrado, `N = Q^2`.
* **Contorno del Spectre.**  Las `14` aristas del contorno son exactamente
  unitarias, suman `(0,0,0,0)`, usan `12` direcciones distintas y el conjunto
  de direcciones es invariante bajo los `24` elementos de `D12`.
* **Lefschetz combinatorio general.**  Para listas arbitrarias de vertices,
  aristas y caras y una aplicacion que conmuta con la estructura, el numero de
  Lefschetz `t0 - t1 + t2` coincide con `chi(Fix) = |Fix0| - |Fix1| + |Fix2|`;
  los puntos fijos forman un subcomplejo.  Se instancia en el `12`-gono y en el
  contorno del Spectre.

Todo es aritmetica exacta sobre `Int`; sin `sorry`, sin `native_decide`, sin
Mathlib y sin axiomas propios.
-/

namespace SpectreContornoWeylUniversalLefschetzH34

set_option maxRecDepth 100000

open AnomaliaCubicaHodgeNormaZ12H32
open WeylCasimirA2H28
open IndiceDynkinEulerA2H30
open WeylA2DihedroD12PoincareH33

/-! ## 1. Alternancia de Weyl universal -/

/-- Altura de un peso de `A2`: `P(m1,m2) = m1 * m2 * (m1 + m2)`. -/
def altura (m : Int × Int) : Int := m.1 * m.2 * (m.1 + m.2)

/-- **`s1` invierte la altura.** -/
theorem altura_s1 (m : Int × Int) : altura (s1 m) = - altura m := by
  obtain ⟨a, b⟩ := m
  unfold altura s1
  grind

/-- **`s2` invierte la altura.** -/
theorem altura_s2 (m : Int × Int) : altura (s2 m) = - altura m := by
  obtain ⟨a, b⟩ := m
  unfold altura s2
  grind

/-- **`s1 s2` conserva la altura.** -/
theorem altura_s1s2 (m : Int × Int) : altura (s1 (s2 m)) = altura m := by
  rw [altura_s1, altura_s2]
  omega

/-- **`s2 s1` conserva la altura.** -/
theorem altura_s2s1 (m : Int × Int) : altura (s2 (s1 m)) = altura m := by
  rw [altura_s2, altura_s1]
  omega

/-- **`s1 s2 s1` invierte la altura** (rotacion de orden tres). -/
theorem altura_s1s2s1 (m : Int × Int) : altura (s1 (s2 (s1 m))) = - altura m := by
  rw [altura_s1, altura_s2s1]

/-- **`s1 s2` conserva `Q`.** -/
theorem Q_s1s2 (m : Int × Int) : Q (s1 (s2 m)) = Q m := by
  rw [s1_Q, s2_Q]

/-- **`s2 s1` conserva `Q`.** -/
theorem Q_s2s1 (m : Int × Int) : Q (s2 (s1 m)) = Q m := by
  rw [s2_Q, s1_Q]

/-- **`s1 s2 s1` conserva `Q`.** -/
theorem Q_s1s2s1 (m : Int × Int) : Q (s1 (s2 (s1 m))) = Q m := by
  rw [s1_Q, Q_s2s1]

/-- **Los seis elementos de `W(A2)` conservan `Q`.** -/
theorem Q_weyl_seis (m : Int × Int) :
    Q m = Q m ∧ Q (s1 m) = Q m ∧ Q (s2 m) = Q m ∧
    Q (s1 (s2 m)) = Q m ∧ Q (s2 (s1 m)) = Q m ∧
    Q (s1 (s2 (s1 m))) = Q m := by
  refine ⟨rfl, s1_Q m, s2_Q m, Q_s1s2 m, Q_s2s1 m, Q_s1s2s1 m⟩

/-! ## 2. Universalidad aritmetica de `indiceDynkin` y `anomaliaCubicaA2` -/

/-- Si un producto es divisible por `d` en uno de sus factores, lo es entero. -/
private theorem dvd_prod6_of_emod {d a b c e f g : Int}
    (h : a % d = 0 ∨ b % d = 0 ∨ c % d = 0 ∨ e % d = 0 ∨ f % d = 0 ∨ g % d = 0) :
    d ∣ a*b*c*e*f*g := by
  rcases h with h|h|h|h|h|h
  · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    exact ⟨k*b*c*e*f*g, by rw [hk]; grind⟩
  · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    exact ⟨a*k*c*e*f*g, by rw [hk]; grind⟩
  · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    exact ⟨a*b*k*e*f*g, by rw [hk]; grind⟩
  · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    exact ⟨a*b*c*k*f*g, by rw [hk]; grind⟩
  · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    exact ⟨a*b*c*e*k*g, by rw [hk]; grind⟩
  · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    exact ⟨a*b*c*e*f*k, by rw [hk]; grind⟩

/-- Version para productos de cuatro factores. -/
private theorem dvd_prod4_of_emod {d a b c e : Int}
    (h : a % d = 0 ∨ b % d = 0 ∨ c % d = 0 ∨ e % d = 0) :
    d ∣ a*b*c*e := by
  rcases h with h|h|h|h
  · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    exact ⟨k*b*c*e, by rw [hk]; grind⟩
  · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    exact ⟨a*k*c*e, by rw [hk]; grind⟩
  · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    exact ⟨a*b*k*e, by rw [hk]; grind⟩
  · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
    exact ⟨a*b*c*k, by rw [hk]; grind⟩

/-- Si `x + y` es impar, dos divide a `x * y`. -/
private theorem dos_dvd_mul_of_impar (x y : Int) (h : (x + y) % 2 = 1) : 2 ∣ x*y := by
  rcases Int.emod_two_eq x with hx | hx <;> rcases Int.emod_two_eq y with hy | hy
  · exact Int.dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hx)
  · exact Int.dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hx)
  · exact Int.dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hy)
  · exfalso; omega

/-- Si `x + y` es impar, ocho divide a `(2x)(2y)`. -/
private theorem ocho_de_producto (x y : Int) (h : (x + y) % 2 = 1) : 8 ∣ (2*x)*(2*y) := by
  obtain ⟨k, hk⟩ := dos_dvd_mul_of_impar x y h
  exact ⟨k, by grind⟩

/-- **`8` divide el numerador de la anomalia cubica.** -/
private theorem ocho_dvd_numerador (p q : Int) : 8 ∣ numeradorAnomalia p q := by
  rcases Int.emod_two_eq p with hp | hp <;> rcases Int.emod_two_eq q with hq | hq
  · obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hp
    obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero hq
    subst ha; subst hb
    have hfac : numeradorAnomalia (2*a) (2*b) =
        4 * ((a - b)*(a + b + 1)) *
          ((2*a + 4*b + 3)*(4*a + 2*b + 3)*(2*a + 1)*(2*b + 1)) := by
      unfold numeradorAnomalia; grind
    obtain ⟨k, hk⟩ := dos_dvd_mul_of_impar (a - b) (a + b + 1) (by omega)
    refine ⟨k * ((2*a + 4*b + 3)*(4*a + 2*b + 3)*(2*a + 1)*(2*b + 1)), ?_⟩
    rw [hfac]; rw [hk]; grind
  · obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hp
    obtain ⟨b, hb⟩ : ∃ b, q = 2*b + 1 := ⟨q/2, by omega⟩
    subst ha; subst hb
    have hfac : numeradorAnomalia (2*a) (2*b + 1) =
        ((2*(2*a + b + 2))*(2*(b + 1))) *
          ((2*a - 2*b - 1)*(2*a + 4*b + 5)*(2*a + 1)*(2*a + 2*b + 3)) := by
      unfold numeradorAnomalia; grind
    obtain ⟨k, hk⟩ := ocho_de_producto (2*a + b + 2) (b + 1) (by omega)
    refine ⟨k * ((2*a - 2*b - 1)*(2*a + 4*b + 5)*(2*a + 1)*(2*a + 2*b + 3)), ?_⟩
    rw [hfac]; rw [hk]; grind
  · obtain ⟨a, ha⟩ : ∃ a, p = 2*a + 1 := ⟨p/2, by omega⟩
    obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero hq
    subst ha; subst hb
    have hfac : numeradorAnomalia (2*a + 1) (2*b) =
        ((2*(a + 2*b + 2))*(2*(a + 1))) *
          ((2*a + 1 - 2*b)*(4*a + 2*b + 5)*(2*b + 1)*(2*a + 2*b + 3)) := by
      unfold numeradorAnomalia; grind
    obtain ⟨k, hk⟩ := ocho_de_producto (a + 2*b + 2) (a + 1) (by omega)
    refine ⟨k * ((2*a + 1 - 2*b)*(4*a + 2*b + 5)*(2*b + 1)*(2*a + 2*b + 3)), ?_⟩
    rw [hfac]; rw [hk]; grind
  · obtain ⟨a, ha⟩ : ∃ a, p = 2*a + 1 := ⟨p/2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, q = 2*b + 1 := ⟨q/2, by omega⟩
    subst ha; subst hb
    refine ⟨8 * ((a - b)*(a + 2*b + 3)*(2*a + b + 3)*(a + 1)*(b + 1)*(a + b + 2)), ?_⟩
    unfold numeradorAnomalia; grind

/-- **`3` divide el numerador de la anomalia cubica.** -/
private theorem tres_dvd_numerador (p q : Int) : 3 ∣ numeradorAnomalia p q := by
  unfold numeradorAnomalia
  have hp : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hq : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hp with h|h|h <;> rcases hq with h'|h'|h' <;>
    exact dvd_prod6_of_emod (by omega)

/-- **`5` divide el numerador de la anomalia cubica.** -/
private theorem cinco_dvd_numerador (p q : Int) : 5 ∣ numeradorAnomalia p q := by
  unfold numeradorAnomalia
  have hp : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  have hq : q % 5 = 0 ∨ q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
  rcases hp with h|h|h|h|h <;> rcases hq with h'|h'|h'|h'|h' <;>
    exact dvd_prod6_of_emod (by omega)

/-- **`120 = 8 * 3 * 5` divide el numerador de la anomalia cubica.** -/
private theorem ciento20_dvd_numerador (p q : Int) : 120 ∣ numeradorAnomalia p q := by
  have h8 := ocho_dvd_numerador p q
  have h3 := tres_dvd_numerador p q
  have h5 := cinco_dvd_numerador p q
  omega

/-- **`3` divide `u*v*(u+v)*(u-v)`.** -/
private theorem tres_dvd_uv (u v : Int) : 3 ∣ u*v*(u+v)*(u-v) := by
  have hu : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  have hv : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
  rcases hu with h|h|h <;> rcases hv with h'|h'|h' <;>
    exact dvd_prod4_of_emod (by omega)

/-- **`3` divide `u*v*(u+v)*(u^2+uv+v^2-3)`.** -/
private theorem tres_dvd_uv_P (u v : Int) :
    3 ∣ u*v*(u+v)*(u*u + u*v + v*v - 3) := by
  have h := tres_dvd_uv u v
  have hfac : u*v*(u+v)*(u*u + u*v + v*v - 3) =
      (u*v*(u+v)*(u-v))*(u-v) + 3*(u*v*(u+v)*(u*v-1)) := by grind
  rw [hfac]
  have h1 : 3 ∣ (u*v*(u+v)*(u-v))*(u-v) := Int.dvd_mul_of_dvd_left h
  have h2 : 3 ∣ 3*(u*v*(u+v)*(u*v-1)) := Int.dvd_mul_of_dvd_left (Int.dvd_refl 3)
  exact Int.dvd_add h1 h2

/-- **`8` divide `u*v*(u+v)*(u^2+uv+v^2-3)`**, por paridad de `u` y `v`. -/
private theorem ocho_dvd_uv_P (u v : Int) :
    8 ∣ u*v*(u+v)*(u*u + u*v + v*v - 3) := by
  rcases Int.emod_two_eq u with hu | hu <;> rcases Int.emod_two_eq v with hv | hv
  · obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hu
    obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero hv
    subst ha; subst hb
    refine ⟨a*b*(a+b)*((2*a)*(2*a)+(2*a)*(2*b)+(2*b)*(2*b)-3), ?_⟩
    grind
  · obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hu
    obtain ⟨b, hb⟩ : ∃ b, v = 2*b + 1 := ⟨v/2, by omega⟩
    subst ha; subst hb
    have hfac : (2*a)*(2*b+1)*(2*a+(2*b+1))*
        ((2*a)*(2*a)+(2*a)*(2*b+1)+(2*b+1)*(2*b+1)-3) =
        4 * ((2*b+1)*(2*a+2*b+1)) *
          (a*(2*a*a + 2*a*b + a + 2*b*b + 2*b - 1)) := by grind
    have hpar : (a + (2*a*a + 2*a*b + a + 2*b*b + 2*b - 1)) % 2 = 1 := by
      have he : a + (2*a*a + 2*a*b + a + 2*b*b + 2*b - 1)
          = 2*(a*a + a*b + a + b*b + b) - 1 := by grind
      rw [he]; omega
    obtain ⟨k, hk⟩ := dos_dvd_mul_of_impar a (2*a*a + 2*a*b + a + 2*b*b + 2*b - 1) hpar
    refine ⟨k * ((2*b+1)*(2*a+2*b+1)), ?_⟩
    rw [hfac]; rw [hk]; grind
  · obtain ⟨a, ha⟩ : ∃ a, u = 2*a + 1 := ⟨u/2, by omega⟩
    obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero hv
    subst ha; subst hb
    have hfac : (2*a+1)*(2*b)*(2*a+1+(2*b))*
        ((2*a+1)*(2*a+1)+(2*a+1)*(2*b)+(2*b)*(2*b)-3) =
        4 * ((2*a+1)*(2*a+2*b+1)) *
          (b*(2*a*a + 2*a + 2*a*b + b + 2*b*b - 1)) := by grind
    have hpar : (b + (2*a*a + 2*a + 2*a*b + b + 2*b*b - 1)) % 2 = 1 := by
      have he : b + (2*a*a + 2*a + 2*a*b + b + 2*b*b - 1)
          = 2*(a*a + a + a*b + b + b*b) - 1 := by grind
      rw [he]; omega
    obtain ⟨k, hk⟩ := dos_dvd_mul_of_impar b (2*a*a + 2*a + 2*a*b + b + 2*b*b - 1) hpar
    refine ⟨k * ((2*a+1)*(2*a+2*b+1)), ?_⟩
    rw [hfac]; rw [hk]; grind
  · obtain ⟨a, ha⟩ : ∃ a, u = 2*a + 1 := ⟨u/2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, v = 2*b + 1 := ⟨v/2, by omega⟩
    subst ha; subst hb
    have hfac : (2*a+1)*(2*b+1)*(2*a+1+(2*b+1))*
        ((2*a+1)*(2*a+1)+(2*a+1)*(2*b+1)+(2*b+1)*(2*b+1)-3) =
        4 * ((2*a+1)*(2*b+1)) *
          ((a+b+1)*(2*a*a + 2*b*b + 2*a*b + 3*a + 3*b)) := by grind
    have hpar : ((a+b+1) + (2*a*a + 2*b*b + 2*a*b + 3*a + 3*b)) % 2 = 1 := by
      have he : (a+b+1) + (2*a*a + 2*b*b + 2*a*b + 3*a + 3*b)
          = 2*(a*a + b*b + a*b + 2*a + 2*b) + 1 := by grind
      rw [he]; omega
    obtain ⟨k, hk⟩ := dos_dvd_mul_of_impar (a+b+1)
      (2*a*a + 2*b*b + 2*a*b + 3*a + 3*b) hpar
    refine ⟨k * ((2*a+1)*(2*b+1)), ?_⟩
    rw [hfac]; rw [hk]; grind

/-- De `8 ∣ x` y `3 ∣ x` se sigue `24 ∣ x`. -/
private theorem veinticuatro_of_ocho_tres {x : Int} (h8 : 8 ∣ x) (h3 : 3 ∣ x) : 24 ∣ x := by
  obtain ⟨r, hr⟩ := h8
  have h8r : (8*r) % 3 = 0 := by
    have h := Int.emod_eq_zero_of_dvd h3
    rwa [hr] at h
  have hr3 : r % 3 = 0 := by omega
  obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hr3
  exact ⟨t, by rw [hr, ht]; grind⟩

/-- **`24` divide `denWeyl * casimir3`.** -/
private theorem veinticuatro_dvd_denWeyl_casimir (a b : Int) :
    24 ∣ denWeyl a b * casimir3 a b := by
  have hP : denWeyl a b * casimir3 a b =
      (a+1)*(b+1)*((a+1)+(b+1))*
        ((a+1)*(a+1)+(a+1)*(b+1)+(b+1)*(b+1)-3) := by
    unfold denWeyl casimir3; grind
  rw [hP]
  have h8 := ocho_dvd_uv_P (a+1) (b+1)
  have h3 := tres_dvd_uv_P (a+1) (b+1)
  exact veinticuatro_of_ocho_tres h8 h3

/-- **`12` divide `weylDim * casimir3`.** -/
private theorem doce_dvd_weyl_casimir (a b : Int) : 12 ∣ weylDim a b * casimir3 a b := by
  obtain ⟨m, hm⟩ := veinticuatro_dvd_denWeyl_casimir a b
  have h2W : 2 * weylDim a b = denWeyl a b := by
    unfold denWeyl; exact weyl_dim_entera a b
  have h2 : 2 * (weylDim a b * casimir3 a b) = 24*m := by
    rw [show 2*(weylDim a b * casimir3 a b) = (2*weylDim a b)*casimir3 a b by grind, h2W]
    exact hm
  exact ⟨m, by omega⟩

/-- **Indice de Dynkin universal**: `12 * indiceDynkin = weylDim * casimir3`. -/
theorem indice_dynkin_universal (a b : Int) :
    12 * indiceDynkin a b = weylDim a b * casimir3 a b := by
  unfold indiceDynkin
  exact Int.mul_ediv_cancel' (doce_dvd_weyl_casimir a b)

/-- **Anomalia cubica universal**:
`120 * anomaliaCubicaA2 = 2 * weylDim * (p-q) * (p+2q+3) * (2p+q+3)`. -/
theorem anomalia_universal (p q : Int) :
    120 * anomaliaCubicaA2 p q =
      2 * weylDim p q * (p - q) * (p + 2*q + 3) * (2*p + q + 3) := by
  have h := Int.mul_ediv_cancel' (ciento20_dvd_numerador p q)
  unfold anomaliaCubicaA2
  rw [h]
  unfold numeradorAnomalia
  have hw := weyl_dim_entera p q
  grind

/-! ## 3. Descomposicion de `Z[zeta12]` en subredes -/

/-- **Subred par**: `N(a,0,c,0) = Q(a,c)^2`. -/
theorem norma_subred_par (a c : Int) :
    normaZ12 a 0 c 0 = Q (a, c) * Q (a, c) := by
  unfold normaZ12 normaOmega U W Q
  grind

/-- **Subred impar**: `N(0,b,0,d) = Q(b,d)^2`. -/
theorem norma_subred_impar (b d : Int) :
    normaZ12 0 b 0 d = Q (b, d) * Q (b, d) := by
  unfold normaZ12 normaOmega U W Q
  grind

/-- **Descomposicion `Z[zeta12] = Lambda_par + Lambda_impar`**: ambas subredes
tienen norma cuadrada `Q^2`. -/
theorem descomposicion_subredes (a b c d : Int) :
    normaZ12 a 0 c 0 = Q (a, c) * Q (a, c) ∧
    normaZ12 0 b 0 d = Q (b, d) * Q (b, d) :=
  ⟨norma_subred_par a c, norma_subred_impar b d⟩

/-! ## 4. Contorno exacto de 14 aristas del Spectre -/

/-- Diferencia de dos vertices de `Z[zeta12]`. -/
def subZ (a b : Z) : Z :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2)

/-- Suma de dos vertices de `Z[zeta12]`. -/
def sumaZ (a b : Z) : Z :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

/-- Los `14` vertices exactos del contorno del Spectre. -/
def spectre14 : List Z :=
  [ (0,0,0,0), (0,-1,0,0), (1,-1,-1,0), (2,-1,-1,0),
    (3,-1,-1,0), (3,-1,0,0), (3,0,0,-1), (3,1,0,-1),
    (2,1,1,-1), (1,1,1,-1), (1,1,1,0), (1,0,1,1),
    (1,0,0,1), (0,0,0,1) ]

/-- Las `14` aristas del contorno, como diferencias de vertices consecutivos. -/
def aristas14 : List Z :=
  (List.range 14).map (fun i =>
    subZ (spectre14.getD ((i + 1) % 14) (0,0,0,0))
         (spectre14.getD (i % 14) (0,0,0,0)))

/-- Suma de las `14` aristas del contorno. -/
def suma14 : Z := aristas14.foldl sumaZ (0,0,0,0)

/-- **El contorno tiene `14` aristas.** -/
theorem spectre14_longitud : aristas14.length = 14 := by decide

/-- **Las `14` aristas son unitarias.** -/
theorem spectre14_norma_uno : aristas14.all (fun e => normaPunto e == 1) = true := by decide

/-- **Las `14` aristas suman cero.** -/
theorem spectre14_suma : suma14 = (0,0,0,0) := by decide

/-- **El contorno usa `12` direcciones distintas.** -/
theorem spectre14_direcciones : aristas14.eraseDups.length = 12 := by decide

/-- **El conjunto de direcciones es invariante bajo `D12`.** -/
theorem spectre14_d12_invariante :
    d12.all (fun f => aristas14.all (fun d => aristas14.contains (f d))) = true := by decide

/-- **Contorno exacto del Spectre**: `14` aristas, todas unitarias y de suma
cero. -/
theorem contorno_spectre_exacto :
    aristas14.length = 14 ∧
    aristas14.all (fun e => normaPunto e == 1) = true ∧
    suma14 = (0,0,0,0) :=
  ⟨spectre14_longitud, spectre14_norma_uno, spectre14_suma⟩

/-! ## 5. Lefschetz combinatorio general sobre listas -/

section General

variable {α : Type} [DecidableEq α]

/-- Traza de una aplicacion sobre una lista finita: cuenta los puntos fijos. -/
def trazaBase (f : α → α) : List α → Int
  | [] => 0
  | x :: xs => (if f x = x then (1 : Int) else 0) + trazaBase f xs

private theorem filter_cons_eq (f : α → α) (x : α) (xs : List α) :
    (x :: xs).filter (fun y => f y = y) =
      (if f x = x then [x] else []) ++ xs.filter (fun y => f y = y) := by
  by_cases h : f x = x
  · simp [h]
  · simp [h]

/-- **La traza coincide con el numero de puntos fijos.** -/
theorem trazaBase_eq_fijos (f : α → α) (l : List α) :
    trazaBase f l = ((l.filter (fun x => f x = x)).length : Int) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [trazaBase, ih, filter_cons_eq]
      by_cases h : f x = x <;> simp [h] <;> omega

/-- La lista de puntos fijos de `f` en `l`. -/
def fijos (f : α → α) (l : List α) : List α := l.filter (fun x => f x = x)

/-- **Los puntos fijos forman un subcomplejo**: `f` los conserva. -/
theorem fijos_estable (f : α → α) (l : List α) :
    ∀ x ∈ fijos f l, f x ∈ fijos f l := by
  intro x hx
  rw [fijos, List.mem_filter] at hx ⊢
  obtain ⟨hxl, hfx⟩ := hx
  have hx' : f x = x := of_decide_eq_true hfx
  refine ⟨?_, ?_⟩
  · rwa [hx']
  · rw [hx']; exact hfx

end General

section General3

variable {α0 α1 α2 : Type}
variable [DecidableEq α0] [DecidableEq α1] [DecidableEq α2]

/-- Numero de Lefschetz combinatorio sobre tres listas de celdas. -/
def lefschetzGeneral (f0 : α0 → α0) (f1 : α1 → α1) (f2 : α2 → α2)
    (l0 : List α0) (l1 : List α1) (l2 : List α2) : Int :=
  trazaBase f0 l0 - trazaBase f1 l1 + trazaBase f2 l2

/-- **Lefschetz combinatorio general**: `Lambda(f) = chi(Fix(f))`. -/
theorem lefschetz_general
    (f0 : α0 → α0) (f1 : α1 → α1) (f2 : α2 → α2)
    (l0 : List α0) (l1 : List α1) (l2 : List α2) :
    lefschetzGeneral f0 f1 f2 l0 l1 l2 =
      chi ((fijos f0 l0).length : Int) ((fijos f1 l1).length : Int)
        ((fijos f2 l2).length : Int) := by
  unfold lefschetzGeneral chi fijos
  rw [trazaBase_eq_fijos f0 l0, trazaBase_eq_fijos f1 l1,
      trazaBase_eq_fijos f2 l2]

end General3

/-! ### Instancias: `12`-gono y contorno del Spectre -/

/-- Arista del `12`-gono como par ordenado de raices. -/
def aristaGono (k : Nat) : Z × Z := (raiz k, raiz (k + 1))

/-- Las `12` aristas del `12`-gono. -/
def aristasGono : List (Z × Z) := (List.range 12).map aristaGono

/-- **Lefschetz de `T` en el `12`-gono** via el teorema general: `0`. -/
theorem lefschetz_gono_general_T :
    lefschetzGeneral (fun z => T z) (fun e => (T e.1, T e.2))
      (fun _ : Unit => ()) raices12 aristasGono [] = 0 := by decide

/-- **Lefschetz de `sigma` en el `12`-gono** via el teorema general: `2`. -/
theorem lefschetz_gono_general_sigma :
    lefschetzGeneral (fun z => sigma z) (fun e => (sigma e.1, sigma e.2))
      (fun _ : Unit => ()) raices12 aristasGono [] = 2 := by decide

/-- Las `14` aristas del contorno como pares ordenados de vertices. -/
def aristas14Pares : List (Z × Z) :=
  (List.range 14).map (fun i =>
    (spectre14.getD (i % 14) (0,0,0,0),
     spectre14.getD ((i + 1) % 14) (0,0,0,0)))

/-- **Lefschetz de `T` en el contorno del Spectre**: `1`. -/
theorem lefschetz_spectre_general_T :
    lefschetzGeneral (fun z => T z) (fun e => (T e.1, T e.2))
      (fun _ : Unit => ()) spectre14 aristas14Pares [] = 1 := by decide

/-- **Lefschetz de `sigma` en el contorno del Spectre**: `1`. -/
theorem lefschetz_spectre_general_sigma :
    lefschetzGeneral (fun z => sigma z) (fun e => (sigma e.1, sigma e.2))
      (fun _ : Unit => ()) spectre14 aristas14Pares [] = 1 := by decide

/-! ## 6. Certificado -/

#print axioms altura_s1
#print axioms altura_s2
#print axioms altura_s1s2
#print axioms altura_s2s1
#print axioms altura_s1s2s1
#print axioms Q_s1s2
#print axioms Q_s2s1
#print axioms Q_s1s2s1
#print axioms Q_weyl_seis
#print axioms indice_dynkin_universal
#print axioms anomalia_universal
#print axioms norma_subred_par
#print axioms norma_subred_impar
#print axioms descomposicion_subredes
#print axioms spectre14_longitud
#print axioms spectre14_norma_uno
#print axioms spectre14_suma
#print axioms spectre14_direcciones
#print axioms spectre14_d12_invariante
#print axioms contorno_spectre_exacto
#print axioms trazaBase_eq_fijos
#print axioms fijos_estable
#print axioms lefschetz_general
#print axioms lefschetz_gono_general_T
#print axioms lefschetz_gono_general_sigma
#print axioms lefschetz_spectre_general_T
#print axioms lefschetz_spectre_general_sigma

end SpectreContornoWeylUniversalLefschetzH34
