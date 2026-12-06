import FormalizacionMonotile.Topologia.AnomaliaCubicaHodgeNormaZ12H32

/-!
# WeylA2DihedroD12PoincareH33: `D12` sobre `Z[zeta12]`, Weyl `A2` y Lefschetz

H32 cerro la norma ciclotomica de `Z[zeta12]`, la anomalia cubica de `A2` y el
Hodge-Euler de los cuatro parches.  H33 anade tres estructuras discretas que
faltaban en la cadena:

* **Accion de `D12` sobre `Z[zeta12]`.**  Con `x^4 = x^2 - 1`, la multiplicacion
  por `x` es `T(a0,a1,a2,a3) = (-a3,a0,a1+a3,a2)` y la conjugacion
  `x -> x^-1` es `sigma(a0,a1,a2,a3) = (a0+a2,a1,-a2,-a1-a3)`.  Se demuestran
  `T^6 = -1`, `T^12 = 1`, `sigma^2 = 1`, `sigma T sigma = T^11` y
  `T sigma T = sigma`; ambas aplicaciones conservan la norma ciclotomica.  Las
  `24` aplicaciones `T^k` y `sigma T^k` quedan distinguidas por su huella en
  `(1, x)`.
* **Capa unitaria hexagonal.**  `normaOmega u w = 1` tiene exactamente las seis
  unidades de Eisenstein.  Las doce raices `x^k` se parten en las tres raices
  cubicas de la unidad, cada una con cuatro preimagenes.
* **Weyl `W(A2) = S3` y Casimir desplazado.**  Las reflexiones simples
  `s1(m1,m2) = (-m1,m1+m2)` y `s2(m1,m2) = (m1+m2,-m2)` son involuciones,
  conservan `Q = m1^2 + m1 m2 + m2^2` y satisfacen la relacion de trenza; sus
  seis elementos se separan por la huella en `(1,0),(0,1)`.  El corrimiento
  `(p,q) -> (p+1,q+1)` reproduce `casimir3 p q = Q(p+1,q+1) - Q(1,1)` y el
  denominador de Weyl cambia de signo bajo las dos reflexiones afines.
* **Poincare y Lefschetz.**  La dualidad combinatoria `(V,E,F) -> (F,E,V)`
  conserva `chi`; se sellan los cinco complejos del repositorio.  En el
  `12`-gono, la rotacion `T` no fija vertice ni arista (`Lambda = 0`) y la
  conjugacion `sigma` fija dos vertices y ninguna arista (`Lambda = 2`), que es
  la instancia 1-dimensional de `Lambda(f) = chi(Fix(f))`.

Todo es aritmetica exacta sobre `Int`; sin `sorry`, sin `native_decide` y sin
axiomas propios.
-/

namespace WeylA2DihedroD12PoincareH33

set_option maxRecDepth 100000

open AnomaliaCubicaHodgeNormaZ12H32
open WeylCasimirA2H28

/-! ## 1. Accion de `D12` sobre `Z[zeta12]` -/

/-- El anillo `Z[zeta12]` en la base `(1, x, x^2, x^3)`. -/
abbrev Z := Z12

/-- **Multiplicacion por `x`**: `T(a0,a1,a2,a3) = (-a3,a0,a1+a3,a2)`. -/
def T (z : Z) : Z := (-z.2.2.2, z.1, z.2.1 + z.2.2.2, z.2.2.1)

/-- **Conjugacion** `x -> x^-1`: `sigma(a0,a1,a2,a3) = (a0+a2,a1,-a2,-a1-a3)`. -/
def sigma (z : Z) : Z := (z.1 + z.2.2.1, z.2.1, -z.2.2.1, -z.2.1 - z.2.2.2)

/-- El opuesto en `Z[zeta12]`. -/
def negZ (z : Z) : Z := (-z.1, -z.2.1, -z.2.2.1, -z.2.2.2)

/-- Iterado explicito de `T`; la version core no necesita `Function.iterate`. -/
def iterT : Nat → Z → Z
  | 0, z => z
  | n + 1, z => T (iterT n z)

/-- **`T^6 = -1`**: multiplicar seis veces por `x` es cambiar de signo. -/
theorem T_seis (z : Z) : iterT 6 z = negZ z := by
  obtain ⟨a0, a1, a2, a3⟩ := z
  simp [iterT, T, negZ] <;> omega

/-- **`T^12 = 1`**: la duodécima potencia de `x` es la unidad. -/
theorem T_doce (z : Z) : iterT 12 z = z := by
  obtain ⟨a0, a1, a2, a3⟩ := z
  simp [iterT, T] <;> omega

/-- **La conjugacion es una involucion.** -/
theorem sigma_invol (z : Z) : sigma (sigma z) = z := by
  obtain ⟨a0, a1, a2, a3⟩ := z
  simp [sigma] <;> omega

/-- **Relacion `T sigma T = sigma`**, equivalente a `sigma T sigma = T^-1`. -/
theorem T_sigma_T (z : Z) : T (sigma (T z)) = sigma z := by
  obtain ⟨a0, a1, a2, a3⟩ := z
  simp [T, sigma] <;> omega

/-- **`sigma T sigma = T^11 = T^-1`.** -/
theorem sigma_T_sigma (z : Z) : sigma (T (sigma z)) = iterT 11 z := by
  obtain ⟨a0, a1, a2, a3⟩ := z
  simp [sigma, T, iterT] <;> omega

/-- **`T` conserva la norma ciclotomica.** -/
theorem norma_T (z : Z) : normaPunto (T z) = normaPunto z := by
  obtain ⟨a0, a1, a2, a3⟩ := z
  unfold T normaPunto normaZ12 normaOmega U W
  grind

/-- **`sigma` conserva la norma ciclotomica.** -/
theorem norma_sigma (z : Z) : normaPunto (sigma z) = normaPunto z := by
  obtain ⟨a0, a1, a2, a3⟩ := z
  unfold sigma normaPunto normaZ12 normaOmega U W
  grind

/-- Las `24` aplicaciones `T^k` y `sigma T^k`. -/
def d12 : List (Z → Z) :=
  (List.range 12).map (fun k => fun z => iterT k z) ++
    (List.range 12).map (fun k => fun z => sigma (iterT k z))

/-- **`D12` tiene `24` elementos.** -/
theorem d12_longitud : d12.length = 24 := by decide

/-- **Las huellas en `(1, x)` distinguen los `24` elementos.** -/
theorem d12_huellas_nodup :
    (d12.map (fun f => (f (1,0,0,0), f (0,1,0,0)))).Nodup = true := by decide

/-! ## 2. Capa unitaria y raices duodecimas -/

/-- Si `x * x <= 1`, entonces `-1 <= x <= 1`. -/
theorem cota_cuadrado (x : Int) (h : x * x ≤ 1) : -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · rcases Int.lt_or_le x (-1) with hlt | hge
    · have hx2 : x ≤ -2 := by omega
      have hpos : (2 : Int) ≤ -x := by omega
      have hmul : (2 : Int) * 2 ≤ (-x) * (-x) :=
        Int.mul_self_le_mul_self (by decide) hpos
      rw [Int.neg_mul_neg] at hmul
      omega
    · exact hge
  · rcases Int.lt_or_le 1 x with hlt | hle
    · have h2 : (2 : Int) ≤ x := by omega
      have hmul : (2 : Int) * 2 ≤ x * x :=
        Int.mul_self_le_mul_self (by decide) h2
      omega
    · exact hle

/-- **Capa unitaria exacta**: las seis unidades de Eisenstein. -/
theorem capa_unitaria_exacta (u w : Int) :
    normaOmega u w = 1 ↔
      (u = 1 ∧ w = 0) ∨ (u = -1 ∧ w = 0) ∨
      (u = 0 ∧ w = 1) ∨ (u = 0 ∧ w = -1) ∨
      (u = 1 ∧ w = -1) ∨ (u = -1 ∧ w = 1) := by
  constructor
  · intro h
    have h4w : 4 * normaOmega u w =
        (2*u + w) * (2*u + w) + 3 * (w * w) := by
      unfold normaOmega; grind
    have h4u : 4 * normaOmega u w =
        (u + 2*w) * (u + 2*w) + 3 * (u * u) := by
      unfold normaOmega; grind
    have hnn_w : 0 ≤ w * w := cuadrado_no_negativo w
    have hnn_u : 0 ≤ u * u := cuadrado_no_negativo u
    have hA : 0 ≤ (2*u + w) * (2*u + w) := cuadrado_no_negativo _
    have hB : 0 ≤ (u + 2*w) * (u + 2*w) := cuadrado_no_negativo _
    have h4w' : (2*u + w) * (2*u + w) + 3 * (w * w) = 4 := by
      rw [← h4w, h]; omega
    have h4u' : (u + 2*w) * (u + 2*w) + 3 * (u * u) = 4 := by
      rw [← h4u, h]; omega
    have hw2 : w * w ≤ 1 := by omega
    have hu2 : u * u ≤ 1 := by omega
    have hw := cota_cuadrado w hw2
    have hu := cota_cuadrado u hu2
    have hu' : u = -1 ∨ u = 0 ∨ u = 1 := by omega
    have hw' : w = -1 ∨ w = 0 ∨ w = 1 := by omega
    rcases hu' with rfl | rfl | rfl <;>
      rcases hw' with rfl | rfl | rfl <;>
      simp [normaOmega] at h ⊢ <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- Las doce raices `x^k`, `k = 0,...,11`. -/
def raices12 : List Z :=
  (List.range 12).map (fun k => iterT k (1,0,0,0))

/-- **Las doce raices tienen norma uno.** -/
theorem raices12_norma_uno :
    raices12.all (fun z => normaPunto z == 1) = true := by decide

/-- **Imagen de las raices en `Z[omega]`**: las tres raices cubicas, cuatro veces. -/
theorem phi_raices12 :
    raices12.map phi =
      [ (1,0), (0,-1), (-1,1), (1,0), (0,-1), (-1,1),
        (1,0), (0,-1), (-1,1), (1,0), (0,-1), (-1,1) ] := by decide

/-- **Multiplicidades exactas**: `4 + 4 + 4 = 12` preimagenes. -/
theorem cuentas_phi_raices12 :
    (raices12.map phi).count (1,0) = 4 ∧
    (raices12.map phi).count (0,-1) = 4 ∧
    (raices12.map phi).count (-1,1) = 4 := by decide

/-! ## 3. Weyl `W(A2) = S3` y Casimir desplazado -/

/-- Reflexion simple `s1(m1,m2) = (-m1,m1+m2)`. -/
def s1 (m : Int × Int) : Int × Int := (-m.1, m.1 + m.2)

/-- Reflexion simple `s2(m1,m2) = (m1+m2,-m2)`. -/
def s2 (m : Int × Int) : Int × Int := (m.1 + m.2, -m.2)

/-- Forma cuadratica `Q(m1,m2) = m1^2 + m1 m2 + m2^2`. -/
def Q (m : Int × Int) : Int := m.1*m.1 + m.1*m.2 + m.2*m.2

/-- **`s1` es involucion.** -/
theorem s1_invol (m : Int × Int) : s1 (s1 m) = m := by
  obtain ⟨a, b⟩ := m
  simp [s1]
  omega

/-- **`s2` es involucion.** -/
theorem s2_invol (m : Int × Int) : s2 (s2 m) = m := by
  obtain ⟨a, b⟩ := m
  simp [s2]
  omega

/-- **`s1` conserva `Q`.** -/
theorem s1_Q (m : Int × Int) : Q (s1 m) = Q m := by
  obtain ⟨a, b⟩ := m
  unfold s1 Q
  grind

/-- **`s2` conserva `Q`.** -/
theorem s2_Q (m : Int × Int) : Q (s2 m) = Q m := by
  obtain ⟨a, b⟩ := m
  unfold s2 Q
  grind

/-- **Relacion de trenza** `s1 s2 s1 = s2 s1 s2`. -/
theorem braid (m : Int × Int) : s1 (s2 (s1 m)) = s2 (s1 (s2 m)) := by
  obtain ⟨a, b⟩ := m
  simp [s1, s2]
  constructor <;> omega

/-- Los seis elementos de `W(A2)`. -/
def weylEls : List (Int × Int → Int × Int) :=
  [ (fun m => m), s1, s2,
    (fun m => s1 (s2 m)), (fun m => s2 (s1 m)),
    (fun m => s1 (s2 (s1 m))) ]

/-- **Las seis huellas son distintas.** -/
theorem weyl_huellas_nodup :
    (weylEls.map (fun f => (f (1,0), f (0,1)))).Nodup = true := by decide

/-- **`W(A2)` tiene orden `6`.** -/
theorem weyl_seis_distintas :
    (weylEls.map (fun f => (f (1,0), f (0,1)))).eraseDups.length = 6 := by
  decide

/-- **Casimir desplazado**: `C2(p,q) = Q(p+1,q+1) - Q(1,1)`. -/
theorem casimir_desplazado (p q : Int) :
    casimir3 p q = Q (p + 1, q + 1) - Q (1, 1) := by
  unfold casimir3 Q
  grind

/-- Denominador de Weyl `(p+1)(q+1)(p+q+2)`. -/
def denWeyl (p q : Int) : Int := (p + 1) * (q + 1) * (p + q + 2)

/-- **`denWeyl` cambia de signo bajo `s1` afín.** -/
theorem denWeyl_s1 (p q : Int) :
    denWeyl (-p - 2) (p + q + 1) = - denWeyl p q := by
  unfold denWeyl
  grind

/-- **`denWeyl` cambia de signo bajo `s2` afín.** -/
theorem denWeyl_s2 (p q : Int) :
    denWeyl (p + q + 1) (-q - 2) = - denWeyl p q := by
  unfold denWeyl
  grind

/-! ## 4. Poincare y Lefschetz -/

/-- Dualidad combinatoria `(V,E,F) -> (F,E,V)`. -/
def dualidad (V E F : Int) : Int × Int × Int := (F, E, V)

/-- Caracteristica de Euler `V - E + F`. -/
def chi (V E F : Int) : Int := V - E + F

/-- Numero de Lefschetz `t0 - t1 + t2`. -/
def lefschetz (t0 t1 t2 : Int) : Int := t0 - t1 + t2

/-- **La dualidad conserva `chi`.** -/
theorem dualidad_chi (V E F : Int) :
    chi (dualidad V E F).1 (dualidad V E F).2.1 (dualidad V E F).2.2 = chi V E F := by
  unfold dualidad chi
  simp
  omega

/-- **Para la identidad, `Lambda = chi`.** -/
theorem lefschetz_identidad (V E F : Int) :
    lefschetz V E F = chi V E F := by
  unfold lefschetz chi
  omega

/-- **La dualidad conserva el numero de Lefschetz de la identidad.** -/
theorem lefschetz_dualidad (V E F : Int) :
    lefschetz (dualidad V E F).1 (dualidad V E F).2.1 (dualidad V E F).2.2 =
      lefschetz V E F := by
  unfold lefschetz dualidad
  simp
  omega

/-- **H14 (anillo)**: `chi = 0` y su dual tambien. -/
theorem poincare_h14 : chi 526 603 77 = 0 ∧ chi 77 603 526 = 0 := by decide

/-- **H15 (disco)**: `chi = 1` y su dual tambien. -/
theorem poincare_h15 : chi 530 606 77 = 1 ∧ chi 77 606 530 = 1 := by decide

/-- **LIMPIO (disco)**: `chi = 1` y su dual tambien. -/
theorem poincare_limpio : chi 519 594 76 = 1 ∧ chi 76 594 519 = 1 := by decide

/-- **CORONA (anillo)**: `chi = 0` y su dual tambien. -/
theorem poincare_corona : chi 790 891 101 = 0 ∧ chi 101 891 790 = 0 := by decide

/-- **Total (esfera)**: `chi = 2` y su dual tambien. -/
theorem poincare_total : chi 2365 2694 331 = 2 ∧ chi 331 2694 2365 = 2 := by decide

/-- **Lefschetz de la identidad en los cinco complejos.** -/
theorem lefschetz_parches :
    lefschetz 526 603 77 = 0 ∧ lefschetz 530 606 77 = 1 ∧
    lefschetz 519 594 76 = 1 ∧ lefschetz 790 891 101 = 0 ∧
    lefschetz 2365 2694 331 = 2 := by decide

/-- La raiz `x^k` como vertice del `12`-gono. -/
def raiz (k : Nat) : Z := iterT k (1,0,0,0)

/-- Vertices del `12`-gono fijados por `f`. -/
def fijosV (f : Z → Z) : Nat :=
  (List.range 12).filter (fun k => f (raiz k) == raiz k) |>.length

/-- Aristas del `12`-gono fijadas como conjunto por `f`. -/
def fijosE (f : Z → Z) : Nat :=
  (List.range 12).filter (fun k =>
    let a := raiz k
    let b := raiz (k + 1)
    let a' := f a
    let b' := f b
    (a' == a && b' == b) || (a' == b && b' == a)) |>.length

/-- **La rotacion `T` no fija ningun vertice ni arista.** -/
theorem fijos_gono_T :
    fijosV (fun z => T z) = 0 ∧ fijosE (fun z => T z) = 0 := by decide

/-- **La conjugacion `sigma` fija dos vertices y ninguna arista.** -/
theorem fijos_gono_sigma :
    fijosV (fun z => sigma z) = 2 ∧ fijosE (fun z => sigma z) = 0 := by decide

/-- **Lefschetz de `T` en el `12`-gono**: `0 - 0 = 0`. -/
theorem lefschetz_gono_T :
    lefschetz (fijosV (fun z => T z) : Int) (fijosE (fun z => T z) : Int) 0 = 0 := by
  decide

/-- **Lefschetz de `sigma` en el `12`-gono**: `2 - 0 = 2`, igual que
`chi(Fix(sigma))` para dos puntos aislados. -/
theorem lefschetz_gono_sigma :
    lefschetz (fijosV (fun z => sigma z) : Int) (fijosE (fun z => sigma z) : Int) 0 = 2 := by
  decide

/-- **Dualidad del `12`-gono**: `chi(12,12,0) = chi(0,12,12) = 0`. -/
theorem poincare_gono : chi 12 12 0 = 0 ∧ chi 0 12 12 = 0 := by decide

#print axioms T_seis
#print axioms T_doce
#print axioms sigma_invol
#print axioms T_sigma_T
#print axioms sigma_T_sigma
#print axioms norma_T
#print axioms norma_sigma
#print axioms d12_longitud
#print axioms d12_huellas_nodup
#print axioms cota_cuadrado
#print axioms capa_unitaria_exacta
#print axioms raices12_norma_uno
#print axioms phi_raices12
#print axioms cuentas_phi_raices12
#print axioms s1_invol
#print axioms s2_invol
#print axioms s1_Q
#print axioms s2_Q
#print axioms braid
#print axioms weyl_huellas_nodup
#print axioms weyl_seis_distintas
#print axioms casimir_desplazado
#print axioms denWeyl_s1
#print axioms denWeyl_s2
#print axioms dualidad_chi
#print axioms lefschetz_identidad
#print axioms lefschetz_dualidad
#print axioms poincare_h14
#print axioms poincare_h15
#print axioms poincare_limpio
#print axioms poincare_corona
#print axioms poincare_total
#print axioms lefschetz_parches
#print axioms fijos_gono_T
#print axioms fijos_gono_sigma
#print axioms lefschetz_gono_T
#print axioms lefschetz_gono_sigma
#print axioms poincare_gono

end WeylA2DihedroD12PoincareH33
