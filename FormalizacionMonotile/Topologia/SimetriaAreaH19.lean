import FormalizacionMonotile.Topologia.InvarianciaH18

/-!
# SimetriaAreaH19: cuantizacion modular de area y obstruccion aritmetica

`InvarianciaH18` cerro el relleno con cociclos.  Este modulo aisla una segunda
obstruccion, independiente de la homologia: la **divisibilidad del area**.

Cada ficha del monotile tiene area doblada `S = +-64` en la rejilla
`(2a+c, c)`.  Por tanto una union de `F` fichas tiene area doblada `64*F`.  La
cavidad de los anillos H14 y corona H16 mide `S_int = +32`, que no es multiplo
de `64`: media ficha.  Ningun numero entero de fichas puede rellenarla.

Tambien se certifican los determinantes de la carta fisica `Z[zeta6]`: el giro
tiene `det = +1` (conserva el area) y la reflexion `det = -1` (la invierte).
La representacion completa de `D12` sobre `Z[zeta12]` es de dimension `4` y
todos sus elementos tienen `det = +1`; la lectura `+1` frente a `-1` es la de
la carta fisica de dimension `2`.

Todo se demuestra sobre `Int` con `rw`, `ac_rfl` y `decide`; sin `sorry`, sin
`native_decide` y sin axiomas propios.
-/

namespace SimetriaAreaH19

/-- `AreaCuantizada S` dice que el area doblada `S` es un numero entero de
fichas de area doblada `64`. -/
def AreaCuantizada (S : Int) : Prop := (64 : Int) ∣ S

theorem area_cuantizada_cero : AreaCuantizada 0 := ⟨0, by rw [Int.mul_zero]⟩

theorem area_cuantizada_neg {S : Int} (h : AreaCuantizada S) :
    AreaCuantizada (-S) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by rw [hk, Int.mul_neg]⟩

theorem area_cuantizada_add {S₁ S₂ : Int} (h₁ : AreaCuantizada S₁)
    (h₂ : AreaCuantizada S₂) : AreaCuantizada (S₁ + S₂) := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  exact ⟨k₁ + k₂, by rw [hk₁, hk₂, Int.mul_add]⟩

theorem area_cuantizada_sub {S₁ S₂ : Int} (h₁ : AreaCuantizada S₁)
    (h₂ : AreaCuantizada S₂) : AreaCuantizada (S₁ - S₂) := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  exact ⟨k₁ - k₂, by rw [hk₁, hk₂, Int.mul_sub]⟩

theorem area_cuantizada_mul (k : Int) {S : Int} (h : AreaCuantizada S) :
    AreaCuantizada (k * S) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨k * m, by rw [hm]; ac_rfl⟩

/-- La cuantizacion es invariante bajo el signo del area: las reflexiones de
la carta fisica no la rompen. -/
theorem area_cuantizada_simetria {S : Int} (h : AreaCuantizada S) :
    AreaCuantizada S ∧ AreaCuantizada (-S) :=
  ⟨h, area_cuantizada_neg h⟩

/-- Si `a = b + c`, entonces `a - b = c`: pequena ayuda de reescritura
lineal (`omega` no esta disponible en este entorno). -/
private theorem sub_eq_of_eq_add {a b c : Int} (h : a = b + c) : a - b = c :=
  (Int.sub_eq_iff_eq_add).mpr (by rw [h, Int.add_comm])

/-- Ley del borde anular: si el borde total y el borde exterior son multiplos
de `64`, la cavidad tambien lo es, cualquiera que sea el signo `sigma = +-1`
de la identidad `S_borde = S_ext + sigma * S_int`. -/
theorem area_cuantizada_cavidad {S_borde S_ext S_int sigma : Int}
    (hb : AreaCuantizada S_borde) (he : AreaCuantizada S_ext)
    (hsigma : sigma = 1 ∨ sigma = -1)
    (hley : S_borde = S_ext + sigma * S_int) : AreaCuantizada S_int := by
  rcases hsigma with rfl | rfl
  · rw [Int.one_mul] at hley
    have hd : (64 : Int) ∣ (S_borde - S_ext) := Int.dvd_sub hb he
    have heq : S_borde - S_ext = S_int := sub_eq_of_eq_add hley
    rwa [heq] at hd
  · rw [Int.neg_one_mul] at hley
    have hd : (64 : Int) ∣ (S_ext - S_borde) := Int.dvd_sub he hb
    have h1 : S_ext = S_borde + S_int := by
      rw [hley, Int.add_assoc, Int.add_left_neg, Int.add_zero]
    have heq : S_ext - S_borde = S_int := sub_eq_of_eq_add h1
    rwa [heq] at hd

/-- `32` no es multiplo de `64`: la cavidad mide media ficha. -/
theorem no_relleno_modular_cavidad_32 : ¬ AreaCuantizada (32 : Int) := by
  rintro ⟨k, hk⟩
  have h0 : (32 : Int) % 64 = 0 := Int.emod_eq_zero_of_dvd ⟨k, hk⟩
  have h32 : (32 : Int) % 64 = 32 := Int.emod_eq_of_lt (by decide) (by decide)
  rw [h32] at h0
  exact (by decide : (32 : Int) ≠ 0) h0

/-- Si la cavidad mide `+-32`, ningun numero entero de fichas de area `64`
puede rellenarla. -/
theorem no_relleno_cavidad_media {S : Int} (h : S = 32 ∨ S = -32) :
    ¬ AreaCuantizada S := by
  intro hc
  rcases h with rfl | rfl
  · exact no_relleno_modular_cavidad_32 hc
  · exact no_relleno_modular_cavidad_32 ((Int.dvd_neg).mp hc)

/-- Las tres areas globales certificadas en H18 son multiplos exactos de `64`:
`77*64`, `101*64` y `76*64`. -/
theorem cuantizada_h14 : AreaCuantizada (-4928) := ⟨-77, by decide⟩

theorem cuantizada_corona : AreaCuantizada (-6464) := ⟨-101, by decide⟩

theorem cuantizada_limpio : AreaCuantizada (-4864) := ⟨-76, by decide⟩

/-- De la ley del borde de H14 se deduce que la cavidad mide `+-32`. -/
theorem cavidad_h14_es_media {S sigma : Int}
    (hsigma : sigma = 1 ∨ sigma = -1)
    (hley : (-4928 : Int) = (-4960 : Int) + sigma * S) :
    S = 32 ∨ S = -32 := by
  rcases hsigma with rfl | rfl
  · rw [Int.one_mul] at hley
    left
    have h' : (-4960 : Int) + 32 = -4960 + S := by rw [← hley]; decide
    exact (Int.add_left_cancel h').symm
  · rw [Int.neg_one_mul] at hley
    right
    have h1 : -S = 32 := by
      have h' : (-4960 : Int) + 32 = -4960 + (-S) := by rw [← hley]; decide
      exact (Int.add_left_cancel h').symm
    have h2 : -S = -(-32) := by simpa using h1
    exact Int.neg_inj.mp h2

/-- La cavidad de H14 (`S_borde = -4928`, `S_ext = -4960`) no
admite relleno entero, por area. -/
theorem no_relleno_cavidad_h14 {S_int sigma : Int}
    (hsigma : sigma = 1 ∨ sigma = -1)
    (hley : (-4928 : Int) = (-4960 : Int) + sigma * S_int) :
    ¬ AreaCuantizada S_int :=
  no_relleno_cavidad_media (cavidad_h14_es_media hsigma hley)

/-- De la ley del borde de la corona se deduce que su cavidad mide `+-32`. -/
theorem cavidad_corona_es_media {S sigma : Int}
    (hsigma : sigma = 1 ∨ sigma = -1)
    (hley : (-6464 : Int) = (-6496 : Int) + sigma * S) :
    S = 32 ∨ S = -32 := by
  rcases hsigma with rfl | rfl
  · rw [Int.one_mul] at hley
    left
    have h' : (-6496 : Int) + 32 = -6496 + S := by rw [← hley]; decide
    exact (Int.add_left_cancel h').symm
  · rw [Int.neg_one_mul] at hley
    right
    have h1 : -S = 32 := by
      have h' : (-6496 : Int) + 32 = -6496 + (-S) := by rw [← hley]; decide
      exact (Int.add_left_cancel h').symm
    have h2 : -S = -(-32) := by simpa using h1
    exact Int.neg_inj.mp h2

/-- La cavidad de la corona H16 (`S_borde = -6464`,
`S_ext = -6496`) tampoco admite relleno entero, por area. -/
theorem no_relleno_cavidad_corona {S_int sigma : Int}
    (hsigma : sigma = 1 ∨ sigma = -1)
    (hley : (-6464 : Int) = (-6496 : Int) + sigma * S_int) :
    ¬ AreaCuantizada S_int :=
  no_relleno_cavidad_media (cavidad_corona_es_media hsigma hley)

/-- Determinante de una matriz `2 x 2` entera en la carta fisica. -/
def det2 (M : Int × Int × Int × Int) : Int :=
  M.1 * M.2.2.2 - M.2.1 * M.2.2.1

/-- Giro de `60` grados de la rejilla `Z[zeta6]` en coordenadas `(a, c)`:
multiplicar por `zeta6` lleva `(a, c)` a `(-c, a + c)`. -/
def giro2 : Int × Int × Int × Int := (0, -1, 1, 1)

/-- Reflexion de la rejilla `Z[zeta6]` en coordenadas `(a, c)`: la
conjugacion `zeta6 -> zeta6^-1` lleva `(a, c)` a `(a + c, -c)`. -/
def reflejo2 : Int × Int × Int × Int := (1, 1, 0, -1)

theorem det_giro2 : det2 giro2 = 1 := by decide

theorem det_reflejo2 : det2 reflejo2 = -1 := by decide

/-- El giro conserva el area y la cuantizacion. -/
theorem giro_conserva_cuantizacion {S : Int} (h : AreaCuantizada S) :
    AreaCuantizada S := h

/-- La reflexion invierte el area y conserva la cuantizacion. -/
theorem reflejo_invierte_cuantizacion {S : Int} (h : AreaCuantizada S) :
    AreaCuantizada (-S) := area_cuantizada_neg h

#print axioms area_cuantizada_cavidad
#print axioms no_relleno_modular_cavidad_32
#print axioms no_relleno_cavidad_h14
#print axioms no_relleno_cavidad_corona
#print axioms cavidad_h14_es_media
#print axioms cavidad_corona_es_media
#print axioms det_giro2
#print axioms det_reflejo2

end SimetriaAreaH19
