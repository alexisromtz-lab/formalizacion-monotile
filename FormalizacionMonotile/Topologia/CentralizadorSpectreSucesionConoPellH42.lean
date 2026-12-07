import FormalizacionMonotile.Topologia.DiedralD12ConectorConoAdicionSpectreH41

/-!
# CentralizadorSpectreSucesionConoPellH42

H41 construyo el grupo diedral `D12` que actua sobre el reticulo hermitico y
la maquinaria del cono de una aplicacion de cadena.  H42 enlaza las tres
piezas en una ley global:

* **Centralizador del Spectre.**  La matriz `specM` de multiplicacion por
  `mu = 2 + sqrt3` en `Z[zeta12]` conmuta con los dos generadores
  `rotM = M_zeta12` y `conjM = M_conj`, luego con las `24` simetrias de
  `d12M` y con todas sus potencias.  Las orbitas dodecagonal y hexagonal se
  anulan identicamente, y las energias hermiticas `GH` y `GK` se escalan
  exactamente por `24` al sumar sobre el grupo.
* **Sucesion larga exacta completa del cono.**  Para un morfismo de
  complejos de tres terminos `f : C -> D` se demuestran los seis tramos de
  exactitud (en `H_0, H_1, H_2` de `D` y de `C`) y el criterio constructivo
  de cuasi-isomorfismo: si `Cone(f)` es aciclico, `f_*` es inyectiva y
  sobreyectiva en los tres grados.
* **D'Ocagne y divisibilidad de escalas Pell-3.**  Se demuestra
  `b_{m+1} b_n - b_m b_{n+1} = b_{n-m}` para `m <= n` y
  `b_m | b_{k m}` para todo `k, m`.

Todo es aritmetica exacta sobre `Int`; sin `sorry`, sin `native_decide`, sin
Mathlib y sin axiomas propios.
-/

namespace CentralizadorSpectreSucesionConoPellH42

set_option maxHeartbeats 1000000

open AnomaliaCubicaHodgeNormaZ12H32
open ReticuloHermiticoConoDiferencialH39
open WeylA2DihedroD12PoincareH33
open InflacionSpectreZ12EulerHodgeH35
open Pell3CartanKillingSpectreH36
open DiedralD12ConectorConoAdicionSpectreH41

/-! ## 1. La matriz del Spectre en `Z[zeta12]` -/

/-- Matriz `4 x 4` de multiplicacion por `mu = 2 + sqrt3 = (2,2,0,-1)` en la
base `(1, zeta12, zeta12^2, zeta12^3)`. -/
def specM : M4 :=
  { a00 := 2, a01 := 1, a02 := 0, a03 := -1
    a10 := 2, a11 := 2, a12 := 1, a13 := 0
    a20 := 0, a21 := 1, a22 := 2, a23 := 2
    a30 := -1, a31 := 0, a32 := 1, a33 := 2 }

/-- Accion de una matriz `4 x 4` sobre `Z[zeta12]`. -/
def actM4 (M : M4) (v : Z12) : Z12 :=
  (M.a00*v.1 + M.a01*v.2.1 + M.a02*v.2.2.1 + M.a03*v.2.2.2,
   M.a10*v.1 + M.a11*v.2.1 + M.a12*v.2.2.1 + M.a13*v.2.2.2,
   M.a20*v.1 + M.a21*v.2.1 + M.a22*v.2.2.1 + M.a23*v.2.2.2,
   M.a30*v.1 + M.a31*v.2.1 + M.a32*v.2.2.1 + M.a33*v.2.2.2)

/-- **`specM` es exactamente la multiplicacion por `mu`.** -/
theorem specM_act (v : Z12) : actM4 specM v = mulZ12 muSpectre v := by
  simp [actM4, specM, mulZ12, muSpectre]
  grind

/-- Producto de matrices de la accion: `actM4` es compatible con `mulM4`. -/
theorem act_mulM4 (M N : M4) (v : Z12) :
    actM4 (mulM4 M N) v = actM4 M (actM4 N v) := by
  simp [actM4, mulM4]
  grind

/-- **Conmutacion con el giro**: `M_Spec M_zeta12 = M_zeta12 M_Spec`. -/
theorem spectre_conmuta_rotacion :
    mulM4 specM rotM = mulM4 rotM specM := by decide

/-- **Conmutacion con la conjugacion**:
`M_Spec M_conj = M_conj M_Spec`. -/
theorem spectre_conmuta_conjugacion :
    mulM4 specM conjM = mulM4 conjM specM := by decide

/-- Si `A` conmuta con `B` y con `C`, conmuta con `B C`. -/
theorem conmuta_mul {A B C : M4} (hB : mulM4 A B = mulM4 B A)
    (hC : mulM4 A C = mulM4 C A) :
    mulM4 A (mulM4 B C) = mulM4 (mulM4 B C) A := by
  calc
    mulM4 A (mulM4 B C) = mulM4 (mulM4 A B) C := (mulM4_asoc A B C).symm
    _ = mulM4 (mulM4 B A) C := by rw [hB]
    _ = mulM4 B (mulM4 A C) := mulM4_asoc B A C
    _ = mulM4 B (mulM4 C A) := by rw [hC]
    _ = mulM4 (mulM4 B C) A := (mulM4_asoc B C A).symm

/-- Si `A` conmuta con `B`, conmuta con todas las potencias de `B`. -/
theorem conmuta_potencia {A B : M4} (h : mulM4 A B = mulM4 B A)
    (n : Nat) :
    mulM4 A (potenciaM4 B n) = mulM4 (potenciaM4 B n) A := by
  induction n with
  | zero => simp [potenciaM4, mulM4_id_izq, mulM4_id_der]
  | succ n ih =>
      show mulM4 A (mulM4 B (potenciaM4 B n)) =
        mulM4 (mulM4 B (potenciaM4 B n)) A
      calc
        mulM4 A (mulM4 B (potenciaM4 B n)) =
            mulM4 (mulM4 A B) (potenciaM4 B n) := (mulM4_asoc A B _).symm
        _ = mulM4 (mulM4 B A) (potenciaM4 B n) := by rw [h]
        _ = mulM4 B (mulM4 A (potenciaM4 B n)) := mulM4_asoc B A _
        _ = mulM4 B (mulM4 (potenciaM4 B n) A) := by rw [ih]
        _ = mulM4 (mulM4 B (potenciaM4 B n)) A := (mulM4_asoc B _ A).symm

/-- `specM` conmuta con todas las rotaciones. -/
theorem spectre_conmuta_potencia_rot (n : Nat) :
    mulM4 specM (potenciaM4 rotM n) =
      mulM4 (potenciaM4 rotM n) specM :=
  conmuta_potencia spectre_conmuta_rotacion n

/-- `specM` conmuta con todos los reflejos. -/
theorem spectre_conmuta_reflejo (k : Nat) :
    mulM4 specM (reflejo k) = mulM4 (reflejo k) specM :=
  conmuta_mul spectre_conmuta_conjugacion
    (spectre_conmuta_potencia_rot k)

/-- **`specM` conmuta con los `24` elementos de `D12`.** -/
theorem spectre_conmuta_mem_d12M (M : M4) (h : M ∈ d12M) :
    mulM4 specM M = mulM4 M specM := by
  unfold d12M at h
  rw [List.mem_append] at h
  rcases h with h | h
  · rw [List.mem_map] at h
    obtain ⟨k, _, rfl⟩ := h
    exact spectre_conmuta_potencia_rot k
  · rw [List.mem_map] at h
    obtain ⟨k, _, rfl⟩ := h
    exact spectre_conmuta_reflejo k

/-- **Todas las potencias del Spectre siguen en el centralizador.** -/
theorem potencia_specM_conmuta_mem (n : Nat) (M : M4) (h : M ∈ d12M) :
    mulM4 (potenciaM4 specM n) M =
      mulM4 M (potenciaM4 specM n) := by
  induction n with
  | zero => simp [potenciaM4, mulM4_id_izq, mulM4_id_der]
  | succ n ih =>
      show mulM4 (mulM4 specM (potenciaM4 specM n)) M =
        mulM4 M (mulM4 specM (potenciaM4 specM n))
      calc
        mulM4 (mulM4 specM (potenciaM4 specM n)) M =
            mulM4 specM (mulM4 (potenciaM4 specM n) M) := mulM4_asoc _ _ _
        _ = mulM4 specM (mulM4 M (potenciaM4 specM n)) := by rw [ih]
        _ = mulM4 (mulM4 specM M) (potenciaM4 specM n) :=
          (mulM4_asoc _ _ _).symm
        _ = mulM4 (mulM4 M specM) (potenciaM4 specM n) := by
          rw [spectre_conmuta_mem_d12M M h]
        _ = mulM4 M (mulM4 specM (potenciaM4 specM n)) := mulM4_asoc _ _ _

/-! ## 2. Cancelacion orbital y escalado exacto de la energia -/

/-- Matriz nula `4 x 4`. -/
def ceroM4 : M4 :=
  { a00 := 0, a01 := 0, a02 := 0, a03 := 0
    a10 := 0, a11 := 0, a12 := 0, a13 := 0
    a20 := 0, a21 := 0, a22 := 0, a23 := 0
    a30 := 0, a31 := 0, a32 := 0, a33 := 0 }

/-- Suma entrada a entrada de matrices `4 x 4`. -/
def sumaM4 (A B : M4) : M4 :=
  { a00 := A.a00+B.a00, a01 := A.a01+B.a01, a02 := A.a02+B.a02, a03 := A.a03+B.a03
    a10 := A.a10+B.a10, a11 := A.a11+B.a11, a12 := A.a12+B.a12, a13 := A.a13+B.a13
    a20 := A.a20+B.a20, a21 := A.a21+B.a21, a22 := A.a22+B.a22, a23 := A.a23+B.a23
    a30 := A.a30+B.a30, a31 := A.a31+B.a31, a32 := A.a32+B.a32, a33 := A.a33+B.a33 }

/-- Suma de una lista de matrices. -/
def sumaMat (l : List M4) : M4 := l.foldr sumaM4 ceroM4

/-- La accion sobre una suma de matrices es la suma de las acciones. -/
theorem act_sumaM4 (A B : M4) (v : Z12) :
    actM4 (sumaM4 A B) v = sumaZ (actM4 A v) (actM4 B v) := by
  simp [actM4, sumaM4, sumaZ]
  grind

/-- La accion sobre una suma de lista es la suma de las acciones. -/
theorem act_sumaMat (l : List M4) (v : Z12) :
    actM4 (sumaMat l) v = sumaLista (l.map (fun M => actM4 M v)) := by
  induction l with
  | nil => simp [sumaMat, sumaLista, actM4, ceroM4, ceroZ]
  | cons M t ih =>
      simp only [sumaMat, List.foldr_cons, List.map_cons, sumaLista]
      rw [show actM4 (sumaM4 M (List.foldr sumaM4 ceroM4 t)) v =
        sumaZ (actM4 M v) (actM4 (List.foldr sumaM4 ceroM4 t) v) from by
          simp [actM4, sumaM4, sumaZ]; grind]
      exact congrArg (fun w => sumaZ (actM4 M v) w) ih

/-- La suma de las doce potencias del giro es la matriz nula. -/
theorem suma_potencias_rot : sumaMat ((List.range 12).map (fun k => potenciaM4 rotM k)) =
    ceroM4 := by decide

/-- La suma de las seis potencias pares del giro es la matriz nula. -/
theorem suma_potencias_rot_par :
    sumaMat ((List.range 6).map (fun k => potenciaM4 rotM (2*k))) = ceroM4 := by
  decide

/-- **Anulacion de la orbita dodecagonal**: `sum_{k=0}^{11} zeta^k z = 0`. -/
theorem anulacion_orbita_dodecagonal (v : Z12) :
    sumaLista ((List.range 12).map (fun k => actM4 (potenciaM4 rotM k) v)) =
      ceroZ := by
  change sumaLista (((List.range 12).map (fun k => potenciaM4 rotM k)).map
    (fun M => actM4 M v)) = ceroZ
  rw [← act_sumaMat]
  rw [suma_potencias_rot]
  simp [actM4, ceroM4, ceroZ]

/-- **Anulacion de la orbita hexagonal**: `sum_{k=0}^{5} zeta^{2k} z = 0`. -/
theorem anulacion_orbita_hexagonal (v : Z12) :
    sumaLista ((List.range 6).map (fun k => actM4 (potenciaM4 rotM (2*k)) v)) =
      ceroZ := by
  change sumaLista (((List.range 6).map (fun k => potenciaM4 rotM (2*k))).map
    (fun M => actM4 M v)) = ceroZ
  rw [← act_sumaMat]
  rw [suma_potencias_rot_par]
  simp [actM4, ceroM4, ceroZ]

/-- Suma de una lista de enteros. -/
def sumaI (l : List Int) : Int := l.foldr (fun a b => a + b) 0

/-- La forma cuadratica de una isometria no cambia. -/
theorem energia_isometria (G M : M4) (h : IsIsometria G M) (v : Z12) :
    formaCuadratica4 G (actM4 M v) = formaCuadratica4 G v := by
  rw [show formaCuadratica4 G (actM4 M v) =
      formaCuadratica4 (mulM4 (transposeM4 M) (mulM4 G M)) v from by
    simp [formaCuadratica4, actM4, mulM4, transposeM4]; grind]
  rw [h]

/-- Si todos los elementos de una lista conservan la energia, la suma escala
por la longitud. -/
theorem suma_energia (G : M4) (l : List M4) (v : Z12)
    (h : ∀ M : M4, M ∈ l → formaCuadratica4 G (actM4 M v) = formaCuadratica4 G v) :
    sumaI (l.map (fun M => formaCuadratica4 G (actM4 M v))) =
      l.length * formaCuadratica4 G v := by
  induction l with
  | nil => simp [sumaI]
  | cons M t ih =>
      simp only [List.map_cons, List.length_cons, sumaI, List.foldr_cons]
      rw [h M (by simp)]
      change formaCuadratica4 G v +
        sumaI (List.map (fun M => formaCuadratica4 G (actM4 M v)) t) =
        ↑(t.length + 1) * formaCuadratica4 G v
      rw [ih (fun N hN => h N (by simp [hN]))]
      grind

/-- **Energia hermitica `G_H` sobre la orbita de `D12`: escala por `24`.** -/
theorem energia_orbita_GH (v : Z12) :
    sumaI (d12M.map (fun M => formaCuadratica4 GH (actM4 M v))) =
      24 * formaCuadratica4 GH v := by
  rw [suma_energia GH d12M v (fun M hM =>
    energia_isometria GH M (isometria_de_mem_d12M hM).1 v)]
  rw [d12M_longitud]
  simp

/-- **Energia hermitica `G_K` sobre la orbita de `D12`: escala por `24`.** -/
theorem energia_orbita_GK (v : Z12) :
    sumaI (d12M.map (fun M => formaCuadratica4 GK (actM4 M v))) =
      24 * formaCuadratica4 GK v := by
  rw [suma_energia GK d12M v (fun M hM =>
    energia_isometria GK M (isometria_de_mem_d12M hM).2 v)]
  rw [d12M_longitud]
  simp

/-- **Certificado orbital conjunto** de H42. -/
theorem cancelacion_orbital_y_energia (v : Z12) :
    sumaLista ((List.range 12).map (fun k => actM4 (potenciaM4 rotM k) v)) = ceroZ ∧
    sumaLista ((List.range 6).map (fun k => actM4 (potenciaM4 rotM (2*k)) v)) = ceroZ ∧
    sumaI (d12M.map (fun M => formaCuadratica4 GH (actM4 M v))) =
      24 * formaCuadratica4 GH v ∧
    sumaI (d12M.map (fun M => formaCuadratica4 GK (actM4 M v))) =
      24 * formaCuadratica4 GK v :=
  ⟨anulacion_orbita_dodecagonal v, anulacion_orbita_hexagonal v,
   energia_orbita_GH v, energia_orbita_GK v⟩

/-! ## 3. Sucesion larga exacta completa del cono -/

variable {C D : UnificacionMaestraH40.Complejo3Int}
variable {f : AplicacionCadena3 C D}

/-- `g` aditiva respeta la resta. -/
theorem aditivo_sub (g : Int → Int)
    (hg : ∀ x y : Int, g (x + y) = g x + g y) (x y : Int) :
    g (x - y) = g x - g y := by
  have h := hg (x - y) y
  rw [show x - y + y = x by omega] at h
  have hn := aditivo_neg g hg y
  omega

/-- **Exactitud en `H_0(D)`**: `z` es frontera del cono si y solo si difiere
de `f_0(x)` en una frontera de `D`. -/
theorem exactitud_H0_D (z : Int) :
    (∃ p : Int × Int, conoD1 C D f p = z) ↔
      ∃ x : Int, ∃ y : Int, D.d1 y = z - f.f0 x := by
  constructor
  · rintro ⟨⟨y, x⟩, hp⟩
    refine ⟨x, y, ?_⟩
    simp [conoD1] at hp ⊢
    omega
  · rintro ⟨x, y, hy⟩
    refine ⟨(y, x), ?_⟩
    simp [conoD1]
    omega

/-- **Exactitud en `H_1(D)`**: `(z,0)` es frontera del cono si y solo si
`z - f_1(x)` es frontera de `D` para un ciclo `x` de `C`. -/
theorem exactitud_H1_D (z : Int) (_hz : D.d1 z = 0) :
    (∃ p : Int × Int, conoD2 C D f p = (z, 0)) ↔
      ∃ x : Int, C.d1 x = 0 ∧ ∃ y : Int, D.d2 y = z - f.f1 x := by
  constructor
  · rintro ⟨⟨y, x⟩, hp⟩
    have h1 : D.d2 y + f.f1 x = z := by
      simpa [conoD2] using congrArg Prod.fst hp
    have h2 : -(C.d1 x) = 0 := by
      simpa [conoD2] using congrArg Prod.snd hp
    exact ⟨x, by omega, y, by omega⟩
  · rintro ⟨x, hx, y, hy⟩
    refine ⟨(y, x), ?_⟩
    show (D.d2 y + f.f1 x, -(C.d1 x)) = (z, 0)
    rw [hx]
    exact Prod.ext (by omega) rfl

/-- **Exactitud en `H_2(D)`**: `(z,0)` es frontera del cono si y solo si
`z = f_2(x)` para un ciclo `x` de `C` (el grado `3` de `D` es nulo). -/
theorem exactitud_H2_D (z : Int) (_hz : D.d2 z = 0) :
    (∃ x : Int, conoD3 C D f x = (z, 0)) ↔
      ∃ x : Int, C.d2 x = 0 ∧ z = f.f2 x := by
  constructor
  · rintro ⟨x, hx⟩
    have h1 : f.f2 x = z := by simpa [conoD3] using congrArg Prod.fst hx
    have h2 : -(C.d2 x) = 0 := by simpa [conoD3] using congrArg Prod.snd hx
    exact ⟨x, by omega, by omega⟩
  · rintro ⟨x, hx, hz'⟩
    refine ⟨x, ?_⟩
    show (f.f2 x, -(C.d2 x)) = (z, 0)
    rw [hx]
    exact Prod.ext (by omega) rfl

/-- **Exactitud en `H_0(C)`**: `f_0(x)` es frontera de `D` si y solo si
`(y,x)` esta en el nucleo del primer diferencial del cono. -/
theorem exactitud_H0_C (x : Int) :
    (∃ y : Int, D.d1 y = f.f0 x) ↔
      ∃ y : Int, conoD1 C D f (y, x) = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨-y, ?_⟩
    show D.d1 (-y) + f.f0 x = 0
    rw [UnificacionMaestraH40.d1_neg D y, hy]
    omega
  · rintro ⟨y, hy⟩
    refine ⟨-y, ?_⟩
    have h : D.d1 y + f.f0 x = 0 := by simpa [conoD1] using hy
    rw [UnificacionMaestraH40.d1_neg D y]
    omega

/-- **Exactitud en `H_1(C)`**: para un ciclo `x`, `f_1(x)` es frontera de
`D` si y solo si `(y,x)` esta en el nucleo del segundo diferencial del cono. -/
theorem exactitud_H1_C (x : Int) (hx : C.d1 x = 0) :
    (∃ y : Int, D.d2 y = f.f1 x) ↔
      ∃ y : Int, conoD2 C D f (y, x) = (0, 0) := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨-y, ?_⟩
    show (D.d2 (-y) + f.f1 x, -(C.d1 x)) = (0, 0)
    rw [UnificacionMaestraH40.d2_neg D y, hy, hx]
    exact Prod.ext (by omega) rfl
  · rintro ⟨y, hy⟩
    refine ⟨-y, ?_⟩
    have h1 : D.d2 y + f.f1 x = 0 := by
      simpa [conoD2] using congrArg Prod.fst hy
    rw [UnificacionMaestraH40.d2_neg D y]
    omega

/-- **Exactitud en `H_2(C)`**: para un ciclo `x`, `f_2(x) = 0` si y solo si
`x` esta en el nucleo del tercer diferencial del cono. -/
theorem exactitud_H2_C (x : Int) (hx : C.d2 x = 0) :
    f.f2 x = 0 ↔ conoD3 C D f x = (0, 0) := by
  constructor
  · intro h
    show (f.f2 x, -(C.d2 x)) = (0, 0)
    rw [h, hx]
    rfl
  · intro h
    have h1 : f.f2 x = 0 := by simpa [conoD3] using congrArg Prod.fst h
    exact h1

/-- **Los seis tramos de la sucesion larga exacta del cono.** -/
theorem sucesion_larga_exacta :
    (∀ z : Int, (∃ p : Int × Int, conoD1 C D f p = z) ↔
      ∃ x : Int, ∃ y : Int, D.d1 y = z - f.f0 x) ∧
    (∀ z : Int, D.d1 z = 0 →
      ((∃ p : Int × Int, conoD2 C D f p = (z, 0)) ↔
        ∃ x : Int, C.d1 x = 0 ∧ ∃ y : Int, D.d2 y = z - f.f1 x)) ∧
    (∀ z : Int, D.d2 z = 0 →
      ((∃ x : Int, conoD3 C D f x = (z, 0)) ↔
        ∃ x : Int, C.d2 x = 0 ∧ z = f.f2 x)) ∧
    (∀ x : Int, (∃ y : Int, D.d1 y = f.f0 x) ↔
      ∃ y : Int, conoD1 C D f (y, x) = 0) ∧
    (∀ x : Int, C.d1 x = 0 →
      ((∃ y : Int, D.d2 y = f.f1 x) ↔
        ∃ y : Int, conoD2 C D f (y, x) = (0, 0))) ∧
    (∀ x : Int, C.d2 x = 0 →
      (f.f2 x = 0 ↔ conoD3 C D f x = (0, 0))) :=
  ⟨fun z => exactitud_H0_D z,
   fun z hz => exactitud_H1_D z hz,
   fun z hz => exactitud_H2_D z hz,
   fun x => exactitud_H0_C x,
   fun x hx => exactitud_H1_C x hx,
   fun x hx => exactitud_H2_C x hx⟩

/-! ## 4. Criterio constructivo de cuasi-isomorfismo -/

/-- Aciclicidad completa de `Cone(f)` en los cuatro grados. -/
def ConoAciclico : Prop :=
  (∀ z : Int, ∃ p : Int × Int, conoD1 C D f p = z) ∧
  (∀ p : Int × Int, conoD1 C D f p = 0 →
    ∃ q : Int × Int, conoD2 C D f q = p) ∧
  (∀ p : Int × Int, conoD2 C D f p = (0, 0) →
    ∃ w : Int, conoD3 C D f w = p) ∧
  (∀ x : Int, conoD3 C D f x = (0, 0) → x = 0)

/-- **Grado `0`**: si el cono es aciclico, `f_*` es sobreyectiva y su nucleo
esta formado por fronteras de `C`. -/
theorem cuasi_iso_grado0 (h : ConoAciclico (C := C) (D := D) (f := f)) :
    (∀ z : Int, ∃ x : Int, ∃ y : Int, D.d1 y = z - f.f0 x) ∧
    (∀ x : Int, (∃ y : Int, D.d1 y = f.f0 x) → ∃ y : Int, C.d1 y = x) := by
  constructor
  · intro z
    obtain ⟨⟨y, x⟩, hz⟩ := h.1 z
    refine ⟨x, y, ?_⟩
    simp [conoD1] at hz ⊢
    omega
  · intro x hx
    obtain ⟨y, hy⟩ := (exactitud_H0_C (C := C) (D := D) (f := f) x).1 hx
    obtain ⟨⟨y2, x1⟩, hq⟩ := h.2.1 (y, x) hy
    have h2 : -(C.d1 x1) = x := by
      simpa [conoD2] using congrArg Prod.snd hq
    exact ⟨-x1, by rw [UnificacionMaestraH40.d1_neg C x1]; omega⟩

/-- **Grado `1`**: si el cono es aciclico, `f_*` es sobreyectiva y su nucleo
esta formado por fronteras de `C`. -/
theorem cuasi_iso_grado1 (h : ConoAciclico (C := C) (D := D) (f := f)) :
    (∀ z : Int, D.d1 z = 0 →
      ∃ x : Int, C.d1 x = 0 ∧ ∃ y : Int, D.d2 y = z - f.f1 x) ∧
    (∀ x x' : Int, C.d1 x = 0 → C.d1 x' = 0 →
      (∃ y : Int, D.d2 y = f.f1 x - f.f1 x') →
      ∃ y : Int, C.d2 y = x - x') := by
  constructor
  · intro z hz
    have hcyc : conoD1 C D f (z, 0) = 0 := by
      show D.d1 z + f.f0 0 = 0
      rw [hz, aditivo_cero f.f0 f.f0_add]
      omega
    obtain ⟨⟨y2, x1⟩, hq⟩ := h.2.1 (z, 0) hcyc
    have h1 : D.d2 y2 + f.f1 x1 = z := by
      simpa [conoD2] using congrArg Prod.fst hq
    have h2 : -(C.d1 x1) = 0 := by
      simpa [conoD2] using congrArg Prod.snd hq
    exact ⟨x1, by omega, y2, by omega⟩
  · intro x x' hx hx' hd
    obtain ⟨y, hy⟩ := hd
    have hsub : f.f1 (x - x') = f.f1 x - f.f1 x' :=
      aditivo_sub f.f1 f.f1_add x x'
    have hq0 : conoD2 C D f (-y, x - x') = (0, 0) := by
      show (D.d2 (-y) + f.f1 (x - x'), -(C.d1 (x - x'))) = (0, 0)
      rw [UnificacionMaestraH40.d2_neg D y, hsub]
      have hcx : C.d1 (x - x') = 0 := by
        have hcx' := aditivo_sub C.d1 C.d1_add x x'
        rw [hx, hx'] at hcx'
        omega
      rw [hcx]
      exact Prod.ext (by omega) rfl
    obtain ⟨w, hw⟩ := h.2.2.1 (-y, x - x') hq0
    have h2 : -(C.d2 w) = x - x' := by
      simpa [conoD3] using congrArg Prod.snd hw
    exact ⟨-w, by rw [UnificacionMaestraH40.d2_neg C w]; omega⟩

/-- **Grado `2`**: si el cono es aciclico, `f_*` es sobreyectiva y su nucleo
es trivial. -/
theorem cuasi_iso_grado2 (h : ConoAciclico (C := C) (D := D) (f := f)) :
    (∀ z : Int, D.d2 z = 0 →
      ∃ x : Int, C.d2 x = 0 ∧ z = f.f2 x) ∧
    (∀ x : Int, C.d2 x = 0 → f.f2 x = 0 → x = 0) := by
  constructor
  · intro z hz
    have hcyc : conoD2 C D f (z, 0) = (0, 0) := by
      show (D.d2 z + f.f1 0, -(C.d1 0)) = (0, 0)
      rw [hz, aditivo_cero f.f1 f.f1_add, aditivo_cero C.d1 C.d1_add]
      rfl
    obtain ⟨w, hw⟩ := h.2.2.1 (z, 0) hcyc
    have h1 : f.f2 w = z := by
      simpa [conoD3] using congrArg Prod.fst hw
    have h2 : -(C.d2 w) = 0 := by
      simpa [conoD3] using congrArg Prod.snd hw
    exact ⟨w, by omega, by omega⟩
  · intro x hx hfx
    have hq : conoD3 C D f x = (0, 0) := by
      show (f.f2 x, -(C.d2 x)) = (0, 0)
      rw [hfx, hx]
      rfl
    exact h.2.2.2 x hq

/-- **Criterio de cuasi-isomorfismo.**  Si `Cone(f)` es aciclico, `f_*` es
inyectiva y sobreyectiva en los grados `0`, `1` y `2`. -/
theorem cuasi_isomorfismo (h : ConoAciclico (C := C) (D := D) (f := f)) :
    ((∀ z : Int, ∃ x : Int, ∃ y : Int, D.d1 y = z - f.f0 x) ∧
     (∀ x : Int, (∃ y : Int, D.d1 y = f.f0 x) → ∃ y : Int, C.d1 y = x)) ∧
    ((∀ z : Int, D.d1 z = 0 →
      ∃ x : Int, C.d1 x = 0 ∧ ∃ y : Int, D.d2 y = z - f.f1 x) ∧
     (∀ x x' : Int, C.d1 x = 0 → C.d1 x' = 0 →
      (∃ y : Int, D.d2 y = f.f1 x - f.f1 x') →
      ∃ y : Int, C.d2 y = x - x')) ∧
    ((∀ z : Int, D.d2 z = 0 →
      ∃ x : Int, C.d2 x = 0 ∧ z = f.f2 x) ∧
     (∀ x : Int, C.d2 x = 0 → f.f2 x = 0 → x = 0)) :=
  ⟨cuasi_iso_grado0 h, cuasi_iso_grado1 h, cuasi_iso_grado2 h⟩

/-! ## 5. D'Ocagne y divisibilidad de escalas Pell-3 -/

/-- `a_n = b_{n+1} - 2 b_n`. -/
theorem parMu_a_eq (n : Nat) :
    (parMu n).1 = (parMu (n + 1)).2 - 2 * (parMu n).2 := by
  rw [parMu_succ]
  omega

/-- Forma de D'Ocagne con indices no negativos:
`b_{n-m} = b_n a_m - a_n b_m`. -/
theorem docagne_aux (m n : Nat) (h : m ≤ n) :
    (parMu (n - m)).2 =
      (parMu n).2 * (parMu m).1 - (parMu n).1 * (parMu m).2 := by
  have ha := (pell_adicion m (n - m)).1
  have hb := (pell_adicion m (n - m)).2
  rw [Nat.add_sub_of_le h] at ha hb
  have hnorm := pell3_invariante_inflacion m
  grind

/-- **Identidad de D'Ocagne** para la sucesion `b_n` de Pell-3. -/
theorem docagne_pell3 (m n : Nat) (h : m ≤ n) :
    (parMu (m + 1)).2 * (parMu n).2 -
      (parMu m).2 * (parMu (n + 1)).2 = (parMu (n - m)).2 := by
  have haux := docagne_aux m n h
  have hm := parMu_a_eq m
  have hn := parMu_a_eq n
  grind

/-- **Divisibilidad fuerte de escalas Pell-3**: `b_m` divide a `b_{k m}`. -/
theorem divisibilidad_escalas_pell3 (k m : Nat) :
    (parMu m).2 ∣ (parMu (k * m)).2 := by
  induction k with
  | zero =>
      refine ⟨0, ?_⟩
      simp [parMu]
  | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      have hadd := (pell_adicion (k * m) m).2
      rw [Nat.succ_mul] at *
      rw [hadd, hc]
      refine ⟨(parMu (k * m)).1 + (parMu m).1 * c, ?_⟩
      grind

/-- Ejemplos de D'Ocagne. -/
theorem docagne_ejemplos :
    (parMu 3).2 * (parMu 5).2 - (parMu 2).2 * (parMu 6).2 =
      (parMu 3).2 ∧
    (parMu 7).2 * (parMu 7).2 - (parMu 6).2 * (parMu 8).2 =
      (parMu 1).2 := by
  decide

/-- Ejemplos de divisibilidad de escalas. -/
theorem divisibilidad_ejemplos :
    (parMu 2).2 ∣ (parMu 8).2 ∧
    (parMu 3).2 ∣ (parMu 9).2 ∧
    (parMu 4).2 ∣ (parMu 12).2 := by
  decide

/-! ## 6. Sello conjunto -/

/-- **Cierre H42**: centralizador diedral del Spectre, cancelacion orbital,
escalado exacto por `24`, sucesion larga exacta, cuasi-isomorfismo y leyes
Pell-3 en un solo teorema. -/
theorem cierre_h42 (C D : UnificacionMaestraH40.Complejo3Int)
    (f : AplicacionCadena3 C D) (v : Z12) (m n k : Nat) (hmn : m ≤ n) :
    mulM4 specM rotM = mulM4 rotM specM ∧
    mulM4 specM conjM = mulM4 conjM specM ∧
    (∀ M : M4, M ∈ d12M → mulM4 specM M = mulM4 M specM) ∧
    (∀ j : Nat, ∀ M : M4, M ∈ d12M →
      mulM4 (potenciaM4 specM j) M = mulM4 M (potenciaM4 specM j)) ∧
    sumaLista ((List.range 12).map (fun i => actM4 (potenciaM4 rotM i) v)) = ceroZ ∧
    sumaLista ((List.range 6).map (fun i => actM4 (potenciaM4 rotM (2*i)) v)) = ceroZ ∧
    sumaI (d12M.map (fun M => formaCuadratica4 GH (actM4 M v))) =
      24 * formaCuadratica4 GH v ∧
    sumaI (d12M.map (fun M => formaCuadratica4 GK (actM4 M v))) =
      24 * formaCuadratica4 GK v ∧
    (∀ z : Int, (∃ p : Int × Int, conoD1 C D f p = z) ↔
      ∃ x : Int, ∃ y : Int, D.d1 y = z - f.f0 x) ∧
    (∀ z : Int, D.d1 z = 0 →
      ((∃ p : Int × Int, conoD2 C D f p = (z, 0)) ↔
        ∃ x : Int, C.d1 x = 0 ∧ ∃ y : Int, D.d2 y = z - f.f1 x)) ∧
    (∀ z : Int, D.d2 z = 0 →
      ((∃ x : Int, conoD3 C D f x = (z, 0)) ↔
        ∃ x : Int, C.d2 x = 0 ∧ z = f.f2 x)) ∧
    (∀ x : Int, (∃ y : Int, D.d1 y = f.f0 x) ↔
      ∃ y : Int, conoD1 C D f (y, x) = 0) ∧
    (∀ x : Int, C.d1 x = 0 →
      ((∃ y : Int, D.d2 y = f.f1 x) ↔
        ∃ y : Int, conoD2 C D f (y, x) = (0, 0))) ∧
    (∀ x : Int, C.d2 x = 0 →
      (f.f2 x = 0 ↔ conoD3 C D f x = (0, 0))) ∧
    (parMu (m + 1)).2 * (parMu n).2 -
      (parMu m).2 * (parMu (n + 1)).2 = (parMu (n - m)).2 ∧
    (parMu m).2 ∣ (parMu (k * m)).2 := by
  refine ⟨spectre_conmuta_rotacion, spectre_conmuta_conjugacion,
    fun M hM => spectre_conmuta_mem_d12M M hM,
    fun j M hM => potencia_specM_conmuta_mem j M hM,
    anulacion_orbita_dodecagonal v, anulacion_orbita_hexagonal v,
    energia_orbita_GH v, energia_orbita_GK v, ?_, ?_, ?_, ?_, ?_, ?_,
    docagne_pell3 m n hmn, divisibilidad_escalas_pell3 k m⟩
  · exact fun z => exactitud_H0_D z
  · exact fun z hz => exactitud_H1_D z hz
  · exact fun z hz => exactitud_H2_D z hz
  · exact fun x => exactitud_H0_C x
  · exact fun x hx => exactitud_H1_C x hx
  · exact fun x hx => exactitud_H2_C x hx

/-! ## 7. Certificado de axiomas -/

#print axioms specM_act
#print axioms act_mulM4
#print axioms spectre_conmuta_rotacion
#print axioms spectre_conmuta_conjugacion
#print axioms conmuta_mul
#print axioms conmuta_potencia
#print axioms spectre_conmuta_potencia_rot
#print axioms spectre_conmuta_reflejo
#print axioms spectre_conmuta_mem_d12M
#print axioms potencia_specM_conmuta_mem
#print axioms act_sumaM4
#print axioms act_sumaMat
#print axioms suma_potencias_rot
#print axioms suma_potencias_rot_par
#print axioms anulacion_orbita_dodecagonal
#print axioms anulacion_orbita_hexagonal
#print axioms energia_isometria
#print axioms suma_energia
#print axioms energia_orbita_GH
#print axioms energia_orbita_GK
#print axioms cancelacion_orbital_y_energia
#print axioms aditivo_sub
#print axioms exactitud_H0_D
#print axioms exactitud_H1_D
#print axioms exactitud_H2_D
#print axioms exactitud_H0_C
#print axioms exactitud_H1_C
#print axioms exactitud_H2_C
#print axioms sucesion_larga_exacta
#print axioms cuasi_iso_grado0
#print axioms cuasi_iso_grado1
#print axioms cuasi_iso_grado2
#print axioms cuasi_isomorfismo
#print axioms parMu_a_eq
#print axioms docagne_aux
#print axioms docagne_pell3
#print axioms divisibilidad_escalas_pell3
#print axioms docagne_ejemplos
#print axioms divisibilidad_ejemplos
#print axioms cierre_h42

end CentralizadorSpectreSucesionConoPellH42
