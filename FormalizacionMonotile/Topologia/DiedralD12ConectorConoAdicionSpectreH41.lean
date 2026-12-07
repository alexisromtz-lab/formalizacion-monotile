import FormalizacionMonotile.Topologia.UnificacionMaestraH40

/-!
# DiedralD12ConectorConoAdicionSpectreH41

H40 unio norma, Cassini, inflacion/deflacion y el cono de la identidad.  H41
anade el **grupo** que actua sobre esa geometria y la maquinaria exacta que
faltaba para una aplicacion de cadena arbitraria:

* **Accion integral de `D12` sobre el reticulo hermitico.**  Los generadores
  `M_zeta12 = [[0,0,0,-1],[1,0,0,0],[0,1,0,1],[0,0,1,0]]` (giro de `30`
  grados) y `M_conj = [[1,0,1,0],[0,1,0,0],[0,0,-1,0],[0,-1,0,-1]]`
  (conjugacion `zeta -> zeta^-1`) cumplen
  `M_zeta12^12 = I`, `M_zeta12^6 = -I`, `det M_zeta12 = 1`,
  `M_conj^2 = I`, `det M_conj = 1` y
  `M_conj M_zeta12 M_conj = M_zeta12^11 = M_zeta12^-1`.
  Las `24` aplicaciones `M_zeta12^k` y `M_conj M_zeta12^k` son distintas
  (se distinguen por la firma de sus dos primeras columnas) y todas son
  isometrias simultaneas de las dos formas de Gram:
  `M^T G_H M = G_H` y `M^T G_K M = G_K`.  El certificado se cierra
  estructuralmente: `IsIsometria` es cerrada por producto e identidad, los
  generadores lo son por `decide`, y la induccion cubre las 24.
* **Conector exacto de una aplicacion de cadena general.**  Para complejos
  `C, D` de tres terminos y `f = (f0,f1,f2) : C -> D` con
  `f0 d1^C = d1^D f1` y `f1 d2^C = d2^D f2`, el cono
  `d1(y,x) = d1^D y + f0 x`,
  `d2(z,x1) = (d2^D z + f1 x1, -d1^C x1)`,
  `d3(x2) = (f2 x2, -d2^C x2)`
  tiene `d1 d2 = 0` y `d2 d3 = 0`; la inclusion `j(y) = (y,0)` manda ciclos
  a ciclos y fronteras a fronteras, y el conector `delta(y,x) = x` cumple
  `delta1(d2 p) = -d1^C(delta1 p)`, `delta2(d3 x) = -d2^C x` y, sobre
  ciclos, `ker delta = im j`.  Esto generaliza el cono de la identidad de
  H40 a cualquier aplicacion de cadena.
* **Adicion y duplicacion de Pell-3.**  Para todo `m,n`,
  `a_{m+n} = a_m a_n + 3 b_m b_n`,
  `b_{m+n} = a_m b_n + b_m a_n`; y para todo `n`,
  `a_{2n} = 2 a_n^2 - 1 = a_n^2 + 3 b_n^2`, `b_{2n} = 2 a_n b_n`.
  La duplicacion usa la invariante `a_n^2 - 3 b_n^2 = 1` de H36.
* **Cierre H41.**  Las tres capas (grupo `D12`, conector del cono y leyes de
  Pell) se instancian juntas en `cierre_h41`.

## Lectura geometrica

`M_zeta12` es el giro hexagonal de `30` grados y `M_conj` la simetria axial
de `D12`; juntos generan las `24` simetrias del reticulo `A2 + A2`.  El
conector `delta` es la coordenada que olvida la parte `D` del cono y conserva
la parte `C` cambiada de signo: la sucesion exacta corta
`0 -> D -> cono(f) -> C[1] -> 0` leida en grados positivos.  Las leyes de
Pell dicen que sumar exponentes de `mu = 2 + sqrt3` es multiplicar enteros
cuadraticos, y que duplicar un exponente es elevar al cuadrado: la misma
operacion que infla el Spectre.

Frontera de confianza: aritmetica exacta sobre `Int`, sin `sorry`, sin
`native_decide`, sin Mathlib y sin axiomas propios.  Los unicos axiomas que
puede usar el kernel son `propext`, `Classical.choice` y `Quot.sound`
(donde el cierre de listas o `decide` los necesite).
-/

open AnomaliaCubicaHodgeNormaZ12H32
open ReticuloHermiticoConoDiferencialH39
open WeylA2DihedroD12PoincareH33
open UnificacionMaestraH40
open InflacionSpectreZ12EulerHodgeH35
open Pell3CartanKillingSpectreH36

namespace DiedralD12ConectorConoAdicionSpectreH41

set_option maxHeartbeats 1000000

def rotM : M4 :=
  { a00 := 0, a01 := 0, a02 := 0, a03 := -1
    a10 := 1, a11 := 0, a12 := 0, a13 := 0
    a20 := 0, a21 := 1, a22 := 0, a23 := 1
    a30 := 0, a31 := 0, a32 := 1, a33 := 0 }

def conjM : M4 :=
  { a00 := 1, a01 := 0, a02 := 1, a03 := 0
    a10 := 0, a11 := 1, a12 := 0, a13 := 0
    a20 := 0, a21 := 0, a22 := -1, a23 := 0
    a30 := 0, a31 := -1, a32 := 0, a33 := -1 }

def potenciaM4 (A : M4) : Nat → M4
  | 0 => idM4
  | n+1 => mulM4 A (potenciaM4 A n)

theorem mulM4_asoc (A B C : M4) :
    mulM4 (mulM4 A B) C = mulM4 A (mulM4 B C) := by
  obtain ⟨a00, a01, a02, a03, a10, a11, a12, a13,
          a20, a21, a22, a23, a30, a31, a32, a33⟩ := A
  obtain ⟨b00, b01, b02, b03, b10, b11, b12, b13,
          b20, b21, b22, b23, b30, b31, b32, b33⟩ := B
  obtain ⟨c00, c01, c02, c03, c10, c11, c12, c13,
          c20, c21, c22, c23, c30, c31, c32, c33⟩ := C
  simp [mulM4]
  grind

theorem transposeM4_mul (A B : M4) :
    transposeM4 (mulM4 A B) = mulM4 (transposeM4 B) (transposeM4 A) := by
  obtain ⟨a00, a01, a02, a03, a10, a11, a12, a13,
          a20, a21, a22, a23, a30, a31, a32, a33⟩ := A
  obtain ⟨b00, b01, b02, b03, b10, b11, b12, b13,
          b20, b21, b22, b23, b30, b31, b32, b33⟩ := B
  simp [mulM4, transposeM4]
  grind

theorem mulM4_id_izq (A : M4) : mulM4 idM4 A = A := by
  obtain ⟨a00, a01, a02, a03, a10, a11, a12, a13,
          a20, a21, a22, a23, a30, a31, a32, a33⟩ := A
  simp [mulM4, idM4]

theorem mulM4_id_der (A : M4) : mulM4 A idM4 = A := by
  obtain ⟨a00, a01, a02, a03, a10, a11, a12, a13,
          a20, a21, a22, a23, a30, a31, a32, a33⟩ := A
  simp [mulM4, idM4]

theorem transposeM4_id : transposeM4 idM4 = idM4 := by
  simp [transposeM4, idM4]

def IsIsometria (G M : M4) : Prop :=
  mulM4 (transposeM4 M) (mulM4 G M) = G

theorem isometria_id (G : M4) : IsIsometria G idM4 := by
  unfold IsIsometria
  rw [transposeM4_id, mulM4_id_izq, mulM4_id_der]

theorem isometria_mul {G M N : M4} (hM : IsIsometria G M) (hN : IsIsometria G N) :
    IsIsometria G (mulM4 M N) := by
  unfold IsIsometria at *
  rw [transposeM4_mul]
  calc
    mulM4 (mulM4 (transposeM4 N) (transposeM4 M)) (mulM4 G (mulM4 M N))
        = mulM4 (transposeM4 N)
            (mulM4 (transposeM4 M) (mulM4 G (mulM4 M N))) := by
          rw [mulM4_asoc]
    _ = mulM4 (transposeM4 N)
            (mulM4 (mulM4 (transposeM4 M) (mulM4 G M)) N) := by
          rw [← mulM4_asoc G M N, ← mulM4_asoc (transposeM4 M) (mulM4 G M) N]
    _ = mulM4 (transposeM4 N) (mulM4 G N) := by rw [hM]
    _ = G := hN



theorem isometria_rot_GH : IsIsometria GH rotM := by
  unfold IsIsometria
  decide

theorem isometria_rot_GK : IsIsometria GK rotM := by
  unfold IsIsometria
  decide

theorem isometria_conj_GH : IsIsometria GH conjM := by
  unfold IsIsometria
  decide

theorem isometria_conj_GK : IsIsometria GK conjM := by
  unfold IsIsometria
  decide

theorem isometria_potencia_rot_GH (n : Nat) :
    IsIsometria GH (potenciaM4 rotM n) := by
  induction n with
  | zero => simpa [potenciaM4] using isometria_id GH
  | succ n ih => simpa [potenciaM4] using isometria_mul isometria_rot_GH ih

theorem isometria_potencia_rot_GK (n : Nat) :
    IsIsometria GK (potenciaM4 rotM n) := by
  induction n with
  | zero => simpa [potenciaM4] using isometria_id GK
  | succ n ih => simpa [potenciaM4] using isometria_mul isometria_rot_GK ih

def reflejo (k : Nat) : M4 := mulM4 conjM (potenciaM4 rotM k)

theorem isometria_reflejo_GH (k : Nat) : IsIsometria GH (reflejo k) :=
  isometria_mul isometria_conj_GH (isometria_potencia_rot_GH k)

theorem isometria_reflejo_GK (k : Nat) : IsIsometria GK (reflejo k) :=
  isometria_mul isometria_conj_GK (isometria_potencia_rot_GK k)

def d12M : List M4 := (List.range 12).map (fun k => potenciaM4 rotM k) ++
                      (List.range 12).map reflejo

def firma (M : M4) : Z12 × Z12 :=
  ((M.a00, M.a10, M.a20, M.a30), (M.a01, M.a11, M.a21, M.a31))

theorem d12M_longitud : d12M.length = 24 := by decide

theorem nodup_of_map_nodup {alpha beta : Type} (f : alpha → beta) {l : List alpha}
    (h : (l.map f).Nodup) : l.Nodup := by
  unfold List.Nodup at *
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
      rw [List.map_cons, List.pairwise_cons] at h
      rw [List.pairwise_cons]
      exact ⟨fun b hb hab =>
        h.1 (f b) (List.mem_map_of_mem hb) (congrArg f hab), ih h.2⟩

theorem d12M_firmas_nodup : (d12M.map firma).Nodup := by decide

theorem d12M_nodup : d12M.Nodup :=
  nodup_of_map_nodup firma d12M_firmas_nodup



/-! Identidades cerradas de los generadores -/

theorem orden_rotacion_doce : potenciaM4 rotM 12 = idM4 := by decide

theorem rotacion_seis_menos_uno : potenciaM4 rotM 6 = escalaM4 (-1) idM4 := by decide

theorem det_rot : detM4 rotM = 1 := by decide

theorem involucion_conjugacion : mulM4 conjM conjM = idM4 := by decide

theorem det_conj : detM4 conjM = 1 := by decide

theorem relacion_conjugacion :
    mulM4 (mulM4 conjM rotM) conjM = potenciaM4 rotM 11 := by decide

theorem rot_por_once :
    mulM4 rotM (potenciaM4 rotM 11) = idM4 := by decide

/-! Cobertura de las 24 isometrias -/

theorem isometria_de_mem_d12M {M : M4} (h : M ∈ d12M) :
    IsIsometria GH M ∧ IsIsometria GK M := by
  unfold d12M at h
  rw [List.mem_append] at h
  rcases h with h | h
  · rw [List.mem_map] at h
    obtain ⟨k, _, rfl⟩ := h
    exact ⟨isometria_potencia_rot_GH k, isometria_potencia_rot_GK k⟩
  · rw [List.mem_map] at h
    obtain ⟨k, _, rfl⟩ := h
    exact ⟨isometria_reflejo_GH k, isometria_reflejo_GK k⟩

theorem certificado_d12 :
    d12M.length = 24 ∧ d12M.Nodup ∧
    (∀ M : M4, M ∈ d12M → IsIsometria GH M ∧ IsIsometria GK M) :=
  ⟨d12M_longitud, d12M_nodup, fun _ h => isometria_de_mem_d12M h⟩



/-! Aplicacion de cadena general y cono -/

structure AplicacionCadena3 (C D : Complejo3Int) where
  f0 : Int → Int
  f1 : Int → Int
  f2 : Int → Int
  f0_add : ∀ x y : Int, f0 (x + y) = f0 x + f0 y
  f1_add : ∀ x y : Int, f1 (x + y) = f1 x + f1 y
  f2_add : ∀ x y : Int, f2 (x + y) = f2 x + f2 y
  f0_d1 : ∀ x : Int, f0 (C.d1 x) = D.d1 (f1 x)
  f1_d2 : ∀ x : Int, f1 (C.d2 x) = D.d2 (f2 x)

theorem aditivo_cero (f : Int → Int)
    (hf : ∀ x y : Int, f (x + y) = f x + f y) : f 0 = 0 := by
  have h := hf 0 0
  rw [show (0 : Int) + 0 = 0 by omega] at h
  omega

theorem aditivo_neg (f : Int → Int)
    (hf : ∀ x y : Int, f (x + y) = f x + f y) (x : Int) :
    f (-x) = -f x := by
  have h := hf x (-x)
  rw [show x + (-x) = (0 : Int) by omega, aditivo_cero f hf] at h
  omega

def conoD1 (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (p : Int × Int) : Int :=
  D.d1 p.1 + f.f0 p.2

def conoD2 (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (p : Int × Int) : Int × Int :=
  (D.d2 p.1 + f.f1 p.2, -(C.d1 p.2))

def conoD3 (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (x : Int) : Int × Int :=
  (f.f2 x, -(C.d2 x))

theorem cono_d1_d2_cero (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (p : Int × Int) : conoD1 C D f (conoD2 C D f p) = 0 := by
  obtain ⟨z, x⟩ := p
  show D.d1 (D.d2 z + f.f1 x) + f.f0 (-(C.d1 x)) = 0
  rw [D.d1_add, D.d1_d2, aditivo_neg f.f0 f.f0_add (C.d1 x), f.f0_d1 x]
  omega

theorem cono_d2_d3_cero (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (x : Int) : conoD2 C D f (conoD3 C D f x) = (0, 0) := by
  show (D.d2 (f.f2 x) + f.f1 (-(C.d2 x)), -(C.d1 (-(C.d2 x)))) = (0, 0)
  rw [aditivo_neg f.f1 f.f1_add (C.d2 x), f.f1_d2 x,
      aditivo_neg C.d1 C.d1_add (C.d2 x), C.d1_d2 x]
  exact Prod.ext (by omega) (by omega)

theorem cono_diferencial_cuadrado_cero (C D : Complejo3Int)
    (f : AplicacionCadena3 C D) (p : Int × Int) (x : Int) :
    conoD1 C D f (conoD2 C D f p) = 0 ∧
    conoD2 C D f (conoD3 C D f x) = (0, 0) :=
  ⟨cono_d1_d2_cero C D f p, cono_d2_d3_cero C D f x⟩

/-! Inclusion y conector del cono -/

def inclusion1 (y : Int) : Int × Int := (y, 0)

def inclusion2 (z : Int) : Int × Int := (z, 0)

def conector1 (p : Int × Int) : Int := p.2

def conector2 (p : Int × Int) : Int := p.2

theorem inclusion_es_cadena (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (y z : Int) :
    conoD1 C D f (inclusion1 y) = D.d1 y ∧
    conoD2 C D f (inclusion2 z) = inclusion1 (D.d2 z) := by
  constructor
  · show D.d1 y + f.f0 0 = D.d1 y
    rw [aditivo_cero f.f0 f.f0_add]
    omega
  · show (D.d2 z + f.f1 0, -(C.d1 0)) = (D.d2 z, 0)
    rw [aditivo_cero f.f1 f.f1_add, aditivo_cero C.d1 C.d1_add]
    exact Prod.ext (by omega) (by omega)

theorem inclusion_ciclos (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (y z : Int) (hy : D.d1 y = 0) (hz : D.d2 z = 0) :
    conoD1 C D f (inclusion1 y) = 0 ∧
    conoD2 C D f (inclusion2 z) = (0, 0) := by
  obtain ⟨h1, h2⟩ := inclusion_es_cadena C D f y z
  rw [h1, hy, h2, hz]
  exact ⟨rfl, rfl⟩

theorem inclusion_fronteras (C D : Complejo3Int)
    (f : AplicacionCadena3 C D) (w : Int) :
    conoD2 C D f (inclusion2 w) = inclusion1 (D.d2 w) :=
  (inclusion_es_cadena C D f 0 w).2

theorem conector1_diferencial (C D : Complejo3Int)
    (f : AplicacionCadena3 C D) (p : Int × Int) :
    conector1 (conoD2 C D f p) = -(C.d1 (conector1 p)) := rfl

theorem conector2_diferencial (C D : Complejo3Int)
    (f : AplicacionCadena3 C D) (x : Int) :
    conector2 (conoD3 C D f x) = -(C.d2 x) := rfl

theorem ker_conector1_ciclos (C D : Complejo3Int)
    (f : AplicacionCadena3 C D) (p : Int × Int)
    (hp : conoD1 C D f p = 0) :
    conector1 p = 0 ↔ ∃ y : Int, inclusion1 y = p := by
  obtain ⟨y, x⟩ := p
  constructor
  · intro hx
    simp [conector1] at hx
    refine ⟨y, ?_⟩
    show (y, 0) = (y, x)
    exact Prod.ext rfl (by omega)
  · rintro ⟨y', hy'⟩
    rw [← hy']
    rfl

theorem ker_conector2_ciclos (C D : Complejo3Int)
    (f : AplicacionCadena3 C D) (p : Int × Int)
    (hp : conoD2 C D f p = (0, 0)) :
    conector2 p = 0 ↔ ∃ z : Int, inclusion2 z = p := by
  obtain ⟨z, x⟩ := p
  constructor
  · intro hx
    simp [conector2] at hx
    refine ⟨z, ?_⟩
    show (z, 0) = (z, x)
    exact Prod.ext rfl (by omega)
  · rintro ⟨z', hz'⟩
    rw [← hz']
    rfl

theorem ker_conector_igual_imagen_ciclos (C D : Complejo3Int)
    (f : AplicacionCadena3 C D) :
    (∀ p : Int × Int, conoD1 C D f p = 0 →
      (conector1 p = 0 ↔ ∃ y : Int, inclusion1 y = p)) ∧
    (∀ p : Int × Int, conoD2 C D f p = (0, 0) →
      (conector2 p = 0 ↔ ∃ z : Int, inclusion2 z = p)) :=
  ⟨fun p hp => ker_conector1_ciclos C D f p hp,
   fun p hp => ker_conector2_ciclos C D f p hp⟩



/-! Leyes de adicion y duplicacion de Pell-3 -/

theorem pell_adicion (m n : Nat) :
    (parMu (m + n)).1 =
        (parMu m).1 * (parMu n).1 + 3 * ((parMu m).2 * (parMu n).2) ∧
    (parMu (m + n)).2 =
        (parMu m).1 * (parMu n).2 + (parMu m).2 * (parMu n).1 := by
  induction n with
  | zero =>
      constructor <;> simp [parMu]
  | succ n ih =>
      show (parMu (m + (n + 1))).1 =
          (parMu m).1 * (parMu (n + 1)).1 +
            3 * ((parMu m).2 * (parMu (n + 1)).2) ∧
        (parMu (m + (n + 1))).2 =
          (parMu m).1 * (parMu (n + 1)).2 +
            (parMu m).2 * (parMu (n + 1)).1
      rw [show m + (n + 1) = (m + n) + 1 by omega]
      rw [parMu_succ, parMu_succ, ih.1, ih.2]
      constructor <;> grind

theorem pell_duplicacion (n : Nat) :
    (parMu (2 * n)).1 =
        2 * ((parMu n).1 * (parMu n).1) - 1 ∧
    (parMu (2 * n)).1 =
        (parMu n).1 * (parMu n).1 +
          3 * ((parMu n).2 * (parMu n).2) ∧
    (parMu (2 * n)).2 =
        2 * ((parMu n).1 * (parMu n).2) := by
  have h := pell_adicion n n
  have hp := pell3_invariante_inflacion n
  rw [show 2 * n = n + n by omega]
  refine ⟨?_, h.1, ?_⟩
  · rw [h.1]
    grind
  · rw [h.2]
    grind

theorem pell_ejemplos :
    (parMu 6).1 = 1351 ∧ (parMu 6).2 = 780 ∧
    (parMu 12).1 = 3650401 ∧ (parMu 12).2 = 2107560 := by
  decide


/-! ## 6. Sello conjunto -/

/-- **Las 24 simetrias son isometrias simultaneas** de `G_H` y `G_K`. -/
theorem isometria_simultanea_GH_GK (M : M4) (h : M ∈ d12M) :
    IsIsometria GH M ∧ IsIsometria GK M :=
  isometria_de_mem_d12M h

/-- **El conector del cono es exacto** para cualquier aplicacion de cadena:
diferencial al cuadrado cero, inclusion que manda ciclos a ciclos y fronteras
a fronteras, conector que anticonmuta con el diferencial salvo signo, y
`ker delta = im j` sobre ciclos. -/
def ConectorExacto (C D : Complejo3Int) (f : AplicacionCadena3 C D) : Prop :=
    (∀ p : Int × Int, conoD1 C D f (conoD2 C D f p) = 0) ∧
    (∀ x : Int, conoD2 C D f (conoD3 C D f x) = (0, 0)) ∧
    (∀ y z : Int, D.d1 y = 0 → D.d2 z = 0 →
      conoD1 C D f (inclusion1 y) = 0 ∧
      conoD2 C D f (inclusion2 z) = (0, 0)) ∧
    (∀ w : Int, conoD2 C D f (inclusion2 w) = inclusion1 (D.d2 w)) ∧
    (∀ p : Int × Int,
      conector1 (conoD2 C D f p) = -(C.d1 (conector1 p))) ∧
    (∀ x : Int, conector2 (conoD3 C D f x) = -(C.d2 x)) ∧
    (∀ p : Int × Int, conoD1 C D f p = 0 →
      (conector1 p = 0 ↔ ∃ y : Int, inclusion1 y = p)) ∧
    (∀ p : Int × Int, conoD2 C D f p = (0, 0) →
      (conector2 p = 0 ↔ ∃ z : Int, inclusion2 z = p))

theorem conector_exacto (C D : Complejo3Int) (f : AplicacionCadena3 C D) :
    ConectorExacto C D f :=
  ⟨fun p => cono_d1_d2_cero C D f p,
   fun x => cono_d2_d3_cero C D f x,
   fun y z hy hz => inclusion_ciclos C D f y z hy hz,
   fun w => inclusion_fronteras C D f w,
   fun p => conector1_diferencial C D f p,
   fun x => conector2_diferencial C D f x,
   fun p hp => ker_conector1_ciclos C D f p hp,
   fun p hp => ker_conector2_ciclos C D f p hp⟩

/-- **Cierre H41**: grupo `D12` completo de isometrias, identidades cerradas de
los generadores, conector exacto del cono y leyes de adicion/duplicacion de
Pell-3, todo en un solo teorema. -/
theorem cierre_h41 (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (m n : Nat) :
    d12M.length = 24 ∧ d12M.Nodup ∧
    (∀ M : M4, M ∈ d12M → IsIsometria GH M ∧ IsIsometria GK M) ∧
    potenciaM4 rotM 12 = idM4 ∧
    potenciaM4 rotM 6 = escalaM4 (-1) idM4 ∧
    mulM4 conjM conjM = idM4 ∧
    mulM4 (mulM4 conjM rotM) conjM = potenciaM4 rotM 11 ∧
    detM4 rotM = 1 ∧ detM4 conjM = 1 ∧
    (parMu (m + n)).1 =
      (parMu m).1 * (parMu n).1 + 3 * ((parMu m).2 * (parMu n).2) ∧
    (parMu (m + n)).2 =
      (parMu m).1 * (parMu n).2 + (parMu m).2 * (parMu n).1 ∧
    (parMu (2 * n)).1 = 2 * ((parMu n).1 * (parMu n).1) - 1 ∧
    (parMu (2 * n)).2 = 2 * ((parMu n).1 * (parMu n).2) ∧
    ConectorExacto C D f :=
  ⟨d12M_longitud, d12M_nodup, fun _ h => isometria_de_mem_d12M h,
   orden_rotacion_doce, rotacion_seis_menos_uno, involucion_conjugacion,
   relacion_conjugacion, det_rot, det_conj,
   (pell_adicion m n).1, (pell_adicion m n).2,
   (pell_duplicacion n).1, (pell_duplicacion n).2.2,
   conector_exacto C D f⟩

/-! ## 7. Certificado de axiomas -/

#print axioms mulM4_asoc
#print axioms transposeM4_mul
#print axioms mulM4_id_izq
#print axioms mulM4_id_der
#print axioms transposeM4_id
#print axioms isometria_id
#print axioms isometria_mul
#print axioms isometria_rot_GH
#print axioms isometria_rot_GK
#print axioms isometria_conj_GH
#print axioms isometria_conj_GK
#print axioms isometria_potencia_rot_GH
#print axioms isometria_potencia_rot_GK
#print axioms isometria_reflejo_GH
#print axioms isometria_reflejo_GK
#print axioms nodup_of_map_nodup
#print axioms d12M_longitud
#print axioms d12M_firmas_nodup
#print axioms d12M_nodup
#print axioms orden_rotacion_doce
#print axioms rotacion_seis_menos_uno
#print axioms det_rot
#print axioms involucion_conjugacion
#print axioms det_conj
#print axioms relacion_conjugacion
#print axioms rot_por_once
#print axioms isometria_de_mem_d12M
#print axioms certificado_d12
#print axioms isometria_simultanea_GH_GK
#print axioms aditivo_cero
#print axioms aditivo_neg
#print axioms cono_d1_d2_cero
#print axioms cono_d2_d3_cero
#print axioms cono_diferencial_cuadrado_cero
#print axioms inclusion_es_cadena
#print axioms inclusion_ciclos
#print axioms inclusion_fronteras
#print axioms conector1_diferencial
#print axioms conector2_diferencial
#print axioms ker_conector1_ciclos
#print axioms ker_conector2_ciclos
#print axioms ker_conector_igual_imagen_ciclos
#print axioms conector_exacto
#print axioms pell_adicion
#print axioms pell_duplicacion
#print axioms pell_ejemplos
#print axioms cierre_h41


end DiedralD12ConectorConoAdicionSpectreH41
