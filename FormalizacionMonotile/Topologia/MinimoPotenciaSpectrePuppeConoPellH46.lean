import FormalizacionMonotile.Topologia.InvarianciaNormaSpectreCincoConoCassiniPellH45

/-!
# MinimoPotenciaSpectrePuppeConoPellH46

H45 cerro la reduccion lineal de las potencias del Spectre, la invariancia de
la norma ciclotomica y bicuadratica, la funtorialidad del cono, el lema de los
cinco constructivo y las identidades de Cassini con suma de indices.  H46
anade cuatro piezas:

* **Ecuacion cuadratica universal de `M_Spec^n`.**  Como `specM` tiene
  polinomio minimo `t^2 - 4t + 1`, toda potencia `X = specM^n` satisface
  `X^2 - 2 a_n X + I = 0`.  La prueba reduce `X` a la combinacion entera
  `combinacionM4 (a_n - 2 b_n) b_n` de H43 y usa la identidad de Pell-3
  `a_n^2 - 3 b_n^2 = 1`.
* **Polinomio caracteristico `(t^2 - 2 a_n t + 1)^2`.**  El polinomio se
  desarrolla como `t^4 - 4 a_n t^3 + (4 a_n^2 + 2) t^2 - 4 a_n t + 1`, y la
  traza de la potencia doble vale `tr(specM^(2n)) = 4 a_{2n} = 8 a_n^2 - 4`.
* **Polarizacion de las formas `G_H` y `G_K`.**  El par de formas de Gram se
  transforma bajo `specM^n` por la unidad `mu^(2n) = a_{2n} + b_{2n} sqrt 3`:
  `Q_H(specM^n v) = a_{2n} Q_H(v) + 3 b_{2n} Q_K(v)` y
  `Q_K(specM^n v) = b_{2n} Q_H(v) + a_{2n} Q_K(v)`.
* **Rotacion de Puppe `Cono(j) ~ C[1]`.**  Para la inclusion
  `j : D -> Cono(f)` se construye `Cono(j)` en grados `0..4`, se prueba que
  sus diferenciales cuadran, que la proyeccion `pi : Cono(j) -> C[1]` es un
  morfismo de complejos y que induce isomorfismos en homologia: `H_0 = 0` y
  los liftings e inversos explicitos en grados `1`, `2` y `3`.
* **Algebra de Pell-3.**  Multiplicacion, diferencia (`n >= m`) y triple
  escala: `a_{3n} = 4 a_n^3 - 3 a_n`, `b_{3n} = 12 b_n^3 + 3 b_n`.

Todo es aritmetica exacta sobre `Int`; sin `sorry`, sin `native_decide`, sin
Mathlib y sin axiomas propios.
-/

namespace MinimoPotenciaSpectrePuppeConoPellH46

set_option maxHeartbeats 1000000

open AnomaliaCubicaHodgeNormaZ12H32
open ReticuloHermiticoConoDiferencialH39
open WeylA2DihedroD12PoincareH33
open InflacionSpectreZ12EulerHodgeH35
open Pell3CartanKillingSpectreH36
open DiedralD12ConectorConoAdicionSpectreH41
open CentralizadorSpectreSucesionConoPellH42
open CayleyHamiltonSpectreNaturalidadConoPellH43
open DeflacionSpectreHomotopiaConoBezoutPellH44
open InvarianciaNormaSpectreCincoConoCassiniPellH45
open UnificacionMaestraH40

/-! ## 1. Ecuacion cuadratica universal de `M_Spec^n` -/

/-- La combinacion `u I + v M_Spec` es aditiva en `(u, v)`. -/
theorem combinacionM4_suma (u v u' v' : Int) :
    sumaM4 (combinacionM4 u v) (combinacionM4 u' v') =
      combinacionM4 (u + u') (v + v') := by
  simp [combinacionM4, sumaM4, escalaM4, idM4, specM]
  grind

/-- La combinacion `u I + v M_Spec` conmuta con el escalado. -/
theorem combinacionM4_escala (k u v : Int) :
    escalaM4 k (combinacionM4 u v) = combinacionM4 (k * u) (k * v) := by
  simp [combinacionM4, sumaM4, escalaM4, idM4, specM]
  grind

/-- La identidad es la combinacion `1 I + 0 M_Spec`. -/
theorem combinacionM4_uno : idM4 = combinacionM4 1 0 := by
  decide

/-- La matriz nula es la combinacion `0 I + 0 M_Spec`. -/
theorem combinacionM4_cero : combinacionM4 0 0 = ceroM4 := by
  decide

/-- **Producto en el anillo `Z[specM]`**:
`(u I + v M)(u' I + v' M) = (u u' - v v') I + (u v' + v u' + 4 v v') M`,
porque `M^2 = 4 M - I`. -/
theorem combinacionM4_mul (u v u' v' : Int) :
    mulM4 (combinacionM4 u v) (combinacionM4 u' v') =
      combinacionM4 (u * u' - v * v') (u * v' + v * u' + 4 * (v * v')) := by
  simp [combinacionM4, sumaM4, escalaM4, mulM4, idM4, specM]
  grind

/-- **Ecuacion cuadratica universal de la potencia del Spectre**:
`(specM^n)^2 - 2 a_n specM^n + I = 0`. -/
theorem cuadratica_potencia_spectre (n : Nat) :
    sumaM4
      (sumaM4
        (mulM4 (potenciaM4 specM n) (potenciaM4 specM n))
        (escalaM4 (-(2 * (parMu n).1)) (potenciaM4 specM n)))
      idM4 = ceroM4 := by
  rw [potencia_specM_forma n]
  rw [combinacionM4_mul, combinacionM4_escala, combinacionM4_uno]
  rw [combinacionM4_suma, combinacionM4_suma]
  have hI :
      ((parMu n).1 - 2 * (parMu n).2) *
          ((parMu n).1 - 2 * (parMu n).2) -
        (parMu n).2 * (parMu n).2 +
        (-(2 * (parMu n).1)) * ((parMu n).1 - 2 * (parMu n).2) + 1 = 0 := by
    have h := pell3_invariante_inflacion n
    grind
  have hM :
      ((parMu n).1 - 2 * (parMu n).2) * (parMu n).2 +
        (parMu n).2 * ((parMu n).1 - 2 * (parMu n).2) +
        4 * ((parMu n).2 * (parMu n).2) +
        (-(2 * (parMu n).1)) * (parMu n).2 + 0 = 0 := by
    grind
  rw [hI, hM]
  exact combinacionM4_cero

/-- **Polinomio minimo de la potencia**: el polinomio caracteristico
`(t^2 - 2 a_n t + 1)^2` se desarrolla con los coeficientes
`1, -4 a_n, 4 a_n^2 + 2, -4 a_n, 1`. -/
def polinomioPotencia (an t : Int) : Int :=
  (t * t - 2 * an * t + 1) * (t * t - 2 * an * t + 1)

/-- Desarrollo explicito de `(t^2 - 2 a t + 1)^2`. -/
theorem polinomio_potencia_expansion (an t : Int) :
    polinomioPotencia an t =
      t * t * t * t - 4 * an * (t * t * t) +
        (4 * (an * an) + 2) * (t * t) - 4 * an * t + 1 := by
  simp [polinomioPotencia]
  grind

/-- **Traza de la potencia doble**: `tr(specM^(2n)) = 8 a_n^2 - 4`. -/
theorem traza_potencia_doble (n : Nat) :
    trazaM4 (potenciaM4 specM (2 * n)) =
      8 * ((parMu n).1 * (parMu n).1) - 4 := by
  rw [traza_potencia_specM]
  have h := (pell_duplicacion n).1
  omega

/-- **Polinomio caracteristico de `specM^n`**: factorizacion
`(t^2 - 2 a_n t + 1)^2` y coherencia de la traza
`tr(specM^(2n)) = 4 a_{2n} = 8 a_n^2 - 4`. -/
theorem caracteristico_potencia_spectre (n : Nat) :
    (∀ t : Int,
      polinomioPotencia (parMu n).1 t =
        t * t * t * t - 4 * (parMu n).1 * (t * t * t) +
          (4 * ((parMu n).1 * (parMu n).1) + 2) * (t * t) -
          4 * (parMu n).1 * t + 1) ∧
    trazaM4 (potenciaM4 specM (2 * n)) = 4 * (parMu (2 * n)).1 ∧
    4 * (parMu (2 * n)).1 = 8 * ((parMu n).1 * (parMu n).1) - 4 := by
  refine ⟨fun t => polinomio_potencia_expansion _ _, ?_, ?_⟩
  · exact traza_potencia_specM (2 * n)
  · have h := (pell_duplicacion n).1
    omega

/-! ## 2. Polarizacion de las formas de Gram `G_H` y `G_K` -/

/-- La forma cuadratica es aditiva en la matriz de Gram. -/
theorem formaCuadratica4_suma (G1 G2 : M4) (v : Z12) :
    formaCuadratica4 (sumaM4 G1 G2) v =
      formaCuadratica4 G1 v + formaCuadratica4 G2 v := by
  simp [formaCuadratica4, sumaM4]
  grind

/-- La forma cuadratica es homogenea en la matriz de Gram. -/
theorem formaCuadratica4_escala (k : Int) (G : M4) (v : Z12) :
    formaCuadratica4 (escalaM4 k G) v = k * formaCuadratica4 G v := by
  simp [formaCuadratica4, escalaM4]
  grind

/-- **Forma cuadratica de una accion**: aplicar `M` y medir con `G` es medir
con la forma transportada `M^T G M`. -/
theorem formaCuadratica4_act_gram (G M : M4) (v : Z12) :
    formaCuadratica4 G (actM4 M v) = formaCuadratica4 (gramM4 G M) v := by
  rw [show formaCuadratica4 G (actM4 M v) =
      formaCuadratica4 (mulM4 (transposeM4 M) (mulM4 G M)) v from by
    simp [formaCuadratica4, actM4, mulM4, transposeM4]
    grind]
  unfold gramM4
  rw [← mulM4_asoc (transposeM4 M) G M]

/-- **Polarizacion de `(G_H, G_K)` bajo las potencias del Spectre**:
el par de formas se multiplica por la unidad `mu^(2n) = a_{2n} + b_{2n}
sqrt 3`, es decir,
`Q_H(X v) = a_{2n} Q_H(v) + 3 b_{2n} Q_K(v)` y
`Q_K(X v) = b_{2n} Q_H(v) + a_{2n} Q_K(v)`. -/
theorem polarizacion_formas_potencia_spectre (n : Nat) :
    (∀ v : Z12,
      formaCuadratica4 GH (actM4 (potenciaM4 specM n) v) =
        (parMu (2 * n)).1 * formaCuadratica4 GH v +
          3 * (parMu (2 * n)).2 * formaCuadratica4 GK v) ∧
    (∀ v : Z12,
      formaCuadratica4 GK (actM4 (potenciaM4 specM n) v) =
        (parMu (2 * n)).2 * formaCuadratica4 GH v +
          (parMu (2 * n)).1 * formaCuadratica4 GK v) := by
  constructor
  · intro v
    rw [formaCuadratica4_act_gram,
        (escalado_cuadratico_potencia_spectre n).1,
        formaCuadratica4_suma, formaCuadratica4_escala,
        formaCuadratica4_escala]
  · intro v
    rw [formaCuadratica4_act_gram,
        (escalado_cuadratico_potencia_spectre n).2,
        formaCuadratica4_suma, formaCuadratica4_escala,
        formaCuadratica4_escala]

/-! ## 3. Rotacion de Puppe: `Cono(j) ~ C[1]` -/

/-- Primer diferencial de `Cono(j)`, en grado `1`: `(y, x, w) |-> d1 y +
f0 x + w`. -/
def cjD1 (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (p : (Int × Int) × Int) : Int :=
  D.d1 p.1.1 + f.f0 p.1.2 + p.2

/-- Segundo diferencial de `Cono(j)`, en grado `2`. -/
def cjD2 (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (p : (Int × Int) × Int) : (Int × Int) × Int :=
  ((D.d2 p.1.1 + f.f1 p.1.2 + p.2, -(C.d1 p.1.2)), -(D.d1 p.2))

/-- Tercer diferencial de `Cono(j)`, en grado `3`. -/
def cjD3 (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (p : Int × Int) : (Int × Int) × Int :=
  ((f.f2 p.1 + p.2, -(C.d2 p.1)), -(D.d2 p.2))

/-- Cuarto diferencial de `Cono(j)`, en grado `4`; el termino es cero. -/
def cjD4 (_C _D : Complejo3Int) (_f : AplicacionCadena3 _C _D)
    (p : PEmpty) : Int × Int :=
  nomatch p

/-- Proyeccion de Puppe en grado `0`: `Cono(j)_0 = D_0` se envia al cero de
`C[1]_0`. -/
def puppePi0 (_C _D : Complejo3Int) (_f : AplicacionCadena3 _C _D)
    (_p : Int) : Int :=
  0

/-- Proyeccion de Puppe en grado `1`: se conserva la coordenada de `C_0`. -/
def puppePi1 (_C _D : Complejo3Int) (_f : AplicacionCadena3 _C _D)
    (p : (Int × Int) × Int) : Int :=
  p.1.2

/-- Proyeccion de Puppe en grado `2`: se conserva la coordenada de `C_1`. -/
def puppePi2 (_C _D : Complejo3Int) (_f : AplicacionCadena3 _C _D)
    (p : (Int × Int) × Int) : Int :=
  p.1.2

/-- Proyeccion de Puppe en grado `3`: se conserva la coordenada de `C_2`. -/
def puppePi3 (_C _D : Complejo3Int) (_f : AplicacionCadena3 _C _D)
    (p : Int × Int) : Int :=
  p.1

/-- **La proyeccion `pi : Cono(j) -> C[1]` es un morfismo de complejos**:
conmuta con los diferenciales, con el signo de la rotacion. -/
theorem pi_cono_inclusion_morfismo (C D : Complejo3Int)
    (f : AplicacionCadena3 C D) :
    (∀ p : (Int × Int) × Int,
      puppePi1 C D f (cjD2 C D f p) =
        -(C.d1 (puppePi2 C D f p))) ∧
    (∀ p : Int × Int,
      puppePi2 C D f (cjD3 C D f p) =
        -(C.d2 (puppePi3 C D f p))) ∧
    (∀ p : (Int × Int) × Int,
      puppePi0 C D f (cjD1 C D f p) = 0) ∧
    (∀ p : PEmpty, puppePi3 C D f (cjD4 C D f p) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    rfl
  · intro p
    rfl
  · intro p
    rfl
  · intro p
    exact nomatch p

/-- **`Cono(j)` es un complejo**: los diferenciales consecutivos componen
cero. -/
theorem cono_inclusion_cuadra (C D : Complejo3Int)
    (f : AplicacionCadena3 C D) :
    (∀ p : (Int × Int) × Int, cjD1 C D f (cjD2 C D f p) = 0) ∧
    (∀ p : Int × Int, cjD2 C D f (cjD3 C D f p) = ((0, 0), 0)) ∧
    (∀ p : PEmpty, cjD3 C D f (cjD4 C D f p) = ((0, 0), 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    obtain ⟨⟨z, x⟩, w⟩ := p
    show D.d1 (D.d2 z + f.f1 x + w) + f.f0 (-(C.d1 x)) +
        (-(D.d1 w)) = 0
    rw [D.d1_add (D.d2 z + f.f1 x) w, D.d1_add (D.d2 z) (f.f1 x),
        D.d1_d2 z, aditivo_neg f.f0 f.f0_add (C.d1 x), f.f0_d1 x]
    omega
  · intro p
    obtain ⟨z, w⟩ := p
    show ((D.d2 (f.f2 z + w) + f.f1 (-(C.d2 z)) + (-(D.d2 w)),
           -(C.d1 (-(C.d2 z)))), -(D.d1 (-(D.d2 w)))) = ((0, 0), 0)
    rw [D.d2_add (f.f2 z) w, aditivo_neg f.f1 f.f1_add (C.d2 z),
        f.f1_d2 z, aditivo_neg C.d1 C.d1_add (C.d2 z), C.d1_d2 z,
        aditivo_neg D.d1 D.d1_add (D.d2 w), D.d1_d2 w]
    simp only [Prod.mk.injEq]
    omega
  · intro p
    exact nomatch p

/-- **`H_0(Cono(j)) = 0`**: el primer diferencial es sobreyectivo. -/
theorem puppe_H0_trivial (C D : Complejo3Int)
    (f : AplicacionCadena3 C D) :
    ∀ z : Int, ∃ p : (Int × Int) × Int, cjD1 C D f p = z := by
  intro z
  refine ⟨((0, 0), z), ?_⟩
  show D.d1 0 + f.f0 0 + z = z
  rw [aditivo_cero D.d1 D.d1_add, aditivo_cero f.f0 f.f0_add]
  omega

/-- Ciclo de grado `1` que proyecta a `x`: `((0, x), -f0 x)`. -/
theorem puppe_ciclo1_lift (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (x : Int) :
    cjD1 C D f ((0, x), -(f.f0 x)) = 0 ∧
    puppePi1 C D f ((0, x), -(f.f0 x)) = x := by
  constructor
  · show D.d1 0 + f.f0 x + (-(f.f0 x)) = 0
    rw [aditivo_cero D.d1 D.d1_add]
    omega
  · rfl

/-- Si un ciclo de grado `1` proyecta a una frontera `C.d1 u`, entonces es
una frontera de `Cono(j)`. -/
theorem puppe_borde1_lift (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (p : (Int × Int) × Int) (hp : cjD1 C D f p = 0) (u : Int)
    (hu : puppePi1 C D f p = C.d1 u) :
    ∃ q : (Int × Int) × Int, cjD2 C D f q = p := by
  obtain ⟨⟨y, x⟩, w⟩ := p
  have hx : x = C.d1 u := by simpa [puppePi1] using hu
  subst x
  have hp' : D.d1 y + f.f0 (C.d1 u) + w = 0 := by
    simpa [cjD1] using hp
  refine ⟨((0, -u), y + f.f1 u), ?_⟩
  show ((D.d2 0 + f.f1 (-u) + (y + f.f1 u), -(C.d1 (-u))),
        -(D.d1 (y + f.f1 u))) = ((y, C.d1 u), w)
  rw [aditivo_cero D.d2 D.d2_add, aditivo_neg f.f1 f.f1_add u,
      aditivo_neg C.d1 C.d1_add u, D.d1_add y (f.f1 u), ← f.f0_d1 u]
  simp only [Prod.mk.injEq]
  omega

/-- Ciclo de grado `2` que proyecta a un ciclo `x`: `((0, x), -f1 x)`. -/
theorem puppe_ciclo2_lift (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (x : Int) (hx : C.d1 x = 0) :
    cjD2 C D f ((0, x), -(f.f1 x)) = ((0, 0), 0) ∧
    puppePi2 C D f ((0, x), -(f.f1 x)) = x := by
  constructor
  · show ((D.d2 0 + f.f1 x + (-(f.f1 x)), -(C.d1 x)),
          -(D.d1 (-(f.f1 x)))) = ((0, 0), 0)
    rw [aditivo_cero D.d2 D.d2_add, hx, aditivo_neg D.d1 D.d1_add (f.f1 x),
        ← f.f0_d1 x, hx, aditivo_cero f.f0 f.f0_add]
    simp only [Prod.mk.injEq]
    omega
  · rfl

/-- Si un ciclo de grado `2` proyecta a una frontera `C.d2 u`, entonces es
una frontera de `Cono(j)`. -/
theorem puppe_borde2_lift (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (p : (Int × Int) × Int) (hp : cjD2 C D f p = ((0, 0), 0)) (u : Int)
    (hu : puppePi2 C D f p = C.d2 u) :
    ∃ q : Int × Int, cjD3 C D f q = p := by
  obtain ⟨⟨z, x⟩, w⟩ := p
  have hx : x = C.d2 u := by simpa [puppePi2] using hu
  subst x
  have h1 : D.d2 z + f.f1 (C.d2 u) + w = 0 := by
    have h := congrArg (fun t : (Int × Int) × Int => t.1.1) hp
    simpa [cjD2] using h
  rw [f.f1_d2 u] at h1
  refine ⟨(-u, z + f.f2 u), ?_⟩
  show ((f.f2 (-u) + (z + f.f2 u), -(C.d2 (-u))),
        -(D.d2 (z + f.f2 u))) = ((z, C.d2 u), w)
  rw [aditivo_neg f.f2 f.f2_add u, aditivo_neg C.d2 C.d2_add u,
      D.d2_add z (f.f2 u)]
  simp only [Prod.mk.injEq]
  omega

/-- Ciclo de grado `3` que proyecta a un ciclo `x`: `(x, -f2 x)`. -/
theorem puppe_ciclo3_lift (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (x : Int) (hx : C.d2 x = 0) :
    cjD3 C D f (x, -(f.f2 x)) = ((0, 0), 0) ∧
    puppePi3 C D f (x, -(f.f2 x)) = x := by
  constructor
  · show ((f.f2 x + (-(f.f2 x)), -(C.d2 x)),
          -(D.d2 (-(f.f2 x)))) = ((0, 0), 0)
    rw [hx, aditivo_neg D.d2 D.d2_add (f.f2 x), ← f.f1_d2 x, hx,
        aditivo_cero f.f1 f.f1_add]
    simp only [Prod.mk.injEq]
    omega
  · rfl

/-- En grado `3`, un ciclo que proyecta a cero es nulo, porque `C_3 = 0`. -/
theorem puppe_borde3_lift (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (p : Int × Int) (hp : cjD3 C D f p = ((0, 0), 0))
    (hu : puppePi3 C D f p = 0) : p = (0, 0) := by
  obtain ⟨x, w⟩ := p
  have hx : x = 0 := by simpa [puppePi3] using hu
  subst x
  have h1 : f.f2 0 + w = 0 := by
    have h := congrArg (fun t : (Int × Int) × Int => t.1.1) hp
    simpa [cjD3] using h
  have hf2 : f.f2 0 = 0 := aditivo_cero f.f2 f.f2_add
  have hw : w = 0 := by omega
  subst w
  rfl

/-- **Rotacion de Puppe**: la proyeccion `pi : Cono(j) -> C[1]` es un
cuasi-isomorfismo.  `H_0(Cono(j)) = 0`; en grados `1`, `2` y `3` todo ciclo
se levanta y el nucleo de `pi` en homologia es exactamente el borde. -/
def PuppeCuasi (C D : Complejo3Int) (f : AplicacionCadena3 C D) : Prop :=
    (∀ z : Int, ∃ p : (Int × Int) × Int, cjD1 C D f p = z) ∧
    ((∀ x : Int, ∃ p : (Int × Int) × Int,
        cjD1 C D f p = 0 ∧ puppePi1 C D f p = x) ∧
     (∀ p : (Int × Int) × Int, cjD1 C D f p = 0 →
        (∃ u : Int, puppePi1 C D f p = C.d1 u) →
        ∃ q : (Int × Int) × Int, cjD2 C D f q = p)) ∧
    ((∀ x : Int, C.d1 x = 0 →
        ∃ p : (Int × Int) × Int,
          cjD2 C D f p = ((0, 0), 0) ∧ puppePi2 C D f p = x) ∧
     (∀ p : (Int × Int) × Int, cjD2 C D f p = ((0, 0), 0) →
        (∃ u : Int, puppePi2 C D f p = C.d2 u) →
        ∃ q : Int × Int, cjD3 C D f q = p)) ∧
    ((∀ x : Int, C.d2 x = 0 →
        ∃ p : Int × Int,
          cjD3 C D f p = ((0, 0), 0) ∧ puppePi3 C D f p = x) ∧
     (∀ p : Int × Int, cjD3 C D f p = ((0, 0), 0) →
        puppePi3 C D f p = 0 → p = (0, 0)))

theorem puppe_cuasi_isomorfismo (C D : Complejo3Int)
    (f : AplicacionCadena3 C D) : PuppeCuasi C D f := by
  refine ⟨puppe_H0_trivial C D f, ?_, ?_, ?_⟩
  · constructor
    · intro x
      exact ⟨((0, x), -(f.f0 x)), puppe_ciclo1_lift C D f x⟩
    · intro p hp hb
      obtain ⟨u, hu⟩ := hb
      exact puppe_borde1_lift C D f p hp u hu
  · constructor
    · intro x hx
      exact ⟨((0, x), -(f.f1 x)), puppe_ciclo2_lift C D f x hx⟩
    · intro p hp hb
      obtain ⟨u, hu⟩ := hb
      exact puppe_borde2_lift C D f p hp u hu
  · constructor
    · intro x hx
      exact ⟨(x, -(f.f2 x)), puppe_ciclo3_lift C D f x hx⟩
    · intro p hp hu
      exact puppe_borde3_lift C D f p hp hu

/-! ## 4. Algebra multiplicativa, sustractiva y de triple escala de Pell-3 -/

/-- **Multiplicacion de Pell-3**: sumar exponentes multiplica los pares. -/
theorem multiplicacion_pell3 (m n : Nat) :
    (parMu (m + n)).1 =
        (parMu m).1 * (parMu n).1 +
          3 * ((parMu m).2 * (parMu n).2) ∧
    (parMu (m + n)).2 =
        (parMu m).1 * (parMu n).2 + (parMu m).2 * (parMu n).1 :=
  pell_adicion m n

/-- **Diferencia de Pell-3** (`n >= m`): restar exponentes conjuga el par,
`a_{n-m} = a_n a_m - 3 b_n b_m` y
`b_{n-m} = a_m b_n - a_n b_m`. -/
theorem diferencia_pell3 (m n : Nat) (h : m ≤ n) :
    (parMu (n - m)).1 =
        (parMu n).1 * (parMu m).1 -
          3 * ((parMu n).2 * (parMu m).2) ∧
    (parMu (n - m)).2 =
        (parMu m).1 * (parMu n).2 - (parMu n).1 * (parMu m).2 := by
  have ha := (pell_adicion m (n - m)).1
  have hb := (pell_adicion m (n - m)).2
  rw [Nat.add_sub_of_le h] at ha hb
  have hn := pell3_invariante_inflacion m
  constructor <;> grind

/-- **Triple escala de Pell-3**: `a_{3n} = 4 a_n^3 - 3 a_n` y
`b_{3n} = 12 b_n^3 + 3 b_n`. -/
theorem triple_escala_pell3 (n : Nat) :
    (parMu (3 * n)).1 =
        4 * ((parMu n).1 * (parMu n).1 * (parMu n).1) -
          3 * (parMu n).1 ∧
    (parMu (3 * n)).2 =
        12 * ((parMu n).2 * (parMu n).2 * (parMu n).2) +
          3 * (parMu n).2 := by
  have h := pell_adicion (2 * n) n
  rw [show 2 * n + n = 3 * n by omega] at h
  have hd1 := (pell_duplicacion n).1
  have hd2 := (pell_duplicacion n).2.2
  have hn := pell3_invariante_inflacion n
  constructor
  · have := h.1
    grind
  · have := h.2
    grind

/-- Valores explicitos de la triple escala: `(a_3, b_3) = (26, 15)` y
`(a_6, b_6) = (1351, 780)`. -/
theorem triple_escala_pell3_valores :
    (parMu 3).1 = 26 ∧ (parMu 3).2 = 15 ∧
    (parMu 6).1 = 1351 ∧ (parMu 6).2 = 780 := by
  decide

/-! ## 5. Sello conjunto -/

/-- **Cierre H46**: ecuacion cuadratica universal de `specM^n`, polinomio
caracteristico `(t^2 - 2 a_n t + 1)^2`, traza doble, polarizacion de
`(G_H, G_K)`, rotacion de Puppe y algebra de Pell-3. -/
theorem cierre_h46 (C D : Complejo3Int) (f : AplicacionCadena3 C D)
    (m n : Nat) (hmn : m ≤ n) (v : Z12) :
    sumaM4
      (sumaM4
        (mulM4 (potenciaM4 specM n) (potenciaM4 specM n))
        (escalaM4 (-(2 * (parMu n).1)) (potenciaM4 specM n)))
      idM4 = ceroM4 ∧
    trazaM4 (potenciaM4 specM (2 * n)) =
        8 * ((parMu n).1 * (parMu n).1) - 4 ∧
    (∀ t : Int,
      polinomioPotencia (parMu n).1 t =
        t * t * t * t - 4 * (parMu n).1 * (t * t * t) +
          (4 * ((parMu n).1 * (parMu n).1) + 2) * (t * t) -
          4 * (parMu n).1 * t + 1) ∧
    formaCuadratica4 GH (actM4 (potenciaM4 specM n) v) =
        (parMu (2 * n)).1 * formaCuadratica4 GH v +
          3 * (parMu (2 * n)).2 * formaCuadratica4 GK v ∧
    formaCuadratica4 GK (actM4 (potenciaM4 specM n) v) =
        (parMu (2 * n)).2 * formaCuadratica4 GH v +
          (parMu (2 * n)).1 * formaCuadratica4 GK v ∧
    (∀ z : Int, ∃ p : (Int × Int) × Int, cjD1 C D f p = z) ∧
    PuppeCuasi C D f ∧
    ((parMu (m + n)).1 =
        (parMu m).1 * (parMu n).1 +
          3 * ((parMu m).2 * (parMu n).2) ∧
     (parMu (m + n)).2 =
        (parMu m).1 * (parMu n).2 + (parMu m).2 * (parMu n).1) ∧
    ((parMu (n - m)).1 =
        (parMu n).1 * (parMu m).1 -
          3 * ((parMu n).2 * (parMu m).2) ∧
     (parMu (n - m)).2 =
        (parMu m).1 * (parMu n).2 - (parMu n).1 * (parMu m).2) ∧
    ((parMu (3 * n)).1 =
        4 * ((parMu n).1 * (parMu n).1 * (parMu n).1) -
          3 * (parMu n).1 ∧
     (parMu (3 * n)).2 =
        12 * ((parMu n).2 * (parMu n).2 * (parMu n).2) +
          3 * (parMu n).2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cuadratica_potencia_spectre n
  · exact traza_potencia_doble n
  · intro t
    exact (caracteristico_potencia_spectre n).1 t
  · exact (polarizacion_formas_potencia_spectre n).1 v
  · exact (polarizacion_formas_potencia_spectre n).2 v
  · exact puppe_H0_trivial C D f
  · exact puppe_cuasi_isomorfismo C D f
  · exact multiplicacion_pell3 m n
  · exact diferencia_pell3 m n hmn
  · exact triple_escala_pell3 n

/-! ## 6. Certificado de axiomas -/

#print axioms combinacionM4_suma
#print axioms combinacionM4_escala
#print axioms combinacionM4_uno
#print axioms combinacionM4_cero
#print axioms combinacionM4_mul
#print axioms cuadratica_potencia_spectre
#print axioms polinomio_potencia_expansion
#print axioms traza_potencia_doble
#print axioms caracteristico_potencia_spectre
#print axioms formaCuadratica4_suma
#print axioms formaCuadratica4_escala
#print axioms formaCuadratica4_act_gram
#print axioms polarizacion_formas_potencia_spectre
#print axioms pi_cono_inclusion_morfismo
#print axioms cono_inclusion_cuadra
#print axioms puppe_H0_trivial
#print axioms puppe_ciclo1_lift
#print axioms puppe_borde1_lift
#print axioms puppe_ciclo2_lift
#print axioms puppe_borde2_lift
#print axioms puppe_ciclo3_lift
#print axioms puppe_borde3_lift
#print axioms puppe_cuasi_isomorfismo
#print axioms multiplicacion_pell3
#print axioms diferencia_pell3
#print axioms triple_escala_pell3
#print axioms triple_escala_pell3_valores
#print axioms cierre_h46

end MinimoPotenciaSpectrePuppeConoPellH46
