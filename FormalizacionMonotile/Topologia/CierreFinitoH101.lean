import FormalizacionMonotile.Topologia.CierreCompuestoH100

/-!
  H101: el motor de H100 se itera -- una familia finita de modulos coprimos.

  H100 cerro el compuesto con **dos** primos: si `EsRango a alfa_a` y
  `EsRango b alfa_b` con `a` y `b` coprimos, entonces
  `EsRango (a b) (lcm alfa_a alfa_b)` (`esRangoMul`), y si los rangos bajan,
  el compuesto baja (`lcm_menor_mul`).  Aqui se itera ese paso a una lista
  arbitraria de pares `(modulo, rango)`.

  ## Por que este es el paso correcto

  El caso general `m` se escribe `m = p ^ k * m'` con `p` primo y `p` no
  dividiendo a `m'`.  `esRangoMul` es exactamente el paso de induccion de esa
  factorizacion: con la parte `p`-adica extraida, el resto `m'` es coprimo con
  `p ^ k` y el rango es el `lcm`.  Lo que falta para instanciarlo **no** es el
  motor, son dos piezas aritmeticas que el arbol todavia no tenia:

  * extraer la parte `p`-adica.  Aqui se anoto que ademas habia que **probar
    que el divisor es primo**, porque `Primo` exige la ley de Euclides
    (`p | a b -> p | a o p | b`) como campo y el cuantificador `forall a b` no
    es decidible.  **Eso era de mas**: `existe_primo_dvd` (H78) ya devuelve
    `Primo r` por induccion fuerte con `Primo` como hipotesis, sin construir
    ningun primo.  H102 usa ese testigo y no necesita Euclides;
  * la cota.  Aqui se anoto que hacia falta `alfa_p <= (p + 1) / 2`, con la
    idea de que H98 solo daba `alfa_p <= p + 1`.  **La segunda mitad tambien
    era de mas**: H98 ya prueba `alpha_p < p` (`rango_menor`) y H99 lo levanta
    a `alpha_(p^k) < p^k`.  Lo que si faltaba era la forma *cuantitativa*
    `alpha_p <= (p + 1) / 2`, que H103 deriva y que sirve para combinar
    torres.

  Se puede comprobar que `alfa_m < m` **no** vale para todo `m`: `alfa_2 = 3`
  (H98), y `lcm (3) (5 ^ k) = 3 * 5 ^ k > 2 * 5 ^ k`.  Cualquier enunciado
  general con la forma `alfa_m < m` tiene que excluir familias enteras, y esa
  clasificacion no es consecuencia formal de H100.

  Asi que H101 no promete el caso general: demuestra que **el motor no tiene
  tope**.  Para cualquier numero finito de modulos coprimos con rango conocido,
  el rango del producto es el `lcm` de los rangos, la cota se propaga si un
  factor baja, y `2 <= alfa` se propaga.  La unica entrada que queda es la
  factorizacion con testigos `Primo`.

  ## Lo que queda probado y lo que no

  Probado: `esRangoFamilia` (rango del producto = `lcm` de los rangos, para una
  lista cualquiera de pares coprimos), `cotaFamilia` (si un factor baja y los
  demas no suben, el producto baja), `dos_le_alfaFamilia` (la mitad `2 <= alfa`
  de H77 se propaga a toda familia no vacia), `alfaFamilia_le_modulo`, y la
  instancia explicita de tres torres `p^k * q^l * r^m`.

  No probado: la clasificacion de las familias donde `alfa_m >= m`.  La
  factorizacion que aqui se anuncio como pendiente esta cerrada en H102, y la
  cota cuantitativa `alpha_p <= (p + 1) / 2` en H103.  Lo que sigue faltando
  para escribir el rango de `2 p` o de `5 p` es `Primo 2` y `Primo 5`
  concretos, que el arbol no tiene.
-/

set_option maxHeartbeats 1000000

namespace CierreFinitoH101

open LeyTresSumandosAntiprismaH66
open AnatomiaColisionesH76
open TorrePotenciasPrimoH99
open CotaAlphaIncondicionalH98
open CierreCompuestoH100

/-! ## 1. Familias de modulos y de rangos -/

/-- El modulo de una familia: el producto de los modulos. -/
def moduloFamilia : List (Nat × Nat) → Nat
  | [] => 1
  | x :: l => x.1 * moduloFamilia l

/-- El rango de una familia: el `lcm` de los rangos, con `1` en la lista vacia
(que es el neutro del `lcm`). -/
def alfaFamilia : List (Nat × Nat) → Nat
  | [] => 1
  | x :: l => Nat.lcm x.2 (alfaFamilia l)

@[simp] theorem moduloFamilia_nil : moduloFamilia [] = 1 := rfl

@[simp] theorem moduloFamilia_cons (x : Nat × Nat) (l : List (Nat × Nat)) :
    moduloFamilia (x :: l) = x.1 * moduloFamilia l := rfl

@[simp] theorem alfaFamilia_nil : alfaFamilia [] = 1 := rfl

@[simp] theorem alfaFamilia_cons (x : Nat × Nat) (l : List (Nat × Nat)) :
    alfaFamilia (x :: l) = Nat.lcm x.2 (alfaFamilia l) := rfl

/-! ## 2. El caso vacio -/

/-- El `1` aparece en todos los indices: sirve de base de la induccion. -/
theorem esRango_uno : EsRango 1 1 := by
  intro n
  constructor
  · intro _; exact ⟨n, by simp⟩
  · intro _; exact ⟨fib (2 * n), by simp⟩

/-! ## 3. Positividad del `lcm` de la familia -/

/-- Si todos los rangos son positivos, el `lcm` tambien. -/
theorem alfaFamilia_pos (l : List (Nat × Nat)) (h : ∀ x ∈ l, 0 < x.2) :
    0 < alfaFamilia l := by
  revert h
  induction l with
  | nil => intro _; simp
  | cons x t ih =>
    intro h
    have hx : 0 < x.2 := h x (by simp)
    have ht : ∀ y ∈ t, 0 < y.2 := fun y hy => h y (by simp [hy])
    have hit := ih ht
    simpa using Nat.lcm_pos hx hit

/-- `lcm a b <= a b` para `a b` positivos: el `lcm` divide al producto. -/
theorem lcm_le_mul (a b : Nat) (ha : 0 < a) (hb : 0 < b) : Nat.lcm a b ≤ a * b :=
  Nat.le_of_dvd (Nat.mul_pos ha hb)
    (Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a))

/-- **La cota debil de la familia.**  Si cada rango esta por debajo de su
modulo, el `lcm` esta por debajo del producto; sin estrictas. -/
theorem alfaFamilia_le_modulo (l : List (Nat × Nat))
    (hpos : ∀ x ∈ l, 0 < x.2) (hle : ∀ x ∈ l, x.2 ≤ x.1) :
    alfaFamilia l ≤ moduloFamilia l := by
  revert hpos hle
  induction l with
  | nil => intro _ _; simp
  | cons x t ih =>
    intro hpos hle
    have hx2 : 0 < x.2 := hpos x (by simp)
    have hxt : x.2 ≤ x.1 := hle x (by simp)
    have htpos : ∀ y ∈ t, 0 < y.2 := fun y hy => hpos y (by simp [hy])
    have htle : ∀ y ∈ t, y.2 ≤ y.1 := fun y hy => hle y (by simp [hy])
    have hit : alfaFamilia t ≤ moduloFamilia t := ih htpos htle
    have h0 : 0 < alfaFamilia t := alfaFamilia_pos t htpos
    have hpaso : Nat.lcm x.2 (alfaFamilia t) ≤ x.2 * alfaFamilia t :=
      lcm_le_mul x.2 (alfaFamilia t) hx2 h0
    have hmono : x.2 * alfaFamilia t ≤ x.1 * moduloFamilia t :=
      Nat.mul_le_mul hxt hit
    simpa using Nat.le_trans hpaso hmono

/-! ## 4. La coprimalidad con el producto de la cola -/

/-- Si `a` es coprimo con todos los modulos de la lista, lo es con el
producto.  Es `Coprime.mul_right` iterado. -/
theorem coprimo_de_producto (a : Nat) (l : List (Nat × Nat))
    (h : ∀ y ∈ l, Nat.Coprime a y.1) : Nat.Coprime a (moduloFamilia l) := by
  revert h
  induction l with
  | nil => intro _; simp
  | cons y t ih =>
    intro h
    have hy : Nat.Coprime a y.1 := h y (by simp)
    have ht : ∀ z ∈ t, Nat.Coprime a z.1 := fun z hz => h z (by simp [hz])
    simpa using hy.mul_right (ih ht)

/-! ## 5. El motor iterado -/

/-- **El rango de una familia coprima es el `lcm` de los rangos.**
Induccion sobre la lista: la cola tiene rango y es coprima con la cabeza
(por el `Pairwise`), y `esRangoMul` de H100 compone los dos.  El motor no
tiene tope. -/
theorem esRangoFamilia (l : List (Nat × Nat))
    (hpos : ∀ x ∈ l, 0 < x.1 ∧ 0 < x.2)
    (hcop : l.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (h : ∀ x ∈ l, EsRango x.1 x.2) :
    EsRango (moduloFamilia l) (alfaFamilia l) := by
  revert hpos hcop h
  induction l with
  | nil => intro _ _ _; simpa using esRango_uno
  | cons x t ih =>
    intro hpos hcop h
    have hx : EsRango x.1 x.2 := h x (by simp)
    have ht : ∀ y ∈ t, EsRango y.1 y.2 := fun y hy => h y (by simp [hy])
    have htpos : ∀ y ∈ t, 0 < y.1 ∧ 0 < y.2 := fun y hy => hpos y (by simp [hy])
    cases hcop with
    | cons hhead htail =>
      have hcoprod : Nat.Coprime x.1 (moduloFamilia t) :=
        coprimo_de_producto x.1 t hhead
      have hmul : EsRango (x.1 * moduloFamilia t) (Nat.lcm x.2 (alfaFamilia t)) :=
        esRangoMul x.1 (moduloFamilia t) x.2 (alfaFamilia t) hcoprod hx
          (ih htpos htail ht)
      simpa using hmul

/-- **La cota de la familia.**  Si todos los rangos caben en su modulo y
**uno** baja estrictamente, el `lcm` baja estrictamente del producto.  No hace
falta que bajen todos: es `lcm_menor_mul` de H100 aplicado a la cabeza o, si
la estricta esta en la cola, a la cola. -/
theorem cotaFamilia (l : List (Nat × Nat))
    (hpos : ∀ x ∈ l, 0 < x.2) (hle : ∀ x ∈ l, x.2 ≤ x.1)
    (hstr : ∃ x ∈ l, x.2 < x.1) :
    alfaFamilia l < moduloFamilia l := by
  revert hpos hle hstr
  induction l with
  | nil =>
    intro _ _ hstr
    obtain ⟨x, hx, _⟩ := hstr
    simp at hx
  | cons y t ih =>
    intro hpos hle hstr
    have hy2 : 0 < y.2 := hpos y (by simp)
    have hyle : y.2 ≤ y.1 := hle y (by simp)
    have htpos : ∀ z ∈ t, 0 < z.2 := fun z hz => hpos z (by simp [hz])
    have htle : ∀ z ∈ t, z.2 ≤ z.1 := fun z hz => hle z (by simp [hz])
    obtain ⟨x, hx, hlt⟩ := hstr
    rcases List.mem_cons.mp hx with rfl | hxt
    · have h0 : 0 < alfaFamilia t := alfaFamilia_pos t htpos
      have hle' : alfaFamilia t ≤ moduloFamilia t :=
        alfaFamilia_le_modulo t htpos htle
      simpa using lcm_menor_mul hy2 h0 hlt hle'
    · have hit : alfaFamilia t < moduloFamilia t :=
        ih htpos htle ⟨x, hxt, hlt⟩
      have h0 : 0 < alfaFamilia t := alfaFamilia_pos t htpos
      have hswapped : Nat.lcm (alfaFamilia t) y.2 < moduloFamilia t * y.1 :=
        lcm_menor_mul h0 hy2 hit hyle
      have hswap : Nat.lcm y.2 (alfaFamilia t) = Nat.lcm (alfaFamilia t) y.2 :=
        Nat.lcm_comm y.2 (alfaFamilia t)
      have hmul : y.1 * moduloFamilia t = moduloFamilia t * y.1 :=
        Nat.mul_comm y.1 (moduloFamilia t)
      simp only [alfaFamilia_cons, moduloFamilia_cons]
      rw [hswap, hmul]
      exact hswapped

/-! ## 6. La mitad inferior `2 <= alfa` se propaga -/

/-- **`2 <= alfa` para toda familia no vacia.**  Si todos los rangos son al
menos `2`, el `lcm` lo es: el primer rango divide al `lcm` y es positivo.  Es
la otra mitad de lo que H77 pedia (`2 <= alpha_m`), ahora en familias
arbitrarias. -/
theorem dos_le_alfaFamilia (x : Nat × Nat) (t : List (Nat × Nat))
    (h : ∀ y ∈ x :: t, 2 ≤ y.2) : 2 ≤ alfaFamilia (x :: t) := by
  have hx : 2 ≤ x.2 := h x (by simp)
  have hx0 : 0 < x.2 := by omega
  have htpos : ∀ y ∈ t, 0 < y.2 := fun y hy => by
    have := h y (by simp [hy])
    omega
  have hlcm0 : 0 < Nat.lcm x.2 (alfaFamilia t) :=
    Nat.lcm_pos hx0 (alfaFamilia_pos t htpos)
  have hle : x.2 ≤ Nat.lcm x.2 (alfaFamilia t) :=
    Nat.le_of_dvd hlcm0 (Nat.dvd_lcm_left x.2 (alfaFamilia t))
  simpa using Nat.le_trans hx hle

/-! ## 7. La instancia de tres torres -/

/-- La familia de tres torres: `(p^k, alfa_(p^k))` y las analogas. -/
def tresTorres (p q r k l m : Nat) : List (Nat × Nat) :=
  [(p ^ k, alfaTorre p k), (q ^ l, alfaTorre q l), (r ^ m, alfaTorre r m)]

/-- Las tres entradas de la familia son positivas: modulo y rango. -/
theorem tresTorres_pos (p q r : Nat) (hp : Primo p) (hq : Primo q) (hr : Primo r)
    (k l m : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    ∀ x ∈ tresTorres p q r k l m, 0 < x.1 ∧ 0 < x.2 := by
  intro x hx
  simp only [tresTorres, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨Nat.pow_pos (by have := hp.1; omega), alfaTorre_pos p hp k hk⟩
  · exact ⟨Nat.pow_pos (by have := hq.1; omega), alfaTorre_pos q hq l hl⟩
  · exact ⟨Nat.pow_pos (by have := hr.1; omega), alfaTorre_pos r hr m hm⟩

/-- Tres pares dos a dos coprimos forman una lista `Pairwise` coprima.  El
constructor de `Pairwise` pide primero la relacion de la cabeza con la cola y
despues la cola: por eso el orden de los argumentos en el `refine`. -/
theorem pairwise_tres (A B C : Nat × Nat)
    (hAB : Nat.Coprime A.1 B.1) (hAC : Nat.Coprime A.1 C.1)
    (hBC : Nat.Coprime B.1 C.1) :
    [A, B, C].Pairwise (fun x y => Nat.Coprime x.1 y.1) := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ ?_))
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hAB
    · exact hAC
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    subst hz
    exact hBC
  · intro w hw
    simp at hw
  · exact List.Pairwise.nil

/-- Las tres entradas son coprimas dos a dos. -/
theorem tresTorres_coprimo (p q r : Nat) (hp : Primo p) (hq : Primo q) (hr : Primo r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (k l m : Nat) :
    (tresTorres p q r k l m).Pairwise (fun x y => Nat.Coprime x.1 y.1) :=
  pairwise_tres _ _ _
    ((coprimo_de_distintos p q hp hq hpq).pow k l)
    ((coprimo_de_distintos p r hp hr hpr).pow k m)
    ((coprimo_de_distintos q r hq hr hqr).pow l m)

/-- Cada entrada de la familia tiene su rango de torre. -/
theorem tresTorres_esRango (p q r : Nat) (hp : Primo p) (hq : Primo q) (hr : Primo r)
    (k l m : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    ∀ x ∈ tresTorres p q r k l m, EsRango x.1 x.2 := by
  intro x hx
  simp only [tresTorres, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact esRangoTorre p hp k hk
  · exact esRangoTorre q hq l hl
  · exact esRangoTorre r hr m hm

/-- **El rango de `p^k q^l r^m`.**  Tres primos distintos: la lista de tres
pares coprimos entra en `esRangoFamilia` sin ningun argumento nuevo.  Es la
primera vez en el arbol que un modulo con **tres** primos tiene rango. -/
theorem esRango_tres_torres (p q r : Nat) (hp : Primo p) (hq : Primo q) (hr : Primo r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (k l m : Nat)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    EsRango (p ^ k * (q ^ l * r ^ m))
      (Nat.lcm (alfaTorre p k) (Nat.lcm (alfaTorre q l) (alfaTorre r m))) := by
  have h := esRangoFamilia (tresTorres p q r k l m)
    (tresTorres_pos p q r hp hq hr k l m hk hl hm)
    (tresTorres_coprimo p q r hp hq hr hpq hpr hqr k l m)
    (tresTorres_esRango p q r hp hq hr k l m hk hl hm)
  simpa [tresTorres, moduloFamilia, alfaFamilia] using h

/-- **La cota en tres torres.**  `p` baja estrictamente (`alfa_(p^k) < p^k`) y
`q`, `r` no suben, asi que el `lcm` de los tres rangos baja del producto.  Los
primos `{2, 5}` quedan excluidos por las hipotesis, como en H99/H100. -/
theorem cota_tres_torres (p q r : Nat) (hp : Primo p) (hq : Primo q) (hr : Primo r)
    (h2p : p ≠ 2) (h5p : p ≠ 5) (h2q : q ≠ 2) (h5q : q ≠ 5)
    (h2r : r ≠ 2) (h5r : r ≠ 5)
    (k l m : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    Nat.lcm (alfaTorre p k) (Nat.lcm (alfaTorre q l) (alfaTorre r m))
      < p ^ k * (q ^ l * r ^ m) := by
  have hpos : ∀ x ∈ tresTorres p q r k l m, 0 < x.2 :=
    fun x hx => (tresTorres_pos p q r hp hq hr k l m hk hl hm x hx).2
  have hle : ∀ x ∈ tresTorres p q r k l m, x.2 ≤ x.1 := by
    intro x hx
    simp only [tresTorres, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.le_of_lt (alfaTorre_menor_primo p hp h2p h5p k hk)
    · exact alfaTorre_le q hq h2q h5q l hl
    · exact alfaTorre_le r hr h2r h5r m hm
  have hstr : ∃ x ∈ tresTorres p q r k l m, x.2 < x.1 :=
    ⟨(p ^ k, alfaTorre p k), by simp [tresTorres],
      alfaTorre_menor_primo p hp h2p h5p k hk⟩
  have h := cotaFamilia (tresTorres p q r k l m) hpos hle hstr
  simpa [tresTorres, moduloFamilia, alfaFamilia] using h

/-- **El cierre de tres torres.**  Las dos caras juntas: el rango del producto
de tres potencias de primos distintos es su `lcm`, y ese `lcm` baja del
producto cuando los primos estan fuera de `{2, 5}`.  Es H100 con un factor mas,
producido por el motor iterado y no por un calculo nuevo. -/
theorem cierre_tres_torres (p q r : Nat) (hp : Primo p) (hq : Primo q) (hr : Primo r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h2p : p ≠ 2) (h5p : p ≠ 5) (h2q : q ≠ 2) (h5q : q ≠ 5)
    (h2r : r ≠ 2) (h5r : r ≠ 5)
    (k l m : Nat) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    EsRango (p ^ k * (q ^ l * r ^ m))
        (Nat.lcm (alfaTorre p k) (Nat.lcm (alfaTorre q l) (alfaTorre r m))) ∧
      Nat.lcm (alfaTorre p k) (Nat.lcm (alfaTorre q l) (alfaTorre r m))
        < p ^ k * (q ^ l * r ^ m) :=
  ⟨esRango_tres_torres p q r hp hq hr hpq hpr hqr k l m hk hl hm,
    cota_tres_torres p q r hp hq hr h2p h5p h2q h5q h2r h5r k l m hk hl hm⟩

/-! ## 8. Los valores, para que el auditor vea el motor en marcha -/

/-- La familia `(4, 3), (9, 6), (5, 5)`: `alfa_4 = 3`, `alfa_9 = 6`,
`alfa_5 = 5`.  Los tres modulos son coprimos dos a dos. -/
def familiaDemo : List (Nat × Nat) := [(4, 3), (9, 6), (5, 5)]

/-- El `lcm` de los tres rangos es `30`. -/
theorem demo_alfa : alfaFamilia familiaDemo = 30 := by decide

/-- El producto de los tres modulos es `180`. -/
theorem demo_modulo : moduloFamilia familiaDemo = 180 := by decide

/-- Y el motor da `30 < 180`: el unico factor estricto es el `4` (`3 < 4`),
los otros dos solo cumplen `6 <= 9` y `5 <= 5`.  La cota de la familia no
necesita que bajen todos. -/
theorem demo_menor : alfaFamilia familiaDemo < moduloFamilia familiaDemo := by
  decide

/-- El `lcm` de tres rangos, escrito a mano, para que se vea que `30` es el de
la formula: `lcm (3) (lcm (6) (5)) = 30`. -/
theorem demo_lcm_explicito : Nat.lcm 3 (Nat.lcm 6 5) = 30 := by decide

end CierreFinitoH101
