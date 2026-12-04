import FormalizacionMonotile.Geometria.SeparacionZ2

/-! # TopologiaZ12 — vocabulario comun de los certificados de complejo

Los modulos `TopologiaH14` y `TopologiaH15` describen un complejo celular
finito con vertices en `Pt` entero, aristas no dirigidas y caras como listas
de indices de arista. Aqui viven las nociones compartidas:

* `getG` / `setG`: acceso y actualizacion por indice con el recursor plano
  `List.rec`. Son las piezas que hacen viable el certificado: `List.getD` y
  `List.set` de la libreria pasan por `List.brecOn` (motive reforzado) y el
  kernel los reduce con un coste inasumible, mientras que `getG`/`setG` se
  reducen por recursion estructural pura;
* `histograma`: cuenta apariciones de cada indice (una pasada lineal);
* `Incide`: arista no dirigida entre indices de vertice;
* `Cadena`: cierre reflexivo-transitivo de una relacion entre indices (es el
  camino del 1-esqueleto y, con otra relacion, el del dual);
* `cadena_de_padre`: conectividad a partir de un arbol con niveles
  estrictamente decrecientes (lo usan el 1-esqueleto y el grafo dual: 526
  vertices y 77 caras);
* `cadena_de_padre_lt`: variante para un arbol cuyos padres tienen indice
  menor; si se renumeran los vertices en orden de descubrimiento BFS la
  condicion se cumple por construccion y no hace falta tabla de niveles. Los
  dos certificados actuales conservan las coordenadas ordenadas (para
  `nodup_of_crecientePP`) y por eso usan `cadena_de_padre`; este lema queda
  disponible para layouts que si se renumero.

Sin `sorry`, sin `native_decide`, sin axiomas nuevos.
-/

namespace TopologiaZ12

open HatP1

/-- `Decidable` para `onSeg` desplegando la definicion. Necesario para que
`decide` y `of_decide_eq_true` encuentren la instancia. -/
instance decOnSeg (a b p : Pt) : Decidable (onSeg a b p) := by
  unfold onSeg
  infer_instance

/-- `getG d l k` es el elemento `k` de `l` (`d` fuera de rango). Se define con
el recursor plano `List.rec` de motivo constante: el kernel lo reduce por
recursion estructural, a diferencia de `List.getD`. -/
noncomputable def getG {α : Type} (d : α) (l : List α) : Nat → α :=
  List.rec (motive := fun _ => Nat → α)
    (fun _ => d)
    (fun a _ ih k => match k with
      | 0 => a
      | k + 1 => ih k)
    l

/-- `setG l k v` es `l` con la posicion `k` cambiada por `v` (`[]` si `k` queda
fuera de rango). Recursor plano, como `getG`. -/
noncomputable def setG {α : Type} (l : List α) : Nat → α → List α :=
  List.rec (motive := fun _ => Nat → α → List α)
    (fun _ _ => [])
    (fun a as ih k v => match k with
      | 0 => v :: as
      | k + 1 => a :: ih k v)
    l

/-- Acceso por indice en una lista de `Nat` (`0` fuera de rango). -/
noncomputable def getN (l : List Nat) : Nat → Nat := getG 0 l

/-- Actualizacion por indice en una lista de `Nat`. -/
noncomputable def setN (l : List Nat) : Nat → Nat → List Nat := setG l

/-- Histograma: `histograma h es` suma uno en la posicion de cada elemento de
`es`. -/
noncomputable def histograma : List Nat → List Nat → List Nat :=
  fun h es =>
    List.rec (motive := fun _ => List Nat → List Nat)
      (fun h => h)
      (fun e _ ih h => ih (setN h e (getN h e + 1)))
      es h

theorem histograma_cons (h : List Nat) (e : Nat) (es : List Nat) :
    histograma h (e :: es) = histograma (setN h e (getN h e + 1)) es := rfl

/-- El histograma es aditivo sobre la concatenacion de listas. Es el puente
que permite trocear el recuento de las 1 039 aristas de cara en bloques
pequeños, cada uno resuelto por su propio `decide`. -/
theorem histograma_append : ∀ (es₁ es₂ h : List Nat),
    histograma h (es₁ ++ es₂) = histograma (histograma h es₁) es₂ := by
  intro es₁
  induction es₁ with
  | nil => intro es₂ h; rfl
  | cons e es ih =>
    intro es₂ h
    rw [List.cons_append, histograma_cons, histograma_cons]
    exact ih es₂ (setN h e (getN h e + 1))

/-! ### Arbol de acceso logaritmico

`getN`/`getG` son lineales: leer `V` veces una tabla de `E` entradas cuesta
`V * E`. En complejos grandes (la corona H16: `V = 790`, `E = 891`) eso domina
el build. El arbol `Mapa` guarda la tabla en un arbol binario de busqueda
equilibrado por rangos: `nodo n i v d` tiene `n` claves a la izquierda, la clave
del nodo es `n` (indice local) y `d` cubre las claves `n + 1` en adelante. Cada
lectura baja por comparacion (`<` y `-`), sin division ni modulo, y cuesta
`O(log E)`. La forma se emite ya equilibrada desde el generador; `actualiza`
conserva exactamente esa forma, de modo que dos tablas construidas por el mismo
camino son iguales nodo a nodo. -/

/-- Tabla indexada por `Nat` como arbol binario de busqueda equilibrado. -/
inductive Mapa (α : Type) where
  | hoja : Mapa α
  | nodo : Nat → Mapa α → α → Mapa α → Mapa α
  deriving DecidableEq

namespace Mapa

/-- Lectura: `buscar d t k` es el valor de la clave `k` (`d` fuera de rango). -/
def buscar {α : Type} (d : α) : Mapa α → Nat → α
  | hoja, _ => d
  | nodo n i v r, k =>
      if k < n then buscar d i k
      else if n < k then buscar d r (k - (n + 1))
      else v

/-- Escritura: cambia el valor de la clave `k` y conserva la forma del arbol. -/
def actualiza {α : Type} : Mapa α → Nat → α → Mapa α
  | hoja, _, _ => hoja
  | nodo n i v r, k, x =>
      if k < n then nodo n (actualiza i k x) v r
      else if n < k then nodo n i v (actualiza r (k - (n + 1)) x)
      else nodo n i x r

/-- Suma de todos los valores (solo para tablas de `Nat`). -/
def suma : Mapa Nat → Nat
  | hoja => 0
  | nodo _ i v r => suma i + v + suma r

/-- Recuento: suma uno en la clave de cada elemento de la lista. -/
def histograma : Mapa Nat → List Nat → Mapa Nat
  | m, [] => m
  | m, e :: es => histograma (actualiza m e (buscar 0 m e + 1)) es

/-- Marcado: pone uno en la clave de cada elemento (las repeticiones se funden). -/
def marca : Mapa Nat → List Nat → Mapa Nat
  | m, [] => m
  | m, e :: es => marca (actualiza m e 1) es

end Mapa

/-- Un elemento de `l` obtenido por `getG` es un elemento de `l`. -/
theorem getG_mem {α : Type} (d : α) : ∀ (l : List α) (k : Nat),
    k < l.length → getG d l k ∈ l := by
  intro l
  induction l with
  | nil => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | cons a as ih =>
    intro k hk
    cases k with
    | zero => exact List.mem_cons_self
    | succ k =>
      exact List.mem_cons_of_mem a (ih k (Nat.succ_lt_succ_iff.mp hk))

/-- `iota n k = [k, k+1, …, k+n-1]`, por recursion estructural sobre `n`. El
`List.range` de la libreria no sirve aqui: su recursion no es estructural y el
kernel agota `maxRecDepth` (526 elementos ya fallan). Con `iota` los `decide`
sobre rangos de indices son lineales. -/
def iota : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, k => k :: iota n (k + 1)

/-- Un indice esta en `iota n k` exactamente cuando cae en `[k, k+n)`. -/
theorem iota_mem : ∀ (n k i : Nat), i ∈ iota n k ↔ k ≤ i ∧ i < k + n := by
  intro n
  induction n with
  | zero =>
    intro k i
    constructor
    · intro h
      exact absurd h (List.not_mem_nil)
    · intro h
      exact absurd h.2 (Nat.not_lt_of_le h.1)
  | succ n ih =>
    intro k i
    constructor
    · intro h
      rcases List.mem_cons.mp h with heq | hmem
      · subst i
        exact ⟨Nat.le_refl k, by omega⟩
      · obtain ⟨h1, h2⟩ := (ih (k + 1) i).mp hmem
        exact ⟨Nat.le_of_succ_le h1, by omega⟩
    · intro h
      obtain ⟨h1, h2⟩ := h
      rcases Nat.lt_or_ge k i with hlt | hge
      · have hk : k + 1 ≤ i := hlt
        exact List.mem_cons_of_mem k ((ih (k + 1) i).mpr ⟨hk, by omega⟩)
      · have hik : i = k := Nat.le_antisymm hge h1
        subst hik
        exact List.mem_cons_self

/-- Arista no dirigida entre indices de vertice. -/
def Incide (aristas : List (Nat × Nat)) (a b : Nat) : Prop :=
  (a, b) ∈ aristas ∨ (b, a) ∈ aristas

/-- La relacion de incidencia es simetrica. -/
theorem incide_comm {aristas : List (Nat × Nat)} {a b : Nat} :
    Incide aristas a b ↔ Incide aristas b a := by
  unfold Incide
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h

/-- Si la arista `k` de `aristas` es el par `(a, b)`, entonces `Incide a b`. -/
theorem incide_of_getG {aristas : List (Nat × Nat)} {k a b : Nat}
    (hk : k < aristas.length) (h : getG (0, 0) aristas k = (a, b)) :
    Incide aristas a b := by
  have hm : getG (0, 0) aristas k ∈ aristas := getG_mem (0, 0) aristas k hk
  rw [h] at hm
  exact Or.inl hm

/-- Cierre reflexivo-transitivo de una relacion entre indices. -/
inductive Cadena (R : Nat → Nat → Prop) : Nat → Nat → Prop
  | refl (a : Nat) : Cadena R a a
  | paso {a b c : Nat} : R a b → Cadena R b c → Cadena R a c

/-- Un arbol generador certificado por un nivel estrictamente decreciente:
si todo indice no raiz tiene un padre en el rango, con nivel una unidad menor
y una arista que los une, todo indice esta conectado con `0`. -/
theorem cadena_de_padre {R : Nat → Nat → Prop} {nivel : Nat → Nat}
    {padre : Nat → Nat} {n : Nat}
    (hpadre : ∀ i, i < n → i ≠ 0 →
      padre i < n ∧ nivel (padre i) + 1 = nivel i ∧ R i (padre i)) :
    ∀ i, i < n → Cadena R i 0 := by
  have key : ∀ k, ∀ i, i < n → nivel i = k → Cadena R i 0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro i hi hk
      by_cases h0 : i = 0
      · subst h0
        exact Cadena.refl 0
      · obtain ⟨hj, hlev, hR⟩ := hpadre i hi h0
        have hk' : nivel (padre i) + 1 = k := hlev.trans hk
        have hlt : nivel (padre i) < k :=
          Nat.lt_of_succ_le (Nat.le_of_eq hk')
        exact Cadena.paso hR (ih (nivel (padre i)) hlt (padre i) hj rfl)
  intro i hi
  exact key (nivel i) i hi rfl

/-- Un arbol generador certificado por indices: si todo indice no raiz tiene
un padre con indice menor y una arista que los une, todo indice esta
conectado con `0`. Al numerar los vertices en orden de descubrimiento de un
recorrido en anchura, `padre i < i` se cumple por construccion. -/
theorem cadena_de_padre_lt {R : Nat → Nat → Prop} {padre : Nat → Nat} {n : Nat}
    (hpadre : ∀ i, i < n → i ≠ 0 → padre i < i ∧ R i (padre i)) :
    ∀ i, i < n → Cadena R i 0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h0 : i = 0
    · subst h0
      exact Cadena.refl 0
    · obtain ⟨hlt, hR⟩ := hpadre i hi h0
      exact Cadena.paso hR (ih (padre i) hlt (Nat.lt_trans hlt hi))

/-- Orden lexicografico estricto sobre pares de `Nat`, en forma `Bool`. -/
def lexLt (a b : Nat × Nat) : Bool :=
  decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 < b.2))

/-- Version `Prop` de `lexLt`. -/
def LexLt (a b : Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem lexLt_iff : ∀ a b : Nat × Nat, lexLt a b = true ↔ LexLt a b := by
  intro a b
  simp only [lexLt, LexLt, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]

theorem lexLt_irrefl (a : Nat × Nat) : ¬ LexLt a a := by
  rintro (h | ⟨-, h⟩) <;> exact Nat.lt_irrefl _ h

theorem lexLt_trans {a b c : Nat × Nat} (hab : LexLt a b) (hbc : LexLt b c) :
    LexLt a c := by
  unfold LexLt at *
  rcases hab with h | ⟨h1, h2⟩
  · rcases hbc with k | ⟨k1, -⟩
    · exact Or.inl (Nat.lt_trans h k)
    · exact Or.inl (by omega)
  · rcases hbc with k | ⟨k1, k2⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, Nat.lt_trans h2 k2⟩

/-- `true` si la lista de pares es estrictamente creciente en `lexLt`. La
comprobacion es una sola pasada (cada par se compara con el siguiente), a
diferencia de `Nodup`, que es cuadratico. -/
def crecientePP : List (Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => lexLt a b && crecientePP (b :: t)

/-- Una lista estrictamente creciente en `lexLt` tiene todos sus elementos
distintos. Sustituye a un `decide` de `Nodup`, que el kernel no reduce a tiempo
en 526 elementos. -/
theorem crecientePP_pairwise : ∀ l : List (Nat × Nat),
    crecientePP l = true → l.Pairwise LexLt
  | [], _ => List.Pairwise.nil
  | [_], _ =>
    List.Pairwise.cons (fun x hx => absurd hx (List.not_mem_nil))
      List.Pairwise.nil
  | a :: b :: t, h => by
    have hb : LexLt a b := by
      have h' := h
      unfold crecientePP at h'
      exact (lexLt_iff a b).mp ((Bool.and_eq_true _ _).mp h').1
    have ht : crecientePP (b :: t) = true := by
      have h' := h
      unfold crecientePP at h'
      exact (Bool.and_eq_true _ _).mp h' |>.2
    have hrest := crecientePP_pairwise (b :: t) ht
    refine List.Pairwise.cons ?_ hrest
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hb
    · exact lexLt_trans hb ((List.pairwise_cons.mp hrest).1 x hxt)

theorem nodup_of_crecientePP {l : List (Nat × Nat)} (h : crecientePP l = true) :
    l.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  refine List.Pairwise.imp (fun {x y : Nat × Nat} (hab : LexLt x y) (hEq : x = y) =>
    ?_) (crecientePP_pairwise l h)
  rw [hEq] at hab
  exact lexLt_irrefl y hab

end TopologiaZ12
