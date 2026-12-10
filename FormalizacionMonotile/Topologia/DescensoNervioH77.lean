import FormalizacionMonotile.Topologia.AnatomiaColisionesH76

/-!
  H77: el descenso del grafo de colisiones y el nervio de sus clases.

  H76 dejo dos cosas abiertas.  La primera, puramente combinatoria, es que la
  familia de clases de conectores `C_r = {p : r | m_p}` es cerrada por
  interseccion: `r | m_p` y `s | m_p` equivalen a `lcm(r,s) | m_p`.  Aqui se
  demuestra (es `Nat.lcm_dvd_iff`) y se usa para ver el grafo de colisiones
  como el `1`-esqueleto de la union de las cliques de conector rellenadas.

  La segunda es la conexidad.  H76 la midio para todo primo entre `31` y
  `20000` pero no la demostro.  Aqui se aisla el unico input aritmetico que
  falta y se demuestra el *mecanismo*: si cada primo fuera de una base tiene un
  factor primo de su rango estrictamente menor, la cadena de periodos desciende
  y conecta todo con la base.  El input —`alpha_p < p` para `p != 2, 5`— no se
  demuestra en el kernel; el auditor lo mide de forma no circular hasta `10^6`.

  ## 1. El nervio

  `clase_cierre` es la interseccion de clases.  `conectores_cerrados` dice que
  el conector `lcm r s` recorta exactamente `C_r ∩ C_s`.  Por tanto las clases
  forman un reticulo bajo `lcm`; rellenando cada clase se obtiene el complejo
  `X = union_r Delta(C_r)`, cuyo `1`-esqueleto es el grafo de colisiones.  El
  nervio de la cubierta `{Delta(C_r)}` es homotopicamente equivalente a `X`
  (lema del nervio, clasico y no formalizado).  No se afirma que `X` sea el
  complejo de bandera del grafo de conectores: esa equivalencia es falsa.

  ## 2. El descenso

  `arista_de_divisor`: todo `r > 1` que divide al rango `a` del nodo `(p,a)`
  es un vecino, porque `r` divide a los dos periodos.  `divisor_menor`: si el
  rango es menor que el primo, el vecino tambien.

  `conecta_por_descenso` es el teorema de induccion: una funcion que baja
  estrictamente fuera de la base y de un conjunto finito de excepciones, con
  las excepciones ya conectadas a la base, conecta todo con la base.  El
  enunciado se restringe a `2 <= p` —los primos—: sin esa guarda la hipotesis
  de descenso pedia `f 1 < 1`, insatisfacible a la vez que `1 < f 1`, y el
  teorema habria quedado vacuo.
  `conecta_de_rangos` lo instancia con periodos y `conexidad_de_alfa_menor` con
  la base `{2, 5}`: dado un divisor propio `1 < f p < p` del rango para todo
  primo fuera de `{2,5}` y el puente de `5`, todo periodo se conecta con `m_2`.
  Ese es el teorema condicional que H76 no tenia: la conexidad deja de ser una
  propiedad global medida y pasa a ser consecuencia de un enunciado aritmetico
  local, primo a primo.

  ## 3. Los testigos

  La excepcion geometrica es `5`: su rango es `alpha_5 = 5`, que no baja.  Pero
  `5 - 31 - 3 - 2` si baja: `5 | m_31 = 465`, `3 | 465` y `3 | m_3 = 6`.
  `11 - 5` porque `5 | alpha_11`.  Las cuatro aristas se cierran por `decide`.

  ## 4. Lo que NO se demuestra

  `alpha_p < p` para `p != 2, 5` es la ley de aparicion de Fibonacci
  (`z(p) | p +- 1`), literatura y medicion, no teorema de este arbol.  El
  kernel demuestra el descenso condicionado a ese input.

  Tampoco se demuestra nada sobre la homologia de `X`: el auditor la mide y
  encuentra `H_2 != 0` desde `P = 2000`, de modo que la conjetura puramente
  `1`-dimensional queda refutada.  Aqui no se prueba ni una cosa ni la otra.
-/

set_option maxHeartbeats 1000000

namespace DescensoNervioH77

open AnatomiaColisionesH76
open DefectoIndependenciaH75

/-! ## 1. El nervio: las clases de conectores se cierran por `lcm` -/

/-- `m` es multiplo de `r` y de `s` syss lo es de `lcm r s`. -/
theorem clase_cierre (m r s : Nat) :
    (r ∣ m ∧ s ∣ m) ↔ Nat.lcm r s ∣ m :=
  Nat.lcm_dvd_iff.symm

/-- La clase del conector `r` en el nodo `(p,a)` es la interseccion. -/
theorem clase_interseccion (p a r s : Nat) :
    (r ∣ periodo p a ∧ s ∣ periodo p a) ↔
      Nat.lcm r s ∣ periodo p a :=
  clase_cierre (periodo p a) r s

/-- El conector `lcm r s` recorta exactamente la interseccion de las clases. -/
theorem conectores_cerrados (p a r s : Nat)
    (hr : r ∣ periodo p a) (hs : s ∣ periodo p a) :
    Nat.lcm r s ∣ periodo p a :=
  (clase_cierre (periodo p a) r s).1 ⟨hr, hs⟩

/-- Recíproco: si `lcm r s` divide al periodo, tambien lo hacen `r` y `s`. -/
theorem clase_lcm_es_interseccion (p a r s : Nat) :
    Nat.lcm r s ∣ periodo p a ↔
      r ∣ periodo p a ∧ s ∣ periodo p a :=
  Nat.lcm_dvd_iff

/-! ## 2. Un factor comun crea arista -/

/-- Si `r > 1` divide a los dos enteros positivos, hay colision. -/
theorem arista_de_factor_comun (A B r : Nat) (hA : 0 < A) (_hB : 0 < B)
    (hr : 1 < r) (hAr : r ∣ A) (hBr : r ∣ B) : Colisiona A B := by
  unfold Colisiona
  have hg : r ∣ Nat.gcd A B := Nat.dvd_gcd hAr hBr
  have hpos : 0 < Nat.gcd A B := Nat.gcd_pos_of_pos_left B hA
  exact Nat.lt_of_lt_of_le hr (Nat.le_of_dvd hpos hg)

/-- El periodo de un primo consigo mismo es el primo: `lcm r r = r`. -/
theorem periodo_self (r : Nat) : periodo r r = r := by
  simp [periodo]

/-- Todo `r > 1` que divide al rango `a` es vecino del nodo `(p,a)`. -/
theorem arista_de_divisor (p r a : Nat) (hp : 0 < p) (ha0 : 0 < a)
    (hr : 1 < r) (ha : r ∣ a) : Colisiona (periodo p a) r := by
  have hr0 : 0 < r := Nat.lt_trans Nat.zero_lt_one hr
  have hpr : r ∣ periodo p a := Nat.dvd_trans ha (Nat.dvd_lcm_right p a)
  have hpos : 0 < periodo p a := periodo_pos p a hp ha0
  have h := arista_de_factor_comun (periodo p a) r r hpos hr0 hr hpr
    (Nat.dvd_refl r)
  simpa [periodo_self r] using h

/-- Si el rango es menor que el primo, el vecino tambien: el descenso es
estricto. -/
theorem divisor_menor (p r a : Nat) (ha0 : 0 < a)
    (ha : r ∣ a) (hpa : a < p) : r < p :=
  Nat.lt_of_le_of_lt (Nat.le_of_dvd ha0 ha) hpa

/-! ## 3. El descenso -/

/-- Cierre reflexivo, simetrico y transitivo de la colision. -/
inductive Conecta : Nat → Nat → Prop
  | refl (a : Nat) : Conecta a a
  | arista (a b : Nat) (h : Colisiona a b) : Conecta a b
  | simm (a b : Nat) (h : Conecta a b) : Conecta b a
  | trans (a b c : Nat) (h1 : Conecta a b) (h2 : Conecta b c) : Conecta a c

/-- La colision es simetrica: `gcd` lo es. -/
theorem colisiona_simm (a b : Nat) (h : Colisiona a b) : Colisiona b a := by
  unfold Colisiona at *
  rwa [Nat.gcd_comm]

/-- Una arista es una conexion (en cualquier sentido). -/
theorem conecta_de_arista (a b : Nat) (h : Colisiona a b) : Conecta a b :=
  Conecta.arista a b h

/-- Descenso con excepciones: si cada nodo fuera de la base y de `E` tiene un
vecino estrictamente menor, y cada excepcion ya esta conectada a la base,
todo el grafo esta conectado a la base. -/
theorem conecta_por_descenso
    (nodo f : Nat → Nat) (base : Nat) (E : Nat → Prop) [DecidablePred E]
    (hE : ∀ e, E e → Conecta (nodo e) (nodo base))
    (hpaso : ∀ p, 2 ≤ p → p ≠ base → Conecta (nodo p) (nodo (f p)))
    (hfpos : ∀ p, 2 ≤ f p)
    (hbaja : ∀ p, 2 ≤ p → p ≠ base → ¬ E p → f p < p) :
    ∀ p, 2 ≤ p → Conecta (nodo p) (nodo base) := by
  intro p
  exact Nat.strongRecOn p (fun n ih h2 => by
    by_cases hn : n = base
    · rw [hn]
      exact Conecta.refl (nodo base)
    · by_cases he : E n
      · exact hE n he
      · exact Conecta.trans _ _ _ (hpaso n h2 hn)
          (ih (f n) (hbaja n h2 hn he) (hfpos n)))

/-- Version con periodos: si `f p` divide al rango `alfa p`, `f p > 1` y baja
fuera de la base y de `E`, los periodos se conectan con la base. -/
theorem conecta_de_rangos
    (alfa f : Nat → Nat) (base : Nat) (E : Nat → Prop) [DecidablePred E]
    (hposa : ∀ p, 0 < alfa p) (hdvd : ∀ p, f p ∣ alfa p)
    (hr : ∀ p, 1 < f p)
    (hE : ∀ e, E e → Conecta (periodo e (alfa e)) (periodo base (alfa base)))
    (hbaja : ∀ p, 2 ≤ p → p ≠ base → ¬ E p → f p < p) :
    ∀ p, 2 ≤ p → Conecta (periodo p (alfa p)) (periodo base (alfa base)) := by
  refine conecta_por_descenso (fun p => periodo p (alfa p)) f base E hE ?_
    (fun p => hr p) hbaja
  intro p h2 _
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) h2
  have hfp : 0 < f p := Nat.lt_trans Nat.zero_lt_one (hr p)
  have h1 : f p ∣ periodo p (alfa p) :=
    Nat.dvd_trans (hdvd p) (Nat.dvd_lcm_right p (alfa p))
  have h2 : f p ∣ periodo (f p) (alfa (f p)) :=
    Nat.dvd_lcm_left (f p) (alfa (f p))
  exact Conecta.arista _ _ (arista_de_factor_comun _ _ (f p)
    (periodo_pos p (alfa p) hp0 (hposa p))
    (periodo_pos (f p) (alfa (f p)) hfp (hposa (f p)))
    (hr p) h1 h2)

/-- **Conexidad condicional.**  Con la base `{2, 5}` —`2` como raiz y `5` como
unica excepcion, ya conectada por el puente `5 - 31 - 3`— el unico input que
falta es aritmetico: que todo primo fuera de la base tenga un divisor propio
mayor que uno y menor que el.  Ese input es `alpha_p < p` y el auditor lo mide;
el kernel da la implicacion. -/
theorem conexidad_de_alfa_menor
    (alfa f : Nat → Nat) (hposa : ∀ p, 0 < alfa p)
    (hdvd : ∀ p, f p ∣ alfa p) (hr : ∀ p, 1 < f p)
    (hbaja : ∀ p, 2 ≤ p → p ≠ 2 → p ≠ 5 → f p < p)
    (hpuente : Conecta (periodo 5 (alfa 5)) (periodo 2 (alfa 2))) :
    ∀ p, 2 ≤ p → Conecta (periodo p (alfa p)) (periodo 2 (alfa 2)) :=
  conecta_de_rangos alfa f 2 (fun p => p = 5) hposa hdvd hr
    (fun e he => by rw [he]; exact hpuente)
    (fun p h2 h2' h5 => hbaja p h2 h2' h5)

/-! ## 4. Testigos exactos de la cadena `5 - 31 - 3 - 2` -/

/-- `5 | m_31 = 465`: el rango de `31` contiene al `5`. -/
theorem cadena_cinco_treinta_y_uno :
    Conecta (periodo 5 5) (periodo 31 15) := by
  apply Conecta.arista
  decide

/-- `3 | m_31 = 465` y `3 | m_3 = 6`: `31` desciende a `3`. -/
theorem cadena_treinta_y_uno_tres :
    Conecta (periodo 31 15) (periodo 3 2) := by
  apply Conecta.arista
  decide

/-- La arista mutua `(2,3)`. -/
theorem cadena_dos_tres : Conecta (periodo 2 3) (periodo 3 2) := by
  apply Conecta.arista
  decide

/-- `11` baja a `5` porque `5 | alpha_11`. -/
theorem cadena_once_cinco : Conecta (periodo 11 5) (periodo 5 5) := by
  apply Conecta.arista
  decide

/-- La excepcion `5` no baja: sube a `31`, que baja a `3`. -/
theorem cadena_cinco_tres : Conecta (periodo 5 5) (periodo 3 2) :=
  Conecta.trans _ _ _ cadena_cinco_treinta_y_uno cadena_treinta_y_uno_tres

/-- Por la arista mutua, `5` alcanza el `2`. -/
theorem cadena_cinco_dos : Conecta (periodo 5 5) (periodo 2 3) :=
  Conecta.trans _ _ _ cadena_cinco_tres (Conecta.simm _ _ cadena_dos_tres)

/-- La componente `{5, 11}` de la ventana pequena esta conectada al `2`. -/
theorem cadena_once_dos : Conecta (periodo 11 5) (periodo 2 3) :=
  Conecta.trans _ _ _ cadena_once_cinco cadena_cinco_dos

/-- El mecanismo del descenso en un caso concreto: `3 | alpha_17 = 9` y
`3 < 17`. -/
theorem descenso_diecisiete_tres :
    Conecta (periodo 17 9) (periodo 3 3) :=
  Conecta.arista _ _
    (arista_de_divisor 17 3 9 (by decide) (by decide) (by decide) (by decide))

/-- Y el vecino es menor que el primo. -/
theorem tres_menor_diecisiete : 3 < 17 := by decide

end DescensoNervioH77
