import FormalizacionMonotile.Topologia.ColapsoProyectivoH108
import FormalizacionMonotile.Topologia.UnidadesNormaZPhiH90
import FormalizacionMonotile.Topologia.PuenteAlphaTorreH92

/-!
  H109: cierre del arco proyectivo abierto en H108.

  H108 dejo dos cosas explicitamente fuera (seccion 4 de su docstring):

  * que `F_(2a-1)` sea **unidad** modulo `m` (el texto remitia a Cassini, no
    formalizado);
  * cualquier enunciado sobre el **periodo** de `M`; solo probo
    `M^(2a) = F_(2a-1) I`.

  Aqui se cierran las dos, y se anade el unico testigo de frontera que el
  metodo distingue: `m = 3`.

  ## 1. Cassini es `norma_pot`, no una induccion nueva

  H90 definio `norma (x + y phi) = x^2 + x y - y^2`, probo `norma_mul`, y H92
  probo `norma_pot` (`N(phi^n) = N(phi)^n`) y `neg_uno_pot_dos`
  (`(-1)^(2n) = 1`).  Con `pot_phi_succ` (`phi^(2a) = F_(2a-1) + F_(2a) phi`)
  la identidad de Cassini **no se demuestra**, se lee:

      F_(2a-1)^2 + F_(2a-1) F_(2a) - F_(2a)^2 = N(phi^(2a)) = N(phi)^(2a) = 1.

  No hay induccion sobre `a` ni recurrencia de Fibonacci en este archivo: es
  la composicion de tres teoremas que ya estaban en el arbol.

  ## 2. `m | F_(2a)` convierte a Cassini en una involucion

  Con `dvd_fib_par` (H108), `m` divide a `F_(2a)`, luego tambien a
  `F_(2a)^2` y a `F_(2a-1) F_(2a)`.  De Cassini,

      F_(2a-1)^2 - 1 = F_(2a) (F_(2a) - F_(2a-1)),

  asi que `F_(2a-1)^2 = 1 (mod m)`.  No es solo una unidad: es una
  **involucion**, y el inverso es el propio escalar (`escalar_unidad`).

  ## 3. El periodo que H108 no tenia: `M^(4a) = I`

  `colapso` da `M^(2a) p = c p`.  Aplicado dos veces, con `c^2 = 1`,
  `M^(4a) p = p`.  Es un enunciado nuevo, no un corolario formal de
  `M^(2a) = c I` con `c` desconocido: sin `escalar_involucion` el segundo paso
  deja `c^2 p`, que no se puede borrar.

  ## 4. Lo que NO se prueba, y por que no se disfraza

  La tentacion es cerrar con un conteo: fuera de las tres familias
  `a < m`, luego `4a < m^2 - 1`, luego ninguna orbita cubre
  `(Z/m)^2 \ {0}`.  Eso es cierto (`cota_cuatro_a` lo registra como
  aritmetica), pero **no dice nada de Fibonacci**: vale para cualquier matriz
  `M` con `M^(4a) = I`.  El numero de orbitas reales lo decide el orden de
  `M` en `PGL_2(Z/m)`, que es la teoria de orden de H84/H89/H94 y no se toca
  aqui.  Por eso el conteo se enuncia como **cota del metodo**, no como
  estructura de orbitas.

  El unico caso donde la cota es exacta es `m = 3`: `a = 2`, `4a = 8 = 3^2 - 1`
  (`rango_tres`), y la orbita de `(1, 0)` **es** todo `(Z/3)^2 \ {0}`
  (`tres_transitivo`).  Es un testigo de frontera, no un teorema general: en
  `m = 3` la desigualdad de `cota_cuatro_a` se invierte, y alli si hay
  transitividad.

  Axiomas: todo el modulo queda en `[propext, Quot.sound]`.
-/

set_option maxHeartbeats 1000000

namespace CassiniOrbitasH109

open LevantamientoBinomialH86
open PuenteAlphaTorreH92
open CierreCompuestoH100
open ColapsoProyectivoH108
open ClasificacionExcepcionesH107
open UnidadesNormaZPhiH90
open LeyTresSumandosAntiprismaH66

/-! ## 1. Cassini par, leida desde la norma -/

/-- **Cassini en indice par.**  `F_(2a-1)^2 + F_(2a-1) F_(2a) - F_(2a)^2 = 1`.
Es `N(phi^(2a)) = 1` desarrollado en la base `{1, phi}`; no hay induccion
sobre `a`. -/
theorem cassini_par (a : Nat) (ha : 1 ≤ a) :
    fib (2 * a - 1) * fib (2 * a - 1) +
        fib (2 * a - 1) * fib (2 * a) - fib (2 * a) * fib (2 * a) = 1 := by
  have hpos : 0 < 2 * a := by omega
  have hsucc : 2 * a - 1 + 1 = 2 * a := Nat.succ_pred_eq_of_pos hpos
  have hp : pot (2 * a) phi = (⟨fib (2 * a - 1), fib (2 * a)⟩ : ZPhi) := by
    rw [← hsucc]
    exact pot_phi_succ (2 * a - 1)
  have hphi : norma phi = -1 := by decide
  have hn : norma (pot (2 * a) phi) = 1 := by
    rw [norma_pot, hphi, neg_uno_pot_dos a]
  rw [hp] at hn
  simpa [norma] using hn

/-! ## 2. El escalar es una involucion, y por tanto una unidad -/

/-- **El escalar de H108 es una involucion.**  Si `EsRango m a`, entonces
`F_(2a-1)^2 = 1 (mod m)`.  Se usa `dvd_fib_par` (H108) y la forma factorizada
de Cassini: `F^2 - 1 = F_(2a) (F_(2a) - F_(2a-1))`. -/
theorem escalar_involucion (m a : Nat) (h : EsRango m a) (ha : 1 ≤ a) :
    (m : Int) ∣ fib (2 * a - 1) * fib (2 * a - 1) - 1 := by
  have hdvd : (m : Int) ∣ fib (2 * a) := dvd_fib_par m a h
  have hc := cassini_par a ha
  have heq : fib (2 * a - 1) * fib (2 * a - 1) - 1 =
      fib (2 * a) * (fib (2 * a) - fib (2 * a - 1)) := by
    rw [Int.mul_sub, Int.mul_comm (fib (2 * a)) (fib (2 * a - 1))]
    omega
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k * (fib (2 * a) - fib (2 * a - 1)), ?_⟩
  rw [heq, hk, Int.mul_assoc]

/-- **El escalar es una unidad modulo `m`.**  El inverso es el propio escalar:
`c * c = c^2 = 1 (mod m)`.  Es el primer bullet de "lo que NO se prueba" de
H108, ahora probado. -/
theorem escalar_unidad (m a : Nat) (h : EsRango m a) (ha : 1 ≤ a) :
    EsUnidadMod m (esc (fib (2 * a - 1)) uno) := by
  refine ⟨esc (fib (2 * a - 1)) uno, ?_, ?_⟩
  · show (m : Int) ∣ (por (esc (fib (2 * a - 1)) uno)
        (esc (fib (2 * a - 1)) uno)).re - uno.re
    have hinv := escalar_involucion m a h ha
    simpa [por, esc, uno] using hinv
  · show (m : Int) ∣ (por (esc (fib (2 * a - 1)) uno)
        (esc (fib (2 * a - 1)) uno)).im - uno.im
    simp [por, esc, uno]

/-! ## 3. El periodo `4a` que H108 no tenia -/

/-- **Periodo cuarto.**  `M^(4a) p = p (mod m)` para todo par `p`.  Se aplica
`colapso` dos veces y se cancela `c^2` con `escalar_involucion`: la identidad
de cancelacion es la suma de tres multiplos de `m`, cada uno con su testigo
explicito. -/
theorem periodo_cuatro_a (m a : Nat) (h : EsRango m a) (ha : 1 ≤ a)
    (p : Int × Int) :
    (m : Int) ∣ (pasos (4 * a) p).1 - p.1 ∧
      (m : Int) ∣ (pasos (4 * a) p).2 - p.2 := by
  have h4 : pasos (4 * a) p = pasos (2 * a) (pasos (2 * a) p) := by
    rw [← pasos_add (2 * a) (2 * a) p]
    congr 1
    omega
  have hq := colapso_coordenadas m a h ha p
  have hr := colapso_coordenadas m a h ha (pasos (2 * a) p)
  have hc := escalar_involucion m a h ha
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs⟩ := hr.1
    obtain ⟨t, ht⟩ := hq.1
    obtain ⟨u, hu⟩ := hc
    refine ⟨s + fib (2 * a - 1) * t + p.1 * u, ?_⟩
    have hsplit : (pasos (2 * a) (pasos (2 * a) p)).1 - p.1 =
        ((pasos (2 * a) (pasos (2 * a) p)).1 -
            (pasos (2 * a) p).1 * fib (2 * a - 1)) +
          fib (2 * a - 1) * ((pasos (2 * a) p).1 - p.1 * fib (2 * a - 1)) +
          p.1 * (fib (2 * a - 1) * fib (2 * a - 1) - 1) := by
      rw [Int.mul_sub, Int.mul_sub]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.mul_one]
      omega
    rw [h4, hsplit, hs, ht, hu]
    rw [Int.mul_add, Int.mul_add]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  · obtain ⟨s, hs⟩ := hr.2
    obtain ⟨t, ht⟩ := hq.2
    obtain ⟨u, hu⟩ := hc
    refine ⟨s + fib (2 * a - 1) * t + p.2 * u, ?_⟩
    have hsplit : (pasos (2 * a) (pasos (2 * a) p)).2 - p.2 =
        ((pasos (2 * a) (pasos (2 * a) p)).2 -
            (pasos (2 * a) p).2 * fib (2 * a - 1)) +
          fib (2 * a - 1) * ((pasos (2 * a) p).2 - p.2 * fib (2 * a - 1)) +
          p.2 * (fib (2 * a - 1) * fib (2 * a - 1) - 1) := by
      rw [Int.mul_sub, Int.mul_sub]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.mul_one]
      omega
    rw [h4, hsplit, hs, ht, hu]
    rw [Int.mul_add, Int.mul_add]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- **Ninguna orbita de `M` crece**: `M^(4a)` deja fijo cada punto de la
orbita.  Reformulacion de `periodo_cuatro_a` que no menciona el original. -/
theorem orbita_repite (m a : Nat) (h : EsRango m a) (ha : 1 ≤ a)
    (k : Nat) (p : Int × Int) :
    (m : Int) ∣ (pasos (4 * a) (pasos k p)).1 - (pasos k p).1 ∧
      (m : Int) ∣ (pasos (4 * a) (pasos k p)).2 - (pasos k p).2 :=
  periodo_cuatro_a m a h ha (pasos k p)

/-! ## 4. La cota del metodo, y el borde `m = 3` -/

/-- **Cota aritmetica del metodo.**  Para `m >= 4` y `a < m`, el periodo
`4a` no alcanza el numero de vectores no nulos: `4a < m^2 - 1`.

Se registra como cota, no como estructura de orbitas: vale para cualquier
matriz `M` con `M^(4a) = I`, y una matriz que no fuera de Fibonacci la
cumpliria igual.  El conteo exacto de orbitas necesita el orden en `PGL_2`,
que no se toca aqui. -/
theorem cota_cuatro_a (m a : Nat) (hm : 4 ≤ m) (ha : a < m) :
    4 * a < m * m - 1 := by
  have ham : a ≤ m - 1 := by omega
  have h4a : 4 * a ≤ 4 * (m - 1) := Nat.mul_le_mul_left 4 ham
  have hpos : 0 < m - 1 := by omega
  have hlt : 4 * (m - 1) < 5 * (m - 1) :=
    Nat.mul_lt_mul_of_pos_right (by decide) hpos
  have hcinco : 5 ≤ m + 1 := by omega
  have hprod : 5 * (m - 1) ≤ (m + 1) * (m - 1) :=
    Nat.mul_le_mul_right (m - 1) hcinco
  have hfac : (m + 1) * (m - 1) = m * m - 1 := by
    have hm1 : 1 ≤ m := by omega
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm (m + 1) m]
    rw [show m * (m + 1) = m * m + m from Nat.mul_succ m m]
    omega
  omega

/-- Resto modulo `3` de un entero mediante `toNat` (solo para valores no
negativos, que es el caso de las coordenadas de `pasos` desde `(1, 0)`). -/
def modTres (x : Int) : Nat := x.toNat % 3

/-- Las ocho imagenes de `M^k (1, 0)` modulo `3`, `k < 8`. -/
def orbitaTres : List (Nat × Nat) :=
  [(1, 0), (0, 1), (1, 1), (1, 2), (2, 0), (0, 2), (2, 2), (2, 1)]

/-- Las ocho imagenes son exactamente esa lista, en ese orden. -/
theorem tres_orbita :
    ([0, 1, 2, 3, 4, 5, 6, 7].map
        (fun k => (modTres (pasos k ((1, 0) : Int × Int)).1,
          modTres (pasos k ((1, 0) : Int × Int)).2))) = orbitaTres := by
  decide

/-- No hay repeticiones: ocho pasos, ocho vectores distintos. -/
theorem tres_orbita_nodup : orbitaTres.Nodup := by decide

/-- Las ocho imagenes son clases no nulas de `(Z/3)^2`: coordenadas `< 3` y
ninguna es el cero. -/
theorem tres_orbita_novacios (q : Nat × Nat) (hq : q ∈ orbitaTres) :
    q.1 < 3 ∧ q.2 < 3 ∧ q ≠ (0, 0) := by
  simp only [orbitaTres, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **El borde exacto.**  En `m = 3` (`a = 2`, `4a = 8`) la orbita de
`(1, 0)` da **8 clases distintas y no nulas**; como `3^2 - 1 = 8`, cubre todo
`(Z/3)^2 \ {0}`.  Es el unico modulo donde el periodo `4a` alcanza el
tamano del espacio, y donde la desigualdad de `cota_cuatro_a` se invierte. -/
theorem tres_transitivo :
    ([0, 1, 2, 3, 4, 5, 6, 7].map
        (fun k => (modTres (pasos k ((1, 0) : Int × Int)).1,
          modTres (pasos k ((1, 0) : Int × Int)).2))) = orbitaTres ∧
      orbitaTres.Nodup ∧ orbitaTres.length = 8 ∧
      (∀ q ∈ orbitaTres, q.1 < 3 ∧ q.2 < 3 ∧ q ≠ (0, 0)) :=
  ⟨tres_orbita, tres_orbita_nodup, by decide, tres_orbita_novacios⟩

/-- El rango de `3` es `2`: `3 | F_(2n)` si y solo si `2 | n`.  Es el valor
de `a` que hace exacta la cota en `tres_transitivo`; se lee de la torre ya
certificada (H104) en vez de repetir la cuenta. -/
theorem rango_tres : EsRango 3 2 := by
  have h := PrimosConcretosH104.esRango_tres_pot 1 (by omega)
  rw [show TorrePotenciasPrimoH99.alfaTorre 3 1 = 2 from by
    rw [TorrePotenciasPrimoH99.alfaTorre_uno, PrimosConcretosH104.rango_tres]] at h
  exact h

/-- El borde en cifras: `4a = 8 = 3^2 - 1`. -/
theorem borde_tres : 4 * 2 = 3 * 3 - 1 := by decide

/-! ## 5. Cierre -/

/-- **Cierre H109.**  Cassini par, involucion del escalar, unidad del escalar,
periodo `4a`, cota del metodo y testigo de frontera en `m = 3`. -/
theorem cierre_h109 :
    (∀ a : Nat, 1 ≤ a →
      fib (2 * a - 1) * fib (2 * a - 1) +
        fib (2 * a - 1) * fib (2 * a) - fib (2 * a) * fib (2 * a) = 1) ∧
    (∀ m a : Nat, EsRango m a → 1 ≤ a →
      (m : Int) ∣ fib (2 * a - 1) * fib (2 * a - 1) - 1) ∧
    (∀ m a : Nat, EsRango m a → 1 ≤ a →
      EsUnidadMod m (esc (fib (2 * a - 1)) uno)) ∧
    (∀ (m a : Nat), EsRango m a → 1 ≤ a → ∀ p : Int × Int,
      (m : Int) ∣ (pasos (4 * a) p).1 - p.1 ∧
        (m : Int) ∣ (pasos (4 * a) p).2 - p.2) ∧
    EsRango 3 2 ∧ 4 * 2 = 3 * 3 - 1 ∧
    (([0, 1, 2, 3, 4, 5, 6, 7].map
        (fun k => (modTres (pasos k ((1, 0) : Int × Int)).1,
          modTres (pasos k ((1, 0) : Int × Int)).2))) = orbitaTres ∧
      orbitaTres.Nodup ∧ orbitaTres.length = 8 ∧
      (∀ q ∈ orbitaTres, q.1 < 3 ∧ q.2 < 3 ∧ q ≠ (0, 0))) :=
  ⟨cassini_par, escalar_involucion, escalar_unidad, periodo_cuatro_a,
    rango_tres, borde_tres, tres_transitivo⟩

end CassiniOrbitasH109
