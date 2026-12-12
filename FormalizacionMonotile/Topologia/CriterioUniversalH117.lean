import FormalizacionMonotile.Topologia.CriterioEscisionH116

/-!
  H117: el criterio del signo vale para todo `m >= 3`, y lo unico que lo rompe es
  el tercer caso.

  H116 cerro el bit en los primos — `c = -1` si y solo si `4 | ord` — y dejo dos
  frentes abiertos: la potencia `p^k` y el compuesto. Aqui se cierran los dos con
  un solo enunciado, y el enunciado no habla de primos.

  ## 1. El diccionario orden/blog, sin hipotesis de primo

  Sea `m >= 3`, `EsRango m a` y `o` un orden de `phi` modulo `m` (es decir
  `EsOrdenMod m phi o`). H110 probo que los **retornos** son los multiplos de
  `2a` cuando `m | c - 1` y los de `4a` cuando no. Aqui se lee el orden mismo:

      o = 2a  <=>  m | c - 1        o = 4a  <=>  ¬ (m | c - 1)

  porque `o` es un retorno y `2a` (o `4a`) tambien lo es, de modo que cada uno
  divide al otro y la antisimetria los iguala. En particular `o` es `2a` o `4a`
  para **todo** `m >= 3`, no solo para primos.

  ## 2. La 2-adicidad del orden, sin primos

  De ahi sale, sin escision ni primalidad,

      4 | o  <=>  ¬ (m | c - 1).

  La direccion delicada es la unica que pide algo nuevo: si `m | c - 1`, entonces
  `o = 2a` y hay que saber que **`a` es impar**. Eso no es un accidente numerico
  —el censo lo confirma en los `2998` modulos hasta `3000`, sin una sola
  excepcion— sino el lema `escalar_uno_rango_impar`: el escalar `+1` obliga al
  rango de aparicion a ser impar.

  La prueba es la sucesion de Fibonacci leida desde el final (`fib_espejo`). Con
  `m | F_(2a)` y `m | F_(2a-1) - 1` se tiene, para todo `j <= 2a`,

      F_(2a - j) = (-1)^(j+1) F_j   (mod m),

  porque la sucesion al reves cumple la misma recurrencia con los datos
  iniciales `F_(2a) = 0` y `F_(2a-1) = 1`. En `j = a + 1` y `a` par el signo es
  `+1`, luego `m | F_(a-1) - F_(a+1) = -F_a`, y como `F_a = F_(2*(a/2))` la
  definicion de `EsRango` daria `a | a/2`.

  ## 3. El criterio, sin tercer caso

  Como `c^2 = 1 (mod m)` (H109), el escalar es `+1`, `-1` o un idempotente no
  trivial — el tercer caso de H111. Si no hay tercer caso:

      4 | o  <=>  m | c + 1.

  Es el criterio de H116 **sin pedir que `m` sea primo**: lo unico que hace falta
  es que el escalar viva en `{+1, -1}`. Los primos lo cumplen siempre (H112 con
  `k = 1`) y las potencias de primo impar tambien (H112 con cualquier `k`); los
  compuestos con dos bloques en desacuerdo, no (H113).

  ## 4. Por que el criterio es de primos y no de modulos

  `4 | o` no dice `c = -1`: dice `c != +1`. Un idempotente no trivial modulo `m`
  tiene `o = 4a` igual que `-1` y ningun dato del orden los separa. El testigo
  minimo es `m = 8`: `a = 3`, `c = 5`, `o = 12`, y `5` no es `+-1`. Lo que `4 | o`
  mide es la simetria central de H111 solo cuando el anillo no tiene
  idempotentes ajenos, y eso es exactamente "no hay tercer caso".

  ## 5. Frontera

  No se prueba `c = 1 ==> a impar` cancelando `u` en `u^2 = 1` dentro del anillo,
  sino por la sucesion leida al reves. Y no se clasifica **cuales** compuestos
  tienen tercer caso: H113 ya dio el criterio exacto (`tercer_caso_iff`,
  heterogeneidad de bloques) y aqui solo se usa su consecuencia sobre el orden.

  Axiomas: `[propext, Quot.sound]`, sin `Classical.choice` ni `grind`.
-/

set_option maxHeartbeats 1000000

namespace CriterioUniversalH117

open LeyTresSumandosAntiprismaH66
open LevantamientoBinomialH86
open AnatomiaColisionesH76
open PuenteAlphaTorreH92
open PuenteOrdenImparH89
open CierreCompuestoH100
open ColapsoProyectivoH108
open OrdenExactoOrbitaH110
open SimetriaCentralH111
open SignoLocalH112
open ComposicionSignoH113
open CotaAlphaIncondicionalH98
open CassiniOrbitasH109
open PrimosConcretosH104
open PotenciasDosH106
open PotenciasCincoH105
open CriterioEscisionH116

/-! ## 0. Un signo que no cambia al sumar `2` -/

/-- **`(-1)^(n+2) = (-1)^n`.**  El signo de la sucesion al reves: desplazar el
exponente en `2` no lo toca. -/
theorem neg_uno_pot_dos_add (n : Nat) : (-1 : Int) ^ (n + 2) = (-1 : Int) ^ n := by
  rw [Int.pow_add, show (-1 : Int) ^ 2 = 1 from by decide, Int.mul_one]

/-! ## 1. Fibonacci leido desde el final -/

/-- **La sucesion al reves.**  Si `m | F_(2a)` y `m | F_(2a-1) - 1`, entonces
para todo `j <= 2a`

    F_(2a - j) = (-1)^(j+1) F_j   (mod m).

La sucesion `j |-> F_(2a-j)` cumple la recurrencia de Fibonacci hacia atras
(`H_j = H_(j-2) - H_(j-1)`) con datos iniciales `0` y `1`, que son los de
`(-1)^(j+1) F_j`; la induccion fuerte transporta la congruencia. -/
theorem fib_espejo (m a j : Nat) (hj : j ≤ 2 * a) (h2 : (m : Int) ∣ fib (2 * a))
    (h1 : (m : Int) ∣ fib (2 * a - 1) - 1) :
    (m : Int) ∣ fib (2 * a - j) - (-1 : Int) ^ (j + 1) * fib j := by
  revert hj
  refine Nat.strongRecOn j ?_
  intro j ih hj
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · have he : (-1 : Int) ^ (0 + 1) = -1 := by decide
      rw [he, fib_cero]
      simpa using h2
    · have he : (-1 : Int) ^ (1 + 1) = 1 := by decide
      rw [he, fib_uno]
      simpa using h1
  · have hlt2 : j - 2 < j := by omega
    have hlt1 : j - 1 < j := by omega
    have hle2 : j - 2 ≤ 2 * a := by omega
    have hle1 : j - 1 ≤ 2 * a := by omega
    have ih2 := ih (j - 2) hlt2 hle2
    have ih1 := ih (j - 1) hlt1 hle1
    have e2 : 2 * a - (j - 2) = 2 * a - j + 2 := by omega
    have e1 : 2 * a - (j - 1) = 2 * a - j + 1 := by omega
    rw [e2] at ih2
    rw [e1] at ih1
    -- Los exponentes: `j-1` y `j+1` difieren en `2`, luego el mismo signo;
    -- `j` y `j+1` difieren en `1`, luego signos opuestos.
    have hpow2 : (-1 : Int) ^ ((j - 2) + 1) = (-1 : Int) ^ (j + 1) := by
      have h1' : (j - 2) + 1 = j - 1 := by omega
      have h2' : j + 1 = (j - 1) + 2 := by omega
      rw [h1', h2', neg_uno_pot_dos_add]
    have hpow1 : (-1 : Int) ^ ((j - 1) + 1) = -(-1 : Int) ^ (j + 1) := by
      have h1' : (j - 1) + 1 = j := by omega
      rw [h1', Int.pow_succ]
      int_ring
    rw [hpow2] at ih2
    rw [hpow1] at ih1
    have hsign : -(-1 : Int) ^ (j + 1) * fib (j - 1) =
        -((-1 : Int) ^ (j + 1) * fib (j - 1)) := Int.neg_mul _ _
    rw [hsign] at ih1
    have hD := Int.dvd_sub ih2 ih1
    have hfa : fib (2 * a - j) = fib (2 * a - j + 2) - fib (2 * a - j + 1) := by
      have := fib_succ_succ (2 * a - j)
      omega
    have hfj : fib j = fib (j - 2) + fib (j - 1) := by
      have h := fib_succ_succ (j - 2)
      rw [show j - 2 + 2 = j from by omega,
        show j - 2 + 1 = j - 1 from by omega] at h
      omega
    have key : fib (2 * a - j) - (-1 : Int) ^ (j + 1) * fib j =
        (fib (2 * a - j + 2) - (-1 : Int) ^ (j + 1) * fib (j - 2)) -
          (fib (2 * a - j + 1) - -((-1 : Int) ^ (j + 1) * fib (j - 1))) := by
      rw [hfa, hfj, Int.mul_add]
      int_ring
    rw [key]
    exact hD

/-! ## 2. El escalar `+1` fuerza rango impar -/

/-- **`c = 1` obliga a `a` impar.**  Con `m | F_(2a)` y `m | F_(2a-1) - 1` (es
decir el escalar `+1` de H110), el rango `a` no puede ser par: en `j = a+1` la
sucesion al reves da `m | F_a`, y como `F_a = F_(2*(a/2))` la definicion de
`EsRango` daria `a | a/2`, imposible con `a > 0`. -/
theorem escalar_uno_rango_impar (m a : Nat) (h : EsRango m a) (ha : 1 ≤ a)
    (hc : (m : Int) ∣ fib (2 * a - 1) - 1) : ¬ 2 ∣ a := by
  intro h2a
  obtain ⟨b, hb⟩ := h2a
  have hfa : (m : Int) ∣ fib (2 * b) := by
    have hs := fib_espejo m a (a + 1) (by omega) ((h a).2 (Nat.dvd_refl a)) hc
    have e1 : 2 * a - (a + 1) = a - 1 := by omega
    have he : (-1 : Int) ^ (a + 2) = 1 := by
      rw [hb, show 2 * b + 2 = 2 * (b + 1) from by omega, neg_uno_pot_dos]
    rw [e1, he] at hs
    have hfib : fib (a + 1) = fib a + fib (a - 1) := by
      have h' := fib_succ_succ (a - 1)
      rw [show a - 1 + 2 = a + 1 from by omega,
        show a - 1 + 1 = a from by omega] at h'
      omega
    rw [hfib, Int.one_mul] at hs
    have heq : fib (a - 1) - (fib a + fib (a - 1)) = -fib a := by omega
    rw [heq] at hs
    have hs2 : (m : Int) ∣ fib a := Int.dvd_neg.mp hs
    rwa [hb] at hs2
  have hd : a ∣ b := (h b).1 hfa
  have hbpos : 0 < b := by omega
  have hle : a ≤ b := Nat.le_of_dvd hbpos hd
  omega

/-! ## 3. El diccionario orden <-> escalar -/

/-- **Un orden se lee en el escalar.**  Si `m | c - 1`, el orden de `phi` es
`2a`: es un retorno, luego es multiplo de `2a` (H110), y `2a` es un retorno. -/
theorem orden_dos_a (m a o : Nat) (hm : 3 ≤ m) (h : EsRango m a) (ha : 1 ≤ a)
    (hc : (m : Int) ∣ fib (2 * a - 1) - 1) (ho : EsOrdenMod m phi o) :
    o = 2 * a := by
  have h2 : 2 * a ∣ o := (retornos_dos_a m a o hm h ha hc).1 (orden_cong m phi o ho)
  have h3 : o ∣ 2 * a := orden_minimo m phi o ho (2 * a) (by omega)
    ((retornos_dos_a m a (2 * a) hm h ha hc).2 (Nat.dvd_refl (2 * a)))
  exact Nat.dvd_antisymm h3 h2

/-- **La otra mitad del diccionario.**  Si `m` no ve `c = 1`, el orden es `4a`:
`4a` es siempre un retorno (H110, sin hipotesis sobre el escalar) y todo retorno
es multiplo suyo. -/
theorem orden_cuatro_a (m a o : Nat) (hm : 3 ≤ m) (h : EsRango m a) (ha : 1 ≤ a)
    (hcne : ¬ (m : Int) ∣ fib (2 * a - 1) - 1) (ho : EsOrdenMod m phi o) :
    o = 4 * a := by
  have h2 : 4 * a ∣ o :=
    (retornos_cuatro_a m a o hm h ha hcne).1 (orden_cong m phi o ho)
  have h3 : o ∣ 4 * a := orden_minimo m phi o ho (4 * a) (by omega)
    (cuatro_a_retorna m a (4 * a) h ha (Nat.dvd_refl (4 * a)))
  exact Nat.dvd_antisymm h3 h2

/-- **El orden de `phi` es `2a` o `4a`, para todo `m >= 3`.**  H110 lo tenia
para los retornos; aqui el orden mismo queda con dos valores posibles. -/
theorem orden_dicotomia (m a o : Nat) (hm : 3 ≤ m) (h : EsRango m a) (ha : 1 ≤ a)
    (ho : EsOrdenMod m phi o) : o = 2 * a ∨ o = 4 * a := by
  by_cases hc : (m : Int) ∣ fib (2 * a - 1) - 1
  · exact Or.inl (orden_dos_a m a o hm h ha hc ho)
  · exact Or.inr (orden_cuatro_a m a o hm h ha hc ho)

/-! ## 4. La parte 2-adica del orden, sin primos -/

/-- **`4 | o` si y solo si el escalar no es `+1`.**  Es el contenido 2-adico
exacto del orden, valido para todo `m >= 3`: con `c = 1` el orden es `2a` y `a`
es impar (`escalar_uno_rango_impar`), luego `4` no divide a `2a`; con `c != 1` el
orden es `4a`. -/
theorem cuatro_dvd_orden_iff (m a o : Nat) (hm : 3 ≤ m) (h : EsRango m a)
    (ha : 1 ≤ a) (ho : EsOrdenMod m phi o) :
    4 ∣ o ↔ ¬ (m : Int) ∣ fib (2 * a - 1) - 1 := by
  by_cases hc : (m : Int) ∣ fib (2 * a - 1) - 1
  · have ho2 := orden_dos_a m a o hm h ha hc ho
    have himp := escalar_uno_rango_impar m a h ha hc
    refine ⟨fun h4 => absurd ?_ himp, fun hne => absurd hc hne⟩
    rw [ho2] at h4
    obtain ⟨k, hk⟩ := h4
    exact ⟨k, by omega⟩
  · have ho4 := orden_cuatro_a m a o hm h ha hc ho
    exact ⟨fun _ => hc, fun _ => by rw [ho4]; exact ⟨a, by omega⟩⟩

/-! ## 5. El criterio sin tercer caso -/

/-- **El criterio de H116 sin pedir primalidad.**  Si el escalar no cae en el
tercer caso de H111 —`m | c - 1` o `m | c + 1`—, entonces

    `c = -1`  <=>  `4 | o`,

que es el criterio de H116 con la hipotesis exacta que lo hace valer. Los dos
lados que podrian fallar son `m = 2` (donde la 2-adicidad de H110 se rompe) y el
idempotente no trivial, y ninguno de los dos cabe en `{+1, -1}`. -/
theorem criterio_sin_tercer_caso (m a o : Nat) (hm : 3 ≤ m) (h : EsRango m a)
    (ha : 1 ≤ a) (ho : EsOrdenMod m phi o)
    (hno : (m : Int) ∣ fib (2 * a - 1) - 1 ∨ (m : Int) ∣ fib (2 * a - 1) + 1) :
    4 ∣ o ↔ (m : Int) ∣ fib (2 * a - 1) + 1 := by
  have hkey := cuatro_dvd_orden_iff m a o hm h ha ho
  constructor
  · intro h4
    rcases hno with hmenos | hmas
    · exact absurd hmenos (hkey.1 h4)
    · exact hmas
  · intro hmas
    refine hkey.2 ?_
    intro hmenos
    have hd := Int.dvd_sub hmas hmenos
    have hdos : (m : Int) ∣ 2 := by
      rwa [show fib (2 * a - 1) + 1 - (fib (2 * a - 1) - 1) = 2 from by omega] at hd
    exact no_dos m hm hdos

/-- **H116, por la via universal.**  En un primo con `3 <= p` el escalar es
siempre `+1` o `-1` (H112 con `k = 1`), luego el criterio se aplica sin
hipotesis extra y `ordPhi p` ocupa el lugar de `o`.  No se usa `4a | p - 1` ni la
escision. -/
theorem primo_cuatro_dvd_orden_iff (p a : Nat) (hp : Primo p) (h3 : 3 ≤ p)
    (hr : EsRango p a) : 4 ∣ ordPhi p ↔ (p : Int) ∣ fib (2 * a - 1) + 1 := by
  have ha := uno_le_de_esRango p a hp hr
  have hp2 : p ≠ 2 := by omega
  have hno : (p : Int) ∣ fib (2 * a - 1) - 1 ∨ (p : Int) ∣ fib (2 * a - 1) + 1 := by
    have h := signo_potencia_impar p 1 a hp hp2 (by decide) (by simpa using hr) ha
    simpa using h
  exact criterio_sin_tercer_caso p a (ordPhi p) h3 hr ha (ordPhi_spec p hp) hno

/-- **El criterio en `p^k`, con `p` impar.**  Este era el frente que H116 dejo
abierto: `signo_potencia_impar` (H112) da la dicotomia local para cualquier `k`
y `tres_le_pot_primo` da la cota `3 <= p^k`, asi que el criterio abstracto se
aplica tal cual, con el orden que se le pase. -/
theorem pot_cuatro_dvd_orden_iff (p k a o : Nat) (hp : Primo p) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (hr : EsRango (p ^ k) a) (ha : 1 ≤ a)
    (ho : EsOrdenMod (p ^ k) phi o) :
    4 ∣ o ↔ ((p ^ k : Nat) : Int) ∣ fib (2 * a - 1) + 1 :=
  criterio_sin_tercer_caso (p ^ k) a o (tres_le_pot_primo p k hp hp2 hk) hr ha ho
    (signo_potencia_impar p k a hp hp2 hk hr ha)

/-! ## 6. Ordenes concretos, sin `techo` -/

/-- **Un `EsOrdenMod` a partir de la lista de retornos.**  Si `o > 0` y los
retornos son exactamente los multiplos de `o`, entonces `o` es el orden en el
sentido de `EsOrdenMod`.  Permite usar los ordenes exactos de H110/H111 sobre
modulos compuestos, donde `ordPhi` (construido con `techo`) no esta disponible. -/
theorem esOrdenMod_de_retornos (m o : Nat) (ho : 0 < o)
    (h : ∀ k, CongZPhi m (pot k phi) uno ↔ o ∣ k) : EsOrdenMod m phi o :=
  ⟨ho, (h o).2 (Nat.dvd_refl o), fun r _hr hc => (h r).1 hc⟩

/-- `8`: `a = 3`, `c = 5` (tercer caso), orden `12`. -/
theorem orden_ocho : EsOrdenMod 8 phi 12 :=
  esOrdenMod_de_retornos 8 12 (by decide)
    (fun k => retornos_cuatro_a 8 3 k (by decide) esRango_ocho (by decide) (by decide))

/-- `15`: `a = 10`, `c = 11` (tercer caso), orden `40`. -/
theorem orden_quince : EsOrdenMod 15 phi 40 :=
  esOrdenMod_de_retornos 15 40 (by decide)
    (fun k => retornos_cuatro_a 15 10 k (by decide) esRango_quince (by decide) (by decide))

/-- `21`: `a = 4`, `c = 13` (tercer caso), orden `16`. -/
theorem orden_veintiuno : EsOrdenMod 21 phi 16 :=
  esOrdenMod_de_retornos 21 16 (by decide)
    (fun k => retornos_cuatro_a 21 4 k (by decide) esRango_veintiuno (by decide) (by decide))

/-- `24`: `a = 6`, `c = 17` (tercer caso), orden `24`. -/
theorem orden_veinticuatro : EsOrdenMod 24 phi 24 :=
  esOrdenMod_de_retornos 24 24 (by decide)
    (fun k => retornos_cuatro_a 24 6 k (by decide) esRango_veinticuatro (by decide) (by decide))

/-- `6`: `a = 6`, `c = -1`, orden `24`.  El compuesto sin tercer caso. -/
theorem orden_seis : EsOrdenMod 6 phi 24 :=
  esOrdenMod_de_retornos 6 24 (by decide)
    (fun k => retornos_cuatro_a_signo 6 6 k (by decide) esRango_seis (by decide) (by decide))

/-- `29` es primo. -/
theorem primo_veintinueve : Primo 29 :=
  primo_de_decide 29 (by decide) (by decide) (by decide)

/-- `29`: `a = 7`, `c = +1`, orden `14`. -/
theorem orden_veintinueve : EsOrdenMod 29 phi 14 :=
  esOrdenMod_de_retornos 29 14 (by decide)
    (fun k => retornos_dos_a 29 7 k (by decide) (esRangoPrimo 29 primo_veintinueve)
      (by decide) (by decide))

/-- `61`: `a = 15`, `c = -1`, orden `60`. -/
theorem orden_sesenta_y_uno : EsOrdenMod 61 phi 60 :=
  esOrdenMod_de_retornos 61 60 (by decide)
    (fun k => retornos_cuatro_a_signo 61 15 k (by decide) esRango_sesenta_y_uno
      (by decide) (by decide))

/-! ## 7. Los testigos del criterio universal -/

/-- **`4 | o` sin `c = -1`: `m = 8`.**  `o = 12 = 4a` y el escalar es `5`, un
idempotente no trivial.  Es el fallo minimo de "el orden decide el signo" y la
razon por la que H116 se enuncia en primos. -/
theorem ocho_cuatro_sin_negativo :
    EsOrdenMod 8 phi 12 ∧ 4 ∣ 12 ∧ ¬ (8 : Int) ∣ fib (2 * 3 - 1) + 1 :=
  ⟨orden_ocho, ⟨3, rfl⟩, by decide⟩

/-- **`4 | o` sin `c = -1`: `m = 15`.**  `o = 40`, `c = 11`.  Es el falsador de
H116 leido en el orden: el `4 | ord` se cumple y el signo no es `-1`. -/
theorem quince_cuatro_sin_negativo :
    EsOrdenMod 15 phi 40 ∧ 4 ∣ 40 ∧ ¬ (15 : Int) ∣ fib (2 * 10 - 1) + 1 :=
  ⟨orden_quince, ⟨10, rfl⟩, by decide⟩

/-- **El contraste positivo: `m = 6`.**  `o = 24`, `c = -1`, y el criterio se
cumple en un compuesto: `4 | 24` y `6 | F_11 + 1`.  Lo que decide no es ser
primo, es no tener tercer caso. -/
theorem seis_cuatro_con_negativo :
    EsOrdenMod 6 phi 24 ∧ 4 ∣ 24 ∧ (6 : Int) ∣ fib (2 * 6 - 1) + 1 :=
  ⟨orden_seis, ⟨6, rfl⟩, by decide⟩

/-- **El otro lado: `m = 29` sin `4 | o`.**  `o = 14 = 2a` y `29 | F_13 - 1`; el
criterio se cumple por el lado `+1`. -/
theorem veintinueve_sin_cuatro :
    EsOrdenMod 29 phi 14 ∧ ¬ 4 ∣ 14 ∧ (29 : Int) ∣ fib (2 * 7 - 1) - 1 :=
  ⟨orden_veintinueve, by decide, by decide⟩

/-- **`61`, el testigo de H116, leido en el orden.**  `o = 60 = 4a` y `c = -1`:
el criterio universal confirma al primo por la via que no usa `p - 1`. -/
theorem sesenta_y_uno_cuatro_con_negativo :
    EsOrdenMod 61 phi 60 ∧ 4 ∣ 60 ∧ (61 : Int) ∣ fib (2 * 15 - 1) + 1 :=
  ⟨orden_sesenta_y_uno, ⟨15, rfl⟩, by decide⟩

/-- **Un compuesto con `4 | o` y escalar `-1` sin simetria central de primo**:
`24` da `4 | 24` y su escalar es `17`, no `-1`.  El mismo `4 | o` agrupa a `6`
(con `-1`) y a `24` (con `17`): lo que los separa no es el orden. -/
theorem veinticuatro_cuatro_sin_negativo :
    EsOrdenMod 24 phi 24 ∧ 4 ∣ 24 ∧ ¬ (24 : Int) ∣ fib (2 * 6 - 1) + 1 ∧
      ¬ (24 : Int) ∣ fib (2 * 6 - 1) - 1 :=
  ⟨orden_veinticuatro, ⟨6, rfl⟩, by decide, by decide⟩

/-! ## 8. Cierre -/

/-- **Cierre H117.**  La sucesion de Fibonacci al reves, el escalar `+1` con
rango impar, el diccionario `o = 2a <-> m | c - 1` y `o = 4a <-> ¬ (m | c - 1)`
para todo `m >= 3`, la dicotomia `o in {2a, 4a}`, la lectura 2-adica
`4 | o <-> m ∤ c - 1`, el criterio sin tercer caso, sus dos corolarios (primos y
`p^k`) y los testigos `8`, `15`, `24` (sin `-1`) frente a `6`, `29` y `61`. -/
theorem cierre_h117 :
    (∀ m a j : Nat, j ≤ 2 * a → (m : Int) ∣ fib (2 * a) →
      (m : Int) ∣ fib (2 * a - 1) - 1 →
      (m : Int) ∣ fib (2 * a - j) - (-1 : Int) ^ (j + 1) * fib j) ∧
    (∀ m a : Nat, EsRango m a → 1 ≤ a →
      (m : Int) ∣ fib (2 * a - 1) - 1 → ¬ 2 ∣ a) ∧
    (∀ m a o : Nat, 3 ≤ m → EsRango m a → 1 ≤ a → EsOrdenMod m phi o →
      (o = 2 * a ∨ o = 4 * a)) ∧
    (∀ m a o : Nat, 3 ≤ m → EsRango m a → 1 ≤ a → EsOrdenMod m phi o →
      (4 ∣ o ↔ ¬ (m : Int) ∣ fib (2 * a - 1) - 1)) ∧
    (∀ m a o : Nat, 3 ≤ m → EsRango m a → 1 ≤ a → EsOrdenMod m phi o →
      ((m : Int) ∣ fib (2 * a - 1) - 1 ∨ (m : Int) ∣ fib (2 * a - 1) + 1) →
      (4 ∣ o ↔ (m : Int) ∣ fib (2 * a - 1) + 1)) ∧
    (∀ p a : Nat, Primo p → 3 ≤ p → EsRango p a →
      (4 ∣ ordPhi p ↔ (p : Int) ∣ fib (2 * a - 1) + 1)) ∧
    (∀ p k a o : Nat, Primo p → p ≠ 2 → 1 ≤ k → EsRango (p ^ k) a → 1 ≤ a →
      EsOrdenMod (p ^ k) phi o →
      (4 ∣ o ↔ ((p ^ k : Nat) : Int) ∣ fib (2 * a - 1) + 1)) ∧
    (EsOrdenMod 8 phi 12 ∧ 4 ∣ 12 ∧ ¬ (8 : Int) ∣ fib (2 * 3 - 1) + 1) ∧
    (EsOrdenMod 15 phi 40 ∧ 4 ∣ 40 ∧ ¬ (15 : Int) ∣ fib (2 * 10 - 1) + 1) ∧
    (EsOrdenMod 6 phi 24 ∧ 4 ∣ 24 ∧ (6 : Int) ∣ fib (2 * 6 - 1) + 1) ∧
    (EsOrdenMod 29 phi 14 ∧ ¬ 4 ∣ 14 ∧ (29 : Int) ∣ fib (2 * 7 - 1) - 1) ∧
    (EsOrdenMod 61 phi 60 ∧ 4 ∣ 60 ∧ (61 : Int) ∣ fib (2 * 15 - 1) + 1) :=
  ⟨fib_espejo, escalar_uno_rango_impar, orden_dicotomia,
    cuatro_dvd_orden_iff, criterio_sin_tercer_caso, primo_cuatro_dvd_orden_iff,
    pot_cuatro_dvd_orden_iff, ocho_cuatro_sin_negativo, quince_cuatro_sin_negativo,
    seis_cuatro_con_negativo, veintinueve_sin_cuatro, sesenta_y_uno_cuatro_con_negativo⟩

end CriterioUniversalH117
