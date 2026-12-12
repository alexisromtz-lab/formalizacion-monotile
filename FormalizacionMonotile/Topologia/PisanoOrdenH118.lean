import FormalizacionMonotile.Topologia.CriterioUniversalH117

/-!
  H118: el periodo de Pisano es el orden de `phi`, y por tanto hereda H117 sin
  hipotesis de primalidad.

  H109 dejo anotada, en su seccion 4, la diferencia entre dos objetos que se
  parecen y no se habian identificado en el arbol:

  * el **orden** `o` de `phi` en `Z[phi]/(m)`, que es `EsOrdenMod m phi o`;
  * el **periodo de Pisano** `pi(m)`, el menor `k >= 1` con `m | F_k` y
    `m | F_(k+1) - 1`, que hasta aqui no tenia definicion propia.

  Aqui se prueban las dos cosas que faltaban: que el predicado puntual
  `EsPisano m k` es *exactamente* `phi^k = 1 (mod m)`, y que por tanto el
  periodo y el orden son el mismo numero.  Con eso, H117 se traslada entero.

  ## 1. El puente no es gratis

  `pot_phi_succ` da `phi^k = F_(k-1) + F_k phi` para `k >= 1`, de modo que

      `phi^k = 1 (mod m)`  <=>  `m | F_(k-1) - 1`  y  `m | F_k`,

  mientras que la definicion clasica de Pisano pide `m | F_(k+1) - 1`.  Las dos
  formas coinciden **porque** `F_(k+1) = F_k + F_(k-1)`: con `m | F_k`, restar
  `F_k` no cambia nada.  Ese paso (`fib_succ_pred`) es el unico contenido nuevo
  del modulo; el resto es la definicion y el traslado.

  ## 2. Periodo y orden son el mismo numero

  `EsPeriodo m pi` se define, como `EsOrdenMod`, por **division**: `pi` es un
  retorno y divide a todos los retornos.  Con el puente,

      `EsPeriodo m pi`  <=>  `EsOrdenMod m phi pi`,

  y de ahi `pi(m) = o`.  No se introduce un minimo nuevo ni un `Nat.find`, que
  en un cociente exigiria decidir la igualdad en `Z[phi]/(m)`.

  ## 3. Lo que se traslada, y sin primos

  Para `m >= 3`, `EsRango m a` y `EsPeriodo m pi`:

      `pi = 2a  o  pi = 4a`,
      `pi = 2a  <=>  m | F_(2a-1) - 1`,
      `4 | pi   <=>  ¬ (m | F_(2a-1) - 1)`,
      `4 | pi   <=>  m | F_(2a-1) + 1`  cuando no hay tercer caso,

  y para `p^k` con `p` impar, `4 | pi <=> p^k | F_(2a-1) + 1`.  Son
  `orden_dicotomia`, `cuatro_dvd_orden_iff` y `pot_cuatro_dvd_orden_iff` de
  H117 leidos en el periodo.  Los testigos `6`, `8`, `15` y `29` usan los
  `EsOrdenMod` de H117, no `decide` sobre el periodo: la minimalidad no se
  escanea, se hereda.

  ## 4. Frontera: lo que este modulo NO dice

  El enunciado "`pi(m) in {2a, 4a}` para todo `m >= 3`" es cierto, pero **no**
  como teorema incondicional de este arbol todavia: aqui `a` y `pi` entran como
  `EsRango m a` y `EsPeriodo m pi`, y la existencia de ambos para un `m`
  arbitrario no esta probada.  Lo que hay:

  * el rango existe para las familias (`esRango_pot2`, `esRango_pot5`,
    `esRangoTorre`, `esRangoMul`) y, fuera de `2` y `5`, con `a < m`
    (`existe_alfa_menor`, H107);
  * el orden existe para primos (`ordPhi`, H98) y para cada `m` concreto que se
    exhiba.

  Cerrar la existencia general pide finitud del grupo de unidades de
  `Z[phi]/(m)` (o una palomarada sobre los pares `(F_k, F_(k+1))` modulo `m`),
  que es un modulo propio, no un corolario de este.  Por eso todos los
  enunciados de aqui llevan `EsRango` y `EsPeriodo` como hipotesis y los
  concretos traen las dos.

  Axiomas: `[propext, Quot.sound]`, sin `Classical.choice`.
-/

set_option maxHeartbeats 1000000

namespace PisanoOrdenH118

open LeyTresSumandosAntiprismaH66
open LevantamientoBinomialH86
open PuenteAlphaTorreH92
open PuenteOrdenImparH89
open CierreCompuestoH100
open CotaAlphaIncondicionalH98
open AnatomiaColisionesH76
open CriterioUniversalH117

/-! ## 1. La definicion clasica y su lectura en `Z[phi]` -/

/-- **Un retorno de Pisano.**  `k >= 1`, `m | F_k` y `m | F_(k+1) - 1`: la
definicion clasica, con la condicion `k >= 1` dentro del predicado para que
`EsPisano m 0` sea falsa y la minimalidad no dependa del contexto. -/
def EsPisano (m k : Nat) : Prop :=
  1 ≤ k ∧ (m : Int) ∣ fib k ∧ (m : Int) ∣ fib (k + 1) - 1

/-- **`F_(k+1) = F_k + F_(k-1)`** para `k >= 1`.  Es el paso que convierte la
definicion de Pisano en la componente de `phi^k`: el unico contenido nuevo del
modulo. -/
theorem fib_succ_pred (k : Nat) (hk : 1 ≤ k) :
    fib (k + 1) = fib k + fib (k - 1) := by
  have h := fib_succ_succ (k - 1)
  rwa [show k - 1 + 2 = k + 1 from by omega,
    show k - 1 + 1 = k from by omega] at h

/-- **`phi^k` en coordenadas.**  Para `k >= 1`, `phi^k = F_(k-1) + F_k phi`. -/
theorem pot_coords (k : Nat) (hk : 1 ≤ k) :
    pot k phi = (⟨fib (k - 1), fib k⟩ : ZPhi) := by
  have h := pot_phi_succ (k - 1)
  rwa [show k - 1 + 1 = k from by omega] at h

/-- **El puente.**  Para `k >= 1`,

    `EsPisano m k`  <=>  `phi^k = 1 (mod m)`.

La direccion `=>` usa `F_(k+1) - F_k = F_(k-1)`; la otra suma `m | F_k` con
`m | F_(k-1) - 1` para reconstruir `F_(k+1) - 1`. -/
theorem pisano_iff_cong_uno (m k : Nat) (hk : 1 ≤ k) :
    EsPisano m k ↔ CongZPhi m (pot k phi) uno := by
  have hp := pot_coords k hk
  have hfib := fib_succ_pred k hk
  rw [hp]
  unfold EsPisano CongZPhi uno
  dsimp only
  constructor
  · rintro ⟨-, h1, h2⟩
    rw [hfib] at h2
    have hd := Int.dvd_sub h2 h1
    have he : fib k + fib (k - 1) - 1 - fib k = fib (k - 1) - 1 := by omega
    rw [he] at hd
    exact ⟨hd, by simpa using h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hk, by simpa using h2, ?_⟩
    rw [hfib]
    have he : fib k + fib (k - 1) - 1 = fib k + (fib (k - 1) - 1) := by omega
    rw [he]
    exact Int.dvd_add (by simpa using h2) h1

/-! ## 2. Periodo y orden son el mismo objeto -/

/-- **El periodo de Pisano.**  Como `EsOrdenMod`: `pi` es un retorno y divide a
todos los retornos.  La forma por division evita construir un minimo con
`Nat.find` sobre una congruencia. -/
def EsPeriodo (m pi : Nat) : Prop :=
  EsPisano m pi ∧ ∀ r : Nat, 1 ≤ r → EsPisano m r → pi ∣ r

/-- **De periodo a orden.**  El unico paso que no es definicional es `pi > 0`,
que sale de `1 ≤ pi` dentro de `EsPisano`. -/
theorem periodo_es_orden (m pi : Nat) (h : EsPeriodo m pi) :
    EsOrdenMod m phi pi := by
  obtain ⟨⟨hpi, h1, h2⟩, hmin⟩ := h
  refine ⟨by omega, (pisano_iff_cong_uno m pi hpi).1 ⟨hpi, h1, h2⟩, ?_⟩
  intro r hr hc
  exact hmin r (by omega) ((pisano_iff_cong_uno m r (by omega)).2 hc)

/-- **De orden a periodo.**  La reciproca: `orden_minimo` da la division y
`orden_cong` da el retorno. -/
theorem orden_es_periodo (m o : Nat) (h : EsOrdenMod m phi o) : EsPeriodo m o := by
  obtain ⟨hpos, hcong, hmin⟩ := h
  refine ⟨(pisano_iff_cong_uno m o (by omega)).2 hcong, ?_⟩
  intro r hr hc
  exact hmin r (by omega) ((pisano_iff_cong_uno m r hr).1 hc)

/-- **`pi(m) = o`.**  El periodo de Pisano y el orden de `phi` en
`Z[phi]/(m)` son el mismo numero, con las dos definiciones por division. -/
theorem periodo_iff_orden (m pi : Nat) : EsPeriodo m pi ↔ EsOrdenMod m phi pi :=
  ⟨periodo_es_orden m pi, orden_es_periodo m pi⟩

/-! ## 3. H117, leido en el periodo -/

/-- **La dicotomia, en el periodo.**  `pi(m)` es `2a` o `4a` para todo `m >= 3`
con rango `a` y periodo `pi`; sin primalidad, sin Frobenius. -/
theorem pisano_dicotomia (m a pi : Nat) (hm : 3 ≤ m) (h : EsRango m a) (ha : 1 ≤ a)
    (hp : EsPeriodo m pi) : pi = 2 * a ∨ pi = 4 * a :=
  orden_dicotomia m a pi hm h ha (periodo_es_orden m pi hp)

/-- **`pi = 2a` si y solo si el escalar es `+1`.**  Es `orden_dos_a` en el
periodo; la direccion dificil supone `pi = 2a` con escalar distinto de `1`, lo
que forzaria `4a = 2a`. -/
theorem pisano_dos_a_iff (m a pi : Nat) (hm : 3 ≤ m) (h : EsRango m a) (ha : 1 ≤ a)
    (hp : EsPeriodo m pi) : pi = 2 * a ↔ (m : Int) ∣ fib (2 * a - 1) - 1 := by
  have ho := periodo_es_orden m pi hp
  constructor
  · intro he
    by_cases hc : (m : Int) ∣ fib (2 * a - 1) - 1
    · exact hc
    · have h4 := orden_cuatro_a m a pi hm h ha hc ho
      omega
  · intro hc
    exact orden_dos_a m a pi hm h ha hc ho

/-- **La parte 2-adica del periodo, sin primos.**  `4 | pi` si y solo si el
escalar no es `+1`: es `cuatro_dvd_orden_iff` con `o = pi`. -/
theorem pisano_cuatro_dvd_iff (m a pi : Nat) (hm : 3 ≤ m) (h : EsRango m a)
    (ha : 1 ≤ a) (hp : EsPeriodo m pi) :
    4 ∣ pi ↔ ¬ (m : Int) ∣ fib (2 * a - 1) - 1 :=
  cuatro_dvd_orden_iff m a pi hm h ha (periodo_es_orden m pi hp)

/-- **`4 | pi` con `c = -1`, en potencias de primo impar.**  Es el corolario
`pot_cuatro_dvd_orden_iff` de H117 trasladado al periodo. -/
theorem pot_impar_pisano_cuatro_dvd_iff (p k a pi : Nat) (hpp : Primo p) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (hr : EsRango (p ^ k) a) (ha : 1 ≤ a) (hp : EsPeriodo (p ^ k) pi) :
    4 ∣ pi ↔ ((p ^ k : Nat) : Int) ∣ fib (2 * a - 1) + 1 :=
  pot_cuatro_dvd_orden_iff p k a pi hpp hp2 hk hr ha (periodo_es_orden (p ^ k) pi hp)

/-! ## 4. Instancias: el periodo ya calculado en H117 -/

/-- `pi(6) = 24`.  Compuesto, escalar `c = -1`, `a = 6`. -/
theorem pisano_seis : EsPeriodo 6 24 := orden_es_periodo 6 24 orden_seis

/-- `pi(8) = 12`.  El tercer caso: `a = 3`, escalar `5`. -/
theorem pisano_ocho : EsPeriodo 8 12 := orden_es_periodo 8 12 orden_ocho

/-- `pi(15) = 40`.  Dos bloques en desacuerdo, escalar `11`. -/
theorem pisano_quince : EsPeriodo 15 40 := orden_es_periodo 15 40 orden_quince

/-- `pi(29) = 14`.  Primo con escalar `+1`: el unico caso en que `4` no divide. -/
theorem pisano_veintinueve : EsPeriodo 29 14 :=
  orden_es_periodo 29 14 orden_veintinueve

/-- **El testigo minimo del tercer caso, en el periodo.**  `pi(8) = 12`, luego
`4 | pi`, y el escalar no es `-1`: `4 | pi` mide "escalar distinto de `+1`", no
"simetria central". -/
theorem pisano_ocho_cuatro_sin_negativo :
    EsPeriodo 8 12 ∧ 4 ∣ 12 ∧ ¬ (8 : Int) ∣ fib (2 * 3 - 1) + 1 :=
  ⟨pisano_ocho, ⟨3, rfl⟩, by decide⟩

/-! ## 5. Cierre -/

/-- **Cierre H118.**  El puente `EsPisano <-> phi^k = 1`, la identificacion
periodo/orden, la dicotomia `pi in {2a, 4a}`, la lectura de `pi = 2a` y de
`4 | pi`, el corolario en `p^k`, y los periodos `6`, `8`, `15` y `29`. -/
theorem cierre_h118 :
    (∀ m k : Nat, 1 ≤ k → (EsPisano m k ↔ CongZPhi m (pot k phi) uno)) ∧
    (∀ m pi : Nat, EsPeriodo m pi ↔ EsOrdenMod m phi pi) ∧
    (∀ m a pi : Nat, 3 ≤ m → EsRango m a → 1 ≤ a → EsPeriodo m pi →
      (pi = 2 * a ∨ pi = 4 * a)) ∧
    (∀ m a pi : Nat, 3 ≤ m → EsRango m a → 1 ≤ a → EsPeriodo m pi →
      (pi = 2 * a ↔ (m : Int) ∣ fib (2 * a - 1) - 1)) ∧
    (∀ m a pi : Nat, 3 ≤ m → EsRango m a → 1 ≤ a → EsPeriodo m pi →
      (4 ∣ pi ↔ ¬ (m : Int) ∣ fib (2 * a - 1) - 1)) ∧
    EsPeriodo 6 24 ∧ EsPeriodo 8 12 ∧ EsPeriodo 15 40 ∧ EsPeriodo 29 14 :=
  ⟨pisano_iff_cong_uno, periodo_iff_orden, pisano_dicotomia, pisano_dos_a_iff,
    pisano_cuatro_dvd_iff, pisano_seis, pisano_ocho, pisano_quince,
    pisano_veintinueve⟩

end PisanoOrdenH118
