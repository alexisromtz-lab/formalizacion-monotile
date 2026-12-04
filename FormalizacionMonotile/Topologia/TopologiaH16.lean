import FormalizacionMonotile.Topologia.Base

/-! # TopologiaH16 — ley de pegado de complejos celulares

Los certificados `TopologiaH14` y `TopologiaH15` cuentan vertices, aristas y
caras de un complejo concreto y calculan `chi = V - E + F`. Este modulo a~nade
la *ley general* que relaciona el `chi` de un complejo con el de dos piezas
pegadas, y el efecto de rellenar o abrir una cavidad.

Modelo
------
Un complejo celular finito se describe por tres listas (vertices, aristas y
caras, con codigos enteros) y su caracteristica de Euler

    chi V E F = (V : Int) - (E : Int) + (F : Int),

en `Int` para que la resta no sea la truncada de `Nat`. Pegar `A` y `B` a lo
largo de un subcomplejo comun `S` significa que los conteos del union son los
de inclusion-exclusion: `VA + VB - VS`, `EA + EB - ES`, `FA + FB - FS`, porque
las celdas de `S` se cuentan dos veces y se restan una. Esa descomposicion es
exactamente la de un pushout a lo largo de `S`; el generador de la corona la
comprueba sobre las listas reales del layout (disco de 101 fichas = anillo de
100 fichas pegado a la ficha interior por una cadena de 13 aristas).

Que se demuestra
----------------
* `chi_pegado`: `chi(KA union KB) = chi(KA) + chi(KB) - chi(S)`.
* `chi_cadena`: una cadena simple de `k` aristas tiene `chi = 1`
  (`k + 1` vertices, `k` aristas, ninguna cara).
* `chi_pegado_cadena`: al pegar por una cadena de `k` aristas,
  `chi(KA union KB) = chi(KA) + chi(KB) - 1`.
* `frontera_pegado`: si las fronteras se parten como `xA ++ sh` y `xB ++ sh`,
  con `sh` la cadena compartida, la frontera de la union es `xA ++ xB` y los
  conteos cumplen `|frontera| + 2 * |sh| = |frontera A| + |frontera B|`, es
  decir `|frontera(KA union KB)| = |frontera A| + |frontera B| - 2k`: cada
  arista compartida pasa de incidencia 1 en ambas piezas a incidencia 2.
* `chi_cerrar_cavidad` y `chi_abrir_cavidad`: rellenar un hueco con una cara
  sin anadir vertices ni aristas sube `chi` en 1; quitar esa cara lo baja en 1.
  (El plan decia «cerrar la cavidad baja `chi` 1»; la direccion correcta al
  *rellenar* es `+1`. El caso H14 -> H15 lo confirma: el anillo tiene `chi = 0`
  y el disco, que es el anillo mas la cavidad rellena, `chi = 1`.)
* `testigo_rombo`: testigo concreto, dos triangulos pegados por una arista
  (`k = 1`) dan un rombo de `V = 4`, `E = 5`, `F = 2`; se comprueba que
  `chi = 1 + 1 - 1 = 1` y que la frontera pasa de `3 + 3` a `4 = 3 + 3 - 2`.

Alcance honesto
---------------
Los teoremas generales `chi_pegado`, `chi_pegado_cadena` y `frontera_pegado`
son aritmetica exacta sobre los conteos del pushout; no construyen el complejo
como cociente de tipos ni prueban que un layout concreto se descomponga asi.
Esa descomposicion se certifica por separado, con `decide` sobre las tablas
literales del layout (modulos generados) y con el verificador de Python. No se
usa `sorry`, `admit`, `axiom` propio ni `native_decide`.

Axiomas esperados: `[propext, Classical.choice, Quot.sound]`.
-/

namespace TopologiaH16

open TopologiaZ12

/-- Caracteristica de Euler `V - E + F` en `Int`, para que la resta no trunque.
-/
def chi (V E F : Nat) : Int := (V : Int) - (E : Int) + (F : Int)

/-- **Ley de pegado (inclusion-exclusion).** Si `A` y `B` comparten un
subcomplejo `S`, los conteos del union son `VA + VB - VS`, `EA + EB - ES` y
`FA + FB - FS`; entonces la caracteristica de Euler es aditiva salvo el termino
de `S`. Las hipotesis evitan que la resta de `Nat` trunque. -/
theorem chi_pegado (VA EA FA VB EB FB VS ES FS : Nat)
    (hV : VS ≤ VA + VB) (hE : ES ≤ EA + EB) (hF : FS ≤ FA + FB) :
    chi (VA + VB - VS) (EA + EB - ES) (FA + FB - FS)
      = chi VA EA FA + chi VB EB FB - chi VS ES FS := by
  unfold chi
  omega

/-- Una cadena simple de `k` aristas tiene `k + 1` vertices, `k` aristas y
ninguna cara: su caracteristica de Euler es `1`, sea cual sea `k`. -/
theorem chi_cadena (k : Nat) : chi (k + 1) k 0 = 1 := by
  unfold chi
  omega

/-- **Ley de pegado a lo largo de una cadena.** Pegar dos complejos por una
cadena simple de `k` aristas da `chi(KA union KB) = chi(KA) + chi(KB) - 1`. -/
theorem chi_pegado_cadena (VA EA FA VB EB FB k : Nat)
    (hV : k + 1 ≤ VA + VB) (hE : k ≤ EA + EB) :
    chi (VA + VB - (k + 1)) (EA + EB - k) (FA + FB)
      = chi VA EA FA + chi VB EB FB - 1 := by
  have h := chi_pegado VA EA FA VB EB FB (k + 1) k 0 hV hE (by omega)
  unfold chi at h ⊢
  omega

/-- **Ley de la frontera.** La frontera de `A` se parte como `xA ++ sh` y la de
`B` como `xB ++ sh`, con `sh` la cadena compartida; la frontera de la union es
`xA ++ xB`. Entonces `|frontera union| + 2 * |sh| = |frontera A| + |frontera B|`,
esto es `|frontera union| = |frontera A| + |frontera B| - 2k`: las `k` aristas
compartidas pasan de incidencia 1 en cada pieza a incidencia 2, y las demas
conservan su incidencia. -/
theorem frontera_pegado (xA xB sh : List Nat) :
    (xA ++ xB).length + 2 * sh.length
      = (xA ++ sh).length + (xB ++ sh).length := by
  simp only [List.length_append]
  omega

/-- **Cerrar una cavidad.** Rellenar un hueco con una cara nueva, sin anadir
vertices ni aristas (`F` pasa a `F + 1`), sube `chi` en 1. -/
theorem chi_cerrar_cavidad (V E F : Nat) :
    chi V E (F + 1) = chi V E F + 1 := by
  unfold chi
  omega

/-- **Abrir una cavidad.** Quitar una cara (`F` pasa a `F - 1`, con `F ≥ 1`)
baja `chi` en 1. -/
theorem chi_abrir_cavidad (V E F : Nat) (h : 1 ≤ F) :
    chi V E (F - 1) = chi V E F - 1 := by
  unfold chi
  omega

/-! ## Testigo concreto: dos triangulos pegados por una arista

`trianguloV`, `trianguloE` y `trianguloF` son las celdas de un triangulo; la
costura es una arista (dos vertices, una arista) y no aporta caras. La union es
un rombo. Todo se comprueba sobre listas literales, sin parametros. -/

/-- Vertices de un triangulo. -/
def trianguloV : List Nat := [0, 1, 2]

/-- Aristas (codigos) de un triangulo. -/
def trianguloE : List Nat := [0, 1, 2]

/-- La unica cara triangular, como lista de codigos de arista. -/
def trianguloF : List (List Nat) := [[0, 1, 2]]

/-- Vertices de la costura: la arista compartida tiene dos extremos. -/
def costuraV : List Nat := [1, 2]

/-- Aristas de la costura: una sola arista. -/
def costuraE : List Nat := [0]

/-- La costura es una cadena de `k = 1`: dos vertices y una arista. -/
theorem costura_es_cadena :
    costuraV.length = 1 + 1 ∧ costuraE.length = 1 := by decide

/-- **Testigo del pegado.** Dos triangulos (`chi = 1` cada uno) pegados por una
arista dan un rombo (`V = 4`, `E = 5`, `F = 2`) con `chi = 1 + 1 - 1`. -/
theorem testigo_rombo :
    chi (trianguloV.length + trianguloV.length - costuraV.length)
        (trianguloE.length + trianguloE.length - costuraE.length)
        (trianguloF.length + trianguloF.length)
      = chi trianguloV.length trianguloE.length trianguloF.length
        + chi trianguloV.length trianguloE.length trianguloF.length - 1 := by
  decide

/-- **Testigo de la frontera.** Con `xA = [0, 1]` y `xB = [2, 3]` las aristas
exclusivas y `sh = [4]` la compartida, la frontera de la union
`xA ++ xB = [0, 1, 2, 3]` tiene cuatro aristas y se cumple
`4 + 2 * 1 = 3 + 3`, esto es `|frontera union| = 3 + 3 - 2 * 1`. -/
theorem testigo_frontera :
    (([0, 1] : List Nat) ++ [2, 3]).length
        + 2 * (([4] : List Nat)).length
      = (([0, 1] : List Nat) ++ [4]).length
        + (([2, 3] : List Nat) ++ [4]).length := by
  decide

/-- **Testigo de la cavidad.** El anillo `chi = 0` mas una cara de relleno da
`chi = 1`; quitarla lo devuelve a `0`. -/
theorem testigo_cavidad :
    chi 526 603 78 = chi 526 603 77 + 1 ∧
    chi 526 603 (78 - 1) = chi 526 603 78 - 1 := by
  decide

#print axioms TopologiaH16.chi_pegado
#print axioms TopologiaH16.chi_cadena
#print axioms TopologiaH16.chi_pegado_cadena
#print axioms TopologiaH16.frontera_pegado
#print axioms TopologiaH16.chi_cerrar_cavidad
#print axioms TopologiaH16.chi_abrir_cavidad
#print axioms TopologiaH16.testigo_rombo
#print axioms TopologiaH16.testigo_frontera
#print axioms TopologiaH16.testigo_cavidad

end TopologiaH16
