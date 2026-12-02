# P0 y P1 — 77 sombreros con interiores disjuntos, verificado en Lean 4

`P0` lo demuestra con `native_decide` (8 s, un axioma de compilación). `P1` lo demuestra **sólo
con el kernel** (32 s, sin `native_decide`). Misma proposición, mismos 77 sombreros, dos
fronteras de confianza distintas — y un puente en Lean que prueba que hablan del mismo objeto.

Un motor determinista propio emite el certificado; Lean 4 lo comprueba. Lean no busca nada
aquí: si un solo dato está mal, el build es rojo.

Sin Mathlib. Sin red. Sin `sorry`. Aritmética exacta sobre `ℤ[√3]`, cero coma flotante.

---

## 1. Qué certifica exactamente

```lean
theorem patch_disjoint : check tiles = true
```

`tiles` son los **77 sombreros de media escala** que colocan las 28 reglas de emparejamiento
del sistema de metatiles del Hat en el parche de nivel 1. `check` es la conjunción de:

1. **No degeneración.** Cada sombrero tiene 13 vértices y área estrictamente distinta de cero.
2. **Testigo interno.** Cada sombrero lleva un punto testigo que cae estrictamente dentro de él.
3. **Disjunción dos a dos.** Para todo par cuyas cajas envolventes se solapan (253 de 2926),
   ninguna arista de uno cruza propiamente una arista del otro y ningún testigo cae dentro del otro.

La conjunción (2)+(3) es lo que implica *interiores disjuntos*: dos polígonos simples con
interiores no disjuntos o bien tienen aristas que se cruzan propiamente, o bien uno está
contenido en el otro — y eso lo delata un testigo interno.

**Comprobación adicional, fuera de Lean:** la suma de áreas de los 77 sombreros es exactamente
`77 · A_hat/4 = 533.471649` (en unidades de `area2`), y la quiralidad se reparte en 67 directos
+ 10 reflejados.

## 2. Qué NO certifica

- **No** certifica aperiodicidad. Eso es P2 (sustitución primitiva y no periódica; necesita
  Perron–Frobenius) y no está aquí. Aquí está P1: la misma disjunción que P0, decidida sólo por el
  kernel, sin `native_decide`.
- **No** certifica que las 28 reglas de emparejamiento sean las únicas del Hat. Eso es el
  resultado de 2023 y no se rehace.
- **No** certifica aperiodicidad ni la matriz de substitución: eso es P2 (§11), que certifica el
  álgebra de los metatiles pero deja declarado el paso de Perron–Frobenius.
- **No** certifica que este parche sea el parche de substitución del sistema completo. Los
  *outlines* de metatile de la implementación de referencia **no** son la unión exacta de sus
  hijos (ver §8), así que lo que se certifica son las **colocaciones**, que sí son datos
  combinatorios puros, y no los contornos.

## 3. Reproducir

```bash
cd ~/formalizacion-monotile
python3 scripts/generar_p0_hat.py --verificar   # motor propio, aritmética exacta, P0
python3 scripts/generar_p0_hat.py --emitir      # motor → FormalizacionMonotile/Hat/P0.lean
python3 scripts/certificado_p1.py --verificar   # modelo entero + falsador, P1
python3 scripts/certificado_p1.py --emitir      # motor → FormalizacionMonotile/Hat/P1_Kernel.lean
python3 scripts/generar_p2_sustitucion.py --verificar  # matriz, característico, autovector, P2
python3 scripts/generar_p2_sustitucion.py --emitir     # motor → FormalizacionMonotile/Hat/P2_Sustitucion.lean
python3 scripts/poda_aristas.py --verificar     # mide la poda por caja de arista y la falsa (9 s)
python3 scripts/medir_kernel_poda.py --repeticiones 1   # benchmark pareado de decisión (~200 s)
python3 scripts/estado.py --verificar           # lee el estado: sellos, build fresco, huecos de Lean
lake build                                      # Lean 4 comprueba los seis módulos
```

Los tres `--emitir` son byte-deterministas: correrlos dos veces deja el mismo `sha256`.
Toolchain: `leanprover/lean4:v4.36.0` (fijado en `lean-toolchain`). Sólo requiere `elan`.

## 4. Tiempos medidos

MacBook Air, 8 GB de RAM, 2026-12-02.

| paso | medido |
|---|---|
| verificación exacta en Python (motor propio) | **6.1 s** |
| `lake build` desde cero, P0 solo (caché borrada) | **8.0 s** |
| verificación exacta en Python, P1 | **7.0 s** |
| `lake build` desde cero, P0 + P1 (2 corridas) | **33.9 s / 63.0 s** real (módulo P1: **32 s / 46 s**) |
| `by decide` de kernel con el `check` monolítico de P0 | **> 20 min 43 s, sin terminar** (333 MB) |
| `by decide` de kernel con el `check` por lotes de P1 | **32 s, termina** |
| `lake build` del módulo `P2_Potencias` (16 teoremas, álgebra `4×4`) | **23 s** |
| benchmark pareado de la poda, corrida completa (§13) | **193 s** (`Completo`) / **71 s** (`Podado`) |

## 5. Frontera de confianza, dicha en voz alta

`P0` usa `native_decide`, que compila el decisor a código nativo y confía en el compilador:

```
#print axioms HatP0.patch_disjoint
-- [propext, Classical.choice, Quot.sound, patch_disjoint._native.native_decide.ax_1_1]
```

`P1` no lo necesita:

```
#print axioms HatP1.patch_disjoint_kernel
-- [propext, Classical.choice, Quot.sound]
```

El kernel de Lean re-ejecuta el chequeo entero: no hay axioma de compilación. Dos cosas hicieron
falta, y las dos se midieron:

1. **Coordenadas enteras.** Todo vértice de P0 es `(u, v·√3)` con `u, v` de denominador 52. El mapa
   `(X, Y) = (2·xu, 2·yv)` es aritmética entera pura, y en esas coordenadas el producto cruz es un
   determinante de enteros: fuera `√3`, fuera comparar `u·u` con `3·v·v`. El signo coincide con el
   cartesiano porque `X = 104·x` e `Y = 104·y/√3` son reescalas positivas fijas, y una reescala
   positiva multiplica el área por una constante positiva. Comprobado sobre 30 000 ternas
   aleatorias: 0 discrepancias.
2. **Cadenas acotadas.** El `check` de P0 encadenaba los 2 926 pares en un solo `&&` y, además,
   `allOK (t :: rest) => … && allOK rest` compartía la cola: eso copia el término y cuesta
   O(profundidad²) en el kernel. P1 reparte la conjunción en lotes de 64. La misma proposición pasa
   de no terminar en 20 minutos a 32 s.

El precio es honesto: entre 32 y 46 s según carga de máquina, en vez de 8 s, y un archivo de
4 539 líneas. La contrapartida es que `P1` no exige confiar en el compilador.


## 6. Falsabilidad

El certificado no es decorativo. Desplazar un solo vértice de un solo sombrero:

```lean
def t0bad : Tile := { t0 with verts := (P (400) (0) (0) (200)) :: t0.verts.tail! }
#eval check (t0bad :: tiles.tail)   -- false
#eval selfOK t0bad                  -- true  (el tile sigue siendo válido...)
```

`check` pasa de `true` a `false`. El predicado que lo detecta es el par a par, no la validez
individual: exactamente lo que debe pasar si el certificado mide lo que dice medir.

Lo mismo a nivel de Lean, sobre el certificado de kernel — desplazar el vértice 2 de `t0` de
`(52,156)` a `(112,216)`:

```
example : pairOK t0 t2 = true := by decide
-- error: Tactic `decide` proved that the proposition `pairOK t0 t2 = true` is false
```

Los mismos datos sin tocar compilan sin salida. El certificado de P1 no es un adorno: una sola
coordenada mal puesta y el kernel se niega.

## 7. La ruta de los triángulos: refutada antes de gastarla

El plan inicial de P1 era partir cada sombrero en 16 triángulos unitarios y certificar la
disjunción como una lista de códigos enteros distintos. Se midió y no se sostiene:

1. **Los vértices no están en el reticulado de lado 1.** Son `y = b·√3/4` con `b` entero, es decir
   el reticulado triangular de lado **1/2**. Descomponer en triángulos unitarios de lado 1 no cubre
   un área de `4√3` con 16 piezas: hacen falta 64.
2. **La paridad lo prohíbe por su cuenta.** Un polígono de 13 lados partido en 16 triángulos tiene
   `3·16 − 13 = 35` aristas impares; no pueden emparejarse en el interior.
3. **El código `v₁+v₂+v₃` no es inyectivo**, al contrario de lo que suponía el plan: un triángulo y
   su rotación de 180° alrededor de su centro tienen la misma suma de vértices y **no** los mismos
   interiores. La inyectividad sólo vale si ya se sabe que son celdas de un recubrimiento con
   interiores disjuntos — que es justo lo que se quería concluir. La ruta era circular.
4. **Y no hacía falta.** El cuello de botella no era el tamaño del chequeo: era que `check` y
   `allOK` compartían la cola de la lista. Medido: 600 pares en una sola cadena cuestan 40.8 s de
   CPU (≈68 ms por par) contra 15 ms por par suelto, es decir coste cuadrático en la profundidad.
   Con lotes y coordenadas enteras se llega a 32 s sin cambiar la geometría.

La lección queda en el archivo porque es la parte reutilizable: **antes de comprar una
descomposición, medir dónde se va el tiempo.**

## 8. Hallazgo medido sobre la implementación de referencia

Antes de escribir una línea se auditaron los datos de `isohedral/hatviz` (`hat.js`, 15 021 B)
ejecutándolos en `node` con stubs de `p5`:

- `constructMetatiles` devuelve metatiles internamente inconsistentes: el metatile `H` declara
  un contorno de área 73.084240 y sus 10 hijos suman 87.035553.
- `new_T.addChild(patch.children[11])` mete un metatile `H` en un metatile `T` cuyo contorno es
  un triángulo: estructuralmente imposible.
- `HatTile` no tiene `.shape` y `MetaTile` no tiene `.label` en esa versión del código.

**Consecuencia estratégica:** no existe una tabla de substitución publicada y auditable que se
pueda importar. La tabla *es* el producto. Por eso P0 certifica colocaciones exactas de
sombreros en vez de contornos de metatile.

## 9. Mapa de archivos

| archivo | qué es |
|---|---|
| `scripts/q3.py` | campo exacto `ℚ(√3)`: matrices afines, `cross3`, `area2`, cruce propio, winding |
| `scripts/hat.py` | port exacto de las reglas de la referencia: metatiles base, 29 entradas `RULES`, `construct_patch` |
| `scripts/generar_p0_hat.py` | **entregable P0**: verifica en `ℚ(√3)`, emite el `.lean` con el preludio de kernel |
| `scripts/certificado_p1.py` | **entregable P1**: verifica en enteros, ejecuta el falsador, emite `P1_Kernel.lean` |
| `scripts/v_hats.py`, `scripts/v_nest.py` | verificadores independientes (cruces, anidamientos, área, quiralidad) |
| `FormalizacionMonotile/Hat/P0.lean` | certificado P0 (39 572 B): preludio + 77 sombreros + `native_decide` |
| `FormalizacionMonotile/Hat/P1_Kernel.lean` | certificado P1 (93 620 B): enteros + 46 lotes + puente con P0 |
| `scripts/generar_p2_sustitucion.py` | **entregable P2**: deriva `M` de las etiquetas de `hat.py`, característico, autovector, emite el `.lean` |
| `FormalizacionMonotile/Hat/P1_Reescala.lean` | cierre del puente entero ↔ ℤ[√3] (§10) |
| `FormalizacionMonotile/Hat/P2_Sustitucion.lean` | certificado P2: `M`, Cayley–Hamilton, Perron–Frobenius en ℤ[√5] (§11) |
| `EVIDENCIA_P1_KERNEL.json` | hashes, axiomas, tiempos y lo refutado, en máquina |
| `EVIDENCIA_P1_P2.json` | idem para P1_Reescala y P2 |
| `FormalizacionMonotile/Hat/P3_Interfaz.lean` | interfaz pública: un solo `Certificado` con todo lo verde, y `huecos` con lo que falta (§12) |
| `scripts/poda_aristas.py` | **instrumento**: mide y falsa la poda por caja de arista (§12) |
| `scripts/estado.py` | **lector**: estado del árbol en una invocación; `--sellar` y `--verificar` (§12) |
| `EVIDENCIA_PODA.json` | medidas de la poda (42 757 parejas, 95.0 % podadas, 20.05×) |
| `scripts/medir_kernel_poda.py` | **instrumento de decisión**: benchmark pareado Completo/Podado/Piso en `mktemp -d` (§13) |
| `EVIDENCIA_BENCH_PODA.json` | veredicto del benchmark: 2.668×/2.739× CPU, techo 3.757×, `DESCARTAR_PODA_EN_LEAN` |
| `FormalizacionMonotile/Hat/P2_Potencias.lean` | álgebra `4×4` en representación funcional: `mm_assoc`, linealidad, iteración (§14) |
| `PLAN_PUENTE.md` | plan y sus correcciones medidas |

Nada de esto se teclea a mano: `P0.lean` lo escribe `generar_p0_hat.py`.

## 10. P1 sin huecos: la reescala anisótropa (`P1_Reescala.lean`)

P1 habla de enteros `(2·xu, 2·yv)`; P0 habla de ℤ[√3]. Que el signo del determinante entero fuera
el del cruz cartesiano era, hasta ahora, un argumento verificado en Python sobre 30 000 ternas.
`P1_Reescala.lean` lo convierte en teorema:

- `det_scale`: multiplicar las dos filas de un determinante 2×2 por `kx > 0` y `ky > 0` lo
  multiplica por `kx·ky` (álgebra sobre `Int`, sin Mathlib).
- `cross_toXY`: el cruz de dos puntos limpios de P0 vale `⟨0, det⟩` — la parte racional se anula.
- `cross_sign_bridge` y `properCross_bridge`: el predicado entero de P1 y el predicado en ℤ[√3] de
  P0 coinciden en signo sobre puntos del parche.
- `bridge_en_el_parche`: la cleanness de los 232 puntos del parche se **deriva** de
  `HatP1.cero` (`List.all_eq_true`), no se postula.

Axiomas de los cinco teoremas: `[propext]` o `[propext, Classical.choice, Quot.sound]`. Cero
`native_decide` y cero `sorry`.

## 11. P2: álgebra de substitución y Perron–Frobenius exacto (`P2_Sustitucion.lean`)

El generador **deriva** la matriz de las etiquetas que `construct_metatiles` declara en `hat.py`;
no se teclea ni se copia de la literatura. `M[i][j]` = metatiles hijos de tipo `i` dentro del padre
`j`:

```
M = [[3, 1, 2, 2],      h0 = [4, 1, 2, 2]    (H = 3 hat + 1 H1)
     [1, 0, 0, 0],      v0 = [10, 1, 8, 10]  (los 29 hijos del parche)
     [3, 0, 1, 1],
     [3, 0, 2, 3]]
```

Lo que compila el kernel:

| teorema | qué dice |
|---|---|
| `hats_0` / `hats_1` | `dot v0 (M⁰ h0) = 77` — el mismo 77 de P0, sin geometría; `dot v0 (M h0) = 562` |
| `M_sq_positive` | todas las entradas de `M²` son `≥ 1` ⇒ `M` primitiva |
| `cayley_hamilton_M` | `M⁴ − 7M³ + 7M − I = 0` |
| `chi_factoriza` | `(λ²−1)(λ²−7λ+1) = λ⁴ − 7λ³ + 0λ² + 7λ − 1` |
| `perron_eigen` | `2·(M·w)_i = (7+3√5)·w_i` para `i = 0..3`, con `w` en ℤ[√5] |
| `perron_w_pos` | las cuatro coordenadas de `w` son estrictamente positivas |
| `perron_lower` / `perron_upper` | `137/20 < φ⁴ < 343/50` |
| `perron_lower_core` / `perron_upper_core` | `67² < 5·30²` y `5·75² < 168²`, el entero desnudo de cada cota |
| `hats_growth_10` | `6^k ≤ totalHats k` para `k ≤ 10` |

El autovector lo resuelve el generador por eliminación racional exacta sobre el sistema 8×8 que
sale de `(2M − 7I)w = 3√5·w`: `w = (3+√5, 3−√5, 3√5−3, 6)`, todo positivo.

`hats(k)`, calculado con la matriz, `k = 0..10`:
`77, 562, 3869, 26551, 182000, 1247479, 8550365, 58605106, 401685389, 2753192647, 18870663152`.
Los cocientes convergen a `φ⁴ = 6.854101966…` desde arriba.

**Tres cosas que se refutaron midiendo**, y que se dicen porque el valor del artefacto está en
ellas:

1. El vector de sombreros `(4, 1, 2, 2)` **no** es autovector: `M·(4,1,2,2) = (21, 4, 16, 22)`
   frente a `φ⁴·(4,1,2,2) ≈ (27.42, 6.85, 13.71, 13.71)`. Sólo el cociente converge. La identidad
   exacta que suele atribuírsele es falsa.
2. «Factor de inflación no entero ⇒ aperiodicidad» es un *non sequitur*: no se certifica
   aperiodicidad en este repositorio y así se declara.
3. `construct_metatiles` sólo reclama **22 de los 29** hijos del parche; los 7 huérfanos (índices
   `5, 12, 13, 14, 17, 18, 19`, tipos `P, P, H, F, F, H, P`) quedan fuera del ensamblaje. La matriz
   no cambia porque se lee de las etiquetas de los 22 metatiles, no del recuento de hijos — pero el
   ensamblaje de la referencia está incompleto, y ése es el dato.

**Huecos declarados, no disimulados:** (a) que `λ⁴ − 7λ³ + 7λ − 1` sea el polinomio
*característico* lo calcula Faddeev–LeVerrier en Python; Lean certifica que aniquila a `M`.
(b) El paso de Perron–Frobenius «autovector positivo + primitividad ⇒ radio espectral = ese
autovalor» es el teorema clásico: aquí se certifican sus hipótesis, no el teorema. (c) La
recurrencia escalar está verificada para `k ≤ 10`; el paso general exige `matPow_add` y
distributividad del producto de matrices.

Tiempo medido: `P2_Sustitucion` compila en **5.4 s** (olean borrado, MacBook Air 8 GB), sin
Mathlib, sin red y sin `native_decide`.

## 12. Interfaz pública, instrumento de poda y lector de estado

**`P3_Interfaz.lean`** no demuestra nada nuevo: ensambla. `HatP3.certificado` reúne en un solo
objeto el parche disjunto en kernel, el puente `(2xu, 2yv) ↔ ℤ[√3]`, el autovector exacto en
ℤ[√5] y las cotas de `φ⁴`. P0 queda **fuera** del bundle, como `referencia_p0`, para que el
`#print axioms` del objeto público no arrastre `native_decide.ax_1_1`:

```
'HatP3.certificado' depends on axioms: [propext, Classical.choice, Quot.sound]
```

En el mismo módulo, `HatP3.huecos` declara las cinco deudas. Un manifiesto sin su lista de
huecos es propaganda.

**`poda_aristas.py`** mide la única optimización con retorno grande que queda: si las cajas de
dos *aristas* no se solapan, `properCross` no puede valer verdadero. Medido sobre el parche:

| medida | valor |
|---|---|
| pares con caja de sombrero solapada | 253 |
| productos arista × arista | 42 757 |
| podados por caja de arista | 40 624 (**95.0 %**) |
| quedan por evaluar en el kernel | 2 133 (**20.05×** menos) |
| cruces propios reales | 0 |
| poda sonora en las 40 624 parejas podadas | sí (se evalúan igualmente y dan falso) |

El factor de poda es una **cota superior optimista**: mide cuántas evaluaciones desaparecen, no
cuánto baja el tiempo de kernel. Ese tiempo ya está medido (§13) y la respuesta fue que el lema
**no se escribe**: 2.7× reales frente a un techo de 3.76×, por debajo del umbral pre-registrado de
3.0×.

**`estado.py`** es el ahorro de la próxima sesión: una invocación imprime toolchain, módulos con
su `sha256`, si el `.olean` es más nuevo que la fuente, los sellos (`INTACTO`/`MUTADO`) y la lista
de huecos **leída de Lean** (`HatP3.huecos`), no copiada. `--sellar` es un acto explícito y
separado: un guardián que se sella solo no guarda nada.

## 13. El cronómetro decide: benchmark pareado de la poda (`medir_kernel_poda.py`)

La pregunta no era «¿la poda reduce trabajo?» —eso lo dice el conteo— sino «¿cuánto tiempo de
kernel compra, y basta para pagar 250 líneas de Lean?». Se pre-registró el umbral **`speedup_cpu
>= 3.0` ⇒ `FORMALIZAR_PODA`**, y el instrumento mide tres módulos en el mismo `mktemp -d`, con la
misma geometría entera y los mismos lotes de 64:

| módulo | pares evaluados | qué aísla |
|---|---|---|
| `Completo` | 42 757 | el costo que hoy paga `P1_Kernel.lean` |
| `Podado` | 2 133 | lo que queda si el lema existe |
| `Piso` | 0 | **costo fijo**: aritmética de cajas, 2 673 `pairOK`, lotes |

Antes de medir nada, el instrumento re-verifica el sujeto: parsea los 77 bloques de sombrero de
`P1_Kernel.lean` y los compara vértice a vértice contra `poda_aristas.datos()` — **77 sombreros,
1 001 vértices, 0 diferencias**. Un benchmark sobre geometría distinta de la certificada no mide
nada.

| corrida | `Completo` | `Podado` | `Piso` | `speedup_cpu` | `speedup_wall` | techo `Piso` |
|---|---|---|---|---|---|---|
| 2 repeticiones (mediana) | 209.26 s | 78.42 s | — | **2.668** | 3.641 | — |
| 1 repetición | 193.34 s | 70.58 s | 51.46 s | **2.739** | 4.117 | **3.757** |

Veredicto sellado en `EVIDENCIA_BENCH_PODA.json`: **`DESCARTAR_PODA_EN_LEAN`**. El techo de 3.757×
está por encima del umbral, así que el descarte **no** es estructural: es que la poda sólo recupera
~123 s de 193 s. El desglose medido es el hallazgo:

| componente | costo |
|---|---|
| 40 624 productos podados | ~122.8 s |
| 2 133 productos que sobreviven | ~19.1 s |
| costo **fijo** (cajas + `pairOK` + lotes) | **~51.5 s (26 %)** |

Es decir: el punto caliente que nadie había costeado **no son los productos, es el costo fijo**.
Re-computar `bbox` para 2 673 parejas dentro del kernel cuesta más que multiplicar 40 624 veces.
Ahí el cociente beneficio/línea es otro y sigue sin medirse.

Los cocientes de pared (3.6×–4.1×) están inflados por contención en este MacBook Air de 8 GB: por
eso el veredicto usa CPU (`user + sys`), no reloj de pared.

## 14. Rama ejecutada: `P2_Potencias.lean` — el álgebra que faltaba para `H5`

Con la poda descartada, el turno se gastó en la deuda algebraica más limpia. `P2_Sustitucion`
representa la matriz como `List (List Int)` y la indexa con `List.getD`; eso basta para `decide`
sobre datos concretos pero **bloquea toda identidad genérica** (medido: `matVec (matMul A B) v =
matVec A (matVec B v)` cierra 14 de sus 16 componentes y las 2 restantes se quedan en `List.getD`).
`P2_Potencias` cambia la representación a **función** (`MatF := Nat → Nat → Int`): la aplicación
`A i j` es reducción beta, no indexación.

Demostrado en kernel puro, `[propext, Quot.sound]`, sin Mathlib, sin `sorry`, sin `native_decide`:

| teorema | contenido |
|---|---|
| `mm_assoc` | asociatividad del producto `4×4` — **la pieza que `H5` declaraba faltante** |
| `mv_mm` | `mv (mm A B) v = mv A (mv B v)` |
| `mv_add`, `mv_escala` | linealidad del producto matriz·vector |
| `mv_mpow_succ` | `mv (mpow A (k+1)) v = mv (mpow A k) (mv A v)` |
| `puente_k0…k3` | la representación funcional coincide con `HatP2.totalHats` en `k = 0…3` |
| `hatsF_cota_k3` | `6^3 ≤ totalHatsF 3` |

Dos lecciones de kernel que costaron intentos y quedan escritas aquí para no repetirlas:

1. **`repeat rw [a, b]` no distribuye nada.** `rw` con lista es atómico: si `b` no encuentra su
   patrón, deshace también la reescritura de `a` y `repeat` se detiene **sin error**, con el
   objetivo intacto. Hay que repetir de una en una (`repeat rw [Int.mul_add]`). `simp only` tampoco
   sirve: no re-visita los redexes que él mismo crea.
2. **La orientación de la recurrencia no es cosmética.** `mv (mpow A (k+1)) v = mv A (mv (mpow A k) v)`
   es **falsa como objetivo demostrable** desde `mm_assoc`/`mv_mm`: exigiría `mpow A k · A = A · mpow A k`.
   La forma correcta es `mv (mpow A k) (mv A v)`.

Lo que sigue abierto en `H5`: `∀ k`. Falta `mv I v = v` (partir el índice natural) y la
descomposición de `h0` en la base de autovectores de `M`.
