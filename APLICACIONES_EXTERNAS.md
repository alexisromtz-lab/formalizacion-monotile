# Aplicaciones externas del kernel exacto

Este árbol nació para certificar un parche de 77 sombreros. Al cerrar `H8` quedaron dos piezas
que sirven **fuera** del problema original, y este documento las describe sin adornos: qué se
entrega, qué se mide, qué **no** se promete y cómo se reproduce cada cifra.

Ninguna de las dos exige confiar en quien las escribió: la primera se audita con `sha256` y la
segunda con aritmética entera que cualquiera puede repetir.

---

## A. Gate de CI para certificados Lean 4: el recibo Merkle

**Problema.** Un repositorio Lean 4 que crece acumula teoremas con axiomas distintos. Revisar a
mano «¿este módulo sigue limpio?» no escala, y un `#print axioms` copiado a un README envejece a
la semana. Lo que falta es un artefacto pequeño, determinista y verificable que diga *qué contiene
el árbol y con qué axiomas se demuestra*, sin recompilar para leerlo.

**Entrega.** `scripts/indice_progresivo.py` emite dos artefactos:

| artefacto | contenido | tamaño |
|---|---|---|
| `INDICE_PROGRESIVO.json` | por módulo: bytes, líneas, `sha256[:16]`, declaraciones públicas, `import`s y `#print axioms` exactos | ~18 KB |
| `--recibo-merkle` | una hoja `sha256` por módulo (ruta + `sha256` + teoremas/axiomas), la lista plana de teoremas con `limpio: true/false` y la `raiz_merkle` | ~8 KB |

Cifras del cierre de `H8` (medidas, no estimadas):

* **13 módulos** `.lean`, **13 hojas** Merkle, **32 teoremas** con axiomas preguntados a Lean.
* Raíz Merkle: `55cc4be884905575b4fa695cdd694f2c3a79e4234676dd1f07d96a3e2cfe18b0`.
* Axiomas permitidos declarados: `propext`, `Quot.sound`, `Classical.choice`.
* Único teorema fuera de esa lista: `HatP0.patch_disjoint`, el `native_decide` de P0 que ya era
  deuda declarada. **No** hay axioma nuevo introducido por `H5` ni por `H8`.
* Dos emisiones seguidas son **byte a byte iguales**: no hay timestamps ni orden de `dict` en el
  hash. La raíz no depende del commit (las hojas sólo mezclan ruta, `sha256` y axiomas), así que
  se puede anclar en otra cadena sin que el simple avance del repositorio la invalide.

**Uso como gate.** El paso de CI es una comparación, no una compilación:

```bash
python3 scripts/indice_progresivo.py --verificar   # RC 0 si fuentes y axiomas no envejecieron
python3 scripts/indice_progresivo.py --recibo-merkle --recibo-salida recibo.json
```

`--verificar` recalcula el índice desde las fuentes y lo compara con el sellado; si un `.lean`
cambió sin re-emitir, o si un teorema ganó un axioma, el RC es distinto de cero. El recibo se
publica como artefacto del build: un tercero comprueba la raíz sin tener Lean instalado y sin
red.

**Qué compra el cliente.** Un gate que falla por *contenido* (axioma nuevo, módulo cambiado), no
por *tiempo de build*; y un recibo que se puede firmar o anclar fuera del repositorio. El coste de
mantenerlo es el de un generador de ~400 líneas, no el de una suite de tests.

---

## B. Verificador geométrico sin ε para nesting textil y CAD

**Problema.** Los motores de nesting y los CAD trabajan con tolerancias (`ε`) porque comparan
puntos flotantes. Una tolerancia resuelve el ruido de la máquina y a la vez **introduce** el
error que dice evitar: dos piezas que se tocan dentro de `ε` se declaran separadas, y el fallo
aparece en la cutter o en el render, no en el test. Cambiar `ε` mueve el fallo; no lo elimina.

**Entrega.** `scripts/kernel_separacion_exacta.py`: stdlib pura, sin Lean, sin red, sin `float`
en la geometría. Modela el retículo de 12 pliegues `ℤ[ζ₁₂]` con cuatro enteros
(`a + bζ + cζ² + dζ³`) y decide separación con **dos sombras enteras**:

* `proj(a,b,c,d) = (a, c)` y `proj2(a,b,c,d) = (b, d)`;
* `edgeDisjEither` poda una pareja de aristas si sus cajas se separan de forma estricta en
  **cualquiera** de las dos sombras;
* `proj_injective` (probado en Lean, `[propext]`) garantiza que las dos sombras juntas no
  colapsan puntos distintos del retículo.

La lógica es espejo de `FormalizacionMonotile/Spectre/ContactoZ12.lean`, que certifica con
`omega` y sin `sorry` que **cajas disjuntas en alguna sombra ⇒ ningún punto entero pertenece a
ambos segmentos** (`no_contact_of_either_shadow_boxDisj`, `[propext, Quot.sound]`). El motor
Python no re-demuestra el teorema: reproduce la decisión y verifica **paridad** contra los casos
del módulo Lean.

**Cifras medidas.**

| medida | valor | fuente |
|---|---|---|
| poda por caja de arista en el parche real | **40 624 / 42 757 = 95.01 %** productos cerrados | `EVIDENCIA_PODA_ARISTA.json` |
| CPU del parche completo → podado | **149.9 s → 88.1 s = 1.70×** (2 repeticiones, ABBA) | `EVIDENCIA_PODA_ARISTA.json` |
| poda del motor sobre 4 900 parejas sintéticas | **4 648 = 94.85 %** | `--benchmark` |
| coste frente al decisor completo en esas parejas | **2.4–2.8×** (5 corridas) | `--benchmark` |
| error de redondeo | **0** (todo `int`; porcentajes y cocientes en `Fraction`) | `--benchmark` |
| contorno del Spectre | 14 vértices, **77** parejas no adyacentes sin contacto | `--self-test` |
| par Spectre / copia girada 30° + traslación | **196** parejas sin contacto | `--self-test` |
| recibo B2B sobre el anillo de radio 5 | **12 936 / 12 936** pares podados, **0** contactos, `SIN_COLISION` | `--recibo-b2b` |
| `proj1` sola frente a `proj1 ∥ proj2` en ese anillo | **12 044** vs **12 936** (los 892 falsos solapamientos se resuelven) | `--recibo-b2b` |
| testigo extremo H9a sobre el parche | **5 852** casos ordenados sin fallo | `scripts/testigos_h9.py` |
| oráculo H10 sobre Q/T y el anillo | Q/T `COLISION_INTERIOR`; **132** ordenados y **12 936** aristas `SIN_SOLAPE` | `scripts/testigos_h10_exacto.py` |
| oráculo H10 sobre el parche de 77 fichas | **2 colisiones** (`55/57`), `pairOK` diría `true` | `EVIDENCIA_H10_EXACTO.json` |
| verificador B2B autónomo | **179** líneas, stdlib, acepta el recibo y rechaza 1 byte mutado | `scripts/verificar_geometria_b2b.py` |
| paridad `onSegZ` contra pertenencia racional | **1 679 616** casos | `--self-test` |

El benchmark usa cinco familias del contorno (original, copia girada 30° y tres traslaciones
enteras) para que la poda vea cajas que a veces se solapan; no es una malla arbitraria. Las
2.4–2.8× son el cociente entre decidir todas las parejas con `properCross` y decidir primero la
caja, calculada **en la misma corrida**. La cifra de 1.70× es la del parche Lean real, no la del
juguete: por eso se citan las dos, cada una con su fuente.

**Qué compra el cliente.** Un prefiltro que descarta el ~95 % de parejas con enteros y sin `ε`,
antes de tocar el decisor caro; y, cuando la poda no basta, un certificado Lean del lema que la
justifica. El motor se puede incrustar en un pipeline de Python sin dependencias; el certificado
queda como anexo auditable.

### Recibo B2B: una línea que un tercero puede verificar solo

Para que la oferta no dependa de leer este documento, el motor emite un **recibo canónico de una
sola línea** sobre un caso concreto de nesting: el anillo de 12 copias quirales del Spectre de
radio 5 (el mismo de `EVIDENCIA_PODA_SPECTRE_Z12.json`). El recibo contiene el caso, las 12
baldosas, los **12 936** pares de aristas entre baldosas distintas, la poda exacta como dos enteros
(`poda_num / poda_den`, sin porcentaje redondeado), cuántos cierra `proj1` sola (**12 044**),
cuántos comparten de verdad un punto entero del retículo (**0**) y el veredicto
`SIN_COLISION`/`COLISION`. El campo `sha256` cubre el resto del JSON serializado con claves
ordenadas y sin espacios, así que dos emisiones son byte a byte iguales.

```bash
python3 -B scripts/kernel_separacion_exacta.py --recibo-b2b
python3 -B scripts/kernel_separacion_exacta.py --verificar-recibo RECIBO_B2B.json
```

`--verificar-recibo` no confía en el archivo: recalcula el anillo entero desde los 14 vértices,
comprueba el `sha256` y exige que **todos** los campos coincidan con la recalculación. No importa
Lean, no usa red y no toca `float` en la geometría. La verificación es autónoma en el sentido
fuerte: si el caso o el recuento cambian, el RC deja de ser 0.

**Qué NO promete.** No decide «interiores disjuntos»: decide separación de cajas y ausencia de
punto entero común en los segmentos. La implicación completa sigue siendo el hueco `pairOK_sound`
(§18 del README), y `boxDisj` es estricto, así que un contacto colineal degenerado **no** se poda.
Un integrador que necesite el decisor semántico completo debe añadir el test exacto de contacto
colineal; el falsificador de ese hueco está en `scripts/contraejemplo_pairOK.py`.

**Testigo extremo (H9a), medido y no vendido como prueba.** `scripts/testigos_h9.py` comprueba
sobre el par Spectre y sobre las 77 fichas del parche que, para toda pareja ordenada, existe una de
las 12 direcciones de 30° y un vértice exterior con proyección máxima. Se confirma en **5 852**
casos ordenados del parche y en las dos orientaciones del par Spectre, sin fallos
(`EVIDENCIA_H9_TESTIGOS.json`). Ese testigo demuestra **no contención** de un vértice, no
disjunción de interiores; el mismo script incluye el par cuadrado/triángulo donde el testigo existe
en ambas direcciones y los interiores se solapan. Es la razón por la que `pairOK_sound` sigue
abierto y no se declara cerrado.

### Oráculo de solape de interiores (H10), exacto y con su límite escrito

`scripts/testigos_h10_exacto.py` decide el solape de **interiores** con cuatro cláusulas exactas:
cruce propio, borde colineal solapado del mismo lado, vértice estrictamente dentro y punto interior
estrictamente dentro; normaliza a sentido antihorario y trabaja en `Q(√3)` con `Fraction` y en
`ℤ[ζ₁₂]` con enteros. Cierra el contraejemplo Q/T (`COLISION_INTERIOR`, testigo `(1/4, 4/5)`) y
deja el anillo de radio 5 en `SIN_SOLAPE` con **12 936** pares de aristas y **0** contactos.

La misma corrida **refuta** la lectura geométrica del parche de 77 fichas: las fichas 55 y 57
comparten un tramo colineal del mismo lado y `(15, −43/10)` cae dentro de ambas. `pairOK` devuelve
`true` para ese par, así que `pairOK_sound` es falso en el parche de referencia. El verificador no
lo oculta: la evidencia se emite con `h10_confirmada = false` y estado `REFUTADA_EN_EL_PARCHE`.
Este es el límite que un integrador debe leer antes de vender «interiores disjuntos»: el oráculo es
exacto como cómputo determinista, pero su completitud invoca Jordan para polígonos y no está en Lean.

Para el paquete autónomo, `scripts/verificar_geometria_b2b.py` (587 líneas, stdlib pura, sin
imports internos) recalcula el anillo y valida `RECIBO_B2B.json`; un byte cambiado en el recibo
devuelve RC 1. El `--self-test` del kernel lo ejecuta extremo a extremo y comprueba ambos RC.

### Recibo de layout completo (H11): el solape colineal que un motor `float` pierde

El caso que ningún test de tolerancia ve es el del parche de referencia: las fichas 55 y 57
comparten un tramo de borde **colineal, del mismo lado y de longitud positiva**, con `(15, −43/10)`
estrictamente dentro de las dos. Un motor que compara distancias con `ε` mide «separación 0» y,
según dónde caiga el redondeo, puede devolver `sin colisión` o `contacto aceptable`; un test de
vértices tampoco lo ve, porque el solape no está en ningún vértice. El área es la misma en valor
absoluto: no es contención, es borde compartido.

El esquema `b2b-layout-v1` convierte ese hallazgo en un artefacto que el cliente puede auditar
solo: el recibo lleva **el layout entero** (vértices `[a,b,c,d]` de `ℤ[ζ₁₂]`, escala entera) y el
verificador recalcula las cuatro cláusulas exactas en `Q(√3)`, sin `float`, sin red y sin importar
nada del repositorio. Tres recibos versionados:

| recibo | contenido | veredicto | testigo |
|---|---|---|---|
| `RECIBO_ANILLO_Z12.json` | 12 baldosas del Spectre, radio 5 | `SIN_COLISION` | — |
| `RECIBO_PARCHE_Z12.json` | 77 fichas de referencia | `COLISION_DETECTADA` | `(15, −43/10)` en `[55, 57]` |
| `RECIBO_LIMPIO_Z12.json` | 76 fichas (sin la 57) | `SIN_COLISION` | — |

```bash
python3 -B scripts/generar_layouts_h11.py --verificar     # los 3 layouts son los generados
python3 -B scripts/kernel_separacion_exacta.py --recibo-parche
python3 -B scripts/kernel_separacion_exacta.py --verificar-recibo RECIBO_PARCHE_Z12.json
python3 -B scripts/verificar_geometria_b2b.py RECIBO_PARCHE_Z12.json
```

Cuatro propiedades que sí se compran:

1. **Determinismo byte a byte**: `sha256` sobre el JSON canónico; dos emisiones son idénticas.
2. **Mutación detectable**: un byte cambiado, un campo de menos o un testigo falso dan RC 1.
3. **La geometría manda sobre el hash**: un veredicto manipulado con el `sha256` recalculado
   también da RC 1, porque el verificador no confía en el campo `veredicto`.
4. **Compatibilidad**: el recibo del anillo en el formato nuevo reproduce exactamente los recuentos
   del recibo audit-only `RECIBO_B2B.json` (12 936 pares de aristas, 12 044 podados por `proj1`,
   0 contactos).

Y una frontera: el recibo decide solape de **interiores**, no áreas ni empaquetabilidad. Para
mallas grandes, el prefiltro bi-sombra de la sección B sigue siendo el primer paso; el verificador
de layout es el árbitro exacto de las parejas que el prefiltro no cierra.

El mismo salto está formalizado en Lean: `pairOK_exacto` (5 852 parejas del parche, `false` en
`(55,57)` y `(57,55)`) cierra con `[propext, Classical.choice, Quot.sound]` y sin `sorry`. Quien
compre el gate Merkle de la sección A puede citar ese teorema con nombre y axiomas.

---

## C. Entrada desde dibujos: JSON de vértices y SVG

El recibo de la sección B′ exigía escribir los vértices en `ℤ[ζ₁₂]` a mano, que es correcto y
hostil. `scripts/ingestar_layout_b2b.py` (stdlib pura, `Fraction`) acepta dos dialectos corrientes y
emite el mismo `b2b-layout-v1` verificado:

```bash
# lista de polígonos con vertices [x, y] (o {"x":..,"y":..})
python3 -B scripts/ingestar_layout_b2b.py \
    --formato json-vertices --entrada EJEMPLO_INGESTA_VERTICES.json \
    --salida LAYOUT_INGESTA_B2B.json --recibo RECIBO_INGESTA_B2B.json

# SVG simple: polygon / polyline / path con M L H V Z absolutos
python3 -B scripts/ingestar_layout_b2b.py \
    --formato svg --entrada dibujo.svg \
    --salida LAYOUT_INGESTA_B2B.json --recibo RECIBO_INGESTA_B2B.json

# recalcula desde la entrada y compara bytes (RC 1 si algo no cuadra)
python3 -B scripts/ingestar_layout_b2b.py \
    --formato json-vertices --entrada EJEMPLO_INGESTA_VERTICES.json \
    --salida LAYOUT_INGESTA_B2B.json --recibo RECIBO_INGESTA_B2B.json --verificar
```

Tres decisiones que el adaptador **no** toma por ti:

1. **Decimales exactos.** El JSON se lee con `parse_float=str` y cada número se convierte a
   `Fraction`; nunca pasa por `float`. La escala es el mínimo común múltiplo de los denominadores:
   un vértice `(x, y)` se guarda como `[s·x, 0, 0, s·y]` y decodifica a `2s·(x, y)`.
2. **Nada de transformaciones silenciosas.** Un `<g transform=…>`, un comando relativo (`m`, `l`,
   `h`, `v`, `z`) o una curva dan RC 1: certificar el dibujo transformado sería certificar otro
   dibujo. Tampoco se invierte el eje Y: se conserva tal cual.
3. **Sólo parte racional.** El adaptador escribe `[a, 0, 0, d]`; un vértice con componente `√3`
   sigue exigiendo el layout escrito a mano. Es una frontera del formato, no del verificador.

El ejemplo versionado son dos triángulos con medios (`EJEMPLO_INGESTA_VERTICES.json`, escala 2) y
producen `RECIBO_INGESTA_B2B.json` con `SIN_COLISION` y `sha256` interno `781963e5…`. El flujo
ingesta → recibo → verificación → mutación de 1 byte está en el `--self-test` del kernel.

---

## D. Paquete B2B autónomo: recibo, verificador, dictamen y manifiesto

H13 añade un modo de **empaquetado**, no de ingesta: toma un layout `b2b-layout-v1` ya codificado y
entrega todo lo que un tercero necesita para auditar el veredicto sin el repositorio.

```bash
python3 -B scripts/ingestar_layout_b2b.py --paquete-b2b \
    --entrada LAYOUT_H12_77_Z12.json --caso h13-parche-reparado-77 \
    --salida-dir PAQUETE_B2B
```

Escribe exactamente cuatro ficheros:

| fichero | contenido |
|---|---|
| `recibo_layout.json` | recibo resellado desde `poligonos` y `escala`, con `sha256` |
| `verificar_geometria_b2b.py` | copia autónoma del verificador, sin imports internos |
| `DICTAMEN_GEOMETRICO.md` | veredicto, conteos, cláusulas y frontera de confianza |
| `MANIFIESTO_SHA256.txt` | SHA-256 de los otros tres, con nombres relativos |

Garantías mecánicas: el paquete no contiene rutas absolutas ni marcas de tiempo, dos ejecuciones
producen bytes idénticos (`cmp`) y un byte cambiado en el recibo hace que el verificador empaquetado
responda `RECHAZADO` con RC 1. Para el layout reparado de H13 el recibo da `SIN_COLISION`, 77
polígonos, 5 852 pares ordenados y `sha256 803e27d7…`; los 1 963 contactos de aristas son contactos
de frontera, no colisiones. El índice con el módulo nuevo tiene 14 módulos, 35 teoremas con axiomas
y raíz Merkle `bce30eb128eeeb5f930d2b11dfe7bace342300dc19d5246e78348e9e3a28d80b` (las cifras de
la sección A son el cierre histórico de H8).

El dictamen dice también lo que el paquete **no** prueba: el layout es sin colisión, no un
embaldosado edge-to-edge; el área doblada constante (`10816·√3` en P0, `43 264` en la reescala de
P1) no sustituye a Jordan; y la no-contención se certifica con testigos, no por monotonía del área.

---

## E. Holgura exacta y comparación de revisiones

H14 amplía el contrato B2B con dos preguntas que un nesting o un CAD hacen de verdad: «¿cuánto se
separan las piezas?» y «¿qué cambió respecto de la revisión anterior?». Las dos se responden sin
`float` y sin red.

```bash
# veredicto con holgura minima (unidades de diseno)
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json \
    --holgura-minima 1/10

# diff autonomo contra la revision base
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json \
    --comparar-contra LAYOUT_H12_77_Z12.json
```

La holgura es la **distancia mínima exacta al cuadrado entre fronteras**, en `Q(√3)` con
`Fraction`, dividida por `(2·escala)²` para expresarla en unidades de diseño. El veredicto tiene
tres valores: `SIN_COLISION` (sin cláusulas y holgura ≥ mínimo), `HOLGURA_INSUFICIENTE` (sin
colisión pero demasiado cerca) y `COLISION_DETECTADA`. Fichas que se tocan dan holgura 0: el parche
H14, con 1 988 contactos, es `HOLGURA_INSUFICIENTE` para cualquier umbral positivo. Si hay colisión
no se emite holgura (`holgura2: null`), porque la distancia sólo se afirma entre fronteras
disjuntas. Sin `--holgura-minima` el payload es idéntico a H9–H13: los recibos viejos no cambian.

El diff es un recibo `b2b-comparacion-v1` que **embebe las dos revisiones completas**, de modo que
se verifica sin el fichero base. `sha256_layout` es una huella de `{escala, poligonos}`; `cambios`
es la lista exacta de índices con lista de vértices distinta; `area2` es el área doblada por lado en
unidades de diseño. En el caso real, v1→v2 da `cambios = [57]`, la misma `n = 77`, la misma
`escala = 2` y el mismo `area2 = [0, 1, 308, 1]` (`308√3`).

`--comparar-contra` también funciona al empaquetar: el paquete pasa a cinco ficheros (añade
`comparacion_revisiones.json`) y el dictamen gana una sección con huellas, cambios, áreas y
veredictos. El RC es 1 si el veredicto es `COLISION_DETECTADA` o `HOLGURA_INSUFICIENTE`; el
dictamen se escribe igualmente para que el rechazo sea auditable.

La frontera de confianza es la misma que en D: la holgura mide **fronteras**, no interiores de
polígonos no convexos, y `winding2Z12 = 0` no significa «fuera» (faltan Jordan y simplicidad). Lo
certificado en Lean es el valor del entero de enrollamiento (`HatP1I.winding_self`,
`HatP1I.winding_disjoint`), no esa equivalencia.

---

## F. Auditoría topológica exacta de un layout

H15 responde una pregunta anterior a cualquier métrica: **¿qué forma tiene el layout?** Un nesting
que se entrega como lista de polígonos puede ser un disco, un anillo o varias islas, y hasta H14 el
recibo no lo decía. `--topologia` añade al recibo un bloque de enteros calculado sobre el
2-complejo **subdividido** (toda arista original se parte por los vértices que caen estrictamente
dentro, porque el layout no es edge-to-edge):

```json
{"topologia": {"V": 526, "E": 603, "F": 77, "chi": 0, "ciclos": [157, 10],
               "componentes": 1, "componentes_dual": 1,
               "componentes_frontera": 2, "frontera": 167, "t_junctions": 38}}
```

Los dos layouts de referencia:

| layout | V | E | F | χ | frontera | ciclos | T | lectura |
|---|---|---|---|---|---|---|---|---|
| H14 (57 = `ref0`) | 526 | 603 | 77 | 0 | 167 | 157 + 10 | 38 | anillo con hueco |
| H14 sin la 57 | 519 | 594 | 76 | 1 | 163 | 163 | 37 | disco |
| H15 (57 = `rot6`) | 530 | 606 | 77 | 1 | 174 | 174 | 37 | disco |

El flag es **aditivo**: sin él, el payload, `recibo_layout.json` y `DICTAMEN_GEOMETRICO.md` son
byte a byte los de H9–H14 (`cmp` idéntico contra `HEAD`), dos corridas con el flag son idénticas y
un byte mutado en el recibo da RC 1. En Lean, `TopologiaH14` y `TopologiaH15` certifican cardinales,
`euler` en forma `V + F = E + χ` (sin resta truncada), incidencia 1 o 2, frontera exacta, ciclos
simples disjuntos, conectividad del 1-esqueleto por árbol BFS explícito, conectividad del dual y
que cada T-junction es un vértice estrictamente dentro del segmento de una ficha. Axiomas
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `native_decide`.

El self-test del kernel añade `prueba_topologia` con tres casos de verdad conocida —disco
(`V=6, E=7, F=2, χ=1`), anillo 3×3 sin centro (`V=16, E=24, F=8, χ=0`, ciclos `[12, 4]`) e islas
(`V=8, E=8, F=2, χ=2`)—, la identidad de Euler en cada uno, ausencia de la clave sin el flag,
rechazo de un vértice fuera de rejilla y mutación de 1 byte con restauración.

**Frontera de confianza.** `χ` y el número de componentes son invariantes **combinatorios** del
complejo que construimos, no un teorema de clasificación de superficies: «anillo» es la lectura de
`(χ = 0, dos fronteras, 1-esqueleto y dual conexos)`, no `H₁ ≅ ℤ`. La subdivisión es nuestra: el
complejo no es el pegado literal de las fichas. `conexo` es conectividad del 1-esqueleto, no del
espacio subyacente, y `dual_conexo` usa adyacencia por arista compartida. Nada de esto decide si el
layout es físicamente fabricable.

### F'. Homología entera y corona de 101 fichas (H16)

H16 lleva el conteo a los **grupos de homología sobre `ℤ`** y lo ejerce sobre un layout grande.
`--homologia` añade al recibo

```json
{"homologia": {"betti": [1, 1, 0], "borde_borde_cero": true, "componentes": 1,
               "euler_poincare": true, "torsion_libre": true}}
```

calculado con bordes `∂₁`, `∂₂` explícitos (`∂₁∘∂₂ = 0` comprobado sobre enteros), rangos por
eliminación entera de Bareiss y Betti `β₀ = V − rango ∂₁`, `β₁ = (E − rango ∂₁) − rango ∂₂`,
`β₂ = F − rango ∂₂`. La ausencia de torsión se certifica con un menor `F×F` de `∂₂` de determinante
`±1` sacado de un árbol BFS del dual; si el dual no es conexo, `torsion_libre = false` (islas).

La **corona de 101 fichas** (`LAYOUT_CORONA_Z12.json`) se obtiene pegando fichas a las aristas
exteriores de H14 y conserva el anillo:

| layout | V | E | F | χ | frontera | ciclos | T | Betti |
|---|---|---|---|---|---|---|---|---|
| H14 | 526 | 603 | 77 | 0 | 167 | 157 + 10 | 38 | (1,1,0) |
| corona H16 | 790 | 891 | 101 | 0 | 431 | 421 + 10 | 38 | (1,1,0) |

En Lean, `TopologiaH16.lean` demuestra la **ley de pegado** `χ(KA ∪ KB) = χ(KA) + χ(KB) − χ(S)`, el
caso de cadena (`−1`), la **ley de frontera** `|∂(KA ∪ KB)| = |∂KA| + |∂KB| − 2k` y que rellenar una
cavidad con una cara **sube** `χ` en 1 (abrirla lo baja); `CoronaH16.lean` certifica la corona con
los mismos teoremas que H14/H15. Axiomas `[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0
`native_decide`.

**Frontera de confianza (H16).** Los Betti son del complejo subdividido, no del espacio físico ni del
pegado literal. `torsion_libre = true` sólo se afirma con dual conexo y menor unimodular. La corona
sigue siendo un anillo (`χ=0`, dos fronteras), no un disco. La ley de pegado es aritmética exacta del
pushout, no un cociente de tipos.

### F''. Generador de `H₁`, cociclo dual y Stokes discreto (H17)

H17 da el testigo que H16 no daba: un **generador explícito** del ciclo que sostiene `H₁`, un
**cociclo** que lo detecta y un **criterio de obstrucción** al relleno, con `--ciclos-homologia` en el
paquete B2B.

```json
{"ciclos_homologia": {"anillo": true, "sigma": 1, "periodo": 1, "periodo_ext": -1,
                      "winding_interior": 1, "winding_exterior": 0, "rellenable": false,
                      "alpha": [[509,-1],[517,1],...], "z_gen": [[489,1],[490,-1],...],
                      "z_ext": [...], "z_int": [...], "borde_total": [...]}}
```

El bloque comprueba `∂₁(z_gen) = 0`, `δ¹(α) = 0`, `⟨α,z_gen⟩ = 1` y la identidad de borde
`∂₂(1_F) = z_ext + σ·z_int` (o `= z_ext` en un disco). En los cuatro layouts:

| layout | β₁ | `∂₂(1_F)` | σ | periodo int/ext | winding | rellenable |
|---|---|---|---|---|---|---|
| H14 anillo | 1 | `z_ext + z_int` | `+1` | `1 / −1` | `+1 / 0` | no |
| corona H16 | 1 | `z_ext + z_int` | `+1` | `1 / −1` | `+1 / 0` | no |
| H15 disco | 0 | `z_ext` | — | — | — | sí |
| H14\{57} | 0 | `z_ext` | — | — | — | sí |

En Lean, `CohomologiaH17.lean` (240 líneas) prueba el pairing `⟨α,z⟩`, la **identidad de Stokes
discreta** `⟨α,∂₂w⟩ = ⟨δ¹α,w⟩`, el **teorema de obstrucción** (`δ¹α = 0` y `⟨α,z⟩ ≠ 0` ⇒
`¬ ∃ w, ∂₂w = z`), los periodos `1`, `−1`, `1` por `decide` y `no_relleno` para la cavidad de H14.
Axiomas `[propext, Quot.sound]` (y `[propext]` en `punto_escala`); 0 `sorry`, 0 `native_decide`.

**Frontera de confianza (H17).** `stokes`/`obstruccion` son álgebra exacta sobre listas, no un
cociente de tipos; las tablas las valida el generador y el verificador. El certificado Lean cubre el
anillo H14; los discos se certifican como rellenables en Python. El enrollamiento es del complejo
subdividido, no del espacio físico.

### F'''. Simetría `D₁₂` y cuantización modular (H19)

H19 añade una obstrucción **aritmética** al relleno, independiente de la homología: cada ficha mide
`S = ±64`, luego `F` fichas miden `64·F`; una cavidad de `S_int = +32` no es múltiplo de `64` y no
admite relleno entero. El bloque `simetria_modular` de `--simetria-modular` lo certifica con `int`:

```json
{"simetria_modular": {"orden": 24, "cerrado": true, "det4": [1],
                      "fijan_L": 12, "cosete_zetaL": 12, "det_cartas": [-1, 1],
                      "giro2": [[0,-1],[1,1]], "det_giro2": 1,
                      "reflejo2": [[1,1],[0,-1]], "det_reflejo2": -1,
                      "S_caras_abs": [64], "S_borde": -4928, "S_borde_mod64": 0,
                      "S_int": 32, "S_int_mod64": 32}}
```

En Lean, `SimetriaAreaH19.lean` (194 líneas) prueba `area_cuantizada_cavidad`,
`no_relleno_modular_cavidad_32`, `cavidad_h14_es_media`, `cavidad_corona_es_media`,
`no_relleno_cavidad_h14`, `no_relleno_cavidad_corona`, `cuantizada_{h14,corona,limpio}`,
`det_giro2` y `det_reflejo2`. Axiomas `[propext]`; 0 `sorry`, 0 `native_decide`.

**Frontera de confianza (H19).** `D₁₂` (orden 24) es un subgrupo de `GL₄(ℤ)`, no el grupo de Galois
de `ℤ[ζ₁₂]` (orden 4). Las 24 matrices tienen `det₄ = +1`; el signo `±1` es el de la carta física
`2×2` sobre `ℤ + ℤζ₆`. Python enumera y verifica la acción cara a cara; Lean certifica la
cuantización, las cavidades `±32` y los dos determinantes de la carta. No decide fabricabilidad.

### F''''. Grupo de Galois, normalización de `D₁₂` e isometría exacta (H20)

H19 sabía que `D₁₂` (orden 24) no es el grupo de Galois del anillo. H20 lo identifica y lo conecta:
`Gal(ℚ(ζ₁₂)/ℚ) ≅ C₂ × C₂` (orden 4), su intersección con `D₁₂` es `{σ₁, σ₁₁}` (orden 2) y el grupo
generado `⟨D₁₂, Gal⟩ = D₁₂ ⋊ C₂` tiene orden **48**, no 96. `σ₅` no está en `D₁₂`, pero lo normaliza
(`σ₅ R σ₅ = R⁵`, `σ₅ S σ₅ = S`). El bloque `galois_isometria` de `--galois-isometria` lo certifica
con `int`, y cada `σ_k` conserva la norma exacta en `ℤ[√3]` de vértices, aristas y áreas:

```json
{"galois_isometria": {"galois_elementos": [1,5,7,11], "galois_orden": 4,
                      "galois_cerrado": true, "galois_conmutativo": true,
                      "galois_orden_dos": true, "galois_det4": [1],
                      "interseccion_d12": [1,11], "d12_orden": 24,
                      "extension_orden": 48, "normaliza_d12": true,
                      "s5_R5": true, "s5_S": true, "det_cartas": [1,-1,1,-1],
                      "vertices": 4004, "aristas": 4004, "caras": 308,
                      "comprobaciones": 8316, "norma_zeta12_Zsqrt3": true,
                      "isometria_exacta": true, "area_equivariante": true}}
```

En Lean, `GaloisIsometriaH20.lean` (257 líneas) prueba `z3norma_mul`, `normaL_giro`,
`normaL_reflejo`, `carta_hom`, `det_cartas`, `carta_isometria`, `cruz_carta`, `gal_solo_cuatro`,
`sigma4_hom`, `sigma4_orden_dos`, `normaliza_R`, `normaliza_S` y `sig5_fuera_d12`. Axiomas
`[propext]` (matrices) y `[propext, Quot.sound]` (norma y cartas); 0 `sorry`, 0 `native_decide`.

**Frontera de confianza (H20).** No se formaliza teoría de Galois: se certifican las cuatro matrices
concretas y sus relaciones. El orden 48 es el de `⟨D₁₂, Gal⟩`; 96 es el producto ingenuo que ignora
la intersección de orden 2. Python enumera `D₁₂` (24), `Gal` (4) y los 35 748 chequeos
de los cuatro layouts (17 212 vértices, 17 212 aristas, 1 324 caras); Lean certifica el anillo
`ℤ[√3]`, las cuatro cartas y la isometría simbólica. No decide fabricabilidad.

### F'''''. Forma de Eisenstein, estabilizador de `L` e índice de giro exacto (H21)

H20 dejó el grupo `G₄₈` (orden 48) sobre `ℤ[ζ₁₂]`. H21 pregunta qué subgrupo **fija el retículo
físico** `L = ℤ + ℤζ₆`, qué forma conserva y cómo se lee el giro sin `float`. El estabilizador
`H_L` tiene **24** elementos (índice **2** en `G₄₈`); la forma de Eisenstein
`Q(a,c) = a² + ac + c² = |a + cζ₆|²` es invariante en las 24 cartas; el índice de giro es `±1` sin
paso antipodal. El bloque `giro_eisenstein` de `--giro-eisenstein` lo certifica con `int`:

```json
{"giro_eisenstein": {"g48_orden": 48, "g48_cerrado": true,
                     "estabilizador": 24, "indice_estabilizador": 2,
                     "kernel_cartas": 2, "imagen_cartas": 12,
                     "det_positivo": 12, "det_negativo": 12,
                     "eisenstein": "a^2+a*c+c^2", "eisenstein_invariante": true,
                     "eisenstein_comprobaciones": 24,
                     "ciclos": [{"n": 157, "rot": -1, "suma": -12},
                                {"n": 10, "rot": 1, "suma": 12}],
                     "rots": [-1, 1], "giro_total": 0, "anillo": true,
                     "antipodal": false, "equivariancia": true,
                     "comprobaciones_giro": 96, "vertices": 1001}}
```

El anillo H14 y la corona dan `Rot = (−1,+1)` (total 0); los discos H15 y H14\{57} dan `Rot = −1`.
En Lean, `GiroEstabilidadH21.lean` (200 líneas) prueba `Q_cuatro` (`4Q = (2a+c)²+3c²`),
`Q_nonneg`, `Q_eq_zero`, `anillo_no_disco`, `obstruccion_doble`, `indice_rot`, `indice_anillo`,
`paso_no_antipodal` y la tabla de signos. Axiomas `[propext, Quot.sound]`; 0 `sorry`,
0 `native_decide`; `lake build` 0 warnings.

**Frontera de confianza (H21).** `Q` se certifica invariante en las 24 cartas de `H_L`; fuera de
`H_L` la carta a `GL₂(ℤ)` no está definida porque esas `g` llevan `L` a `ζL`. El giro se mide con
direcciones exactas de raíz 12-ésima, no con `_winding`. Python enumera `G₄₈`, `H_L` y los 288
chequeos de giro; Lean certifica la identidad de `Q`, la lectura `±1` y la separación anillo/disco.
No decide fabricabilidad.

### F''''''. Gauss–Bonnet discreto, `D6` y las seis unidades de Eisenstein (H22)

H21 midió el giro de una frontera en `{±1}`. H22 lo convierte en ley: `∑_{C∈∂K} Rot(C) = −χ(K)`
sobre el complejo subdividido, y clasifica el grupo puntual `D6 ≤ GL₂(ℤ)` que la realiza junto con
la forma de Eisenstein `Q(a,c) = a² + ac + c²`. Los cuatro layouts dan `χ = V − E + F` y
`∑Rot = −χ`; el total de aristas de frontera es **935** y las cuatro fronteras realizan las **12**
direcciones de `ℤ/12`. El bloque `gauss_bonnet_d6` de `--gauss-bonnet-d6` lo certifica con `int`:

```json
{"gauss_bonnet_d6": {"V": 526, "E": 603, "F": 77, "chi": 0,
                     "aristas_frontera": 167, "ciclos": 2,
                     "rots": [-1, 1], "giro_total": 0, "gauss_bonnet": true,
                     "balance_total": 0, "balance_esperado": 0,
                     "direcciones_realizadas": 12,
                     "orbitas_d6": 2, "orbitas_g48": 1,
                     "d6_orden": 12, "d6_cerrado": true,
                     "d6_presentacion": true,
                     "d6_det_positivo": 6, "d6_det_negativo": 6,
                     "d6_igual_imagen_HL": true,
                     "unidades": 6, "unidades_orbitas": 1,
                     "unidades_transitiva": true}}
```

Los discos (H15 y H14\{57}) dan `χ = 1` y `∑Rot = −1`; los anillos (H14 y corona) dan `χ = 0` y
`∑Rot = (−1,+1) = 0`. `D6` tiene orden **12**, cierra, cumple `giro⁶ = reflejo² = 1`,
`reflejo·giro·reflejo = giro⁵` y reparte `det` en **6 + 6**. `Q = 1` tiene exactamente **seis**
unidades, en una sola órbita; las 12 direcciones forman **dos órbitas de 6** bajo `D6` y **una de
12** bajo `G₄₈`. En Lean, `GaussBonnetD6H22.lean` (210 líneas) prueba `Chi`, `gauss_bonnet_disco`,
`gauss_bonnet_anillo`, los totales de los cuatro layouts, la presentación y clausura de `D6`, el
reparto de determinantes, `unidades_seis`, `unidades_orbita` y `orbitas_d6_dos`. Axiomas
`[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]`; 0 `sorry`,
0 `native_decide`; `lake build` 0 warnings.

**Frontera de confianza (H22).** La igualdad de conjuntos **`D6` = imagen de `H_L`** se certifica en
Python (`_self_test`), no en Lean. Gauss–Bonnet se comprueba sobre el complejo subdividido concreto
de cada layout, no para un complejo arbitrario. La afirmación «una sola órbita de 935 direcciones»
es **falsa para `D6`**: son dos órbitas de 6; solo `G₄₈` da una de 12. No decide fabricabilidad.

### F'''''''. Sistema de raíces `A2`, grupo de Weyl y retículo de pesos (H23)

H22 dejó dos órbitas de direcciones bajo `D6` (exponentes pares e impares) sin identificar qué las
realiza. H23 las nombra: las **raíces de `A2`** y los **pesos minimales** del retículo dual
`P = Q^*`. Las seis unidades de Eisenstein son las raíces (`G = ((2,1),(1,2))`, norma `2`,
productos en `{−2,−1,1,2}`, Cartan `[[2,−1],[−1,2]]` de determinante `3`); sólo producen **tres**
reflexiones distintas, involuciones de determinante `−1`, que generan `W(A2) = S₃` de orden `6`.
`D6 = W ∪ (−W)` tiene orden `12` y coincide con las doce matrices de H22.

```json
{"raices_a2": {"raices": 6, "raices_norma": 2,
               "cartan": [[2, -1], [-1, 2]], "cartan_det": 3,
               "reflexiones": 3, "productos_orden3": 24,
               "productos_identidad": 12,
               "weyl_orden": 6, "weyl_det_positivo": 3, "weyl_det_negativo": 3,
               "weyl_orbitas_raices": 1, "weyl_orbitas_tamanos": [6],
               "weyl_transitiva": true, "weyl_libre": true,
               "d6_orden": 12, "d6_igual_weyl_por_signo": true,
               "d6_transitiva_raices": true,
               "pesos": 6, "pesos_indice": 3,
               "pesos_colores": [1, 1, 1, 2, 2, 2],
               "direcciones_raices": [0, 2, 4, 6, 8, 10],
               "direcciones_pesos": [1, 3, 5, 7, 9, 11],
               "aristas_frontera": 167, "aristas_raices": 95,
               "aristas_pesos": 72, "vertices_en_Q": 526}}
```

Las seis raíces dan sólo tres reflexiones (la aplicación raíz → reflexión es `2` a `1`); si
`|⟨α,β⟩| = 1` el producto `s_α s_β` tiene orden `3` (`24` pares), y si vale `2` es la identidad
(`12` pares). `W` actúa de forma regular (una órbita de `6`) y como las seis permutaciones sobre
las tres rectas. Los seis pesos minimales son `(1,1), (−1,2), (2,−1), (−1,−1), (1,−2), (−2,1)`,
con colores `(p+q) mod 3 ∈ {1,2}` (`3+3`); las raíces apuntan a los exponentes pares y los pesos a
los impares, que es la partición que veía H22.

**Frontera de los cuatro layouts.** Cada arista de frontera usa una dirección de raíz o de peso:
H14 `167 = 95 + 72`, H15 `174 = 98 + 76`, H14\{57} `163 = 93 + 70`, corona `431 = 263 + 168`;
total **`935 = 549 + 386`** sobre `2365` vértices, todos en `Q = L = ℤ²`. En Lean,
`SistemaRaicesA2H23.lean` (240 líneas) prueba la forma, las tres reflexiones, los órdenes de los
productos, `W = S₃`, `D6 = W ∪ (−W)` (igual a `matricesD6`), los colores de los pesos y el censo;
0 `sorry`, 0 `native_decide`; `lake build` 0 warnings.

**Frontera de confianza (H23).** Lean certifica que los seis pesos listados tienen norma `3` y
colores `1,1,1,2,2,2`; la **completitud** de la lista (`Q = 3` no tiene más soluciones enteras) se
verifica en Python. Las 12 direcciones **no** son una sola órbita de `D6`: son dos de `6`; H23 sólo
les da nombre. La igualdad de conjuntos `D6 = W ∪ (−W)` con las doce matrices de H22 sí se prueba
en Lean. No decide fabricabilidad.

### F''''''''. Completitud de `Q = 3`, fusión exacta y color `ℤ/3` (H24)

H23 dejó la completitud de la lista de pesos como verificación de Python. H24 la demuestra en Lean
y añade la estructura de fusión: la identidad `(2a+c)² + 3c² = 4·Q(a,c)` acota `|a|,|c| ≤ 2`, y la
enumeración exacta de `[−2,2]²` deja **sólo** los seis pesos de H23. Partiendo por color
`(a+c) mod 3` en `A` (color `2`) y `B` (color `1`), la fusión es exacta:

- `A + A`: `9` sumas = `6` pesos distintos de `B` (`Q = 3`) + `3` dobles `2A` (`Q = 12`);
- `A + B`: `9` sumas = `3` ceros + las `6` raíces, cada una multiplicada por `3`;
- regla `ℤ/3`: `2+2 ≡ 1`, `2+1 ≡ 0`, `1+1 ≡ 2`.

```json
{"fusion_pesos_a2": {"q3_total": 6, "q3_completo": true, "q3_cota": [2, 2],
                     "A": [[1, 1], [1, -2], [-2, 1]],
                     "B": [[-1, 2], [2, -1], [-1, -1]],
                     "fusion_AA_total": 9, "fusion_AA_q3": 6,
                     "fusion_AA_q12": 3, "fusion_AA_color": 1,
                     "fusion_AB_total": 9, "fusion_AB_cero": 3,
                     "fusion_AB_raices": 6, "fusion_AB_color": 0,
                     "raices_frontera": 95, "color1_frontera": 36,
                     "color2_frontera": 36, "frontera": 167,
                     "conservacion_ciclos": true, "conservacion_caras": true}}
```

**Color en la frontera.** Cada paso de raíz (exponente par) tiene color `0`; cada paso de peso
tiene `(Δa+Δc) mod 3`. En los cuatro layouts: H14 `167 = 95 + 36 + 36`, H15 `174 = 98 + 38 + 38`,
H14\{57} `163 = 93 + 35 + 35`, corona `431 = 263 + 84 + 84`; total **`935 = 549 + 193 + 193`**.
Cada uno de los `6` ciclos y de las `331` caras tiene igual número de pasos de color `1` y `2`, luego
color total `0 mod 3`. La razón es general (`conservacion` en Lean): un ciclo cerrado tiene
`ΣΔa = ΣΔc = 0`, y cualquier funcional lineal desaparece módulo `3`.

**Conciliación.** Sobre `P` se cumple `a − c ≡ 0 (mod 3)` de forma idéntica, así que `(a−c) mod 3`
no puede ser el color de un peso; el color es `(a+c) mod 3`. La conservación `0 mod 3` vale para
cualquier funcional lineal en un ciclo cerrado; la elección sólo importa para partir los pesos en
`3+3`.

En Lean, `FusionPesosA2H24.lean` (235 líneas) prueba `pesos_completos`, `AA_q3_igual_B`,
`AA_q12_igual_2A`, `AB_tercios`, `AB_tres_raices` y `conservacion`, con sólo
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `native_decide`; `lake build` 0 warnings.
En el paquete B2B, `--fusion-pesos-a2` añade el bloque anterior sin alterar ninguna salida sin el
flag.

**Frontera de confianza (H24).** Lean prueba la completitud y la conservación general; Python
certifica el censo concreto. No se afirma balance por línea de dirección (falla en el ciclo grande
de H14: `(−1,2)` aparece `13` veces y `(1,−2)` `12`); sólo el balance agregado de color. No decide
fabricabilidad.

### F'''''''''''. Inmersión de Coxeter en `H₀` y cúbica de Weyl `I₃` (H25)

H25 responde a una pregunta algebraica concreta: dentro del retículo físico, ¿cómo se distinguen
los **espejos** de `A2` de sus **cámaras**? La respuesta es una inmersión isométrica en el plano de
traza cero y una cúbica que se anula exactamente en los espejos.

El retículo `A2` se sumerge en `H₀ = {x ∈ ℤ³ : x₁+x₂+x₃ = 0}` de dos formas:

```
iota(a,c) = (a, c, −a−c),          |iota|² = 2·Q(a,c),
y(a,c)    = (2a+c, −a+c, −a−2c),   |y|²    = 6·Q(a,c),
I₃(a,c)   = (2a+c)(−a+c)(−a−2c) = y₁y₂y₃,
I₃² + 27·(a·c·(a+c))² = 4·Q³.
```

Los ceros de `I₃` son las tres rectas de espejo. Por eso `I₃ = 0` en los seis pesos (`Q = 3`),
`I₃ = ±2` en las seis raíces (`Q = 1`) y `I₃ = ±16` en las raíces duplicadas (`Q = 4`). Bajo
`W(A2) = S₃` es seudo-invariante: `I₃(w·v) = det(w)·I₃(v)`.

```json
{"coxeter_invariantes_a2": {"iota_norma": 2, "weyl_norma": 6,
                            "discriminante": true, "weyl_anti": true,
                            "espejos": 3, "camaras": 6, "pesos": 6,
                            "frontera": 935, "raices_minimas": 440,
                            "raices_dobles": 109, "raices_frontera": 549,
                            "espejos_frontera": 386,
                            "i3_positivo": 297, "i3_negativo": 252,
                            "i3_cero_frontera": 386, "i3_suma_frontera": -540,
                            "caras": 331, "caras_espejos": 6,
                            "caras_equilibradas": 150, "caras_positivas": 68,
                            "caras_negativas": 113, "ciclos": 6}}
```

**Censo por layout.** H14 `167 = 42 + 32 + 8 + 13 + 72` (`Σ I₃ = −60`); H15 `174 = 44 + 32 + 8 +
14 + 76` (`−72`); H14\{57} `163 = 41 + 31 + 8 + 13 + 70` (`−60`); corona `431 = 138 + 80 + 8 + 37 +
168` (`−348`). Total **`935 = 265 + 175 + 32 + 77 + 386`**, con `440` raíces mínimas, `109`
duplicadas y `549` raíces. Las `331` caras tienen exactamente `6` pasos de espejo.

En Lean, `CoxeterInvariantesA2H25.lean` (197 líneas) prueba `coxeter_norma_exacta`,
`weyl_norma_dual`, `discriminante`, `espejos_cero`, `camaras_raices`, `dobles_raices`,
`weyl_s3_accion_coxeter` y los totales, con sólo `[propext, Classical.choice, Quot.sound]` (y
`espejos_cero` sólo `[propext]`); 0 `sorry`, 0 `native_decide`; `lake build` 0 warnings. En el
paquete B2B, `--coxeter-invariantes-a2` añade el bloque anterior sin alterar ninguna salida sin el
flag.

**Frontera de confianza (H25).** Lean certifica las identidades enteras y los totales; Python
verifica el censo concreto de los cuatro layouts. `I₃` es una cúbica relativa (depende de la carta
y cambia de signo bajo reflexiones), no un invariante topológico global. No decide fabricabilidad.

### Dualidad cúbica `J₃` y color por signo (H26)

La cúbica dual de Mordell–Eisenstein se define como el producto de las tres formas de raíz,

```
J₃(a,c) = a c (a+c) = −x₁x₂x₃,   (x₁,x₂,x₃) = iota(a,c) = (a, c, −a−c),
```

y cumple, para todo `(a,c) ∈ ℤ²`, la identidad `I₃² + 27 J₃² = 4Q³`. Sus ceros son complementarios
a los de `I₃`: `J₃ = 0` en los tres ejes de raíz (`a=0`, `c=0`, `a+c=0`) y `I₃ = 0` en las tres
rectas de espejo. En los seis pesos el color `ℤ/3` se lee del signo:

```
J₃ = +2  ⇔  (a+c) mod 3 = 2,     J₃ = −2  ⇔  (a+c) mod 3 = 1.
```

Bajo `W(A2) = S3`, `J₃` es **invariante** e `I₃` es el carácter alternante (`det`); y
`J₃(−a,−c) = −J₃(a,c)`. (Dos correcciones al plan original: `J₃` no es seudo-invariante y los
signos `±2` están al revés de como se habían propuesto; ambas cosas se comprobaron con enteros
exactos.)

**Censo.** Todo paso de raíz o doble aporta `J₃ = 0`; cada cara tiene `3` pesos de cada color, así
que `Σ J₃ = 0` por cara y por ciclo. Total `193 + 193 = 386` pesos, `549` raíces, `935` aristas,
`Σ J₃ = 0`, `331` caras, `6` ciclos. Es consecuencia de la conservación de color de H24, no una
quiralidad nueva.

```json
{"mordell_dualidad_a2": {"j3_positivo": 193, "j3_negativo": 193,
                         "j3_cero_frontera": 549, "frontera": 935,
                         "pesos_frontera": 386, "caras": 331,
                         "caras_balanceadas": 331, "j3_invariante": true,
                         "i3_anti": true, "j3_signo_color": true}}
```

En Lean, `MordellDualidadA2H26.lean` (131 líneas) prueba `j3_iota`, `mordell_eisenstein`,
`j3_signo_color`, `dualidad_cubica`, `j3_invariante`, `i3_anti`, `j3_impar` y los totales, con
sólo `[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `native_decide`; `lake build` 0
warnings. En el paquete B2B, `--mordell-dualidad-a2` añade el bloque anterior sin alterar ninguna
salida sin el flag (byte a byte contra `6d7a8db` en 4 layouts × 67 combinaciones y 6 recibos).

### Polinomio de Chevalley–Weyl y caracteres de Verlinde (H27)

El polinomio que reúne las dos cúbicas es

```
P(t) = t³ − Q(a,c) t + J₃(a,c) = (t−a)(t−c)(t+a+c),    4Q³ − 27J₃² = I₃².
```

Sus tres raíces son las coordenadas de Coxeter. En las seis raíces (`Q = 1`) es `t³−t`, con tres
raíces simples; en los pesos (`Q = 3`) tiene raíz doble: `t³−3t−2 = (t−2)(t+1)²` (color 1) y
`t³−3t+2 = (t+2)(t−1)²` (color 2). La raíz doble es el espejo del peso: `I₃ = 0 ⇔ discriminante
nulo`.

Con `ω = ζ₁₂⁴` en pares enteros `u + vω` (`ω² = −1−ω`):

```
S[j][k] = ω^{jk},   S·conj(S) = 3I,   N_c N_d = N_{c+d},   N_c S = S·diag(ω^{−ck}),
```

donde `N_c` son las matrices de fusión `ℤ/3` de H24. Es el puente explícito entre la fusión y los
caracteres de Verlinde del grupo cíclico de orden `3`; no es una `S` modular con niveles.

El carácter de borde `Φ = n₀ + n₁ω + n₂ω² = (n₀−n₂) + (n₁−n₂)ω` es real porque cada ciclo y cada
cara tienen `n₁ = n₂`:

| layout | `n₀` | `n₁` | `n₂` | `Φ` | caras |
|---|---|---|---|---|---|
| H14 | 95 | 36 | 36 | 59 | 77 |
| H15 | 98 | 38 | 38 | 60 | 77 |
| H14\{57} | 93 | 35 | 35 | 58 | 76 |
| corona H16 | 263 | 84 | 84 | 179 | 101 |
| **total** | **549** | **193** | **193** | **356** | **331** |

`331` caras reales (`181` con `Φ=4`, `150` con `Φ=5`) y `6` ciclos reales. Corrección al plan: el
término constante es `n₀−n₂`, no `n₀−n₁`; coinciden porque `n₁=n₂` en todo borde cerrado.

```json
{"chevalley_verlinde_a2": {"phi_frontera": 356,
                           "aristas_raices": 549, "aristas_color1": 193,
                           "aristas_color2": 193, "frontera": 935,
                           "caras": 331, "caras_reales": 331,
                           "verlinde_ortogonalidad": true,
                           "verlinde_fusion": true,
                           "caracter_borde_real": true}}
```

En Lean, `ChevalleyVerlindeA2H27.lean` (176 líneas) prueba `chevalley_factorizacion`,
`chevalley_raices`, `chevalley_discriminante`, las factores `t³−t`, `t³−3t−2`, `t³−3t+2`,
`chevalley_pesos_dobles`, `verlinde_ortogonalidad`, `verlinde_fusion`, `verlinde_diagonal` y
`caracter_borde_real`, más los censos por layout; sólo `[propext, Classical.choice, Quot.sound]`,
0 `sorry`, 0 `native_decide`, 0 warnings. En el paquete B2B, `--chevalley-verlinde-a2` añade el
bloque anterior sin alterar ninguna salida sin el flag.

**Frontera de confianza (H26).** `J₃` es una cúbica relativa a la carta de Coxeter, no un
invariante topológico global. `Σ J₃ = 0` en toda frontera y `J₃ = 0` en toda cara son
consecuencias del balance `3+3` de pesos por cara; el censo es degenerado y no mide una quiralidad
macroscópica. No decide fabricabilidad.

### Pesos dominantes, Casimir `3C₂` y energía exacta del borde (H28)

H28 acopla la teoría de pesos dominantes de `A2` al censo de la frontera. Con `C = [[2,−1],[−1,2]]`:

```
C · (3C⁻¹) = 3I,       3C₂(a,b) = a² + ab + b² + 3a + 3b,
dim(a,b) = (a+1)(b+1)(a+b+2)/2,       Δ(a,c,−a−c) = I₃(a,c).
```

`dim` es entera y los 15 dominantes de nivel `≤ 4` dan dimensiones `1,3,3,6,6,8,10,10,15,15,15,15,
24,24,27`, con `3C₂` `0,4,4,10,10,9,18,18,16,16,28,28,25,25,24` y trialidad `(a−b) mod 3`.

El borde pesa cada paso por la norma de Eisenstein de su dirección: `Q=1` raíz simple, `Q=4` raíz
doble, `Q=3` peso. Con `a` pasos `Q=1`, `b` pasos `Q=4` y `n₁ = n₂` pesos de cada color:

```
E_Q   = a + 4b + 3(n₁+n₂),          E_red = a + b + 6n₁,
E_Q − L = 3b + 4n₁,   E_Q − Φ = 3b + 7n₁,   E_Q − E_red = 3b.
```

| layout | `a` | `b` | `n₁=n₂` | `E_Q` | `E_red` | `L` | `Φ` | caras |
|---|---|---|---|---|---|---|---|---|
| H14 | 74 | 21 | 36 | 374 | 311 | 167 | 59 | 77 |
| H15 | 76 | 22 | 38 | 392 | 326 | 174 | 60 | 77 |
| H14\{57} | 72 | 21 | 35 | 366 | 303 | 163 | 58 | 76 |
| corona H16 | 218 | 45 | 84 | 902 | 767 | 431 | 179 | 101 |
| **total** | **440** | **109** | **193** | **2034** | **1707** | **935** | **356** | **331** |

Dos correcciones al plan: la frontera sí tiene `109` pasos dobles `Q=4`, así que `ΣQ = 2034`; los
`1707` son la energía reducida (`2034 − 1707 = 3·109`). Y las leyes `E_Q−L = 4n₁`, `E_Q−Φ = 7n₁`
sólo valen sin dobles; las correctas son `3b + 4n₁` y `3b + 7n₁`. Las `331` caras caen en dos
clases: `(13,6,1,3,3,4,28)` con `181` caras y `(14,8,0,3,3,5,26)` con `150`.

Totales de los cuatro layouts (el bloque de un layout concreto repite su propia fila):

```json
{"weyl_casimir_a2": {"energia_q": 2034, "energia_red": 1707, "b": 109,
                     "L": 935, "phi": 356, "dominantes": 15,
                     "caras": 331,
                     "caras_clases": [[13,6,1,3,3,4,28,181],
                                      [14,8,0,3,3,5,26,150]],
                     "cartan_inversa": true, "casimir_weyl": true,
                     "vandermonde": true}}
```

En Lean, `WeylCasimirA2H28.lean` (214 líneas) prueba la dualidad Cartan–Killing, la identidad de
Casimir, la dimensión de Weyl entera, el denominador de Weyl, las leyes de energía y los censos;
sólo `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `native_decide`, 0 warnings. En el
paquete B2B, `--weyl-casimir-a2` añade el bloque anterior sin alterar ninguna salida sin el flag.

**Frontera de confianza (H28).** `E_Q` es una lectura geométrica exacta del borde, no una energía
física ni una medida de fabricabilidad. Acoplar los 15 pesos dominantes al censo de pasos es una
lectura algebraica, no una teoría de representaciones del material. Que `n₁ = n₂` y que sólo
aparezcan dos clases de cara son hechos de estos cuatro layouts: el certificado Python los exige y
fallaría si un layout futuro los rompiera.

### Ley por tesela, doble conteo y partición de Kostant–Weyl (H29)

H29 sube de la arista a la cara. En las `331` caras de los cuatro layouts, con `n₁=n₂=3`:

```
a + 2b = 8,   E_Q + 2L = 54,   E_Q + 2Φ = 36,   L + b = 14,   Φ + b = 5,
L = a+b+6,    Φ = a+b−3,       E_Q = a+4b+18.
```

Las cinco se cumplen en `331/331` caras; las dos clases `(13,6,1,3,3,4,28)` (`181` caras) y
`(14,8,0,3,3,5,26)` (`150`) verifican ambas `a+2b=8`. Con `n₁=n₂=3` las cuatro últimas se deducen
de `a+2b=8`
y `a` es par. El doble conteo de aristas,

```
Σ_caras Σ_{e∈C} w(e) = 2 · w(interior) + w(frontera),
```

da `a+2b = 2648 = 8·331` (`2·995 + 658`), `L = 4453` (`2·1759 + 935`) y `E_Q+2L = 17874 = 54·331`
(`2·6985 + 3904`). Los seis ciclos suman `L=935` y `a+2b=658`, pero **no** heredan `54/36`: en un
ciclo `n₁=n₂` es `34` o `84`, no `3`.

Para `v = pα₁+qα₂`, `K(p,q) = min(p,q)+1` y la multiplicidad de Kostant es la suma alternada de
Weyl sobre `S₃`. El adjunto tiene `m(0,0)=2` y `Σm = 8 = 6·1 + 2` (seis raíces una vez, el cero dos
veces); `6·K(1,1)+2 = 14` contaba doble las raíces.

`diag(1,ω,ω²)` **no** es central en `SU(3)`: el centro es `ℤ/3 = {I,ωI,ω²I}`. El carácter de Weyl
`χ_λ(diag(1,ω,ω²)) = Σ_μ m_λ(μ) ω^{b(μ)}` vale `1` en `1,10,10̄`, `−1` en `8` y `0` en el resto.
El carácter central verdadero es `χ_λ(ωI) = ω^{(a−b) mod 3}·dim`. La corrección queda registrada
porque la propuesta inicial trataba ese toro como central.

Totales de los cuatro layouts (el bloque de un layout concreto repite su propia fila):

```json
{"conservacion_tesela_weyl_a2": {"caras": 331, "leyes": [8,54,36,14,5],
                                 "sumas": [2286,181,4453,1474,8968,2648,17874,11916],
                                 "doble_conteo": [[995,1759,6985],[658,935,3904]],
                                 "ciclos": [[157,68,21,34,34,55,356,110,670],
                                            [10,6,0,2,2,4,18,6,38],
                                            [174,76,22,38,38,60,392,120,740],
                                            [163,72,21,35,35,58,366,114,692],
                                            [421,218,45,84,84,179,902,308,1764],
                                            [10,6,0,2,2,4,18,6,38]],
                                 "adjunto": [2,2,8], "dominantes": 15}}
```

En Lean, `ConservacionTeselaWeylA2H29.lean` (230 líneas) prueba la ley universal, la energía, la
paridad, las clases de cara, los totales, el doble conteo, Kostant y los caracteres; 0 `sorry`, 0
`native_decide`, 0 warnings, sin axiomas propios. En el paquete B2B,
`--conservacion-tesela-weyl-a2` añade el bloque anterior sin alterar ninguna salida sin el flag
(`bad=0` en 374 corridas contra `8e467fa`).

**Frontera de confianza (H29).** `a+2b=8` y las dos clases de cara son hechos de estos cuatro
layouts; el certificado Python los exige y fallaría si un layout futuro los rompiera. El doble
conteo sí es una identidad combinatoria general. Kostant y los caracteres son álgebra de `𝔰𝔩₃`, no
una teoría de representaciones del material. `χ(diag(1,ω,ω²))` no es central; el carácter central
es `χ(ωI)`. Nada de esto decide fabricabilidad.

### Índice de Dynkin entero y Euler celular (H30)

H30 une dos invariantes enteros que estaban separados: el segundo índice de Dynkin de `A2` y la
característica de Euler celular de los cuatro parches. Se usa
`I₂(a,b) = dim(a,b)·3C₂(a,b)/12`, **el doble** del índice físico `T(R) = dim·C₂/dim(adj)`.

Con `ρ = (1,1)`, `(ρ,ρ) = 2`, `h∨ = 3` y `dim(8) = 8`, Freudenthal–de Vries toma la forma entera

```
12·(ρ,ρ) = h∨·dim(8) = 24,        3C₂(ρ) = 9 = 3·h∨.
```

En los 15 dominantes (`a+b ≤ 4`), `3C₂ = a²+ab+b²+3a+3b` y `dim = (a+1)(b+1)(a+b+2)/2` dan

```
dim = [1,3,3,6,6,8,10,10,15,15,15,15,24,24,27]
I₂  = [0,1,1,5,5,6,15,15,20,20,35,35,50,50,54],   residuos mod 12 = [0]*15.
```

Dos correcciones: `(2,0),(0,2)` dan `5,5` (no `6,5`) y `(2,2)` da `54` (no `27`; `27` es `dim`).
La aditividad tensorial cierra `3⊗3̄ = 8⊕1` y `3⊗3 = 6⊕3̄` como `1·3+1·3 = 6 = 6+0` y
`1·3+1·3 = 6 = 5+1`.

En el 2-complejo, `χ = V − E + F = 2 − b` y `Σ_f L(∂f) = 2·E_int + E_bdr`:

```json
{"indice_dynkin_euler_a2": {"dominantes": 15,
                            "indice_tabla": [0,1,1,5,5,6,15,15,20,20,35,35,50,50,54],
                            "freudenthal": [2,3,8,24,24], "tensor": [[6,6],[6,6]],
                            "euler": [2365,2694,331,2,1759,935,6,4453,4453]}}
```

Por parche: H14 `526/603/77 → χ=0` (anillo, 2 ciclos); H15 `530/606/77 → χ=1` (disco);
H14\{57} `519/594/76 → χ=1` (disco); corona `790/891/101 → χ=0` (anillo). `Σχ = 2` y
`ΣL = 4453 = 2·1759 + 935`. **Corrección registrada:** la propuesta inicial invertía H14 y
H14\{57}; la medición real es H14 anillo y H14\{57} disco, como corresponde a escindir una cara.

En Lean, `IndiceDynkinEulerA2H30.lean` (120 líneas) prueba Freudenthal–de Vries, la integralidad en
los 15 dominantes y la caja `a+b ≤ 4`, la tabla, la aditividad tensorial, la escisión y los censos
de los cuatro parches; 0 `sorry`, 0 `native_decide`, 0 warnings, sin axiomas propios. En el paquete
B2B, `--indice-dynkin-euler-a2` añade el bloque anterior sin alterar ninguna salida sin el flag
(`bad=0` en 430 corridas contra `c9beff1`).

**Frontera de confianza (H30).** La integralidad de `I₂` se certifica en los 15 dominantes y en la
caja acotada, no para todo `(a,b)`. `I₂` es el doble de `T(R)`; la normalización se declara.
Freudenthal–de Vries se evalúa en `A2`, no se formaliza en general. Anillo/disco y `V,E,F` son de
estos cuatro layouts; `χ = 2−b` e incidencia son combinatorias. Nada de esto decide fabricabilidad.

### Gauss–Bonnet combinatorio y fusión tensorial de `A2` (H31)

H31 cierra el lado tensorial y el defecto angular. En el 2-complejo se define
`δ_V(v) = 2 − deg(v) + f(v)` y `δ_F(f) = 2 − L(∂f)`; como `Σ_v f(v) = Σ_f L(∂f)`, el término de
incidencia se cancela y queda `Σδ_V + Σδ_F = 2(V − E + F) = 2χ`.

| layout | `V` | `E` | `F` | `χ` | `Σδ_V` | `Σδ_F` | interior | borde | pinza |
|---|---|---|---|---|---|---|---|---|---|
| H14 | 526 | 603 | 77 | 0 | 885 | −885 | 359 | 167 | 0 |
| H15 | 530 | 606 | 77 | 1 | 886 | −884 | 356 | 174 | 0 |
| H14\{57} | 519 | 594 | 76 | 1 | 875 | −873 | 356 | 163 | 0 |
| corona H16 | 790 | 891 | 101 | 0 | 1149 | −1149 | 359 | 431 | 0 |
| **total** | **2365** | **2694** | **331** | **2** | **3795** | **−3791** | **1430** | **935** | **0** |

En cada fila `Σδ_V + Σδ_F = 2χ` (`0, 2, 2, 0`). **Corrección registrada:** no hay vértices de
pinzamiento (`δ_V ≤ 0`) en ninguno de los cuatro layouts — todos son interiores (`δ_V = 2`) o de
borde simple (`δ_V = 1`); el defecto negativo vive en las caras (`L = 13` o `14`). La cirugía
`H14 → LIMPIO` quita `7` vértices, `9` aristas y `1` cara: `(526−7) − (603−9) + (77−1) = 1`, con
`χ: 0 → 1`.

Las cuatro fusiones de `𝔰𝔩₃` cierran a la vez dimensión, índice de Dynkin ponderado y Casimir:

```json
{"casimir_tensor_gauss_bonnet_a2": {
    "gauss_bonnet": {"V": 526, "E": 603, "F": 77, "chi": 0,
                     "defecto_vertices": 885, "defecto_caras": -885,
                     "suma": 0, "identidad": true,
                     "vertices": {"interior": 359, "borde": 167,
                                  "pinzamiento": 0, "otros": 0}},
    "tensor": {"dimension": [[9,9],[9,9],[24,24],[64,64]],
               "indice_dynkin": [[6,6],[6,6],[26,26],[96,96]],
               "casimir": [[72,72],[72,72],[312,312],[1152,1152]],
               "identidades": true}}}
```

Las fusiones son `3⊗3̄ = 8⊕1`, `3⊗3 = 6⊕3̄`, `3⊗8 = 15⊕6̄⊕3` y
`8⊗8 = 27⊕10⊕10̄⊕8⊕8⊕1`. En Lean, `CasimirTensorGaussBonnetA2H31.lean` (131 líneas) prueba
`gauss_bonnet_combinatorio_2d`, las cuatro evaluaciones `δ_V + δ_F = 2χ`, `censo_vertices`, la
cirugía y las doce identidades tensoriales; 0 `sorry`, 0 `native_decide`, 0 warnings, sin axiomas
propios. En el paquete B2B, `--casimir-tensor-gauss-bonnet-a2` añade el bloque anterior sin alterar
ninguna salida sin el flag (`bad=0` en 490 corridas contra `3f04e27`).

**Frontera de confianza (H31).** Gauss–Bonnet se certifica en forma combinatoria y en estos cuatro
layouts; el censo sin pinzamientos es de estos parches, no de todo complejo. La integralidad de `I₂`
sigue acotada a los 15 dominantes y a la caja `a+b ≤ 4`. Las fusiones son identidades numéricas de
`dim`, `I₂` y Casimir, no reglas de Littlewood–Richardson generales. Nada decide fabricabilidad.

### Norma ciclotómica, anomalía cúbica de `A2` y Hodge–Euler (H32)

H32 conecta la norma de `ℤ[ζ₁₂]`, la anomalía cúbica de las representaciones dominantes de `A2` y
el pegado discreto de Euler–Hodge. Con `x = ζ₁₂`, `x⁴ = x² − 1`, se definen

```
U = a₀² − a₂² + 2a₁a₃ + a₃²,        W = 2a₀a₂ + a₂² − a₁² − 2a₁a₃,
N(z) = U² + UW + W²,                4N = (2U + W)² + 3W².
```

De ahí `N ≥ 0` y `N(z) = 0` sólo si `U = W = 0`. El homomorfismo `φ(z) = (U,W)` lleva el producto
de `ℤ[ζ₁₂]` al producto de Eisenstein de `ℤ[ω]`, luego `N(zw) = N(z)N(w)`. Los generadores
canónicos valen `N(1) = N(ζ₁₂) = N(1 − ζ₁₂) = 1` y `N(1 + ζ₁₂²) = 9 = 3C₂(8)`: la norma del
generador `1 + ζ₁₂²` coincide con el Casimir del adjunto de `A2`.

La anomalía de la representación `(p,q)` es

```
A3(p,q) = (p−q)(p+2q+3)(2p+q+3)(p+1)(q+1)(p+q+2) / 120.
```

Es entera en la caja `p,q ≥ 0`, `p+q ≤ 4`, se anula en las autoconjugadas, es antisimétrica y
toma `0, 1, −1, 7, −7, 0, 27, −27, 14, −14, 77, −77, 64, −64, 0`. Se conserva en las cinco
fusiones `3⊗3̄`, `3⊗3`, `3⊗6`, `3⊗8` y `8⊗8` con la identidad
`dim(W)·A3(U) + dim(U)·A3(W) = Σ A3(R)`.

El Euler–Hodge `χ = b₀ − b₁ + b₂` reproduce el Euler celular: anillo `(1,2,1) → 0`, disco
`(1,0,0) → 1`, esfera total `(1,0,1) → 2`. La suma de los cuatro parches da `2` y la de defectos
da `4 = 2·2`; el pegado es aditivo sin término cruzado.

```json
{"anomalia_cubica_hodge_norma_z12": {
    "norma": {"unidades": [[[1,0,0,0],1], [[0,1,0,0],1],
                           [[1,-1,0,0],1], [[1,0,1,0],9]],
              "multiplicativa": true, "puente_casimir": true},
    "anomalia": {"tabla": [0,1,-1,7,-7,0,27,-27,14,-14,77,-77,64,-64,0],
                 "antisimetrica": true, "autoconjugada": true},
    "hodge": {"b": [1,2,1], "chi": 0, "mayer_vietoris": true,
              "tipo": "anillo"}}}
```

En Lean, `AnomaliaCubicaHodgeNormaZ12H32.lean` (338 líneas) declara 11 definiciones y prueba 34
teoremas; 0 `sorry`, 0 `native_decide`, 0 warnings, sin axiomas propios. En el paquete B2B,
`--anomalia-cubica-hodge-norma-z12` añade el bloque anterior sin alterar ninguna salida sin el flag
(`bad=0` en 78 corridas contra `a82c830`); mutar un valor y re-sellar da RC 1.

**Frontera de confianza (H32).** La norma se certifica para la presentación `x⁴ = x² − 1` y los
generadores indicados; la multiplicatividad usa el homomorfismo explícito a `ℤ[ω]`, no teoría
algebraica de números general. La anomalía es una identidad polinómica entera en la caja
`p+q ≤ 4`; no se clasifican anomalías globales. Hodge–Euler es combinatorio en estos cuatro parches
y Mayer–Vietoris es una suma de enteros, no una sucesión exacta general. Nada decide fabricabilidad.

### Acción de `D12`, Weyl `A2` y dualidad de Poincaré–Lefschetz (H33)

H33 añade el grupo dihedral que actúa sobre `ℤ[ζ₁₂]`, la capa unitaria y el grupo de Weyl de `A2`,
y la dualidad combinatoria con el Lefschetz del `12`-gono. La multiplicación por `x = ζ₁₂` es
`T(a₀,a₁,a₂,a₃) = (−a₃,a₀,a₁+a₃,a₂)` y la conjugación
`σ(a₀,a₁,a₂,a₃) = (a₀+a₂,a₁,−a₂,−a₁−a₃)`. Se verifica `T⁶ = −1`, `T¹² = 1`, `σ² = 1`,
`TσT = σ`, `σTσ = T¹¹`, la invariancia de la norma y que las `24` huellas en `(1,x)` son distintas.

La capa `u² + uw + w² = 1` tiene seis unidades de Eisenstein; las doce raíces `xᵏ` caen `4+4+4` en
las tres raíces cúbicas. Las reflexiones `s₁(m₁,m₂)=(−m₁,m₁+m₂)` y `s₂(m₁,m₂)=(m₁+m₂,−m₂)`
generan `W(A2) = S3`, conservan `Q = m₁²+m₁m₂+m₂²` y cumplen la trenza. El Casimir desplazado es
`C₂(p,q) = Q(p+1,q+1) − Q(1,1) = p²+pq+q²+3p+3q`, y `(p+1)(q+1)(p+q+2)` cambia de signo bajo
las dos reflexiones afines.

La dualidad `(V,E,F) ↦ (F,E,V)` conserva `χ`; para la identidad `Λ = χ`. En el `12`-gono la
rotación `T` no fija celda (`Λ = 0`) y `σ` fija dos vértices y ninguna arista (`Λ = 2`).

```json
{"weyl_a2_dihedro_d12_poincare": {
    "d12": {"orden": 24, "huellas": 24, "orbita_raiz": 12,
            "T6": true, "T12": true, "sigma2": true,
            "conmutacion": true, "norma": true, "cerrado": true},
    "capa": {"unidades": 6, "total": 12, "multiplicidades": [[[-1,1],4],
                                                            [[0,-1],4],[[1,0],4]]},
    "weyl": {"orden": 6, "Q": true, "trenza": true,
             "casimir": true, "denominador": true},
    "poincare": {"V": 526, "E": 603, "F": 77, "chi": 0,
                 "dual": [77,603,526], "T": [0,0,0], "sigma": [2,0,2]}}}
```

En Lean, `WeylA2DihedroD12PoincareH33.lean` (392 líneas) declara 17 definiciones, 1 abreviatura y
prueba 38 teoremas; 0 `sorry`, 0 `native_decide`, 0 warnings, sin axiomas propios. En el paquete
B2B, `--weyl-a2-dihedro-d12-poincare` añade el bloque anterior sin alterar ninguna salida sin el
flag (`bad=0` en 140 corridas contra `5cad300`); mutar un byte y re-sellar o mutar un número y
re-sellar da RC 1.

**Frontera de confianza (H33).** `D12` actúa sobre la presentación concreta `x⁴ = x² − 1`, no sobre
una clausura integral maximal arbitraria. La capa unitaria se enumera por cotas enteras, no por
teoría general de unidades. Weyl `S3` se comprueba sobre generadores y una caja de pesos, sin
reconstruir toda la teoría de representaciones. El Lefschetz es una instancia concreta en el
`12`-gono y la identidad en los parches, no un teorema general de punto fijo. Nada decide
fabricabilidad ni el valor físico de una representación.

### Contorno del Spectre, universalidad de `W(A2)`/`sl3` y Lefschetz combinatorio (H34)

H34 sube las instancias de H33 a identidades universales sobre `ℤ` y cierra el contorno del
Spectre. La altura `P(m₁,m₂) = m₁m₂(m₁+m₂)` alterna bajo `s₁` y `s₂`, se conserva bajo `s₁s₂` y
`s₂s₁` y vuelve a alternar bajo `s₁s₂s₁`; `Q = m₁²+m₁m₂+m₂²` es invariante bajo los seis elementos
de `W(A2)`. Para todo `(p,q) ∈ ℤ²`,

```
12 · I₂(p,q) = dim(p,q) · C₂(p,q),
120 · A₃(p,q) = 2 · dim(p,q) · (p−q)(p+2q+3)(2p+q+3),
```

con `dim = (p+1)(q+1)(p+q+2)/2`, `C₂ = p²+pq+q²+3p+3q` e `I₂ = dim·C₂/12`. La prueba pasa por
`2 | dim`, `24 | (p+1)(q+1)(p+q+2)·C₂` y `120 | numerador`, cubiertas por clases módulo `2`, `3`,
`5` y `8` en Lean y por residuo completo módulo `2`, `24` y `120` en Python.

En `ℤ[ζ₁₂] = Λ_par ⊕ Λ_impar`, la norma ciclotómica es un cuadrado: `N(a,0,c,0) = Q(a,c)²` y
`N(0,b,0,d) = Q(b,d)²`. Las `14` aristas del contorno del Spectre son unitarias, suman
`(0,0,0,0)`, usan `12` direcciones distintas y el conjunto de direcciones es invariante bajo `D12`.
El Lefschetz general, para listas arbitrarias `(V,E,F)`, da
`Λ = tr_V − tr_E + tr_F = χ(Fix)`; se instancia en el `12`-gono (`T`: `0`, `σ`: `2`), en el
contorno (`T`: `1`, `σ`: `1`) y en los parches (`Λ = χ`).

```json
{"spectre_contorno_weyl_lefschetz": {
    "weyl": {"altura_alterna": true, "Q_invariante": true, "orden": 6},
    "sl3": {"indice": true, "anomalia": true, "div_2": true, "div_24": true,
            "div_120": true, "ventana": [-8, 8]},
    "subredes": {"par": true, "impar": true, "Q_cuadrado": true,
                 "ventana": [-6, 6]},
    "contorno": {"vertices": 14, "aristas": 14, "unitarias": true,
                 "suma": [0,0,0,0], "direcciones": 12, "d12_invariante": true},
    "lefschetz": {"general": true, "gono": {"T": 0, "sigma": 2},
                  "spectre": {"T": 1, "sigma": 1},
                  "parche": {"V": 526, "E": 603, "F": 77, "chi": 0,
                             "lefschetz": 0}}}}
```

En Lean, `SpectreContornoWeylUniversalLefschetzH34.lean` (528 líneas) declara 12 definiciones y
prueba 42 teoremas (27 públicos y 15 auxiliares); 0 `sorry`, 0 `native_decide`, 0 `axiom` propio,
0 warnings. En el paquete B2B, `--spectre-contorno-weyl-lefschetz` añade el bloque anterior sin
alterar ninguna salida sin el flag (`bad=0` en 140 corridas contra `6847443`); mutar un byte sin
re-sellar o mutar un número y re-sellar da RC 1. `LAYOUT_H34_Z12.json` almacena el payload
re-sellado.

**Frontera de confianza (H34).** La universalidad es aritmética sobre `ℤ` y polinomios enteros; no
se formaliza teoría de representaciones ni se clasifican módulos de `sl3`. El contorno de `14`
aristas es un modelo exacto de un contorno de parche Spectre, no la frontera completa del mosaico
infinito ni una prueba de aperiodicidad. El Lefschetz es combinatorio sobre listas de celdas, no el
teorema topológico general. Las subredes son identidades de norma, no una descomposición de
módulos con estructura adicional. Nada decide fabricabilidad ni el valor físico de una
representación.

---

### Inflación exacta del Spectre en `Z[ζ₁₂]` y Euler–Poincaré por rangos (H35)

H35 lleva el contorno de H34 a la inflación jerárquica y elimina la ventana de control del B2B. En
`Z[ζ₁₂]`, con `x⁴ = x² − 1`,

```
s = 2ζ₁₂ − ζ₁₂³ = (0,2,0,−1),   s² = 3,   N(s) = 9,
μ = 2 + s = (2,2,0,−1),         μ² − 4μ + 1 = 0,   μ(2 − s) = 1,   N(μ) = 1.
```

`μ` es la unidad ciclotómica de polinomio mínimo `t² − 4t + 1`. La sucesión `μⁿ = aₙ + bₙ√3` se
genera con `M_μ = [[2,3],[1,2]]` (`M_μⁿ(1,0)`): `(1,0)`, `(2,1)`, `(7,4)`, `(26,15)`, `(97,56)`,
`(362,209)`, `(1351,780)`, `(5042,2911)`. Si `Σvⱼ = 0`, entonces `Σμⁿvⱼ = 0`: el contorno de `14`
aristas del Spectre sigue cerrado en las ocho primeras generaciones, sin salir de `Z[ζ₁₂]`.

**Matriz del Spectre.** `M_Spec = [[3,2],[1,1]]` tiene `tr = 4`, `det = 1` y cumple
`M_Spec² − 4M_Spec + I = 0`. La propuesta inicial lo emparejaba directamente con `(aₙ,bₙ)`; eso es
falso en `n = 1`. Lo certificado es la conjugación entera `M_Spec · P = P · M_μ` con
`P = [[3,5],[1,2]]`, `det P = 1`: `M_Spec` es la matriz de sustitución (Perron `μ`) y `M_μ` la de
multiplicación por `μ` en la base `(1,√3)`.

**Euler–Poincaré.** `β₀ = C₀ − r₁`, `β₁ = (C₁ − r₁) − r₂`, `β₂ = C₂ − r₂` y
`β₀ − β₁ + β₂ = C₀ − C₁ + C₂` en los cinco complejos del corpus:

| complejo | `C₀,C₁,C₂` | `r₁,r₂` | Betti | `χ` |
|---|---|---|---|---:|
| H14 | 526,603,77 | 525,77 | `(1,1,0)` | 0 |
| H15 | 530,606,77 | 529,77 | `(1,0,0)` | 1 |
| limpio | 519,594,76 | 518,76 | `(1,0,0)` | 1 |
| corona | 790,891,101 | 789,101 | `(1,1,0)` | 0 |
| total (unión disjunta) | 2365,2694,331 | 2361,331 | `(4,2,0)` | 2 |

```json
{"inflacion_spectre_z12_euler": {
    "simbolico": {"comparacion": "coeficientes Z[X,Y]", "W": true, "Q": true,
                  "indice": true, "anomalia": true, "division_2": true,
                  "division_24": true, "division_120": true},
    "raiz3": {"coordenadas": [0,2,0,-1], "cuadrado": [3,0,0,0], "norma": 9},
    "mu": {"coordenadas": [2,2,0,-1], "cuadrado": [7,8,0,-4], "conjugado": [2,-2,0,1],
           "norma": 1, "unidad": true, "polinomio_minimo": true},
    "potencias": [[1,0],[2,1],[7,4],[26,15],[97,56],[362,209],[1351,780],[5042,2911]],
    "inflacion": {"generaciones": 8, "aristas": 14, "cierra": true, "norma_uno": true},
    "euler_poincare": {"general": true, "actual": {"C": [526,603,77], "rango": [525,77],
                       "betti": [1,1,0], "chi": 0, "identidad": true},
                       "corpus": {"h14": {...}, "h15": {...}, "limpio": {...},
                                  "corona": {...}, "total": {...}}}}}
```

En Lean, `InflacionSpectreZ12EulerHodgeH35.lean` (430 líneas) declara 24 definiciones/estructuras
y prueba 37 teoremas: 25 sin axioma alguno y 12 con los estándar `[propext, Classical.choice,
Quot.sound]`; 0 `sorry`, 0 `native_decide`, 0 `axiom` propio, 0 warnings. En el B2B,
`--inflacion-spectre-z12-euler` recalcula el bloque con `_inflacion_spectre_z12_euler_layout`: las
identidades de `W(A2)`/`Q` por **coeficientes exactos en `Z[X,Y]`** (sin ventana), la divisibilidad
por residuos completos módulo `2`, `24` y `120`, las ocho generaciones y Euler–Poincaré.
`LAYOUT_H35_Z12.json` guarda el payload re-sellado; sin el flag la salida es byte a byte la de
`73f3101` (`bad = 0`), y las mutaciones dan RC 1.

**Frontera de confianza (H35).** La inflación es exacta para el contorno cerrado de `14` aristas,
no una prueba de aperiodicidad ni de que la sustitución genere el mosaico infinito. `M_Spec` se
identifica por su polinomio característico y su conjugación entera con `M_μ`, no por una teoría de
sustituciones de teselas. Euler–Poincaré es aritmética de rangos de cadenas libres; el «total» es
una unión disjunta (`β₀ = 4`), no una esfera conexa. Nada decide fabricabilidad ni el valor físico
de una representación.

---

### Pell-3, Cartan `C_{A₂}` y Euler–Poincaré en 4 y 5 términos (H36)

H36 une la sucesión de Pell del Spectre con la estructura de `sl3`. En `Z[ζ₁₂]`,

```
u = 1 + ζ₁₂ = (1,1,0,0),   u² = ζ₁₂ · μ,   N(u) = N(ζ₁₂) = 1,
```

de modo que `u` es la raíz algebraica de `μ = 2 + √3` salvo un giro de `30°`. Para `a, b ∈ ℤ`,
`a + b√3 = (a, 2b, 0, −b)` tiene proyección de Eisenstein `U = a² − 3b²`, `W = 0`, luego
`N(a + b√3) = (a² − 3b²)²`; las potencias `μⁿ` dan las soluciones `aₙ² − 3bₙ² = 1`:
`(1,0)`, `(2,1)`, `(7,4)`, `(26,15)`, `(97,56)`, `(362,209)`, `(1351,780)`, `(5042,2911)`.

**Cartan y Killing, cada uno en su base.** `C = [[2,−1],[−1,2]]`, `det C = 3 = (√3)²`, y
`A = adj(C) = 3C⁻¹ = [[2,1],[1,2]]` con `C·A = 3I`. En la base de pesos,
`mᵀ A m = 3 mᵀ C⁻¹ m = 2Q(m)` con `Q = m₁² + m₁m₂ + m₂²`; la forma de Killing es `B = 6C`. La
propuesta previa confundía las bases: `mᵀ C m` no es `2Q`. `C` y `B` son invariantes bajo las
reflexiones `r₁, r₂` de raíces simples (contragredientes de `s₂, s₁` de H33) y la adjunta bajo
`s₁, s₂` de pesos. `M_Spec = [[3,2],[1,1]]` es unimodular: `det(M_Specⁿ) = 1` para todo `n`.

**Euler–Poincaré en 4 y 5 términos.** `β₀ − β₁ + β₂ − β₃ = C₀ − C₁ + C₂ − C₃` y
`β₀ − β₁ + β₂ − β₃ + β₄ = C₀ − C₁ + C₂ − C₃ + C₄`; instancias `(10,14,8,1)`/`(9,5,1)` →
Betti `(1,0,2,0)`, `χ = 3` y `(12,20,15,6,1)`/`(11,8,5,1)` → Betti `(1,1,2,0,0)`, `χ = 2`.

```json
{"pell3_cartan_killing_spectre": {
    "raiz_ciclotomica": {"u": [1,1,0,0], "cuadrado": [1,2,1,0],
                         "zeta12_por_mu": [1,2,1,0], "norma_u": 1, "norma_zeta12": 1},
    "pell3": {"primeras": [[1,0],[2,1],[7,4],[26,15],[97,56],[362,209],[1351,780],[5042,2911]],
              "identidad_simbolica": true, "eisenstein": true, "invariante": true,
              "norma_uno": true},
    "cartan": {"matriz": [[2,-1],[-1,2]], "det": 3, "adjunta": [[2,1],[1,2]],
               "det_adjunta": 3, "c_por_adj": [[3,0],[0,3]],
               "killing": [[12,-6],[-6,12]], "killing_es_seis_cartan": true,
               "cartan_eisenstein": true, "simbolico": true,
               "invariantes": {"r1": true, "r2": true, "s1": true, "s2": true}},
    "unimodular": {"matSpec": [[3,2],[1,1]], "det": 1, "generaciones": 9,
                   "unimodular": true},
    "euler_poincare": {"general": true, "actual": {"C": [526,603,77], "rango": [525,77],
                       "betti": [1,1,0], "chi": 0, "identidad": true},
                       "terminos_4": {"C": [10,14,8,1], "rango": [9,5,1],
                                      "betti": [1,0,2,0], "chi": 3},
                       "terminos_5": {"C": [12,20,15,6,1], "rango": [11,8,5,1],
                                      "betti": [1,1,2,0,0], "chi": 2}}}}
```

En Lean, `Pell3CartanKillingSpectreH36.lean` (437 líneas) declara 24 definiciones y prueba 33
teoremas: 11 sin axioma alguno y 22 con los estándar `[propext, Classical.choice, Quot.sound]`;
0 `sorry`, 0 `native_decide`, 0 `axiom` propio, 0 warnings. En el B2B,
`--pell3-cartan-killing-spectre` recalcula el bloque con `_pell3_cartan_killing_spectre_layout`,
comparando la identidad de Pell-3 y las invariancias por coeficientes exactos (en `ℤ[a,b]` y
`ℤ[X,Y]`, sin ventana). `LAYOUT_H36_Z12.json` guarda el payload re-sellado; sin el flag la salida
es byte a byte la de `9dbf15e`, y las mutaciones dan RC 1.

**Frontera de confianza (H36).** Pell-3 es la sucesión del Spectre, no una clasificación de todas
las soluciones. `det(M_Specⁿ) = 1` es unimodularidad, no conteo de metateselas ni aperiodicidad.
Cartan y Killing son formas cuadráticas enteras en sus bases, no teoría de representaciones de
`sl3`. Euler–Poincaré es aritmética de rangos de cadenas libres; el «actual» es el complejo del
layout. Nada decide fabricabilidad ni el valor físico de una representación.

---

### Entrelazamiento `A2`, factor de área `μ²` y Euler–Poincaré en 6 términos (H37)

H36 certificó dos bases de `A2` por separado; H37 demuestra que son la misma acción de Weyl
cambiada de base. Con `m = C_{A₂}k = (2k₁ − k₂, −k₁ + 2k₂)`,

```
s₁(C k) = C(r₁ k),   s₂(C k) = C(r₂ k),   2 Q_{A₂}(C k) = 3 (kᵀC_{A₂}k).
```

La forma que se transporta es la **adjunta**: `mᵀ adj(C) m = kᵀ C adj(C) C k = 3 kᵀCk` porque
`C·adj(C) = 3I`. Frontera de base explícita: `formaCartan(C k) = 14` para `k = (1,0)`, no `2`;
la identidad `formaCartan(Ck) = kᵀCk` es falsa y no se declara.

**Factor de área y poblaciones.** `μ² = 7 + 4√3 = (7,8,0,−4)` es el cuadrado exacto de
`μ = 2 + √3`, con `(μ²)² − 14μ² + 1 = 0`, `N(μ²) = 1`; `M_Spec² = [[11,8],[4,3]]` (traza `14`,
det `1`, Cayley–Hamilton, conjugada a `P M_μ² P⁻¹`). `M_pop = [[7,1],[6,1]]` es unimodular
(`tr = 8`, `det = 1`, `M_pop² − 8M_pop + I = 0`) y `(Sₙ, Mₙ) = M_popⁿ(1,0)` genera
`(1,0)`, `(7,6)`, `(55,48)`, `(433,378)`, `(3409,2976)`, `(26839,23430)`, `(211303,184464)`.

**Euler–Poincaré en 6 términos.**

```
β₀ − β₁ + β₂ − β₃ + β₄ − β₅ = C₀ − C₁ + C₂ − C₃ + C₄ − C₅,
χ(A ∪ B) + χ(A ∩ B) = χ(A) + χ(B).
```

`(14,26,30,20,6,1)`/`(13,12,10,2,1)` → Betti `(1,1,8,8,3,0)`, `χ = 3`; corpus truncado
`(2365,2694,331,0,0,0)` → `(4,2,0,0,0,0)`, `χ = 2`; `h14 ∪ h15 = corona`, `h14 ∩ h15 = limpio`:
`0 + 1 − 1 = 0`.

En Lean, `EntrelazamientoA2AreaSpectreEuler6H37.lean` (427 líneas) declara 15 definiciones y prueba
36 teoremas: 22 sin axioma alguno y 14 con `[propext, Classical.choice, Quot.sound]`; 0 `sorry`,
0 `native_decide`, 0 `axiom` propio, 0 warnings. En el B2B,
`--entrelazamiento-a2-area-spectre` recalcula el bloque con
`_entrelazamiento_a2_area_spectre_layout` por coeficientes exactos en `ℤ[k₁,k₂]`, sin ventanas.
`LAYOUT_H37_Z12.json` guarda el payload re-sellado; sin el flag la salida es byte a byte la de
`f5ea7aa`, y las mutaciones dan RC 1.

**Frontera de confianza (H37).** `M_pop` modela especies de sustitución, no aperiodicidad ni
clasificación de teselas. El entrelazamiento es identidad de coeficientes en `ℤ[k₁,k₂]`, no teoría
de representaciones de `sl3`. Euler–Poincaré en `6` términos y Mayer–Vietoris son aritmética de
rangos de cadenas libres; el «actual» es el complejo del layout. Nada decide fabricabilidad ni el
valor físico de una representación.

### Métrica hermítica de `Z[ζ₁₂]`, deflación bilateral y cono de cadenas (H38)

H38 une la forma hermítica que produce la norma, la deflación `μ^{-n} = μ̄ⁿ`, la dualidad de la
anomalía cúbica y el cono de una aplicación de cadena.

**Forma hermítica.** `conj(a₀,a₁,a₂,a₃) = (a₀+a₂, a₁, −a₂, −(a₁+a₃))` es involutiva y
automorfismo de anillo, y coincide con `x ↦ x⁻¹ = x − x³` sobre las unidades de norma `1`. Con

```
z · conj z = H(z) + K(z)√3,
H = a₀²+a₁²+a₂²+a₃²+a₀a₂+a₁a₃,   K = a₀a₁+a₁a₂+a₂a₃,
N(z) = H(z)² − 3 K(z)²,
```

`H` es definida positiva por `4H = (2a₀+a₂)² + 3a₂² + (2a₁+a₃)² + 3a₃²` y es invariante bajo el
giro `ζ₁₂`.

**Deflación bilateral.** `u = 1+ζ₁₂ = (1,1,0,0)` da `u·ū = μ = 2+√3 = (2,2,0,−1)` (`H = 2`,
`K = 1`, `N = 1`); `μ̄ = 2−√3 = (2,−2,0,1)` y `μ·μ̄ = 1`. Con `deflacion n = μ̄ⁿ`,
`p_{n+1} = 2pₙ + 3qₙ`, `q_{n+1} = pₙ + 2qₙ` y recurrencias de segundo orden
`p_{n+2} = 4p_{n+1} − pₙ`, `q_{n+2} = 4q_{n+1} − qₙ`; `μⁿ · μ̄ⁿ = 1` y `N(μ̄ⁿ) = 1`. Primeras
deflaciones: `(1,0,0,0)`, `(2,−2,0,1)`, `(7,−8,0,4)`, `(26,−30,0,15)`, `(97,−112,0,56)`,
`(362,−418,0,209)`.

**Dualidad y cono.** `weylDim p q = weylDim q p` y `A3(p,q) + A3(q,p) = 0` para todo `p, q ∈ ℤ`
(`289` pares), esto es `A3(q,p) = −A3(p,q)`. El cono de una aplicación entre complejos de `3`
términos tiene `4` términos `(D₀, D₁+C₀, D₂+C₁, C₂)` y `χ(Cono) = χ(D) − χ(C)`; `h14 → h15`
sube `χ` de `0` a `1` y `limpio → total` de `1` a `2`, con cono `1` en ambos (`15 625`
séxtuplos).

En Lean, `HermiticaZ12DeflacionSpectreConoH38.lean` (430 líneas, 15 786 bytes) declara 7
definiciones y prueba 34 teoremas: 11 sin axioma alguno, 21 con
`[propext, Classical.choice, Quot.sound]` y 2 con `[propext, Quot.sound]`; 0 `sorry`, 0
`native_decide`, 0 `axiom` propio, 0 warnings. En el B2B, `--hermitica-z12-deflacion-spectre-cono`
recalcula el bloque con `_hermitica_z12_deflacion_spectre_cono_layout` por coeficientes exactos en
`ℤ[a₀,a₁,a₂,a₃]`, sin ventanas. `LAYOUT_H38_Z12.json` (13 778 bytes, sha256
`d078d600…a9c007079`) guarda el payload re-sellado; sin el flag la salida es byte a byte la de
`e6406aa` (66 comparaciones, `bad=0`), y las mutaciones dan RC 1.

**Frontera de confianza (H38).** La conjugación es el automorfismo de `Z[ζ₁₂]` descrito, no toda
la teoría de Galois del cuerpo. `H` definida positiva es álgebra exacta sobre `ℤ`, no una métrica
riemanniana completa. `μ̄ⁿ` es la deflación aritmética de la unidad de Pell, no una ley de
crecimiento de teselas. La dualidad de la anomalía es una identidad polinomial en `ℤ[p,q]`, no el
teorema de índices completo de `sl₃`. El cono es la relación de Euler característica de complejos
de cadenas libres, no el teorema para complejos con torsión. Nada decide fabricabilidad, física ni
periodicidad.

### Retículo hermítico `G_H ≅ A₂ ⊕ A₂`, acoplamiento por `√3` y cono diferencial (H39)

H39 cierra la matriz de Gram de la forma hermítica y su isometría a dos copias de `A2`, el
acoplamiento por `√3`, la conjugación de la deflación inversa y el diferencial del cono con la ley
universal de adjunción celular.

**Retículo hermítico.** En la base `(1, x, x², x³)`,

```
G_H = [[2,0,1,0],[0,2,0,1],[1,0,2,0],[0,1,0,2]],   det G_H = 9 = 3²,
G_K = [[0,1,0,0],[1,0,1,0],[0,1,0,1],[0,0,1,0]],   det G_K = 1,
```

con `vᵀG_H v = 2H(v)` y `vᵀG_K v = 2K(v)`. La matriz unimodular
`S = [[1,0,0,0],[0,0,1,0],[0,−1,0,0],[0,0,0,−1]]` (`det S = −1`) cumple
`SᵀG_H S = C_{A2} ⊕ C_{A2}`, `C_{A2} = [[2,−1],[−1,2]]`: el retículo hermítico es **isométrico a
`A₂ ⊕ A₂`** (`det = 9`).

**Acoplamiento por `√3`.** La multiplicación por `√3 = (0,2,0,−1)` es
`M_s = [[0,1,0,−1],[2,0,1,0],[0,1,0,2],[−1,0,1,0]]`, con `M_s² = 3I`, `M_sᵀG_H = 3G_K`,
`M_sᵀG_K = G_H`, `M_sᵀG_H M_s = 3G_H` y `M_sᵀG_H = G_H M_s`: las dos formas son la misma red
escalada por la unidad cuadrática.

**Deflación inversa.** Con `M_Spec = [[3,2],[1,1]]`, `M_μ = [[2,3],[1,2]]` y `P = [[3,5],[1,2]]`,
`M_Spec⁻¹ = [[1,−2],[−1,3]]`, `M_μ̄ = [[2,−3],[−1,2]]` y `M_Spec⁻¹P = P M_μ̄ = [[1,1],[0,1]]`,
identidad dual de `M_Spec P = P M_μ`, con ambas matrices inversas exactas sobre `ℤ`.

**Cono y adjunción.** El diferencial del cono `d₁^Cono(y,x)=d₁y+f₀x`,
`d₂^Cono(z,x)=(d₂z+f₁x,−c₁x)`, `d₃^Cono(w)=(f₂w,−c₂w)` cumple `d₁^Cono∘d₂^Cono=0` y
`d₂^Cono∘d₃^Cono=0` (bajo `d₁d₂=0`, `c₁c₂=0`, `d₁f₁=f₀c₁`, `d₂f₂=f₁c₂`). Pegar `d₀,d₁,d₂` celdas
cambia la característica en `d₀−d₁+d₂`; instancias `h14 → h15` (`Δ=(4,3,0)`, `χ: 0→1`),
`limpio → total` (`Δ=(1846,2100,255)`, `χ: 1→2`) y `corona → total` (`Δ=(1575,1803,230)`,
`χ: 0→2`).

En Lean, `ReticuloHermiticoConoDiferencialH39.lean` (425 líneas, 15 911 bytes) declara 19
definiciones/estructuras y prueba 29 teoremas: 22 sin axioma alguno, 6 con
`[propext, Classical.choice, Quot.sound]` y 1 con `[propext, Quot.sound]`; 0 `sorry`, 0
`native_decide`, 0 `axiom` propio, 0 warnings. En el B2B,
`--reticulo-hermitico-cono-diferencial` recalcula el bloque con
`_reticulo_hermitico_cono_diferencial_layout` por enteros exactos: Gram, determinantes e isometría,
`2 401` puntos de forma cuadrática, acoplamiento, conjugaciones, doble anulación del cono y
`15 625` celdas de adjunción. `LAYOUT_H39_Z12.json` (13 876 bytes, sha256 `9a651115…5784bc4`)
guarda el payload re-sellado; sin el flag la salida es byte a byte la de `5b2e385` (`bad=0`), y
las mutaciones dan RC 1.

**Frontera de confianza (H39).** `G_H ≅ A₂ ⊕ A₂` es una isometría entera explícita, no una
clasificación de formas hermíticas indefinidas. El acoplamiento por `√3` es álgebra exacta sobre
`ℤ`, no teoría de representación de `μ`. `M_Spec⁻¹P = P M_μ̄` es una identidad matricial, no una
teoría completa de la dinámica de Spectre. El cono es la anulación de diferenciales de complejos de
cadenas libres escalares, no el teorema general sobre módulos o torsión. La ley de adjunción es la
aditividad de Euler bajo pegado de celdas, no una construcción topológica de espacios. Nada decide
fabricabilidad, física ni periodicidad.

### Norma maestra, Cassini bilateral y cono de la identidad (H40)

H40 une las cuatro capas de H30–H39 en una sola identidad y una sola maquinaria constructiva:
norma ciclotómica, retículo hermítico `G_H ≅ A₂ ⊕ A₂`, flujo de Pell-3 con inflación/deflación y
cono de una aplicación de cadena.

**Norma maestra.** Con `G_H`, `G_K` las Gram de `2H`, `2K` (`det G_H = 9`, `det G_K = 1`), para
todo `v ∈ ℤ⁴`:

```
4·N(v) = (vᵀG_H v)² − 3·(vᵀG_K v)²,     N = H² − 3K².
```

Como `vᵀG_H v = 2H(v)` y `vᵀG_K v = 2K(v)`, es el colapso ciclotómico de H38 leído en las dos
formas hermitianas de H39: **norma, retículo y Pell son tres coordenadas del mismo objeto**. Sobre
`μⁿ` la identidad vale `4`.

**Cassini bilateral.** Con `μⁿ = aₙ + bₙ√3`,

```
a_{n+2}·a_n − a_{n+1}² = 3,     b_{n+2}·b_n − b_{n+1}² = −1,
```

y `μⁿ·μ⁻ⁿ = 1`, `N(μ⁻ⁿ) = 1`: los dos signos de la unidad de Pell-3.

**Cono de la identidad.** Para `d₁,d₂ : ℤ → ℤ` aditivas con `d₁d₂ = 0`, los diferenciales
`∂₁(y,x)=d₁y+x`, `∂₂(z,x)=(d₂z+x,−d₁x)`, `∂₃(w)=(w,−d₂w)` cumplen `∂₁∂₂=0`, `∂₂∂₃=0`, y en
grados `1`, `2`, `3` el núcleo es exactamente la imagen con preimágenes `(0,y)`, `z` y `w = 0`.
El grado `0` queda como `C₀/im ∂₁` y no se declara acíclico.

En Lean, `UnificacionMaestraH40.lean` (386 líneas, 15 365 bytes) declara 4
definiciones/estructuras y prueba 26 teoremas: 3 sin axioma alguno, 12 con
`[propext, Classical.choice, Quot.sound]` y 11 con `[propext, Quot.sound]`; 0 `sorry`, 0
`native_decide`, 0 `axiom` propio, 0 warnings. En el B2B, `--unificacion-maestra-h40` recalcula el
bloque con `_unificacion_maestra_h40_layout` por enteros exactos: identidad maestra en `625`
puntos, Cassini en `9` términos, unidad bilateral en `9` potencias y cono en `225` ternas.
`LAYOUT_H40_Z12.json` (13 190 bytes, sha256 `278bd9fc…d643a1c`) guarda el payload re-sellado.

**Manifiesto reproducible.** `PUBLICACION_H40.json` (`esquema = "publicacion-h40-v1"`) sella con
`sha256` el hito, los conteos (45 módulos, 527 teoremas, 80 artefactos), el conjunto de axiomas
`[propext, Classical.choice, Quot.sound]`, el payload H40 completo y los hashes de 12 archivos.
`--emitir-publicacion` lo regenera deterministamente y `--auditar-publicacion` lo verifica entero;
sin el flag la salida sigue siendo byte a byte la de `5ff7a53` (`bad=0`), y las mutaciones dan
RC 1.

**Frontera de confianza (H40).** La identidad maestra es álgebra exacta sobre `ℤ`, no una
clasificación de formas hermíticas indefinidas ni teoría de representación de `μ`. Cassini es una
identidad de recurrencia, no curvatura física del Spectre. El cono es la aciclicidad de complejos
de cadenas **libres** escalares sobre `ℤ`, no el teorema general sobre módulos o torsión. El
manifiesto sella bytes y conteos, no semántica externa: certifica que los archivos y sus hashes
coinciden, no que exista una aplicación industrial. Nada decide fabricabilidad, física ni
periodicidad.

### Acción dihedral `D12`, conector exacto del cono y adición de Pell-3 (H41)

H41 cierra el retículo de H39 con su grupo integral de simetrías y generaliza el cono de H40 a una
aplicación de cadena arbitraria, además de completar el flujo de Pell-3 con sus leyes algebraicas.

**Acción integral de `D12`.** Los generadores `M_ζ12` (giro de `30` grados) y `M_conj`
(conjugación `ζ ↦ ζ⁻¹`) cumplen `M_ζ12¹² = 1`, `M_ζ12⁶ = −1`, `M_conj² = 1`,
`M_conj·M_ζ12·M_conj = M_ζ12¹¹`, determinante `+1`, y generan exactamente `24` matrices. Cada una
es isometría simultánea del retículo hermítico:

```
Mᵀ G_H M = G_H,        Mᵀ G_K M = G_K.
```

Es la simetría integral que faltaba entre la norma ciclotómica y las formas de H39.

**Conector exacto del cono.** Para `f : C → D` entre complejos `d₁,d₂ : ℤ → ℤ`,

```
∂₁(y,x) = d₁^D y + f₀ x,
∂₂(z,x₁) = (d₂^D z + f₁ x₁, −d₁^C x₁),
∂₃(x₂) = (f₂ x₂, −d₂^C x₂),
```

con `∂₁∂₂ = 0`, `∂₂∂₃ = 0`, `δd = −d^Cδ`, inclusión `j(y) = (y,0)` que preserva ciclos y
fronteras, y `ker δ = im j` sobre ciclos. El enunciado vale para toda aplicación de cadena, no
sólo para la identidad de H40. Los encajes `h14 → h15` y `limpio → total` lo instancian en el
modelo de rangos (`757` y `1001` comprobaciones; movimientos de conteo de celdas, no inclusiones
geométricas literales).

**Adición y duplicación de Pell-3.** Con `μⁿ = aₙ + bₙ√3`:

```
a_{m+n} = a_m a_n + 3 b_m b_n,      b_{m+n} = a_m b_n + b_m a_n,
a_{2n}   = 2a_n² − 1 = a_n² + 3b_n²,   b_{2n} = 2a_n b_n,
```

para `0 ≤ m,n ≤ 6` (`49 + 7` comprobaciones), junto con `μ^{m+n} = μ^m μ^n` en `Z[ζ₁₂]`. Es la
estructura multiplicativa completa del flujo que H36–H40 sólo usaban por potencias.

En Lean, `DiedralD12ConectorConoAdicionSpectreH41.lean` (543 líneas, 19 814 bytes) declara 16
definiciones/estructuras y prueba 47 teoremas: 16 sin axioma alguno, 4 con `[propext]`, 14 con
`[propext, Quot.sound]` y 13 con `[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0
`native_decide`, 0 `axiom` propio, 0 warnings. En el B2B, `--diedral-d12-conector-spectre`
recalcula el bloque con `_diedral_d12_conector_spectre_layout` por enteros exactos: `24` matrices
y `48` isometrías, `1645` aplicaciones de cadena escalares, los dos casos del corpus y `49 + 7`
comprobaciones de Pell. `LAYOUT_H41_Z12.json` (13 620 bytes, sha256 `3d43c36d…acef63b0a`) guarda
el payload re-sellado.

**Manifiesto reproducible.** `PUBLICACION_H41.json` (`esquema = "publicacion-h41-v1"`) sustituye
a H40 como manifiesto vivo y sella con `sha256` el hito, los conteos (46 módulos, 574 teoremas, 81
artefactos), el conjunto de axiomas `[propext, Classical.choice, Quot.sound]`, el payload H41
completo y los hashes de 12 archivos. `--emitir-publicacion` lo regenera deterministamente y
`--auditar-publicacion` lo verifica entero; sin el flag la salida sigue siendo byte a byte la de
`1c549fc` (`bad=0`), y las mutaciones dan RC 1.

**Frontera de confianza (H41).** `D12` es el grupo integral de isometrías de las Gram dadas, no una
clasificación de grupos de simetría del Spectre físico. El conector es exactitud de complejos de
cadenas **libres** escalares sobre `ℤ`, no el teorema general sobre módulos o torsión, y los
encajes del corpus son movimientos de conteo de celdas, no inclusiones geométricas literales. Las
leyes de Pell son identidades de recurrencia, no física. El manifiesto sella bytes y conteos, no
semántica externa: certifica que los archivos y sus hashes coinciden, no que exista una aplicación
industrial. Nada decide fabricabilidad, física ni periodicidad.

### Centralizador diedral del Spectre, exactitud completa del cono y D'Ocagne Pell-3 (H42)

H42 identifica la matriz que conmuta con `D12`, prueba que la acción orbital cancela y escala la
energía, sube la exactitud del cono a las seis equivalencias completas y cierra Pell-3 con
D'Ocagne y la divisibilidad de escalas.

**El centralizador.** La multiplicación por `μ = 2 + √3` en `Z[ζ₁₂]` es la matriz `4×4`

```
specM = [[2,1,0,−1],[2,2,1,0],[0,1,2,2],[−1,0,1,2]],
```

y cumple `specM·Mᵍ = Mᵍ·specM` para **las 24** simetrías `g ∈ D12` y para todas las potencias
`specMⁿ` (`1 ≤ n ≤ 6`): está en el centralizador integral de `D12` dentro de `M₄(ℤ)`.

**Cancelación orbital y energía.** `∑_{k<12} rotᵏ = 0`, `∑_{k<6} rot^{2k} = 0`, y las energías
hermíticas escalan exactamente por el orden del grupo:

```
∑_{g∈D12} (Mᵍv)ᵀG_H(Mᵍv) = 24·vᵀG_H v,   ∑_{g∈D12} (Mᵍv)ᵀG_K(Mᵍv) = 24·vᵀG_K v.
```

**Exactitud completa del cono.** Para `f : C → D`, el cono satisface las seis equivalencias
`H₀(D),H₀(C),H₁(D),H₁(C),H₂(D),H₂(C)` en términos de `d₁,d₂,c₁,c₂,f₀,f₁,f₂`, y de ellas el
corolario `cuasi_isomorfismo`: si el cono es acíclico, `f_*` es isomorfismo en grados `0,1,2`.

**D'Ocagne y divisibilidad.** Con `μⁿ = aₙ + bₙ√3`:

```
b_{m+1}b_n − b_m b_{n+1} = b_{n−m}   (0 ≤ m ≤ n ≤ 12),
b_m | b_{k·m}                         (1 ≤ m,k ≤ 8),
```

la primera derivada de la adición de H41 y la segunda por inducción en `k`.

En Lean, `CentralizadorSpectreSucesionConoPellH42.lean` (664 líneas, 26 594 bytes) prueba 40
teoremas: 6 sin axioma alguno, 1 con `[propext]`, 12 con `[propext, Quot.sound]` y 21 con
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `native_decide`, 0 `axiom` propio, 0
warnings. En el B2B, `--centralizador-spectre-sucesion-cono` recalcula el bloque con
`_centralizador_spectre_sucesion_cono_layout` por enteros exactos: `175` comprobaciones de
centralización, `17` de anulación orbital y energía (`×24`), `1645` aplicaciones de cadena
escalares con `80 605` comprobaciones de exactitud, `91` de D'Ocagne y `64` de divisibilidad. En
`homologia_z12.py`, `centralizador_spectre_sucesion_cono_pell()` repite las mismas cuentas dentro
de `--self-test`. `LAYOUT_H42_Z12.json` (13 551 bytes, sha256 `f275a8e9…025b5b6d`) guarda el payload
re-sellado.

**Manifiesto reproducible.** `PUBLICACION_H42.json` (`esquema = "publicacion-h42-v1"`) sustituye a
H41 como manifiesto vivo y sella con `sha256` el hito, los conteos (47 módulos, 614 teoremas,
artefactos), el conjunto de axiomas `[propext, Classical.choice, Quot.sound]`, el payload H42
completo y los hashes de 12 archivos. `--emitir-publicacion` lo regenera deterministamente y
`--auditar-publicacion` lo verifica entero; sin el flag la salida sigue siendo byte a byte la de
`db0bf37` (`bad=0`), y las mutaciones dan RC 1.

**Frontera de confianza (H42).** `specM` está en el centralizador de `D12` como grupo de isometrías
integrales de las Gram dadas, no como clasificación de simetrías del Spectre físico; la cancelación
orbital es álgebra sobre `ℤ`, no un enunciado espectral. La exactitud completa es de complejos de
cadenas **libres** escalares sobre `ℤ`, no el teorema general sobre módulos o torsión. D'Ocagne y
la divisibilidad son identidades de recurrencia, no física ni aritmética de primos más allá de la
enunciada. El manifiesto sella bytes y conteos, no semántica externa: certifica que los archivos y
sus hashes coinciden, no que exista una aplicación industrial. Nada decide fabricabilidad, física
ni periodicidad.

---

## G. `H43`: Cayley–Hamilton del Spectre, naturalidad del cono y Pell-3

H43 cierra el álgebra de `specM`, la matriz `4×4` que H42 puso en el centralizador de `D12`.
Primero prueba `specM² = 4specM − I`; después, calculando `det(tI − specM)`, obtiene el
polinomio característico

```
χ(t) = t⁴ − 8t³ + 18t² − 8t + 1 = (t² − 4t + 1)²,     χ(specM) = 0,
tr(specMⁿ) = 4aₙ,    det(specMⁿ) = 1,    specMᵀ G_H specM = 7G_H + 12G_K.
```

La traza sale de la forma `specMⁿ = aₙI − bₙspecM` y el determinante de
`det(uI+vS) = (u²+4uv+v²)²`, cerrando con `aₙ²−3bₙ²=1`. Es álgebra exacta sobre `ℤ`, no un
enunciado espectral.

**Naturalidad.** El automorfismo `Φ(α,β)(x,y) = (αx, βy)`, con `α,β ∈ {−1,+1}`, respeta los
diferenciales, las inclusiones y los conectores del cono de H41, y es morfismo de cadenas en la
diagonal `Φ(s,s)`. Con signos independientes el cono no es de cadenas: el enunciado restringe la
diagonal en vez de ocultar la asimetría.

**Pell-3 y una identidad falsa.** La ecuación `aₙ²−3bₙ²=1` se instancia en índice par e impar:

```
a_{2n} = aₙ² + 3bₙ²,      b_{2n} = 2aₙbₙ,
a_{2n+1} = a_{n+1}aₙ + 3b_{n+1}bₙ,      b_{2n+1} = b_{n+1}² − bₙ².
```

La identidad difundida `b_{2n+1} = bₙ² + b_{n+1}²` es falsa: `b₃ = 15`, pero `b₁²+b₂² = 1+16 = 17`.
`identidad_ingenua_falsa` la refuta formalmente; la ley correcta es la diferencia de cuadrados.

En Lean, `CayleyHamiltonSpectreNaturalidadConoPellH43.lean` (347 líneas, 13 380 bytes) prueba 28
teoremas: 5 sin axioma alguno, 2 con `[propext]`, 4 con `[propext, Quot.sound]` y 17 con
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings. En el B2B, `--cayley-hamilton-spectre-naturalidad` recalcula el bloque
con `_cayley_hamilton_spectre_naturalidad_layout` por enteros exactos: `96` comprobaciones de
Cayley–Hamilton y del polinomio, `4` signos, `1 645` cadenas y `98 940` comprobaciones de
naturalidad, `78` de Pell-3 y `13` de la refutación (contraejemplo `[1, 15, 17]`). En
`homologia_z12.py`, `cayley_hamilton_spectre_naturalidad_cono_pell()` repite las cuentas dentro de
`--self-test`. `LAYOUT_H43_Z12.json` (13 381 bytes, sha256 `57ed50e8…1297c8a6`) guarda el payload
re-sellado.

**Manifiesto reproducible.** `PUBLICACION_H43.json` (`esquema = "publicacion-h43-v1"`) sustituye a
H42 como manifiesto vivo y sella con `sha256` el hito, los conteos (48 módulos, 642 teoremas, 83
artefactos), el conjunto de axiomas `[propext, Classical.choice, Quot.sound]`, el payload H43
completo y los hashes de 12 archivos. `--emitir-publicacion` lo regenera deterministamente y
`--auditar-publicacion` lo verifica entero; sin el flag la salida sigue siendo byte a byte la de
`d642acdd` (`bad=0`), y las mutaciones dan RC 1.

**Frontera de confianza (H43).** Traza y determinante son álgebra sobre `ℤ`, no espectro físico. La
naturalidad es de los complejos de cadenas libres escalares sobre `ℤ` que H41 definió, no del cono
general de una categoría derivada ni de módulos con torsión. La refutación de `bₙ²+b_{n+1}²` es
aritmética de Pell-3, no un juicio sobre la fuente que la publicó. El manifiesto sella bytes y
conteos, no semántica externa ni fabricabilidad.

---

## H. `H44`: deflación entera, escalado cuadrático, homotopía de conos y Bézout de Pell-3

H44 convierte el álgebra de `specM` de H43 en tres herramientas usables y corrige una identidad mal
citada. Es el hito donde la matriz del Spectre deja de ser un objeto que se calcula y pasa a ser un
objeto que se **invierte**, se **escala** y se **transporta** entre conos.

**Deflación entera.** `D = 4I − specM` es la inversa exacta de `specM` sobre `ℤ`:

```
D·specM = specM·D = I,     det(D) = 1,
Dᵀ G_H D = 7G_H − 12G_K,     Dᵀ G_K D = −4G_H + 7G_K,
D·specMⁿ = specMⁿ·D  para todo n.
```

El signo negativo de `G_K` es el correcto; el pre-check de H43 lo tenía invertido. `D` conmuta
además con las 24 simetrías `M ∈ d12M` de H42. Es aritmética exacta: no dice nada sobre condicionamiento
numérico ni sobre un operador físico.

**Escalado cuadrático.** La norma espectral se estira según la subsucesión par de Pell-3:

```
(specMⁿ)ᵀ G_H specMⁿ = a_{2n}G_H + 3b_{2n}G_K,
(specMⁿ)ᵀ G_K specMⁿ = b_{2n}G_H + a_{2n}G_K,
```

probado por inducción con `gramM4_mul` y el paso doble par `parMu(2n+2) = (7a+12b, 4a+7b)`.

**Homotopía y conos.** Una homotopía `h` entre `f` y `g` da, en homología, frontera en grado 0,
frontera sobre ciclos en grado 1 y cero sobre ciclos en grado 2. El isomorfismo
`Ψ_h(y,x) = (y − h₀x, x)` (y su versión de grado 2) intercambia `Cone(g)` y `Cone(f)` con inversa
bilateral explícita. Es homotopía de complejos libres escalares sobre `ℤ`, no de una categoría
derivada.

**Bézout con el signo correcto.** La identidad que circulaba, `a_{n+1}bₙ − aₙb_{n+1} = 1`, es
falsa: el determinante de `[[2,3],[1,2]]ⁿ` es `+1` en la orientación `aₙb_{n+1} − a_{n+1}bₙ`. Se
prueban las dos variantes (`1` y `−1`), la duplicación `a_{2n} = 2aₙ²−1 = 6bₙ²+1`,
`b_{2n} = 2aₙbₙ` y la dualidad de paridad.

En Lean, `DeflacionSpectreHomotopiaConoBezoutPellH44.lean` (477 líneas, 18 717 bytes) prueba 24
teoremas: 6 sin axioma alguno, 3 con `[propext, Quot.sound]` y 15 con
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings. En el B2B, `--deflacion-spectre-homotopia-cono` recalcula el bloque por
enteros exactos: `13` conmutaciones de la deflación, `20` comprobaciones de escalado hasta `n=9`,
`1 645` cadenas y `292 995` comprobaciones de homotopía, `26` de Bézout, `39` de identidades pares
y `13` de dualidad. En `homologia_z12.py`,
`deflacion_spectre_homotopia_cono_bezout_pell()` repite las cuentas en `--self-test`.
`LAYOUT_H44_Z12.json` (13 397 bytes, sha256 `29b86c4a…526800ee`) guarda el payload re-sellado.

**Manifiesto reproducible.** `PUBLICACION_H44.json` (`esquema = "publicacion-h44-v1"`) sustituye a
H43 como manifiesto vivo y sella con `sha256` el hito, los conteos (49 módulos, 666 teoremas, 84
artefactos), el conjunto de axiomas `[propext, Classical.choice, Quot.sound]`, el payload H44
completo y los hashes de 12 archivos. `--emitir-publicacion` lo regenera deterministamente y
`--auditar-publicacion` lo verifica entero; sin el flag la salida sigue siendo byte a byte la de
`f5a396e` (`bad=0`, 124 comparaciones), y las 6 mutaciones dan RC 1.

**Frontera de confianza (H44).** La inversa `4I − specM` y el escalado `a_{2n}` son álgebra sobre
`ℤ`, no estabilidad numérica ni espectro físico. La homotopía es de complejos libres escalares sobre
`ℤ`, no del cono general de una categoría derivada ni de módulos con torsión. La corrección de
Bézout es aritmética de Pell-3, no un juicio sobre la fuente que publicó la versión invertida. El
manifiesto sella bytes y conteos, no semántica externa ni fabricabilidad.

## I. `H45`: reducción lineal, invariancia de norma, lema de los cinco en conos y Cassini de Pell-3

H45 lleva la relación `specM² = 4specM − I` hasta sus últimas consecuencias y convierte los conos de
H41 en una categoría con un lema de los cinco comprobable.

**Reducción lineal.** `a_{n+1} − 2b_{n+1} = −b_n` permite escribir toda potencia con dos coeficientes
consecutivos:

```
specM^(n+1) = b_{n+1}·specM − b_n·I,
potenciaM4 specM (n+1) = combinacionM4 (−(parMu n).2) ((parMu (n+1)).2).
```

**Invariancia de norma.** `actM4_potencia_specM` identifica `specM^n` con la multiplicación por
`μ^n` en `Z[ζ₁₂]`, luego `N(specM^n·v) = N(v)`. La forma bicuadrática `Q_H² − 3Q_K²` es `4N`, así
que también se conserva bajo toda potencia.

**Categoría de conos.** `idCono` y `compCono` cumplen las identidades y la asociatividad
(`funtorialidad_cono_id_izq/_der/_asoc`). `IsomorfismoCono` empaqueta las inversas `psi0…psi3` y la
preservación del cero; con él, `lema_cinco_cono_aciclico` transporta la aciclicidad,
`aciclicidad_conos_homotopicos` la convierte en equivalencia para aplicaciones homotópicas y
`lema_cinco_cono_cuasi_isomorfismo` hereda el cuasi-isomorfismo de H42. Es el lema de los cinco con
inversas explícitas, no un teorema general de categorías abelianas.

**Cassini y suma de índices.** `a_{n+2}a_n − a_{n+1}² = 3` y `b_{n+2}b_n − b_{n+1}² = −1`; la
adición de Pell-3 da `b_{m+n+1} = b_{m+1}b_{n+1} − b_m b_n` y
`a_{m+n+1} = a_{m+1}a_n + 3b_{m+1}b_n`, con la versión simétrica `b_{m+n} = a_m b_n + b_m a_n`.

En Lean, `InvarianciaNormaSpectreCincoConoCassiniPellH45.lean` (554 líneas, 21 449 bytes) prueba 26
teoremas: 11 sin axioma alguno, 1 con `[propext]`, 3 con `[propext, Quot.sound]` y 11 con
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings. En el B2B, `--invariancia-norma-spectre-cinco` recalcula el bloque por
enteros exactos: `26` comprobaciones de reducción lineal, `2 916` de norma sobre `81` vectores hasta
`n=8`, `52 488` de funtorialidad, `219` cadenas y `53 217` del isomorfismo de conos, `26` de Cassini
y `192` de suma de índices. En `homologia_z12.py`,
`invariancia_norma_spectre_cinco_cono_cassini_pell()` repite las cuentas en `--self-test`.
`LAYOUT_H45_Z12.json` (13 399 bytes, sha256 `21b1aee0…08b50f5e`) guarda el payload re-sellado.

**Manifiesto reproducible.** `PUBLICACION_H45.json` (`esquema = "publicacion-h45-v1"`) sustituye a
H44 como manifiesto vivo y sella con `sha256` el hito, los conteos (50 módulos, 692 teoremas, 85
artefactos), el conjunto de axiomas `[propext, Classical.choice, Quot.sound]`, el payload H45
completo y los hashes de 12 archivos. `--emitir-publicacion` lo regenera deterministamente y
`--auditar-publicacion` lo verifica entero; sin el flag la salida es byte a byte la de `193f12b`
(`bad=0`, 125 comparaciones), y las mutaciones dan RC 1.

**Frontera de confianza (H45).** La reducción lineal y la invariancia de norma son álgebra sobre
`ℤ`, no estabilidad numérica ni espectro físico. La categoría de conos es la de los complejos libres
escalares sobre `ℤ` de H41, no una categoría derivada general ni módulos con torsión. El lema de los
cinco se prueba con inversas explícitas. Cassini y la suma de índices son aritmética de Pell-3. El
manifiesto sella bytes y conteos, no semántica externa ni fabricabilidad.

## J. `H46`: ecuación cuadrática universal de `M_Spec^n`, polinomio característico, polarización, rotación de Puppe y álgebra de Pell-3

H46 cierra la descripción algebraica de `specM^n`: la ecuación cuadrática universal
`X² − 2a_nX + I = 0`, el polinomio característico `(t² − 2a_nt + 1)²` con su traza doble, la
polarización del par de Gram `(G_H, G_K)`, la rotación de Puppe `Cono(j) ≃ C[1]` y el álgebra
completa de Pell-3 con multiplicación, diferencia y triple escala.

**Ecuación cuadrática universal.** Toda potencia `X = specM^n` satisface `X² − 2a_nX + I = 0`, y se
reduce a la combinación entera `X = (a_n − 2b_n)·I + b_n·specM` de H43; el álgebra de esa
combinación se prueba con `combinacionM4_suma`, `_escala`, `_uno`, `_cero` y `_mul`.

**Polinomio y traza.** `(t² − 2a_nt + 1)²` se desarrolla como
`t⁴ − 4a_nt³ + (4a_n² + 2)t² − 4a_nt + 1` y la traza de la potencia doble vale
`tr(specM^{2n}) = 8a_n² − 4 = 4a_{2n}`.

**Polarización.** El par de formas se transforma por la unidad `μ^{2n} = a_{2n} + b_{2n}√3`:

```
Q_H(specM^n v) = a_{2n}Q_H(v) + 3b_{2n}Q_K(v),
Q_K(specM^n v) = b_{2n}Q_H(v) + a_{2n}Q_K(v),
```

para todo `n` y todo `v ∈ ℤ⁴`.

**Rotación de Puppe.** Para `j : D → Cono(f)`, `Cono(j)` se construye en grados `0..4` con
`cjD1…cjD4` (grado `4` con dominio `PEmpty`). La proyección `π : Cono(j) → C[1]` es un morfismo de
complejos (`π₁∘d₂ = −d₁^C∘π₂`, `π₂∘d₃ = −d₂^C∘π₃`), `H₀ = 0` y los liftings e inversos explícitos
en grados `1, 2, 3` dan `Cono(j) ≃ C[1]`. Es el Puppe de complejos libres escalares sobre `ℤ` de
grados `0..3`, con modelo explícito, no un teorema de categorías derivadas.

**Pell-3 completo.** `a_{m+n} = a_ma_n + 3b_mb_n`, `b_{m+n} = a_mb_n + b_ma_n`; para `m ≤ n` la
diferencia análoga; y la triple escala `a_{3n} = 4a_n³ − 3a_n`, `b_{3n} = 12b_n³ + 3b_n`, con
`(a₃,b₃) = (26,15)` y `(a₆,b₆) = (1351,780)`.

En Lean, `MinimoPotenciaSpectrePuppeConoPellH46.lean` (581 líneas, 22 937 bytes) prueba 28 teoremas:
4 sin axioma alguno, 0 con `[propext]`, 3 con `[propext, Quot.sound]` y 21 con
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings. En el B2B, `--minimo-potencia-spectre-puppe` recalcula el bloque por
enteros exactos: `39` comprobaciones de la ecuación cuadrática hasta `n=12`, `117` del polinomio y
la traza, `1 458` de polarización sobre `81` vectores hasta `n=8`, `219` cadenas y `27 717` de la
rotación de Puppe, `200` de multiplicación, `110` de diferencia y `20` de triple escala. En
`homologia_z12.py`, `minimo_potencia_spectre_puppe_cono_pell()` repite las cuentas en `--self-test`.
`LAYOUT_H46_Z12.json` (13 329 bytes, sha256 `4417755f…501630bf`) guarda el payload re-sellado.

**Manifiesto reproducible.** `PUBLICACION_H46.json` (`esquema = "publicacion-h46-v1"`) sustituye a
H45 como manifiesto vivo y sella con `sha256` el hito, los conteos (51 módulos, 720 teoremas, 86
artefactos), el conjunto de axiomas `[propext, Classical.choice, Quot.sound]`, el payload H46
completo y los hashes de 12 archivos. `--emitir-publicacion` lo regenera deterministamente y
`--auditar-publicacion` lo verifica entero; sin el flag la salida es byte a byte la de `a39d251`
(`bad=0`, 137 comparaciones), y las mutaciones dan RC 1.

**Frontera de confianza (H46).** La ecuación cuadrática, el polinomio característico y la
polarización son álgebra exacta sobre `ℤ`, no estabilidad numérica ni espectro físico. La rotación
de Puppe se prueba para complejos libres escalares sobre `ℤ` de grados `0..3` con el modelo
explícito `cjD1…cjD4`, no en una categoría derivada general ni con módulos con torsión. La
multiplicación, diferencia y triple escala son aritmética de Pell-3. El manifiesto sella bytes y
conteos, no semántica externa ni fabricabilidad.

---

## K. `H47`: generador hiperbólico `J = M_Spec − 2I`, potencias bilaterales, exactitud del cono y Catalan de Pell-3

H47 introduce el generador hiperbólico `J = M_Spec − 2I` y explota la estructura del anillo `ℤ[J]`:
`J² = 3I`, `tr J = 0`, `det J = 9`, `J` conmuta con `M_Spec` y actúa sobre el par de Gram por
`JᵀG_HJ = 3G_H`, `JᵀG_KJ = 3G_K`, `JᵀG_H + G_HJ = 6G_K`, `JᵀG_K + G_KJ = 2G_H`. Con
`combinacionJ u v = uI + vJ`, `M^n = a_nI + b_nJ`, `M^{−n} = a_nI − b_nJ`, `M^n + M^{−n} = 2a_nI` y
`M^n − M^{−n} = 2b_nJ`.

**Exactitud y aciclicidad.** `sucesion_exacta_larga_cono` enumera las seis equivalencias en
`H₀,H₁,H₂`; `ConoCuasi` las empaqueta; `aciclico_implica_cuasi` y el recíproco constructivo
`cuasi_implica_aciclico` culminan en `cuasi_isomorfismo_ssi_cono_aciclico`:
`Cono(f) acíclico ↔ f induce isomorfismos en H₀,H₁,H₂`.

**Catalan y divisibilidad.** `catalan_a_pell3 : a_{n−k}a_{n+k} − a_n² = 3b_k²` y
`catalan_b_pell3 : b_n² − b_{n−k}b_{n+k} = b_k²` para `k ≤ n`. `b_m | b_{km}`;
`a_k | a_{2k}+1 = 2a_k²` (luego `a_k ∤ a_{2k}`); `paso_divisibilidad_a_pell3` y
`divisibilidad_a_impar_pell3` dan `a_k | a_{(2q+1)k}`.

En Lean, `GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.lean` (548 líneas, 21 440 bytes)
prueba 35 teoremas: 14 sin axioma, 2 con `[propext]`, 2 con `[propext, Quot.sound]` y 17 con
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings. En el B2B, `--generador-hiperbolico-spectre-exacta` recalcula el bloque:
`10` comprobaciones del generador, `90` de potencias bilaterales hasta `n=14`, `1 645` cadenas y
`1 233 750` de exactitud, `182` de Catalan hasta `n=12` y `130` de divisibilidad. En
`homologia_z12.py`, `generador_hiperbolico_spectre_exacta_cono_catalan_pell()` repite las cuentas en
`--self-test`. `LAYOUT_H47_Z12.json` (13 498 bytes, sha256 `a7fc70eb…00572d`) guarda el payload
re-sellado.

**Manifiesto reproducible.** `PUBLICACION_H47.json` (`esquema = "publicacion-h47-v1"`) sustituye a
H46 como manifiesto vivo y sella con `sha256` el hito, los conteos (52 módulos, 755 teoremas, 87
artefactos), el conjunto de axiomas `[propext, Classical.choice, Quot.sound]`, el payload H47
completo y los hashes de 12 archivos. `--emitir-publicacion` lo regenera deterministamente y
`--auditar-publicacion` lo verifica entero; sin el flag la salida es byte a byte la de `d36fb0b`
(`bad=0`, 69 comparaciones), y las mutaciones dan RC 1.

**Frontera de confianza (H47).** `J = M_Spec − 2I` y `ℤ[J]` son álgebra exacta sobre `ℤ`, no un
generador físico ni estabilidad numérica. La equivalencia «cono acíclico ⇔ cuasi-isomorfismo» se
prueba para aplicaciones de cadena escalares libres sobre `ℤ` de grados `0..3` con el modelo
explícito de H42, no en una categoría derivada general ni con módulos con torsión. Catalan y
divisibilidad son aritmética de Pell-3. El manifiesto sella bytes y conteos, no semántica externa ni
fabricabilidad.

## L. `H48`: simetría generacional `M_Spec^{±n}`, escisión del cono y congruencias de Pell-3

H48 explota la simetría bilateral `M_Spec^{±n}` de H47. Para `uI + vJ` las formas de Gram son
`Q_H(u,v) = (u²+3v²)G_H + 6uvG_K` y `Q_K(u,v) = 2uvG_H + (u²+3v²)G_K`; con `a_{2n} = a_n² + 3b_n²` y
`b_{2n} = 2a_nb_n`, las potencias positivas y negativas se reparten como
`Q_H^{(±n)} = a_{2n}G_H ± 3b_{2n}G_K` y `Q_K^{(±n)} = ±b_{2n}G_H + a_{2n}G_K`. Las sumas dan
`2a_{2n}Q_H`, `2a_{2n}Q_K` y las diferencias `6b_{2n}G_K`, `2b_{2n}G_H`.

**Generación.** Los índices pares obedecen `a_{2(n+2)} = 14a_{2(n+1)} − a_{2n}` (idem `b`) y
`M^{2(n+2)} = 14M^{2(n+1)} − M^{2n}`; el polinomio característico es
`det(tI − J) = (t²−3)² = t⁴ − 6t² + 9`.

**Escisión del cono.** La retracción `p ↦ p.1` y la sección `y ↦ (y,0) = inclusion1 y` son inversas
mutuas (`retraccion_seccion_uno/dos`), descomponen cada grado
(`escision_componentes_uno/dos`) y son compatibles con los diferenciales
(`seccion_diferencial_uno/dos`); `escision_cono` lo empaqueta todo, incluidos los conectores.
`phi_proyeccion` y `naturalidad_escision` transportan retracción, sección y conector por
`Φ(α,β)` con escalados `signo α` y `signo β`.

**Puentes y congruencias.** `a_{n+1} − a_n = b_{n+1} + b_n`, `a_{n+1} + a_n = 3(b_{n+1} − b_n)`,
`a_{2n+1} = 2a_na_{n+1} − 2`, `b_{2n+1} = 2a_{n+1}b_n + 1 = 2a_nb_{n+1} − 1`,
`a_na_{n+1} − 3b_nb_{n+1} = 2` y `a_nb_{n+1} − a_{n+1}b_n = 1`. La paridad es exacta
(`a_{2n}` impar, `a_{2n+1}` par, `b_{2n}` par, `b_{2n+1}` impar) y módulo `3`:
`3 ∤ a_n` y `3 | b_n ⟺ 3 | n`.

En Lean, `SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.lean` (660 líneas, 26 448 bytes)
prueba 43 teoremas: 4 sin axioma, 2 con `[propext]`, 9 con `[propext, Quot.sound]` y 28 con
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings. En el B2B, `--simetria-generacional-spectre-escision` recalcula el
bloque: `88` comprobaciones bilaterales hasta `n=10`, `59` del característico/recurrencia, `1 645`
cadenas y `66 040` de escisión, `217` de puentes hasta `n=30` y `248` de congruencias. En
`homologia_z12.py`, `simetria_generacional_spectre_escision_cono_congruencia_pell()` repite las
cuentas en `--self-test`. `LAYOUT_H48_Z12.json` (13 585 bytes, sha256 `a6e4bb41…4c63521b`) guarda
el payload re-sellado.

**Manifiesto reproducible.** `PUBLICACION_H48.json` (`esquema = "publicacion-h48-v1"`) sustituye a
H47 como manifiesto vivo y sella con `sha256` el hito, los conteos (53 módulos, 798 teoremas, 88
artefactos), el conjunto de axiomas `[propext, Classical.choice, Quot.sound]`, el payload H48
completo y los hashes de 12 archivos. `--emitir-publicacion` lo regenera deterministamente y
`--auditar-publicacion` lo verifica entero; sin el flag la salida es byte a byte la de `e0ea0a8`
(`bad=0`, 88 comparaciones), y las mutaciones dan RC 1.

**Frontera de confianza (H48).** La polarización bilateral y la recurrencia `14` son álgebra exacta
sobre `ℤ`, no dinámica física ni estabilidad numérica. La escisión del cono se prueba para
aplicaciones de cadena escalares libres sobre `ℤ` de grados `0..3` con el modelo explícito de H42,
no en una categoría derivada general ni con módulos con torsión. Las congruencias son aritmética de
Pell-3. El manifiesto sella bytes y conteos, no semántica externa ni fabricabilidad.

---

## M. `H49`: unidades de `ℤ[√3]`, descenso de Pell-3, Markov–Vieta y cono de la identidad

H49 abandona por un momento la simetría generacional de H48 y cierra la estructura multiplicativa
del anillo `ℤ[√3]`. El producto de pares `(a,b)(c,d) = (ac+3bd, ad+bc)` y la norma
`N(a,b) = a² − 3b²` son conmutativos, asociativos, con neutro `(1,0)`, y `N(pq) = N(p)N(q)`. La
unidad `μ = (2,1)` tiene norma uno e inversa `(2,−1)`, y `μ^n = (a_n,b_n) = parMu n`; la ley de
adición de H41 se relee como `parMu m · parMu n = parMu (m+n)`.

**Descenso y clasificación.** El descenso `(x,y) ↦ (2x−3y, 2y−x) = (x,y)·μ⁻¹` conserva
`x²−3y² = 1`; con `x > 0`, `y ≥ 1` mantiene `2x−3y > 0`, `2y−x ≥ 0` y decrece `2x−3y < x`. Por
inducción fuerte en `x`, toda solución con `x > 0`, `y ≥ 0` es `parMu n` para algún `n`: el caso
`y = 0` fuerza `x = 1`. La clasificación no incluye `y < 0`; esas unidades no se enumeran.

**Markov y Vieta.** Las parejas consecutivas cumplen
`a_n² + a_{n+1}² − 4a_na_{n+1} = −3` y `b_n² + b_{n+1}² − 4b_nb_{n+1} = 1` (no la ecuación
`x²+y²−4xy+1=0`, que no se satisface), y las relaciones de Vieta
`a_n + a_{n+2} = 4a_{n+1}`, `a_na_{n+2} = a_{n+1}² + 3`, `b_n + b_{n+2} = 4b_{n+1}`,
`b_nb_{n+2} = b_{n+1}² − 1`.

**Coprimalidad y divisibilidad.** `gcd(a_n,b_n) = 1` porque todo divisor común divide a
`a_n² − 3b_n² = 1`. La divisibilidad fuerte `gcd(b_m,b_n) = b_{gcd(m,n)}` se certifica por `decide`
sobre `0 ≤ m,n < 13` (169 pares); no se extrapola fuera de ese rango.

**Cono de la identidad.** Sobre el complejo trivial (`d₁ = d₂ = 0`), el cono de la identidad tiene
`conoD1 p = p.2`, `conoD2 p = (p.2,0)` y `conoD3 x = (x,0)`; las cuatro condiciones de
`ConoAciclico` se prueban y, por la equivalencia de H42, el cono es un cuasi-isomorfismo. Ese es el
eslabón base de la torre de conos.

En Lean, `UnidadesPell3TorreConosMarkovH49.lean` (482 líneas, 17 160 bytes) prueba 43 teoremas: 7
sin axioma, 10 con `[propext]`, 3 con `[propext, Quot.sound]` y 23 con
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings. En el B2B, `--unidades-pell3-torre-conos-markov` recalcula el bloque:
`906` comprobaciones de álgebra hasta `n=20` (462 productos, 444 normas), `42` de descenso (`x`
hasta `130`, 5 soluciones), `62` de Markov y `124` de Vieta hasta `n=30`, `41` de coprimalidad hasta
`n=40`, `169` de divisibilidad en rango `13` y `189` del cono de la identidad. En `homologia_z12.py`,
`unidades_pell3_torre_conos_markov()` repite las cuentas en `--self-test`.
`LAYOUT_H49_Z12.json` (13 364 bytes, sha256 `d2d80483…5f496f57`) guarda el payload re-sellado.

**Manifiesto reproducible.** `PUBLICACION_H49.json` (`esquema = "publicacion-h49-v1"`) sustituye a
H48 como manifiesto vivo y sella con `sha256` el hito, los conteos (54 módulos, 841 teoremas, 89
artefactos), el conjunto de axiomas `[propext, Classical.choice, Quot.sound]`, el payload H49
completo y los hashes de 12 archivos. `--emitir-publicacion` lo regenera deterministamente y
`--auditar-publicacion` lo verifica entero; sin el flag la salida es byte a byte la de `36b1eda`
(`bad=0`, 91 comparaciones: 23 layouts por defecto y 34 flags históricos), y las mutaciones dan RC 1.

**Frontera de confianza (H49).** El álgebra de pares es aritmética exacta sobre `ℤ`, no análisis
real ni dinámica física. La clasificación cubre `x > 0`, `y ≥ 0` y no enumera las unidades con
`y < 0`. La divisibilidad fuerte se limita al rango certificado `0 ≤ m,n < 13`. El cono de la
identidad se prueba sobre el complejo trivial explícito, no en una categoría derivada general. El
manifiesto sella bytes y conteos, no semántica externa ni fabricabilidad.

---

## N. `H50`: cierre del ciclo H41–H50 — Pell-3 negativa, clasificación firmada, divisibilidad universal y cono general

H49 dejó tres límites explícitos. H50 los levanta y cierra el ciclo H41–H50.

**Pell-3 negativa.** `x² − 3y² = −1` obligaría a `x² ≡ 2 (mod 3)`, pero los cuadrados módulo `3`
son `{0,1}`. `no_solucion_pell3_negativa` prueba que no existe ninguna solución entera, positiva o
negativa.

**Clasificación total.** Toda solución de `x² − 3y² = 1` es `(±a_n, ±b_n)` para un único `n`, con
los signos de las dos coordenadas independientes. `clasificacion_unidades_pell3` reutiliza el
descenso de H49 sobre `(|x|, |y|)` y no mezcla generaciones.

**Simetría firmada.** Las cuatro matrices `±M_Spec^{±n}` son `combinacionJ (±a_n) (±b_n)` y
conservan `Q_H² − 3Q_K² = 4N` para todo `n` y todo vector de `ℤ[ζ₁₂]`. La identidad unifica la rama
positiva y la deflación en una sola ley.

**Divisibilidad fuerte universal.** `b_n | b_{q n}` por la ley de adición; `gcd(a_{q n}, b_n) = 1`
por coprimalidad; el paso euclídeo `gcd(b_{q n+r}, b_n) = gcd(b_r, b_n)` y la recursión de Euclides
dan `gcd(b_m,b_n) = b_{gcd(m,n)}` para **todos** `m,n ∈ ℕ`, sin cota. Además `b_m | b_n` cuando
`m | n`.

**Cono contractil general.** Para cualquier isomorfismo de cadena `(f,g)` entre complejos de tres
términos, `s₀d = (0,g₀d)`, `s₁(d,c) = (0,g₁d)` y `s₂(d,c) = g₂d` contraen `Cone(f)`. El cono es
acíclico para todo `f`, no sólo para la identidad.

En Lean, `CierreCicloUnidadesPell3DivisibilidadConoH50.lean` (471 líneas, 18 279 bytes) prueba 27
teoremas: 1 sin axioma, 3 con `[propext]`, 7 con `[propext, Quot.sound]` y 16 con
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings. En el B2B, `--cierre-ciclo-h41-h50` recalcula `3722` comprobaciones de
obstrucción, `24` de clasificación (18 soluciones, 5 generaciones, 4 ramas), `7128` de simetría
firmada (`n=0..10`, 81 vectores), `961` de divisibilidad (`0 ≤ m,n ≤ 30`) y `540` de contracción
del cono sobre los cinco complejos del corpus; `12 375` en total. En `homologia_z12.py`,
`cierre_ciclo_unidades_pell3_divisibilidad_cono()` repite las cuentas en `--self-test`.
`LAYOUT_H50_Z12.json` (13 117 bytes, sha256 `27f2549c…32f80558`) guarda el payload re-sellado.

**Manifiesto reproducible.** `PUBLICACION_H50.json` (`esquema = "publicacion-h50-v1"`) sustituye a
H49 como manifiesto vivo y sella con `sha256` el hito, los conteos (55 módulos, 868 teoremas, 90
artefactos), el conjunto de axiomas `[propext, Classical.choice, Quot.sound]`, el payload H50
completo y los hashes de 12 archivos. `--emitir-publicacion` lo regenera deterministamente y
`--auditar-publicacion` lo verifica entero; sin el flag la salida es byte a byte la de `301e46a`
(`bad=0`), y las mutaciones dan RC 1.

**Frontera de confianza (H50).** La aritmética es exacta sobre `ℤ`, no análisis real ni dinámica
física. La clasificación enumera unidades de Pell-3, no las de otros órdenes cuadráticos. La
divisibilidad fuerte se prueba para la sucesión `b_n` de Pell-3, no para sucesiones arbitrarias. La
contracción del cono es explícita para complejos escalares de tres términos sobre `ℤ`, no en una
categoría derivada general. El manifiesto sella bytes y conteos, no semántica externa ni
fabricabilidad.

## O. `H51`: aproximación diofántica óptima de `√3`, complejo equivariante y homotopía

H51 abre el ciclo H51–H60 con tres piezas exactas.

**Convergentes de Pell-3.** Con `a_n + b_n√3 = (2+√3)^n`, dos convergentes consecutivos forman una
base unimodular: `a_n b_{n+1} − a_{n+1} b_n = 1`, y el salto de dos pasos vale `4`. Todo par
entero `(p,q)` se escribe con coeficientes enteros en esa base. `tres_dvd_cuadrado` y el descenso
infinito dan `p² = 3q² ⇒ p = q = 0`; como la forma norma es entera, todo residuo no nulo cumple
`|p²−3q²| ≥ 1`. Los convergentes alcanzan la igualdad `|a_n²−3b_n²| = 1`: son óptimos en la forma
norma exacta, sin `√3` flotante.

**Complejo `D12`-equivariante.** Con `J = M_Spec − 2I`, el complejo

```
ℤ⁴ --dif2--> ℤ⁴ ⊕ ℤ⁴ --dif1--> ℤ⁴
dif2 v = (v, −v),        dif1 (p,q) = p + q
```

tiene diferenciales no nulas, `dif1 ∘ dif2 = 0`, y ambas son equivariantes bajo `actJ`. Además `J`
centraliza las `24` matrices de `D12`, de modo que el complejo es `D12`-equivariante.

**Homotopía.** `h ↦ −h` invierte una homotopía de cadenas, y dos aplicaciones homotópicas son
cuasi-isomorfas a la vez: la homología no distingue representantes homotópicos.

En Lean, `AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.lean` (421 líneas, 16 216 bytes)
registra 24 declaraciones: 1 sin axioma, 2 con `[propext]`, 6 con `[propext, Quot.sound]` y 15 con
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings. En el B2B,
`--aproximacion-diofantica-equivariancia-homotopia` recalcula `31` comprobaciones de determinante,
`29` de salto, `810` de Bezout, `3722` de irracionalidad, `31` de optimalidad, `269` de
equivariancia (81 vectores, 24 matrices de `D12`) y `218 970` de homotopía (1 645 cadenas);
`223 862` en total. `LAYOUT_H51_Z12.json` (13 360 bytes, sha256 `e6a3831e…49775c52`) guarda el
payload re-sellado. En `homologia_z12.py`,
`aproximacion_diofantica_sqrt3_equivariancia_z12_homotopia()` repite las cuentas en `--self-test`.

**Manifiesto reproducible.** `PUBLICACION_H51.json` (`esquema = "publicacion-h51-v1"`) sustituye a
H50 como manifiesto vivo y sella con `sha256` el hito, los conteos (56 módulos, 892 teoremas, 91
artefactos), el conjunto de axiomas `[propext, Classical.choice, Quot.sound]`, el payload H51
completo y los hashes de 12 archivos. `--emitir-publicacion` lo regenera deterministamente y
`--auditar-publicacion` lo verifica entero; sin el flag la salida es byte a byte la de `2977309`
(`bad=0`), y las mutaciones dan RC 1.

**Frontera de confianza (H51).** La optimalidad es la de la forma norma entera `|p²−3q²|`, no una
cota arquimediana de `|p/q − √3|` ni un teorema de aproximación uniforme. El complejo es un modelo
finito de tres términos sobre `ℤ[ζ₁₂]`; no se invoca una categoría derivada general ni un espectro
estable. La homotopía se formula para complejos escalares de tres términos sobre `ℤ`. El manifiesto
sella bytes y conteos, no semántica externa ni fabricabilidad.

---

## Cómo reproducir

```bash
# motor: paridad con Lean y benchmark, sin instalar Lean
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/kernel_separacion_exacta.py --self-test
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/kernel_separacion_exacta.py --benchmark

# recibo B2B y su verificacion autonoma
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/kernel_separacion_exacta.py --recibo-b2b
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/kernel_separacion_exacta.py --verificar-recibo

# H11: layouts exactos y recibos de layout completo
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/generar_layouts_h11.py --verificar
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/kernel_separacion_exacta.py --recibo-parche
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/kernel_separacion_exacta.py --recibo-anillo
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py RECIBO_PARCHE_Z12.json

# testigo extremo H9a (mide, no prueba)
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/testigos_h9.py

# oraculo H10 y su evidencia (refutacion del parche incluida)
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/testigos_h10_exacto.py --generar
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/testigos_h10_exacto.py --verificar

# verificador B2B autonomo (sin imports internos)
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py RECIBO_B2B.json

# H12: hueco de la ficha 57 (barrido exacto, ~80 s) e ingesta externa
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/resolver_hueco_t57.py
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/resolver_hueco_t57.py --verificar
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/ingestar_layout_b2b.py \
    --formato json-vertices --entrada EJEMPLO_INGESTA_VERTICES.json \
    --salida LAYOUT_INGESTA_B2B.json --recibo RECIBO_INGESTA_B2B.json --verificar

# H13: certificado del layout reparado y paquete B2B autonomo
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/generar_p1_reparado.py --verificar
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/ingestar_layout_b2b.py --paquete-b2b \
    --entrada LAYOUT_H12_77_Z12.json --caso h13-parche-reparado-77 \
    --salida-dir PAQUETE_B2B

# H14: encaje por arista, enteros de enrollamiento, holgura y diff de revisiones
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/buscar_encaje_arista_t57.py --verificar
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/generar_p1_interiores.py --verificar
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H14_77_Z12.json --comparar-contra LAYOUT_H12_77_Z12.json

# H15: topologia exacta del layout (complejo subdividido) y su certificado
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/generar_topologia_z12.py --verificar
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/generar_p1_h14_edge.py --verificar
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H14_77_Z12.json --topologia
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/ingestar_layout_b2b.py --paquete-b2b \
    --entrada LAYOUT_H15_77_Z12.json --caso h15-rot6-disco \
    --topologia --salida-dir PAQUETE_B2B_H15

# H16: homologia exacta, corona de 101 fichas y leyes de pegado
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/homologia_z12.py --self-test
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/homologia_z12.py --layout LAYOUT_CORONA_Z12.json
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/generar_corona_z12.py --verificar
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_CORONA_Z12.json --homologia

# H17: generador de H1, cociclo dual, Stokes discreto y obstruccion al relleno
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/homologia_z12.py --layout LAYOUT_H14_77_Z12.json
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H14_77_Z12.json --ciclos-homologia
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_CORONA_Z12.json --ciclos-homologia

# H18-H22: area exacta, simetria modular, Galois, isometria, giro y Gauss-Bonnet
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H14_77_Z12.json --area-green
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H14_77_Z12.json --simetria-modular
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H14_77_Z12.json --galois-isometria
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H14_77_Z12.json --giro-eisenstein
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H14_77_Z12.json --gauss-bonnet-d6

# H23-H29: raices y pesos de A2, Coxeter, Mordell, Chevalley-Weyl, Casimir y tesela
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H14_77_Z12.json --conservacion-tesela-weyl-a2

# H30-H40: Dynkin, Gauss-Bonnet A2, norma ciclotomica, D12, Weyl universal,
# inflacion, Pell-3, entrelazamiento A2, metrica hermitica/deflacion/cono,
# reticulo hermitico/cono diferencial y norma maestra/Cassini/cono de id
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H40_Z12.json --unificacion-maestra-h40
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H42_Z12.json --centralizador-spectre-sucesion-cono
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H43_Z12.json --cayley-hamilton-spectre-naturalidad
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H44_Z12.json --deflacion-spectre-homotopia-cono
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H45_Z12.json --invariancia-norma-spectre-cinco
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H46_Z12.json --minimo-potencia-spectre-puppe
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H47_Z12.json --generador-hiperbolico-spectre-exacta
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H48_Z12.json --simetria-generacional-spectre-escision
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H49_Z12.json --unidades-pell3-torre-conos-markov
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --layout LAYOUT_H51_Z12.json --aproximacion-diofantica-equivariancia-homotopia
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py \
    --auditar-publicacion

# recibo y gate (requiere Lean en PATH, p. ej. ~/.elan/bin)
export PATH="$HOME/.elan/bin:$PATH"
python3 scripts/indice_progresivo.py --verificar
python3 scripts/indice_progresivo.py --recibo-merkle
```

El `--self-test` tarda ~30 s y cubre 1 694 043 casos (17 grupos, incluidos los tres recibos de
layout de H11, sus dos mutaciones, el flujo de ingesta JSON/SVG, el paquete B2B de cuatro ficheros,
holgura/diff con sus dos mutaciones, la topología exacta de disco, anillo e islas, la homología
entera y los ciclos de H₁ con su cociclo dual, todos con su mutación);
el `--benchmark` es determinista en sus conteos (la raíz no
cambia), aunque los milisegundos dependen de la máquina, por eso el cociente se calcula dentro de la
misma corrida.

---

## Resumen en una tabla

| oferta | quién la usa | qué se lleva | cifra que la sostiene |
|---|---|---|---|
| **A. Gate Merkle Lean 4** | equipos con CI de Lean 4 | índice + recibo determinista, RC por contenido | 13 módulos, 32 teoremas, raíz `55cc4be8…`, 0 axiomas nuevos de H12 |
| **B. Verificador sin ε** | nesting textil, CAD, prensa de corte | prefiltro entero de separación en `ℤ[ζ₁₂]` | 95.01 % en el parche real, 1.70× CPU; 94.85 % y 2.4–2.8× en benchmark; 0 error de redondeo |
| **B'. Recibo de layout exacto** | quien necesita el veredicto final «toca / no toca» | layout `b2b-layout-v1` + testigo racional, verificado sin `float` | 77 fichas, 5 852 pares, solape `(55,57)` con `(15, −43/10)`; RC 1 a 1 byte o veredicto manipulado |
| **B''. Ingesta de dibujos** | CAD, SVG y nesting ya existentes | JSON de vértices o SVG absoluto → `b2b-layout-v1` + recibo | 2 dialectos, `Fraction` exacta, RC 1 ante `transform`, comando relativo o byte mutado |
| **A'. `pairOK_exacto` en Lean** | auditoría formal del predicado geométrico | teorema de las 5 852 parejas, `false` en `(55,57)` y `(57,55)` | `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `native_decide` |
| **A''. Parche reparado formalizado** | quien necesita el layout de 77 sin colisión, probado | `pairOK_exacto` para las 5 852 parejas ordenadas y área doblada constante | 2 926 parejas, `10816·√3` en P0 / `43 264` en P1, 0 `sorry`, 0 `native_decide` |
| **B'''. Paquete B2B autónomo** | auditoría externa sin acceso al repositorio | recibo + verificador + dictamen + manifiesto, deterministas | 4 ficheros, 0 rutas absolutas, RC 1 a 1 byte |
| **A'''. Entero de enrollamiento** | quien necesita el `Int`, no el `Bool`, en el kernel | `winding2Z12` + 77 enteros propios y 5 852 cruces nulos, probados | 67 `+1`, 10 `−1`, 5 852 `0`; `[propext, Classical.choice, Quot.sound]` |
| **B''''. Holgura y diff de revisiones** | CAD/nesting que exige separación mínima y trazabilidad | veredicto de holgura en `Q(√3)` + recibo `b2b-comparacion-v1` autónomo | 3 veredictos, holgura 0 en contacto, v1→v2 `[57]`, `308√3` |
| **B'''''. Topología exacta del layout** | CAD/nesting que necesita saber si el resultado es un disco, un anillo o islas | `(V, E, F, χ, componentes, ciclos, T)` sobre el complejo subdividido, aditivo al recibo | H14 anillo `χ=0` (157+10, 38 T) vs H15 disco `χ=1` (174, 37 T); 0 `sorry` |
| **A''''''. Homología entera y ley de pegado** | auditoría algebraica que necesita Betti y no sólo χ | `∂₁`, `∂₂`, `∂₁∘∂₂=0`, Betti y Euler-Poincaré sobre `ℤ`, más pegado/cavidad en Lean | corona 101 fichas `790/891/101, χ=0`, Betti `(1,1,0)`, 0 solapes; 0 `sorry`, 0 `native_decide` |
| **A'''''''. Generador de H₁ y obstrucción** | auditoría dual: ¿este ciclo es borde? | `z_gen`, cociclo `α`, `∂₂(1_F)`, Stokes discreto y `¬ ∃ w, ∂₂w = z_gen` en Lean | H14 `⟨α,z_gen⟩=1`, `⟨α,z_ext⟩=−1`, winding `+1/0`; 240 líneas, 0 `sorry` |
| **A''''''''. Simetría D₁₂ y cuantización** | auditoría aritmética: ¿el área permite rellenar? | 24 matrices exactas de `D₁₂`, equivariancia `S(g·P)=det(g)·S(P)`, `64 ∣ S` y `S_int≡32 (mod 64)` | 12/12 cartas, `det₄=+1`, `|S|=64`; cavidades `+32`; 194 líneas, 0 `sorry`, 0 `native_decide` |
| **A'''''''''. Galois, normalización e isometría** | auditoría algebraica: ¿qué automorfismos tiene el anillo y cómo actúan? | `Gal ≅ C₂×C₂`, `Gal ∩ D₁₂ = {σ₁,σ₁₁}`, `⟨D₁₂,Gal⟩` de orden 48, `σ₅` normaliza `D₁₂`, isometría exacta en `ℤ[√3]` | orden 48 (no 96), `det` de carta `(+1,−1,+1,−1)`, 35 748 chequeos; 257 líneas, 0 `sorry`, 0 `native_decide` |
| **A''''''''''. Eisenstein, estabilizador e índice de giro** | auditoría geométrica: ¿qué fija el retículo físico y cómo gira una frontera? | `H_L` de orden 24 (índice 2), `Q(a,c)=a²+ac+c²` invariante, `Rot ∈ {±1}` sin paso antipodal, anillo vs disco | `det` 12/12, 288 chequeos de giro, 935 aristas; 200 líneas, 0 `sorry`, 0 `native_decide` |
| **B'''''''''''. Gauss–Bonnet discreto y `D6`** | auditoría topológica: ¿el giro de la frontera cierra con la característica de Euler? | `∑Rot = −χ`, `D6` de orden 12 con `det` 6/6, seis unidades de Eisenstein en una órbita, direcciones en 2 órbitas de 6 | 4 layouts `χ∈{0,1}`, 935 aristas, 12 direcciones; 210 líneas, 0 `sorry`, 0 `native_decide` |
| **A''''''''''''. Coxeter en `H₀` y cúbica de Weyl `I₃`** | auditoría algebraica: ¿este paso es espejo o cámara? | inmersión isométrica `2Q/6Q`, `I₃²+27(ac(a+c))²=4Q³`, `I₃=0` en espejos y `±2` en cámaras | `935 = 440+109+386`, `ΣI₃=−540`, 331 caras con 6 espejos; 197 líneas, 0 `sorry`, 0 `native_decide` |
| **A'''''''''''''. Dualidad `J₃` y color por signo** | auditoría algebraica: ¿de qué color es este peso, sin módulo? | cúbica dual `J₃=ac(a+c)=−x₁x₂x₃`, `I₃²+27J₃²=4Q³`, `J₃=±2` según color, `ΣJ₃=0` por cara y ciclo | `193+193=386` pesos, `549` raíces, `935` aristas, `ΣJ₃=0`; 131 líneas, 0 `sorry`, 0 `native_decide` |
| **A''''''''''''''. Chevalley–Weyl y Verlinde `ℤ/3`** | auditoría algebraica: ¿qué polinomio contiene la carta y cómo se diagonaliza la fusión? | `P(t)=t³−Qt+J₃=(t−a)(t−c)(t+a+c)`, discriminante `I₃²`, `S·conj(S)=3I`, `N_c S=S·diag(ω^{−ck})`, `Φ` real | `Φ=59/60/58/179`, total `356`; `331` caras reales; 176 líneas, 0 `sorry`, 0 `native_decide` |
| **A'''''''''''''''. Ley por tesela y Kostant–Weyl** | auditoría algebraica: ¿qué leyes cumple cada cara y qué carácter tiene cada peso? | `a+2b=8`, `E_Q+2L=54`, `E_Q+2Φ=36`, `L+b=14`, `Φ+b=5`; doble conteo; `K=min(p,q)+1`; `χ(diag)` y `χ(ωI)` | `331/331` caras; `2648=8·331`; `17874=54·331`; adjunto `6·1+2=8`; 230 líneas, 0 `sorry`, 0 `native_decide` |
| **A''''''''''''''''. Generador hiperbólico `J` y potencias bilaterales** | auditoría algebraica: ¿cómo se invierte y se compone el Spectre en ambos sentidos? | `J=M−2I`, `J²=3I`, `M^{±n}=a_nI±b_nJ`, `Cono(f)` acíclico ⇔ cuasi-iso, Catalan y divisibilidad | 35 teoremas, `1 645` cadenas y `1 233 750` chequeos B2B; 0 `sorry`, 0 `native_decide` |
| **A'''''''''''''''''. Simetría generacional y escisión** | auditoría algebraica: ¿cómo se reparten las potencias positivas y negativas? | `Q_H^{(±n)}=a_{2n}G_H±3b_{2n}G_K`, `Q_K^{(±n)}=±b_{2n}G_H+a_{2n}G_K`, recurrencia `14`, escisión del cono | 43 teoremas, `88` chequeos bilaterales y `66 040` de escisión; 0 `sorry`, 0 `native_decide` |
| **A''''''''''''''''''. Unidades de `ℤ[√3]` y descenso** | auditoría aritmética: ¿son éstas todas las unidades positivas de Pell-3? | producto y norma de pares, descenso `(2x−3y, 2y−x)`, clasificación `parMu n`, Markov–Vieta, `gcd(a_n,b_n)=1` | 43 teoremas, `1 533` chequeos B2B; 0 `sorry`, 0 `native_decide` |
| **A'''''''''''''''''''. Cierre H41–H50: Pell-3 y cono general** | auditoría aritmética y homológica: ¿hay soluciones negativas, se acaban las unidades, vale `gcd(b_m,b_n)=b_gcd` siempre, contrae todo cono? | obstrucción `x²≡2 (mod 3)` imposible, clasificación `(±a_n,±b_n)`, `gcd` universal, contracción `s₀,s₁,s₂` para todo isomorfismo | 27 teoremas, `12 375` chequeos B2B; 55 módulos / 868 teoremas; 0 `sorry`, 0 `native_decide` |
| **A''''''''''''''''''''. Aproximación diofántica óptima y homotopía** | auditoría aritmética y homológica: ¿son óptimos los convergentes de `√3`, equivale el complejo bajo `D12`, distingue la homología representantes homotópicos? | determinante `1`, salto `4`, Bezout, irracionalidad `p²=3q² ⇒ p=q=0`, mínimo `|p²−3q²|=1`, complejo `D12`-equivariante y `f ~ g ⇒ f,g` cuasi-isomorfos | 24 declaraciones, `223 862` chequeos B2B; 56 módulos / 892 teoremas; 0 `sorry`, 0 `native_decide` |

Las dos ofertas comparten la misma frontera de confianza: lo que está probado se cita con su
nombre y sus axiomas; lo que no, se declara como hueco y tiene falsador. Esa separación es el
producto, no un detalle de presentación.
| **A'''''''''''''''''''''. Cotización exacta de `√3` y rigidez del centralizador** | auditoría aritmética y algebraica: ¿qué racionales exactos encierran `√3` y por qué no hay diferencial equivariante no nula en rango 4? | intervalo `(ac−1)/(bc)` con huecos exactos `2b²` y `b²`, ancho `<1/b²`; centralizador `dim 2 = {I,J}`; `d²=0 ⇒ d=0`; cono acíclico con inversa entera | 36 teoremas, `409 873` chequeos B2B; 57 módulos / 928 teoremas; 0 `sorry`, 0 `native_decide` |
| **A''''''''''''''''''''''. Endomorfismos en rango 8, variedad nilpotente y conos** | auditoría algebraica y aritmética: ¿dónde empieza a haber diferenciales equivariantes no triviales, crecen los denominadores de Pell-3 y son isomorfos los conos de aplicaciones homotópicas? | centralizador de `diag(g,g)` en `M₈(ℤ)` con cuatro bloques en `ℤ[J]`; Cayley–Hamilton `T²−(A+E)T+(AE−BC)I₈=0`; `D(u,v)²=0` no nula fuera del origen; `3b_{n+1}<b_{n+2}<4b_{n+1}` y separación del determinante salvo múltiplos; `Ψ_h` con inverso bilateral y naturalidad de `i` y `p` | 30 teoremas, `370 262` chequeos B2B; 58 módulos / 958 teoremas / 94 artefactos; 0 `sorry`, 0 `native_decide` |
| **A''''''''''''''''''''''''. Ocho grados de libertad, cono nilpotente y ventana de `√3`** | auditoría algebraica y aritmética: ¿cuántos grados de libertad tiene `M₂(ℤ[J])`, cuál es la ecuación exacta del cono, cómo se estrecha la ventana de `√3` y es equivariante el cono de rango 8? | centralizador `dim 8 = M₂(ℤ[J])` inyectivo; `T²=0 ⇔ tr_J=det_J=0 ⇔` cuatro ecuaciones; `det_{ℤ⁸}(T)=(u²−3v²)²`; ventana `3b_n²<a_n²` y contracción `12a_nb_n`; `Ψ_h` de cadena, inversa, natural y `D12`-equivariante | 43 teoremas, `97 539` chequeos B2B; 59 módulos / 1 001 teoremas / 95 artefactos; 0 `sorry`, 0 `native_decide` |
| **A′′′′′′′′′′′′′′′. Escisión `T₂⊕T₂`, complejo de cuatro términos y umbral de Pell-3** | auditoría algebraica y aritmética: ¿de dónde sale el rango 8, hay diferenciales equivariantes con `D₂≠0` y hasta dónde llega la ventana de `√3`? | `Q⁻¹JQ=diag(B,B)` con cambio de base entero; `det₄=u²−3v²` y `det₈=(det₄)²`; complejo `D₁D₂=D₂D₃=0` con `D₂≠0`, no nulo y `D₁₂`-equivariante; separación con umbral `n≥−K+1` y contraejemplo `(2,−1)` | 26 teoremas, `2 125` chequeos B2B y `6 764` de homología; 60 módulos / 1 027 teoremas / 96 artefactos; 0 `sorry`, 0 `native_decide` |
| **A′′′′′′′′′′′′′′′′. Clasificación de la ventana `(H,K)` y equivariancia bajo `μ`** | auditoría aritmética: ¿el umbral lineal de Pell-3 agota el patrón de signos? | `eval(μ(H,K))n = eval(H,K)(n+1)`, norma conservada, criterio de signo sin divisiones, cociente estrictamente decreciente con diferencia `1` | 17 teoremas, `385 582` chequeos B2B; 61 módulos / 1 044 teoremas; 0 `sorry`, 0 `native_decide` |
| **A′′′′′′′′′′′′′′′′′. La órbita lee las evaluaciones, fórmula de adición y descenso al cono** | auditoría aritmética: ¿qué calcula la órbita de `μ` y por qué el descenso termina? | `muIter k (H,K) = (evalInf k, eval k)`; `eval(n+k) = evalInf k·b_n + eval k·a_n`; adjunción `μ`/`μᵀ`; `eval>0 ⇒` ambas coordenadas positivas, entrada en `≤ −K+1` pasos | 16 teoremas, `1 271 367` chequeos B2B; 62 módulos / 1 060 teoremas / 100 artefactos; 0 `sorry`, 0 `native_decide` |
| **A′′′′′′′′′′′′′′′′′′. Bisección exacta de `K`, cota exponencial y contracción del complejo** | auditoría aritmética y algebraica: ¿a qué velocidad cae `K` mientras es negativo, cuántos pasos cuesta entrar al cono y cuál es la homotopía explícita de la cadena de cuatro términos? | `K_k<0 ⇒ 2|K_{k+1}| ≤ |K_k|−1`; profundidad `≤ ⌊log₂|K|⌋+1` (no negativa) y `+2` (positiva) con frontera `(2,−1)`; `D S+S D=(u²+3v²)I₈` con `S=[[0,−I],[I,0]]`, conmutación con `D12` y `M_Spec^{±n}` | 17 teoremas, `6 770` chequeos exactos; 63 módulos / 1 077 teoremas / 102 artefactos; 0 `sorry`, 0 `native_decide` |
| **A′′′′′′′′′′′′′′′′′′′. Rapidez entera, factor tres y cierre nilpotente** | auditoría aritmética y algebraica: ¿se decide el signo sin cocientes, a qué ritmo cae `K`, cuándo satura la caja y qué pasa con la homología media y la rotación de Wick? | `K<0 ⇒ (0 ≤ eval ⇔ K² ≤ (H²−3K²)b_k²)` y análogo estricto; `3|K_{k+1}| ≤ |K_k|−1`; raya `(a_n,−b_n)` con `−1,0,+1`; caja `H ≤ a_n`; `D(SX)=(u²+3v²)X` sobre ciclos; `(D+cS)²=0` y conmutación con `D12` | 31 teoremas, `139 975` chequeos exactos; 64 módulos / 1 108 teoremas / 104 artefactos; 0 `sorry`, 0 `native_decide` |
