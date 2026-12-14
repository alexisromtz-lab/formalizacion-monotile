# P0 y P1 — 77 sombreros, dos verificaciones y una frontera

`P0` certifica `check tiles = true` con el kernel desde H12 (§24): 3 242 teoremas y cero
`native_decide`. `P1` demuestra la misma conjunción **sólo con el kernel** (32 s). Misma
proposición, mismos 77 sombreros, dos desarrollos — y un puente en Lean que prueba que hablan del
mismo objeto.

La proposición que ambos demuestran es una conjunción **booleana**, `check tiles = true`. Su lectura
geométrica —«los interiores son disjuntos»— se apoya además en el teorema de Jordan para polígonos,
que **no** está formalizado aquí: §1 lo dice sin adornos y `HatP3.huecos` lo nombra
(`pairOK_sound`). Lo que sí es teorema de kernel es que la poda por cajas no puede esconder una
intersección de ningún tipo (`not_exists_onSeg_of_boxDisj`, §18).

Un motor determinista propio emite el certificado; Lean 4 lo comprueba. Lean no busca nada
aquí: si un solo dato está mal, el build es rojo.

Sin Mathlib. Sin red. Sin `sorry`. Aritmética exacta sobre `ℤ[√3]`, cero coma flotante.

> **Antes de abrir un `.lean`:** lee `INDICE_PROGRESIVO.json` (módulos, declaraciones públicas,
> dependencias, `sha256[:16]` y `#print axioms`) y `EVIDENCIA_ESTADO.json` (sellos de integridad).
> Con esos dos archivos se decide qué abrir; `python3 scripts/estado.py` resume el árbol en pantalla
> y `python3 scripts/indice_progresivo.py --verificar` comprueba que el índice no envejeció.

**Estado del árbol:** 128 módulos y 25 966 teoremas con nombre, de los cuales **0 exceden el techo
declarado** `[propext, Quot.sound, Classical.choice]` y 0 usan `sorryAx`. El recibo no se queda en
contar texto: su segunda pasada pregunta al entorno compilado y ve **31 296 constantes** en 127
módulos (`thm` 29 246, `def` 1 924, y **ni un solo `axiom` propio**), también 0 fuera del techo. Ahí
están los 3 280 teoremas que un `grep` no ve —los `have` anónimos `_proof_*`, los `_simp_*` y las
ecuaciones que genera el compilador—, repartidos por el árbol. El núcleo constructivo
(`H92`+) son 33 módulos, **576 teoremas declarados** y **1 267 constantes** sin `Classical.choice`
(1 161 de esas constantes son `thm` compiladas). Reproducirlo:
`lake build && python3 scripts/auditar_axiomas.py` (1 min 46 s en caliente, 14 min 42 s en frío,
byte-determinista; `RECIBO_AUDITORIA_AXIOMAS.json`). Si `lake` no está en `PATH`, exporta
`PATH="$HOME/.elan/bin:$PATH"` antes del comando; el tiempo en frío y el control negativo están en
`docs/REPRODUCIBILIDAD.md`. La crónica de abajo (§1–§93) llega hasta `H81`; los 43 módulos
siguientes (`H82`–`H123`, `H123b`) están documentados en sus docstrings y en el índice. Cambios
desde el artefacto publicado: `docs/RELEASE_v1.1.0.md`. Este árbol es **v1.1.0** (128 módulos);
`v1.0.0` es el artefacto previo de 118 módulos con DOI. El oráculo del tercer caso
(`python3 -B scripts/evidencia_tercer_caso_h125.py --verificar`, 33 s) sella la clasificación
hasta `m = 10000` y se puede romper sin instalar Lean; `H123b` la formaliza para todo `m = 2^k·n`
sin factorizar `n` ni usar `lcm`.

## Licencia, citación y reproducción

MIT (`LICENSE`). Para citar: `CITATION.cff` o el botón *Cite this repository* de GitHub.

Puertas de reproducción:

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build
python3 scripts/auditar_axiomas.py --stdout
python3 -B scripts/indice_progresivo.py --verificar
python3 -B scripts/evidencia_tercer_caso_h125.py --verificar
```

`auditar_axiomas.py` sin `--stdout` y `scripts/frontera_axiomas_h92.py` regeneran
recibos rastreados; clonando en el directorio por defecto `formalizacion-monotile`,
el único diff esperado es el campo `commit` (`arbol` guarda el nombre del directorio).
El tag `v1.1.0`
es `7f806cf`; el árbol auditado es `a56e15b`; no hay fuentes Lean entre ambos.
`EVIDENCIA_ESTADO.json` es un ledger legado en el tag (158 entradas); en `main`
está regenerado (194). Los recibos autoritativos son `INDICE_PROGRESIVO.json`,
`RECIBO_AUDITORIA_AXIOMAS.json` y `RECIBO_FRONTERA_AXIOMAS_H92.json`.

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

La conjunción (2)+(3) *implica* interiores disjuntos, pero esa implicación **no es un teorema de
Lean ni es cierta para `pairOK` en general**: es el teorema de Jordan para polígonos, y el decisor
booleano deja pasar el contacto colineal sin cruce propio. Contraejemplo exacto: el cuadrado
unitario con testigo `(½,½)` y el triángulo `(0,½), (0,3/2), (½,1)` con testigo `(1/6,7/6)`
solapan interiores —el punto `(¼,⅘)` está en ambos—, sus fronteras **no** se cruzan propiamente
(todos los contactos caen en vértices o en el tramo colineal `x = 0`) y ningún testigo cae dentro
del otro. Lo que sí está certificado en el kernel es (1), (3) y la poda: la
separación estricta de cajas implica que los segmentos cerrados no comparten ningún punto
(`not_exists_onSeg_of_boxDisj`, §18). Que *este* parche no tenga el caso degenerado lo verifica
geometría exacta en Python —`v_hats.py`, `certificar_p1`—, no Lean. La deuda está nombrada en
`HatP3.huecos` y no se maquilla: se llama `pairOK_sound`.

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
python3 scripts/medir_costo_fijo.py --repeticiones 2    # autopsia Vacio/Fijo/Piso (~125 s, §15)
python3 scripts/estado.py --verificar           # lee el estado: sellos, build fresco, huecos de Lean
python3 scripts/indice_progresivo.py --recibo-merkle   # recibo Merkle determinista a stdout
lake build                                      # Lean 4 comprueba los once módulos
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
| autopsia del costo fijo, tres módulos gemelos, 2 repeticiones (§15) | **125 s** de instrumento; `cpu_s` 3.56 / 3.54 / 58.18 |
| `lake build` con los siete módulos, caché caliente (§16) | **7.4 s**, 18 jobs |
| corrida pareada de la poda por caja, 2 repeticiones (§17) | `cpu_s` **168.5 s** (`Kernel`) / **129.1 s** (`Podado` solo-caja); import solo **1.71 s**; `wall` no usable |
| `lake build` completo con el módulo podado por arista, 22 jobs (§17) | **40.8 s** real, `user+sys` **88.0 s** |
| corrida pareada de la poda por arista, 2 repeticiones, ABBA (§17) | `cpu_s` **149.9 s** (`completo`) / **88.1 s** (`podado`); **1.70×** |
| sonda de prefijos `allOK` de P0, `by decide`, 5 corridas (§5) | **0.413 s/pareja** en k=16, exponente log-log **0.800**, extrapolación 20.1 min |

## 5. Frontera de confianza, dicha en voz alta

Hasta H12, `P0` usaba `native_decide`, que compila el decisor a código nativo y confía en el
compilador. El contraste histórico sigue siendo la forma más corta de explicar qué compra `P1`; hoy
`P0` ya no lleva ese axioma (§24), pero su `check` sigue siendo el predicado débil:

```
#print axioms HatP0.patch_disjoint   -- hasta H12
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

**Por qué `native_decide` no se retira *in situ* (`EVIDENCIA_DECIDE_P0.json`).** La pregunta no era
«¿puede el kernel con el mismo `check`?» —ya se sabía que no—, sino **dónde** se va el tiempo.
`scripts/sonda_decide_p0.py` compila prefijos reales de `allOK` con `by decide`, `maxHeartbeats 0`,
`maxRecDepth 4000000`, y descuenta el costo fijo de importar `P0`:

| k sombreros | parejas | `cpu` propio | `cpu`/pareja | RSS |
|---|---|---|---|---|
| 1 (base) | 0 | 0.00 | — | 388 MB |
| 4 | 6 | 4.5 s | 0.753 s | 634 MB |
| 8 | 28 | 15.0 s | 0.535 s | 1 034 MB |
| 16 | 120 | 49.6 s | **0.413 s** | 2 090 MB |

Predicción pre-registrada antes de correr: costo total **superlineal** en parejas (exponente
log-log ≥ 1.35, «copia de términos»). Medido: exponente **0.800**, o sea ~lineal; adjudicación
**`REFUTADA`**. Con 0.413 s/pareja, las 2 926 parejas del parche extrapolan **20.1 min** — que es
el «> 20 min 43 s» observado, sin invocar ninguna patología de la conjunción. La obstrucción en ese
rango es el costo unitario de `pairOK` sobre coordenadas `(u, v·√3)`, no la forma del `&&`. La
sonda no mide cadenas de 600 parejas: donde la copia de términos sí se midió fue en el benchmark de
§8, y por eso la frase «O(profundidad²)» sigue apoyada allí, no aquí. (k=2 queda dentro del ruido
del costo fijo —su costo propio sale negativo en una corrida— y por eso el ajuste empieza en k=4.)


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
| `FormalizacionMonotile/Hat/P0.lean` | certificado P0 (8 941 líneas, 452 987 B): preludio + 77 sombreros + 3 242 teoremas, sin `native_decide` |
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
| `scripts/medir_costo_fijo.py` | **instrumento de autopsia**: `Vacio` / `Fijo` / `Piso` en `mktemp -d`, separa overhead de geometría (§15) |
| `EVIDENCIA_COSTO_FIJO.json` | autopsia sellada: fijo 3.56 s, geometría 93.9 %, `FORMALIZAR_BBOX_LITERAL` (§15) |
| `FormalizacionMonotile/Hat/P2_Potencias.lean` | álgebra `4×4` en representación funcional: `mm_assoc`, linealidad, iteración (§14) |
| `FormalizacionMonotile/Hat/P2_Asintotico_K.lean` | **cierre de `H5`**: `totalHats_all_k (k : Nat) : 6^k ≤ totalHatsF k` (§16) |
| `FormalizacionMonotile/Geometria/SeparacionZ2.lean` | **kernel geométrico autónomo** en `ℤ²`: `Pt`, `Box`, `bbox`, `onSeg`, `properCross`, `boxDisj` y la separación cerrada, sin importar `Hat/*` (§19) |
| `FormalizacionMonotile/Spectre/ContactoZ12.lean` | el retículo de 12 pliegues `ℤ[ζ₁₂]`: giro de 30° exacto, sombra hexagonal en `ℤ²`, doble sombra y contorno del Spectre sin contacto (§19, §20) |
| `scripts/kernel_separacion_exacta.py` | **motor exportable**: misma decisión que `ContactoZ12` en stdlib pura, `--self-test` de paridad y `--benchmark` de la poda (§20) |
| `APLICACIONES_EXTERNAS.md` | las dos ofertas comerciales medidas: gate Merkle para CI de Lean 4 y verificador geométrico sin `ε` (§20) |
| `FormalizacionMonotile/Hat/P1_Poda_BBox.lean` | sonoridad de la poda por caja, como teoremas **citables** (`pairOK_of_boxDisj`, `pairOK_of_boxLits`, `pairOK_of_edges`, `pairOK_of_edges_pruned`); la geometría viene de `Geometria.SeparacionZ2` (§17, §19) |
| `FormalizacionMonotile/Hat/P1_Podado.lean` | parche de 77 sombreros con las 2 673 parejas de caja disjunta cerradas por literal (§17) |
| `scripts/generar_p1_podado.py` | **generador e instrumento**: emite el parche podado; `--verificar`, `--medir`, `--autopsia` (§17) |
| `EVIDENCIA_P1_PODADO.json` | corrida pareada **histórica** de la emisión solo-caja: `REFUTADA`, 129.1 s CPU, 1.305× (§17) |
| `scripts/medir_poda_arista.py` | **A/B de la poda de arista**: dos emisiones del mismo módulo, predicción pre-registrada, `--json` (§17) |
| `EVIDENCIA_PODA_ARISTA.json` | adjudicación `CONFIRMADA`: 149.9 → 88.1 s CPU, **1.70×**, 40 624/42 757 productos cerrados (§17) |
| `scripts/sonda_decide_p0.py` | sonda de prefijos de `allOK` con `by decide`: exponente log-log, extrapolación declarada, `--json` (§5) |
| `EVIDENCIA_DECIDE_P0.json` | adjudicación `REFUTADA` de la hipótesis de copia de términos: 0.413 s/pareja, exponente **0.800** (§5) |
| `scripts/contraejemplo_pairOK.py` | falsificador exacto de `pairOK ⇒ interiores disjuntos`: 0 cruces propios, solape `(¼,⅘)` (§18) |
| `EVIDENCIA_CONTRAEJEMPLO_PAIRK.json` | el contraejemplo verificado en `Fraction`, con testigos explícitos (§18) |
| `INDICE_PROGRESIVO.json` | **mapa de bajo consumo**: por archivo, bytes/líneas/`sha256[:16]`, declaraciones, `import`s y axiomas exactos (§18) |
| `scripts/indice_progresivo.py` | **emisor y guardián** del índice; `--emitir`, `--verificar` y `--recibo-merkle` preguntan los axiomas a Lean (§18, §19) |
| `EVIDENCIA_ESTADO.json` | sellos de integridad de fuentes, scripts e índice (§12) |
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
ℤ[√5], las cotas de `φ⁴` y la sonoridad de la poda por caja de arista (`poda_arista`). P0 queda
**fuera** del bundle, como `referencia_p0`: desde H12 no arrastra `native_decide`, pero su `check`
es el predicado débil y no afirma interiores disjuntos, así que no se mezcla con lo certificado:

```
'HatP3.certificado' depends on axioms: [propext, Classical.choice, Quot.sound]
'HatP3.poda_arista' depends on axioms: [propext, Quot.sound]
```

En el mismo módulo, `HatP3.huecos` declara las deudas. Un manifiesto sin su lista de
huecos es propaganda. Esa lista se lee **del que la escribió**, no se edita desde aquí: `P3` está
sellado, así que las entradas que ya no describen el árbol se declaran fuera, con su puntero.
La primera —*«crecimiento ∀ k»*— quedó cerrada en §16 dentro de `P2_Asintotico_K.lean`; la
segunda —*«sonoridad de la poda por caja de arista»*— quedó cerrada en el kernel y **entró** en
`Certificado` como `poda_arista`: `HatP1.properCross_false_of_boxDisj` (alias
`segIntersect_false_of_bbox_disjoint`) demuestra cajas disjuntas ⇒ sin cruce propio en
`P1_Poda_BBox.lean`, con axiomas `[propext, Quot.sound]` y sin `sorry`. En su lugar, `huecos`
declara ahora el caso degenerado que **no** se toca: contacto en extremos, T o colinealidad, que
pediría un `segTouch` entero sobre ℚ² y no lo usa ninguna ruta de poda actual.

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

Veredicto sellado en `EVIDENCIA_BENCH_PODA.json`: **`DESCARTAR_PODA_EN_LEAN`**: la poda sólo
recupera ~123 s de 193 s, y el umbral pre-registrado era `3.0`.

> **Corrección medida el 2026-12-03 (§15).** En la primera versión de esta sección el módulo
> `Piso` se leyó como «costo fijo», y de ahí salió la frase «el costo fijo son 51.5 s, el 26 %».
> Es falsa: `Piso` **sí evalúa** 2 673 `pairOK` y 506 `inside` (3 179 piezas). La autopsia de §15
> mide el costo fijo real —preludio de los 77 polígonos más el cierre de los lotes— en **4.4 s de
> 193 s (2.3 %)**, y el techo estructural pasa de 3.757× a ~44×. El veredicto del benchmark no
> cambia (la poda *tal como se midió* sigue por debajo de 3.0), pero la rama del lema de cajas
> queda **reabierta** con aritmética distinta; la predicción falsable está en §15.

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
descomposición de `h0` en la base de autovectores de `M`. **Cerrado en §16** — y por una ruta que
no necesita ninguna de las dos cosas.

## 15. Autopsia del costo fijo: `Piso` no era fijo (`medir_costo_fijo.py`)

La frase de §13 —«el costo fijo son 51.5 s, el 26 %»— era un **sumando mal atribuido**: el módulo
`Piso` del benchmark anterior se llamó «costo fijo», pero seguía **evaluando** 2 673 `pairOK` y 506
`inside` (3 179 piezas). Un módulo que evalúa geometría no mide overhead. La autopsia lo separa en
tres módulos gemelos, medidos dentro de la **misma sesión** (misma carga de máquina), sobre el mismo
preludio de 77 polígonos y los mismos lotes de 64:

| módulo | piezas | qué contiene |
|---|---|---|
| `Vacio` | 0 | preludio de los 77 polígonos + `theorem triv : True := trivial` |
| `Fijo` | 3 179 | idéntico a `Piso`, con cada pieza sustituida por el literal `true` |
| `Piso` | 3 179 | 2 673 `pairOK` + 506 `inside` de la corrida anterior |

Dos repeticiones, mediana de CPU (`user + sys`), selladas en `EVIDENCIA_COSTO_FIJO.json`:

| módulo | `cpu_s` | lectura |
|---|---|---|
| `Vacio` | **3.56 s** | elaboración/parseo de los 77 literales de polígono |
| `Fijo` | **3.54 s** | + ensamblaje y `decide` de los 50 lotes: **0 s medibles** |
| `Piso` | **58.18 s** | + evaluación de 3 179 piezas |

| componente | costo | fracción de `Piso` |
|---|---|---|
| elaboración de los 77 polígonos | 3.56 s | 6.1 % |
| ensamblaje + `decide` de los lotes | ~0 s (−0.03 s, dentro del ruido) | 0 % |
| **evaluación de las 3 179 piezas** | **54.6 s** | **93.9 %** |

Umbral pre-registrado antes de medir: `ahorro_pairOK >= 25 s ⇒ FORMALIZAR_BBOX_LITERAL`. Medido
54.6 s ⇒ veredicto **`FORMALIZAR_BBOX_LITERAL`**.

**Honestidad sobre la varianza.** El mismo módulo `Piso` costó 51.46 s (§13), 66.41 s (primera
pasada) y 58.18 s (esta corrida) en tres sesiones: la máquina es compartida y 8 GB de RAM no
sostienen una cifra absoluta entre sesiones. Lo que sí es estable es la **diferencia pareada dentro
de la sesión** (54.6 s, ±8 s), que es lo único que el veredicto usa. Con la cifra más conservadora
posible (51.46 s de `Piso`) el ahorro sigue siendo ≥ 47 s: el veredicto no depende de la sesión.

**Qué cambia esto.** La aritmética de §13 estaba invertida: el punto caliente no es el costo fijo,
es la **evaluación de parejas**. Descomponiendo los 193.34 s de `Completo`:

| componente | costo medido | cómo se obtiene |
|---|---|---|
| fijo (preludio + lotes) | 3.6 s | `Vacio` |
| 2 673 `pairOK` de cajas disjuntas + 506 `inside` | 54.6 s | `Piso − Fijo` |
| 253 `pairOK` de cajas solapadas (42 757 productos) | ≈135 s | `Completo − Piso` |

De ahí una predicción **falsable, pre-registrada, con cota de error**, para el siguiente acto:

> Si se demuestra en el kernel `segIntersect_false_of_bbox_disjoint` (cajas disjuntas ⇒ sin cruce) y
> su correlato `pairOK_false_of_bbox_disjoint` (⇒ sin contención y sin cruce), el módulo podado con
> literales cuesta `3.6 s (fijo) + 19.1 s (2 133 productos vivos) + ε (506 inside) ≈ 24 s ± 6 s`,
> es decir **≥ 7× sobre los 193.34 s** de hoy. Falsador: si el módulo medido pasa de **60 s**, la
> predicción cae y la rama se cierra como se cerró en §13.

Esto reabre —con números, no con entusiasmo— la rama que §13 descartó, y también el hueco declarado
en `P3_Interfaz.huecos`: *«sonoridad de la poda por caja de arista: la mide Python, no el kernel»*.
Ese hueco está cerrado en Lean desde la formalización de
`HatP1.properCross_false_of_boxDisj` (en `P1_Poda_BBox.lean`), pero su efecto medido sobre el tiempo del módulo
podado sigue sin ejecutarse: una predicción pre-registrada no autoriza el gasto por sí sola.

## 16. `H5` cerrado para todo `k`: `P2_Asintotico_K.lean`

`P3_Interfaz.huecos` empieza con *«crecimiento ∀ k: pide `matPow_add` y distributividad del producto
de matrices»*. El diagnóstico era correcto a medias: la distributividad ya la da `mm_assoc` (§14),
pero **`matPow_add` no hace falta**. `P2_Asintotico_K.lean` lo cierra por otra vía, sin tocar
`P2_Potencias.lean` ni `P2_Sustitucion.lean`:

```lean
theorem totalHats_all_k (k : Nat) : (6 : Int) ^ k ≤ totalHatsF k
```

El mecanismo —un **funcional lineal de crecimiento** en lugar de una conmutación de potencias:

| pieza | contenido |
|---|---|
| `u := (6, 1, 2, 4)` | subautovector izquierdo de `M` con holgura no negativa: `uᵀM = (37, 6, 22, 26) ≥ 6uᵀ` |
| `Nonneg4 v` | `0 ≤ v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2 ∧ 0 ≤ v 3` |
| `step_nonneg` | un paso de inflación preserva `Nonneg4` (todos los coeficientes de `M` son ≥ 0) |
| `step_dot` | `6 · (u·v) ≤ u·(Mv)`; la holgura es exactamente `v 0 + 10 v 2 + 2 v 3` |
| `dot_mpow` | **inducción**: `6^k · (u·v) ≤ u·(M^k v)` **y** `Nonneg4 (M^k v)`, para todo `k` |
| `dot_u_h0` | `u · h0 = 37` |
| `dot_le_total` | `v0 = (10, 1, 8, 10)` domina a `u`, así que `u·x ≤ v0·x` sobre vectores no negativos |
| `totalHats_all_k` | `37 · 6^k ≤ v0 · (M^k h0) = totalHatsF k`, y `6^k ≤ 37 · 6^k` |

`#print axioms` de los ocho teoremas: `[propext, Classical.choice, Quot.sound]` como máximo;
`dot_u_h0` no depende de ningún axioma; **cero `sorryAx`, cero `native_decide.ax_1_1`, cero Mathlib**.

La razón por la que la inducción va sobre cuatro componentes y no sobre `∀ i : Nat` es la misma que
hundió la representación con listas: `VecF` es total (`Nat → Int`), y con un índice **simbólico** el
objetivo conserva los `match` de `Mf` sobre índices literales sin reducir, donde `omega` ya no ve
nada. Con índices literales, `simp only` reduce `Mf` a sus valores y `omega` cierra.

**Lo que este teorema NO dice, dicho sin adornos.** `totalHatsF` es el conteo sobre la
representación funcional; la identificación con `HatP2.totalHats` (la representación con listas)
está verificada punto a punto en `k = 0…3` por `puente_k0…k3`. Lo cerrado es el **contenido de
crecimiento** para todo `k`; el puente `∀ k` entre las dos representaciones sigue abierto, y es un
problema de reducción de `List.getD`, no de matemática.

## 17. La poda por caja de sombrero, formalizada y **refutada como palanca** (`P1_Poda_BBox` · `P1_Podado`)

`pairOK` ya traía el atajo: si las cajas envolventes de dos sombreros son disjuntas devuelve
`true` antes de mirar una arista. Eso era **una definición**, no un teorema: no se podía citar ni
usar para sustituir una pareja por `true` sin volver a evaluar `bbox`. `P1_Poda_BBox.lean` lo
convierte en teoremas citables y `P1_Podado.lean` los consume:

| lema | qué fija |
|---|---|
| `boxDisj` | el predicado de cajas disjuntas, con la forma exacta del `if` de `pairOK` |
| `pairOK_of_boxDisj` | cajas disjuntas ⇒ `pairOK = true`, sin aristas ni testigos |
| `box_eq_mk` | `Box` no tiene `DecidableEq`: la igualdad se arma por cuatro `Int` |
| `pairOK_of_boxLits` | la forma que consume el generador: las dos cajas como literales |
| `pairOK_of_edges` | parejas con caja solapada: sus 169 productos sobre aristas **literales** |
| `edgeOK` | atajo de arista: caja de dos puntos disjunta, o `properCross` ya falso |
| `edgeOK_sound` | sonoridad del atajo: `edgeOK = true` ⇒ no hay cruce propio |
| `pairOK_of_edges_pruned` | la forma que consume el generador tras la poda de arista (la que paga 1.70×) |
| `onSeg` / `not_exists_onSeg_of_boxDisj` | clausura a conjuntos cerrados: cajas disjuntas ⇒ ningún punto común |

`#print axioms` de los teoremas de la tabla: `[propext, Classical.choice, Quot.sound]` como máximo. El parche podado publica
`HatP1.patch77_disjoint_podado` con los mismos axiomas y **cero `sorry`, cero `native_decide`**.

**El censo medido, no el que se supuso.** Las parejas de 77 sombreros son `C(77,2) = 2 926`, no
2 673: **2 673** tienen caja disjunta y **253** la tienen solapada. Esas 253 conservaban los
`253 × 169 = 42 757` productos `properCross` en la variante que se midió aquí (hoy, con la poda de
arista, solo 2 133 llegan a `properCross`).

**La predicción pre-registrada y su adjudicación (`EVIDENCIA_P1_PODADO.json`).** Se predijo `24 s
± 6 s` con falsador en `60 s`. Corrida pareada intra-sesión, 2 repeticiones, mismo binario:

| módulo | `cpu_s` (user+sys) | propio (sin import) |
|---|---|---|
| `P1_Kernel` (42 757 productos) | 168.5 | 166.8 |
| `P1_Podado` (emisión solo-caja, 376 154 B: los mismos 42 757 productos, 2 673 cajas por literal) | **129.1** | 127.4 |
| solo importar ambos módulos | 1.71 | — |

Esa emisión es la que adjudica la predicción de `24 s`; **no** es el `P1_Podado.lean` actual, que
añade la poda por arista y se mide en la tabla siguiente. El histórico se conserva porque el
experimento y su falsador se registraron antes de saber el resultado.

`speedup_cpu = 1.305`; **adjudicación: `REFUTADA`** (129.1 s ≫ 60 s de truncador). Lo ahorrado
—**39.4 s**— es exactamente lo que la autopsia de §15 atribuyó a los `fold` de `bbox` sobre las
2 673 parejas disjuntas menos ~15 s de sobrecarga por pareja.

**Por qué no podía dar 24 s, dicho sin adornos.** La poda por caja de *sombrero* solo toca las
parejas disjuntas; el costo restante son los 42 757 productos de las 253 parejas solapadas, y ese
número es idéntico en los dos módulos. La granularidad de pareja ya estaba agotada: bajar de ahí
exige podar por caja de **arista** dentro del producto —`properCross_false_of_boxDisj`, alias
`segIntersect_false_of_bbox_disjoint`—. El
enunciado es «dos segmentos con proyecciones disjuntas no se cruzan»; su prueba **sí** puede ser
algebraica y exacta sobre `Int` —una identidad bilineal de determinantes y un análisis de signos
cerrado con `omega`—, sin convexidad ni interpolación, y así quedó demostrado en el kernel como
`HatP1.properCross_false_of_boxDisj`. El mismo módulo lleva la clausura a **conjuntos cerrados**,
que cubre el contacto en extremo, la unión en T y la colinealidad con la misma aritmética entera
(`not_exists_onSeg_of_boxDisj`, §18).

**La palanca que sí paga: caja de arista dentro del producto (`EVIDENCIA_PODA_ARISTA.json`).** Con
la poda por caja de sombrero el costo restante eran los 42 757 productos `properCross` de las 253
parejas solapadas. La poda por caja de *arista* cierra **40 624 de esos 42 757 productos (95.01 %)**
sin evaluar un solo determinante: solo cuatro comparaciones enteras por arista. Predicción
pre-registrada antes de cronometrar: reducción del **40 % ± 15** puntos (falsador: < 10 %, señal de
que el costo lo domina la estructura de términos y no la aritmética). Dos emisiones del mismo
módulo, alternancia ABBA, 2 repeticiones, `lean -o` a temporal para no escribir en el árbol:

| variante | `cpu_s` (user+sys) | `wall_s` |
|---|---|---|
| `completo` — `pairOK_of_edges` | 149.9 | 57.0 |
| `podado` — `pairOK_of_edges_pruned` | **88.1** | 33.3 |

`reduccion_cpu = 41.2 %`, `speedup = 1.70×`; **adjudicación: `CONFIRMADA`**. Las dos variantes
publican el mismo `Disjuntos` con axiomas `[propext, Classical.choice, Quot.sound]`, y la sonoridad
del atajo es `HatP1.edgeOK_sound` (`[propext, Quot.sound]`). El piso siguiente son los 2 133
productos que aún se evalúan; la predicción, si alguien la quiere gastar, ya no se extrapola de
esta: se mide.

**Higiene del reloj.** La corrida pareada de la palanca anterior consumió **11 080 s de instrumento** con `cpu/wall ≈ 0.06`:
la máquina estaba saturada por otros procesos. `wall_s` se publica en el JSON pero **no adjudica**;
la decisión usa `cpu_s` (§ doctrina `UN RELOJ DE PARED NO ES UN RELOJ DE DURACIÓN`). El primer
intento de medir «solo importar» con `lake env lean` sobre `mktemp -d` **falló** (`must be contained
in root directory`) y devolvió 0.47 s: un cero de instrumento roto no es una medida. La sonda ahora
vive en `.lake/medicion_import/`, verifica `RC 0` y se borra al terminar.

## 18. Arquitectura algebraica y expansión

**Conexión algebraica.** `P1_Poda_BBox.lean` no demuestra la poda con geometría de convexidad:
la reduce a dos identidades de grado 3 sobre `Int` — `cross_bilinear_id` /
`cross_bilinear_id_y` — y a un núcleo de signos, `core_no_cross`, que sólo usa monotonía del
producto (`Int.mul_pos_of_neg_of_neg`, `Int.mul_le_mul_of_nonneg_right`,
`Int.le_of_mul_le_mul_left`). El resultado es una forma polinomial signo-definida sobre `ℤ`
**sin una sola división racional ni interpolación**: exactamente el tipo de aritmética que
sostiene el reticulado `ℤ[ω]` (Hat/Spectre) y `exact-lattice-quantiles`, que verifica
cuantiles sobre retículos exactos sin coma flotante. La
prueba es, por tanto, transportable: cualquier retículo exacto puede reutilizar el par
`(identidad bilineal, análisis de signos)` sin arrastrar `ℝ` ni `ℚ²`.

Concretamente, el teorema certificado es

```lean
theorem properCross_false_of_boxDisj {a b c d : Pt}
    (h : boxDisj (bbox [a,b]) (bbox [c,d]) = true) :
    properCross a b c d = false
```

`#print axioms` da `[propext, Quot.sound]`; el alias `segIntersect_false_of_bbox_disjoint`
existe sólo para que el nombre del README se pueda citar, y su docstring advierte que el
predicado real del kernel es `properCross` (cruce transversal estricto).

**La hipótesis que se cayó antes de gastarse — `H_contacto_entero`.** La hipótesis era: «el caso
degenerado también puede formalizarse sin `ℚ²` con un `segTouch` entero, y bastará
`segTouch_false_of_boxDisj`». Al escribirla se vio que el falsador propuesto —evaluar `segTouch`
sobre los 40 624 pares podados— **no podía fallar**: `boxDisj` usa `<` estricto, así que hay un
hueco positivo entre las proyecciones y *ninguna* pareja que se toque puede ser podada. Un falsador
que no puede fallar no es un falsador; el enunciado era cierto y vacuo como cierre. Se descartó
antes de gastar la corrida.

Lo que el algoritmo necesita no es un predicado de «toque» sino la separación de **conjuntos
cerrados**, y eso sí es un teorema barato:

```lean
def onSeg (a b p : Pt) : Prop :=
  cross a b p = 0 ∧ (bbox [a,b]).x0 ≤ p.x ∧ p.x ≤ (bbox [a,b]).x1 ∧
    (bbox [a,b]).y0 ≤ p.y ∧ p.y ≤ (bbox [a,b]).y1

theorem not_exists_onSeg_of_boxDisj (h : boxDisj (bbox [a,b]) (bbox [c,d]) = true) :
    ¬ ∃ p : Pt, onSeg a b p ∧ onSeg c d p
```

`onSeg` no divide: colinealidad más caja. Para puntos enteros equivale a `p = a + t·(b−a)` con
`0 ≤ t ≤ 1`, y sigue valiendo si `a = b` (la caja es un punto). La prueba son cuatro casos de
`omega`; `#print axioms` da `[propext, Quot.sound]`. Entra en `Certificado` como
`separacion_cerrada`: la poda por caja no puede esconder una intersección de **ningún** tipo, no
solo un cruce transversal.

**El hueco real, que el README tenía mal nombrado — `pairOK_sound`.** Lo que no está certificado es
la semántica del decisor: `pairOK = true` **no implica** interiores disjuntos como enunciado
general. Contraejemplo: el cuadrado unitario (testigo `(½,½)`) y el triángulo
`(0,½), (0,3/2), (½,1)` (testigo `(1/6,7/6)`) solapan interiores —`(¼,⅘)` está en ambos—, sus
fronteras no se cruzan propiamente (todos los contactos caen en vértices o en el tramo colineal
`x = 0`) y ningún testigo cae dentro del otro. Para cerrarlo haría falta
Jordan para polígonos, o reforzar el decisor con un test exacto de contacto colineal. Que *este*
parche no tenga ese caso lo verifica geometría exacta en Python; el kernel certifica
`pairOK = true` y la poda, no la implicación geométrica. `HatP3.huecos` lo declara con ese nombre
desde ahora, y el par exacto está mecanizado como falsificador en
`scripts/contraejemplo_pairOK.py` (`EVIDENCIA_CONTRAEJEMPLO_PAIRK.json`): 0 cruces propios,
cada testigo fuera del otro, y `(¼,⅘)` estrictamente en ambos interiores.

**Transporte.** La lección es de forma, no de una tecla: cuando el consumidor solo necesita «estos
dos conjuntos no se tocan», el enunciado correcto es sobre conjuntos y la prueba es `omega`; cuando
necesita el valor de un decisor booleano, hay que demostrar además que el decisor *significa* lo que
se cree. Confundir ambos produce teoremas caros que no cierran el hueco que se quería cerrar. Esa
distinción es la que se exporta a cualquier retículo exacto —`ℤ[ω]`, `ℤ[ζ₁₂]`, nesting CAD— donde
la separación estricta de cajas ya es certificable sin salir de los enteros.

**Herramienta derivada.** `INDICE_PROGRESIVO.json` sella por archivo `bytes`, `lineas`,
`sha256[:16]`, declaraciones públicas, `import`s y la salida exacta de `#print axioms` de los
teoremas principales. Cruzado con `custodia-toolkit`, ese índice permite emitir un recibo
Merkle de «este repositorio Lean 4 certifica estas proposiciones con estos axiomas» **sin
recompilar** y sin confiar en el `.olean`: el recibo se ancla en el `sha256` del fuente y en
la lista de axiomas, que es lo único que un tercero necesita auditar. `scripts/indice_progresivo.py
--verificar` reproduce el índice y falla si el árbol se movió.

## 19. `H5` ejecutada: el kernel geométrico viaja, y el recibo se puede auditar

`H5` pedía empaquetar la separación exacta en `ℤ²` como pieza autónoma. Su falsador estaba escrito
antes de la corrida: **si extraerla exige duplicar `Pt`, `Box` o `bbox`, el empaquetado no paga.**
El resultado es `CONFIRMADA` sin duplicación:

* `FormalizacionMonotile/Geometria/SeparacionZ2.lean` declara `Pt`, `Box`, `bbox`, `boxDisj`,
  `onSeg` y `properCross` y demuestra `not_exists_onSeg_of_boxDisj`, `properCross_false_of_boxDisj`
  y `segIntersect_false_of_bbox_disjoint`. **No importa nada de `Hat/*`** y no usa Mathlib.
  Para no romper los `simp only [HatP1.cross, …]` y los `HatP1.*` ya citados en `P1_Reescala` y
  `P3_Interfaz`, la geometría se declara verbatim en `namespace HatP1` y una fachada
  `SeparacionZ2` (`abbrev` + `export`) da los nombres neutros al consumidor nuevo.
* `Hat/P1_Poda_BBox.lean` quedó reducido a los teoremas de nivel `pairOK`/`edgeOK`; los nombres
  públicos siguen ahí, pero su geometría es un `import`. `Hat/P1_Kernel.lean` se regeneró desde
  `scripts/certificado_p1.py` (su dueño), no se editó a mano.
* El falsador de no-duplicación se cumple en la pieza extraída: `Pt`/`Box`/`bbox` de P1 aparecen
  **una sola vez**, en `Geometria/SeparacionZ2.lean`; `P1_Kernel` y `P1_Poda_BBox` sólo la importan
  (la copia de `HatP0` es anterior, vive en su propio `namespace` y no la creó `H5`). Y
  `HatP3.certificado` conserva exactamente sus axiomas anteriores
  (`[propext, Classical.choice, Quot.sound]`).

**Portabilidad probada en el retículo de 12 pliegues.** `Spectre/ContactoZ12.lean` importa *sólo*
`Geometria.SeparacionZ2` y modela `ℤ[ζ₁₂]` con cuatro componentes enteras (`a + bζ + cζ² + dζ³`,
relación `ζ⁴ = ζ² − 1`). El giro de 30° (`rot30`) tiene orden 12 y el de 60° (`rot60`) baja a la
sombra hexagonal `ℤ²` por una proyección entera exacta, compatible con la matriz unimodular
`(x, y) ↦ (−y, x + y)` de orden 6. La separación no se re-demuestra: `no_contact_of_edgeDisj` es
`not_exists_onSeg_of_boxDisj` aplicado a la sombra, y `aristas_horizontales_separadas` /
`aristas_verticales_separadas` lo instancian en dos pares de aristas con testigos no vacuos
(coordenadas enteras separadas). Sus axiomas son `[propext, Quot.sound]`; `hexagono_sin_cruces` no
depende de ninguno. Es la prueba de que el kernel no estaba casado con `ℤ[√3]`: viaja a un retículo
que **no cabe en `ℤ²`** sin arrastrar el parche.

**Recibo Merkle.** `python3 scripts/indice_progresivo.py --recibo-merkle` emite a stdout un JSON
determinista (`--recibo-salida RUTA` si se quiere archivo): una hoja por módulo `.lean` con su
`sha256` y su lista de axiomas, la lista plana de teoremas verificados con `limpio: true/false`, y
la `raiz_merkle` del árbol binario de hojas ordenadas por ruta. Dos ejecuciones seguidas son byte a
byte iguales, así que un tercero puede anclar el `sha256` del recibo en otra cadena sin recompilar
Lean. `axiomas_fuera_de_permitidos` no se maquilla: hoy lista `HatP0.patch_disjoint`, el
`native_decide` de P0 que ya era deuda declarada, no un axioma nuevo.

Que el kernel sea autónomo no cierra `pairOK_sound`: sigue siendo el hueco semántico de §18. Lo que
`H5` compra es que ese hueco, y la separación que sí está probada, ya se pueden citar desde fuera
del parche.

## 20. `H8` ejecutada y `CONFIRMADA`: doble sombra en `ℤ[ζ₁₂]`, contorno del Spectre y motor exportable

`H8` pedía decidir contacto en el retículo de 12 pliegues sin volver a `ℤ²` y sin Mathlib. La
pieza que faltaba era una **segunda** proyección entera. `ContactoZ12.proj2 (a,b,c,d) = (b,d)`
junto a `proj (a,b,c,d) = (a,c)`; `proj_injective` demuestra que el par `(proj, proj2)` recupera
el punto, así que ninguna de las dos sombras puede confundir dos vértices distintos. Sobre esa
base, `edgeDisjEither = edgeDisj || edgeDisj2` poda una pareja si **alguna** de las dos cajas se
separa, y `no_contact_of_either_shadow_boxDisj` prueba que la poda no esconde contacto:
cajas disjuntas en cualquiera de las sombras ⇒ ningún punto entero cae en ambos segmentos.
Axiomas: `[propext, Quot.sound]`. `proj_injective` queda en `[propext]`.

**Contorno y par medidos.** `spectreVert` fija los **14 vértices** del Spectre en `ℤ[ζ₁₂]`
(coordenadas enteras, sin trigonometría). `spectre_aristas_no_adyacentes` decide las **77** parejas no adyacentes
(154 pares ordenados) y `spectre_contorno_simple` las levanta a segmentos cerrados, con axiomas
`[propext, Quot.sound]`; `spectre_par_sin_contacto` cierra las **196**
parejas entre el contorno y su copia girada 30° más la traslación `ζ = (0,1,0,0)`, con
`[propext, Quot.sound]`. El par no es decorativo: es el caso de uso de nesting —una pieza y su
copia transformada— resuelto sin `ε`.

**Motor exportable.** `scripts/kernel_separacion_exacta.py` replica esa decisión en stdlib pura,
`int` exacto y cero `float` en la geometría. `--self-test` verifica **paridad** contra los casos
del módulo Lean (1 693 938 casos, ~17 s, RC 0), incluida la pertenencia exacta `onSegZ` contra
`Fraction` y la conclusión de no contacto sobre las parejas separadas. `--benchmark` mide la poda
sobre cinco familias del contorno: **4 648 / 4 900 = 94.85 %** de parejas podadas y **2.4–2.8×**
frente al decisor completo en cinco corridas, con **0 error de redondeo**. No es la cifra del
parche real: allí la poda por arista cierra **40 624 / 42 757 = 95.01 %** y baja el CPU de
**149.9 s a 88.1 s (1.70×)** (`EVIDENCIA_PODA_ARISTA.json`). Cada número se cita con su fuente.

**Aplicaciones externas.** `APLICACIONES_EXTERNAS.md` traduce lo anterior a dos ofertas medidas:
(A) el recibo Merkle determinista como gate de CI para un repositorio Lean 4 (13 módulos, 32
teoremas, raíz `55cc4be8…`, ningún axioma nuevo de H12); (B) el verificador geométrico sin `ε` para
nesting textil y CAD, con la frontera escrita: decide separación de cajas y ausencia de punto
entero común, **no** «interiores disjuntos» —`pairOK_sound` sigue abierto y con falsador.

Lo que `H8` compra es que el retículo de 12 pliegues ya tiene su propio certificado de contorno y
su motor reproducible; lo que no compra es el puente semántico de `H7`, que sigue siendo la deuda
nombrada.

## 21. `H9` ejecutada y `CONFIRMADA`: poda bi-sombra sobre 12 copias quirales del Spectre

`H8` dejó probado que la sombra doble nunca esconde un contacto; faltaba medir si además **poda**
sobre un parche real. `scripts/poda_spectre_z12.py` toma 12 copias de `Tile(1,1)`: la copia `k`
es el contorno girado `ζ₁₂^k` y trasladado `5·ζ₁₂^k`, con `k = 0…11`. El anillo de radio 5 es el
primero que deja las 12 copias sin contacto; los radios 2, 3 y 4 sí producen toques.

Sobre las 66 parejas de baldosas se deciden sus **12 936** pares de aristas con intersección
exacta de segmentos en `Q(√3)²`, representada con enteros doblados y sin un solo `float`. El
recuento es: **0 contactos**; `proj1 (a,b,c,d) = (a,c)` sola cierra **12 044** pares (93.10 %) y
deja **892** falsos solapamientos; `proj1 || proj2` con `proj2 (a,b,c,d) = (b,d)` cierra
**12 936** pares (100 %) y resuelve los **892** falsos (100 %), con **0 sin resolver**.

El criterio estaba escrito antes de correr: `CONFIRMADA` si el cierre doble es estrictamente mayor
que 95/100 de los pares disjuntos **y** resuelve el 100/100 de los falsos solapamientos de `proj1`.
Se cumple con margen. La evidencia vive en `EVIDENCIA_PODA_SPECTRE_Z12.json` y es determinista:
`--verificar` recalcula y compara byte a byte (`sha256 a113efa2…`), sin reloj, red ni `float`.

Lo que `H9` compra es una medición reproducible de que `proj2` no es decorativa: rescata el 6.90 %
de pares que una sola sombra no puede cerrar. Lo que **no** compra: es una familia determinista,
no una prueba de que `proj2` cierre todo parche, y no cierra `H7` ni el puente semántico
`pairOK_sound`.

**H9a (medida, no teorema).** `scripts/testigos_h9.py` busca el atajo lineal para cerrar
`pairOK_sound`: una de las 12 direcciones de 30° y un vértice exterior, para cada pareja. Se
confirma en las 5 852 parejas ordenadas del parche y en las dos orientaciones del par Spectre
(`EVIDENCIA_H9_TESTIGOS.json`), pero el propio script muestra el par cuadrado/triángulo donde el
testigo existe y los interiores se solapan. El testigo prueba no contención de un vértice, no
disjunción de interiores; el salto sigue siendo Jordan. En su lugar se entrega el **recibo B2B**
(`--recibo-b2b` / `--verificar-recibo`): 12 936 pares, poda `12936/12936`, 0 contactos,
`SIN_COLISION`, `sha256 1480c27f…`, verificable sin Lean y sin red.

## 22. `H10`: oráculo exacto de solape y refutación del parche (`REFUTADA_EN_EL_PARCHE`)

`scripts/testigos_h10_exacto.py` sustituye el criterio débil de H9a por un oráculo de cuatro
cláusulas en `Q(√3)` con `Fraction` y enteros: cruce propio de aristas; borde colineal solapado en
longitud positiva y del mismo sentido; vértice estrictamente dentro del otro; y punto interior
estrictamente dentro del otro. Normaliza ambos polígonos a sentido antihorario. No usa `float`, red
ni reloj.

El oráculo clasifica el par Q/T de H9 como `COLISION_INTERIOR` en ambas direcciones y verifica
`(1/4, 4/5)` dentro de los dos: el tramo colineal `x = 0`, `1/2 ≤ y ≤ 1` delata el solape que un
test de vértices no ve. Sobre el anillo de radio 5 da **132** casos ordenados `SIN_SOLAPE` y
**12 936** pares de aristas con **0** contactos; `area2_z12` vale `[24, 24]`, es única e invariante
bajo giro y traslación.

Pero al aplicarlo al parche de 77 fichas aparecen **2 colisiones**: `(55, 57)` y `(57, 55)`. La
arista `A2` de la ficha 55 contiene a la `B11` de la 57 en el mismo sentido, y `(15, −43/10)` está
estrictamente dentro de ambas; las áreas son iguales en valor absoluto, así que es solape de borde,
no contención. `pairOK` devuelve `true` para ese par porque no hay cruce propio y cada testigo
interior queda fuera del otro: **`pairOK_sound` es falso en este parche**, no sólo indemostrado. El
mismo par de vértices aparece en `isohedral/hatviz`, de la que este repositorio es port fiel; la
causa es la de §8, contornos de metatil que no son la unión de sus hijos.

La pre-registración exigía `SIN_SOLAPE` también en el parche, así que H10 no se declara
`CONFIRMADA`: se registra `h10_oraculo_validado = true`, `h10_confirmada = false` y estado
`REFUTADA_EN_EL_PARCHE` en `EVIDENCIA_H10_EXACTO.json` (`sha256 d9872f01…`). Dos corridas dan el
mismo hash. La completitud del oráculo invoca Jordan para polígonos y **no** está en Lean: es
exacto como cómputo, no un teorema nuevo. El teorema `check tiles = true` sigue siendo cierto como
proposición booleana; lo refutado es su lectura geométrica.

Para el consumidor externo, `scripts/verificar_geometria_b2b.py` (179 líneas en H10, generalizado
en §23) recalcula el anillo y valida `RECIBO_B2B.json`; un byte cambiado da RC 1. El `--self-test`
del kernel lo prueba extremo a extremo en un directorio temporal y sube a **1 693 941** casos
(H11, §23: **1 693 958**).

## 23. `H11`: `pairOK_exacto` en Lean y el recibo que lleva el layout entero

H10 dejó dos deudas: el solape colineal de `(55, 57)` era un cómputo en Python, no un teorema; y el
recibo B2B sólo sabía hablar del anillo de 12 baldosas. H11 cierra las dos sin mover el perímetro
del corpus.

**La deuda de Lean.** `FormalizacionMonotile/Geometria/SeparacionZ2.lean` añade `dot`,
`colSameDirOverlap` y `colSameSideOverlap`; este último multiplica por `oa * ob` para normalizar
fichas de uno y otro sentido. `scripts/generar_p1_exacto.py` genera
`FormalizacionMonotile/Hat/P1_Exacto.lean` —14 849 líneas, 898 011 B— y **comprueba** que su
conjunto de pares colineales es exactamente `{(55,57), (57,55)}`: si el generador cambia de
criterio, sale RC 1. El módulo parte las **5 852** parejas ordenadas en 5 346 con cajas disjuntas
(`pairOK_exacto_of_box`) y 506 con caja solapada (`pairOK_exacto_of_edges`), de las que 504 tienen
`colf = false`; las 2 restantes son los teoremas `exacto_55_57` y `exacto_57_55`, que afirman
`pairOK_exacto … = false`. Los 5 850 `true` se cierran con `decide` sobre `Int`. `pairOK_comm` da la
dirección inversa sin repetir la mitad del trabajo.

`#print axioms` sobre `pairOK_comm`, los dos constructores, los teoremas del parche y `col_55_57`
devuelve siempre `[propext, Classical.choice, Quot.sound]`: el mismo juego que `pairOK`, sin
`sorryAx` ni `native_decide`. **La refutación del parche es ahora un teorema**, y `pairOK_sound`
queda definitivamente falso sobre las 77 fichas de referencia; lo que H11 ofrece en su lugar es
`pairOK_exacto`, que sí las describe.

**La deuda del recibo.** `scripts/verificar_geometria_b2b.py` pasa de 179 a 587 líneas y de
«recuento del anillo» a «layout completo»: el esquema `b2b-layout-v1` embebe los polígonos como
vértices `[a,b,c,d]` de `ℤ[ζ₁₂]` más una escala entera, y el verificador los decodifica a
`Q(√3)²` con la identidad exacta `x = (2a+c) + b√3`, `y = (b+2d) + c√3`, sin denominadores y sin
`float`. Recalcula las cuatro cláusulas de H10 —cajas, cruce propio, borde colineal del mismo lado,
contención estricta— y compara **todos** los campos, incluido un testigo racional.

`scripts/generar_layouts_h11.py` escribe tres layouts y el kernel los sella:

| fichero | contenido | veredicto |
|---|---|---|
| `LAYOUT_ANILLO_Z12.json` / `RECIBO_ANILLO_Z12.json` | 12 baldosas, escala 1 | `SIN_COLISION` |
| `LAYOUT_PARCHE_Z12.json` / `RECIBO_PARCHE_Z12.json` | 77 fichas, escala 2 | `COLISION_DETECTADA` |
| `LAYOUT_LIMPIO_Z12.json` / `RECIBO_LIMPIO_Z12.json` | 76 fichas (sin la 57) | `SIN_COLISION` |

El recibo del parche lleva el testigo `(15, −43/10)` en `[55, 57]` y motivo «borde colineal
compartido con interiores del mismo lado». El del anillo reproduce los recuentos del recibo
anterior (`12 936` pares de aristas, `12 044` podados por `proj1` sola, `0` contactos): el formato
nuevo contiene al viejo, no lo sustituye a ciegas, y `RECIBO_B2B.json` se conserva y se sigue
verificando.

Los tres se validan con `python3 -B scripts/verificar_geometria_b2b.py RECIBO_*.json`, que no
importa nada de este repositorio. El `--self-test` del kernel añade el grupo correspondiente
(11 grupos, **1 693 958** casos; H12 añade la ingesta y deja 12 grupos y 1 693 966, §24): RC 0 para
los tres recibos, RC 0 para el dictamen de colisión del
parche, RC 1 para un byte mutado del anillo y RC 1 para un veredicto manipulado del parche **con el
`sha256` recalculado**, de modo que lo que rechaza no es el hash sino la geometría.

**Lo que no se afirma.** La completitud del criterio sigue invocando Jordan y no está en Lean; el
sub-parche limpio se obtiene retirando una ficha, no recolocándola; y decidir solape de interiores
no decide áreas ni empaquetabilidad. Un motor `float` con `ε` sigue siendo más rápido en mallas
grandes: lo que aquí se compra es que la frontera «toca / no toca» no dependa de `ε`.
## 24. `H12`: el último `native_decide`, el hueco que no era hueco y la puerta de entrada

Tres deudas quedaban tras H11: `Hat.P0` todavía certificaba su parche con `native_decide`; el solape
`(55, 57)` se había refutado pero nadie había buscado si la ficha 57 cabía en otro sitio; y el
layout `b2b-layout-v1` sólo entraba escribiendo vértices en `ℤ[ζ₁₂]` a mano.

**El último `native_decide`.** `P0.lean` pasa de 1 462 líneas y un `native_decide` a 8 941
líneas y **3 242 teoremas** generados por `scripts/generar_p0_hat.py`. La idea es la de H11: no
decidir el parche entero de golpe, sino partir y citar.

| bloque | cardinal | cómo se cierra |
|---|---|---|
| caja envolvente de cada ficha (`bbox_t*`) | 77 | `box_eq_mkP` + 4 `decide` sobre `Q` |
| aristas de cada ficha (`edges_t*`) | 77 | `decide` sobre literales de `Pt` |
| `selfOK` de cada ficha (`self_t*`) | 77 | `decide` |
| parejas con cajas disjuntas (`par_i_j`) | 2 673 | `pairOK_of_boxLitsP … (by decide)` |
| parejas con caja solapada (`par_i_j`) | 253 | `pairOK_of_edgesP … (by decide)` |
| `allOK` por sufijos | 76 | `rw [allOK_cons]` + `simp` |
| `selfs` y `patch_disjoint` | 2 | `simp` |

Cada `decide` ve literales: las cajas y las listas de aristas se calculan **una vez por ficha**, no
dentro de cada uno de los 2 926 productos. `Box` no tiene `DecidableEq`, de ahí `box_eq_mkP`. Y
`set_option maxRecDepth 100000` no es cosmético: sin él Lean agota la pila al normalizar listas de
77 fichas. `lake build` da RC 0 sin warnings y `#print axioms HatP0.patch_disjoint` devuelve
`[propext, Classical.choice, Quot.sound]`: el árbol de `Hat` se queda sin `native_decide`.

De paso se corrigió lo que P0 **afirmaba**. `check` es débil —cajas, cruces propios y testigos, no
interiores—; el docstring decía «interiores disjuntos» y eso es falso en `(55, 57)`, con testigo
racional y con el teorema `pairOK_exacto t55 t57 = false` de H11. El teorema se conserva con su
nombre porque `P3_Interfaz.referencia_p0` lo consume, pero ahora dice lo que prueba.

**El hueco de la ficha 57.** `scripts/resolver_hueco_t57.py` recorre **342 732** candidatos (12 giros
× `[−6, 6]⁴` traslaciones) alrededor del footprint retirado, todo en `ℤ[ζ₁₂]` y `Q(√3)` con `int` y
`Fraction`:

| etapa | cardinal |
|---|---|
| candidatos | 342 732 |
| caja que toca la de la ficha retirada | 13 601 |
| solape positivo con el footprint retirado | 9 617 |
| colocaciones sin colisión con las 76 fichas | 89 |
| de ellas, con contacto de borde | 0 |

Las 89 son todas de giro nulo y **ninguna comparte una arista completa** con el parche; sólo dos
cubren media arista y las 87 restantes, nada. Cada ficha del parche original comparte al menos **6**
aristas completas (mediana 12, máximo 13). El veredicto es `SIN_REINSERCION`: la ficha 57 **sobra**, y el parche limpio se
obtiene retirándola, que es exactamente lo que ya hacía `LAYOUT_LIMPIO_Z12.json`.

La evidencia deja los dos hechos juntos —89 libres y 0 con contacto— para que la cifra grande no se
lea como un arreglo. El layout de 77 fichas con la colocación canónica `(−5, 6, 5, −5)` también se
emite (`RECIBO_H12_77_Z12.json`, `SIN_COLISION`, `sha256` interno `4fcf1747…`), etiquetado como ficha
libre: válido como layout, no como reparación.

**La puerta de entrada.** `scripts/ingestar_layout_b2b.py` convierte dibujos corrientes al esquema
del recibo. `--formato json-vertices` toma listas de polígonos con vértices `[x, y]` (o `{"x","y"}`)
y lee el JSON con `parse_float=str`, de modo que un decimal se convierte en `Fraction` exacta sin
tocar binario. `--formato svg` toma `polygon`/`polyline` y `path` con `M L H V Z` absolutos; rechaza
`transform`, comandos relativos y curvas, porque transformar en silencio sería certificar un dibujo
distinto del dibujo. La escala es el mínimo común múltiplo de los denominadores: un vértice `(x, y)`
se guarda como `[s·x, 0, 0, s·y]` y decodifica a `2s·(x, y)`.

`EJEMPLO_INGESTA_VERTICES.json` (dos triángulos con medios) produce `LAYOUT_INGESTA_B2B.json` y
`RECIBO_INGESTA_B2B.json` (`SIN_COLISION`, `sha256` interno `781963e5…`). El flujo se cierra con
`--verificar`: recalcula desde la entrada y compara bytes; un byte cambiado en el recibo da RC 1.

**Cierre.** `lake build` RC 0, 0 warnings; el self-test del kernel cierra H12 con **12 grupos y
1 693 966 casos**, con un grupo nuevo que hace ingesta JSON → recibo → verificación → mutación,
ejercita el SVG (incluido `M 20 0 H 21 V 1 Z`) y rechaza un `path` relativo. El índice progresivo y
`EVIDENCIA_ESTADO.json` se resellan con los artefactos nuevos. H13 lo lleva a **13 grupos / 1 693 977
casos**.

**Lo que no se afirma.** La búsqueda de la ficha 57 decide una ventana de traslaciones, no todo `ℤ⁴`.
El criterio de «reinserción con contacto» se decidió en H12 —y se publica junto al criterio débil
para que la diferencia sea auditable—. La ingesta sólo admite coordenadas racionales puras, y el SVG
no admite transformaciones ni curvas.

## 25. `H13`: las 77 fichas sin colisión, el área exacta y el paquete B2B

H12 había dejado el layout de 77 fichas con la ficha 57 reinsertada en una posición `SIN_COLISION`
pero **sin contacto de borde**: válido como layout, no como reparación. H13 formaliza exactamente ese
hecho, sin convertirlo en otro.

**El certificado.** `FormalizacionMonotile/Hat/P1_Reparado.lean` (8 930 líneas, generado por
`scripts/generar_p1_reparado.py`) demuestra `pairOK_exacto = true` para las 2 926 parejas no
ordenadas —5 852 ordenadas— de las 77 fichas. Las 76 fichas que no son la 57 son alias
definicionales de `Hat.P0`, así que sus 2 850 parejas citan los teoremas de P0 y no se vuelven a
decidir. Lo nuevo es sólo la ficha 57:

| bloque | cardinal |
|---|---|
| cajas, aristas y `selfOK` por ficha | 77 + 77 + 77 |
| área, signo y `areaOK` por ficha | 154 + 77 |
| parejas con caja solapada: borde y `pairOK` | 250 + 250 |
| parejas con cajas disjuntas | 2 676 |
| `exacto_i_j`, sufijos y agregados | 2 926 + 77 + 3 |

La traslación es `Δ = (−5, 6, 5, −5)` en `ℤ[ζ₁₂]`, es decir `(−65, 78, −52, 65)` en la escala de
P0. Como la componente `c` no es nula, los vértices salen del retículo entero de `P1_Kernel` y
entran en `Q(√3)²`: por eso el certificado vive en `Hat.P0`, con la misma aritmética exacta y sin
`native_decide`. `#print axioms HatP1R.parche_reparado` devuelve
`[propext, Classical.choice, Quot.sound]`; `parche_area` sólo depende de `propext`.

**El área.** Cada ficha tiene un teorema literal `area2 t_i.verts = ⟨0, ±10816⟩`, y
`parche_area` demuestra que las 77 tienen el mismo valor absoluto, `10816·√3`. En la reescala entera
de `P1_Kernel` (`X = 2·x_u`, `Y = 2·y_v`) ese mismo invariante vale **43 264**; las dos cifras son el
mismo hecho en unidades distintas. El área igual **no** sustituye a Jordan: la no-contención se
certifica con los testigos de `pairOK_exacto`, punto a punto, no por monotonía del área.

**El paquete.** `scripts/ingestar_layout_b2b.py --paquete-b2b` toma un layout ya codificado y emite
exactamente cuatro ficheros:

```bash
python3 -B scripts/ingestar_layout_b2b.py --paquete-b2b \
    --entrada LAYOUT_H12_77_Z12.json --caso h13-parche-reparado-77 \
    --salida-dir PAQUETE_B2B
```

| fichero | para qué |
|---|---|
| `recibo_layout.json` | layout + veredicto + `sha256` recalculado desde `poligonos` |
| `verificar_geometria_b2b.py` | verificador autónomo, sin imports del repositorio |
| `DICTAMEN_GEOMETRICO.md` | veredicto, conteos, cláusulas y límites |
| `MANIFIESTO_SHA256.txt` | hashes de los otros tres, con nombres relativos |

El paquete no filtra rutas absolutas ni usa reloj: dos ejecuciones dan bytes idénticos. El recibo del
layout reparado tiene `sha256 803e27d7…`, `SIN_COLISION`, 77 polígonos, 5 852 pares y 1 963
contactos de aristas. Un byte mutado en el recibo da RC 1 en el verificador empaquetado.

**Cierre.** `lake build` RC 0, 0 warnings. El self-test del kernel pasa a **13 grupos / 1 693 977
casos**, con un grupo que genera el paquete dos veces, compara los cuatro ficheros, valida el
manifiesto, ejecuta el verificador y muta el recibo. El índice se reemite con **14 módulos y 35
teoremas** con axiomas preguntados a Lean (los tres de `P1_Reparado` incluidos) y raíz Merkle
`bce30eb1…`; `estado.py` se resella con el módulo y el generador nuevos.

**Lo que no se afirma.** El layout es **sin colisión**, no edge-to-edge; la ficha 57 flota. El área
igual no implica interiores disjuntos sin Jordan. El paquete certifica las cuatro cláusulas del
esquema B2B, no una disjunción métrica de interiores para polígonos no convexos.

## 26. `H14`: encaje por arista de la ficha 57, el entero de enrollamiento y la holgura exacta

H13 demostró que el parche de 77 no colisiona, pero dejó la ficha 57 flotando (`SIN_REINSERCION`) y
un `inside` booleano. H14 cierra esas dos fronteras y añade al paquete B2B la decisión métrica que
faltaba.

**El encaje que H12 no encontró.** `scripts/buscar_encaje_arista_t57.py` busca aristas **frontera
expuestas** (160 en 38 fichas), prueba las 24 orientaciones del grupo dihedral y la traslación que
las hace coincidir: 2 427 candidatos, 190 con solape positivo del hueco y **5 encajes** que pasan el
oráculo de cuatro cláusulas. El mejor es `ref0` (reflexión, `T = [14, −6, −17, 1]`), con **4 aristas
completas** compartidas con la ficha 62; la mejor alternativa sólo con rotación (`rot6`) tiene 1.
`--adoptar` escribe `LAYOUT_H14_77_Z12.json` con procedencia sellada y `--verificar` recalcula
evidencia y derivación sin red ni reloj. El layout da `SIN_COLISION`, 5 852 pares y 1 988 contactos.

**El entero, no el `Bool`.** `winding2Z12` vive en `Geometria/SeparacionZ2.lean` y
`scripts/generar_p1_interiores.py` emite `FormalizacionMonotile/Hat/P1_Interiores.lean` (239 líneas,
generado). Certifica `HatP1I.winding_self` (67 testigos con `+1`, 10 con `−1`) y
`HatP1I.winding_disjoint` (los 5 852 pares ordenados dan `0`), con
`[propext, Classical.choice, Quot.sound]`. Se ejecuta sobre el parche entero de `P1_Kernel`, no
sobre el layout H14: la ficha 57 de H12/H14 tiene `c ≠ 0` y sale de `2ℤ[ζ₁₂]`. Y `winding = 0`
**no** significa «fuera»: faltan Jordan y simplicidad; lo certificado es el valor del entero.

**Holgura y revisiones.** `verificar_geometria_b2b.py --holgura-minima NUM/DEN` calcula la distancia
mínima exacta al cuadrado entre fronteras en `Q(√3)` y la expresa en unidades de diseño. Distingue
`SIN_COLISION`, `HOLGURA_INSUFICIENTE` y `COLISION_DETECTADA`; un contacto da holgura 0, así que el
parche H14 es `HOLGURA_INSUFICIENTE` para cualquier umbral positivo. Sin la opción, el payload y el
veredicto son los de H9–H13 byte a byte. `--comparar-contra BASE.json` emite un recibo
`b2b-comparacion-v1` que embebe ambas revisiones, con `sha256_layout`, `cambios` exactos y `area2`
por lado; v1→v2 da `cambios = [57]` y el mismo `area2 = 308√3`.

**Cierre.** `lake build` RC 0 y 0 warnings (32 trabajos). El self-test del kernel pasa a **14 grupos
/ 1 693 997 casos**, con holgura que pasa y falla, contacto, diff vacío y mutaciones de 1 byte en los
recibos nuevos. El índice se reemite con **15 módulos / 39 teoremas** y `estado.py` resella 46 artefactos.

**Lo que no se afirma.** El encaje es el mejor de la ventana explorada, no un óptimo global. La
holgura mide fronteras, no interiores de polígonos no convexos. El paquete certifica las cuatro
cláusulas B2B, no una disjunción métrica de interiores.

## 27. `H15`: la topología del layout de 77 fichas, certificada término a término

H14 dejó el layout de 77 fichas con el encaje de la 57 por arista, 5 852 pares separados y una
holgura exacta, pero ninguna de esas piezas decía **qué forma tiene** el layout. H15 construye el
2-complejo celular en `ℤ[ζ₁₂]` y lo certifica en Lean, y lleva `(V, E, F, χ, componentes)` al
paquete B2B con un flag que no toca ninguna salida anterior.

**El complejo.** `scripts/generar_topologia_z12.py` decodifica cada layout a puntos enteros (escala
26) y **subdivide toda arista original por los vértices que caen estrictamente dentro**. El layout
no es edge-to-edge, así que sin subdividir `E` contaría tramos, no aristas:

| layout | V | E | F | χ | frontera | ciclos | T-junctions |
|---|---|---|---|---|---|---|---|
| H14 (ficha 57 = `ref0`) | 526 | 603 | 77 | **0** | 167 | 157 + 10 | 38 |
| H14 sin la ficha 57 | 519 | 594 | 76 | 1 | 163 | 163 | 37 |
| H15 (ficha 57 = `rot6`) | 530 | 606 | 77 | **1** | 174 | 174 | 37 |

Dos hallazgos que el recibo B2B no decía y ahora son teorema: el layout H14 **no es edge-to-edge**
(38 vértices dentro de la arista de otra ficha) y **no es un disco**: `V + F = E`, `χ = 0`, con dos
componentes de frontera (157 aristas exteriores y 10 del hueco de área sombra 16). Es un **anillo**.
La reparación `rot6` sí da `χ = 1` con una sola frontera, pero sólo 1 contacto con la ficha 62; con
`ref0` (4 aristas completas) el disco es imposible en esta familia. H15 no elige en silencio:
certifica el anillo de H14 en `TopologiaH14` y el disco de `rot6` en `TopologiaH15`.

**Qué certifica cada módulo** (mismo guion, `decide` sobre tablas literales): `V_eq`, `E_eq`,
`F_eq`; `coords_nodup` (monotonía estricta, no `Nodup` cuadrático); `incidencias_histograma`;
`incidencia_acotada` (toda arista 1 o 2); `euler` en forma `V + F = E + χ`; `frontera_exacta`;
`ciclo1_simple`/`ciclo2_simple`/`ciclos_disjuntos` (o `ciclo2_vacio` si hay una sola frontera);
`cadenas_conteo` (`Σ |∂f| = 77·13 + T`); `conexo` con árbol BFS explícito (`padre_hechos`);
`dual_conexo`; `tj_sonoras`. Axiomas `[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0
`native_decide`. Compilan en **85 s** y **70 s** con `lake build` secuencial.

**Coste del kernel, medido.** El primer diseño era inviable: `Nodup` sobre 526 `(Nat × Nat)` pasó de
12 minutos y `List.range` ni siquiera reduce (`maxRecDepth`). `Topologia/Base.lean` aporta `iota`
(recursión estructural), `crecientePP` + `nodup_of_crecientePP`, `cadena_de_padre` con niveles BFS,
y `histograma` con sus lemas de concatenación: la tabla de incidencias se certifica **una vez** y
después es una lectura. Las coordenadas se emiten en unidades de 26 y desplazadas a un marco no
negativo (`MX`, `MY` en `Int`); `coordDe` las devuelve a `Pt`, así que `onSeg` sigue siendo la
geometría exacta de `SeparacionZ2`.

**El flag `--topologia`.** `verificar_geometria_b2b.py` e `ingestar_layout_b2b.py` añaden al recibo
`{"V": 526, "E": 603, "F": 77, "chi": 0, "ciclos": [157, 10], "componentes": 1,
"componentes_dual": 1, "componentes_frontera": 2, "frontera": 167, "t_junctions": 38}`. Tres
garantías verificadas: sin el flag la salida es
**byte a byte** la de `HEAD` (layout, `recibo_layout.json` y `DICTAMEN_GEOMETRICO.md`; `cmp`
idéntico); dos corridas con el flag son idénticas; un byte mutado en el recibo da **RC 1**. El
self-test gana `prueba_topologia`: disco (`V=6, E=7, F=2, χ=1`), anillo 3×3 sin centro
(`V=16, E=24, F=8, χ=0`, ciclos `[12, 4]`), islas (`V=8, E=8, F=2, χ=2`), la identidad de Euler en
cada caso, ausencia de la clave sin el flag, rechazo de vértice fuera de rejilla y mutación de 1
byte: **15 grupos / 1 694 010 casos**, RC 0.

**Cierre.** `lake build` RC 0 y 0 warnings; índice reemitido con los cuatro módulos nuevos;
`estado.py` resellado; los verificadores de H9–H14 y `generar_p1_h14_edge.py --verificar` siguen en
RC 0; `LAYOUT_H15_77_Z12.json` da `SIN_COLISION` con 1 970 contactos.

**Lo que no se afirma.** `χ` y el número de componentes son **invariantes combinatorios** del
complejo subdividido que construimos, no un teorema de clasificación de superficies: «anillo» es la
lectura de `(χ = 0, dos fronteras, 1-esqueleto y dual conexos)`, no `H₁ ≅ ℤ`. La subdivisión es
nuestra; el complejo no es el pegado literal de las fichas. `conexo` es conectividad del
1-esqueleto, no del espacio subyacente; `dual_conexo` usa adyacencia por arista compartida. Nada de
esto decide si el layout es físicamente fabricable.

## 28. `H16`: homología entera, ley de pegado y una corona de 101 fichas

H15 contaba `V`, `E`, `F` y `χ`. H16 cierra lo que ese conteo no decide: **qué grupos de
homología** tiene el complejo y **cómo cambia χ al pegar o rellenar**. Añade tres piezas
independientes y una cuarta que las usa: la homología exacta sobre `ℤ`, las leyes de pegado en Lean,
una corona de 101 fichas certificada, y el flag `--homologia` en el paquete B2B.

**`H16_1` — homología celular exacta.** `scripts/homologia_z12.py` construye el mismo 2-complejo
subdividido de H15 y define, sobre `C₂ = ℤ^F`, `C₁ = ℤ^E`, `C₀ = ℤ^V`,

```
∂₁(e = (a,b)) = (+1)·b + (−1)·a
∂₂(f)        = suma de las aristas de f con +1 si el recorrido va de menor a mayor y −1 al revés
```

con lo que `∂₁∘∂₂ = 0` es una identidad telescópica sobre enteros, comprobada columna a columna.
Los rangos se calculan por **eliminación entera sin divisiones (Bareiss)** sobre `int`, así que el
rango es a la vez el de `ℚ` y el de `ℤ`; no hay `float` ni red. De ahí

```
β₀ = V − rango(∂₁)          β₁ = (E − rango(∂₁)) − rango(∂₂)          β₂ = F − rango(∂₂)
Euler–Poincaré:  β₀ − β₁ + β₂ = V − E + F = χ
```

La torsión de `H₁`/`H₂` se certifica con un **menor `F×F` de `∂₂` de determinante `±1`**, construido
con un árbol BFS del grafo dual (triangular con diagonal `±1`). Si el árbol no existe o una arista
no incide exactamente en dos caras, el campo es `torsion_libre = false` y no se afirma nada más.

**`H16_2` — las leyes de pegado, en Lean.** `TopologiaH16.lean` demuestra, en `Int` para que la
resta no trunque:

| teorema | qué dice |
|---|---|
| `chi_pegado` | `χ(KA ∪ KB) = χ(KA) + χ(KB) − χ(S)` por inclusión-exclusión de los conteos |
| `chi_cadena` | una cadena simple de `k` aristas tiene `χ = 1` |
| `chi_pegado_cadena` | pegar por una cadena de `k` aristas: `χ(KA ∪ KB) = χ(KA) + χ(KB) − 1` |
| `frontera_pegado` | `|∂(KA ∪ KB)| = |∂KA| + |∂KB| − 2k`: cada arista compartida pasa de incidencia 1 a 2 |
| `chi_cerrar_cavidad` | rellenar un hueco con una cara, sin añadir vértices ni aristas, **sube** `χ` en 1 |
| `chi_abrir_cavidad` | quitar esa cara lo **baja** en 1 |
| `testigo_rombo` | dos triángulos pegados por una arista dan `V=4, E=5, F=2`, `χ = 1+1−1 = 1` |

Una corrección honesta del enunciado del plan: *cerrar* la cavidad (rellenarla) **suma** 1 a `χ`; el
caso H14 → H15 lo confirma (anillo `χ=0` + cara de relleno = disco `χ=1`). La dirección «baja 1»
corresponde a *abrir* la cavidad. Axiomas `[propext, Quot.sound]`; 0 `sorry`, 0 `native_decide`.

**`H16_2b` — la corona de 101 fichas.** `scripts/generar_corona_z12.py` crece el layout H14 hacia
fuera pegando fichas de una en una a una arista **original** del ciclo exterior (resolviendo las
sub-aristas que crean las T-junctions), prohibiendo coincidencias de vértices fuera de los extremos
compartidos y vértices dentro de aristas. Conserva el anillo y añade 24 fichas hasta 101:

| layout | V | E | F | χ | frontera | ciclos | T | β |
|---|---|---|---|---|---|---|---|---|
| H14 (referencia) | 526 | 603 | 77 | 0 | 167 | 157 + 10 | 38 | (1,1,0) |
| corona H16 | **790** | **891** | **101** | **0** | **431** | **421 + 10** | 38 | **(1,1,0)** |

`LAYOUT_CORONA_Z12.json` (una línea, sellado) da `SIN_COLISION` sobre 10 100 pares, 0 solapes
interiores y prefijo exacto H14. `CoronaH16.lean` (3 522 líneas, generado) certifica con `decide`
`V_eq`, `E_eq`, `F_eq`, `coords_nodup`, `incidencias_histograma`, `incidencia_acotada`,
`euler` (`V + F = E + χ`), `frontera_exacta`, `ciclo1_simple`/`ciclo2_simple`/`ciclos_disjuntos`,
`cadenas_conteo`, `conexo`, `dual_conexo` y `tj_sonoras`; 0 warnings, axiomas
`[propext, Classical.choice, Quot.sound]`. El coste del kernel se domina con el `Mapa` (BST) de
`Base.lean`: compila en **≈51 s** de pared frente a los más de 18 minutos del diseño con listas.

**`H16_3` — `--homologia` en el paquete B2B.** `verificar_geometria_b2b.py --layout ... --homologia`
añade al payload

```json
{"homologia": {"betti": [1, 1, 0], "borde_borde_cero": true, "componentes": 1,
               "euler_poincare": true, "torsion_libre": true}}
```

y, si el layout trae un bloque `homologia` sellado, **lo recalcula y exige que coincida clave por
clave**. Tres garantías verificadas: sin el flag la salida por defecto es **byte a byte** la de
`030702a` en los 8 layouts (`cmp` idéntico); un layout válido con `--homologia` da RC 0; un byte
mutado (coordenada que provoca colisión, o el propio `betti` almacenado) da **RC 1**.

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` y
`generar_corona_z12.py --verificar` RC 0; `indice_progresivo.py` reemitido con **21 módulos y 92
teoremas** con axiomas; `estado.py` resella **56 artefactos**; `kernel_separacion_exacta.py
--self-test` RC 0 con **16 grupos / 1 694 026 casos** (incluye `prueba_homologia`).

**Lo que no se afirma.** Los Betti son los del **complejo subdividido que construimos**, no los del
espacio físico ni los del pegado literal de las fichas. `torsion_libre = true` sólo se certifica con
dual conexo y un menor unimodular; en un layout con islas el campo es `false` y el self-test lo exige
así. La corona **no** es un disco: conserva el anillo, `χ=0` y dos fronteras. La ley de pegado es
aritmética exacta sobre los conteos del pushout; no construye el cociente de tipos ni prueba que un
layout concreto se descomponga por una cadena dada — eso lo certifica el generador sobre las tablas
literales. Nada de esto decide fabricabilidad.

## 29. `H17`: el generador de `H₁`, su cociclo dual y Stokes discreto

H16 dio los **números** de Betti. H17 da el paso dual: un **generador explícito** del ciclo que
sostiene `H₁`, un **cociclo** que lo detecta, y un **criterio de obstrucción** que impide rellenarlo.
Tres piezas: los generadores en Python, el certificado en Lean y el flag `--ciclos-homologia`.

**`H17_1` — generadores y cociclo dual.** `scripts/homologia_z12.py` amplía la homología de H16 con
`generadores(polys)`. Sobre el mismo 2-complejo subdividido:

```
z_ext, z_int  = las dos componentes de frontera como 1-cadenas orientadas (±1)
z_gen         = z_int (el ciclo de la cavidad de 10 aristas) cuando β₁ = 1
alpha         = cociclo del rayo horizontal desde un punto interior de la cavidad
```

Las caras se orientan todas en sentido **horario** (`signo = −1` si el área doblada es positiva) para
que `∂₂(1_F)` —la suma de las caras con sus signos— sea una 2-cadena con borde. Los resultados,
todos en `int`/`Fraction` y sin `float`:

| layout | β₁ | `∂₂(1_F)` | `σ` | `⟨α,z_gen⟩` | `⟨α,z_ext⟩` | winding int/ext | rellenable |
|---|---|---|---|---|---|---|---|
| H14 (anillo) | 1 | `z_ext + z_int` | `+1` | `1` | `−1` | `+1 / 0` | no |
| corona H16 | 1 | `z_ext + z_int` | `+1` | `1` | `−1` | `+1 / 0` | no |
| H15 (disco) | 0 | `z_ext` | — | — | — | — | **sí** |
| H14\{57} (disco) | 0 | `z_ext` | — | — | — | — | **sí** |

`alpha` tiene **7 entradas `±1`** en el anillo H14 y el generador **10 aristas**. El enrollamiento
`winding` del ciclo interior vale `+1` en un punto interior de la cavidad y `0` en uno exterior: el
cociclo es exactamente la forma de intersección con un rayo, y por eso su periodo es entero.

**`H17_2` — pairing, Stokes y obstrucción en Lean.** `CohomologiaH17.lean` (240 líneas, generado)
representa una 1-cadena como lista **dispersa** `List (Nat × Int)` de pares `(arista, coeficiente)`.
Define `punto α z = Σ x · coef z i`, donde `coef` suma *todas* las apariciones de la arista; así el
pairing se distribuye sobre la concatenación sin exigir orden ni fusión de índices. `comb` es la
concatenación de las filas escaladas por los coeficientes `w`, y `delta α filas` da el coborde.

| teorema | qué dice |
|---|---|
| `punto_append`, `punto_escala` | bilinealidad del pairing |
| `stokes` | `⟨α, ∂₂w⟩ = ⟨δ¹α, w⟩` — la versión discreta de `∫_M dβ = ∫_∂M β` |
| `obstruccion` | `δ¹α = 0` y `⟨α,z⟩ ≠ 0` ⇒ `¬ ∃ w, ∂₂w = z` |
| `delta_cero` | `δ¹α = 0` sobre las 77 caras del anillo H14, por `decide` |
| `periodo`, `periodo_ext`, `periodo_int` | `⟨α,z_gen⟩ = 1`, `⟨α,z_ext⟩ = −1`, `⟨α,z_int⟩ = 1` |
| `no_relleno` | `¬ ∃ w, comb filas w = z_gen`: la cavidad no se rellena |

Axiomas: `punto_append`, `stokes`, `obstruccion` y `no_relleno` usan `[propext, Quot.sound]`;
`punto_escala` sólo `[propext]`; los cuatro `decide` (`delta_cero`, `periodo`, `periodo_ext`,
`periodo_int`) no usan ninguno. 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`. El módulo
compila en **≈9,4 s** de pared y `lake build` da RC 0 con 0 warnings.

**`H17_3` — `--ciclos-homologia` en el paquete B2B.** `verificar_geometria_b2b.py --layout L
--ciclos-homologia` añade el bloque `ciclos_homologia` (15 claves) con `z_ext`, `z_int`, `z_gen`,
`alpha`, `sigma`, `periodo`, `periodo_ext`, el enrollamiento y la identidad de borde. Comprueba
`∂₁(z_gen) = 0`, `δ¹(α) = 0`, `⟨α,z_gen⟩ = 1` y `∂₂(1_F) = z_ext + σ·z_int` (o `= z_ext` en un
disco). Sin el flag la salida es **byte a byte** la de `0905522` en los 8 layouts y en los modos
`--topologia`/`--homologia` (`cmp` idéntico); un layout con el bloque sellado se recalcula y se exige
igual clave por clave. Mutar **un byte** de `alpha`, `z_gen` o `borde_total` da **RC 1**.

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py` reemitido con **22 módulos y 101 teoremas** con axiomas; `estado.py` resella
los artefactos; `kernel_separacion_exacta.py --self-test` RC 0 con **17 grupos / 1 694 043 casos**
(incluye el nuevo `prueba_ciclos_homologia`).

**Lo que no se afirma.** `stokes` y `obstruccion` son álgebra exacta sobre listas: no construyen el
complejo como cociente de tipos ni prueban que las tablas correspondan al layout — eso lo certifica
el generador y el verificador de Python. El certificado Lean es un testigo concreto del **anillo
H14**; los discos (H15 y H14\{57}) se certifican como rellenables en Python, no en Lean. El
enrollamiento se calcula sobre las coordenadas proyectadas del complejo subdividido, no sobre el
espacio físico. Nada de esto decide fabricabilidad.

## 30. `H18`: Green discreto, áreas exactas en `ℤ[√3]` e invariancia de clase

H17 dejó tres límites honestos: el área física no estaba certificada, la obstrucción hablaba de
**igualdad de listas** y no de clase de homología, y el paquete B2B no comprobaba área ni Green.
H18 los cierra en tres piezas: la forma de área en Python, la invariancia de clase en Lean y el flag
`--area-green`.

**`H18_1` — Green discreto y área exacta en `ℤ[√3]`.** El punto físico es `a + c·ζ₆`, con
`ζ₆ = ζ₁₂² = ½ + (√3/2)i`. En la rejilla afín `(X, Y) = (2a + c, c)` se define la forma

```
Q(u, v) = a_u·c_v − a_v·c_u,     S(f) = Σ_i (X_i·Y_{i+1} − X_{i+1}·Y_i)
```

`S(f)` es el área doblada con signo de la cara y la identidad física es **`2A = (√3/4)·S`**. Por eso
el área física doblada se guarda como el par **`(0, S/4)`** de `ℤ[√3]`. `scripts/homologia_z12.py`
añade `prod_cruzado`, `area_forma`, `doble_area`, `area_cadena`, `cota_cavidad` y `area_green`; el
`--self-test` comprueba en los cuatro layouts la identidad de Green y la cota de cavidad.

| layout | `S_suma_caras` | `S_borde` | `green` | `S_ext` | `S_int` | `2A_borde` | `2A_cavidad` | cota |
|---|---|---|---|---|---|---|---|---|
| H14 (anillo) | −4928 | −4928 | sí | −4960 | +32 | `(0,−1232)` | `(0,8)` | sí |
| corona H16 | −6464 | −6464 | sí | −6496 | +32 | `(0,−1616)` | `(0,8)` | sí |
| H15 (disco) | −4928 | −4928 | sí | — | — | `(0,−1232)` | — | — |
| H14\{57} (disco) | −4864 | −4864 | sí | — | — | `(0,−1216)` | — | — |

El área se conserva: `77·16√3 = 1232√3`, `101·16√3 = 1616√3`, `76·16√3 = 1216√3`; la ficha mide
`2A = 16√3` y la cavidad `2A = 8√3`, luego `0 < 2A(cavidad) < 2A(ficha)`. En los anillos se cumple
además `S_borde = S_ext + S_int` (`−4960 + 32 = −4928`). Todo es `int`: cero `float`, cero red.

**`H18_2` — invariancia de clase en Lean.** `InvarianciaH18.lean` (295 líneas, generado por
`generar_topologia_z12.py`) sube de la igualdad de listas a la clase de homología:

| teorema | qué dice |
|---|---|
| `invariancia` | si `δ¹α = 0`, `⟨α, z + ∂₂w⟩ = ⟨α, z⟩`: el pairing está bien definido en `H¹ × H₁` |
| `obstruccion_clase` | `δ¹α = 0` y `⟨α,z⟩ ≠ 0` ⇒ `¬ EsBorde z` (existe 2-cadena con los mismos coeficientes) |
| `relleno_de_borde` | un relleno explícito `borde filas w = z` demuestra `EsBorde z` |
| `Corona.no_relleno` | la cavidad de 101 fichas no se rellena (`δ¹α = 0`, `⟨α,z_gen⟩ = 1`) |
| `H15.relleno` | el disco de H15 se rellena (`borde filas 1_F = z_ext`) |
| `H14Sin57.relleno` | `LAYOUT_LIMPIO_Z12` (H14 sin la ficha 57) se rellena |

La pieza técnica es la normalización: `sumaAux` fusiona listas dispersas con **combustible**
(`xs.length + ys.length`), y `borde` casa solo sobre `filas` con un `match` anidado sobre `w`. Así el
kernel reduce `borde`/`suma` por recursión estructural y `decide` certifica las igualdades concretas
sin `WellFounded.fix` ni `native_decide`. Axiomas: los seis teoremas principales usan
`[propext, Quot.sound]`; ningún `sorry`, `admit`, `axiom` propio ni `native_decide`. El módulo
compila en **23 s** (48 jobs, 0 warnings) y los tres certificados concretos son autónomos.

**`H18_3` — `--area-green` en el paquete B2B.** `verificar_geometria_b2b.py --layout L
--area-green` añade el bloque `area_green` con `S_caras`, `S_suma_caras`, `S_borde`, `green`,
`doble_caras`, `doble_borde`, `anillo` y, en un anillo, `S_ext`, `S_int`, `doble_ext`, `doble_int`
y `cota_cavidad`. Sin el flag la salida es **byte a byte** la de `40b4835` en los 4 layouts y en los
modos `--topologia`/`--homologia`/`--ciclos-homologia` (`cmp` idéntico, 16 combinaciones). El bloque
sellado se recalcula y se exige igual clave por clave; mutar `S_borde` y resellar da **RC 1**.

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`homologia_z12.py --self-test` RC 0; `kernel_separacion_exacta.py --self-test` RC 0 con **17 grupos /
1 694 043 casos**; `indice_progresivo.py` reemitido con **23 módulos y 107 teoremas** con axiomas
(22 importados por la raíz); `estado.py` resella **58 artefactos**.

**Lo que no se afirma.** La identidad `2A = (√3/4)·S` es exacta para la incrustación afín
`a + c·ζ₆`; no demuestra que el layout enumere el mosaico Spectre ni que el área física medida sea la
del material. El certificado Lean son testigos concretos de tres layouts, no un teorema sobre todo
polígono: la correspondencia tabla↔dibujo la certifican el generador y el verificador de Python.
Green se calcula sobre el complejo subdividido proyectado. Nada de esto decide fabricabilidad.

## 31. `H19`: simetría `D₁₂` exacta, cuantización modular y obstrucción aritmética

H18 midió el área y certificó Green. H19 añade una obstrucción **independiente de la homología**: la
divisibilidad del área. La ficha mide `S = ±64`; la cavidad de los anillos mide `S_int = +32`, media
ficha, que no es múltiplo de `64`. Ningún número entero de fichas puede rellenarla, aunque la
homología ya lo impidiera por otra vía.

**`H19_1` — `D₁₂` como matrices enteras en `homologia_z12.py`.** Sobre
`ℤ[ζ₁₂] ≅ ℤ[x]/(x⁴ − x² + 1)` en la base `(1, ζ, ζ², ζ³)` se construyen `MAT_R` (multiplicar por
`ζ`) y `MAT_S` (conjugación `ζ ↦ ζ⁻¹`); `elementos_d12()` cierra el grupo: **orden 24**,
`R¹² = 1`, `S² = 1`, `S R S = R⁻¹`, y las 24 matrices tienen `det₄ = +1`. La lectura física es su
carta `2×2` sobre `L = ℤ + ℤζ₆`: **12** matrices fijan `L` (`det = ±1`) y **12** llevan `L` al cosete
`ζL`. Los generadores de la carta son `giro2 = ((0,−1),(1,1))` (`det = +1`) y
`reflejo2 = ((1,1),(0,−1))` (`det = −1`). `area_simetria()` comprueba con `int`, sin red ni reloj,
`S(g·P) = det(g)·S(P)` para las 24 matrices y todas las caras.

| layout | caras `F` | comprobaciones | `|S_cara|` | `S_borde` | `S_borde mod 64` | `S_int` | `S_int mod 64` |
|---|---|---|---|---|---|---|---|
| H14 (anillo) | 77 | 1848 | 64 | −4928 | 0 | +32 | 32 |
| corona H16 | 101 | 2424 | 64 | −6464 | 0 | +32 | 32 |
| H15 (disco) | 77 | 1848 | 64 | −4928 | 0 | — | — |
| H14\{57} (disco) | 76 | 1824 | 64 | −4864 | 0 | — | — |

**`H19_2` — obstrucción aritmética en Lean.** `SimetriaAreaH19.lean` (194 líneas, generado por
`generar_topologia_z12.py`) define `AreaCuantizada S := 64 ∣ S` y prueba:

| teorema | qué dice |
|---|---|
| `area_cuantizada_cavidad` | si `S_borde = S_ext + σ·S_int` con `S_borde, S_ext` múltiplos de 64 y `σ = ±1`, entonces `64 ∣ S_int` |
| `no_relleno_modular_cavidad_32` | `¬ 64 ∣ 32` |
| `cavidad_h14_es_media` / `cavidad_corona_es_media` | de la ley del borde se deduce `S_int = ±32` |
| `no_relleno_cavidad_h14` / `no_relleno_cavidad_corona` | ninguna cavidad `±32` admite relleno entero, por área |
| `cuantizada_h14` / `cuantizada_corona` / `cuantizada_limpio` | `−4928`, `−6464`, `−4864` son múltiplos exactos de 64 |
| `det_giro2` / `det_reflejo2` | `det₂ = +1` (giro) y `−1` (reflexión) en la carta física |

Axiomas: los teoremas principales usan solo `[propext]`; `det_giro2` y `det_reflejo2` no dependen de
ningún axioma. Cero `sorry`, cero `admit`, cero `axiom` propio y cero `native_decide`. `lake build`
RC 0, 50 jobs, 0 warnings.

**`H19_3` — `--simetria-modular` en el paquete B2B.** `verificar_geometria_b2b.py --layout L
--simetria-modular` añade el bloque `simetria_modular` (orden, clausura, relaciones, reparto 12/12,
determinantes de carta, `giro2`/`reflejo2`, caras, comprobaciones, `S_caras_abs`, `S_borde`,
`S_borde_mod64`, `cuantizada_borde`, `S_int`, `S_int_mod64`). Sin el flag la salida es **byte a byte**
la de `6ec0977` en los 4 layouts y las **16 combinaciones** de `--topologia`/`--homologia`/
`--ciclos-homologia`/`--area-green` (64 ejecuciones `cmp` idénticas). El bloque sellado se recalcula y
se exige igual clave por clave; mutar un byte da **RC 1**.

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`homologia_z12.py --self-test` RC 0; `kernel_separacion_exacta.py --self-test` RC 0 con **17 grupos /
1 694 043 casos**; `indice_progresivo.py` reemitido con **24 módulos y 115 teoremas** con axiomas
(23 importados por la raíz); `estado.py` resella **59 artefactos**.

**Lo que no se afirma.** `D₁₂` (orden 24) es un subgrupo de `GL₄(ℤ)`, **no** el grupo de Galois de
`ℤ[ζ₁₂]` (que tiene orden 4): H19 certifica la acción elegida y su carta física, no «todo»
automorfismo. Las 24 matrices tienen `det₄ = +1`; el signo `±1` es el de la carta `2×2` sobre `L`.
El certificado Lean cubre cuantización y cavidades concretas (`±32`) y los dos determinantes de la
carta, no enumera las 24 matrices (eso lo hace Python). Nada de esto decide fabricabilidad ni el
área física del material.

## 32. `H20`: `Gal(ℚ(ζ₁₂)/ℚ) ≅ C₂ × C₂`, la normalización de `D₁₂` y la isometría exacta en `ℤ[√3]`

H19 fijó **una** acción de `D₁₂` sobre `ℤ[ζ₁₂]` y midió su efecto en el área. H20 responde la
pregunta que quedaba abierta en su frontera de confianza: ¿cuál es el grupo de automorfismos
**natural** del anillo, cuánto se solapa con `D₁₂` y qué grupo generan juntos? La respuesta no es la
ingenua. `Gal(ℚ(ζ₁₂)/ℚ)` tiene orden **4**; su intersección con `D₁₂` (orden 24) es exactamente
`{σ₁, σ₁₁}`, de orden 2; por tanto `⟨D₁₂, Gal⟩` tiene orden `24·4/2 = **48**`, **no 96**. El 96 sale
de multiplicar 24 por 4 e ignorar la intersección.

**`H20_1` — Galois, normalización e isometría en `homologia_z12.py`.** Con
`ζ = ζ₁₂ = e^{iπ/6}` y `σ_k(ζ) = ζ^k` para `k ∈ {1, 5, 7, 11}`, se construye la matriz `4×4` entera
de cada `σ_k` en la base `(1, ζ, ζ², ζ³)`. `galois_isometria()` comprueba con `int`, sin red ni
reloj:

| hecho | resultado |
|---|---|
| `Gal` cerrado, conmutativo, todo elemento de orden 2 | `≅ C₂ × C₂`, orden **4** |
| `det₄` de las cuatro matrices | `+1` en las cuatro |
| `Gal ∩ D₁₂` | `{σ₁, σ₁₁}` (orden 2) |
| orden de `⟨D₁₂, Gal⟩` | `24·4/2 = **48**` |
| `σ₅` normaliza `D₁₂` | `σ₅ D σ₅ ∈ D₁₂` para los 24 `D` |
| acción sobre los generadores | `σ₅ R σ₅ = R⁵`, `σ₅ S σ₅ = S` |
| cartas físicas `2×2` sobre `L = ℤ + ℤζ₆` | `det = (+1, −1, +1, −1)` en `(σ₁, σ₅, σ₇, σ₁₁)` |

Las cartas son `σ₁ ↦ I₂`, `σ₁₁ ↦ reflejo2` (es `MAT_S`), `σ₅ ↦ reflejo2` y `σ₇ ↦ I₂`; la coherencia
`σ₇ = σ₅·σ₁₁` se lee en las cartas como `I₂ = reflejo2·reflejo2`. `σ₅` y `σ₇` **no** están en
`D₁₂`: sobre las raíces actúan como `ζʲ ↦ ζ⁵ʲ` y `ζʲ ↦ ζ⁷ʲ`, exponentes que no son afines
(`±j + b`) como los del dodecágono. Pero sí normalizan el grupo: de ahí el producto semidirecto
`D₁₂ ⋊ C₂` de orden 48.

La isometría es exacta en el anillo real: para `z ∈ ℤ[ζ₁₂]`, `z·conj(z)` cae siempre en
`ℤ[√3] ⊂ ℤ[ζ₁₂]` (se comprueba que el producto tiene la forma `(u, 2v, 0, −v)`), y cada `σ_k`
conserva esa norma. Sobre cada layout se recalculan los vértices (`a² + ac + c²` para
`z = a + cζ₆`), las aristas (`norma_zeta12` del vector diferencia) y las áreas dobladas
(`S(σ_k·P) = det(σ_k)·S(P)`):

| layout | `F` | vértices | aristas | caras | comprobaciones |
|---|---|---|---|---|---|
| H14 (anillo) | 77 | 4004 | 4004 | 308 | 8316 |
| H15 (disco) | 77 | 4004 | 4004 | 308 | 8316 |
| H14\{57} (disco) | 76 | 3952 | 3952 | 304 | 8208 |
| corona H16 | 101 | 5252 | 5252 | 404 | 10908 |
| **total** | **331** | **17212** | **17212** | **1324** | **35748** |

**`H20_2` — certificado en Lean.** `GaloisIsometriaH20.lean` (257 líneas) prueba, sin `ring` y sin
Mathlib:

| bloque | teoremas |
|---|---|
| anillo `ℤ[√3]` | `z3mul_conmutativa`, `z3mul_asociativa`, `z3mul_uno`, `z3mul_add`, `z3norma_mul` (`N(xy) = N(x)N(y)`), `z3norma_uno` |
| forma física `L` | `normaL_giro`, `normaL_reflejo`, `normaL_ident` |
| grupo `Gal` | `galMul_conmutativa`, `galMul_asociativa`, `galMul_id_izq/der`, `galMul_orden_dos`, `gal_solo_cuatro` |
| cartas | `carta_hom` (homomorfismo), `det_cartas` (`(+1,−1,+1,−1)`), `carta_isometria` (`normaL (carta g · v) = normaL v`) |
| área | `cruz_ident`, `cruz_giro`, `cruz_reflejo`, `cruz_carta` (`cruz (g·u) (g·v) = det(g)·cruz u v`) |
| matrices `4×4` | `m4_R12`, `m4_S2`, `m4_SRS`, `sigma4_hom`, `sigma4_orden_dos`, `normaliza_R`, `normaliza_S`, `sig5_fuera_d12` |
| totales §6 | `h14_total`, `h15_total`, `limpio_total`, `corona_total` |

Axiomas: los teoremas de matrices usan solo `[propext]`; `z3norma_mul`, `carta_isometria` y
`cruz_carta` usan `[propext, Quot.sound]`; `galMul_conmutativa` y los cuatro totales no dependen de
ningún axioma. Cero `sorry`, cero `admit`, cero `axiom` propio y cero `native_decide`. `lake build`
RC 0, 0 warnings.

**`H20_3` — `--galois-isometria` en el paquete B2B.** `verificar_geometria_b2b.py --layout L
--galois-isometria` añade el bloque `galois_isometria` (`galois_elementos`, `galois_orden`,
`galois_cerrado`, `galois_conmutativo`, `galois_orden_dos`, `galois_det4`, `interseccion_d12`,
`d12_orden`, `extension_orden`, `normaliza_d12`, `s5_R5`, `s5_S`, `det_cartas`, `vertices`,
`aristas`, `caras`, `comprobaciones`, `norma_zeta12_Zsqrt3`, `isometria_exacta`,
`area_equivariante`). Sin el flag la salida es **byte a byte** la de `7f72b6b` en los 4 layouts y
las **32 combinaciones** de `--topologia`/`--homologia`/`--ciclos-homologia`/`--area-green`/
`--simetria-modular` (128 ejecuciones `cmp` idénticas). El bloque sellado se recalcula y se exige
igual clave por clave; mutar un byte da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --galois-isometria
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --galois-isometria
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **25 módulos y 122 teoremas** con axiomas (24 importados
por la raíz); `estado.py --verificar` RC 0 con **60 artefactos** sellados;
`kernel_separacion_exacta.py --self-test` RC 0 con **17 grupos / 1 694 043 casos**;
`homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** Que `Gal(ℚ(ζ₁₂)/ℚ)` sea `C₂ × C₂` es un teorema de teoría de números; aquí
se certifican las cuatro matrices concretas y sus relaciones, no se formaliza la teoría de Galois.
`σ₅` normaliza `D₁₂`, pero **no** pertenece a él: el orden 48 es el del grupo generado, y la
intersección de orden 2 es lo que impide contar 96. Las normas viven en `ℤ[√3]`; la longitud física
`a² + ac + c²` es el caso `b = 0` de esa forma. Lean certifica el anillo, las cuatro cartas, los
generadores y la isometría simbólica; la enumeración de las 24 matrices de `D₁₂`, de las 4 de
`Gal` y de los 35 748 chequeos repartidos en los cuatro layouts la hace Python. Nada de esto decide fabricabilidad ni el
área física del material.

## 33. `H21`: la forma de Eisenstein, el estabilizador de `L = ℤ + ℤζ₆` y el índice de giro exacto

H20 dejó el grupo `G₄₈ = ⟨D₁₂, Gal⟩` de orden 48 actuando sobre `ℤ[ζ₁₂]`. H21 pregunta qué
subgrupo **fija el retículo físico** `L = ℤ + ℤζ₆ = ℤ[ζ₆]`, qué forma cuadrática conserva y cómo se
lee, sin `float`, el índice de giro de un ciclo de frontera. La respuesta fija tres piezas:
`|H_L| = 24` (índice 2 en `G₄₈`), la forma de Eisenstein `Q(a,c) = a² + ac + c² = |a + cζ₆|²`
invariante, y el índice de giro en `{±1}` sin pasos antipodales.

**`H21_1` — estabilizador, forma y giro en `homologia_z12.py`.** Con `ζ = ζ₁₂`, cada elemento es
`g = m_b ∘ σ_u` con `u ∈ {1,5,7,11}` y `b ∈ ℤ/12`; su carta `2×2` es `M = R^b·σ_u`. Sobre el
retículo físico la dirección `k ∈ ℤ/12` se mueve por `k ↦ s_u·k + b (mod 12)`, con
`s_u = +1` para `u ∈ {1,7}` y `−1` para `u ∈ {5,11}`. `giro_estabilidad()` comprueba con `int`, sin
red ni reloj:

| hecho | resultado |
|---|---|
| orden de `G₄₈` y clausura | **48**, cerrado (2304 productos) |
| estabilizador `H_L` de `L` | **24** (los `b` pares) |
| índice `[G₄₈ : H_L]` | **2** |
| núcleo de `H_L → GL₂(ℤ)` | `{1, σ₇}`, orden **2** |
| imagen en `GL₂(ℤ)` | orden **12** |
| `det` de las 24 cartas | `+1` en **12**, `−1` en **12** |
| forma de Eisenstein | `Q` invariante en las **24** cartas |
| pasos de dirección observados | `{−3,−2,0,1,2,3,5} ⊂ [−5,5]`, ningún `±6` |

La forma es definida positiva por la identidad exacta `4Q = (2a+c)² + 3c²`; el test de dirección
reconstruye `(a,c)` desde el punto físico `a + cζ₆` (no desde la rejilla afín `(2a+c, c)`) y exige
que `w·ζ^{−k}` sea real positivo en `ℤ[√3]` (forma `(u, 2v, 0, −v)` con valor `u + v√3`).

**Índice de giro por layout.** Cada arista de frontera tiene dirección `θ_e ∈ ℤ/12`; el paso
`Δθ_i = θ_{i+1} − θ_i` se reduce a `{−5,…,5}` y la suma de un ciclo simple es `±12`, luego
`Rot(C) = (1/12)Σ Δθ_i ∈ {±1}`. Los anillos dan dos ciclos que se cancelan (`Rot = (−1,+1)`,
total 0); los discos dan un solo ciclo (`Rot = −1`):

| layout | ciclos (aristas) | `Rot` | índice total | comprobaciones de giro |
|---|---|---|---|---|
| H14 (anillo) | 157, 10 | `(−1, +1)` | 0 | 96 |
| H15 (disco) | 174 | `(−1)` | −1 | 48 |
| H14\{57} (disco) | 163 | `(−1)` | −1 | 48 |
| corona H16 (anillo) | 421, 10 | `(−1, +1)` | 0 | 96 |
| **total** | **935 aristas de frontera** | — | — | **288** |

Para los 48 elementos se comprueba `Rot(g·C) = s_u·Rot(C)` sobre los exponentes de dirección
(`k ↦ s_u k + b`), que es una isometría del círculo discreto.

**`H21_2` — certificado en Lean.** `GiroEstabilidadH21.lean` (200 líneas) prueba, sin `ring` y sin
Mathlib:

| bloque | teoremas |
|---|---|
| forma de Eisenstein | `cuadrado_nonneg`, `Q_cuatro` (`4Q = (2a+c)²+3c²`), `Q_nonneg`, `Q_eq_zero` (definida) |
| índice de giro | `Rot`/`Anillo`/`Indice`, `rot_neg`, `anillo_total_cero`, `anillo_no_disco`, `obstruccion_doble`, `indice_rot`, `indice_anillo`, `paso_no_antipodal` |
| signo y acción | `signo_uno/cinco/siete/once`, `signo_cuadrado`, `signo_no_cero`, `dir_identidad`, `dir_reflejo` |
| totales §6 | `g48_orden`, `estabilizador_orden`, `indice_estabilizador`, `kernel_cartas`, `imagen_cartas`, `det_positivo`, `det_negativo`, `h14_*`, `h15_*`, `limpio_*`, `corona_*`, `h14_obstruccion_doble` |

Axiomas: `Q_cuatro`, `Q_nonneg`, `Q_eq_zero`, `anillo_no_disco` y `h14_obstruccion_doble` usan solo
`[propext, Quot.sound]`; `indice_rot`, `h14_anillo` y `h15_disco` no dependen de ningún axioma. Cero
`sorry`, cero `admit`, cero `axiom` propio y cero `native_decide`. `lake build` RC 0, 0 warnings.

**`H21_3` — `--giro-eisenstein` en el paquete B2B.** `verificar_geometria_b2b.py --layout L
--giro-eisenstein` añade el bloque `giro_eisenstein` (`g48_orden`, `g48_cerrado`, `estabilizador`,
`indice_estabilizador`, `kernel_cartas`, `imagen_cartas`, `det_positivo`, `det_negativo`, `eisenstein`,
`eisenstein_invariante`, `eisenstein_comprobaciones`, `ciclos`, `rots`, `giro_total`, `anillo`,
`antipodal`, `equivariancia`, `comprobaciones_giro`). Sin el flag la salida es **byte a byte** la de
`d4dd25d` en los 4 layouts y las **64 combinaciones** de los seis flags anteriores (256 ejecuciones
`cmp` idénticas) más los **6 recibos** base. El bloque sellado se recalcula y se exige igual clave
por clave; mutar un byte da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --giro-eisenstein
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --giro-eisenstein
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **26 módulos y 130 teoremas** con axiomas;
`estado.py --verificar` RC 0; `kernel_separacion_exacta.py --self-test` RC 0 con **17 grupos /
1 694 043 casos**; `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** La forma `Q` se certifica invariante en las **24 cartas de `H_L`**, las que
fijan `L`; fuera de `H_L` la carta `L → GL₂(ℤ)` no está definida (esas `g` llevan `L` a `ζL`). El
índice de giro se lee con direcciones exactas de raíz 12-ésima, no con el número de enrollamiento
`_winding`; ambos son enteros, pero aquí se usa solo el primero. Lean certifica la identidad de `Q`,
la lectura `±1` y la separación anillo/disco; la enumeración de los 48 elementos, de las 24 cartas y
de los 288 chequeos la hace Python. Nada de esto decide fabricabilidad ni el área física del
material.

## 34. `H22`: Gauss–Bonnet discreto, el grupo `D6` y las seis unidades de Eisenstein

H21 midió el giro de una frontera con direcciones exactas en `ℤ/12` y separó anillo de disco. H22
cierra el círculo: convierte ese giro en el **teorema de Gauss–Bonnet discreto**
`∑_{C∈∂K} Rot(C) = −χ(K)` sobre el complejo subdividido y clasifica el grupo puntual que lo
realiza, `D6 ≤ GL₂(ℤ)`, junto con la forma de Eisenstein `Q(a,c) = a² + ac + c²`. Cuatro hechos
quedan certificados: `χ = V − E + F`, la ley `∑Rot = −χ`, `|D6| = 12` con reparto `6 + 6` de
determinantes, y `Q = 1` con exactamente **seis** soluciones enteras.

**`H22_1` — Gauss–Bonnet, `D6` y unidades en `homologia_z12.py`.** `gauss_bonnet_d6()` reutiliza
el complejo de H15 y los ciclos de H21 y comprueba con `int`, sin red ni reloj:

| layout | `V` | `E` | `F` | `χ` | ciclos (aristas) | `Rot` | `∑Rot` | aristas de frontera |
|---|---|---|---|---|---|---|---|---|
| H14 (anillo) | 526 | 603 | 77 | 0 | 157, 10 | `(−1,+1)` | 0 | 167 |
| H15 (disco) | 530 | 606 | 77 | 1 | 174 | `(−1)` | −1 | 174 |
| H14\{57} (disco) | 519 | 594 | 76 | 1 | 163 | `(−1)` | −1 | 163 |
| corona H16 (anillo) | 790 | 891 | 101 | 0 | 421, 10 | `(−1,+1)` | 0 | 431 |
| **total** | — | — | — | — | — | — | — | **935** |

En los cuatro casos `∑Rot = −χ`, y el balance de ángulos `12·∑Rot = −12·χ` se cumple exacto. Las
cuatro fronteras realizan las **12** direcciones de `ℤ/12`; el total de aristas de frontera es
**935**.

**El grupo `D6`.** Las 12 matrices generadas por el giro de 60° y la reflexión cierran
(`|D6| = 12`), cumplen `giro⁶ = 1`, `reflejo² = 1` y `reflejo·giro·reflejo = giro⁵`, conservan
`Q` y reparten `det = +1` en **6** y `det = −1` en **6**. Sobre los exponentes de dirección actúan
como `k ↦ s·k + b` con `s = ±1` y `b` **par**; por eso las 12 direcciones se parten en **dos
órbitas de 6** (exponentes pares e impares), y ambas están realizadas por la frontera en los cuatro
layouts. Solo al ampliar a `G₄₈` (que admite `b` impar) aparece **una órbita de 12**. No se afirma
una sola órbita bajo `D6`: sería falso.

**Las seis unidades.** `Q(a,c) = a² + ac + c² = |a + cζ₆|²` es definida positiva por
`4Q = (2a+c)² + 3c²`. La ecuación `Q = 1` tiene exactamente
`{(1,0), (0,1), (−1,1), (−1,0), (0,−1), (1,−1)}`, y `D6` es **transitivo** sobre ellas: una sola
órbita de tamaño 6. La cota de búsqueda es `c ∈ [−1,1]` y `a ∈ [−2,2]`, finita y exacta.

**`H22_2` — certificado en Lean.** `GaussBonnetD6H22.lean` (210 líneas, generado, sin Mathlib)
prueba, con `decide` sobre enteros y `omega` en la clasificación:

| bloque | teoremas |
|---|---|
| Gauss–Bonnet | `Chi`, `gauss_bonnet_disco`, `gauss_bonnet_anillo`, `h14_*`, `h15_*`, `limpio_*`, `corona_*`, `frontera_total`, `direcciones_realizadas` |
| grupo `D6` | `pot2`, `matricesD6`, `d6_tamano`, `d6_giro_seis`, `d6_reflejo_dos`, `d6_relacion`, `d6_cerrado`, `d6_det_positivo`, `d6_det_negativo` |
| unidades | `sq_eq_of_nat`, `sq_le_uno`, `unidades_seis`, `unidades`, `unidades_tamano`, `unidades_satisfacen`, `d6_conserva_unidades`, `unidades_orbita`, `unidades_orbita_tamano` |
| órbitas | `pares`, `todas`, `dirD6`, `dirG48`, `orbita`, `orbita_par`, `orbita_impar`, `orbitas_d6_dos`, `orbita_g48` |

Axiomas: `gauss_bonnet_disco` usa `[propext, Quot.sound]`; `h14_bonnet`, `d6_giro_seis` y
`d6_relacion` no dependen de ningún axioma; `d6_det_positivo`, `unidades_seis`, `unidades_orbita` y
`orbitas_d6_dos` usan `[propext, Classical.choice, Quot.sound]`. Cero `sorry`, cero `admit`, cero
`axiom` propio y cero `native_decide`. `lake build` RC 0, 0 warnings.

**`H22_3` — `--gauss-bonnet-d6` en el paquete B2B.** `verificar_geometria_b2b.py --layout L
--gauss-bonnet-d6` añade el bloque `gauss_bonnet_d6` (`V`, `E`, `F`, `chi`, `aristas_frontera`,
`ciclos`, `rots`, `giro_total`, `gauss_bonnet`, `balance_total`, `balance_esperado`,
`direcciones_realizadas`, `orbitas_d6`, `orbitas_g48`, `d6_orden`, `d6_cerrado`,
`d6_presentacion`, `d6_det_positivo`, `d6_det_negativo`, `d6_igual_imagen_HL`, `unidades`,
`unidades_orbitas`, `unidades_transitiva`). Sin el flag la salida es **byte a byte** la de `0ea6b97`
en los 4 layouts y las **128 combinaciones** de los siete flags anteriores (512 ejecuciones `cmp`
idénticas) más los **6 recibos** base: **518/518**. El bloque sellado se recalcula y se exige igual
clave por clave; mutar un byte da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --gauss-bonnet-d6
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --gauss-bonnet-d6
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **27 módulos y 138 teoremas** con axiomas;
`estado.py --verificar` RC 0 con **62 artefactos**; `kernel_separacion_exacta.py --self-test` RC 0;
`homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** La igualdad de conjuntos **`D6` = imagen de `H_L`** se certifica en Python
(`_self_test`), no en Lean; Lean prueba el orden, la presentación, la clausura, el reparto de
determinantes y la estructura de órbitas, pero no esa igualdad de conjuntos. La ley de
Gauss–Bonnet se comprueba layout a layout sobre el complejo subdividido concreto, no para un
complejo arbitrario. La afirmación «una sola órbita de 935 direcciones» es **falsa para `D6`**: son
dos órbitas de 6; solo `G₄₈` da una órbita de 12. Nada de esto decide fabricabilidad ni el área
física del material.

## 35. `H23`: el sistema de raíces `A2`, el grupo de Weyl y el retículo de pesos

H22 dejó dos órbitas de direcciones bajo `D6` (exponentes pares e impares) sin identificar los
objetos que las realizan. H23 los nombra: son el **sistema de raíces `A2`** y el **retículo de
pesos** `P = Q^*`. La forma es la de Eisenstein `G = ((2,1),(1,2))`, `⟨x,y⟩ = 2xx′ + xy′ + x′y +
2yy′`, y las seis unidades de Eisenstein son las **seis raíces** de `A2` (norma `2`). Cuatro hechos
quedan certificados: los productos internos viven en `{−2,−1,1,2}`, la matriz de Cartan es
`[[2,−1],[−1,2]]` con determinante `3`, las raíces sólo producen **tres** reflexiones distintas
(`2` a `1`) y el grupo de Weyl es `S₃` de orden `6`.

**`H23_1` — raíces, Weyl y pesos en `homologia_z12.py`.** `sistema_raices_a2()` reutiliza el
`_cargar` de H15 y trabaja sólo con `int`:

| objeto | valor certificado |
|---|---|
| raíces | `6`, norma `2`, productos en `{−2,−1,1,2}` |
| Cartan | `[[2,−1],[−1,2]]`, `det = 3` |
| reflexiones | `3` matrices distintas, involuciones `M² = 1`, `det = −1`, permutan las raíces |
| productos | `24` pares con `s_α s_β` de orden `3` (`|⟨α,β⟩| = 1`), `12` pares con `s_α s_β = 1` (`|⟨α,β⟩| = 2`) |
| Weyl | `W(A2) = S₃`, orden `6`, `3+3` determinantes, una órbita de `6` (regular/transitiva), `6` permutaciones sobre las `3` rectas |
| `D6` | `W ∪ (−W)`, orden `12`, igual a `matricesD6` de H22, conserva y es transitivo sobre las raíces |
| pesos | `P` contiene a `Q = ℤ²` con índice `3`; seis minimales (`Q = 3`), colores `1,1,1,2,2,2` |

**Reflexiones.** `s_α(v) = v − ⟨v,α⟩α` satisface `s_α(α) = −α` y `s_{−α} = s_α`; por eso las
seis raíces dan sólo tres matrices. No hay pares ortogonales: `⟨α,β⟩ = 0` no ocurre entre raíces.

**Pesos y direcciones.** Los seis pesos minimales son
`(1,1), (−1,2), (2,−1), (−1,−1), (1,−2), (−2,1)`, soluciones exactas de `Q(a,c) = 3`, con color
`(p+q) mod 3 ∈ {1,2}` (`3+3`). Las raíces apuntan a los exponentes **pares** `{0,2,4,6,8,10}` y los
pesos minimales a los **impares** `{1,3,5,7,9,11}`: ésta es la explicación de las dos órbitas de
`D6` en H22, no una partición arbitraria.

**Frontera de los cuatro layouts.** Cada arista de frontera usa una dirección de raíz o de peso:

| layout | `V` | frontera | aristas de raíz | aristas de peso |
|---|---|---|---|---|
| H14 (anillo) | 526 | 167 | 95 | 72 |
| H15 (disco) | 530 | 174 | 98 | 76 |
| H14\{57} (disco) | 519 | 163 | 93 | 70 |
| corona H16 (anillo) | 790 | 431 | 263 | 168 |
| **total** | **2365** | **935** | **549** | **386** |

Todos los vértices están en `Q = L = ℤ²` (color `0`).

**`H23_2` — certificado en Lean.** `SistemaRaicesA2H23.lean` (240 líneas, generado, sin Mathlib)
prueba con `decide` sobre enteros y `omega`:

| bloque | teoremas |
|---|---|
| forma y raíces | `gforma`, `raices`, `raices_tamano`, `raices_norma`, `productos_internos`, `cartan_*` |
| reflexiones | `reflex`, `matrizReflex`, `matricesReflex`, `reflexiones_tres`, `reflexiones_distintas`, `reflexiones_involucion`, `reflexiones_permutan`, `reflexion_alfa`, `reflexion_signo` |
| productos | `productos_orden3`, `productos_identidad`, `pares_orden3`, `pares_identidad` |
| Weyl | `weyl`, `weyl_orden_seis`, `weyl_distintos`, `weyl_contiene_generadores`, `weyl_cerrado`, `weyl_determinantes`, `linea`, `lineas`, `weyl_permuta_rectas`, `weyl_seis_permutaciones`, `weyl_orbita_raices`, `weyl_transitiva` |
| `D6` | `negM`, `d6`, `d6_doce`, `weyl_sin_negativos`, `d6_coincide_con_matricesD6`, `d6_simetria_raices`, `d6_transitiva_raices` |
| pesos | `pesos`, `pesos_tamano`, `pesos_norma`, `pesos_en_P`, `pesos_colores` |
| direcciones | `dirsRaices`, `dirsPesos`, `dirs_raices_pares`, `dirs_pesos_impares`, `dirs_raices_orbita`, `dirs_pesos_orbita`, `dirs_particion` |
| censo | `h14_reparto`, `h15_reparto`, `limpio_reparto`, `corona_reparto`, `frontera_total`, `raices_total`, `pesos_total`, `vertices_en_Q` |

Axiomas: `raices_norma`, `reflexiones_tres`, `reflexiones_involucion`, `productos_orden3`,
`weyl_orden_seis`, `weyl_seis_permutaciones`, `d6_doce` y `pesos_colores` usan `[propext,
Classical.choice, Quot.sound]`; `cartan_det` no depende de ningún axioma. Cero `sorry`, cero
`admit`, cero `axiom` propio y cero `native_decide`. `lake build` RC 0, 0 warnings.

**`H23_3` — `--raices-a2` en el paquete B2B.** `verificar_geometria_b2b.py --layout L
--raices-a2` añade el bloque `raices_a2` (raíces, norma, Cartan, reflexiones, productos, Weyl,
`D6`, pesos, colores, direcciones y el reparto `aristas_raices`/`aristas_pesos`). Sin el flag la
salida es **byte a byte** la de `7beb254` en los 4 layouts × las **256** combinaciones de los ocho
flags anteriores y los **6 recibos** base: **1030/1030**. El bloque sellado se recalcula y se exige
igual clave por clave; mutar un byte da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --raices-a2
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --raices-a2
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **28 módulos y 147 teoremas** con axiomas;
`estado.py --verificar` RC 0 con **63 artefactos**; `kernel_separacion_exacta.py --self-test` RC 0;
`homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** Lean certifica que los seis pesos listados tienen norma `3` y colores
`1,1,1,2,2,2` (`pesos_norma`, `pesos_colores`); la **completitud** de esa lista (`Q = 3` no tiene
más soluciones enteras) se verifica en Python. La afirmación «las 12 direcciones son una sola
órbita de `D6`» es **falsa**: son dos órbitas de `6`; H23 sólo les da nombre (raíces y pesos). La
igualdad de conjuntos `D6 = W ∪ (−W)` con las doce matrices de H22 se prueba en Lean
(`d6_coincide_con_matricesD6`). Nada de esto decide fabricabilidad ni el área física del material.

## 36. `H24`: completitud de `Q = 3`, fusión exacta de `A2` y color `ℤ/3` en la frontera

H23 dejó abierta la **completitud** de la lista de pesos: Lean certificaba que los seis pesos
tenían norma `3`, pero no que fueran *todos*. H24 cierra ese hueco con una demostración, no con
una enumeración supuesta, y añade la estructura que faltaba: la fusión de los dos tripletes de
color y la conservación del color en los bordes cerrados.

**`H24_1` — completitud.** La identidad

```
(2a + c)² + 3c² = 4·Q(a,c),      Q(a,c) = a² + ac + c²,
```

da, para `Q = 3`, `c² ≤ 4` y `(2a + c)² ≤ 12`; como `a = ((2a + c) − c)/2`, también `|a| ≤ 2`. La
enumeración exacta de `[−2,2]²` deja **exactamente** los seis pesos de H23:

```
(1,1), (−1,2), (2,−1), (−1,−1), (1,−2), (−2,1).
```

Lean lo prueba en `cota`, `cota_lado` y `pesos_completos` (con `omega`, `decide` y la identidad
demostrada por `grind`); ya no es una verificación sólo de Python.

**`H24_2` — fusión exacta.** Partiendo `A2_PESOS` por color `(a+c) mod 3`:

| triplete | color | pesos |
|---|---|---|
| `A` | `2` | `(1,1), (1,−2), (−2,1)` |
| `B` | `1` | `(−1,2), (2,−1), (−1,−1)` |

| producto | sumas | resultado exacto |
|---|---|---|
| `A + A` | `9` | `6` pesos distintos de `B` (`Q = 3`) + `3` vectores distintos `2A` (`Q = 12`) |
| `A + B` | `9` | `3` ceros + las `6` raíces, cada una multiplicada por `3` (`Q = 9`) |

La regla de color es la de `ℤ/3`: `2+2 ≡ 1`, `2+1 ≡ 0`, `1+1 ≡ 2`. Lean la certifica en
`AA_q3_igual_B`, `AA_q12_igual_2A`, `AB_tercios`, `AB_tres_raices`, `regla_22`, `regla_21` y
`regla_11`.

**`H24_3` — color en la frontera.** Cada arista de frontera usa una dirección par (raíz, color
`0`) o impar (peso, color `(Δa+Δc) mod 3 ∈ {1,2}`). El censo por layout es:

| layout | ciclos | frontera | raíces | color `1` | color `2` | pesos |
|---|---|---|---|---|---|---|
| H14 (anillo) | 2 | 167 | 95 | 36 | 36 | 72 |
| H15 (disco) | 1 | 174 | 98 | 38 | 38 | 76 |
| H14\{57} (disco) | 1 | 163 | 93 | 35 | 35 | 70 |
| corona H16 (anillo) | 2 | 431 | 263 | 84 | 84 | 168 |
| **total** | **6** | **935** | **549** | **193** | **193** | **386** |

En **cada** uno de los seis ciclos y en **cada** una de las `331` caras, el número de pasos de
color `1` es igual al de color `2`, luego el color total es `0 mod 3`. La prueba general no
depende del tamaño del ciclo: si un camino cierra en ambas coordenadas, `Σ(Δa+Δc) = 0` y por tanto
`Σ((Δa+Δc) mod 3) = 0 mod 3` (`conservacion` en Lean, `suma_mod` + `suma_coords`).

**Conciliación honesta con `(a−c) mod 3`.** Sobre el retículo de pesos `P` se cumple
`a − c ≡ 0 (mod 3)` de forma idéntica, así que `(a−c) mod 3` **no** puede ser el color de un peso.
El color correcto es `(a+c) mod 3`. Ambas elecciones son funcionales lineales sobre un ciclo
cerrado y, para *cualquier* funcional lineal, la suma de residuos en un ciclo es `0 mod 3`; la
conservación no distingue entre ellas. Lo que sí distingue es el valor sobre los pesos: sólo
`(a+c)` parte los seis pesos en `3+3`.

**`H24_4` — certificado en Lean y paquete B2B.** `FusionPesosA2H24.lean` tiene 235 líneas, sin
Mathlib y sin `native_decide`; `pesos_completos`, `AA_q3_igual_B`, `AA_q12_igual_2A`,
`AB_tercios`, `AB_tres_raices` y `conservacion` usan sólo `[propext, Classical.choice,
Quot.sound]` (y `conservacion` ni siquiera `Classical.choice`). `verificar_geometria_b2b.py
--layout L --fusion-pesos-a2` añade el bloque `fusion_pesos_a2`; sin el flag la salida es **byte a
byte** la de `0d1d99f` en los 4 layouts × (8 flags sueltos + 28 pares + combo de 8) y los 6
recibos base. El bloque sellado se recalcula y se exige igual clave por clave; mutar un byte da
**RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --fusion-pesos-a2
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --fusion-pesos-a2
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **29 módulos y 155 teoremas** con axiomas;
`estado.py --verificar` RC 0 con **64 artefactos**; `kernel_separacion_exacta.py --self-test` RC 0;
`homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** Lean prueba la completitud de `Q = 3` y la conservación *general* del
color; Python certifica el censo *concreto* de los cuatro layouts. No se afirma que el color sea
un invariante topológico global independiente de la convención: es un funcional lineal `ℤ/3`
sobre cada ciclo, y su conservación vale para cualquier funcional lineal. Tampoco se afirma
balance por línea de dirección (no se cumple: en el ciclo grande de H14, `(−1,2)` aparece `13`
veces y `(1,−2)` `12`); sólo se afirma el balance agregado de color. Nada de esto decide
fabricabilidad ni propiedades físicas del material.

## 37. `H25`: inmersión de Coxeter en `H₀` y cúbica de Weyl `I₃`

H23 nombró las raíces y los pesos de `A2`, y H24 demostró que los seis pesos son *todos* los de
norma `3`. H25 responde a una pregunta distinta: ¿cómo se ve `A2` dentro del retículo físico, y
qué invariante separa sus **espejos** de sus **cámaras**? La respuesta es una inmersión isométrica
en el plano de traza cero `H₀ ⊂ ℤ³` y una cúbica que se anula exactamente en los espejos.

**`H25_1` — inmersión de Coxeter.** El retículo `A2` se sumerge isométricamente en

```
H₀ = { x ∈ ℤ³ : x₁ + x₂ + x₃ = 0 }
```

de dos maneras complementarias:

```
iota(a,c) = (a, c, −a−c),          |iota|² = a² + c² + (a+c)² = 2·Q(a,c),
y(a,c)    = (2a+c, −a+c, −a−2c),   |y|²    = 6·Q(a,c),
```

con `Q(a,c) = a² + ac + c²`. Las tres coordenadas de `y` son las **tres formas de espejo**
`L₁ = 2a+c`, `L₂ = −a+c`, `L₃ = −a−2c`, que suman cero. La segunda inmersión duplica la escala
cuadrática (`6` en vez de `2`) porque sus coordenadas son las formas lineales de los espejos.

**`H25_2` — cúbica de Weyl.** La cúbica

```
I₃(a,c) = L₁·L₂·L₃ = (2a+c)(−a+c)(−a−2c)
```

es el invariante que separa espejos de cámaras. Su discriminante es exacto:

```
I₃² + 27·(a·c·(a+c))² = 4·Q³.
```

Sobre los seis pesos (`Q = 3`) vale `I₃ = 0`: **todo peso yace en un espejo**. Sobre las seis
raíces (`Q = 1`) vale `I₃ = ±2`, con el reparto

| `I₃ = +2` | `I₃ = −2` |
|---|---|
| `(1,0), (−1,1), (0,−1)` | `(0,1), (1,−1), (−1,0)` |

y sobre las raíces duplicadas (`Q = 4`) vale `I₃ = ±16` (homogéneo de grado `3`: `I₃(2v) = 8·I₃(v)`).
Bajo `W(A2) = S₃` la cúbica es **seudo-invariante**: `I₃(w·v) = det(w)·I₃(v)`, de modo que una
rotación de `120°` la conserva y una reflexión le cambia el signo. El teorema `espejos_cero`
prueba en Lean la equivalencia `I₃(a,c) = 0 ⇔ 2a+c = 0 ∨ −a+c = 0 ∨ −a−2c = 0`.

**`H25_3` — censo de la frontera.** Cada paso de frontera se clasifica por `Q` y por el signo de
`I₃`: raíz mínima (`Q = 1`, `±2`), raíz duplicada (`Q = 4`, `±16`) o espejo (`Q = 3`, `0`).

| layout | ciclos | frontera | mín `+` | mín `−` | doble `+` | doble `−` | espejos | `Σ I₃` |
|---|---|---|---|---|---|---|---|---|
| H14 (anillo) | 2 | 167 | 42 | 32 | 8 | 13 | 72 | −60 |
| H15 (disco) | 1 | 174 | 44 | 32 | 8 | 14 | 76 | −72 |
| H14\{57} (disco) | 1 | 163 | 41 | 31 | 8 | 13 | 70 | −60 |
| corona H16 (anillo) | 2 | 431 | 138 | 80 | 8 | 37 | 168 | −348 |
| **total** | **6** | **935** | **265** | **175** | **32** | **77** | **386** | **−540** |

El reparto es consistente en los tres niveles: `265 + 175 = 440` raíces mínimas, `32 + 77 = 109`
duplicadas y `440 + 109 = 549 = 935 − 386` raíces totales. Por signo, `I₃ > 0` en `297` pasos,
`I₃ < 0` en `252` y `I₃ = 0` en los `386` espejos: `297 + 252 + 386 = 935`.

Cada una de las `331` caras tiene **exactamente seis** pasos de espejo (`caras_espejos = 6`) y se
clasifica por el signo de sus raíces:

| layout | caras | equilibradas | positivas | negativas |
|---|---|---|---|---|
| H14 | 77 | 38 | 17 | 22 |
| H15 | 77 | 37 | 17 | 23 |
| H14\{57} | 76 | 37 | 17 | 22 |
| corona H16 | 101 | 38 | 17 | 46 |
| **total** | **331** | **150** | **68** | **113** |

**`H25_4` — certificado en Lean y paquete B2B.** `CoxeterInvariantesA2H25.lean` (197 líneas,
generado, sin Mathlib) prueba `coxeter_norma_exacta`, `weyl_norma_dual`, `i3_factores`,
`discriminante`, `espejos_tres`, `espejos_exactos`, `espejos_lineas`, `espejos_cero`,
`camaras_raices`, `camaras_positivas/negativas`, `dobles_raices`, `dobles_positivas/negativas`,
`reflexion_anti`, `weyl_s3_accion_coxeter`, `weyl_det_signo` y los censos por layout y totales.
Los nueve teoremas con `#print axioms` usan sólo `[propext, Classical.choice, Quot.sound]`;
`espejos_cero` ni siquiera `Classical.choice`, y `total_frontera` no depende de axioma alguno.
0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`.

`verificar_geometria_b2b.py --layout L --coxeter-invariantes-a2` añade el bloque
`coxeter_invariantes_a2`; sin el flag la salida es **byte a byte** la de `a7c432a` en los 4
layouts × (10 flags sueltos + 45 pares + combo de 10) y los 6 recibos base. El bloque sellado se
recalcula y se exige igual clave por clave; mutar un byte da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --coxeter-invariantes-a2
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --coxeter-invariantes-a2
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **30 módulos y 165 teoremas** con axiomas;
`estado.py --verificar` RC 0 con **65 artefactos**; `kernel_separacion_exacta.py --self-test` RC 0;
`homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** Lean certifica las identidades enteras (normas, factorización,
discriminante, signos, seudo-invariancia) y los totales del censo; Python verifica el censo
*concreto* de los cuatro layouts. `I₃` es una cúbica relativa, no un invariante topológico global:
depende de la carta elegida y cambia de signo bajo reflexiones. Que cada cara tenga seis pasos de
espejo y `Σ I₃ = −540` en la frontera total son hechos de estos layouts, no una ley de todos los
complejos. Nada de esto decide fabricabilidad ni propiedades físicas del material.

## 38. `H26`: dualidad cúbica de Mordell–Eisenstein y color quiral por signo

H25 dejó dos cúbicas sobre la mesa: `I₃ = (2a+c)(-a+c)(-a-2c)`, seudo-invariante de signo bajo
`W(A2) = S3`, y el factor `a c (a+c)` que aparece en la identidad discriminante. H26 nombra ese
factor y cierra la dualidad:

```
J₃(a,c) = a c (a+c) = -x₁ x₂ x₃,   (x₁,x₂,x₃) = iota(a,c) = (a, c, -a-c).
```

**`H26_1` — identidad de Mordell–Eisenstein.** Para todo `(a,c) ∈ ℤ²`,

```
I₃² + 27 J₃² = 4 Q³,   Q = a² + ac + c².
```

Lean la prueba para `Int` arbitrario (`mordell_eisenstein`), no sólo sobre una malla. Es la
relación del anillo de invariantes de `S3`: `I₃² = 4Q³ − 27J₃²`.

**`H26_2` — ceros complementarios.** `J₃ = 0` en los tres ejes de raíz `a = 0`, `c = 0`,
`a+c = 0`, que contienen las seis raíces y sus dobles; `I₃ = 0` en las tres rectas de espejo
`2a+c = 0`, `-a+c = 0`, `-a-2c = 0`, que contienen los seis pesos. Cada cúbica se anula
exactamente donde la otra no lo hace bajo la clasificación `Q ∈ {1,3}` (`dualidad_cubica`).

**`H26_3` — el color se lee del signo.** En los pesos:

| peso | `(a+c) mod 3` | `J₃` |
|---|---|---|
| `(1,1)`, `(1,-2)`, `(-2,1)` | `2` | `+2` |
| `(-1,2)`, `(2,-1)`, `(-1,-1)` | `1` | `-2` |

De modo que `color = 2 ⇔ J₃ = +2` y `color = 1 ⇔ J₃ = -2`: el color `ℤ/3` de H24 se lee del
**signo** de una cúbica entera, sin aritmética modular (`j3_signo_color`, `j3_positivos`,
`j3_negativos`).

**`H26_4` — caracteres de `S3` (corrección de dos afirmaciones del plan).** Bajo las seis
matrices de `W(A2)`, `J₃(w·v) = J₃(v)` es **invariante** (no seudo-invariante), mientras que
`I₃(w·v) = det(w) I₃(v)` es el carácter alternante. Además `J₃(-a,-c) = -J₃(a,c)` bajo la
inversión central. Los dos hechos se verifican con enteros exactos (`j3_invariante`, `i3_anti`,
`j3_impar`); el plan original afirmaba lo contrario en ambos puntos.

**`H26_5` — censo de frontera y caras.** Todo paso de raíz o doble aporta `J₃ = 0`; cada cara
tiene exactamente `3` pesos de color `2` y `3` de color `1`, luego `Σ J₃ = 0` en cada cara y en
cada ciclo cerrado. Consecuencia de la conservación de color de H24, no un sesgo nuevo:

| layout | `J₃>0` | `J₃<0` | `J₃=0` | frontera | caras | ciclos |
|---|---|---|---|---|---|---|
| H14 | 36 | 36 | 95 | 167 | 77 | 2 |
| H15 | 38 | 38 | 98 | 174 | 77 | 1 |
| H14\{57} | 35 | 35 | 93 | 163 | 76 | 1 |
| corona H16 | 84 | 84 | 263 | 431 | 101 | 2 |
| **total** | **193** | **193** | **549** | **935** | **331** | **6** |

`193 + 193 = 386` pesos de frontera, `549` raíces, `549 + 386 = 935`, `Σ J₃ = 0`.

**`H26_6` — certificado en Lean y paquete B2B.** `MordellDualidadA2H26.lean` (131 líneas,
generado, sin Mathlib) prueba `j3_iota`, `mordell_eisenstein`, `j3_anula_raices`,
`j3_anula_dobles`, `j3_pesos`, `j3_positivos`, `j3_negativos`, `j3_signo_color`, `dualidad_cubica`,
`j3_invariante`, `i3_anti`, `j3_impar`, los censos por layout y los totales. Los siete teoremas
con `#print axioms` usan sólo `[propext, Classical.choice, Quot.sound]`; `total_j3` no depende
de axioma alguno. 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`.

`verificar_geometria_b2b.py --layout L --mordell-dualidad-a2` añade el bloque
`mordell_dualidad_a2`; sin el flag la salida es **byte a byte** la de `6d7a8db` en los 4 layouts ×
(11 flags sueltos + 55 pares + combo de 11) y los 6 recibos base. El bloque sellado se recalcula y
se exige igual clave por clave; mutar un byte da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --mordell-dualidad-a2
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --mordell-dualidad-a2
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **31 módulos y 173 teoremas** con axiomas;
`estado.py --verificar` RC 0 con **66 artefactos**; `kernel_separacion_exacta.py --self-test` RC 0;
`homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** Lean certifica las identidades enteras y los totales; Python verifica el
censo concreto de los cuatro layouts. `J₃` es una cúbica relativa a la carta de Coxeter, no un
invariante topológico global. Que `Σ J₃ = 0` en toda frontera y `J₃ = 0` en toda cara son
consecuencias de que cada cara tenga pesos balanceados `3+3`; el censo es degenerado y no mide una
quiralidad macroscópica de estos layouts. Nada de esto decide fabricabilidad ni propiedades
físicas del material.

## 39. `H27`: polinomio de Chevalley–Weyl, caracteres de Verlinde sobre `ℤ/3` y carácter de borde real

H26 cerró la dualidad de las cúbicas `I₃` y `J₃` sobre la carta de Coxeter. H27 sube un piso y las
empaqueta en un solo polinomio:

```
P(t) = t³ − Q(a,c) t + J₃(a,c),   Q = a² + ac + c²,   J₃ = a c (a+c).
```

**`H27_1` — las raíces son las coordenadas de Coxeter.** Para todo `(a,c) ∈ ℤ²`,

```
P(t) = (t − a)(t − c)(t + a + c),
```

y su discriminante es la cúbica de Weyl: `4Q³ − 27J₃² = I₃²` (`chevalley_factorizacion`,
`chevalley_raices`, `chevalley_discriminante`). En las seis raíces (`Q = 1`, `J₃ = 0`) el
polinomio es `t³ − t = t(t−1)(t+1)`, con tres raíces simples. En los pesos (`Q = 3`) tiene una
raíz doble:

| color | `J₃` | `P(t)` | raíz doble | raíz simple |
|---|---|---|---|---|
| `1` | `−2` | `t³ − 3t − 2` | `−1` | `2` |
| `2` | `+2` | `t³ − 3t + 2` | `1` | `−2` |

La raíz doble es exactamente el espejo donde vive el peso (`chevalley_factor_raices`,
`chevalley_factor_peso1`, `chevalley_factor_peso2`, `chevalley_pesos_dobles`). No es una
coincidencia del ejemplo: `I₃ = 0 ⇔ P` tiene raíz doble, que es la lectura de H25/H26 como
discriminante.

**`H27_2` — matriz de Verlinde de `ℤ/3` en `ℤ[ζ₁₂]`.** Con `ω = ζ₁₂⁴ = e^{2πi/3}`, `ω² = −1 − ω`,
la matriz `S[j][k] = ω^{jk}` (índices `0,1,2`) cumple exactamente

```
S · conj(S) = 3 I₃,   conj(u + vω) = (u − v) − vω,
```

en pares enteros `(u,v)` (`verlinde_ortogonalidad`). Las matrices de fusión de H24,
`N_c[a][b] = 1 ⇔ a ≡ b + c (mod 3)`, forman el anillo `N_c N_d = N_{c+d}` y quedan
diagonalizadas por `S`:

```
N_c S = S · diag(ω^{−ck}).
```

Ambas identidades se comprueban con `decide` sobre las 3×3 entradas (`verlinde_fusion`,
`verlinde_diagonal`). Es el puente explícito entre la fusión `ℤ/3` de H24 y los caracteres de
Verlinde, sin análisis ni flotantes.

**`H27_3` — carácter de borde real.** Con el color de H24 (`0` en raíces y dobles,
`(p+q) mod 3` en pesos) y

```
Φ = n₀ + n₁ω + n₂ω² = (n₀ − n₂) + (n₁ − n₂)ω,
```

cada ciclo y cada cara de los cuatro layouts tienen `n₁ = n₂`; por tanto la componente `ω` de
`Φ` es nula y `Φ = n₀ − n₂ = n₀ − n₁` es entero (`caracter_borde_real`). El censo exacto:

| layout | `n₀` raíces | `n₁` color 1 | `n₂` color 2 | frontera | `Φ` | caras |
|---|---|---|---|---|---|---|
| H14 | 95 | 36 | 36 | 167 | **59** | 77 |
| H15 | 98 | 38 | 38 | 174 | **60** | 77 |
| H14\{57} | 93 | 35 | 35 | 163 | **58** | 76 |
| corona H16 | 263 | 84 | 84 | 431 | **179** | 101 |
| **total** | **549** | **193** | **193** | **935** | **356** | **331** |

Los seis ciclos y las `331` caras son reales (`n₁ = n₂`); las caras se reparten en `Φ_cara = 4`
(181 caras) y `Φ_cara = 5` (150 caras). La corrección al plan es explícita: el término constante
del carácter es `n₀ − n₂`, no `n₀ − n₁`; como `n₁ = n₂` en todo borde cerrado, ambos coinciden.

**`H27_4` — certificado en Lean y paquete B2B.** `ChevalleyVerlindeA2H27.lean` (176 líneas,
generado, sin Mathlib) prueba las factorizaciones, el discriminante, la ortogonalidad y
diagonalización de Verlinde y el carácter real, además de los censos por layout. Los teoremas con
`#print axioms` usan sólo `[propext, Classical.choice, Quot.sound]`; los `decide` de censos y el
cálculo del carácter no dependen de axioma alguno. 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`.

`verificar_geometria_b2b.py --layout L --chevalley-verlinde-a2` añade el bloque
`chevalley_verlinde_a2`; sin el flag la salida sigue siendo **byte a byte** la de `6d7a8db` en los
4 layouts × (11 flags sueltos + 55 pares + combo de 11) y los 6 recibos base. El bloque se
recalcula con `_chevalley_verlinde_a2_layout` (sin importar `homologia_z12`) y debe coincidir clave
por clave; mutar un byte da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --chevalley-verlinde-a2
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --chevalley-verlinde-a2
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **32 módulos y 185 teoremas** con axiomas;
`estado.py --verificar` RC 0 con **67 artefactos**; `kernel_separacion_exacta.py --self-test` RC 0;
`homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** Lean certifica identidades algebraicas enteras y los totales de los cuatro
layouts; el carácter `Φ` es una lectura del borde, no una nueva teoría de representaciones del
material. `S` es la matriz de caracteres de `ℤ/3` (el anillo de fusión de H24), no la `S` modular
de una teoría de Chern–Simons con niveles; la coincidencia formal con Verlinde se limita al grupo
cíclico de orden `3`. Que `n₁ = n₂` sea exacto en estos bordes no prueba que lo sea en cualquier
layout futuro: el certificado Python lo exige y fallaría si dejara de cumplirse.

---

## 40. `H28`: pesos dominantes de `A2`, Casimir `3C₂` y energía exacta del borde

H27 cerró el polinomio de Chevalley–Weyl y los caracteres de Verlinde. H28 baja del álgebra al
borde: usa la teoría de pesos dominantes de `A2` para pesar cada paso de la frontera y separa dos
lecturas de energía que el plan confundía.

**`H28_1` — dualidad Cartan–Killing y Casimir.** Con la matriz de Cartan y su inversa escalada

```
C = [[2,−1],[−1,2]],        3C⁻¹ = [[2,1],[1,2]],        C · (3C⁻¹) = 3I,
3C₂(a,b) = a² + ab + b² + 3a + 3b,
2 · 3C₂(a,b) = 2(a²+ab+b²) + 2 · 3(a+b),
```

donde `2(a²+ab+b²)` es la forma de Killing y `3(a+b)` el término `rho`
(`cartan_inversa_escalada`, `casimir_forma_cartan`, `casimir_rho`, `casimir_weyl_identidad`).

**`H28_2` — dimensión de Weyl y los 15 pesos dominantes.** Para todo `(a,b) ∈ ℤ²`,

```
dim(a,b) = (a+1)(b+1)(a+b+2) / 2,
```

y el numerador es siempre par, de modo que `2·dim(a,b)` es el numerador sin división truncada
(`weyl_par`, `weyl_dim_entera`). Los 15 pesos dominantes de nivel `≤ 4` (`a,b ≥ 0`, `a+b ≤ 4`)
dan, en el orden por niveles del generador:

| `(a,b)` | `dim` | `3C₂` | trialidad `(a−b) mod 3` |
|---|---|---|---|
| `(0,0)` | 1 | 0 | 0 |
| `(1,0)`, `(0,1)` | 3, 3 | 4, 4 | 1, 2 |
| `(2,0)`, `(0,2)`, `(1,1)` | 6, 6, 8 | 10, 10, 9 | 2, 1, 0 |
| `(3,0)`, `(0,3)`, `(2,1)`, `(1,2)` | 10, 10, 15, 15 | 18, 18, 16, 16 | 0, 0, 1, 2 |
| `(4,0)`, `(0,4)`, `(3,1)`, `(1,3)`, `(2,2)` | 15, 15, 24, 24, 27 | 28, 28, 25, 25, 24 | 1, 2, 2, 1, 0 |

(`dominantes_quince`, `dominantes_cota`, `dominantes_dim`, `dominantes_casimir`,
`dominantes_trialidad`). Las dimensiones son las de las representaciones de `A2`; la trialidad es
la clase en `ℤ/3` que ya usaba el color de H24.

**`H28_3` — denominador de Weyl.** El denominador

```
Δ(x₁,x₂,x₃) = ∏_{i<j} (x_i − x_j)
```

es la forma alternante `Σ x_i²x_j − x_i²x_k` (`denominador_weyl_a2`, comprobado además en la caja
`[−3,3]³`, 343 casos) y, en coordenadas de Coxeter, coincide con la cúbica de Weyl de H25:

```
Δ(a, c, −a−c) = I₃(a,c)   (denominador_coxeter).
```

**`H28_4` — energía exacta del borde.** Un ciclo de frontera tiene pasos de raíz simple (`Q = 1`),
pasos dobles (`Q = 4`) y pasos de peso de color `1` o `2` (`Q = 3`); con `a` pasos `Q=1`, `b` pasos
`Q=4` y `n₁ = n₂` pesos de cada color:

```
E_Q   = a + 4b + 3(n₁+n₂)      (energía real: ΣQ),
E_red = a + b + 6n₁             (energía reducida: colapsa los dobles),
E_Q − L   = 3b + 4n₁,   E_Q − Φ = 3b + 7n₁,   E_Q − E_red = 3b,
```

con `L = a+b+n₁+n₂` la longitud de la frontera y `Φ = a+b−n₁` el carácter real de H27
(`energia_paso_balanceada`, `energia_reducida`). Las cifras reales:

| layout | `a` (`Q=1`) | `b` (`Q=4`) | `n₁=n₂` | `E_Q` | `E_red` | `L` | `Φ` | caras |
|---|---|---|---|---|---|---|---|---|
| H14 | 74 | 21 | 36 | **374** | 311 | 167 | 59 | 77 |
| H15 | 76 | 22 | 38 | **392** | 326 | 174 | 60 | 77 |
| H14\{57} | 72 | 21 | 35 | **366** | 303 | 163 | 58 | 76 |
| corona H16 | 218 | 45 | 84 | **902** | 767 | 431 | 179 | 101 |
| **total** | **440** | **109** | **193** | **2034** | **1707** | **935** | **356** | **331** |

Aquí está la corrección de H28 al plan: la frontera **sí** tiene pasos dobles con `Q = 4` (109 en
total), de modo que la energía real es `2034`; los `1707` que figuraban en el plan son la energía
reducida, no `ΣQ`. La diferencia es exactamente `2034 − 1707 = 327 = 3 · 109`. Las leyes
`E_Q − L = 4n₁` y `E_Q − Φ = 7n₁` del plan sólo valen para la energía reducida (o cuando no hay
dobles); las correctas son `3b + 4n₁` y `3b + 7n₁`.

**`H28_5` — dos clases de cara.** Las `331` caras se reparten en sólo dos clases
`(L, a, b, n₁, n₂, Φ, E_Q)`:

| clase | caras | comprobación |
|---|---|---|
| `(13,6,1,3,3,4,28)` | **181** | `6 + 4·1 + 3·6 = 28`, `6+1+3+3 = 13`, `6+1−3 = 4` |
| `(14,8,0,3,3,5,26)` | **150** | `8 + 0 + 3·6 = 26`, `8+0+3+3 = 14`, `8+0−3 = 5` |

(`cara_clase_uno`, `cara_clase_dos`, `total_caras`, `total_caras_uno`, `total_caras_dos`). Cada
clase satisface las tres leyes y el reparto por layout es `39/38`, `40/37`, `39/37`, `63/38`.

**`H28_6` — certificado en Lean y paquete B2B.** `WeylCasimirA2H28.lean` (214 líneas, generado,
sin Mathlib) prueba la dualidad, la identidad de Casimir, la dimensión entera de los 15 pesos, el
denominador de Weyl y las leyes y censos de energía. Los `#print axioms` usan sólo
`[propext, Classical.choice, Quot.sound]`; los `decide` de censos y totales no dependen de axioma
alguno. 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`; compila en ~8 s (≤35 s).

`verificar_geometria_b2b.py --layout L --weyl-casimir-a2` añade el bloque `weyl_casimir_a2`; sin el
flag la salida sigue siendo **byte a byte** la de `779afc1` en los 4 layouts × (13 flags sueltos +
78 pares + combo de 13) y los 6 recibos base. El bloque se recalcula con
`_weyl_casimir_a2_layout` (sin importar `homologia_z12`) y debe coincidir clave por clave; mutar un
byte da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --weyl-casimir-a2
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --weyl-casimir-a2
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **33 módulos y 199 teoremas** con axiomas;
`estado.py --verificar` RC 0 con **68 artefactos**; `kernel_separacion_exacta.py --self-test` RC 0;
`homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** Lean certifica identidades algebraicas enteras y los censos de los cuatro
layouts. `E_Q` es una lectura exacta del borde (cada paso pesado por la norma de Eisenstein de su
dirección), no una energía física ni una medida de fabricabilidad. Acoplar los 15 pesos dominantes
al censo de pasos es una lectura algebraica del borde, no una teoría de representaciones del
material. Que `n₁ = n₂` y que sólo aparezcan dos clases de cara son hechos de estos cuatro layouts:
el certificado Python los exige y fallaría si un layout futuro los rompiera.

## 41. `H29`: leyes por tesela, doble conteo y partición de Kostant–Weyl

H28 pesó el borde con los 15 pesos dominantes de `A2`. H29 sube de la arista a la **cara** y cierra
tres piezas: una ley universal por tesela, el doble conteo interior/frontera y la partición de
Kostant con los caracteres de `𝔰𝔩₃`. También corrige una afirmación errónea sobre el centro de
`SU(3)`.

**`H29_1` — ley universal por cara.** Cada cara de los cuatro layouts tiene `n₁ = n₂ = 3` pesos de
cada color, `a` pasos `Q = 1` y `b` pasos `Q = 4`. Entonces

```
L = a + b + 6,        Φ = a + b − 3,        E_Q = a + 4b + 18,
a + 2b = 8,   E_Q + 2L = 54,   E_Q + 2Φ = 36,   L + b = 14,   Φ + b = 5.
```

Las cinco constantes se cumplen en **331/331** caras. Las dos únicas clases de H28,
`(L,a,b,n₁,n₂,Φ,E_Q) = (13,6,1,3,3,4,28)` con `181` caras y `(14,8,0,3,3,5,26)` con `150`, cumplen
ambas `a + 2b = 8` (`6 + 2·1` y `8 + 2·0`). Con `n₁ = n₂ = 3`, las cuatro últimas no son
independientes: salen de `a + 2b = 8`,

```
E_Q + 2L = 3(a+2b) + 30 = 54,      E_Q + 2Φ = 3(a+2b) + 12 = 36,
L + b = (a+2b) + 6 = 14,           Φ + b = (a+2b) − 3 = 5,
```

y `a + 2b = 8` obliga a `a` par (`a = 2(4−b)`). Eso es lo que prueba
`tesela_conservacion_universal`, con `tesela_energia_universal` y `tesela_paridad`.

**`H29_2` — doble conteo interior/frontera.** Cada arista interior pertenece a dos caras y cada
arista de frontera a una. Para cualquier peso aditivo `w` sobre aristas,

```
Σ_{caras C} Σ_{e ∈ C} w(e) = 2 · w(aristas interiores) + w(aristas de frontera).
```

Con `w = a + 2b`, `w = L` y `w = E_Q + 2L`:

| layout | caras | `a+2b` | `L` | `E_Q+2L` |
|---|---|---|---|---|
| H14 | 77 | `616 = 2·250 + 116` | `1039 = 2·436 + 167` | `4158 = 2·1725 + 708` |
| H15 | 77 | `616 = 2·248 + 120` | `1038 = 2·432 + 174` | `4158 = 2·1709 + 740` |
| H14\{57} | 76 | `608 = 2·247 + 114` | `1025 = 2·431 + 163` | `4104 = 2·1706 + 692` |
| corona H16 | 101 | `808 = 2·250 + 308` | `1351 = 2·460 + 431` | `5454 = 2·1845 + 1764` |
| **total** | **331** | **`2648 = 8·331`** | **4453** | **`17874 = 54·331`** |

La identidad es combinatoria (vale para cualquier 2-complejo); los valores concretos son del censo
de estos layouts. El certificado Python comprueba además que el número de aristas de cara coincide
con `2·(interiores) + (frontera)`. El cuarto peso da `E_Q + 2Φ = 11916 = 36·331`.

**`H29_3` — los ciclos no heredan las constantes de cara.** Los seis ciclos de frontera suman
`L = 935` y `a + 2b = 658`:

| layout | ciclos (`L`) | `a+2b` de cada ciclo |
|---|---|---|
| H14 | `157`, `10` | `110`, `6` |
| H15 | `174` | `120` |
| H14\{57} | `163` | `114` |
| corona H16 | `421`, `10` | `302`, `6` |

En un ciclo `n₁ = n₂` es `34`, `2`, `38`, `35`, `84`, `2`, no `3`, y `a+2b = 110`, no `8`. Las
constantes `54` y `36` son **leyes de cara**; exigirlas en la frontera es un error de nivel. Lo que
sí se conserva en todo ciclo es el balance de colores (`n₁ = n₂`) y la clausura del contorno.

**`H29_4` — partición de Kostant.** Para `v = pα₁ + qα₂` con `p, q ≥ 0`,

```
K(p,q) = min(p,q) + 1,        m_λ(μ) = Σ_{w ∈ S₃} (−1)^w K(w(λ+ρ) − (μ+ρ)).
```

Se calcula en una caja acotada y se filtra por `m_λ(μ) > 0`; el adjunto `λ = α₁+α₂ = (1,1)` tiene
`m(0,0) = K(1,1) = 2` y `Σ_μ m(μ) = 8 = 6·1 + 2`: seis raíces con multiplicidad `1` y el cero con
multiplicidad `2` (`kostant_dim_adjunta`). La partición del adjunto es la del álgebra, no la del
material. La versión errónea `6·K(1,1) + 2 = 14` contaba dos veces las raíces.

**`H29_5` — caracteres de `𝔰𝔩₃` y corrección del centro.** `diag(1, ω, ω²)` **no** es central en
`SU(3)`; el centro es `ℤ/3 = {I, ωI, ω²I}`. El carácter de Weyl en ese toro es

```
χ_λ(diag(1,ω,ω²)) = Σ_μ m_λ(μ) · ω^{b(μ)},
```

donde `b(μ)` es el segundo label de Dynkin del peso `μ`. En los 15 dominantes vale `1` en `1`, `10`
y `10̄`, `−1` en `8` y `0` en el resto (`3`, `3̄`, `6`, `6̄`, `15`, `15̄`, `24`, `24̄`, `27`). El carácter
central verdadero es `χ_λ(ωI) = ω^{trialidad} · dim`:

| `λ` | `dim` | trialidad | `χ(diag(1,ω,ω²))` | `χ(ωI)` |
|---|---|---|---|---|
| `(0,0)` | 1 | 0 | 1 | 1 |
| `(1,0)`, `(0,1)` | 3 | 1, 2 | 0, 0 | `3ω`, `3ω²` |
| `(2,0)`, `(0,2)` | 6 | 2, 1 | 0, 0 | `6ω²`, `6ω` |
| `(1,1)` | 8 | 0 | −1 | 8 |
| `(3,0)`, `(0,3)` | 10 | 0, 0 | 1, 1 | 10, 10 |
| `(2,1)`, `(1,2)` | 15 | 1, 2 | 0, 0 | `15ω`, `15ω²` |
| `(4,0)`, `(0,4)` | 15 | 1, 2 | 0, 0 | `15ω`, `15ω²` |
| `(3,1)`, `(1,3)` | 24 | 2, 1 | 0, 0 | `24ω²`, `24ω` |
| `(2,2)` | 27 | 0 | 0 | 27 |

**`H29_6` — certificado en Lean y paquete B2B.** `ConservacionTeselaWeylA2H29.lean` (230 líneas,
generado, sin Mathlib) prueba la ley universal, la energía, la paridad, las dos clases de cara, los
totales por layout, el doble conteo, `K(p,q) = min(p,q)+1`, la partición del adjunto y la tabla de
caracteres. Los teoremas aritméticos y los censos no dependen de axioma alguno; los estructurales
usan sólo `[propext, Quot.sound]`. 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`; 0
warnings.

`verificar_geometria_b2b.py --layout L --conservacion-tesela-weyl-a2` añade el bloque
`conservacion_tesela_weyl_a2` (caras, clases, leyes, sumas, aristas, doble conteo, ciclos, frontera,
multiplicidades, adjunto y caracteres). Sin el flag la salida sigue siendo **byte a byte** la de
`8e467fa` en los 4 layouts × (13 flags sueltos + 78 pares + combo de 13) y los 6 recibos base
(`bad = 0`, 374 corridas). El bloque se recalcula con `_conservacion_tesela_weyl_a2_layout` (sin
importar `homologia_z12`) y debe coincidir clave por clave; mutar un byte da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --conservacion-tesela-weyl-a2
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --conservacion-tesela-weyl-a2
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **34 módulos y 219 teoremas** con axiomas;
`estado.py --verificar` RC 0 con **69 artefactos**; `kernel_separacion_exacta.py --self-test` RC 0;
`homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** La ley `a + 2b = 8` y las dos clases de cara son hechos de **estos cuatro
layouts**: el certificado Python los exige y fallaría si un layout futuro los rompiera; no es un
teorema para todo layout. El doble conteo sí es una identidad combinatoria general. La partición de
Kostant y los caracteres son álgebra de `𝔰𝔩₃`; no son una teoría de representaciones del material
ni una medida de fabricabilidad. `χ(diag(1,ω,ω²))` no es un carácter central: el centro de `SU(3)`
es `ℤ/3` y el carácter central es `χ(ωI)`. La corrección queda registrada porque la propuesta
inicial lo trataba como central.

## 42. `H30`: índice de Dynkin entero y Euler celular de los cuatro parches

H29 cerró las leyes por tesela. H30 une dos invariantes enteros que hasta ahora vivían separados:
el **segundo índice de Dynkin** de `A2` (álgebra de Lie) y la **característica de Euler celular**
`χ = V − E + F` de los cuatro parches (topología). La unión es una identidad de normalización, no
una teoría nueva del material.

**Normalización.** Se usa `I₂(a,b) = dim(a,b) · 3C₂(a,b) / 12`, donde
`3C₂ = a² + ab + b² + 3a + 3b` y `dim = (a+1)(b+1)(a+b+2)/2`. `I₂` es **el doble** del índice de
Dynkin físico `T(R) = dim·C₂ / dim(adj)` (porque `dim(adj) = 8` y `3C₂` es tres veces `C₂`); por
eso también `T(R)` es entero. La normalización se declara de forma explícita para no confundir
`T(R)` con `I₂`.

**`H30_1` — fórmula extraña de Freudenthal–de Vries.** Con `ρ = (1,1)`, `(ρ,ρ) = 2`, `h∨ = 3` y
`dim(8) = 8`:

```
12·(ρ,ρ) = h∨·dim(8) = 24,        3C₂(ρ) = 9 = 3·h∨,
8·3C₂(ρ) = 8·9 = 72 = 12·6,        12·(ρ,ρ) = 24 = 3·8.
```

Lo que certifica Lean es la forma entera `12·2 = 3·8 = 24` y `casimir3 1 1 = 3·h∨ = 9`
(`freudenthal_de_vries_a2`). No se formaliza aquí el teorema general de Freudenthal–de Vries: sólo
esta evaluación exacta en `A2`.

**`H30_2` — índice de Dynkin entero.** En los 15 pesos dominantes con `a,b ≥ 0`, `a+b ≤ 4`:

| `λ` | `dim` | `3C₂` | `I₂` |
|---|---|---|---|
| `(0,0)` | 1 | 0 | 0 |
| `(1,0)`, `(0,1)` | 3 | 4 | 1, 1 |
| `(2,0)`, `(0,2)` | 6 | 10 | 5, 5 |
| `(1,1)` | 8 | 9 | 6 |
| `(3,0)`, `(0,3)` | 10 | 18 | 15, 15 |
| `(2,1)`, `(1,2)` | 15 | 16 | 20, 20 |
| `(4,0)`, `(0,4)` | 15 | 28 | 35, 35 |
| `(3,1)`, `(1,3)` | 24 | 25 | 50, 50 |
| `(2,2)` | 27 | 24 | 54 |

La tabla real es `[0,1,1,5,5,6,15,15,20,20,35,35,50,50,54]` y los **15 residuos** de
`dim·3C₂` módulo `12` son `0`. Dos correcciones a la propuesta inicial: el orden de los pares
`(2,0),(0,2)` da `5,5` (no `6,5`) y el valor de `(2,2)` es `54`, no `27` (el `27` es `dim`, no
`I₂`). `indice_dynkin_dominantes` e `indice_dynkin_tabla` fijan la tabla; `indice_dynkin_caja`
prueba la integralidad en la caja `0 ≤ a`, `0 ≤ b`, `a+b ≤ 4` por casos con `omega`, sin afirmar
el `∀` general (que no se formaliza aquí).

**`H30_3` — aditividad tensorial.** Con `3 ⊗ 3̄ = 8 ⊕ 1` y `3 ⊗ 3 = 6 ⊕ 3̄`:

```
I₂(3)·dim(3̄) + I₂(3̄)·dim(3) = 1·3 + 1·3 = 6 = I₂(8) + I₂(1) = 6 + 0,
I₂(3)·dim(3) + I₂(3)·dim(3) = 1·3 + 1·3 = 6 = I₂(6) + I₂(3̄) = 5 + 1.
```

Ambas dan `6 = 6` (`dynkin_aditividad_tensorial`). Es la compatibilidad de `I₂` con las
descomposiciones de `𝔰𝔩₃`, no una descomposición del material.

**`H30_4` — Euler celular y escisión.** En el 2-complejo de caras de cada parche,

```
χ = V − E + F = 2 − b,        Σ_f L(∂f) = 2·E_int + E_bdr,
```

donde `b` es el número de ciclos de frontera. Los cuatro parches se reparten así:

| layout | `V` | `E` | `F` | `χ` | `E_int` | `E_bdr` | ciclos | `ΣL` | tipo |
|---|---|---|---|---|---|---|---|---|---|
| H14 | 526 | 603 | 77 | 0 | 436 | 167 | 2 | 1039 | anillo |
| H15 | 530 | 606 | 77 | 1 | 432 | 174 | 1 | 1038 | disco |
| H14\{57} | 519 | 594 | 76 | 1 | 431 | 163 | 1 | 1025 | disco |
| corona H16 | 790 | 891 | 101 | 0 | 460 | 431 | 2 | 1351 | anillo |
| **total** | **2365** | **2694** | **331** | **2** | **1759** | **935** | **6** | **4453** | |

`Σ χ = 0 + 1 + 1 + 0 = 2` y `ΣL = 4453 = 2·1759 + 935`. La escisión de una cara convierte un
disco (`χ = 1`) en un anillo (`χ − 1 = 0`), que es exactamente la relación H14 → H14\{57}.
**Corrección registrada:** la propuesta inicial asignaba H14 a disco y H14\{57} a anillo; la
medición real es la inversa (H14 es anillo, H14\{57} es disco). La identidad `V − E + F = 2 − b` y
la incidencia `ΣL = 2E_int + E_bdr` sí son generales para un complejo celular conexo de este tipo;
los valores concretos son de estos cuatro layouts (`euler_escision_tesela` prueba la escisión
algebraica).

**`H30_5` — certificado en Lean y paquete B2B.** `IndiceDynkinEulerA2H30.lean` (120 líneas, 4438
bytes, generado, sin Mathlib) prueba Freudenthal–de Vries, la integralidad en los 15 dominantes y
la caja acotada, la tabla `I₂`, la aditividad tensorial, la escisión, los `V,E,F,χ,ciclos` de los
cuatro parches, la suma `Σχ = 2` y las cuatro identidades de incidencia más su total. 0 `sorry`, 0
`admit`, 0 `axiom` propio, 0 `native_decide`, 0 warnings; los teoremas aritméticos no dependen de
axioma alguno y los estructurales usan sólo `[propext, Quot.sound]`.

`verificar_geometria_b2b.py --layout L --indice-dynkin-euler-a2` añade el bloque
`indice_dynkin_euler_a2` (representaciones con `dim, 3C₂, I₂`, tabla, residuos, Freudenthal,
tensor, `V/E/F/χ/interior/frontera/ciclos/ΣL` y tipo). Sin el flag la salida es **byte a byte** la
de `c9beff1` en los 4 layouts × (14 flags sueltos + 91 pares + combo de 14) y los 6 recibos base
(`bad = 0`, 430 corridas). El bloque se recalcula con `_indice_dynkin_euler_a2_layout` (reutiliza
`_topologia_layout` y `_celdas`, sin importar `homologia_z12`) y debe coincidir clave por clave;
mutar un byte da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --indice-dynkin-euler-a2
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --indice-dynkin-euler-a2
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **35 módulos y 235 teoremas** con axiomas;
`estado.py --verificar` RC 0 con **70 artefactos**; `kernel_separacion_exacta.py --self-test` RC 0;
`homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** La integralidad de `I₂` se certifica en los 15 dominantes y en la caja
acotada `a+b ≤ 4`, no como teorema para todo `(a,b)`. `I₂` es el doble del índice físico `T(R)`;
la normalización se declara. Freudenthal–de Vries se evalúa en `A2`, no se formaliza en general. La
asignación anillo/disco y los conteos `V,E,F` son de **estos cuatro layouts**; las identidades
`χ = 2 − b` e incidencia son combinatorias. Nada de esto decide fabricabilidad ni el valor físico
de una representación.

## 43. `H31`: Gauss–Bonnet combinatorio y fusión tensorial de `A2`

H30 cerró el índice de Dynkin entero y el Euler celular. H31 cierra el lado **tensorial** de `sl3`
y el **defecto angular** de los cuatro parches: una identidad de Gauss–Bonnet puramente
combinatoria, la cirugía `H14 → LIMPIO` con su vector exacto y las cuatro fusiones de
representaciones que hasta ahora sólo se habían comprobado a mano.

**Defectos enteros.** En el 2-complejo celular de caras se define, para cada vértice y cada cara,

```
δ_V(v) = 2 − deg(v) + f(v),        δ_F(f) = 2 − L(∂f),
```

donde `deg(v)` es el grado en el 1-esqueleto, `f(v)` el número de caras que inciden en `v` y
`L(∂f)` el perímetro de la cara. Como cada cara aporta sus vértices una vez,
`Σ_v f(v) = Σ_f L(∂f)`; al sumar, el término de incidencia se cancela:

```
Σ_v δ_V(v) + Σ_f δ_F(f) = 2V − 2E + Σ_f f + 2F − Σ_f L = 2(V − E + F) = 2χ.
```

**Medición en los cuatro parches.** Todos los vértices son interiores (`δ_V = 2`) o de borde simple
(`δ_V = 1`): **no hay vértices de pinzamiento** (`δ_V ≤ 0`) en ninguno de los cuatro layouts. Es una
corrección a la propuesta inicial, que anticipaba pinzamientos; el defecto negativo vive en las
caras (`δ_F = 2 − L < 0`, porque `L = 13` o `14`).

| layout | `V` | `E` | `F` | `χ` | `Σδ_V` | `Σδ_F` | interior | borde | pinza | caras `L=14` / `L=13` |
|---|---|---|---|---|---|---|---|---|---|---|
| H14 | 526 | 603 | 77 | 0 | 885 | −885 | 359 | 167 | 0 | 38 / 39 |
| H15 | 530 | 606 | 77 | 1 | 886 | −884 | 356 | 174 | 0 | 37 / 40 |
| H14\{57} | 519 | 594 | 76 | 1 | 875 | −873 | 356 | 163 | 0 | 37 / 39 |
| corona H16 | 790 | 891 | 101 | 0 | 1149 | −1149 | 359 | 431 | 0 | 38 / 63 |
| **total** | **2365** | **2694** | **331** | **2** | **3795** | **−3791** | **1430** | **935** | **0** | **150 / 181** |

Se cumple en cada fila `Σδ_V + Σδ_F = 2χ` (`0, 2, 2, 0`), el censo `2·interior + borde = Σδ_V`
(porque no hay pinzamientos ni `δ_V > 2`) y en el total `3795 − 3791 = 4 = 2·2`. Los perímetros
suman `150·14 + 181·13 = 4453`, y `Σδ_F = −(12·150 + 11·181) = −3791`, coherente con
`δ_F = 2 − L = −12` para `L = 14` y `−11` para `L = 13`.

**Cirugía `H14 → LIMPIO`.** Quitar la cara `57` elimina `7` vértices, `9` aristas y `1` cara:

```
(526 − 7) − (603 − 9) + (77 − 1) = 1,
```

es decir `χ: 0 → 1`. El vector `(7, 9, 1)` es exacto y `7 − 9 + 1 = −1 = χ_antes − χ_despues`
(quitar una cara sube `χ` en `+1`). `cirugia_pinzamiento_h14_limpio` prueba las tres componentes,
la conservación del vector y el salto de `χ`.

**Fusiones tensoriales de `sl3`.** Para cada fusión se comprueba a la vez la dimensión, el índice
de Dynkin ponderado y el Casimir cuadrático ponderado:

```
3 ⊗ 3̄ = 8 ⊕ 1:            dim 9 = 9,        I₂ 6 = 6,          Casimir 72 = 72,
3 ⊗ 3  = 6 ⊕ 3̄:            dim 9 = 9,        I₂ 6 = 5 + 1,      Casimir 72 = 60 + 12,
3 ⊗ 8  = 15 ⊕ 6̄ ⊕ 3:       dim 24 = 24,      I₂ 26 = 20 + 5 + 1, Casimir 312 = 240 + 60 + 12,
8 ⊗ 8  = 27 ⊕ 10 ⊕ 10̄ ⊕ 8 ⊕ 8 ⊕ 1:
                           dim 64 = 64,      I₂ 96 = 54+15+15+6+6+0,
                           Casimir 1152 = 648+180+180+72+72+0.
```

La identidad usada es `dim(U)·dim(W) = Σ_R dim(R)`,
`I₂(U)·dim(W) + I₂(W)·dim(U) = Σ_R I₂(R)` y
`dim(U)·dim(W)·(3C₂(U) + 3C₂(W)) = Σ_R dim(R)·3C₂(R)`. `3 ⊗ 8` usa `6̄ = (0,2)`; en `8 ⊗ 8` el
adjunto `(1,1)` aparece con multiplicidad `2`.

**Certificado en Lean y paquete B2B.** `CasimirTensorGaussBonnetA2H31.lean` (131 líneas, 5176
bytes, generado, sin Mathlib) prueba `gauss_bonnet_combinatorio_2d` (la cancelación abstracta de la
incidencia), las cuatro evaluaciones `δ_V + δ_F = 2χ`, el total, el censo `censo_vertices`, la
cirugía `cirugia_pinzamiento_h14_limpio` y las doce identidades de `casimir_tensor_sl3_identidades`.
0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`, 0 warnings; los teoremas aritméticos no
dependen de axioma alguno y el estructural `gauss_bonnet_combinatorio_2d` usa sólo
`[propext, Quot.sound]` (vía `omega`).

`verificar_geometria_b2b.py --layout L --casimir-tensor-gauss-bonnet-a2` añade el bloque
`casimir_tensor_gauss_bonnet_a2`: `gauss_bonnet` (`V/E/F/χ`, `Σδ_V`, `Σδ_F`, suma, censo
interior/borde/pinza/otros, perímetros y defecto de caras) y `tensor` (las cuatro fusiones con
`U`, `W`, descomposición y las tres aditividades). Sin el flag la salida es **byte a byte** la de
`3f04e27` en los 4 layouts × (15 flags sueltos + 105 pares + combo de 15) y los 6 recibos base
(`bad = 0`, 490 corridas). El bloque se recalcula con `_casimir_tensor_gauss_bonnet_a2_layout`
(reutiliza `_topologia_layout` y `_celdas`, sin importar `homologia_z12`) y debe coincidir clave por
clave; mutar un byte da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --casimir-tensor-gauss-bonnet-a2
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --casimir-tensor-gauss-bonnet-a2
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **36 módulos y 244 teoremas** con axiomas;
`estado.py --verificar` RC 0 con **71 artefactos**; `kernel_separacion_exacta.py --self-test` RC 0;
`homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** Gauss–Bonnet se certifica en la forma combinatoria
`Σδ_V + Σδ_F = 2χ` y en los cuatro layouts concretos; el censo «sin pinzamientos» es de **estos**
parches, no de todo complejo. La integralidad de `I₂` sigue acotada a los 15 dominantes y a la caja
`a+b ≤ 4`. Las fusiones se verifican como identidades numéricas de `dim`, `I₂` y Casimir, no como
reglas de Littlewood–Richardson generales. Nada de esto decide fabricabilidad ni el valor físico de
una representación.

## 44. `H32`: norma ciclotómica de `Z[ζ₁₂]`, anomalía cúbica de `A2` y Hodge–Euler discreto

H31 cerró Gauss–Bonnet y las fusiones tensoriales de `sl3`. H32 conecta tres piezas que hasta
ahora vivían separadas: la **norma** del anillo ciclotómico `Z[ζ₁₂]`, la **anomalía cúbica** de las
representaciones dominantes de `A2` y el **pegado discreto** de Euler–Hodge y Mayer–Vietoris.

**Norma de `Z[ζ₁₂]`.** Con `x = ζ₁₂`, `x⁴ = x² − 1`, un elemento es
`z = a₀ + a₁x + a₂x² + a₃x³`. Se definen

```
U = a₀² − a₂² + 2a₁a₃ + a₃²,        W = 2a₀a₂ + a₂² − a₁² − 2a₁a₃,
N(z) = U² + UW + W².
```

La identidad

```
4N = (2U + W)² + 3W²
```

prueba `N ≥ 0` y `N(z) = 0` sólo si `U = W = 0`. El producto de `Z[ζ₁₂]` induce sobre el par
`(U, W)` exactamente el producto de Eisenstein de `Z[ω]` (`ω² + ω + 1 = 0`), de donde
`N(zw) = N(z)N(w)`. Los generadores canónicos dan:

| `z` | `1` | `ζ₁₂` | `1 − ζ₁₂` | `1 + ζ₁₂²` |
|---|---|---|---|---|
| `N(z)` | 1 | 1 | 1 | 9 |
| puente `A2` | `dim(1) = 1` | `dim(1) = 1` | `dim(1) = 1` | `3C₂(8) = 9` |

**Anomalía cúbica de `A2`.** Para la representación dominante `(p,q)`,

```
A3(p,q) = (p−q)(p+2q+3)(2p+q+3)(p+1)(q+1)(p+q+2) / 120.
```

Es entera en la caja `p, q ≥ 0`, `p + q ≤ 4`; se anula en las autoconjugadas `(p,p)`, es
antisimétrica `A3(p,q) + A3(q,p) = 0` y toma en los 15 dominantes

```
0, 1, −1, 7, −7, 0, 27, −27, 14, −14, 77, −77, 64, −64, 0.
```

La anomalía se conserva en las cinco fusiones (cada igualdad usa
`dim(W)·A3(U) + dim(U)·A3(W) = Σ_R A3(R)`):

```
3 ⊗ 3̄ = 8 ⊕ 1:            3·1 + 3·(−1) = 0  = 0 + 0,
3 ⊗ 3  = 6 ⊕ 3̄:            3·1 + 3·1    = 6  = 7 + (−1),
3 ⊗ 6  = 10 ⊕ 8:           6·1 + 3·7    = 27 = 27 + 0,
3 ⊗ 8  = 15 ⊕ 6̄ ⊕ 3:       8·1 + 3·0    = 8  = 14 + (−7) + 1,
8 ⊗ 8  = 27 ⊕ 10 ⊕ 10̄ ⊕ 8 ⊕ 8 ⊕ 1:
                           8·0 + 8·0    = 0  = 0 + 27 − 27 + 0 + 0 + 0.
```

**Hodge–Euler y Mayer–Vietoris.** `χ = b₀ − b₁ + b₂` reproduce el Euler celular:
el anillo aporta `(1,2,1)` y el disco `(1,0,0)`; la esfera total `(1,0,1)` da `χ = 2`. La suma de
los cuatro parches es `0 + 1 + 1 + 0 = 2` y la suma de defectos es
`(885 − 885) + (886 − 884) + (875 − 873) + (1149 − 1149) = 4 = 2·2`. El pegado es aditivo sin
corrección: `Σ(V − E + F)` y `Σ(δ_V + δ_F)` se reparten sin término cruzado.

**Certificado en Lean.** `AnomaliaCubicaHodgeNormaZ12H32.lean` (338 líneas, 13 624 bytes, sin
Mathlib) prueba los 34 teoremas: `norma_suma`, `norma_no_negativa`, `norma_cero_iff`,
`norma_multiplicativa`, los cuatro generadores, el puente `norma_puente_casimir`, la integralidad
`anomalia_caja_entera`, la tabla, la antisimetría y las cinco fusiones, más `hodge_euler_rango`, los
seis valores de parche/total, `euler_encolado`, `curvatura_encolado` y los tres cierres
`mayer_vietoris_euler/curvatura/total`. 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`,
0 warnings. Los teoremas aritméticos no dependen de axioma alguno; los estructurales usan sólo
`[propext, Quot.sound]`.

`verificar_geometria_b2b.py --layout L --anomalia-cubica-hodge-norma-z12` añade el bloque
`anomalia_cubica_hodge_norma_z12`: `norma` (unidades y multiplicatividad), `anomalia` (tabla,
pesos, antisimetría y cinco fusiones) y `hodge` (`V/E/F/χ`, `b`, defectos y tipo). Sin el flag la
salida es **byte a byte** la de `a82c830` en los 4 layouts × 18 combinaciones de flags y los 6
recibos base (`bad = 0`, 78 corridas). El bloque se recalcula con
`_anomalia_cubica_hodge_norma_z12_layout` (reutiliza `_topologia_layout` y `_celdas`, sin importar
`homologia_z12`) y debe coincidir clave por clave; mutar un valor y re-sellar da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --anomalia-cubica-hodge-norma-z12
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --anomalia-cubica-hodge-norma-z12
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **37 módulos y 270 teoremas** con axiomas;
`estado.py --verificar` RC 0; `kernel_separacion_exacta.py --self-test` RC 0;
`homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** La norma se certifica para la presentación `x⁴ = x² − 1` de `Z[ζ₁₂]` y
sobre los generadores indicados; la multiplicatividad se prueba con el homomorfismo explícito a
`Z[ω] × Z[ω]` inducido por `(U,W)`, no como teoría algebraica de números general. La anomalía es
una identidad polinómica entera en la caja `p + q ≤ 4`; no se afirma que todas las representaciones
de `A2` tengan anomalía cero ni se clasifican anomalías globales. Hodge–Euler es combinatorio en
estos cuatro parches; Mayer–Vietoris se comprueba como suma de enteros, no como sucesión exacta
general. Nada de esto decide fabricabilidad ni el valor físico de una representación.


## 45. `H33`: acción de `D12` sobre `Z[ζ₁₂]`, Weyl `A2` y dualidad de Poincaré–Lefschetz

H32 dejó tres estructuras discretas sin certificar: el grupo dihedral que actúa sobre el anillo
`Z[ζ₁₂]`, la capa unitaria y el grupo de Weyl de `A2` con el corrimiento de Casimir, y la dualidad
combinatoria que relaciona un complejo con su dual. H33 las cierra sin salir de `Int`.

**`D12` sobre `Z[ζ₁₂]`.** Con `x = ζ₁₂` y `x⁴ = x² − 1`, la multiplicación por `x` es

```
T(a₀,a₁,a₂,a₃) = (−a₃, a₀, a₁ + a₃, a₂)
```

y la conjugación `x ↦ x⁻¹` es

```
σ(a₀,a₁,a₂,a₃) = (a₀ + a₂, a₁, −a₂, −a₁ − a₃).
```

Se prueban `T⁶ = −1`, `T¹² = 1`, `σ² = 1`, `TσT = σ` y `σTσ = T¹¹`; ambas aplicaciones conservan
la norma ciclotómica de H32. Las `24` aplicaciones `Tᵏ` y `σTᵏ` se distinguen por su huella en
`(1, x)` y forman un conjunto cerrado bajo composición. La órbita de `1` tiene `12` elementos.

**Capa unitaria.** `u² + uw + w² = 1` tiene exactamente las seis unidades de Eisenstein

```
(1,0), (−1,0), (0,1), (0,−1), (1,−1), (−1,1).
```

Las doce raíces `xᵏ` tienen norma `1` y caen en las tres raíces cúbicas `(1,0)`, `(0,−1)`,
`(−1,1)`, cada una con multiplicidad exacta `4` (`4 + 4 + 4 = 12`).

**Weyl `W(A2) = S3` y Casimir desplazado.** Las reflexiones simples

```
s₁(m₁,m₂) = (−m₁, m₁ + m₂),      s₂(m₁,m₂) = (m₁ + m₂, −m₂)
```

son involuciones, conservan `Q = m₁² + m₁m₂ + m₂²` y satisfacen la relación de trenza
`s₁s₂s₁ = s₂s₁s₂`. Sus seis elementos se separan por la huella en `(1,0),(0,1)`. El corrimiento
`(p,q) ↦ (p+1,q+1)` reproduce

```
C₂(p,q) = Q(p+1,q+1) − Q(1,1) = p² + pq + q² + 3p + 3q,
```

y el denominador de Weyl `(p+1)(q+1)(p+q+2)` cambia de signo bajo las dos reflexiones afines:

```
denWeyl(−p−2, p+q+1) = −denWeyl(p,q),
denWeyl(p+q+1, −q−2) = −denWeyl(p,q).
```

**Poincaré y Lefschetz.** La dualidad combinatoria `(V,E,F) ↦ (F,E,V)` conserva
`χ = V − E + F`. Para la identidad `Λ = t₀ − t₁ + t₂ = χ`. En el `12`-gono, la rotación `T` no
fija ningún vértice ni arista (`Λ = 0`) y la conjugación `σ` fija dos vértices y ninguna arista
(`Λ = 2 = χ(Fix σ)` para dos puntos aislados). Los cinco complejos del repositorio quedan sellados:

| complejo | `V` | `E` | `F` | `χ` | dual `χ` |
|---|---:|---:|---:|---:|---:|
| H14 (anillo) | 526 | 603 | 77 | 0 | 0 |
| H15 (disco) | 530 | 606 | 77 | 1 | 1 |
| limpio (disco) | 519 | 594 | 76 | 1 | 1 |
| corona (anillo) | 790 | 891 | 101 | 0 | 0 |
| total (esfera) | 2365 | 2694 | 331 | 2 | 2 |

**Certificado en Lean.** `WeylA2DihedroD12PoincareH33.lean` (392 líneas, 14 125 bytes, sin
Mathlib) declara 17 definiciones, 1 abreviatura y prueba 38 teoremas. 0 `sorry`, 0 `admit`,
0 `axiom` propio, 0 `native_decide`, 0 warnings. Los teoremas de decisión no dependen de axioma
alguno; los estructurales usan sólo `[propext, Quot.sound]`.

`verificar_geometria_b2b.py --layout L --weyl-a2-dihedro-d12-poincare` añade el bloque
`weyl_a2_dihedro_d12_poincare` con cuatro partes: `d12` (orden, huellas, leyes e invariancia de
norma), `capa` (unidades, normas y multiplicidades), `weyl` (huellas, `Q`, trenza, Casimir y
denominador) y `poincare` (`V/E/F/χ`, dual, identidad y celdas fijas `T`/`σ`). Se recalcula con
`_weyl_a2_dihedro_d12_poincare_layout`, sin importar `homologia_z12`. Sin el flag la salida es
**byte a byte** la de `5cad300` en 7 layouts × 20 combinaciones de flags (`bad = 0`, 140 corridas).
Mutar un byte y re-sellar, o mutar un número y re-sellar, da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --weyl-a2-dihedro-d12-poincare
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --weyl-a2-dihedro-d12-poincare
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **38 módulos y 308 teoremas** con axiomas;
`estado.py --verificar` RC 0; `kernel_separacion_exacta.py --self-test` RC 0;
`homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** `D12` actúa sobre la presentación concreta `x⁴ = x² − 1`; no se prueba
que ésta sea la clausura integral maximal ni se clasifican otras presentaciones. La capa unitaria
se enumera por cotas enteras, no por teoría de unidades general. Weyl `S3` se comprueba sobre los
generadores y una caja de pesos; no se reconstruye la teoría de representaciones completa. El
Lefschetz es una instancia 1-dimensional concreta del `12`-gono y la identidad en los cuatro
parches, no un teorema general de punto fijo. Nada de esto decide fabricabilidad ni el valor
físico de una representación.


## 46. `H34`: contorno del Spectre, universalidad de `W(A2)`/`sl3` y Lefschetz combinatorio

H33 cerró `D12` sobre `Z[ζ₁₂]`, la capa unitaria, Weyl `A2` y la dualidad de Poincaré, pero cada
una de esas piezas era una **instancia** medida en el `12`-gono. H34 sube esas instancias a
identidades universales, cierra el contorno de `14` aristas del Spectre y generaliza el Lefschetz a
complejos arbitrarios dados por listas. Todo sigue siendo aritmética exacta sobre `Int`, sin
Mathlib, sin `sorry` y sin axiomas propios.

**Alternancia universal de Weyl.** La altura de un peso es `P(m) = m₁ m₂ (m₁ + m₂)`. Con
`s₁(m₁,m₂) = (−m₁, m₁+m₂)` y `s₂(m₁,m₂) = (m₁+m₂, −m₂)`, H34 prueba **simbólicamente en `Z[X,Y]`**

```
P(s₁(m)) = −P(m),   P(s₂(m)) = −P(m),
P((s₁s₂)(m)) = P(m), P((s₂s₁)(m)) = P(m), P((s₁s₂s₁)(m)) = −P(m),
```

y que `Q(m) = m₁² + m₁m₂ + m₂²` es invariante bajo los seis elementos de `W(A2) = S3`. No hay caja
de pesos: se sustituye en el polinomio y se comparan coeficientes.

**Universalidad aritmética de `sl3`.** Con `dim(p,q) = (p+1)(q+1)(p+q+2)/2`,
`C₂(p,q) = p² + pq + q² + 3p + 3q` e `I₂ = (p+1)(q+1)(p+q+2)C₂/24`, se prueba para todo
`(p,q) ∈ Z²`

```
12 · I₂(p,q) = dim(p,q) · C₂(p,q),
120 · A₃(p,q) = 2 · dim(p,q) · (p−q)(p+2q+3)(2p+q+3).
```

La prueba pasa por divisibilidad exacta: `2 | (p+1)(q+1)(p+q+2)`, `24 | (p+1)(q+1)(p+q+2)C₂` y
`120 | (p−q)(p+2q+3)(2p+q+3)(p+1)(q+1)(p+q+2)`. En Lean se cubren las clases de `p` y `q` módulo
`2`, `3`, `5` y `8`; en Python se recorren completos los residuos módulo `2`, `24` y `120`, que para
un polinomio entero es una prueba universal y no una caja.

**Descomposición en subredes.** `Z[ζ₁₂] = Λ_par ⊕ Λ_impar` con `Λ_par = {(a,0,c,0)}` y
`Λ_impar = {(0,b,0,d)}`. En ambas la norma ciclotómica de H32 colapsa al cuadrado de la forma
hexagonal:

```
N(a,0,c,0) = Q(a,c)²,     N(0,b,0,d) = Q(b,d)².
```

**Contorno exacto del Spectre.** Los `14` vértices

```
(0,0,0,0) (0,−1,0,0) (1,−1,−1,0) (2,−1,−1,0) (3,−1,−1,0) (3,−1,0,0) (3,0,0,−1)
(3,1,0,−1) (2,1,1,−1) (1,1,1,−1) (1,1,1,0) (1,0,1,1) (1,0,0,1) (0,0,0,1)
```

forman un polígono cerrado con `14` aristas unitarias: la suma es `(0,0,0,0)`, hay `12`
direcciones distintas y el conjunto de direcciones es invariante bajo los `24` elementos de `D12`.
Todo se decide con enteros; no hay redondeo ni punto flotante.

**Lefschetz combinatorio general.** Para listas arbitrarias `(l₀,l₁,l₂)` de vértices, aristas y
caras y endomorfismos `(f₀,f₁,f₂)`, H34 define `tr(fᵢ)` como el número de celdas fijas y prueba

```
Λ(f) = tr(f₀) − tr(f₁) + tr(f₂) = χ(Fix(f)) = |Fix₀| − |Fix₁| + |Fix₂|,
```

junto con que los puntos fijos forman un subcomplejo. Se instancia en el `12`-gono (`T`: `Λ = 0`,
`σ`: `Λ = 2`), en el contorno del Spectre (`T`: `Λ = 1`, `σ`: `Λ = 1`) y en los parches del
repositorio (`Λ = χ`).

**Certificado en Lean.** `SpectreContornoWeylUniversalLefschetzH34.lean` (528 líneas, 22 125
bytes, sin Mathlib) declara 12 definiciones y prueba 42 teoremas (27 públicos y 15 auxiliares
privados). 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`, 0 warnings. Los teoremas
estructurales usan sólo `[propext, Classical.choice, Quot.sound]`; varias instancias de decisión no
dependen de axioma alguno.

**B2B.** `verificar_geometria_b2b.py --layout L --spectre-contorno-weyl-lefschetz` añade el bloque
`spectre_contorno_weyl_lefschetz`, recalculado desde cero con
`_spectre_contorno_weyl_lefschetz_layout` (sin importar `homologia_z12`). En
`homologia_z12.py` las funciones son `identidades_universales_sl3`,
`descomposicion_subredes_z12_y_contorno_spectre` y `lefschetz_combinatorio_general`, integradas en
`--self-test`.

```json
{"spectre_contorno_weyl_lefschetz": {
    "weyl": {"altura_alterna": true, "Q_invariante": true, "orden": 6},
    "sl3": {"indice": true, "anomalia": true, "div_2": true, "div_24": true,
            "div_120": true, "ventana": [-8, 8]},
    "subredes": {"par": true, "impar": true, "Q_cuadrado": true,
                 "ventana": [-6, 6]},
    "contorno": {"vertices": 14, "aristas": 14, "unitarias": true,
                 "suma": [0, 0, 0, 0], "direcciones": 12,
                 "d12_invariante": true},
    "lefschetz": {"general": true, "gono": {"T": 0, "sigma": 2},
                  "spectre": {"T": 1, "sigma": 1},
                  "parche": {"V": 526, "E": 603, "F": 77, "chi": 0,
                             "lefschetz": 0}}}}
```

Sin el flag la salida es **byte a byte** la de `6847443` en 7 layouts × 20 combinaciones de flags
(`bad = 0`, 140 corridas). El layout `LAYOUT_H34_Z12.json` lleva el bloque almacenado y re-sellado;
mutar un byte sin re-sellar o mutar un número y re-sellar da **RC 1** en ambos casos.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H34_Z12.json --spectre-contorno-weyl-lefschetz
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --spectre-contorno-weyl-lefschetz
python3 -B scripts/homologia_z12.py --self-test
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **39 módulos**; `estado.py --verificar` RC 0 con **74
artefactos frescos**; `kernel_separacion_exacta.py --self-test` RC 0; `homologia_z12.py
--self-test` RC 0.

**Lo que no se afirma.** La universalidad es sobre `Int` y polinomios con coeficientes enteros; no
se formaliza teoría de representaciones ni se clasifican módulos de `sl3`. El contorno de `14`
aristas es un modelo exacto de un contorno de parche Spectre, no la frontera completa del mosaico
infinito ni una prueba de aperiodicidad. El Lefschetz general es combinatorio (puntos fijos de
aplicaciones celulares sobre listas), no el teorema topológico para espacios arbitrarios. Las
subredes se prueban como identidades de norma, no como descomposición de módulos sobre `Z[ζ₁₂]`
con estructura adicional. Nada de esto decide fabricabilidad ni el valor físico de una
representación.

## 47. `H35`: inflación exacta del Spectre en `Z[ζ₁₂]` y Euler–Poincaré por rangos

H34 cerró el contorno de `14` aristas y dejó dos fronteras anotadas: el contorno era rígido (sin
inflación) y el verificador B2B usaba una ventana de control `[-8,8]²` para las identidades de
`sl3`. H35 ataca ambas: mete `√3` y el factor de inflación del Spectre dentro de `Z[ζ₁₂]`, propaga
el cierre a todas las generaciones y sustituye la ventana por comparación exacta de coeficientes en
`Z[X,Y]` (la divisibilidad, que es aritmética entera y no un polinomio, se cubre por residuos
completos módulo `2`, `24` y `120`, no por una caja).

**Inmersión de `√3`.** Con `x⁴ = x² − 1`, el elemento

```
s = 2ζ₁₂ − ζ₁₂³ = (0,2,0,−1)      cumple s² = (3,0,0,0) = 3,   N(s) = 9 = 3².
```

La norma es `9` y no `3` porque `[Q(ζ₁₂):Q(√3)] = 2`: `N_{L/Q}(√3) = N_{Q(√3)/Q}(3) = 9`.

**Factor de inflación.** `μ = 2 + √3 = (2,2,0,−1)` cumple exactamente

```
μ² − 4μ + 1 = 0,        μ · (2 − √3) = 1,        N(μ) = 1,
```

es decir, `μ` es una unidad del anillo ciclotómico y su polinomio mínimo entero es `t² − 4t + 1`.
Su conjugado es `2 − √3 = (2,−2,0,1)`.

**Inflación jerárquica.** La sucesión `(aₙ,bₙ)` se define por `(a₀,b₀) = (1,0)` y
`(aₙ₊₁,bₙ₊₁) = (2aₙ+3bₙ, aₙ+2bₙ)`, o sea `M_μⁿ(1,0)` con `M_μ = [[2,3],[1,2]]` (`tr = 4`,
`det = 1`). Se prueba `μⁿ = aₙ + bₙ√3`, esto es `(aₙ, 2bₙ, 0, −bₙ)` en coordenadas de `Z[ζ₁₂]`, y
`N(μⁿ) = 1`.

| `n` | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `aₙ` | 1 | 2 | 7 | 26 | 97 | 362 | 1351 | 5042 |
| `bₙ` | 0 | 1 | 4 | 15 | 56 | 209 | 780 | 2911 |

Si un contorno suma cero, `Σⱼ vⱼ = 0`, entonces `Σⱼ μⁿvⱼ = 0` para todo `n ∈ ℕ` por linealidad de
la multiplicación. El teorema se instancia en las `14` aristas del Spectre: el contorno inflado
`n = 0,…,7` sigue cerrado exactamente en `Z[ζ₁₂]`.

**Matriz del Spectre y una corrección registrada.** `M_Spec = [[3,2],[1,1]]` tiene `tr = 4`,
`det = 1` y cumple Cayley–Hamilton `M_Spec² − 4M_Spec + I = 0`. La propuesta inicial afirmaba
`μⁿ = aₙ + bₙ√3` con `(aₙ,bₙ)ᵀ = M_Specⁿ(1,0)ᵀ`; eso es **falso** en `n = 1`, porque
`M_Spec(1,0) = (3,1)` y `μ = (2,1)`. Lo que sí vale, y se certifica, es que ambas matrices tienen
el mismo polinomio característico y son conjugadas en `GL₂(ℤ)`:

```
P = [[3,5],[1,2]],   det P = 1,   M_Spec · P = P · M_μ.
```

Así `M_Spec` es la matriz de sustitución (su autovalor de Perron es `μ`) y `M_μ` es la matriz de
multiplicación por `μ` en la base `(1,√3)`; la sucesión `(aₙ,bₙ)` se lee en `M_μ`, no en
`M_Spec`.

**Euler–Poincaré por rangos de borde.** Para un complejo de cadenas finito `(C₀,C₁,C₂)` sobre `ℤ`
con `r₁ = rk ∂₁`, `r₂ = rk ∂₂`,

```
β₀ = C₀ − r₁,   β₁ = (C₁ − r₁) − r₂,   β₂ = C₂ − r₂,
β₀ − β₁ + β₂ = C₀ − C₁ + C₂.
```

| complejo | `C₀` | `C₁` | `C₂` | `r₁` | `r₂` | `β₀` | `β₁` | `β₂` | `χ` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| H14 (anillo) | 526 | 603 | 77 | 525 | 77 | 1 | 1 | 0 | 0 |
| H15 (disco) | 530 | 606 | 77 | 529 | 77 | 1 | 0 | 0 | 1 |
| limpio (disco) | 519 | 594 | 76 | 518 | 76 | 1 | 0 | 0 | 1 |
| corona (anillo) | 790 | 891 | 101 | 789 | 101 | 1 | 1 | 0 | 0 |
| total (unión disjunta) | 2365 | 2694 | 331 | 2361 | 331 | 4 | 2 | 0 | 2 |

Los rangos `r₁`, `r₂` son los medidos por eliminación entera de Bareiss en los layouts sellados. El
«total» es la **unión disjunta** de los cuatro parches (la convención del corpus: `2365/2694/331`),
de ahí `β₀ = 4`; no se afirma que sea una esfera.

**Certificado en Lean.** `InflacionSpectreZ12EulerHodgeH35.lean` (430 líneas, 14 935 bytes) declara
24 definiciones/estructuras y prueba 37 teoremas: 25 sin axioma alguno y 12 con los estándar
`[propext, Classical.choice, Quot.sound]` (los que usan `grind`/`omega`); 0 `sorry`, 0 `admit`,
0 `axiom` propio, 0 `native_decide`, 0 warnings. Los teoremas de decisión (`raiz3_cuadrado`,
`mu_polinomio_minimo`, `mu_unidad`, matrices, Euler por complejo) no dependen de ningún axioma.

**Verificador B2B.** `--inflacion-spectre-z12-euler` añade el bloque homónimo, recalculado desde
cero con `_inflacion_spectre_z12_euler_layout` (sin importar `homologia_z12`):

```json
{"inflacion_spectre_z12_euler": {
    "simbolico": {"comparacion": "coeficientes Z[X,Y]", "W": true, "Q": true,
                  "indice": true, "anomalia": true, "division_2": true,
                  "division_24": true, "division_120": true},
    "raiz3": {"coordenadas": [0,2,0,-1], "cuadrado": [3,0,0,0], "norma": 9},
    "mu": {"coordenadas": [2,2,0,-1], "cuadrado": [7,8,0,-4],
           "conjugado": [2,-2,0,1], "norma": 1, "unidad": true,
           "polinomio_minimo": true},
    "potencias": [[1,0],[2,1],[7,4],[26,15],[97,56],[362,209],[1351,780],[5042,2911]],
    "inflacion": {"generaciones": 8, "aristas": 14, "cierra": true, "norma_uno": true},
    "euler_poincare": {"general": true, "actual": {"C": [526,603,77],
                       "rango": [525,77], "betti": [1,1,0], "chi": 0, "identidad": true},
                       "corpus": {"h14": {...}, "h15": {...}, "limpio": {...},
                                  "corona": {...}, "total": {...}}}}}
```

La comparación `W(A2)`/`Q` es **exacta por coeficientes** en `Z[X,Y]`: no hay ventana. La
divisibilidad `2 | dim`, `24 | denWeyl·C₂` y `120 | numerador` se certifica por cobertura completa
de residuos módulo `2`, `24` y `120`, y la factorización del numerador por igualdad de coeficientes.
`LAYOUT_H35_Z12.json` almacena el payload re-sellado. Sin el flag la salida es **byte a byte** la de
`73f3101` en 8 layouts × 21 combinaciones de flags (sin bandera + 20 banderas), **168 corridas
`bad = 0`**; mutar un byte sin re-sellar o mutar un número y re-sellar da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H35_Z12.json --inflacion-spectre-z12-euler
python3 -B scripts/homologia_z12.py --self-test
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **40 módulos y 369 teoremas** con axiomas;
`estado.py --verificar` RC 0 con **75 artefactos**; `kernel_separacion_exacta.py --self-test` RC 0
(17 grupos, 1 694 043 casos); `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** La inflación es exacta para el contorno cerrado de `14` aristas, no una
prueba de que la sustitución genere el mosaico aperiódico completo ni de aperiodicidad. `M_Spec` se
identifica por su polinomio característico y su conjugación entera con `M_μ`, no por una teoría de
sustituciones de teselas. Euler–Poincaré es aritmética de rangos de cadenas libres, no el teorema
para complejos con torsión arbitraria. El «total» es una unión disjunta, no un espacio conexo.
Nada de esto decide fabricabilidad ni el valor físico de una representación.

## 48. `H36`: Pell-3, Cartan `C_{A₂}` y Euler–Poincaré en 4 y 5 términos

H35 metió `√3` y el factor de inflación `μ = 2 + √3` en `Z[ζ₁₂]`, pero dejó dos aritméticas
separadas: la sucesión de Pell del Spectre y la estructura de `sl3` (matriz de Cartan, forma de
Killing, reflexiones de Weyl). H36 las une con aritmética exacta y separa explícitamente las dos
bases que una propuesta previa confundía.

**Raíz ciclotómica del Spectre.** La unidad fundamental

```
u = 1 + ζ₁₂ = (1,1,0,0)      cumple u² = ζ₁₂ · μ,   N(u) = N(ζ₁₂) = 1.
```

Es la raíz algebraica exacta del factor de inflación salvo un giro elemental de `30°` (`ζ₁₂`):
`u² = (1,2,1,0) = ζ₁₂ · μ`.

**Colapso de Pell-3.** Para `a, b ∈ ℤ`, el entero cuadrático real
`a + b√3 = (a, 2b, 0, −b)` tiene proyección de Eisenstein `U = a² − 3b²`, `W = 0`, luego

```
N(a + b√3) = (a² − 3b²)².
```

Las potencias `μⁿ = aₙ + bₙ√3` recorren las soluciones de `aₙ² − 3bₙ² = 1`:
`(1,0)`, `(2,1)`, `(7,4)`, `(26,15)`, `(97,56)`, `(362,209)`, `(1351,780)`, `(5042,2911)`.

**Cartan `C_{A₂}` y Killing de `sl3`.** La matriz de Cartan
`C = [[2,−1],[−1,2]]` tiene `det C = 3 = (√3)²`; su adjunta `A = 3C⁻¹ = [[2,1],[1,2]]` cumple
`C·A = 3I`. En la **base de pesos**, `mᵀ A m = 3 mᵀ C⁻¹ m = 2Q(m)`, con
`Q(m) = m₁² + m₁m₂ + m₂²`. La forma de Killing es `B = 2h^∨C = 6C`.

La diferencia de bases es la corrección registrada: `mᵀ C m` no es `2Q`; lo es `mᵀ adj(C) m`.
`C` y `B` viven en la base de raíces simples, donde son invariantes bajo las reflexiones
`r₁(m) = (m₂ − m₁, m₂)` y `r₂(m) = (m₁, m₁ − m₂)` (contragredientes de `s₂, s₁` de H33); la forma
adjunta lo es bajo `s₁, s₂` en la base de pesos. Ambas invariancias se certifican, cada una en su
base, sin mezclarlas.

**Sustitución unimodular.** `M_Spec = [[3,2],[1,1]]` cumple `det(M_Specⁿ) = 1` para todo `n`, de
modo que el área de la celda fundamental se conserva en todas las generaciones. Es
unimodularidad exacta, no un conteo de teselas.

**Euler–Poincaré en 4 y 5 términos.** La cancelación alternante de rangos de borde se extiende a
complejos exactos de `4` y `5` términos sobre `ℤ`:

```
β₀ − β₁ + β₂ − β₃ = C₀ − C₁ + C₂ − C₃,
β₀ − β₁ + β₂ − β₃ + β₄ = C₀ − C₁ + C₂ − C₃ + C₄.
```

| términos | `C` | rangos | Betti | `χ` |
|---|---|---|---|---:|
| 4 | `(10,14,8,1)` | `(9,5,1)` | `(1,0,2,0)` | 3 |
| 5 | `(12,20,15,6,1)` | `(11,8,5,1)` | `(1,1,2,0,0)` | 2 |

El corpus de H35 también pasa por la forma de `4` términos truncando `C₃ = r₃ = 0`.

**Certificado en Lean.** `Pell3CartanKillingSpectreH36.lean` (437 líneas, 16 858 bytes) declara
24 definiciones y prueba 33 teoremas: 11 sin axioma alguno y 22 con los estándar
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings.

**Verificador B2B.** `--pell3-cartan-killing-spectre` añade el bloque homónimo, recalculado desde
cero con `_pell3_cartan_killing_spectre_layout` (sin importar `homologia_z12`): la identidad de
Pell-3 como **identidad exacta de coeficientes en `ℤ[a,b]`**, las invariancias de Cartan, Killing y
la adjunta por **coeficientes exactos en `ℤ[X,Y]`**, y las potencias de `M_Spec`.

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
    "euler_poincare": {"general": true,
                       "actual": {"C": [526,603,77], "rango": [525,77],
                                  "betti": [1,1,0], "chi": 0, "identidad": true},
                       "terminos_4": {"C": [10,14,8,1], "rango": [9,5,1],
                                      "betti": [1,0,2,0], "chi": 3},
                       "terminos_5": {"C": [12,20,15,6,1], "rango": [11,8,5,1],
                                      "betti": [1,1,2,0,0], "chi": 2}}}}
```

`LAYOUT_H36_Z12.json` (13 601 bytes) almacena el payload re-sellado. Sin el flag la salida es
**byte a byte** la de `9dbf15e`; mutar un byte sin re-sellar o un número con re-sello da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H36_Z12.json --pell3-cartan-killing-spectre
python3 -B scripts/homologia_z12.py --self-test
```

**Cierre.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0 con **41
módulos y 402 teoremas** con axiomas; `estado.py --verificar` RC 0. `pell3_cartan_killing_spectre()`
repite las mismas identidades en `homologia_z12.py` con aritmética entera.

**Lo que no se afirma.** La identidad de Pell-3 es la de la sucesión del Spectre, no una
clasificación de todas las soluciones de Pell. `det(M_Specⁿ) = 1` es unimodularidad, no un conteo
de metateselas ni una prueba de aperiodicidad. Cartan y Killing se identifican como formas
cuadráticas enteras en sus bases, no mediante teoría de representaciones de `sl3`. Euler–Poincaré
es aritmética de rangos de cadenas libres, no el teorema para complejos con torsión. El «actual»
es el complejo del layout, no un espacio topológico abstracto. Nada decide fabricabilidad ni el
valor físico de una representación.

## 49. `H37`: entrelazamiento `A2`, factor de área `μ²` y Euler–Poincaré en 6 términos

H36 mantuvo dos bases separadas de `A2`: raíces simples (`C_{A₂}`, `r₁, r₂`) y pesos
(`adj(C_{A₂})`, `s₁, s₂`). H37 demuestra que **son el mismo `W(A2)` visto en dos bases**, añade el
factor de área del Spectre con su matriz de poblaciones y extiende la cancelación alternante a `6`
términos con Mayer–Vietoris.

**Entrelazamiento exacto raíces ↔ pesos.** Con `m = C_{A₂}k = (2k₁ − k₂, −k₁ + 2k₂)`:

```
s₁(C k) = C(r₁ k),     s₂(C k) = C(r₂ k),     2 Q_{A₂}(C k) = 3 (kᵀC_{A₂}k).
```

La forma que se transporta es la **adjunta**, no la de Cartan en raíces: con `m = Ck`,
`mᵀ adj(C) m = kᵀ C adj(C) C k = 3 kᵀCk`, porque `C·adj(C) = 3I`. El factor `3` es
`det C_{A₂} = (√3)²`. Frontera de base explícita: `formaCartan(C k) = 14` para `k = (1,0)`,
mientras que `kᵀCk = 2`; la identidad falsa `formaCartan(Ck) = kᵀCk` **no** se declara.

**Factor de área `μ² = 7 + 4√3`.** `μ² = (7,8,0,−4)` es el cuadrado exacto de `μ = 2 + √3` en
`Z[ζ₁₂]`, cumple `(μ²)² − 14μ² + 1 = 0`, es unidad (`N(μ²) = 1`) y su matriz
`M_Spec² = [[11,8],[4,3]]` tiene traza `14`, determinante `1`, Cayley–Hamilton
`M_Spec⁴ − 14M_Spec² + I = 0` y sigue conjugada en `GL₂(ℤ)` a la multiplicación por `μ²` en la
base `(1, √3)`: `M_Spec² P = P M_μ²` con `P = [[3,5],[1,2]]`, `det P = 1`.

**Poblaciones Spectre/Mystic.** `M_pop = [[7,1],[6,1]]` es unimodular (`tr = 8`, `det = 1`,
`M_pop² − 8M_pop + I = 0`, `det(M_popⁿ) = 1`), y `(Sₙ, Mₙ) = M_popⁿ(1,0)` genera

```
(1,0), (7,6), (55,48), (433,378), (3409,2976), (26839,23430), (211303,184464), ...
```

Esto modela la dinámica de especies de sustitución; **no** afirma aperiodicidad global.

**Euler–Poincaré en 6 términos y Mayer–Vietoris.**

```
β₀ − β₁ + β₂ − β₃ + β₄ − β₅ = C₀ − C₁ + C₂ − C₃ + C₄ − C₅,
χ(A ∪ B) + χ(A ∩ B) = χ(A) + χ(B).
```

| complejo | `C` | rangos | Betti | `χ` |
|---|---|---|---|---:|
| 6 términos | `(14,26,30,20,6,1)` | `(13,12,10,2,1)` | `(1,1,8,8,3,0)` | 3 |
| corpus truncado | `(2365,2694,331,0,0,0)` | `(2361,331,0,0,0)` | `(4,2,0,0,0,0)` | 2 |

Mayer–Vietoris sobre los complejos sellados: `χ(h14) = 0`, `χ(h15) = 1`, `χ(limpio) = 1`,
`χ(corona) = 0`, y `0 + 1 − 1 = 0`.

**Certificado en Lean.** `EntrelazamientoA2AreaSpectreEuler6H37.lean` (427 líneas, 16 878 bytes)
declara 15 definiciones y prueba 36 teoremas: 22 sin axioma alguno y 14 con los estándar
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings.

**Verificador B2B.** `--entrelazamiento-a2-area-spectre` añade el bloque homónimo, recalculado desde
cero con `_entrelazamiento_a2_area_spectre_layout` (sin importar `homologia_z12`): el
entrelazamiento y la identidad métrica como **coeficientes exactos en `ℤ[k₁,k₂]`**, las potencias
de `μ²` en `Z[ζ₁₂]`, `M_Spec²` y `M_pop` con sus poblaciones, Euler–Poincaré en `6` términos
(incluido el complejo actual) y Mayer–Vietoris.

```json
{"entrelazamiento_a2_area_spectre": {
    "entrelazamiento": {"cambio_de_base": "m = C_A2 k", "s1": true, "s2": true,
                        "metrico": true, "adjunta_2Q": true,
                        "cartan_raices_no_transporta": true,
                        "simbolico": "coeficientes Z[k1,k2]"},
    "area": {"mu2": [7,8,0,-4], "polinomio_minimo": true, "norma": 1, "unidad": true,
             "matSpec2": [[11,8],[4,3]], "traza": 14, "det": 1,
             "cayley_hamilton": true, "conjugada": true, "potencias": [[1,0,0,0],[7,8,0,-4],"..."]},
    "matPop": {"matriz": [[7,1],[6,1]], "traza": 8, "det": 1,
               "cayley_hamilton": true, "generaciones": 9,
               "poblaciones": [[1,0],[7,6],[55,48],[433,378],"..."],
               "unimodular": true, "afirma_aperiodicidad": false},
    "euler_poincare": {"general": true,
                       "actual6": {"C": [526,603,77,0,0,0], "betti": [1,1,0,0,0,0], "chi": 0},
                       "terminos_6": {"C": [14,26,30,20,6,1], "rango": [13,12,10,2,1],
                                      "betti": [1,1,8,8,3,0], "chi": 3},
                       "corpus_6": {"C": [2365,2694,331,0,0,0], "betti": [4,2,0,0,0,0], "chi": 2},
                       "mayer_vietoris": {"h14": 0, "h15": 1, "limpio": 1, "corona": 0,
                                          "union": 0, "aditividad": true}}}}
```

`LAYOUT_H37_Z12.json` (13 829 bytes, sha256 `9cc9f972…b663a182`) almacena el payload re-sellado.
Sin el flag la salida es **byte a byte** la de `f5ea7aa`; mutar un byte sin re-sellar o un número
con re-sello da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H37_Z12.json --entrelazamiento-a2-area-spectre
python3 -B scripts/homologia_z12.py --self-test
```

**Cierre.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0 con **42
módulos y 438 teoremas** con axiomas; `estado.py --verificar` RC 0 con 77 artefactos frescos.
`entrelazamiento_a2_area_spectre_euler6()` repite las mismas identidades en `homologia_z12.py`.

**Lo que no se afirma.** `M_pop` modela la dinámica de especies de sustitución, no prueba
aperiodicidad ni clasifica teselas. El entrelazamiento es identidad de coeficientes en
`ℤ[k₁,k₂]`, no teoría de representaciones de `sl3`. Euler–Poincaré en `6` términos y
Mayer–Vietoris son aritmética de rangos de cadenas libres, no el teorema para complejos con
torsión. El «actual» es el complejo del layout, no un espacio topológico abstracto. Nada decide
fabricabilidad ni el valor físico de una representación.

## 50. `H38`: métrica hermítica de `Z[ζ₁₂]`, deflación bilateral y cono de cadenas

H37 dejó el Spectre en `Z[ζ₁₂]` con su factor de área `μ²`. H38 cierra tres piezas que estaban
separadas: la **forma hermítica exacta** que produce la norma, la **deflación bilateral**
`μ^{-n} = μ̄ⁿ` y la **dualidad de la anomalía cúbica** junto con el **cono** de una aplicación de
cadena para Euler–Poincaré.

**Conjugación y forma hermítica.** La conjugación de `Z[ζ₁₂]` en la base `(1, x, x², x³)` es

```
conj(a₀,a₁,a₂,a₃) = (a₀+a₂, a₁, −a₂, −(a₁+a₃)),
```

que coincide con `x ↦ x⁻¹ = x − x³` sobre las unidades de norma `1` y se extiende linealmente. Es
**involutiva** y **automorfismo de anillo**, y el producto por el conjugado es real:

```
z · conj z = H(z) + K(z)√3,
H = a₀²+a₁²+a₂²+a₃²+a₀a₂+a₁a₃,   K = a₀a₁+a₁a₂+a₂a₃,
N(z) = H(z)² − 3 K(z)².
```

**`H` es definida positiva** por la identidad de suma de cuadrados

```
4H = (2a₀+a₂)² + 3a₂² + (2a₁+a₃)² + 3a₃²,
```

de donde `H(z) ≥ 0` y `H(z) = 0` sólo en el origen. Además `H` es invariante bajo la
multiplicación por `ζ₁₂` (giro de `30°`).

**El elemento de Spectre y su inverso.** `u = 1 + ζ₁₂ = (1,1,0,0)` cumple

```
u · ū = μ = 2 + √3 = (2,2,0,−1),   H(u) = 2,  K(u) = 1,  N(u) = 1,
μ̄ = 2 − √3 = (2,−2,0,1),           μ · μ̄ = 1.
```

**Deflación bilateral.** Con `deflacion n = μ̄ⁿ` en coordenadas `pₙ − qₙ√3`, las recurrencias de
Chebyshev son

```
p_{n+1} = 2pₙ + 3qₙ,   q_{n+1} = pₙ + 2qₙ,
p_{n+2} = 4p_{n+1} − pₙ,   q_{n+2} = 4q_{n+1} − qₙ,
```

y se prueba `deflacion n = μ̄ⁿ`, `μⁿ · μ̄ⁿ = 1` y `N(μ̄ⁿ) = 1` para todo `n`. Primeras
deflaciones: `(1,0,0,0)`, `(2,−2,0,1)`, `(7,−8,0,4)`, `(26,−30,0,15)`, `(97,−112,0,56)`,
`(362,−418,0,209)`.

**Dualidad de la anomalía cúbica.** `weylDim p q = weylDim q p` y

```
A3(p,q) + A3(q,p) = 0        (p, q ∈ ℤ, sin caja),
```

es decir `A3(q,p) = −A3(p,q)`: la anomalía cúbica de `sl₃` es antisimétrica bajo la dualidad de
pesos. La verificación simbólica cubre `289` pares.

**Cono de una aplicación de cadena.** El cono de una aplicación entre complejos de `3` términos
tiene `4` términos `(D₀, D₁+C₀, D₂+C₁, C₂)`, de donde

```
χ(Cono) = χ(D) − χ(C).
```

Instancias selladas: `h14 → h15` con `χ` de `0` a `1` y `limpio → total` con `χ` de `1` a `2`;
en ambos casos el cono vale `1`. La verificación simbólica cubre `15 625` séxtuplos.

**Certificado en Lean.** `HermiticaZ12DeflacionSpectreConoH38.lean` (430 líneas, 15 786 bytes)
declara 7 definiciones y prueba 34 teoremas: 11 sin axioma alguno, 21 con
`[propext, Classical.choice, Quot.sound]` y 2 (`chi_cono`, `chi_cono_exacto`) con
`[propext, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`, 0 warnings.

**Verificador B2B.** `--hermitica-z12-deflacion-spectre-cono` añade el bloque homónimo,
recalculado desde cero con `_hermitica_z12_deflacion_spectre_cono_layout` (sin importar
`homologia_z12`): conjugación e identidad hermítica como **coeficientes exactos en
`ℤ[a₀,a₁,a₂,a₃]`**, positividad y giro, `u·ū = μ`, potencias deflactadas, dualidad de la anomalía
y el cono con sus dos encajes.

```json
{"hermitica_z12_deflacion_spectre_cono": {
    "hermitica": {"involutiva": true, "automorfismo": true, "mul_conj_real": true,
                  "definida_positiva": true, "invariante_zeta12": true,
                  "norma_eq_pell": true, "simbolico": "coeficientes Z[a0,a1,a2,a3]"},
    "spectre": {"u": [1,1,0,0], "H_u": 2, "K_u": 1, "mu": [2,2,0,-1],
                "mu_conjugado": [2,-2,0,1], "mu_por_mu_conjugado": [1,0,0,0]},
    "deflacion": {"potencias": [[1,0,0,0],[2,-2,0,1],[7,-8,0,4],[26,-30,0,15],"..."],
                  "n": 9, "producto_bilateral": true, "norma_uno": true},
    "anomalia": {"dim_simetrica": true, "antisimetrica": true,
                 "dual": "A3(q,p) = -A3(p,q)", "comprobaciones": 289},
    "cono": {"chi": "chi(Cono) = chi(D) - chi(C)", "general": true,
             "comprobaciones": 15625, "chi_h14": 0, "chi_h15": 1,
             "chi_limpio": 1, "chi_total": 2, "cono_h14_h15": 1,
             "cono_limpio_total": 1}}}
```

`LAYOUT_H38_Z12.json` (13 778 bytes, sha256 `d078d600…a9c007079`) almacena el payload re-sellado.
Sin el flag la salida es **byte a byte** la de `e6406aa` (66 comparaciones layout × flags,
`bad=0`); mutar un byte sin re-sellar o un número con re-sello da **RC 1** (6 mutaciones
probadas).

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H38_Z12.json --hermitica-z12-deflacion-spectre-cono
python3 -B scripts/homologia_z12.py --self-test
```

**Cierre.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0 con **43
módulos y 472 teoremas** con axiomas; `estado.py --verificar` RC 0 con 78 artefactos frescos.
`hermitica_z12_deflacion_spectre_cono()` repite las mismas identidades en `homologia_z12.py`.

**Lo que no se afirma.** La conjugación es el automorfismo de `Z[ζ₁₂]` descrito, no toda la
teoría de Galois del cuerpo. `H` definida positiva es álgebra exacta sobre `ℤ`, no una métrica
riemanniana ni un producto interno real completo. `μ̄ⁿ` es la deflación aritmética de la unidad de
Pell, no una ley de crecimiento de teselas. La dualidad de la anomalía es una identidad polinomial
en `ℤ[p,q]`, no el teorema de índices completo de `sl₃`. El cono es la relación de Euler
característica de complejos de cadenas libres, no el teorema para complejos con torsión. Nada
decide fabricabilidad, física ni periodicidad.

## 51. `H39`: retículo hermítico `G_H ≅ A₂ ⊕ A₂`, acoplamiento por `√3` y cono diferencial

H38 dejó la forma hermítica `H + K√3` y el cono como relación de Euler. H39 cierra cuatro piezas
que estaban implícitas: la **matriz de Gram** de `H` y su isometría a **dos copias de `A2`**, el
**acoplamiento por `√3`** entre las dos formas, la **conjugación de la deflación inversa**
`M_Spec⁻¹P = P M_μ̄` (dual de la de H35) y el **diferencial del cono** `∂^Cono ∘ ∂^Cono = 0` con
la **ley universal de adjunción celular**.

**Retículo hermítico.** En la base `(1, x, x², x³)` de `Z[ζ₁₂]`, `H` y `K` son las formas
cuadráticas de

```
G_H = [[2,0,1,0],[0,2,0,1],[1,0,2,0],[0,1,0,2]],   det G_H = 9 = 3²,
G_K = [[0,1,0,0],[1,0,1,0],[0,1,0,1],[0,0,1,0]],   det G_K = 1,
```

es decir `vᵀG_H v = 2H(v)` y `vᵀG_K v = 2K(v)` para todo `v ∈ ℤ⁴`. La matriz **unimodular**

```
S = [[1,0,0,0],[0,0,1,0],[0,−1,0,0],[0,0,0,−1]],   det S = −1,
```

cumple `SᵀG_H S = C_{A2} ⊕ C_{A2}` con `C_{A2} = [[2,−1],[−1,2]]`; por tanto el retículo
hermítico de `Z[ζ₁₂]` es **isométrico a `A₂ ⊕ A₂`** (`det = 3·3 = 9`).

**Acoplamiento por `√3`.** La matriz de multiplicación por `√3 = (0,2,0,−1)` es

```
M_s = [[0,1,0,−1],[2,0,1,0],[0,1,0,2],[−1,0,1,0]],
```

y satisface `M_s² = 3I`, `M_sᵀG_H = 3G_K`, `M_sᵀG_K = G_H`, `M_sᵀG_H M_s = 3G_H` y
`M_sᵀG_H = G_H M_s`: las dos formas son la **misma red escalada** por la unidad cuadrática.

**Conjugación de la deflación inversa.** Con `M_Spec = [[3,2],[1,1]]`, `M_μ = [[2,3],[1,2]]` y
`P = [[3,5],[1,2]]`,

```
invMatSpec = M_Spec⁻¹ = [[1,−2],[−1,3]],   matMuBar = M_μ̄ = [[2,−3],[−1,2]],
M_Spec⁻¹P = P M_μ̄ = [[1,1],[0,1]],
```

identidad **dual** de `M_Spec P = P M_μ`; ambas matrices son inversas exactas sobre `ℤ`.

**Cono de una aplicación de cadena.** Para diferenciales escalares `d₁,d₂` (complejo `D`),
`c₁,c₂` (complejo `C`) y una aplicación de cadena `f₀,f₁,f₂`, el diferencial del cono

```
d₁^Cono(y,x) = d₁y + f₀x,
d₂^Cono(z,x) = (d₂z + f₁x, −c₁x),
d₃^Cono(w)   = (f₂w, −c₂w)
```

cumple `d₁^Cono∘d₂^Cono = 0` (usa `d₁d₂ = 0` y `d₁f₁ = f₀c₁`) y
`d₂^Cono∘d₃^Cono = 0` (usa `c₁c₂ = 0` y `d₂f₂ = f₁c₂`). El ejemplo no trivial
`d₁=0, c₁=1, c₂=0, f₀=f₁=f₂=1` se decide concretamente.

**Ley universal de adjunción celular.** Pegar `d₀` vértices, `d₁` aristas y `d₂` caras cambia la
característica en `d₀ − d₁ + d₂`:

```
χ(C + Δ) = χ(C) + d₀ − d₁ + d₂,
```

instanciada en `h14 → h15` con `Δ = (4,3,0)` y `χ` de `0` a `1`, en `limpio → total` con
`Δ = (1846,2100,255)` y `χ` de `1` a `2`, y en `corona → total` con `Δ = (1575,1803,230)` y `χ`
de `0` a `2`.

**Certificado en Lean.** `ReticuloHermiticoConoDiferencialH39.lean` (425 líneas, 15 911 bytes)
declara 19 definiciones/estructuras y prueba 29 teoremas: 22 sin axioma alguno, 6 con
`[propext, Classical.choice, Quot.sound]` y 1 (`ley_universal_adjuncion_celular`) con
`[propext, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`, 0 warnings.

**Verificador B2B.** `--reticulo-hermitico-cono-diferencial` añade el bloque homónimo, recalculado
desde cero con `_reticulo_hermitico_cono_diferencial_layout` (sin importar `homologia_z12`): Gram,
determinantes e isometría como enteros exactos, `2 401` puntos de la forma cuadrática, el
acoplamiento por `√3`, las conjugaciones inversas y la doble anulación del cono, más la ley de
adjunción sobre `15 625` complejos de `3` términos con celdas en `[−2,2]`.

```json
{"reticulo_hermitico_cono_diferencial": {
    "reticulo": {"det_GH": 9, "det_GK": 1, "det_S": -1, "det_bloque": 9,
                 "isometria": true, "comprobaciones": 2401, "simbolico": "v^T G v = 2H(v), 2K(v)"},
    "acoplamiento": {"Ms_cuadrado": true, "Ms_GH": true, "Ms_GK": true,
                     "Ms_escala": true, "conmuta": true},
    "deflacion_inversa": {"inversa_spec": true, "inversa_mu": true,
                          "conjugacion": true, "conjugacion_inflacion": true,
                          "producto": [[1,1],[0,1]]},
    "cono": {"general": true, "comprobaciones": 1645},
    "adjuncion": {"general": true, "comprobaciones": 15625, "chi_actual": 0,
                  "casos": {"h14_h15": {"delta": [4,3,0], "incremento": 1},
                            "limpio_total": {"delta": [1846,2100,255], "incremento": 1},
                            "corona_total": {"delta": [1575,1803,230], "incremento": 2}}}}}
```

`LAYOUT_H39_Z12.json` (13 876 bytes, sha256 `9a651115…5784bc4`) almacena el payload re-sellado.
Sin el flag la salida es **byte a byte** la de `5b2e385` (comparaciones layout × flags, `bad=0`);
mutar un byte sin re-sellar o un número con re-sello da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H39_Z12.json --reticulo-hermitico-cono-diferencial
python3 -B scripts/homologia_z12.py --self-test
```

**Cierre.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0 con **44
módulos y 501 teoremas** con axiomas; `estado.py --verificar` RC 0 con los artefactos frescos.
`reticulo_hermitico_y_cono_diferencial()` repite las mismas identidades en `homologia_z12.py`.

**Lo que no se afirma.** `G_H ≅ A₂ ⊕ A₂` es una isometría entera explícita, no una clasificación
de formas hermíticas indefinidas. El acoplamiento por `√3` es álgebra exacta sobre `ℤ`, no teoría
de representación de `μ`. `M_Spec⁻¹P = P M_μ̄` es la identidad matricial dual, no una teoría
completa de la dinámica de Spectre. El cono es la anulación de diferenciales de complejos de
cadenas **libres** escalares, no el teorema general sobre módulos o torsión. La ley de adjunción es
la aditividad de Euler bajo pegado de celdas, no una construcción topológica de espacios. Nada
decide fabricabilidad, física ni periodicidad.

## 52. `H40`: norma maestra, Cassini bilateral y cono de la identidad

H30–H39 construyeron, por separado, el retículo hermítico, la norma ciclotómica, el flujo de
Pell-3 y el cono de una aplicación de cadena. H40 los **une** en una sola identidad y una sola
maquinaria constructiva, y con ello **cierra el ciclo H30–H40**.

**Identidad maestra de norma.** Con

```
G_H = [[2,0,1,0],[0,2,0,1],[1,0,2,0],[0,1,0,2]],   det G_H = 9 = 3²,
G_K = [[0,1,0,0],[1,0,1,0],[0,1,0,1],[0,0,1,0]],   det G_K = 1,
```

las Gram de `2H` y `2K`, para todo `v ∈ ℤ⁴ = Z[ζ₁₂]`:

```
4·N(v) = (vᵀG_H v)² − 3·(vᵀG_K v)²,     N = H² − 3K².
```

Como `vᵀG_H v = 2H(v)` y `vᵀG_K v = 2K(v)`, la identidad es el colapso ciclotómico de H38 leído
en las dos formas hermitianas de H39: **norma, retículo y Pell son tres coordenadas del mismo
objeto**. Sobre las potencias del Spectre la identidad vale `4`: en `μⁿ` las dos formas son
enteras y la diferencia ponderada de cuadrados es exactamente `4`.

**Cassini bilateral.** Con `μ = 2 + √3` y `μⁿ = aₙ + bₙ√3` (`a: 1,2,7,26,97,362,…`,
`b: 0,1,4,15,56,209,…`),

```
a_{n+2}·a_n − a_{n+1}² = 3,     b_{n+2}·b_n − b_{n+1}² = −1.
```

Las constantes `3` y `−1` son los dos signos de la unidad de Pell-3: `3 = (√3)²` es el área del
hexágono `A2` y `−1` el determinante de la inflación. La deflación `μ⁻ⁿ = μ̄ⁿ` es la unidad
bilateral: `μⁿ·μ⁻ⁿ = 1` y `N(μ⁻ⁿ) = 1`, con `μ̄ = 2 − √3 = (2,−2,0,1)`.

**Cono de la identidad.** Sobre un complejo `d₁,d₂ : ℤ → ℤ` con aditividad y `d₁d₂ = 0`, el cono
de `id` tiene diferenciales

```
∂₁(y,x) = d₁y + x,     ∂₂(z,x) = (d₂z + x, −d₁x),     ∂₃(w) = (w, −d₂w).
```

Se prueba `∂₁∘∂₂ = 0` y `∂₂∘∂₃ = 0`, y la **exactitud constructiva en grados positivos**:
`ker ∂₁ = im ∂₂` con preimagen explícita `(0,y)`, `ker ∂₂ = im ∂₃` con preimagen `z`, y
`ker ∂₃ = 0`. El grado `0` se deja como `C₀/im ∂₁`: el cono de la identidad no es el cono de un
cuasi-isomorfismo genérico y no se le atribuye aciclicidad.

**Certificado en Lean.** `UnificacionMaestraH40.lean` (386 líneas, 15 365 bytes) declara 4
definiciones/estructuras y prueba 26 teoremas: 3 sin axioma alguno (`norma_maestra_ejemplos`,
`cassini_primeros`, `cono_exacto_grado3`), 12 con `[propext, Classical.choice, Quot.sound]` y 11
con `[propext, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`, 0
warnings. `cierre_h40` instancia juntas la norma maestra, Cassini, la unidad bilateral y la
exactitud positiva del cono.

**Verificador B2B.** `--unificacion-maestra-h40` añade el bloque homónimo recalculado con
`_unificacion_maestra_h40_layout` (sin importar `homologia_z12`): la identidad maestra en `625`
puntos de `[−2,2]⁴`, las dos identidades de Cassini en `9` términos, la unidad bilateral en `9`
potencias y la aciclicidad exacta del cono en `225` ternas de diferenciales/cadenas. En
`homologia_z12.py`, `unificacion_maestra_h40()` repite las mismas cuentas.

```json
{"unificacion_maestra_h40": {
    "norma": {"determinantes": [9,1], "maestra": true, "pell": true,
              "comprobaciones": 625,
              "simbolico": "4N = (v^T G_H v)^2 - 3 (v^T G_K v)^2"},
    "cassini": {"a": true, "b": true, "n": 9, "constantes": [3,-1],
                "comprobaciones": 7},
    "bilateral": {"mu": [2,2,0,-1], "muBar": [2,-2,0,1], "producto": true,
                  "norma": true, "n": 9, "comprobaciones": 9},
    "cono": {"grados": [1,2,3], "grado1": true, "grado2": true,
             "grado3": true, "comprobaciones": 225}}}
```

`LAYOUT_H40_Z12.json` (13 190 bytes, sha256 `278bd9fc…d643a1c`) almacena el payload re-sellado.

**Manifiesto de publicación.** `PUBLICACION_H40.json` (`esquema = "publicacion-h40-v1"`) sella con
`sha256` el hito, los conteos (módulos, teoremas, artefactos), el conjunto de axiomas, el payload
H40 completo y los hashes de los 12 archivos que lo sostienen. `--emitir-publicacion` lo regenera
de forma determinista y `--auditar-publicacion` lo verifica de punta a punta (sello, conteos,
payload y cada archivo).

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H40_Z12.json --unificacion-maestra-h40
python3 -B scripts/verificar_geometria_b2b.py --auditar-publicacion
python3 -B scripts/homologia_z12.py --self-test
```

**Cierre del ciclo H30–H40.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar`
RC 0 con **45 módulos y 527 teoremas** con axiomas; `estado.py --verificar` RC 0 con **80
artefactos** frescos. Sin el flag la salida sigue siendo byte a byte la de `5ff7a53`
(`bad=0`); mutar un byte sin re-sellar o un número con re-sello da RC 1.

**Lo que no se afirma.** La identidad maestra es álgebra exacta sobre `ℤ`, no una clasificación de
formas hermíticas indefinidas ni teoría de representación de `μ`. Cassini es una identidad de
recurrencia, no una afirmación sobre curvatura física del Spectre. El cono es la aciclicidad de
complejos de cadenas **libres** escalares sobre `ℤ`, no el teorema general sobre módulos o torsión.
El manifiesto sella bytes y conteos, no valida semántica externa ni fabricabilidad; la frontera de
confianza es la del árbol: aritmética exacta, ausencia de `sorry`, y nada más.

## 53. `H41`: acción dihedral `D12`, conector exacto del cono y adición de Pell-3

H40 unió norma, retículo y Pell en una identidad; H41 dota a esa geometría de su grupo de
simetrías integral, generaliza el cono de la identidad a una aplicación de cadena arbitraria y
cierra el flujo de Pell-3 con sus leyes de adición y duplicación.

**Acción integral de `D12`.** Sobre el retículo hermítico de H39, los generadores

```
rotM = M_ζ12 = [[0,0,0,−1],[1,0,0,0],[0,1,0,1],[0,0,1,0]],
conjM = M_conj = [[1,0,1,0],[0,1,0,0],[0,0,−1,0],[0,−1,0,−1]]
```

cumplen `rotM¹² = 1`, `rotM⁶ = −1`, `conjM² = 1`, `conjM·rotM·conjM = rotM¹¹` y
`det rotM = det conjM = 1`. El grupo generado tiene exactamente `24` elementos y **cada uno** es
isometría simultánea de las dos formas de Gram de H39:

```
Mᵀ G_H M = G_H,        Mᵀ G_K M = G_K.
```

**Conector exacto del cono.** Para una aplicación de cadena `f : C → D` entre complejos
`d₁,d₂ : ℤ → ℤ`, el cono tiene diferenciales

```
∂₁(y,x) = d₁^D y + f₀ x,
∂₂(z,x₁) = (d₂^D z + f₁ x₁, −d₁^C x₁),
∂₃(x₂) = (f₂ x₂, −d₂^C x₂).
```

Se prueba `∂₁∂₂ = 0`, `∂₂∂₃ = 0`, la anticonmutación `δ d = −d^C δ`, que la inclusión
`j(y) = (y,0)` manda ciclos a ciclos y fronteras a fronteras, y que sobre ciclos
`ker δ = im j`. El enunciado es general: no usa que `f` sea la identidad. En el modelo de rangos
exactos de `COMPLEJOS_H35`, los encajes `h14 → h15` (δ de celdas `[4,3,0]`, `757` comprobaciones)
y `limpio → total` (δ `[1846,2100,255]`, `1001` comprobaciones) satisfacen todas las cláusulas.
El encaje es un movimiento de conteo de celdas, no una inclusión literal de polígonos.

**Adición y duplicación de Pell-3.** Con `μ^{m+n} = a_{m+n} + b_{m+n}√3`:

```
a_{m+n} = a_m a_n + 3 b_m b_n,      b_{m+n} = a_m b_n + b_m a_n,
a_{2n}   = 2a_n² − 1 = a_n² + 3b_n²,   b_{2n} = 2a_n b_n,
```

para `0 ≤ m,n ≤ 6` (`49` pares de adición y `7` duplicaciones), junto con
`μ^{m+n} = μ^m μ^n` en `Z[ζ₁₂]`.

**Certificado en Lean.** `DiedralD12ConectorConoAdicionSpectreH41.lean` (543 líneas, 19 814
bytes) declara 16 definiciones/estructuras y prueba 47 teoremas: 16 sin axioma alguno, 4 con
`[propext]`, 14 con `[propext, Quot.sound]` y 13 con
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings. `cierre_h41` instancia juntas la acción `D12`, la exactitud del
conector y las leyes de Pell.

**Verificador B2B.** `--diedral-d12-conector-spectre` añade el bloque homónimo recalculado con
`_diedral_d12_conector_spectre_layout`, sin importar `homologia_z12`: `24` matrices y `48`
comprobaciones de isometría, `1645` aplicaciones de cadena escalares en `[−2,2]⁷`, los dos casos
del corpus y `49 + 7` comprobaciones de Pell. En `homologia_z12.py`,
`diedral_d12_conector_cono_adicion_spectre()` repite las mismas cuentas dentro de `--self-test`.

```json
{"diedral": {"elementos": 24, "orden_rotacion": 12, "determinantes": [1,1],
             "comprobaciones": 48, "involucion": true, "relacion": true,
             "isometrias_GH": true, "isometrias_GK": true},
 "conector": {"general": true, "dominio": [-2,2], "comprobaciones": 1645,
              "anticommuta": true, "ker_imagen": true},
 "adicion": {"rango": [0,6], "comprobaciones": 49,
             "duplicacion_comprobaciones": 7, "producto_zeta": true}}
```

`LAYOUT_H41_Z12.json` (13 620 bytes, sha256 `3d43c36d…acef63b0a`) almacena el payload
re-sellado.

**Manifiesto de publicación.** `PUBLICACION_H41.json` (`esquema = "publicacion-h41-v1"`)
sustituye a `PUBLICACION_H40.json` como manifiesto vivo y sella con `sha256` el hito, los conteos,
el conjunto de axiomas, el payload H41 completo y los hashes de los 12 archivos que lo sostienen.
`--emitir-publicacion` lo regenera de forma determinista y `--auditar-publicacion` lo verifica de
punta a punta.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H41_Z12.json --diedral-d12-conector-spectre
python3 -B scripts/verificar_geometria_b2b.py --auditar-publicacion
python3 -B scripts/homologia_z12.py --self-test
```

**Cierre del ciclo H41.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0
con **46 módulos y 574 teoremas** con axiomas; `estado.py --verificar` RC 0 con **81 artefactos**
frescos. Sin el flag la salida sigue siendo byte a byte la de `1c549fc` (`bad=0`); mutar un byte
sin re-sellar o un número con re-sello da RC 1.

**Lo que no se afirma.** `D12` es el grupo integral de isometrías de las Gram dadas, no una
clasificación de grupos de simetría del Spectre físico. El conector es exactitud de complejos de
cadenas **libres** escalares sobre `ℤ`, no el teorema general sobre módulos o torsión, y los
encajes del corpus son movimientos de conteo de celdas, no inclusiones geométricas literales. Las
leyes de Pell son identidades de recurrencia, no física. El manifiesto sella bytes y conteos, no
semántica externa ni fabricabilidad; la frontera de confianza es la del árbol: aritmética exacta,
ausencia de `sorry`, y nada más.

## 54. `H42`: centralizador diedral del Spectre, exactitud completa del cono y D'Ocagne Pell-3

H41 dio a la geometría su grupo `D12`; H42 identifica **qué** matriz conmuta con ese grupo, prueba
que la acción orbital cancela y escala la energía, sube la exactitud del cono de tres cláusulas a
las seis equivalencias completas en `H₀,H₁,H₂`, y cierra el flujo de Pell-3 con la ley de D'Ocagne
y la divisibilidad de escalas.

**El centralizador del Spectre.** La matriz `2×2` de `M_μ` de H35/H37 se eleva a la matriz `4×4`
de multiplicación por `μ = 2 + √3` en `Z[ζ₁₂]`, calculada columna a columna como `μ · eⱼ`:

```
specM = [[ 2, 1, 0,−1],
         [ 2, 2, 1, 0],
         [ 0, 1, 2, 2],
         [−1, 0, 1, 2]]
```

y se prueba `specM · Mᵍ = Mᵍ · specM` para **las 24** simetrías `g ∈ D12`, así como para todas
sus potencias `specMⁿ` (`1 ≤ n ≤ 6`). En otras palabras, `specM` está en el centralizador integral
de `D12` dentro de `M₄(ℤ)`, y la identidad de compatibilidad
`formaCuadratica4 G (actM4 M v) = formaCuadratica4 (Mᵀ G M) v` conecta la acción matricial con las
formas de H39.

**Cancelación orbital y energía.** Las sumas sobre las órbitas se anulan exactamente:

```
∑_{k<12} rotᵏ = 0,     ∑_{k<6} rot^{2k} = 0,
```

(órbita dodecagonal y hexagonal) y la energía hermítica escala por el orden del grupo:

```
∑_{g∈D12} (Mᵍv)ᵀ G_H (Mᵍv) = 24 · vᵀG_H v,     ∑_{g∈D12} (Mᵍv)ᵀ G_K (Mᵍv) = 24 · vᵀG_K v.
```

**Exactitud completa de la sucesión larga.** Para una aplicación de cadena `f : C → D` entre
complejos de `ℤ`, el cono de H41 (`∂₁,∂₂,∂₃`) satisface las **seis** equivalencias de exactitud:

```
H₀(D):  d₁y = z − f₀x,                 H₀(C):  d₁y = f₀x  ⟺  d₁(−y) + f₀x = 0,
H₁(D):  d₂y + f₁x = z ∧ c₁x = 0,       H₁(C):  c₁x = 0 ∧ d₂y = f₁x,
H₂(D):  f₂x = y ∧ c₂x = 0,             H₂(C):  c₂x = 0 ∧ f₂x = 0,
```

y de ellas el **corolario de cuasi-isomorfismo**: si el cono es acíclico, `f_*` es isomorfismo en
grados `0`, `1` y `2`. El enunciado es general sobre los diferenciales `d₁,d₂,c₁,c₂` y el grado
`f₀,f₁,f₂`; no usa que `f` sea la identidad.

**D'Ocagne y divisibilidad de escalas Pell-3.** Con `μⁿ = bₙ√3 + aₙ`:

```
b_{m+1} b_n − b_m b_{n+1} = b_{n−m}          (0 ≤ m ≤ n ≤ 12),
b_m | b_{k·m}                                 (1 ≤ m, k ≤ 8),
```

la primera derivada de la adición de H41 y la segunda por inducción en `k` sobre
`pell3_invariante_inflacion`.

**Certificado en Lean.** `CentralizadorSpectreSucesionConoPellH42.lean` (664 líneas, 26 594
bytes) prueba 40 teoremas: 6 sin axioma alguno, 1 con `[propext]`, 12 con
`[propext, Quot.sound]` y 21 con `[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`,
0 `axiom` propio, 0 `native_decide`, 0 warnings. `cierre_h42` instancia juntas la conmutación con
`D12`, la cancelación orbital, la exactitud completa del cono, D'Ocagne y la divisibilidad.

**Verificador B2B.** `--centralizador-spectre-sucesion-cono` añade el bloque homónimo recalculado
con `_centralizador_spectre_sucesion_cono_layout`, sin importar `homologia_z12`: la matriz `specM`
y sus `175` comprobaciones de centralización, `17` de anulación orbital y energía (`×24`), `1645`
aplicaciones de cadena escalares en `[−2,2]⁷` con `80 605` comprobaciones de exactitud, `91`
identidades de D'Ocagne y `64` de divisibilidad. En `homologia_z12.py`,
`centralizador_spectre_sucesion_cono_pell()` repite las mismas cuentas dentro de `--self-test`.

```json
{"centralizador": {"mu": [2,2,0,−1], "conmuta_d12": true, "comprobaciones": 175},
 "orbital": {"anulacion": true, "energia_escala": 24, "comprobaciones": 17},
 "sucesion_larga": {"general": true, "dominio": [−2,2], "cadenas": 1645,
                    "comprobaciones": 80605, "cuasi_isomorfismo": true},
 "docagne": {"tope": 12, "comprobaciones": 91},
 "divisibilidad": {"escalas": [1,8], "comprobaciones": 64}}
```

`LAYOUT_H42_Z12.json` (13 551 bytes, sha256 `f275a8e9…025b5b6d`) almacena el payload re-sellado.

**Manifiesto de publicación.** `PUBLICACION_H42.json` (`esquema = "publicacion-h42-v1"`)
sustituye a `PUBLICACION_H41.json` como manifiesto vivo y sella con `sha256` el hito, los conteos,
el conjunto de axiomas `[propext, Classical.choice, Quot.sound]`, el payload H42 completo y los
hashes de los 12 archivos que lo sostienen. `--emitir-publicacion` lo regenera de forma
determinista y `--auditar-publicacion` lo verifica de punta a punta.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H42_Z12.json --centralizador-spectre-sucesion-cono
python3 -B scripts/verificar_geometria_b2b.py --auditar-publicacion
python3 -B scripts/homologia_z12.py --self-test
```

**Cierre del ciclo H42.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0
con **47 módulos y 614 teoremas** con axiomas; `estado.py --verificar` RC 0 con artefactos
frescos. Sin el flag la salida sigue siendo byte a byte la de `db0bf37` (`bad=0`); mutar un byte
sin re-sellar o un número con re-sello da RC 1.

**Lo que no se afirma.** `specM` está en el centralizador de `D12` como grupo de isometrías
integrales de las Gram dadas, no como clasificación de simetrías del Spectre físico; la
cancelación orbital es álgebra sobre `ℤ`, no un enunciado espectral. La exactitud completa es de
complejos de cadenas **libres** escalares sobre `ℤ`, no el teorema general sobre módulos o
torsión. D'Ocagne y la divisibilidad son identidades de recurrencia, no física ni aritmética de
primos más allá de la que se enuncia. El manifiesto sella bytes y conteos, no semántica externa ni
fabricabilidad; la frontera de confianza es la del árbol: aritmética exacta, ausencia de `sorry`,
y nada más.

## 55. `H43`: Cayley–Hamilton del Spectre, naturalidad del cono y ecuación de Pell-3

H42 dejó `specM` en el centralizador de `D12`; H43 cierra su álgebra intrínseca —el polinomio
característico doble, la traza y el determinante de todas sus potencias, la forma de Gram—,
prueba que el cono de H41 es **natural** bajo el automorfismo de signo `Φ(α,β)` y completa el
flujo de Pell-3 con la ecuación `aₙ²−3bₙ²=1`, la duplicación y los índices impares, incluida la
**refutación formal** de una identidad publicada que era falsa.

**Cayley–Hamilton y espectro.** Con `specM` la matriz `4×4` de H42, se prueba primero

```
specM² = 4·specM − I,
```

y de ahí el polinomio característico real, no postulado:

```
χ(t) = det(tI − specM) = t⁴ − 8t³ + 18t² − 8t + 1 = (t² − 4t + 1)²,
χ(specM) = specM⁴ − 8specM³ + 18specM² − 8specM + I = 0.
```

Escribiendo `specMⁿ = uI + v·specM`, la traza es `4u + 8v` y `parMu` da `(u,v) = (aₙ,−bₙ)`; de
ahí

```
tr(specMⁿ) = 4aₙ,     det(specMⁿ) = (aₙ² − 3bₙ²)² = 1,
specMᵀ G_H specM = 7·G_H + 12·G_K,
```

donde la última línea es la norma espectral sobre el retículo hermítico de H39. La traza recupera
la sucesión de Pell-3 (`1, 2, 7, 26, 97, …`) desde la matriz, cerrando el círculo entre H35 y H42.

**Naturalidad del cono.** Para `α,β ∈ {−1,+1}` se define el automorfismo de signo

```
Φ(α,β)(x,y) = (α·x, β·y)
```

y se prueba que respeta **toda** la estructura del cono de H41:

```
∂₁(Φ p) = α·D.d₁p₁ + β·f₀p₂,          ∂₂(Φ p) = (α·D.d₂p₁ + β·f₁p₂, −β·C.d₁p₂),
Φ(s,s) es morfismo de cadenas,        i₁,i₂ escalan por α,     p₁,p₂ escalan por β.
```

Sólo la diagonal `Φ(s,s)` es de cadenas; con signos independientes el cono se retuerce, y eso se
dice en el enunciado en vez de esconderse. El verificador recorre `4` signos y `1 645`
aplicaciones de cadena escalares, con `98 940` comprobaciones de las fórmulas anteriores.

**Pell-3 completo y una identidad falsa.** La ecuación `aₙ²−3bₙ²=1` se instancia en índice par e
impar, y se prueban

```
a_{2n} = aₙ² + 3bₙ²,      b_{2n} = 2aₙbₙ,
a_{2n+1} = a_{n+1}aₙ + 3b_{n+1}bₙ,      b_{2n+1} = b_{n+1}² − bₙ².
```

La última **no** es la identidad que circulaba, `b_{2n+1} = bₙ² + b_{n+1}²`: con `n=1` da
`b₃ = 15` frente a `b₁²+b₂² = 1+16 = 17`. El teorema `identidad_ingenua_falsa` la refuta sobre
`ℤ` (`¬ (b₃ = b₁²+b₂²)`), y la ley correcta —diferencia de cuadrados— queda probada aparte. La
diferencia no es cosmética: `b₃=15` es el valor de la tabla, `17` no.

**Certificado en Lean.** `CayleyHamiltonSpectreNaturalidadConoPellH43.lean` (347 líneas, 13 380
bytes) prueba 28 teoremas: 5 sin axioma alguno, 2 con `[propext]`, 4 con `[propext, Quot.sound]` y
17 con `[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings. `specM_cuadrado`, `cayley_hamilton_spectre` y `det_combinacion` son
cálculo directo (`decide`/`grind`); `potencia_specM_forma` y `traza_potencia_specM` van por
inducción; `naturalidad_phi_cono` empaqueta las cinco familias de leyes y `ecuacion_pell3` reusa
`pell3_invariante_inflacion` de H36.

**Verificador B2B.** `--cayley-hamilton-spectre-naturalidad` añade el bloque homónimo recalculado
con `_cayley_hamilton_spectre_naturalidad_layout`, sin importar `homologia_z12`: `96`
comprobaciones del polinomio `χ` y de `specM²`, `4` signos y `1 645` cadenas con `98 940`
comprobaciones de naturalidad, y `78` de Pell-3 (más `13` de la refutación de Gemini, contraejemplo
`[1, 15, 17]`). En `homologia_z12.py`, `cayley_hamilton_spectre_naturalidad_cono_pell()` repite las
mismas cuentas dentro de `--self-test`.

```json
{"cayley_hamilton": {"mu": [2,2,0,−1], "polinomio": [1,−8,18,−8,1], "comprobaciones": 96},
 "naturalidad": {"signos": 4, "cadenas": 1645, "comprobaciones": 98940},
 "pell": {"tope": 12, "gemini_refutada": true, "contraejemplo": [1,15,17], "comprobaciones": 78}}
```

`LAYOUT_H43_Z12.json` (13 381 bytes, sha256 `57ed50e8…1297c8a6`) almacena el payload re-sellado.

**Manifiesto de publicación.** `PUBLICACION_H43.json` (`esquema = "publicacion-h43-v1"`)
sustituye a `PUBLICACION_H42.json` como manifiesto vivo y sella con `sha256` el hito, los conteos,
el conjunto de axiomas `[propext, Classical.choice, Quot.sound]`, el payload H43 completo y los
hashes de los 12 archivos que lo sostienen. `--emitir-publicacion` lo regenera de forma
determinista y `--auditar-publicacion` lo verifica de punta a punta.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H43_Z12.json --cayley-hamilton-spectre-naturalidad
python3 -B scripts/verificar_geometria_b2b.py --auditar-publicacion
python3 -B scripts/homologia_z12.py --self-test
```

**Cierre del ciclo H43.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0
con **48 módulos y 642 teoremas** con axiomas; `estado.py --verificar` RC 0 con 83 artefactos
frescos. Sin el flag la salida sigue siendo byte a byte la de `d642acdd` (`bad=0`); mutar un byte
sin re-sellar o un número con re-sello da RC 1.

**Lo que no se afirma.** Que `specMⁿ` tenga traza `4aₙ` y determinante `1` es álgebra exacta sobre
`ℤ`, no un enunciado sobre un operador físico ni sobre un espectro de frecuencias. La naturalidad
de `Φ` es de los complejos de cadenas **libres** escalares sobre `ℤ` que H41 definió, no del cono
general de una categoría derivada ni de módulos con torsión. La refutación de `bₙ²+b_{n+1}²` es
aritmética de la sucesión de Pell-3, no una afirmación sobre la fuente que la publicó. El
manifiesto sella bytes y conteos, no semántica externa: certifica que los archivos y sus hashes
coinciden, no que exista una aplicación industrial. Nada decide fabricabilidad, física ni
periodicidad.

## 56. `H44`: deflación entera del Spectre, escalado cuadrático, homotopía de conos y Bézout de Pell-3

H43 probó que `specM` anula `(t²−4t+1)²` y que domina el retículo hermítico. H44 explota esa
álgebra en tres direcciones que hasta ahora estaban sólo calculadas fuera de Lean: la **inversa
entera** `4I − specM`, el **escalado cuadrático** de las normas de Gram por la sucesión par de
Pell-3, y la **homotopía de cadenas** que transporta isomorfismos entre los conos de H41. Cierra
con la identidad de Bézout de la sucesión, con el signo que realmente tiene.

**Deflación entera.** Se define `D = 4·I − specM` y se prueba, por cálculo directo,

```
D·specM = specM·D = I,      det(D) = 1,
Dᵀ G_H D = 7·G_H − 12·G_K,      Dᵀ G_K D = −4·G_H + 7·G_K,
D·specMⁿ = specMⁿ·D  para todo n.
```

La última línea dice más de lo que parece: `D` no sólo invierte `specM`, también conmuta con todas
sus potencias y con las `24` simetrías `M ∈ d12M` de H42 (`deflacion_conmuta_mem_d12M`). Las
formas de Gram conjugadas **no** son `4G_H + 7G_K`: el signo de `G_K` es negativo, y el pre-check
de H43 que lo tenía al revés se corrigió aquí. El verificador recorre `13` potencias y contrasta
`D` con la matriz explícita `[[2,−1,0,1],[−2,2,−1,0],[0,−1,2,−2],[1,0,−1,2]]`.

**Escalado cuadrático.** Con `gramM4 G M = MᵀGM` y las identidades de asociatividad de H41 se
prueba, por inducción sobre `n` y usando el paso doble par
`parMu(2n+2) = (7a_{2n}+12b_{2n}, 4a_{2n}+7b_{2n})`,

```
(specMⁿ)ᵀ G_H specMⁿ = a_{2n}·G_H + 3b_{2n}·G_K,
(specMⁿ)ᵀ G_K specMⁿ = b_{2n}·G_H + a_{2n}·G_K.
```

El caso `n=1` es exactamente la norma de H43; el escalado dice que el retículo hermítico de H39 se
estira según la subsucesión par de Pell-3, y no según una fórmula cuadrática inventada. El
verificador comprueba `20` igualdades matriciales para `n = 0,…,9`.

**Homotopía y conos.** Se define `HomotopiaCadena3 f g` como el dato `(h₀,h₁)` que satisface

```
f₀ − g₀ = D.d₁∘h₀,      f₁ − g₁ = h₀∘C.d₁ + D.d₂∘h₁,      f₂ − g₂ = h₁∘C.d₂,
```

y se prueba primero lo que una homotopía implica en homología:

```
f₀ − g₀ es frontera en grado 0,
sobre ciclos de C, f₁ − g₁ es frontera en grado 1,
sobre ciclos de C, f₂ − g₂ = 0 en grado 2.
```

Después se construyen `Ψ_h(y,x) = (y − h₀x, x)` y su análogo de grado `2`, se verifica que
conmutan con los diferenciales de los conos `Cone(g) → Cone(f)` y que son inversos bilaterales:
`isomorfismo_conos_homotopicos` devuelve las dos aplicaciones `AplicacionCono3`, las identidades en
grados `0` y `3` y las cuatro igualdades `Ψ⁻¹∘Ψ = id`, `Ψ∘Ψ⁻¹ = id` en grados `1` y `2`. El
verificador barre `1 645` cadenas escalares y `292 995` comprobaciones.

**Bézout, con el signo correcto.** La identidad que circulaba, `a_{n+1}bₙ − aₙb_{n+1} = 1`, tiene
el signo invertido: el determinante de `[[2,3],[1,2]]ⁿ` es `+1` en la orientación
`aₙb_{n+1} − a_{n+1}bₙ`. Se prueban las tres piezas:

```
bezout_pell3:                aₙb_{n+1} − a_{n+1}bₙ = 1,
bezout_pell3_signo_invertido: a_{n+1}bₙ − aₙb_{n+1} = −1,
bezout_pell3_explicito:       1·1 − 2·0 = 1  en n = 0,
identidades_pares_pell3:      a_{2n} = 2aₙ² − 1 = 6bₙ² + 1,  b_{2n} = 2aₙbₙ,
dualidad_paridad_pell3:       a_{2n+1} = 2a_{2n} + 3b_{2n},  b_{2n+1} = a_{2n} + 2b_{2n}.
```

La corrección no es un detalle de notación: con el signo equivocado la identidad es **falsa** para
todo `n ≥ 1`, y el verificador comprueba ambas variantes para `n = 0,…,12` (26 comprobaciones).

**Certificado en Lean.** `DeflacionSpectreHomotopiaConoBezoutPellH44.lean` (477 líneas, 18 717
bytes) prueba 24 teoremas: 6 sin axioma alguno, 3 con `[propext, Quot.sound]` y 15 con
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings. `inversa_spectre_izquierda_derecha`, `determinante_deflacion_uno` y
`deflacion_formas_GH_GK` son cálculo (`decide`); `gramM4_mul` reordena con `transposeM4_mul` y
`mulM4_asoc`; `escalado_cuadratico_potencia_spectre` es la inducción descrita;
`homotopia_induce_igualdad_homologia` e `isomorfismo_conos_homotopicos` trabajan sobre las
estructuras `HomotopiaCadena3`/`AplicacionCono3`; `cierre_h44` empaqueta los quince hechos.

**Verificador B2B.** `--deflacion-spectre-homotopia-cono` añade el bloque homónimo recalculado con
`_deflacion_spectre_homotopia_cono_layout`, sin importar `homologia_z12`: deflación con inversa,
determinante, formas y `13` conmutaciones; `20` comprobaciones de escalado hasta `n=9`; `1 645`
cadenas y `292 995` comprobaciones de homotopía; `26` de Bézout; `39` de las identidades pares y
`13` de dualidad de paridad. En `homologia_z12.py`,
`deflacion_spectre_homotopia_cono_bezout_pell()` repite las mismas cuentas dentro de `--self-test`.

```json
{"deflacion": {"matriz": [[2,-1,0,1],[-2,2,-1,0],[0,-1,2,-2],[1,0,-1,2]], "inversa": true,
               "determinante": true, "formas": true, "conmutacion_comprobaciones": 13},
 "escalado": {"tope": 9, "comprobaciones": 20},
 "homotopia": {"cadenas": 1645, "comprobaciones": 292995, "conos": true},
 "bezout": {"tope": 12, "comprobaciones": 26, "signo": "a_n b_{n+1} - a_{n+1} b_n = 1"}}
```

`LAYOUT_H44_Z12.json` (13 397 bytes, sha256 `29b86c4a…526800ee`) almacena el payload re-sellado
sobre los mismos 77 polígonos y 1 001 vértices.

**Manifiesto de publicación.** `PUBLICACION_H44.json` (`esquema = "publicacion-h44-v1"`) sustituye
a `PUBLICACION_H43.json` como manifiesto vivo y sella con `sha256` el hito, los conteos, el
conjunto de axiomas `[propext, Classical.choice, Quot.sound]`, el payload H44 completo y los hashes
de los 12 archivos que lo sostienen. `--emitir-publicacion` lo regenera de forma determinista y
`--auditar-publicacion` lo verifica de punta a punta.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H44_Z12.json --deflacion-spectre-homotopia-cono
python3 -B scripts/verificar_geometria_b2b.py --auditar-publicacion
python3 -B scripts/homologia_z12.py --self-test
```

**Cierre del ciclo H44.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0
con **49 módulos y 666 teoremas** con axiomas; `estado.py --verificar` RC 0 con 84 artefactos
frescos. Sin el flag la salida sigue siendo byte a byte la de `f5a396e` (`bad=0`, 124
comparaciones); mutar un byte sin re-sellar o un número con re-sello da RC 1 en las 6 mutaciones.

**Lo que no se afirma.** Que `4I − specM` sea inversa de `specM` y que las formas de Gram se
escalen por `a_{2n}` es álgebra exacta sobre `ℤ`, no una afirmación sobre un operador físico ni
sobre estabilidad numérica de un algoritmo. La homotopía es de los complejos de cadenas **libres**
escalares sobre `ℤ` que H41 definió, no del cono general de una categoría derivada ni de módulos
con torsión, y la igualdad de homología es la que se sigue de las fórmulas, no un isomorfismo
canónico. La corrección del signo de Bézout es aritmética de la sucesión de Pell-3, no un juicio
sobre la fuente que la publicó. El manifiesto sella bytes y conteos, no semántica externa. Nada
decide fabricabilidad, física ni periodicidad.

## 57. `H45`: reducción lineal del Spectre, invariancia de norma, lema de los cinco en conos y Cassini de Pell-3

H44 invirtió `specM` y escaló sus formas de Gram por la subsucesión par de Pell-3. H45 exprime la
relación cuadrática `specM² = 4·specM − I` hasta el final: toda potencia se escribe con **dos**
coeficientes consecutivos, no con cuatro; la acción del Spectre **conserva** la norma ciclotómica y
la forma bicuadrática; los conos de H41 forman una **categoría** con identidad y composición; un
isomorfismo de conos transporta la aciclicidad (lema de los cinco constructivo); y Cassini y la
adición de Pell-3 se leen como determinante y como suma de índices.

**Reducción lineal de las potencias.** De `specM² = 4·specM − I` y `specM^n = a_n·specM − b_n·I`
(H43) se elimina el término `a_n` usando `a_{n+1} − 2b_{n+1} = −b_n`:

```
specM^(n+1) = b_{n+1}·specM − b_n·I,
potenciaM4 specM (n+1) = combinacionM4 (−(parMu n).2) ((parMu (n+1)).2).
```

`potencia_spectre_lineal` es la igualdad matricial y `potencia_spectre_lineal_forma` su lectura en
la base de H43; `potencia_spectre_lineal_explicito` la contrasta en los cuatro primeros pasos. El
verificador recorre `n = 0,…,12` y comprueba el par consecutivo y la matriz (26 comprobaciones).

**Invariancia de la norma.** La acción de `specM^n` sobre `Z[ζ₁₂]` es la multiplicación por `μ^n`:
`actM4_potencia_specM` prueba `actM4 (potenciaM4 specM n) v = mulZ12 (potenciaZ12 n muSpectre) v`.
Como `μ` tiene norma `1`, la norma ciclotómica se conserva:

```
invariancia_norma_spectre:            N(specM^n · v) = N(v),
normaBicuadratica v := Q_H(v)² − 3·Q_K(v)²,
norma_bicuadratica_cuatro_norma:      Q_H(v)² − 3·Q_K(v)² = 4·N(v),
invariancia_norma_bicuadratica_spectre: Q(specM^n · v) = Q(v).
```

El verificador barre `n = 0,…,8` sobre los `81` vectores de `{−1,0,1}⁴` y contrasta acción, norma,
identidad bicuadrática e invariancia (2 916 comprobaciones).

**Funtorialidad del cono.** `idCono` y `compCono` son la identidad y la composición grado a grado de
las aplicaciones de cono de H41. `funtorialidad_cono_id_izq`, `funtorialidad_cono_id_der` y
`funtorialidad_cono_asoc` prueban

```
compCono (idCono g) F = F,   compCono F (idCono f) = F,
compCono (compCono H G) F = compCono H (compCono G F),
```

de modo que los conos de un par de aplicaciones de cadena forman una categoría. El verificador
recorre `3⁶` pares de homotopías y los cuatro grados (52 488 comprobaciones).

**Lema de los cinco constructivo.** `IsomorfismoCono F` empaqueta las cuatro aplicaciones inversas
grado a grado (`psi0…psi3`), la preservación del cero (`cero0…cero3`) y las identidades
`PsiInv ∘ Psi = id` y `Psi ∘ PsiInv = id`. Con ese dato se prueba que la aciclicidad se transporta:
`lema_cinco_cono_aciclico : ConoAciclico f → ConoAciclico g`, su recíproco vía
`aciclicidad_conos_homotopicos : HomotopiaCadena3 f g → (ConoAciclico f ↔ ConoAciclico g)`, y
`lema_cinco_cono_cuasi_isomorfismo`, que hereda el cuasi-isomorfismo de H42. El verificador modela
`gᵢ = fᵢ − d∘h` sobre `219` cadenas escalares, comprueba que sigue siendo cadena, que `Psi_h`
conmuta con `d₁,d₂,d₃`, preserva el cero y es inversible (53 217 comprobaciones).

**Cassini como determinante.** La identidad de Cassini es el determinante de la matriz de dos pasos:

```
a_{n+2}·a_n − a_{n+1}² = 3,      b_{n+2}·b_n − b_{n+1}² = −1,
```

`cassini_determinante_pell3` la prueba para todo `n`; el verificador la recorre hasta `n = 12`
(26 comprobaciones).

**Suma de índices.** La adición de Pell-3 `parMu(m+n) = parMu(m)·parMu(n)` da, tras desplazar un
índice,

```
suma_indices_b_pell3:      b_{m+n+1} = b_{m+1}·b_{n+1} − b_m·b_n,
suma_indices_a_pell3:      a_{m+n+1} = a_{m+1}·a_n + 3·b_{m+1}·b_n,
suma_indices_b_simetrica:  b_{m+n}   = a_m·b_n + b_m·a_n,
```

con `suma_indices_explicito` como muestra decidible. El verificador barre `m,n = 0,…,7` (192
comprobaciones).

**Certificado en Lean.** `InvarianciaNormaSpectreCincoConoCassiniPellH45.lean` (554 líneas, 21 449
bytes) prueba 26 teoremas: 11 sin axioma alguno, 1 con `[propext]`, 3 con `[propext, Quot.sound]` y
11 con `[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings. `potencia_spectre_lineal` es la reducción matricial;
`actM4_potencia_specM` e `invariancia_norma_spectre` son inducción sobre la acción;
`norma_bicuadratica_cuatro_norma` es cálculo (`decide`); `funtorialidad_cono_*` y
`isomorfismoCono_inyectivo_psi*` son extensionalidad; `lema_cinco_cono_aciclico` y
`aciclicidad_conos_homotopicos` usan `IsomorfismoCono`; `cierre_h45` empaqueta los doce hechos.

**Verificador B2B.** `--invariancia-norma-spectre-cinco` añade el bloque homónimo recalculado con
`_invariancia_norma_spectre_cinco_layout`, sin importar `homologia_z12`: `26` comprobaciones de
reducción lineal, `2 916` de norma sobre `81` vectores hasta `n=8`, `52 488` de funtorialidad,
`219` cadenas y `53 217` comprobaciones del isomorfismo de conos, `26` de Cassini y `192` de suma de
índices. En `homologia_z12.py`, `invariancia_norma_spectre_cinco_cono_cassini_pell()` repite las
mismas cuentas dentro de `--self-test`.

```json
{"reduccion_lineal": {"tope": 12, "comprobaciones": 26,
                      "forma": "specM^(n+1) = b_{n+1} specM - b_n I"},
 "norma": {"tope": 8, "vectores": 81, "comprobaciones": 2916,
           "ley": "N(specM^n v) = N(v), Q_H^2 - 3Q_K^2 = 4N"},
 "funtorialidad": {"comprobaciones": 52488, "identidad": true, "asociatividad": true},
 "cinco": {"cadenas": 219, "comprobaciones": 53217, "isomorfismo": true},
 "cassini": {"n": 13, "comprobaciones": 26, "constantes": [3, -1]},
 "sumas": {"tope": 7, "comprobaciones": 192}}
```

`LAYOUT_H45_Z12.json` (13 399 bytes, sha256 `21b1aee0…08b50f5e`) almacena el payload re-sellado
sobre los mismos 77 polígonos y 1 001 vértices.

**Manifiesto de publicación.** `PUBLICACION_H45.json` (`esquema = "publicacion-h45-v1"`) sustituye
a `PUBLICACION_H44.json` como manifiesto vivo y sella con `sha256` el hito, los conteos, el conjunto
de axiomas `[propext, Classical.choice, Quot.sound]`, el payload H45 completo y los hashes de los 12
archivos que lo sostienen. `--emitir-publicacion` lo regenera de forma determinista y
`--auditar-publicacion` lo verifica de punta a punta.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H45_Z12.json --invariancia-norma-spectre-cinco
python3 -B scripts/verificar_geometria_b2b.py --auditar-publicacion
python3 -B scripts/homologia_z12.py --self-test
```

**Cierre del ciclo H45.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0
con **50 módulos y 692 teoremas** con axiomas; `estado.py --verificar` RC 0 con 85 artefactos
frescos. Sin el flag la salida sigue siendo byte a byte la de `193f12b` (`bad=0`, 125
comparaciones); mutar un byte sin re-sellar o un número con re-sello da RC 1.

**Lo que no se afirma.** Que `specM^n` se reduzca a dos coeficientes y que conserve la norma
ciclotómica es álgebra exacta sobre `ℤ`, no una afirmación sobre un operador físico ni sobre
estabilidad numérica. La categoría de conos es la de los complejos de cadenas **libres** escalares
sobre `ℤ` de H41, no una categoría derivada general ni módulos con torsión; el lema de los cinco se
prueba con inversas explícitas, no como un teorema de categorías abelianas. Cassini y la suma de
índices son aritmética de Pell-3. El manifiesto sella bytes y conteos, no semántica externa. Nada
decide fabricabilidad, física ni periodicidad.

## 58. `H46`: ecuación cuadrática universal de `M_Spec^n`, polinomio característico, polarización, rotación de Puppe y álgebra de Pell-3

H45 redujo toda potencia del Spectre a dos coeficientes consecutivos y probó que la acción conserva
la norma. H46 cierra la descripción algebraica de `specM^n`: la **ecuación cuadrática universal**
`X² − 2a_n X + I = 0`, el **polinomio característico** `(t² − 2a_n t + 1)²` con su traza doble, la
**polarización** del par de Gram `(G_H, G_K)`, la **rotación de Puppe** `Cono(j) ≃ C[1]` y el
álgebra completa de Pell-3 (multiplicación, diferencia y triple escala).

**Ecuación cuadrática universal.** Como `specM` tiene polinomio mínimo `t² − 4t + 1`, toda potencia
`X = specM^n` satisface `X² − 2a_n X + I = 0`, y la base de H43 se reescribe como
`specM^n = (a_n − 2b_n)·I + b_n·specM`:

```
cuadratica_potencia_spectre n:
  specM^{2n} − 2 a_n specM^n + I = 0,
  specM^n = combinacionM4 (a_n − 2 b_n) b_n.
combinacionM4_suma / _escala / _uno / _cero / _mul: el álgebra de la combinación.
```

**Polinomio característico y traza doble.** `polinomio_potencia_expansion` desarrolla
`(t² − 2a_n t + 1)² = t⁴ − 4a_n t³ + (4a_n² + 2)t² − 4a_n t + 1`; `traza_potencia_doble` prueba
`tr(specM^{2n}) = 8a_n² − 4 = 4a_{2n}`; `caracteristico_potencia_spectre` reúne el polinomio y la
traza.

**Polarización de `G_H` y `G_K`.** La unidad `μ^{2n} = a_{2n} + b_{2n}√3` transporta el par de
formas de Gram:

```
Q_H(specM^n v) = a_{2n} Q_H(v) + 3 b_{2n} Q_K(v),
Q_K(specM^n v) = b_{2n} Q_H(v) + a_{2n} Q_K(v).
```

`formaCuadratica4_suma`, `_escala` y `_act_gram` preparan la linealidad; `polarizacion_formas_potencia_spectre`
da las dos leyes para todo `n` y todo `v ∈ ℤ⁴`.

**Rotación de Puppe.** Para la inclusión `j : D → Cono(f)` se construye `Cono(j)` en grados `0..4`
con `cjD1…cjD4` (el grado `4` tiene dominio `PEmpty`), y la proyección `π : Cono(j) → C[1]` con
`puppePi0…puppePi3`. `cono_inclusion_cuadra` prueba `d₁d₂ = 0` y `d₂d₃ = 0`;
`pi_cono_inclusion_morfismo` prueba que `π` conmuta con signo (`π₁∘d₂ = −d₁^C∘π₂`,
`π₂∘d₃ = −d₂^C∘π₃`); `puppe_H0_trivial` da `H₀ = 0` y `puppe_ciclo{1,2,3}_lift` /
`puppe_borde{1,2,3}_lift` construyen los liftings e inversos explícitos en grados `1, 2, 3`.
`PuppeCuasi` empaqueta las cuatro condiciones y `puppe_cuasi_isomorfismo` concluye que `π` induce
isomorfismos en homología: `Cono(j) ≃ C[1]`.

**Álgebra de Pell-3.** `multiplicacion_pell3` prueba
`a_{m+n} = a_m a_n + 3b_m b_n`, `b_{m+n} = a_m b_n + b_m a_n`; `diferencia_pell3` (con `m ≤ n`) da
la resta análoga; `triple_escala_pell3` prueba `a_{3n} = 4a_n³ − 3a_n`,
`b_{3n} = 12b_n³ + 3b_n`, y `triple_escala_pell3_valores` fija `(a₃,b₃) = (26,15)` y
`(a₆,b₆) = (1351,780)`.

**Certificado en Lean.** `MinimoPotenciaSpectrePuppeConoPellH46.lean` (581 líneas, 22 937 bytes,
namespace `MinimoPotenciaSpectrePuppeConoPellH46`) prueba 28 teoremas: 4 sin axioma alguno, 0 con
`[propext]`, 3 con `[propext, Quot.sound]` y 21 con `[propext, Classical.choice, Quot.sound]`; 0
`sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`, 0 warnings. El `cierre_h46` reúne las diez
afirmaciones del hito en un solo enunciado.

**Verificador y manifiesto.** `--minimo-potencia-spectre-puppe` recalcula el bloque con
`_minimo_potencia_spectre_puppe_layout` (sin importar `homologia_z12`) por enteros exactos:

```
{"cuadratica": {"tope": 12, "comprobaciones": 39},
 "caracteristico": {"tope": 12, "comprobaciones": 117},
 "polarizacion": {"tope": 8, "vectores": 81, "comprobaciones": 1458},
 "puppe": {"cadenas": 219, "H0": 0, "rotacion": true, "comprobaciones": 27717},
 "pell3_multiplicacion": {"tope": 9, "comprobaciones": 200},
 "pell3_diferencia": {"tope": 9, "comprobaciones": 110},
 "pell3_triple": {"tope": 9, "comprobaciones": 20,
                  "valores": [26, 15, 1351, 780]}}
```

`LAYOUT_H46_Z12.json` (13 329 bytes, sha256 `4417755f…501630bf`) almacena el payload re-sellado
sobre los mismos 77 polígonos y 1 001 vértices. `PUBLICACION_H46.json`
(`esquema = "publicacion-h46-v1"`) sustituye a `PUBLICACION_H45.json` como manifiesto vivo y sella
con `sha256` el hito, los conteos, el conjunto de axiomas
`[propext, Classical.choice, Quot.sound]`, el payload H46 completo y los hashes de los 12 archivos
que lo sostienen. `--emitir-publicacion` lo regenera de forma determinista y
`--auditar-publicacion` lo verifica de punta a punta.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H46_Z12.json --minimo-potencia-spectre-puppe
python3 -B scripts/verificar_geometria_b2b.py --auditar-publicacion
python3 -B scripts/homologia_z12.py --self-test
```

**Cierre del ciclo H46.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0
con **51 módulos y 720 teoremas** con axiomas; `estado.py --verificar` RC 0 con 86 artefactos
frescos. Sin el flag la salida sigue siendo byte a byte la de `a39d251` (`bad=0`, 137
comparaciones); mutar un byte sin re-sellar o un número con re-sello da RC 1.

**Lo que no se afirma.** La ecuación cuadrática, el polinomio característico y la polarización son
álgebra exacta sobre `ℤ`, no estabilidad numérica ni espectro físico. La rotación de Puppe se prueba
para complejos de cadenas **libres** escalares sobre `ℤ` de grados `0..3` con el modelo explícito
`cjD1…cjD4`, no en una categoría derivada general ni con módulos con torsión. La multiplicación,
diferencia y triple escala son aritmética de Pell-3. El manifiesto sella bytes y conteos, no
semántica externa. Nada decide fabricabilidad, física ni periodicidad.

## 59. `H47`: generador hiperbólico `J = M_Spec − 2I`, potencias bilaterales, exactitud del cono y Catalan de Pell-3

H46 describió `specM^n` como polinomio. H47 introduce el **generador hiperbólico**
`J = M_Spec − 2I`, prueba `J² = 3I`, describe las potencias bilaterales `M^{±n} = a_n I ± b_n J`,
demuestra que la **aciclicidad del cono equivale al cuasi-isomorfismo** en los tres grados, y cierra
las identidades de **Catalan** y la **divisibilidad** de Pell-3.

**Generador y anillo `ℤ[J]`.** Con `mu = 2 + √3` y `specM` su matriz de multiplicación en `ℤ[ζ₁₂]`,

```
J_Spec = combinacionM4 (−2) 1 = M_Spec − 2I,
J² = 3I,  tr J = 0,  det J = 9,  J·M = M·J.
```

Su acción sobre las formas de Gram conserva y mezcla:

```
Jᵀ G_H J = 3 G_H,      Jᵀ G_K J = 3 G_K,
Jᵀ G_H + G_H J = 6 G_K, Jᵀ G_K + G_K J = 2 G_H.
```

`combinacionJ u v = u I + v J` dota a `ℤ[J]` de anillo conmutativo (`combinacionJ_mul`) y reduce
`specM = 2I + J`, `J = 0I + J`.

**Potencias bilaterales.** `inversaSpec = 4I − M = 2I − J` es la inversa bilateral, y para todo `n`:

```
M^n = a_n I + b_n J,        M^{-n} = a_n I − b_n J,
M^n M^{-n} = I = M^{-n} M^n,
M^n + M^{-n} = 2a_n I,      M^n − M^{-n} = 2b_n J,
tr(M^n) = 4a_n.
```

**Exactitud del cono.** `sucesion_exacta_larga_cono` reúne las seis equivalencias en `H₀,H₁,H₂`
de `D` y de `C`; `ConoCuasi` las empaqueta. `aciclico_implica_cuasi` (de H42) y el recíproco
constructivo `cuasi_implica_aciclico` dan

```
cuasi_isomorfismo_ssi_cono_aciclico :  Cono(f) acíclico  ↔  f induce isomorfismos en H₀,H₁,H₂.
```

**Catalan de Pell-3.** Para `k ≤ n`:

```
catalan_a_pell3 :  a_{n−k} a_{n+k} − a_n² = 3 b_k²,
catalan_b_pell3 :  b_n² − b_{n−k} b_{n+k} = b_k².
```

(La forma de `a` es la correcta: en `(n,k) = (2,1)` da `a₁a₃ − a₂² = 3b₁²`, es decir `2·26 − 49 = 3`.)

**Divisibilidad.** `divisibilidad_b_pell3` prueba `b_m | b_{k m}`. Para `a`:
`resto_a_doble_pell3` da `a_k | a_{2k} + 1`, con `a_{2k} + 1 = 2a_k²`, de modo que `a_k ∤ a_{2k}`;
`paso_divisibilidad_a_pell3` avanza `m → m + 2k`, y `divisibilidad_a_impar_pell3` concluye
`a_k | a_{(2q+1)k}`.

**Certificado en Lean.** `GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.lean` (548 líneas,
21 440 bytes, namespace `GeneradorHiperbolicoSpectreExactaConoCatalanPellH47`) prueba 35 teoremas:
14 sin axioma alguno, 2 con `[propext]`, 2 con `[propext, Quot.sound]` y 17 con
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings. `cierre_h47` reúne las afirmaciones del hito en un solo enunciado.

**Verificador y manifiesto.** `--generador-hiperbolico-spectre-exacta` recalcula el bloque con
`_generador_hiperbolico_spectre_exacta_layout` (sin importar `homologia_z12`) por enteros exactos:

```
{"generador": {"cuadrado": 3, "traza": 0, "determinante": 9,
               "mezcla_GH_GK": [6, 2], "comprobaciones": 10},
 "potencias": {"tope": 14, "bilateral": true, "cosh_sinh": true,
               "comprobaciones": 90},
 "sucesion_exacta": {"dominio": [-2, 2], "cadenas": 1645,
                     "comprobaciones": 1233750, "cuasi_isomorfismo": true},
 "catalan": {"tope": 12, "comprobaciones": 182,
             "identidad_a": true, "identidad_b": true},
 "divisibilidad": {"escalas_b": [1, 8], "impares_a": [1, 6],
                   "dobles_a": [1, 8], "comprobaciones": 130}}
```

`LAYOUT_H47_Z12.json` (13 498 bytes, sha256 `a7fc70eb…00572d`) almacena el payload re-sellado sobre
los mismos 77 polígonos y 1 001 vértices. `PUBLICACION_H47.json`
(`esquema = "publicacion-h47-v1"`) sustituye a `PUBLICACION_H46.json` como manifiesto vivo y sella
con `sha256` el hito, los conteos, el conjunto de axiomas
`[propext, Classical.choice, Quot.sound]`, el payload H47 completo y los hashes de los 12 archivos
que lo sostienen. `--emitir-publicacion` lo regenera de forma determinista y
`--auditar-publicacion` lo verifica de punta a punta.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H47_Z12.json --generador-hiperbolico-spectre-exacta
python3 -B scripts/verificar_geometria_b2b.py --auditar-publicacion
python3 -B scripts/homologia_z12.py --self-test
```

**Cierre del ciclo H47.** `lake build` RC 0 (106 jobs) y 0 warnings; `indice_progresivo.py --verificar`
RC 0 con **52 módulos y 755 teoremas** con axiomas; `estado.py --verificar` RC 0 con 87 artefactos
frescos; `kernel_separacion_exacta.py --self-test` RC 0; `homologia_z12.py --self-test` RC 0. Sin
el flag la salida sigue siendo byte a byte la de `d36fb0b` (`bad=0`, 69 comparaciones); mutar un byte
sin re-sellar o un número con re-sello da RC 1.

**Lo que no se afirma.** `J = M_Spec − 2I` y su anillo `ℤ[J]` son álgebra exacta sobre `ℤ`, no un
generador físico ni estabilidad numérica. La equivalencia «cono acíclico ⇔ cuasi-isomorfismo» se
prueba para aplicaciones de cadena escalares libres sobre `ℤ` en grados `0..3` con el modelo
explícito de H42, no en una categoría derivada general ni con módulos con torsión. Catalan y
divisibilidad son aritmética de Pell-3. El manifiesto sella bytes y conteos, no semántica externa;
nada decide fabricabilidad, física ni periodicidad.

## 60. `H48`: simetría generacional `M_Spec^{±n}`, escisión del cono y congruencias de Pell-3

H47 aisló el generador hiperbólico `J = M_Spec − 2I`. H48 explota la **simetría bilateral**
`M_Spec^{±n}`: descompone las formas de Gram, aísla la **recurrencia de generación** con coeficiente
`14`, escinde el cono mediante una **retracción** y una **sección** naturales, y cierra los
**puentes y congruencias** de Pell-3.

**Polarización bilateral.** Para `uI + vJ` las formas de Gram son

```
Q_H(u,v) = (u² + 3v²) G_H + 6uv G_K,
Q_K(u,v) = 2uv G_H + (u² + 3v²) G_K.
```

Especializando en `M^{±n} = a_n I ± b_n J` y usando `a_{2n} = a_n² + 3b_n²`, `b_{2n} = 2a_n b_n`:

```
Q_H^{(n)} = a_{2n} G_H + 3b_{2n} G_K,     Q_H^{(−n)} = a_{2n} G_H − 3b_{2n} G_K,
Q_K^{(n)} = b_{2n} G_H + a_{2n} G_K,      Q_K^{(−n)} = −b_{2n} G_H + a_{2n} G_K,
Q_H^{(n)} + Q_H^{(−n)} = 2a_{2n} G_H,     Q_H^{(n)} − Q_H^{(−n)} = 6b_{2n} G_K,
Q_K^{(n)} + Q_K^{(−n)} = 2a_{2n} G_K,     Q_K^{(n)} − Q_K^{(−n)} = 2b_{2n} G_H.
```

**Recurrencia de generación.** Los índices pares obedecen

```
a_{2(n+2)} = 14 a_{2(n+1)} − a_{2n},   b_{2(n+2)} = 14 b_{2(n+1)} − b_{2n},
M^{2(n+2)} = 14 M^{2(n+1)} − M^{2n},
det(tI − J) = (t² − 3)² = t⁴ − 6t² + 9.
```

El coeficiente `14 = 2·7` es la traza de `M²` en el cociente par y da la recurrencia característica
del subretículo generacional.

**Escisión del cono.** La retracción `p ↦ p.1` y la sección `y ↦ (y, 0) = inclusion1 y` verifican

```
proyeccionD1 ∘ seccionD1 = id,        proyeccionD2 ∘ seccionD2 = id,
p = (proyeccionD1 p, conector1 p),    p = (proyeccionD2 p, conector2 p),
d₁(y, 0) = D.d1 y,                    p₁(d₂(z, 0)) = D.d2 z,
```

de modo que el cono se escinde como `D ⊕ Cone(f)` con compatibilidad exacta con los diferenciales.
El automorfismo de signo `Φ(α,β)` transporta retracción, sección y conector con escalados `signo α`
y `signo β`.

**Puentes de Pell-3.** Para todo `n`:

```
a_{n+1} − a_n = b_{n+1} + b_n,        a_{n+1} + a_n = 3(b_{n+1} − b_n),
a_{2n+1} = 2 a_n a_{n+1} − 2,         b_{2n+1} = 2 a_{n+1} b_n + 1 = 2 a_n b_{n+1} − 1,
a_n a_{n+1} − 3 b_n b_{n+1} = 2,      a_n b_{n+1} − a_{n+1} b_n = 1.
```

**Congruencias.** La paridad es exacta: `a_{2n}` impar, `a_{2n+1}` par, `b_{2n}` par y `b_{2n+1}`
impar; equivalentemente `2 | b_n ⟺ 2 | n` y `2 | (a_n − (n+1))`. Módulo `3`:

```
3 ∤ a_n para todo n,        3 | b_n ⟺ 3 | n.
```

**Certificado en Lean.** `SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.lean`
(660 líneas, 26 448 bytes, namespace `SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48`)
prueba 43 teoremas: 4 sin axioma alguno, 2 con `[propext]`, 9 con `[propext, Quot.sound]` y 28 con
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings. `cierre_h48` reúne las afirmaciones del hito en un solo enunciado.

**Verificador y manifiesto.** `--simetria-generacional-spectre-escision` recalcula el bloque con
`_simetria_generacional_spectre_escision_layout` (sin importar `homologia_z12`) por enteros exactos:

```
{"formas_bilaterales": {"tope": 10, "comprobaciones": 88},
 "caracteristico": {"tope": 6, "recurrencia_tope": 10, "comprobaciones": 59},
 "escision_cono": {"dominio": [-2, 2], "cadenas": 1645,
                   "comprobaciones": 66040, "naturalidad": true},
 "pell_puentes": {"tope": 30, "comprobaciones": 217},
 "congruencias": {"tope": 30, "paridad": 124, "clases": 124,
                  "comprobaciones": 248}}
```

`LAYOUT_H48_Z12.json` (13 585 bytes, sha256 `a6e4bb41…4c63521b`) almacena el payload re-sellado
sobre los mismos 77 polígonos y 1 001 vértices. `PUBLICACION_H48.json`
(`esquema = "publicacion-h48-v1"`) sustituye a `PUBLICACION_H47.json` como manifiesto vivo y sella
con `sha256` el hito, los conteos, el conjunto de axiomas
`[propext, Classical.choice, Quot.sound]`, el payload H48 completo y los hashes de los 12 archivos
que lo sostienen. `--emitir-publicacion` lo regenera de forma determinista y
`--auditar-publicacion` lo verifica de punta a punta.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H48_Z12.json --simetria-generacional-spectre-escision
python3 -B scripts/verificar_geometria_b2b.py --auditar-publicacion
python3 -B scripts/homologia_z12.py --self-test
```

**Cierre del ciclo H48.** `lake build` RC 0 (108 jobs) y 0 warnings; `indice_progresivo.py --verificar`
RC 0 con **53 módulos y 798 teoremas** con axiomas; `estado.py --verificar` RC 0 con 88 artefactos
frescos; `kernel_separacion_exacta.py --self-test` RC 0; `homologia_z12.py --self-test` RC 0. Sin
el flag la salida sigue siendo byte a byte la de `e0ea0a8` (`bad=0`, 88 comparaciones); mutar un byte
sin re-sellar o un número con re-sello da RC 1.

**Lo que no se afirma.** La polarización bilateral y la recurrencia `14` son álgebra exacta sobre
`ℤ`, no dinámica física ni estabilidad numérica. La escisión del cono se prueba para aplicaciones de
cadena escalares libres sobre `ℤ` en grados `0..3` con el modelo explícito de H42, no en una categoría
derivada general ni con módulos con torsión. Las congruencias son aritmética de Pell-3. El manifiesto
sella bytes y conteos, no semántica externa; nada decide fabricabilidad, física ni periodicidad.

## 61. `H49`: unidades de `ℤ[√3]`, descenso de Pell-3, Markov–Vieta y cono de la identidad

H48 dejó cerrada la simetría generacional `M_Spec^{±n}`. H49 vuelve a la estructura multiplicativa
del anillo `ℤ[√3]` y completa la teoría de sus unidades: álgebra de pares, descenso que clasifica
todas las soluciones positivas de `x² − 3y² = 1`, invariantes de Markov y Vieta, coprimalidad de
las coordenadas, divisibilidad fuerte en rango finito y el cono de la identidad como eslabón base
de la torre.

**Álgebra de pares.** El producto y la norma

```
(a,b)·(c,d) = (ac + 3bd, ad + bc),        N(a,b) = a² − 3b²
```

son conmutativos, asociativos, con `(1,0)` neutro y `(0,0)` absorbente, y la norma es
multiplicativa: `N(p·q) = N(p)·N(q)`. La unidad `μ = (2,1)` tiene `N(μ) = 1` e inversa
`μ⁻¹ = (2,−1)`, con `μ·μ⁻¹ = μ⁻¹·μ = (1,0)`. La ley de adición de H41 se relee como
`parMu m · parMu n = parMu (m+n)`, de donde `potPar μ n = parMu n` y la norma de `parMu` es
multiplicativa en el índice.

**Descenso y clasificación.** El descenso

```
(x, y) ↦ (2x − 3y, 2y − x) = (x, y)·μ⁻¹
```

conserva `x² − 3y² = 1`. Si `x > 0`, `y ≥ 1`, entonces `2x − 3y > 0`, `2y − x ≥ 0` y
`2x − 3y < x`; el paso estricto usa `(3y − x)(3y + x) = 6y² − 1 > 0`. Por inducción fuerte en
`x.toNat`, toda solución con `x > 0`, `y ≥ 0` es `parMu n` para un único `n`: el caso `y = 0`
fuerza `x = 1` y el caso `y ≥ 1` reconstruye `(x,y) = (2x−3y, 2y−x)·μ`. El teorema
`clasificacion_pell3` no extrapola a `y < 0`; esas unidades se obtienen por el automorfismo de
signo y no se declaran aquí.

**Markov y Vieta.** Las parejas consecutivas satisfacen

```
a_n² + a_{n+1}² − 4 a_n a_{n+1} = −3,     b_n² + b_{n+1}² − 4 b_n b_{n+1} = 1,
```

y las relaciones de Vieta

```
a_n + a_{n+2} = 4a_{n+1},   a_n a_{n+2} = a_{n+1}² + 3,
b_n + b_{n+2} = 4b_{n+1},   b_n b_{n+2} = b_{n+1}² − 1.
```

El coeficiente `4` es la traza del paso de Pell-3 y `−3` / `1` son las constantes de Markov
correspondientes a las dos coordenadas; no son la ecuación `x²+y²−4xy+1=0`, que no se cumple.

**Coprimalidad y divisibilidad.** Cualquier divisor común de `a_n` y `b_n` divide a
`a_n² − 3b_n² = 1`, luego `gcd(a_n, b_n) = 1` para todo `n`. La divisibilidad fuerte
`gcd(b_m, b_n) = b_{gcd(m,n)}` se certifica por `decide` sobre `0 ≤ m, n < 13` (169 pares) y se
expone como `gcd_escalas_pell3_rango`; **no** se afirma fuera de ese rango ni se usa como lema
general.

**Cono de la identidad.** Sobre el complejo trivial (`d₁ = d₂ = 0`) y la aplicación identidad,
`conoD1 p = p.2`, `conoD2 p = (p.2, 0)` y `conoD3 x = (x, 0)`. Las cuatro condiciones de
`ConoAciclico` se prueban explícitamente y, por la equivalencia de H42, el cono de la identidad es
un cuasi-isomorfismo: `torre_conos_estable` empaqueta ambas propiedades y fija el eslabón base de
la torre de conos.

**Certificado en Lean.** `UnidadesPell3TorreConosMarkovH49.lean` (482 líneas, 17 160 bytes,
namespace `UnidadesPell3TorreConosMarkovH49`) prueba 43 teoremas: 7 sin axioma alguno, 10 con
`[propext]`, 3 con `[propext, Quot.sound]` y 23 con `[propext, Classical.choice, Quot.sound]`;
0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`, 0 warnings. `cierre_h49` reúne las
afirmaciones del hito en un solo enunciado.

**Verificador y manifiesto.** `--unidades-pell3-torre-conos-markov` recalcula el bloque con
`_unidades_pell3_torre_conos_markov_layout` (sin importar `homologia_z12`) por enteros exactos:

```
{"algebra": {"tope": 20, "productos": 462, "normas": 444, "comprobaciones": 906},
 "descenso": {"tope_x": 130, "soluciones": 5, "comprobaciones": 42},
 "markov": {"tope": 30, "comprobaciones": 62},
 "vieta": {"tope": 30, "comprobaciones": 124},
 "coprimalidad": {"tope": 40, "comprobaciones": 41},
 "divisibilidad": {"rango": 13, "comprobaciones": 169},
 "cono_identidad": {"valores": 9, "comprobaciones": 189, "aciclico": true}}
```

`LAYOUT_H49_Z12.json` (13 364 bytes, sha256 `d2d80483…5f496f57`) almacena el payload re-sellado
sobre los mismos 77 polígonos y 1 001 vértices. `PUBLICACION_H49.json`
(`esquema = "publicacion-h49-v1"`) sustituye a `PUBLICACION_H48.json` como manifiesto vivo y sella
con `sha256` el hito, los conteos, el conjunto de axiomas
`[propext, Classical.choice, Quot.sound]`, el payload H49 completo y los hashes de los 12 archivos
que lo sostienen. `--emitir-publicacion` lo regenera de forma determinista y
`--auditar-publicacion` lo verifica de punta a punta.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H49_Z12.json --unidades-pell3-torre-conos-markov
python3 -B scripts/verificar_geometria_b2b.py --auditar-publicacion
python3 -B scripts/homologia_z12.py --self-test
```

**Cierre del ciclo H49.** `lake build` RC 0 (110 jobs) y 0 warnings; `indice_progresivo.py --verificar`
RC 0 con **54 módulos y 841 teoremas** con axiomas; `estado.py --verificar` RC 0 con 89 artefactos
frescos; `kernel_separacion_exacta.py --self-test` RC 0; `homologia_z12.py --self-test` RC 0. Sin
el flag la salida sigue siendo byte a byte la de `36b1eda` (`bad=0`, 91 comparaciones: 23 layouts
por defecto y 34 flags históricos sobre `LAYOUT_H12_77_Z12.json` y `LAYOUT_H48_Z12.json`); mutar un byte
sin re-sellar o un número con re-sello da RC 1.

**Lo que no se afirma.** El álgebra de pares es aritmética exacta sobre `ℤ`, no análisis real ni
dinámica física. La clasificación cubre `x > 0`, `y ≥ 0`; no se enumeran las unidades con `y < 0`.
La divisibilidad fuerte se limita al rango certificado `0 ≤ m, n < 13` y no se extrapola. El cono
de la identidad se prueba sobre el complejo trivial explícito, no en una categoría derivada
general. El manifiesto sella bytes y conteos, no semántica externa; nada decide fabricabilidad,
física ni periodicidad.

## 62. `H50`: cierre del ciclo H41–H50 — Pell-3 negativa, clasificación firmada, divisibilidad universal y cono general

H49 dejó tres límites explícitos: la obstrucción `x² − 3y² = −1` sólo estaba nombrada, la
clasificación de unidades cubría el cuadrante `x > 0`, `y ≥ 0`, y tanto la divisibilidad fuerte
como la aciclicidad del cono se certificaban en rangos o casos concretos. H50 levanta los tres
límites y cierra el ciclo H41–H50.

**Pell-3 negativa imposible.** Si `x² − 3y² = −1`, entonces `x² ≡ 2 (mod 3)`. Pero para todo
entero `x` se tiene `x² ≡ 0` o `x² ≡ 1 (mod 3)`: los cuadrados módulo `3` son `{0,1}`. El teorema
`no_solucion_pell3_negativa` formaliza la obstrucción con `Int.mul_emod`, la no negatividad y cota
del resto, y `omega`; no hay ninguna solución entera, ni positiva ni negativa.

**Clasificación total en cuatro ramas.** El valor absoluto de una solución de `x² − 3y² = 1`
reduce al caso positivo de H49: `(x.natAbs, y.natAbs) = parMu n`. Los signos de las dos
coordenadas son independientes, de modo que todas las soluciones son exactamente

```
(x, y) ∈ { (a_n, b_n), (−a_n, −b_n), (a_n, −b_n), (−a_n, b_n) : n ∈ ℕ }.
```

`clasificacion_unidades_pell3` usa el mismo índice `n` para ambas coordenadas; no mezcla
generaciones distintas ni añade unidades espurias.

**Simetría firmada.** Las cuatro matrices `±M_Spec^{±n}` son las cuatro combinaciones
`combinacionJ (±a_n) (±b_n)`, y `firmas_matriciales` prueba que conservan la forma bicuadrática

```
Q_H² − 3 Q_K² = 4 N
```

para todo `n` y todo vector de `ℤ[ζ₁₂]`. La rama positiva y la deflación se unifican así en una
sola identidad: la norma ciclotómica no distingue el signo del paso ni el de la potencia.

**Divisibilidad fuerte universal.** La ley de adición `bN (m+n) = aN m · bN n + bN m · aN n`
prueba `b_n | b_{q n}`. El paso euclídeo

```
gcd(b_{q n + r}, b_n) = gcd(b_r, b_n)
```

usa `gcd(a_{q n}, b_n) = 1`, que se deduce de `gcd(a_N, b_N) = 1` y de la coprimalidad de
`a_{q n}` con `b_n`. Por recursión de Euclides, `gcd_bN` da

```
gcd(b_m, b_n) = b_{gcd(m,n)}      para todos m, n ∈ ℕ,
```

y `divisibilidad_fuerte_universal_b_pell3` empaqueta la igualdad con `b_m | b_n` cuando `m | n`.
Ya no queda ninguna cota `m, n < 13`.

**Cono contractil general.** Para un isomorfismo de cadena `(f, g)` entre complejos de tres
términos, `IsomorfismoCadena3` reúne las conmutaciones con `∂₁` y `∂₂`, y las fórmulas

```
s₀ d = (0, g₀ d),      s₁ (d, c) = (0, g₁ d),      s₂ (d, c) = g₂ d
```

son una contracción explícita de `Cone(f)`: `∂₁ s₀ = id`, `∂₂ s₁ + s₀ ∂₁ = id`,
`∂₃ s₂ + s₁ ∂₂ = id` y `s₂ ∂₃ = id`. `contratacion_aciclico` y `cono_iso_aciclico` concluyen que
el cono es acíclico para **todo** isomorfismo de cadena, no sólo para la identidad.

**Certificado en Lean.** `CierreCicloUnidadesPell3DivisibilidadConoH50.lean` (471 líneas,
18 279 bytes, namespace `CierreCicloUnidadesPell3DivisibilidadConoH50`) prueba 27 teoremas: 1 sin
axioma, 3 con `[propext]`, 7 con `[propext, Quot.sound]` y 16 con
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings. `cierre_ciclo_h41_h50` reúne las cinco piezas y los invariantes de H49.

**Verificador y manifiesto.** `--cierre-ciclo-h41-h50` recalcula el bloque con
`_cierre_ciclo_h41_h50_layout` (sin importar `homologia_z12`) por enteros exactos:

```
{"obstruccion": {"tope": 30, "residuos": [0,1], "comprobaciones": 3722},
 "clasificacion": {"tope": 200, "soluciones": 18, "generaciones": 5,
                   "ramas": 4, "comprobaciones": 24},
 "firmas": {"tope": 10, "vectores": 81, "comprobaciones": 7128},
 "divisibilidad": {"rango": 31, "comprobaciones": 961},
 "cono": {"complejos": 5, "comprobaciones": 540, "contractil": true}}
```

En total son `12 375` comprobaciones B2B. `LAYOUT_H50_Z12.json` (13 117 bytes, sha256
`27f2549c…32f80558`) almacena el payload re-sellado sobre los mismos 77 polígonos y 1 001
vértices. `PUBLICACION_H50.json` (`esquema = "publicacion-h50-v1"`) sustituye a
`PUBLICACION_H49.json` como manifiesto vivo y sella con `sha256` el hito, los conteos, el conjunto
de axiomas `[propext, Classical.choice, Quot.sound]`, el payload H50 completo y los hashes de los
12 archivos que lo sostienen.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H50_Z12.json --cierre-ciclo-h41-h50
python3 -B scripts/verificar_geometria_b2b.py --auditar-publicacion
python3 -B scripts/homologia_z12.py --self-test
```

**Ciclo H41–H50 cerrado.** La tabla resume los diez hitos y su aportación:

| hito | aportación | certificado |
|---|---|---|
| H41 | acción dihedral `D12`, conector exacto del cono y adición de Pell-3 | `DiedralD12ConectorConoAdicionSpectreH41.lean` |
| H42 | centralizador diedral, exactitud completa del cono y D'Ocagne | `CentralizadorSpectreSucesionConoPellH42.lean` |
| H43 | Cayley–Hamilton del Spectre, naturalidad del cono y Pell-3 | `CayleyHamiltonSpectreNaturalidadConoPellH43.lean` |
| H44 | deflación entera, escalado cuadrático, homotopía de conos y Bézout | `DeflacionSpectreHomotopiaConoBezoutPellH44.lean` |
| H45 | reducción lineal, invariancia de norma, lema de los cinco y Cassini | `InvarianciaNormaSpectreCincoConoCassiniPellH45.lean` |
| H46 | ecuación cuadrática universal, polarización y rotación de Puppe | `EcuacionCuadraticaUniversalPuppePellH46.lean` |
| H47 | generador hiperbólico `J = M_Spec − 2I` y potencias bilaterales | `GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.lean` |
| H48 | simetría generacional `M_Spec^{±n}`, escisión y congruencias | `SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.lean` |
| H49 | unidades de `ℤ[√3]`, descenso, Markov–Vieta y cono de la identidad | `UnidadesPell3TorreConosMarkovH49.lean` |
| H50 | Pell-3 negativa, clasificación firmada, divisibilidad universal y cono general | `CierreCicloUnidadesPell3DivisibilidadConoH50.lean` |

**Cierre del ciclo H50.** `lake build` RC 0 (112 jobs) y 0 warnings; `indice_progresivo.py
--verificar` RC 0 con **55 módulos y 868 teoremas** con axiomas; `estado.py --verificar` RC 0 con
90 artefactos frescos; `kernel_separacion_exacta.py --self-test` RC 0; `homologia_z12.py
--self-test` RC 0. Sin el flag la salida sigue siendo byte a byte la de `301e46a` (`bad=0`), y
mutar un byte sin re-sellar o un número con re-sello da RC 1.

**Lo que no se afirma.** La aritmética es exacta sobre `ℤ`, no análisis real ni dinámica física.
La clasificación enumera unidades de Pell-3, no unidades de otros órdenes cuadráticos. La
divisibilidad fuerte se prueba sobre la sucesión `b_n` de Pell-3, no para sucesiones arbitrarias.
La contracción del cono es explícita para complejos escalares de tres términos sobre `ℤ`; no se
invoca una categoría derivada general. El manifiesto sella bytes y conteos, no semántica externa;
nada decide fabricabilidad, física ni periodicidad.

## 63. `H51`: apertura del ciclo H51–H60 — aproximación diofántica óptima de `√3`, complejo equivariante en `ℤ[ζ₁₂]` y homotopía

H50 cerró el ciclo H41–H50. H51 abre el ciclo H51–H60 con tres piezas independientes y exactas:
la optimalidad diofántica de los convergentes de Pell-3, un complejo de cadenas `D12`-equivariante
sobre `ℤ[ζ₁₂]` y la invariancia homotópica de la homología elevada a cuasi-isomorfismos.

**Convergentes como base unimodular.** Con `a_n + b_n√3 = (2+√3)^n`, dos convergentes
consecutivos cumplen

```
a_n b_{n+1} − a_{n+1} b_n = 1,        a_n b_{n+2} − a_{n+2} b_n = 4.
```

`determinante_convergentes_pell3` y `salto_dos_pasos_pell3` los prueban con la ley de adición de
Pell-3 y la invariancia de la norma; la constante `4` es la norma de `(2+√3)² = 7+4√3`. Como el
determinante es `1`, `descomposicion_bezout_convergentes` da coeficientes enteros explícitos para
escribir **cualquier** par `(p,q)` en la base `{(a_n,b_n), (a_{n+1},b_{n+1})}`.

**Irracionalidad y optimalidad.** `tres_dvd_cuadrado` prueba por residuos módulo `3` que
`3 | a² ⇒ 3 | a`. El descenso infinito `a² = 3b² ⇒ 3 | a, 3 | b` y la hipótesis de inducción
fuerte dan `irracionalidad_nat : a² = 3b² ⇒ a = b = 0`, y `irracionalidad_cuadratica_tres` lo
traslada a `ℤ`. Por ser la forma norma entera, todo residuo no nulo satisface
`|p² − 3q²| ≥ 1` (`minimalidad_residuo_pell3`). `optimalidad_convergentes_pell3` empaqueta la
cota y su igualdad: cada convergente alcanza `|a_n² − 3b_n²| = 1`, el mínimo posible. No hay
`√3` flotante en ninguna parte.

**Complejo equivariante.** `algebraJ := combinacionJ 0 1` es el generador hiperbólico
`J = M_Spec − 2I` de H47 (`algebraJ_es_generador`). Sobre `Z12 = ℤ⁴` actúa por `actJ`, y el
complejo de tres términos

```
ℤ⁴ --dif2--> ℤ⁴ ⊕ ℤ⁴ --dif1--> ℤ⁴
dif2 v = (v, −v),        dif1 (p, q) = p + q
```

tiene diferenciales no nulas (`dif1_no_nulo`, `dif2_no_nulo`) y `dif1 ∘ dif2 = 0`
(`dif1_dif2`). La acción es aditiva y compatible con el escalado (`actM4_add`, `actM4_escala`), de
modo que `dif1` y `dif2` son equivariantes capa a capa (`dif1_equivariante`, `dif2_equivariante`).
Además `J` centraliza las `24` matrices de `D12` (`conmutatividad_algebra_J_D12`), así que el
complejo es `D12`-equivariante y no sólo `ℤ[J]`-equivariante; `equivariancia_cono_matricial_spectre`
reúne los cinco hechos en un certificado único.

**Homotopía y cuasi-isomorfismos.** `homotopia_simetria` invierte una homotopía (`h ↦ −h`) y
`homotopia_cuasi_adelante` transporta la propiedad de ser cuasi-isomorfismo a lo largo de una
homotopía: en grado `0` ajusta la frontera con `∂₁h₀`, en grado `1` con `∂₂h₁` sobre ciclos, y en
grado `2` la diferencia ya es nula. `equivalencia_homotopica_casi_isomorfismo` concluye que dos
aplicaciones de cadena homotópicas son cuasi-isomorfas a la vez: la homología no distingue
representantes homotópicos.

**Certificado en Lean.** `AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.lean` (421 líneas,
16 216 bytes, namespace `AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51`) registra 24
declaraciones: 1 sin axioma, 2 con `[propext]`, 6 con `[propext, Quot.sound]` y 15 con
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings. `cierre_h51` reúne las tres piezas.

**Verificador y manifiesto.** `--aproximacion-diofantica-equivariancia-homotopia` recalcula el
bloque con `_aproximacion_diofantica_equivariancia_homotopia_layout` (sin importar
`homologia_z12`) por enteros exactos:

```
{"convergentes": {"det_tope": 30, "det_comprobaciones": 31,
                  "salto_tope": 28, "salto_comprobaciones": 29},
 "bezout": {"tope": 9, "rango": 4, "comprobaciones": 810},
 "irracionalidad": {"tope": 30, "residuos": [0,1], "comprobaciones": 3722},
 "optimalidad": {"tope": 30, "comprobaciones": 31},
 "equivariancia": {"vectores": 81, "d12": 24, "comprobaciones": 269},
 "homotopia": {"cadenas": 1645, "comprobaciones": 218970}}
```

En total son `223 862` comprobaciones B2B. `LAYOUT_H51_Z12.json` (13 360 bytes, sha256
`e6a3831e…49775c52`) almacena el payload re-sellado sobre los mismos 77 polígonos y 1 001
vértices. `PUBLICACION_H51.json` (`esquema = "publicacion-h51-v1"`) sustituye a
`PUBLICACION_H50.json` como manifiesto vivo y sella con `sha256` el hito, los conteos, el conjunto
de axiomas `[propext, Classical.choice, Quot.sound]`, el payload H51 completo y los hashes de los
12 archivos que lo sostienen.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H51_Z12.json --aproximacion-diofantica-equivariancia-homotopia
python3 -B scripts/verificar_geometria_b2b.py --auditar-publicacion
python3 -B scripts/homologia_z12.py --self-test
```

**Apertura del ciclo H51–H60.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar`
RC 0 con **56 módulos y 892 teoremas** con axiomas; `estado.py --verificar` RC 0 con 91 artefactos
frescos; `kernel_separacion_exacta.py --self-test` RC 0; `homologia_z12.py --self-test` RC 0. Sin
el flag la salida sigue siendo byte a byte la de `2977309` (`bad=0`), y mutar un byte sin re-sellar
o un número con re-sello da RC 1.

**Lo que no se afirma.** La optimalidad es la de la forma norma entera `|p²−3q²|`, no una cota
arquimediana de `|p/q − √3|` ni un teorema de aproximación uniforme. El complejo es un modelo
finito de tres términos sobre `ℤ[ζ₁₂]`; no se invoca una categoría derivada general ni un espectro
estable. La homotopía se formula para complejos escalares de tres términos sobre `ℤ`. El manifiesto
sella bytes y conteos, no semántica externa; nada decide fabricabilidad, física ni periodicidad.

## 64. `H52`: cotización racional exacta de `√3`, rigidez del centralizador y cono matricial

H51 abrió el ciclo H51–H60 con la optimalidad entera de los convergentes de Pell-3. H52 añade
cuatro piezas encadenadas, todas exactas y sin Mathlib: la **cotización racional** de `√3`, la
**rigidez del centralizador** de `D12` en rango 4, el **cono de aplicación matricial** y la
**naturalidad de la sucesión exacta corta**.

**Cotización racional exacta.** Con `a_n + b_n √3 = (2+√3)^n`, los dos extremos

```
lo_n = a_n/b_n − 1/(b_n (a_n+b_n))        hi_n = a_n/b_n − 1/(b_n (a_n+2b_n))
```

encierran `√3`. La prueba no usa `√3` flotante: el hueco es una identidad entera. Para
`c = a+b`, `3(bc)² − (ac−1)² = 2b²`; para `c = a+2b`, `(ac−1)² − 3(bc)² = b²`. De ahí
`lo_n² < 3 < hi_n²` y el ancho `1/((a+b)(a+2b)) < 1/b_n²`. El módulo Lean prueba las tres
desigualdades para todo `n`; la caja `[−30,30]²` confirma en paralelo que `p² = 3q²` sólo tiene
la solución trivial.

**Rigidez del centralizador.** Toda matriz `4×4` que conmuta con los dos generadores `rotM` y
`conjM` de `D12` es `u I + v J` con `J = M_Spec − 2 I`, y la representación es única. La prueba
extrae las 16 entradas y resuelve el sistema lineal con `omega`: no invoca dimensiones ni espacios
vectoriales. Con `(u I + v J)² = (u²+3v²) I + 2uv J` y `det = (u²−3v²)²`, el único nilpotente es
`0`; por tanto **toda diferencial equivariante de rango 4 con `d² = 0` es nula**. Es el teorema
`obstruccion_diferencial`, y es lo que el auditor Python confirma con eliminación gaussiana exacta
sobre `Q`: el centralizador tiene dimensión `2`.

**Cono matricial.** Para `F = u I + v J` se definen `d₁ = [0 F]`, `d₂ = [[0 F],[0 0]]` y
`d₃ = [[F],[0]]` sobre `Z^4 → Z^4⊕Z^4 → Z^4⊕Z^4 → Z^4`. Se prueba `d₁d₂ = 0`, `d₂d₃ = 0`, la
equivariancia bajo toda `g` que conmute con `F` —las 24 simetrías de `D12` y las unidades
`±M_Spec^{±n}`—, y la aciclicidad con inversa entera explícita: si `G F = I = F G`, los cuatro
grupos de homología se anulan (`d₁` sobre, `ker d₁ = im d₂`, `ker d₂ = im d₃`, `d₃` inyectiva). El
caso concreto `F = M_Spec`, `G = 2I − J` queda cerrado como `cono_espectre_aciclico`.

**Naturalidad de la sucesión exacta corta.** Para `0 → D → Cone(F) → C[1] → 0`, la inclusión
`i(y) = (y,0)`, la proyección `p(y,x) = x` y la sección `s(x) = (0,x)` son mapas de cadenas, la
sucesión es exacta y escindida, y todo cuadrado conmutativo `u F = F' v` induce un mapa de conos
que conmuta con `i`, con `p` y con las tres diferenciales.

**Certificado en Lean.** `CotizacionPell3ConoMatricialH52.lean` (556 líneas, 22 967 bytes,
namespace `CotizacionPell3ConoMatricialH52`) registra 36 teoremas, 0 `sorry` y 0 `native_decide`.
`#print axioms` de los 36 devuelve un subconjunto de `[propext, Classical.choice, Quot.sound]`;
`cierre_h52` reúne las cuatro piezas en un solo nombre. `lake build` compila el árbol en 116 jobs
sin warnings.

**Auditor independiente y manifiesto.** `scripts/cotizacion_pell3_cono_matricial_h52.py` (795
líneas, sólo `argparse`, `hashlib`, `json`, `os`, `subprocess`, `sys`, `tempfile`, `Fraction`)
recalcula todo desde cero sin importar `homologia_z12` ni el módulo Lean:

```
COTIZACION-PELL3-CONO-MATRICIAL-H52: convergentes=(30,241) salto=(28) irracionalidad=(30,3722)
  centralizador: dim=2 nilpotentes_no_nulos=0 comprobaciones=1237
  cono: grados=[0,1,2,3] acciones=36 conos=49 aciclicos=48
  naturalidad: tope=2 comprobaciones=109350
  total comprobaciones=409873 sha256=d9e28d06…
```

`--self-test` exige que el fuente intacto pase y que tres mutaciones —`MU` en la rigidez, la
recurrencia de Pell-3 y el bloque `d₂` del cono— devuelvan RC distinto de 0 con un mensaje `h52:`.
El verificador B2B incorpora el mismo cálculo de forma independiente
(`_cotizacion_pell3_cono_matricial_layout`) y coincide bloque a bloque: 3 963 de cotización,
1 237 de centralizador, 295 323 de cono y 109 350 de naturalidad, es decir **409 873**
comprobaciones. `LAYOUT_H52_Z12.json` (14 182 bytes, sha256 `41a9e788…`) guarda el payload
re-sellado sobre los mismos 77 polígonos y 1 001 vértices, y `PUBLICACION_H52.json`
(`esquema = "publicacion-h52-v1"`) sustituye a `PUBLICACION_H51.json` como manifiesto vivo y sella
hito, conteos, axiomas, payload H52 y los hashes de los 12 archivos que lo sostienen, incluido el
auditor nuevo.

```bash
python3 -B scripts/cotizacion_pell3_cono_matricial_h52.py --self-test
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H52_Z12.json --cotizacion-pell3-cono-matricial
python3 -B scripts/verificar_geometria_b2b.py --auditar-publicacion
```

**Lo que no se afirma.** (1) La rigidez se formaliza entrada a entrada sobre `M₄(ℤ)`; la lectura
«dimensión 2 sobre `Q`» es la que audita la eliminación gaussiana en Python, no una noción de
dimensión formalizada en Lean. (2) La aciclicidad del cono se prueba para `F` con **inversa
entera** explícita; `det F ≠ 0` sobre `Q` sólo se decide en el auditor. (3) La naturalidad se
prueba para complejos triviales (diferencial nula), que es el modelo que usa el certificado; no se
invoca una categoría derivada general. (4) La cotización prueba las cotas y el ancho; el
anidamiento de los intervalos se comprueba en Python. (5) H52 no añade geometría: el layout es el
mismo parche de referencia de 77 fichas, sin colisión, y el manifiesto sella bytes y conteos, no
semántica externa.

## 65. `H53`: endomorfismos `D12` en rango 8, variedad nilpotente, Pell-3 y conos homotópicos

H52 cerró la obstrucción de rango 4: toda diferencial equivariante con `d² = 0` es nula. H53
sube un escalón y mide exactamente lo que cambia en rango 8. Añade cuatro piezas encadenadas,
todas exactas y sin Mathlib.

**Endomorfismos `D12` en rango 8.** Una matriz por bloques `T = [[A, B], [C, E]]` conmuta con
`diag(g, g)` —los dos generadores `rotM` y `conjM`— si y sólo si cada bloque conmuta con `g`. La
rigidez de H52 se aplica bloque a bloque: `A, B, C, E ∈ ℤ[J]` con coeficientes únicos. El anillo
de bloques es conmutativo, así que `T` satisface **Cayley–Hamilton por bloques**:

```
T² − (A + E) T + (A E − B C) I₈ = 0
```

La prueba reescribe cada producto con `combinacionJ_mul`; no hay `ring` ni espacios vectoriales.

**La variedad de diferenciales nilpotentes.** En rango 4 la obstrucción era total. En rango 8 la
familia

```
D(u, v) = [[u v J, u² I], [−3 v² I, −u v J]]
```

cumple `D(u, v)² = 0` para todo `(u, v) ∈ ℤ²` y es **no nula fuera del origen**. El único
ingrediente es `J² = 3I`. Además `D(u, v)` conmuta con `diag(g, g)` para toda `g` que centralice
`J`: las `24` simetrías de `D12`, las potencias `M_Spec^{±n}` y las de su inversa. Es la respuesta
exacta a «¿dónde empieza a haber complejos equivariantes no triviales?»: en rango 8.

**Crecimiento y separación de Pell-3.** Los denominadores crecen al menos por factor `3`:
`3 b_{n+1} < b_{n+2}` para todo `n`, y `b_{n+2} < 4 b_{n+1}` desde `n ≥ 1`. En `n = 0` la cota
superior falla por **igualdad** (`b₂ = 4 = 4 b₁`), y el módulo lo dice en el nombre del teorema
(`crecimiento_exponencial_pell3_superior` exige `1 ≤ n`). Para `1 ≤ q < b_{n+1}`, el determinante
`p b_n − q a_n` es no nulo y vale al menos `1` en valor absoluto **salvo cuando `q` es múltiplo de
`b_n`**: ahí el par `(k a_n, k b_n)` anula el determinante y `2 b_n < b_{n+1}` demuestra que la
excepción es real, no un tecnicismo. La identidad exacta

```
p² − 3 q² = (p a_n − 3 q b_n)² − 3 (p b_n − q a_n)²
```

muestra que ningún par con `1 ≤ q` anula el residuo (`p² = 3q² ⇒ p = q = 0`), de modo que el
residuo unitario de los convergentes no se puede mejorar.

**Conos de aplicaciones homotópicas.** Si `h : f ~ g`, el operador triangular
`Ψ_h(y, x) = (y + h₀ x, x)` (y su análogo `h₁` en grado 2) es un morfismo de conos
`Cone(f) → Cone(g)`; `Ψ_{−h}` es su inverso bilateral exacto y ambos fijan la inclusión `i(y) = (y, 0)`
y la proyección `p(y, x) = x`.

**Certificado en Lean.** `EndomorfismosD12Rango8AproximacionConoHomotopicoH53.lean` (546 líneas,
23 180 bytes, namespace `EndomorfismosD12Rango8AproximacionConoHomotopicoH53`) registra 30
teoremas, 0 `sorry` y 0 `native_decide`. `#print axioms` devuelve un subconjunto de
`[propext, Classical.choice, Quot.sound]`; `cierre_h53` reúne las cuatro piezas en un solo nombre.
`lake build` compila el árbol en **118 jobs** sin warnings.

**Auditor independiente y manifiesto.** `homologia_z12.py` incorpora
`endomorfismos_d12_rango8_aproximacion_cono_homotopico()`, que recalcula todo con `int` puro:
centralizador de dimensión `2` por bloque (`8` en total) por eliminación exacta, Cayley–Hamilton
en `9 × 9 × 5 × 5` bloques, la caja nilpotente `[−3, 3]²`, el crecimiento hasta `n = 30`, la
separación con `1 ≤ q < b_{n+1}`, `|p| ≤ 12`, y `2 000` testigos de conos. El verificador B2B
repite el cálculo de forma independiente y coincide byte a byte: **370 262 comprobaciones**.
`LAYOUT_H53_Z12.json` (13 266 bytes, sha256 `7c88d651…`) re-sella el mismo parche de 77 fichas y
1 001 vértices, y `PUBLICACION_H53.json` (`esquema = "publicacion-h53-v1"`) sustituye a
`PUBLICACION_H52.json` como manifiesto vivo con 58 módulos, 958 teoremas y 94 artefactos.

```bash
python3 -B scripts/homologia_z12.py --self-test
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H53_Z12.json --endomorfismos-d12-rango8-cono-homotopico
python3 -B scripts/verificar_geometria_b2b.py --auditar-publicacion
```

**Lo que no se afirma.** (1) La separación del determinante se formaliza **excluyendo todos los
múltiplos** de `b_n`, no sólo el convergente: el enunciado literal «`(p,q) ≠ (a_n,b_n)`» es falso
para `(2a_n, 2b_n)`, y el auditor verifica que ese par anula el determinante. (2) La cota superior
de crecimiento es estricta sólo desde `n ≥ 1`; en `n = 0` vale la igualdad. (3) La dimensión `8`
es `4 × 2` sobre `Q` medida en Python; en Lean la rigidez es entrada a entrada. (4) Cayley–Hamilton
se prueba para bloques en `ℤ[J]`, que es el caso que usa la clasificación. (5) El isomorfismo de
conos es el modelo escalar de tres términos con diferenciales nulas en grado 0; no se invoca una
categoría derivada general. (6) H53 no añade geometría: el layout es el mismo parche de referencia,
sin colisión, y el manifiesto sella bytes y conteos, no semántica externa.

## 66. `H54`: ocho grados de libertad, ecuación del cono nilpotente, ventana bilateral de `√3` y cono equivariante de rango 8

**De la rigidez al álgebra.** H53 demostró que el centralizador de `diag(g, g)` en `M₈(ℤ)` tiene
dimensión `8` y que cada bloque vive en `ℤ[J]`, con `J = M_Spec − 2I` y `J² = 3I`. H54 cierra el
paso siguiente: ese centralizador **es** `M₂(ℤ[J])`, un álgebra no conmutativa de rango `8` sobre
`ℤ`, y sus ocho coordenadas `(a, b, c, d, e, f, g, h)` son inyectivas. La matriz de coeficientes
`64 × 8` tiene rango `8`, de modo que no hay relaciones ocultas entre los bloques.

**La ecuación del cono.** Para `T = [[A, B], [C, E]]` con entradas en `ℤ[J]`, la nilpotencia
`T² = 0` se escribe como cuatro ecuaciones enteras:

```
g = −a,   h = −b,   a² + 3b² + ce + 3df = 0,   2ab + cf + de = 0
```

equivalentes a `tr_J(T) = A + E = 0` y `det_J(T) = AE − BC = 0`. En Lean se prueba la cadena
completa `T² = 0 ⇔ tr_J(T) = 0 ∧ det_J(T) = 0 ⇔` las cuatro ecuaciones, sin casos omitidos, y en
Python se contrasta sobre las `6 561` coordenadas de la caja `[−1, 1]⁸`. La familia
`D(u, v) = [[uv, u²], [−3v², −uv]]` es nilpotente para todo par entero y cubre una rama
bidimensional de la ecuación; no se afirma que agote todas las soluciones racionales.

**Determinante relativo y su norma.** `det_J` es multiplicativo. El determinante entero `8 × 8`
verifica

```
det_{ℤ⁸}(T) = (u² − 3v²)²,   donde  det_J(T) = u + vJ.
```

El cuadrado no es un descuido: `M₄` es la representación regular de `ℤ[ζ₁₂]`, de rango `4`, y la
norma de `u + v√3` desde `ℚ(ζ₁₂)` es `(u² − 3v²)²`; el determinante `8 × 8` es esa norma, no la
norma cuadrática de `ℤ[√3]`. El auditor lo comprueba con `100` pares pseudoaleatorios deterministas
y el determinante `8 × 8` por Bareiss, además de la multiplicatividad `det(T₁T₂) = det(T₁)det(T₂)`.

**Ventana bilateral de `√3`.** Para los convergentes `a_n + b_n√3 = (2 + √3)ⁿ` se prueba
`a_n² − 3b_n² = 1`, el encierro `3b_n² < a_n²`, la monotonía de las dos cotas
`a_{n+1}/b_{n+1} < a_n/b_n` y `3b_n/a_n < 3b_{n+1}/a_{n+1}`, y la contracción
`12 a_n b_n < a_{n+1}b_{n+1}` para `n ≥ 1`. La ventana no se abre: se estrecha.

**Cono equivariante de rango 8.** Con `A = D(u, v)` nilpotente, el complejo `C = D` con
`d₁ = A`, `d₂ = 0` y las aplicaciones `F = (A, A, 0)`, `G = 0`, `h₀ = I` dan un morfismo de conos
`Ψ_h(y, x) = (y + x, x)` con inverso bilateral `Ψ_{−h}(y, x) = (y − x, x)`. `Ψ_h` fija la inclusión
`i(y) = (y, 0)`, respeta la proyección `p(y, x) = x` y conmuta con `diag(g, g)` para las `24`
simetrías de `D12`. El auditor recorre `12 000` testigos y `84 000` comprobaciones.

**Certificado en Lean.** `ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.lean` (791 líneas,
31 266 bytes, namespace `ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54`) registra 43
teoremas, 0 `sorry` y 0 `native_decide`. `#print axioms` devuelve un subconjunto de
`[propext, Classical.choice, Quot.sound]`; `cierre_h54` reúne las cinco piezas en un solo nombre.
`lake build` compila el árbol en **120 jobs** sin warnings.

**Auditor independiente y manifiesto.** `homologia_z12.py` incorpora
`cono_nilpotente_rango8_ventana_sqrt3_equivariancia_cono()`, que recalcula todo con `int` puro:
rango `8` por eliminación exacta, determinante `8 × 8` por Bareiss, la ecuación del cono en
`[−1, 1]⁸`, la ventana de Pell-3 hasta `n = 12` y los conos de rango 8. El verificador B2B repite
el cálculo de forma independiente y coincide byte a byte: **97 539 comprobaciones**.
`LAYOUT_H54_Z12.json` (13 252 bytes, sha256 `14ee57bc…`) re-sella el mismo parche de 77 fichas y
1 001 vértices, y `PUBLICACION_H54.json` (`esquema = "publicacion-h54-v1"`) sustituye a
`PUBLICACION_H53.json` como manifiesto vivo con 59 módulos, 1 001 teoremas y 95 artefactos.

```bash
python3 -B scripts/homologia_z12.py --self-test
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H54_Z12.json --cono-nilpotente-rango8-ventana-sqrt3-equivariancia
python3 -B scripts/verificar_geometria_b2b.py --auditar-publicacion
```

**Lo que no se afirma.** (1) La identidad `det_{ℤ⁸}(T) = (u² − 3v²)²` se verifica numéricamente
sobre `100` muestras, no se formaliza en Lean: haría falta un determinante `8 × 8` explícito y su
teorema de multiplicatividad. (2) La ecuación del cono se contrasta en la caja `[−1, 1]⁸`, no en
todo `ℤ⁸`; la equivalencia algebraica sí es un teorema de Lean para cualesquiera ocho enteros.
(3) La ventana de `√3` se prueba en Lean para todo `n`, pero el auditor la recorre hasta `n = 12`.
(4) El isomorfismo de conos es el modelo escalar de tres términos con `d₂ = 0`; no se invoca una
categoría derivada general ni se clasifican todos los complejos de rango 8. (5) H54 no añade
geometría: el layout es el mismo parche de referencia, sin colisión, y el manifiesto sella bytes y
conteos, no semántica externa.

## 67. `H55`: escisión `T₂ ⊕ T₂`, complejo equivariante de cuatro términos y umbral de separación en la ventana de Pell-3

**Dónde vive el 8.** H54 mostró que el centralizador de `diag(g, g)` en `M₈(ℤ)` es `M₂(ℤ[J])`, con
`J² = 3I`. H55 explica *por qué* el rango es `8` y no `4` ni `16`: el bloque de la representación
regular de `ℤ[ζ₁₂]` es `T₂ = [[u, 3v], [v, u]]`, y el bloque `8 × 8` es exactamente dos copias de
ese bloque,

```
Q⁻¹ · J · Q = diag(B, B),        B = [[0, 3], [1, 0]],
```

con cambio de base explícito `t = (x₀ − x₂, −x₃, x₁ + 2x₃, x₂)` e inverso
`x = (t₀ + t₃, 2t₁ + t₂, t₃, −t₁)`, ambos con coeficientes enteros. La escisión es real, no
asintótica: Lean prueba `escision_intertwina`, las dos inversas laterales, que el cambio lleva el
cero al cero y que conserva la nilpotencia. El determinante se factoriza en consecuencia:

```
det₄(T₂) = u² − 3v²,     det₈(T x) = (det₄(T₂))² = (u² − 3v²)².
```

**Complejo de cuatro términos.** El diferencial `D = D₁ ⊕ D₂ ⊕ D₃` con `D₂ ≠ 0` ya no cabe en el
cono de tres términos de H54. Se define `Complejo4` con `D₁D₂ = D₂D₃ = 0`, y se prueba que la
familia nilpotente `D(u, v)` actúa sin anular el complejo: `familiaNilpotente_act_no_nula`. El
cono de cuatro términos conserva `d² = 0`, y el automorfismo `D₁₂` conmuta con todo el complejo
(`complejo4_equivariante`, `complejo4_equivariante_d12`). El auditor recorre `4` familias con
`400` testigos y `1 700` comprobaciones, todas exactas en `ℤ`.

**La separación tiene umbral.** Para `H + K√3 > 0` y los convergentes `a_n + b_n√3`, el signo de
`(H + K√3)(a_n − b_n√3)` se conserva **solo** desde `n ≥ −K + 1`; por debajo, la cola negativa de
la ventana puede cambiarlo. El enunciado «signo positivo para todo `n ≥ 0`» que circulaba en el
borrador es **falso**, y el módulo lo deja registrado con un contraejemplo formal:

```
(H, K) = (2, −1):   n = 0  →  −1,     n = 1  →  (a, b) = (2, 1)  →  0.
```

`umbral_pell`, `umbral_pell_inferior`, `separacion_superior` y `separacion_inferior` fijan la
ventana exacta, y `contraejemplo_ventana` documenta el fallo sin umbral. `cierre_h55` reúne la
escisión, el complejo y el umbral en un solo nombre. En Python se comprueban `8` funcionales sobre
ventana `12`, `3` umbrales y `2` contraejemplos, con `41` vértices reales y `820` pares: `4 339`
comprobaciones que se suman a las `2 125` del payload B2B y a las `300` de la escisión.

**Certificado en Lean.** `DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.lean` (491
líneas, 21 749 bytes, namespace `DeterminanteBloquesRango8Complejo4TerminosSeparacionH55`)
registra 26 teoremas, 0 `sorry` y 0 `native_decide`. `#print axioms` devuelve un subconjunto de
`[propext, Classical.choice, Quot.sound]`; `lake build` compila el módulo en 81 jobs y el árbol
completo en 122 jobs, sin warnings.

**Manifiesto y layout.** `PUBLICACION_H55.json` (`esquema = "publicacion-h55-v1"`) sella 60
módulos, 1 027 teoremas y 96 artefactos. `LAYOUT_H55_Z12.json` (13 090 bytes, sha256 `6ad240d0…`)
reproduce el parche de referencia: 77 fichas, 1 001 vértices, 5 852 pares y veredicto
`SIN_COLISION`, con el flag `--determinante-rango8-complejo4-separacion` recalculando el payload
H55 desde cero. Todo lo nuevo es opt-in: sin flags, H51–H54 se reproducen byte a byte.

**Límites declarados.** La invariancia del determinante bajo cambio de base unimodular no se
formaliza (exigiría desarrollar determinantes en este core sin Mathlib); el auditor la verifica
con Bareiss sobre `40` muestras. El umbral `n ≥ −K + 1` es una condición suficiente y exacta para
la ventana probada, no una clasificación de todos los pares `(H, K)`. El complejo de cuatro
términos es el modelo mínimo con `D₂ ≠ 0`; no se construye categoría derivada. H55 no añade
geometría nueva: reutiliza el parche de referencia de H54.

## 68. `H56`: clasificación completa de la ventana `(H, K)` y equivariancia bajo la unidad fundamental

H55 cerró la ventana de Pell-3 con un umbral **suficiente** y dejó escrito el límite:
*«el umbral `n ≥ −K + 1` es una condición suficiente y exacta para la ventana probada, no una
clasificación de todos los pares `(H, K)`»*. `H56` cierra ese límite sin Mathlib y sin añadir
geometría: el contenido es aritmética entera sobre los convergentes `μ^n = a_n + b_n√3` de
`μ = 2 + √3`.

**La pieza estructural: `μ` desplaza el índice.** Multiplicar el funcional por la unidad
fundamental no cambia el problema, sólo lo mueve un paso:

```lean
theorem eval_desplazamiento (H K : Int) (n : Nat) :
    eval (muH H K) (muK H K) n = eval H K (n + 1)
```

donde `eval H K n = H b_n + K a_n` y `muH H K = 2H + 3K`, `muK H K = H + 2K`. Iterando,
`eval (μ^k (H,K)) n = eval (H,K) (n + k)` y la norma `H² − 3K²` se conserva
(`norma_muIter`). La clasificación es, por tanto, una sola órbita: el contraejemplo de H55 no es
una excepción, es el borde `(1,0)` desplazado. `(2,−1)` es la **preimagen** de `(1,0)` bajo `μ`, y
por eso se anula en `n = 1` (`contraejemplo_como_desplazamiento`, `contraejemplo_cero`).

**El criterio exacto de signo, sin divisiones.** Para `K < 0`, evaluar es comparar el cociente de
convergentes con el cociente del funcional:

```
0 < H b_n + K a_n   ⇔   (−K) a_n < H b_n          (eval_pos_iff_ratio)
```

**El cociente es estrictamente decreciente, y la diferencia es la norma.** No sólo baja: la
diferencia entera vale exactamente `1`,

```
a_n b_{n+1} − a_{n+1} b_n = 1                     (ratio_diferencia)
```

de donde `a_{n+1} b_n < a_n b_{n+1}` (`ratio_decreciente`). Esto es lo que convierte el umbral en
clasificación.

**Tres afirmaciones que determinan el patrón de signos** (`clasificacion_ventana`): (i) la
positividad se propaga hacia adelante; (ii) el umbral de H55 da un testigo positivo; (iii) el
conjunto de índices malos es un prefijo inicial. Juntas implican que **no hay más que un cambio de
régimen**, y que ocurre antes de `−K + 1`. Para `K ≥ 0` el régimen es trivial salvo el índice `0`
cuando `K = 0` (`regimen_no_negativo`).

La propagación no usa cocientes ni divisiones: sale de la identidad exacta

```
eval(n+1) = 2 · eval(n) + evalInf(n),      evalInf = H a_n + 3 K b_n,
```

con `evalInf > 0` por la cota inferior de H55. Así `eval_succ_pos_of_pos` se apoya en
`separacion_inferior`, no en monotonía de cocientes; la monotonía se usa después, para el prefijo.

**Auditor exacto y sus números.** `scripts/ventana_pell3_h56.py --verificar` recorre `2 114`
funcionales con `H ≤ 60`, `|K| ≤ 40`, `H² − 3K² > 0`, `n ≤ 70`, y comprueba las seis cláusulas con
enteros puros: `385 582` comprobaciones, `0` fallos, veredicto `CONFIRMADA`
(`EVIDENCIA_VENTANA_PELL3_H56.json`, determinista). Dos observaciones medidas:

| medida | valor |
|---|---|
| peor primer índice bueno en la rejilla | **4** (testigo `(H,K) = (26,−15)`) |
| cota de H55 para ese mismo par | `−K + 1 = 16` |
| menor `eval` en un índice malo | `−34` |
| pares con prefijo malo no vacío | 1 087 de 2 114 |

El umbral lineal de H55 es correcto pero muy conservador: en la rejilla, el régimen cambia como
mucho en `n = 4`, no en `n = 41`. La cota formal `N ≤ −K + 1` se conserva porque es la que el
kernel puede demostrar sin teoría de aproximación diofántica; el auditor mide la brecha.

**Certificado en Lean.**
`FormalizacionMonotile/Topologia/VentanaPell3ClasificacionOrbitaUnidadH56.lean` (288 líneas, 11 818 bytes,
namespace `VentanaPell3ClasificacionOrbitaUnidadH56`) registra 17 teoremas, 0 `sorry` y 0
`native_decide`. `#print axioms` devuelve un subconjunto de `[propext, Classical.choice,
Quot.sound]`; `eval_cero` sólo usa `propext`, y ninguno arrastra `sorryAx` ni
`native_decide`. `lake build` compila el
árbol completo en **124 jobs** (18.6 s incrementales, 2.1 s el módulo raíz), sin warnings.
`INDICE_PROGRESIVO.json` pasa a 61 módulos y 1 044 teoremas con axiomas; `PUBLICACION_H56.json`
(`esquema = "publicacion-h56-v1"`) sella el hito.

**Lo que `H56` NO cierra, dicho sin adornos.** El determinante: la invariancia
`det(Q⁻¹TQ) = det(T)` bajo cambio de base unimodular sigue sin formalizarse. En esta sesión se
midió la pieza que falta —`detM4 (mulM4 A B) = detM4 A * detM4 B` por `grind` sobre `32`
variables simbólicas— y **sí cierra**, pero cuesta `3m51s` de pared (`user 47.8 s`, `sys 64.9 s`,
`maxRecDepth 2000000`) para un único teorema, así que no se compró: un módulo que multiplica por
cuatro el tiempo del árbol para una identidad auxiliar no paga. Queda medido y disponible para
H57. Tampoco se construye categoría derivada: el complejo de cuatro términos es el modelo mínimo,
y su cohomología explícita `H¹ = ker D₂ / im D₁`, `H² = ker D₃ / im D₂` sigue abierta.

## 69. `H57`: la órbita de `μ` *lee* las dos evaluaciones, fórmula de adición y descenso al cono

`H56` cerró el patrón de signos de la ventana `(H, K)` y lo dejó escrito como una sola órbita bajo
`μ = 2 + √3`. Quedaba una pregunta que el propio enunciado no respondía: **¿qué calcula la órbita?**
`H57` la contesta: sus dos coordenadas son exactamente las dos evaluaciones del funcional original.

```lean
theorem orbita_lee_evaluaciones (H K : Int) (k : Nat) :
    muIter k (H, K) = (evalInf H K k, eval H K k)
```

con `eval H K n = H b_n + K a_n` y `evalInf H K n = H a_n + 3 K b_n`. La órbita no aporta
información nueva: *es* la evaluación. `H56` sólo había identificado la segunda coordenada
(`eval_muIter`); la primera es lo que hace aparecer todo lo demás.

**Fórmula de adición de Pell-3.** Emparejar el funcional descendido `k` pasos con el convergente
`n` da la evaluación en `n + k`:

```
eval (n+k) = evalInf (k) · b_n + eval (k) · a_n      (formula_adicion)
```

Es la ley `μ^(n+k) = μ^n · μ^k` de `ℤ[√3]` escrita sin multiplicar unidades. Se demuestra en una
línea: reescribir con `eval_muIter` y aplicar la identidad de la órbita; el resto es `rfl`.

**Autodualidad.** El funcional avanza por `M = [[2,3],[1,2]]` y el convergente `v_n = (b_n, a_n)`
por su traspuesta `Mᵀ = [[2,1],[3,2]]` (`vecConvergente_succ`). El emparejamiento es invariante:

```lean
theorem adjuncion (H K : Int) (v : Int × Int) :
    emparejamiento (muH H K, muK H K) v = emparejamiento (H, K) (muAdj v)
```

Esto es la dualidad de Mordell de `H26` en su forma mínima: el transporte `M` sobre funcionales es
el adjunto del transporte `Mᵀ` sobre convergentes, y por eso `eval` no cambia al desplazar. La
evaluación es literalmente `emparejamiento (H,K) (vecConvergente n)`
(`eval_como_emparejamiento`), así que la ventana de `H55`–`H56` es un caso del teorema de adjunción.

**Descenso al cono.** El signo de `eval` es el signo de la coordenada `K` de la órbita
(`signo_orbita`). Más fuerte: en cuanto `eval` es positivo, el funcional descendido tiene **ambas**
coordenadas positivas — la órbita no sólo cambia de signo, entra en el cuadrante abierto:

```lean
theorem cono_descendido ... (h : 0 < eval H K k) :
    0 < (muIter k (H, K)).1 ∧ 0 < (muIter k (H, K)).2
```

La segunda coordenada es la hipótesis; la primera es `evalInf > 0`, que sale de
`separacion_inferior` de `H55`. Y como el umbral de `H55` da un testigo en `n = −K + 1`, el
descenso **termina con cota explícita** (`entrada_al_cono`): todo funcional del cono con `K < 0`
alcanza en a lo sumo `−K + 1` pasos un punto con ambas coordenadas positivas. Junto con
`ya_en_el_cono` (si `K ≥ 0` no hay nada que hacer), ésta es la forma canónica del algoritmo de
descenso euclídeo de `ℤ[√3]` sobre la ventana: el régimen trivial de `H56` es el punto fijo.

**Auditor exacto y sus números.** `scripts/autodualidad_pell3_h57.py --verificar` recorre los
mismos `2 114` funcionales de `H56` (`H ≤ 60`, `|K| ≤ 40`, `H² − 3K² > 0`) con `n ≤ 40` y comprueba
las seis cláusulas con enteros puros: **1 271 367 comprobaciones, 0 fallos, veredicto
`CONFIRMADA`** (`EVIDENCIA_AUTODUALIDAD_PELL3_H57.json`, determinista). Medidas nuevas:

| medida | valor |
|---|---|
| profundidad máxima (primer índice bueno) | **4**, testigo `(H,K) = (26,−15)` |
| cota formal de `H55` para ese testigo | `−K + 1 = 16` |
| pares con prefijo malo no vacío | 1 087 de 2 114 |
| profundidad media | 0.596 |
| pares donde profundidad = primer `K > 0` de la órbita | 2 114 de 2 114 |

La última fila es la cláusula 6: no es una coincidencia estadística, es `signo_orbita` verificado
sobre toda la rejilla. El auditor también comprueba que la profundidad nunca excede `−K + 1`.

**Certificado en Lean.**
`FormalizacionMonotile/Topologia/AutodualidadVentanaPell3DescensoConoH57.lean` (237 líneas,
10 050 bytes, namespace `AutodualidadVentanaPell3DescensoConoH57`) registra 16 teoremas, 0 `sorry`,
0 `native_decide`, sin warnings. `#print axioms` devuelve un subconjunto de `[propext,
Classical.choice, Quot.sound]`; ninguno arrastra `sorryAx`. `lake build` compila el árbol completo
en **126 jobs** (6.2 s el módulo raíz). `INDICE_PROGRESIVO.json` pasa a **62 módulos y 1 060
teoremas**; `EVIDENCIA_ESTADO.json` sella **100 artefactos**; `PUBLICACION_H57.json`
(`esquema = "publicacion-h57-v1"`) cierra el hito.

**Lo que `H57` NO cierra.** (i) El determinante: `detM4 (mulM4 A B) = detM4 A · detM4 B` sigue
medido pero no comprado (`grind` sobre 32 variables: 3m51s). `H57` no lo necesita: la adjunción es
aritmética entera de `2×2`, no álgebra lineal de `8×8`. (ii) La cohomología explícita del complejo
de cuatro términos sigue abierta. (iii) La cota `−K + 1` es correcta pero holgada —el máximo
observado es 4—; sustituirla por `O(log(H/(−K)) / log μ)` exige aproximación diofántica real y no
se intenta aquí. (iv) El manifiesto de `H56` es una instantánea: al avanzar el índice a 62 módulos,
`ventana_pell3_h56.py --auditar-publicacion` rechaza por conteo (61 ≠ 62), como estaba documentado.

## 70. `H58`: bisección exacta de `K`, cota exponencial de la profundidad y contracción del complejo de cuatro términos

`H57` dejó dos deudas concretas: la cota de entrada `−K + 1` era correcta pero **lineal y holgada**
(el máximo observado era 4), y el complejo de cuatro términos de `H55` no tenía una contracción
explícita. `H58` cierra ambas con aritmética entera.

**Bisección exacta del descenso.** En cuanto el paso sigue siendo negativo, `K` no sólo baja: se
corta al menos a la mitad, con el redondeo entero que corresponde a una búsqueda binaria.

```lean
theorem biseccion_paso_negativo (H K : Int)
    (hN : 0 < H*H - 3*(K*K)) (hH : 0 < H) (hK : K < 0)
    (hK' : H + 2*K < 0) : 2 * (-(H + 2*K)) ≤ (-K) - 1
```

La prueba es puramente diofántica. Si `2H + 3K ≤ 0` entonces `2H ≤ 3(−K)`; elevando al cuadrado
(ambos lados no negativos) sale `4H² ≤ 9K²`, mientras que la hipótesis del cono da `12K² < 4H²`.
Contradicción con `(−K)² ≥ 1`. No hay división ni aproximación: la conclusión es la desigualdad
entera `2H + 3K ≥ 1`.

**La frontera del cero.** Si el paso se anula, `H = 2(−K)` y no hace falta bisección: dos pasos
de `μ` ya dan el cuadrante positivo.

```lean
theorem caracterizacion_cero_orbita (H K : Int) ... (hcero : H + 2*K = 0) :
    H = 2*(-K) ∧ muIter 2 (H,K) = (2*(-K), -K) ∧ 0 < (muIter 2 (H,K)).2
```

Este es exactamente el par `(2,−1)`: el único de la rejilla que necesita un paso más que la cota
no negativa.

**Cota exponencial de la profundidad.** Encadenando la bisección, `2^d > −K` fuerza la entrada en
a lo sumo `d + 1` pasos:

```lean
theorem cota_exponencial_profundidad (H K : Int) (d : Nat)
    (hN : 0 < H*H - 3*(K*K)) (hH : 0 < H) (hK : K < 0)
    (hd : (2:Int)^d > -K) :
    ∃ k : Nat, k ≤ d + 1 ∧ 0 < (muIter k (H,K)).2
```

La inducción sobre `d` consume un factor `2` por paso negativo (`biseccion_paso_negativo` más
`eval_desplazamiento`), y trata aparte `K' = 0` (dos pasos, `caracterizacion_cero_orbita`) y
`K' > 0` (un paso). El cambio de evaluaciones a coordenadas de la órbita es `signo_orbita` de `H57`.

**Contracción explícita de la cadena.** Las tres diferenciales de `H55` coinciden,
`d₁ = d₂ = d₃ = D(u,v)`, con

```
D(u,v) = [[ uv·J , u²·I ], [ −3v²·I , −uv·J ]],     J = J_Spec,  J² = 3I.
```

El endomorfismo `S = [[0, −I], [I, 0]]` en `M₂(ℤ[J_Spec])` satisface la identidad de contracción
con el **mismo** escalar en los dos eslabones:

```lean
theorem contraccion_identidad_1 (u v : Int) :
    sumaM8 (mulM8 (complejo4Nilpotente u v).d2 S1)
           (mulM8 S0 (complejo4Nilpotente u v).d1)
      = escalaM8 (u*u + 3*(v*v)) idM8
theorem contraccion_identidad_2 (u v : Int) : ... d3 S2 + S1 d2 = escalaM8 (u*u + 3*(v*v)) idM8
```

Ambas se reducen a `D S + S D = (u² + 3v²) I₈` (`contraccion_D_S_suma`). El escalar
`c = u² + 3v²` es estrictamente positivo fuera del origen (`contraccion_escalar_pos`), de modo que
`S` es una homotopía genuina y no una contracción degenerada. Y `S` **no rompe simetrías**: conmuta
con `diag(g,g)` para toda `g ∈ M₄` (`contraccion_conmuta_diag`), en particular con las 24
simetrías de `D12` y con `diag(±M_Spec^{±n}, ±M_Spec^{±n})`.

**Auditor exacto y sus números.** `scripts/biseccion_pell3_contraccion_h58.py --verificar` recorre
los mismos `2 114` funcionales (`H ≤ 60`, `|K| ≤ 40`, `H² − 3K² > 0`) y, en paralelo, `48` pares
`(u,v) ≠ (0,0)` en `[−3,3]²` para la contracción. Con enteros puros y sin `float`:

| medida | valor |
|---|---|
| pares del cono | 2 114 |
| pares con `K < 0` | 1 027 |
| pasos tomados con `K < 0` | 1 161 |
| pasos que **siguen** negativos (bisección no trivial) | 134 |
| violaciones de `2|K_{k+1}| ≤ |K_k| − 1` | **0** |
| profundidad del primer `K ≥ 0` (máx.) | **3**, testigo `(26,−15)` |
| profundidad del primer `K > 0` (máx.) | **4**, testigo `(26,−15)` |
| pares que necesitan el paso extra de la frontera | **1**, testigo `(2,−1)` |
| pares en la frontera `H + 2K = 0` | 30, todos con `H = 2(−K)` y `μ²(H,K) = (2(−K),−K)` |
| pares `(u,v)` de la contracción | 48 |
| identidades de contracción + nilpotencia | 96 + 48 |
| conmutaciones `D12` / espectro | 24 / 48 |
| comprobaciones totales | **6 770**, 0 fallos, `CONFIRMADA` |

La cota no negativa es `k ≤ ⌊log₂|K|⌋ + 1` con **0 violaciones**; la positiva es
`k ≤ ⌊log₂|K|⌋ + 2`, y el único par que la satura con el término extra es la frontera `(2,−1)`,
que `caracterizacion_cero_orbita` explica. La salida
`EVIDENCIA_BISECCION_PELL3_H58.json` es determinista (dos corridas byte a byte iguales) y no
contiene timestamps ni flotantes.

**Certificado en Lean.**
`FormalizacionMonotile/Topologia/BiseccionProfundidadPell3ContraccionComplejo4H58.lean` (341
líneas, 14 303 bytes, namespace `BiseccionProfundidadPell3ContraccionComplejo4H58`) registra 17
teoremas, 0 `sorry`, 0 `native_decide`, sin warnings. `#print axioms` devuelve un subconjunto de
`[propext, Classical.choice, Quot.sound]`; ninguno arrastra `sorryAx`. `lake build` compila el
árbol completo en **128 jobs**. `INDICE_PROGRESIVO.json` pasa a **63 módulos y 1 077 teoremas**;
`EVIDENCIA_ESTADO.json` sella **102 artefactos**; `PUBLICACION_H58.json`
(`esquema = "publicacion-h58-v1"`) cierra el hito con 7 archivos sellados.

**Lo que `H58` NO cierra.** (i) La cohomología explícita del complejo (los cocientes
`ker d₁ / im d₂` y `ker d₂ / im d₃`) sigue abierta; `H58` da la contracción, no la
descomposición. (ii) La
contracción se construye para el caso `d₁ = d₂ = d₃ = D`, que es el del complejo de `H55`; una
cadena con diferenciales distintas exigiría tres endomorfismos `S_i` no iguales. (iii) La cota
`⌊log₂|K|⌋ + 2` es la correcta para la rejilla, pero no se afirma óptima en general. (iv) El
manifiesto de `H57` es una instantánea: al avanzar el índice a 63 módulos,
`autodualidad_pell3_h57.py --auditar-publicacion` rechaza por conteo (62 ≠ 63), como estaba
documentado.

## 71. `H59`: rapidez entera de Pell-3, factor tres y cierre nilpotente de la homología media

`H58` dejó dos piezas sueltas: la cota de la ventana decía *cuántos* pasos cuesta entrar al
cono, pero no *por qué* el signo de la evaluación se decide sin cocientes; y la contracción `S`
del complejo de cuatro términos se probaba, pero no se cerraba sobre los ciclos. `H59` une ambas
cosas en un solo enunciado, con aritmética entera y sin análisis.

**Rapidez entera de Pell-3.** En el cono `H² − 3K² > 0`, con `H > 0` y `K < 0`, el signo de
`eval H K k = H b_k + K a_k` se decide comparando dos cuadrados:

```lean
theorem rapidez_no_negativa (H K : Int) (hH : 0 < H) (hK : K < 0)
    (hN : 0 < H*H - 3*(K*K)) (k : Nat) :
    0 ≤ eval H K k ↔ K*K ≤ (H*H - 3*(K*K)) * ((parMu k).2 * (parMu k).2)

theorem rapidez_positiva (H K : Int) ... :
    0 < eval H K k ↔ K*K < (H*H - 3*(K*K)) * ((parMu k).2 * (parMu k).2)
```

La prueba no usa logaritmos ni raíces: `K < 0` convierte `0 ≤ H b_k + K a_k` en
`(−K) a_k ≤ H b_k`; ambos lados son no negativos, y elevar al cuadrado sólo necesita
`a_k² − 3 b_k² = 1` (`pell3_invariante_inflacion`). Los lemas de comparación
`sq_le_sq_iff_nonneg` / `sq_lt_sq_iff_nonneg` se prueban a mano, porque el núcleo de Lean no
trae el `iff` recíproco.

**Factor tres en los pasos negativos.** Mientras el paso siguiente sigue negativo, `H58` daba
`2|K_{k+1}| ≤ |K_k| − 1`; `H59` lo aprieta a un factor `3`:

```lean
theorem factor_tres_paso_negativo (H K : Int)
    (hN : 0 < H*H - 3*(K*K)) (hH : 0 < H) (hK : K < 0)
    (hK' : H + 2*K < 0) : 3 * (-(H + 2*K)) ≤ (-K) - 1
```

No hay casos pequeños: de `H² − 3K² > 0` sale `9H² > 27K² + 9 > 25K²`, luego `5|K| < 3H`;
como ambos son enteros, `5|K| + 1 ≤ 3H`, y despejando `K' = H + 2K` aparece el factor `3`.

**Ley de la raya de unidades.** La raya extremal `(a_n, −b_n)` satura la cota de caja: vale
`−1`, `0`, `+1` en tres pasos consecutivos:

```lean
theorem ley_raya_unidades (n : Nat) :
    eval (parMu (n+1)).1 (-(parMu (n+1)).2) n = -1 ∧
    eval (parMu (n+1)).1 (-(parMu (n+1)).2) (n+1) = 0 ∧
    eval (parMu (n+1)).1 (-(parMu (n+1)).2) (n+2) = 1
```

**Caja de la ventana.** Si `H ≤ a_n`, el funcional ya está en `K_n ≥ 0`; si `H < a_n`, está
estrictamente en `K_n > 0`; y el paso siguiente `K_{n+1}` es siempre positivo en la caja:

```lean
theorem caja_no_negativa (H K : Int) ... (hbox : H ≤ (parMu n).1) : 0 ≤ eval H K n
theorem caja_positiva  (H K : Int) ... (hbox : H < (parMu n).1) : 0 < eval H K n
theorem caja_siguiente_positivo (H K : Int) ... (hbox : H ≤ (parMu n).1) :
    0 < eval H K (n + 1)
```

El paso clave es `3K² < H² ≤ a_n² = 3b_n² + 1`, que da `K² ≤ b_n²` y deja el factor
`H² − 3K² ≥ 1` que necesita la rapidez entera.

**Aniquilación de la homología media.** Si `X` es un ciclo, la contracción `S` lo manda a un
borde escalado por `c = u² + 3v²`:

```lean
theorem aniquilacion_ciclo_por_c (u v : Int) (X : M8)
    (hX : mulM8 (familiaNilpotente u v) X = ceroM8) :
    mulM8 (familiaNilpotente u v) (mulM8 SContraccion X) =
      escalaM8 (u*u + 3*(v*v)) X
```

Todo el contenido algebraico es `D S + S D = c I₈` (`contraccion_D_S_suma` de `H58`), más la
asociatividad de `mulM8`, que el árbol no tenía y `H59` prueba por expansión de bloques. En
`c = 1` (`(u,v) = (±1,0)`) esto es la exactitud `D(S X) = X` (`exactitud_entera_c_uno`).

**Cierre nilpotente de la rotación de Wick.** Con `T = D + c S`,

```lean
theorem rotacion_cuadrado : mulM8 SContraccion SContraccion = escalaM8 (-1) idM8
theorem cierre_nilpotente_rotacion_wick (u v : Int) :
    mulM8 (rotacionWick u v) (rotacionWick u v) = ceroM8
```

porque `D² = 0`, `{D,S} = cI` y `S² = −I₈` dan
`(D + cS)² = D² + c{D,S} + c²S² = 0`. La rotación hereda la equivariancia de `D` y de `S`:
conmuta con `diag(g,g)` para las `24` simetrías de `D12` (`rotacion_wick_conmuta_d12`). El
enunciado global `cierre_h59` reúne rapidez, factor tres, raya, caja, aniquilación y cierre.

**Evidencia numérica.** El auditor `scripts/rapidez_pell3_torsion_h59.py --verificar` recorre
la rejilla del cono y los pares `(u,v)` de la contracción:

| medida | valor |
|---|---|
| pares del cono | 2 114 |
| pares con `K < 0` | 1 027 |
| pasos que siguen negativos | 134 |
| violaciones de `3|K_{k+1}| ≤ |K_k| − 1` | **0** (holgura mínima 0) |
| profundidad del primer `K ≥ 0` (máx.) | **3**, testigo `(26,−15)` |
| profundidad extendida `H ≤ 100, |K| ≤ 60` | **4**, testigo `(97,−56) = μ⁴(1,0)` |
| leyes de raya y cajas verificadas | 13 351 + 13 351 |
| pares `(u,v)` de la contracción | 48 |
| aniquilaciones `D(SX) = cX` sobre ciclos `X = DY` | 48, `0` fallos |
| exactitudes `D(SX) = X` en `c = 1` | 2 (`(±1,0)`) |
| conmutaciones de la rotación de Wick con `D12` | 1 152 |
| comprobaciones totales | **139 975**, 0 fallos, `CONFIRMADA` |

La salida `EVIDENCIA_RAPIDEZ_PELL3_H59.json` es determinista (dos corridas byte a byte iguales) y
no contiene timestamps ni flotantes.

**Certificado en Lean.**
`FormalizacionMonotile/Topologia/RapidezPell3TorsionMediaCierreNilpotenteH59.lean` (505 líneas,
21 102 bytes, namespace `RapidezPell3TorsionMediaCierreNilpotenteH59`) registra 31 teoremas, 0
`sorry`, 0 `native_decide`, sin warnings propios. `#print axioms` devuelve un subconjunto de
`[propext, Classical.choice, Quot.sound]`; ninguno arrastra `sorryAx`. `lake build` compila el
árbol completo en **130 jobs**. `INDICE_PROGRESIVO.json` pasa a **64 módulos y 1 108 teoremas**;
`EVIDENCIA_ESTADO.json` sella **104 artefactos** (63 `.lean` + 40 scripts + 1 índice);
`PUBLICACION_H59.json` (`esquema = "publicacion-h59-v1"`) cierra el hito con 7 archivos sellados.

**Lo que `H59` NO cierra.** (i) La cohomología explícita del complejo (`ker d₁ / im d₂`,
`ker d₂ / im d₃`) sigue abierta: se prueba que la homología *media* se anula sobre ciclos de la
familia, no se descompone el complejo. (ii) El factor `3` es una cota inferior, no la velocidad
óptima; `μ` es hiperbólica y la cota asintótica real la da el logaritmo del autovalor, que aquí
no se formaliza. (iii) La rotación de Wick se prueba para diferenciales de la familia
`familiaNilpotente u v` y `c = u² + 3v²`; una cadena con diferenciales distintos exigiría un
álgebra más general. (iv) Los manifiestos de `H56`, `H57` y `H58` son instantáneas: al avanzar el
índice a 64 módulos y 104 artefactos, sus auditores de publicación rechazan por conteo, como
estaba documentado.

## 72. `H60`: giro de Wick, norma de Eisenstein y ley extremal de la fracción continua

`H59` dejó la profundidad como «primer índice con evaluación no negativa», pero no decía cómo se
lee esa condición en coordenadas, ni qué caja ocupa una profundidad dada, ni cuándo la rejilla de
convergentes se satura. `H60` cierra las tres cosas en un solo módulo, con aritmética entera y sin
análisis.

**Tramo A: el giro de Wick es la norma de Eisenstein.** La rotación `(a, c) = (u + v, v − u)`
lleva la forma de Eisenstein `Q a c = a² + a c + c²` de `H21` a la norma de `ℤ[√−3]`:

```lean
theorem Q_wick (u v : Int) : Q (u + v) (v - u) = u*u + 3*(v*v)
theorem contraccion_D_S_wick (u v : Int) :
    D S + S D = escalaM8 (Q (u + v) (v - u)) idM8
```

Así la contracción de `H58` se lee como la norma de un entero de Eisenstein, no como un escalar
huérfano. La misma norma clasifica las unidades: `u² + 3v² = 1` tiene exactamente dos soluciones
`(±1, 0)`, y `u² + 3v² = 4` tiene exactamente seis, `(±2, 0)` y `(±1, ±1)`. Es el mismo `2` que
aparece en el conductor de `ℤ[ω]` y el mismo `6` que el grupo de unidades de `H22`. Además
`u² + 3v² ≠ 2 (mod 4)`: los cuadrados sólo valen `0` o `1` módulo `4`, de modo que la norma nunca
cae en la clase prohibida.

**Tramo B: la profundidad es una desigualdad de razones.** Se define

```lean
def EsProfundidad (H K : Int) (n : Nat) : Prop :=
  0 ≤ eval H K n ∧ ∀ k, k < n → eval H K k < 0
```

y se prueba que `0 ≤ eval H K n` equivale a `(−K) a_n ≤ H b_n`, válido para todo signo de `K`.
La evaluación es homogénea, `eval (tH) (tK) n = t · eval H K n`, y por tanto una homotecia
positiva no cambia la profundidad: `EsProfundidad (tH) (tK) n ↔ EsProfundidad H K n`.

La caja `H ≥ a_n` de `H59` es **suficiente pero no necesaria**. Para `K = −1` y `H = a_{m+3}` la
profundidad es `1`, aunque `H` supere `a_1 = 2` en una cantidad que crece sin cota
(`371 198 523 608 645` en el borde auditado, `m = 23`). El criterio exacto no es una caja sobre
`H`, sino la desigualdad de razones; la caja sóla funciona cuando además `n` es la profundidad
verdadera.

**Tramo C: ley extremal y saturación de la raya.** Si `n > 0` es la profundidad de `(H, K)`,
entonces el funcional queda dentro de la caja de su convergente:

```lean
theorem profundidad_extrema (H K : Int) (n : Nat) (hn : 0 < n)
    (h : EsProfundidad H K n) : (parMu n).1 ≤ H ∧ (parMu n).2 ≤ -K
```

La prueba es álgebra lineal exacta sobre las dos identidades de `Z[√3]`: con `X = eval H K n ≥ 0`
e `Y = eval H K (n−1) ≤ −1`, las relaciones `b_n Y − b_{n−1} X = K` y `a_{n−1} X − a_n Y = H`
dan `b_n ≤ −K` y `a_n ≤ H`. La profundidad es única, y la raya de unidades `(a_N, −b_N)` la
realiza en `n = N`; su rejilla `a_k ≤ a_N ∧ b_k ≤ b_N` se cumple exactamente hasta `k = N`:

```lean
theorem raya_profundidad (N : Nat) : EsProfundidad (parMu N).1 (-(parMu N).2) N
theorem raya_satura_rejilla (N n : Nat) :
    EnRejilla (parMu N).1 (-(parMu N).2) n ↔ n ≤ N
```

**Evidencia.** `scripts/fraccion_continua_pell3_eisenstein_h60.py --verificar` recalcula todo con
enteros de Python y escribe `EVIDENCIA_FRACCION_CONTINUA_PELL3_H60.json`, determinista y sin
flotantes:

| comprobación | valor |
|---|---|
| pares de Wick `(u, v)` en `[−6, 6]²` | 169 |
| residuos `u² + 3v² mod 4` en `[−60, 60]²` | 14 641 |
| unidades de norma `1` / norma `4` | **2** / **6** |
| pares `(H, K)` con `1 ≤ H ≤ 60`, `−40 ≤ K ≤ −1` | 2 340 |
| pares con profundidad | 968 (máx. **3**, testigo `(26, −15)`) |
| invariancias de escala verificadas | 3 872 |
| pares de la ley extremal `1 ≤ H ≤ 120`, `−80 ≤ K ≤ −1` | 9 480 |
| cotas `a_n ≤ H ∧ b_n ≤ −K` | 4 013, `0` fallos |
| saturaciones de la raya (`N ≤ 16`) | 200 |
| comprobaciones totales | **40 588**, 0 fallos, `CONFIRMADA` |

**Certificado en Lean.**
`FormalizacionMonotile/Topologia/FraccionContinuaPell3WickEisensteinH60.lean` (538 líneas,
20 212 bytes, namespace `FraccionContinuaPell3WickEisensteinH60`) registra 38 teoremas, 0
`sorry`, 0 `native_decide`, sin warnings propios. `#print axioms` devuelve un subconjunto de
`[propext, Classical.choice, Quot.sound]`; ninguno arrastra `sorryAx`. `lake build` compila el
árbol completo en **132 jobs**. `INDICE_PROGRESIVO.json` pasa a **65 módulos y 1 125 teoremas**;
`EVIDENCIA_ESTADO.json` sella **106 artefactos** (64 `.lean` + 41 scripts + 1 índice);
`PUBLICACION_H60.json` (`esquema = "publicacion-h60-v1"`) cierra el ciclo `H51–H60` con 7
archivos sellados.

**Lo que `H60` NO cierra.** (i) La ley extremal se prueba para `n > 0`; el caso `n = 0` (el
funcional ya es no negativo en el origen) queda fuera porque no tiene índice anterior. (ii) La
saturación de la rejilla es un enunciado sobre la raya de unidades, no una clasificación de todos
los funcionales que saturan hasta `N`. (iii) La identificación con `ℤ[√−3]` es algebraica: no se
construye el anillo de enteros de Eisenstein ni se prueba su número de clase. (iv) Al avanzar el
índice, los manifiestos de `H56`, `H57`, `H58` y `H59` son instantáneas y sus auditores de
publicación rechazan por conteo, como estaba documentado.

**Corrección (H61).** La norma `u² + 3v²` es la del **orden de conductor 2** `ℤ[√−3]`, no la de
los enteros de Eisenstein `ℤ[ω]`: aquélla es `a² + a c + c²` y éste es un subanillo de índice `2`.
El puente entre ambas es la identidad exacta `4(a² + a c + c²) = (2a + c)² + 3c²`. Por eso `u² + 3v²`
tiene **dos** unidades (`±1`) y **seis** elementos de norma `4`, y por eso nunca vale `2 (mod 4)`:
son las unidades del orden, no las seis raíces sextas de `ℤ[ω]`. La frase «la norma de un entero de
Eisenstein» de arriba debe leerse «la norma de un elemento del orden `ℤ[√−3]`».

## 73. `H61`: teoría efectiva de la profundidad — cruce único, escala logarítmica y totalidad

`H60` describió la profundidad con una caja y una ley extremal, pero dejó dos cosas fuera de foco.
La primera, declarada: la ley valía sólo para `n > 0`. La segunda, no declarada: sus dos cotas
(`n ≤ H` y `n ≤ −K`) son **lineales**, cuando la escala real de la profundidad es logarítmica.
`H61` cierra las dos y convierte la profundidad en una teoría efectiva: decidible con dos
evaluaciones, acotada por el tamaño binario de `H` y total en el cono.

**Tramo A: el signo tiene un solo cruce.** El cociente `a_n / b_n` de convergentes es estrictamente
decreciente (`det_raza`, de `H60`); con `−K > 0` eso impide que la evaluación vuelva a ser negativa
después de haber sido no negativa:

```lean
theorem eval_neg_de_menores (H K : Int) (hK : K < 0) (m k : Nat)
    (hk : k < m) (hprev : eval H K m < 0) (hge : 0 ≤ eval H K k) : False
theorem eval_nonneg_de_menores (H K : Int) (hK : K < 0) (m k : Nat)
    (hk : k < m) (h : 0 ≤ eval H K k) : 0 ≤ eval H K m
```

De ahí sale la **ley local**: la profundidad `m + 1` se decide mirando sólo `m + 1` y `m`, sin
recorrer el pasado.

```lean
theorem profundidad_local_succ (H K : Int) (hK : K < 0) (m : Nat) :
    EsProfundidad H K (m + 1) ↔ 0 ≤ eval H K (m + 1) ∧ eval H K m < 0
```

La ley de paso reduce el índice aplicando `μ = 2 + √3`
(`EsProfundidad H K (n+1) ↔ EsProfundidad (μH) (μK) n`, `profundidad_paso`), y el caso `n = 0`
que `H60` dejaba fuera no es un hueco sino una dicotomía exacta: `EsProfundidad H K 0 ↔ 0 ≤ K`
(`profundidad_cero`). Juntas, la ley extremal pasa a ser total:

```lean
theorem profundidad_dicotomia (H K : Int) (n : Nat) (h : EsProfundidad H K n) :
    (n = 0 ∧ 0 ≤ K) ∨
      (0 < n ∧ (parMu n).1 ≤ H ∧ (parMu n).2 ≤ -K)
```

**Tramo B: la profundidad es `O(log H)`, no `O(H)`.** Como `a_{n+1} = 2a_n + 3b_n ≥ 2a_n` y
`b_n ≥ 0`, el numerador de Pell crece al menos como `2^n`:

```lean
theorem parMu_a_ge_dos_pow (n : Nat) : (2 : Int) ^ n ≤ (parMu n).1
theorem profundidad_dos_pow_le (H K : Int) (hH : 0 < H) (n : Nat)
    (h : EsProfundidad H K n) : (2 : Int) ^ n ≤ H
```

Esto no es una mejora de constante: es un cambio de escala. La cota lineal de `H60` es
exponencialmente holgada. En la raya `N = 24` la profundidad es `24` y `H = 26 650 854 921 601`:
la cota `n ≤ H` sobra por un factor entero de `1 110 452 288 400`. Cualquier búsqueda lineal en `H`
es, por tanto, un error de modelo; la cota útil es `n ≤ log₂ H`.

La constante `3` de `H60` tampoco era decorativa: es la **óptima entera**. `3 (2|K| − H) ≤ |K|` se
prueba sólo con `H > 0` y `H² > 3K²` —sin `K < 0` y sin la hipótesis `H + 2K < 0` que usaba `H59`—
y ninguna `c ≥ 4` es universal:

```lean
theorem factor_tres_universal (H K : Int) (hH : 0 < H)
    (hn : 0 < H * H - 3 * (K * K)) : 3 * (-(H + 2 * K)) ≤ -K
theorem factor_grande_no_universal (c : Int) (hc : 4 ≤ c) :
    ¬ (∀ H K : Int, 0 < H → 0 < H * H - 3 * (K * K) →
        c * (-(H + 2 * K)) ≤ -K)
```

El testigo `(26, −15)` refuta todas las constantes a la vez: `26² − 3·15² = 1 > 0` y `4c > 15` para
todo `c ≥ 4`. No hay que buscar un contraejemplo por constante: hay uno que las mata todas.

**Tramo C: la profundidad existe, y saturar no es profundizar.** La búsqueda termina porque el
umbral de Pell de `H55` da `eval H K k > 0` en cuanto `b_k > |K|`, y `b_k ≥ k`. La extracción del
primer índice no negativo se hace por inducción fuerte sobre el umbral (`existe_profundidad_acotada`),
porque en este entorno no hay `Nat.find`:

```lean
theorem existe_profundidad (H K : Int) (hH : 0 < H)
    (hn : 0 < H * H - 3 * (K * K)) : ∃ n : Nat, EsProfundidad H K n
```

La hipótesis del cono no es adorno: fuera de él (`H² < 3K²` con `K < 0`) la evaluación tiende a
`−∞` y la profundidad **no existe**; el auditor lo comprueba en `10 268` pares. Dentro del cono
existe siempre (`8 384` pares). La rejilla es monótona en `k`, así que saturar hasta `N` es saturar
en `N`:

```lean
theorem saturacion_iff_extremo (H K : Int) (N : Nat) :
    (∀ k : Nat, k ≤ N → EnRejilla H K k) ↔ EnRejilla H K N
```

El testigo `(8, −4)` separa las dos nociones: tiene profundidad `1` (`eval_testigo_uno`,
`profundidad_testigo`) y satura la rejilla hasta `k = 2` (`rejilla_testigo`), luego
`saturacion_no_implica_profundidad`. La saturación es estrictamente más débil que la ley extremal.

**Evidencia.** `scripts/profundidad_efectiva_pell3_h61.py --verificar` recalcula todo con enteros
de Python, sin `float` y sin red:

| comprobación | valor |
|---|---|
| pares `(H, K)` en el cono, `1 ≤ H ≤ 600`, `−600 ≤ K ≤ −1` | 103 797 |
| pares con profundidad | 103 797 |
| distribución de profundidades | `{1: 90 000, 2: 12 771, 3: 960, 4: 63, 5: 3}` |
| profundidad máxima / testigo | **5** / `(362, −209)` |
| cruces únicos verificados | 518 985 |
| leyes locales / leyes de paso | 430 080 / 430 080 |
| dicotomía `n = 0 ⟺ 0 ≤ K` | 9 720 |
| cotas `2^n ≤ H` | 103 797 |
| factor `3` universal | 23 210 |
| existencia en el cono / no existencia fuera | 8 384 / 10 268 |
| saturaciones de la rejilla | 87 480 |
| rayas `N ≤ 24` con profundidad `N` | 24 |
| comprobaciones totales | **1 840 660**, 0 fallos, `CONFIRMADA` |

**Certificado en Lean.**
`FormalizacionMonotile/Topologia/ProfundidadEfectivaPell3H61.lean` (317 líneas, 13 147 bytes,
namespace `ProfundidadEfectivaPell3H61`) registra 17 teoremas, 0 `sorry`, 0 `native_decide`, sin
warnings propios. `#print axioms` devuelve un subconjunto de `[propext, Classical.choice,
Quot.sound]`. `lake build` compila el árbol completo en **134 jobs**, con el único warning
preexistente de `CotizacionPell3ConoMatricialH52.lean:502`. `INDICE_PROGRESIVO.json` pasa a
**66 módulos y 1 142 teoremas**; `EVIDENCIA_ESTADO.json` sella **108 artefactos**;
`PUBLICACION_H61.json` (`esquema = "publicacion-h61-v1"`) sella 7 archivos.

**Lo que `H61` NO cierra.** (i) La ley local y la cota logarítmica implican una búsqueda binaria en
`O(log log H)` evaluaciones, pero el algoritmo no se formaliza: se prueban las leyes, no el
programa. (ii) No hay ley asintótica de la profundidad máxima como función de `H`; sólo la cota
`2^n ≤ H` y la distribución exacta en la caja auditada. (iii) `ℤ[√−3]` sigue sin construirse como
anillo: la corrección de arriba es documental, no estructural. (iv) El cruce único se prueba con
`K < 0`; para `K ≥ 0` la profundidad es `0` y el enunciado es trivial.

## 74. `H62`: el anillo de conductor 2 y la profundidad en tiempo `O(log log H)`

`H61` dejó dos tareas abiertas en su cierre. La primera, el algoritmo: las leyes implicaban una
búsqueda binaria en `O(log log H)`, pero no se formalizaba el programa. La segunda, el anillo:
`ℤ[√−3]` seguía sin construirse y su relación con la forma de Eisenstein era sólo documental.
`H62` cierra ambas con un único módulo `AnilloConductor2EisensteinYLogPellH62.lean`: 19 teoremas,
9 definiciones, 459 líneas.

**Tramo A: `Z[√−3]` es un subanillo de índice 2 de `Z[ω]`.**
Con la convención `ω² = ω − 1` de `H60`, el producto de Eisenstein es
`(a, c)(a', c') = (aa' − cc', ac' + ca' + cc')` (el último término con signo `+`) y su norma es la
forma `Q a c = a² + ac + c²`. El anillo de enteros de `√−3` es el subanillo generado por
`√−3 = 2ω − 1`, y en coordenadas `u + v√−3` tiene producto `mulO` y norma `normaO`:

```lean
def mulO (p q : Int × Int) : Int × Int :=
  (p.1 * q.1 - 3 * (p.2 * q.2), p.1 * q.2 + p.2 * q.1)
def normaO (p : Int × Int) : Int := p.1 * p.1 + 3 * (p.2 * p.2)
def mulE (p q : Int × Int) : Int × Int :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1 + p.2 * q.2)
def iota (p : Int × Int) : Int × Int := (p.1 - p.2, 2 * p.2)
```

El embebimiento es `iota (u, v) = (u − v, 2v)`: manda `u + v√−3` a `(u − v) + 2v ω`. Su imagen es
exactamente `{c par}`, el subgrupo de índice 2, y **no** `{a ≡ c (mod 2)}`: el par `(u−v, 2v)`
siempre tiene segunda coordenada par. El conjunto `{a ≡ c (mod 2)}` es la imagen de la **rotación de
Wick** de `H60`, que es `iota` seguida de multiplicar por la unidad `ω² = (1, −1)`:

```lean
theorem iota_mul (p q : Int × Int) : iota (mulO p q) = mulE (iota p) (iota q)
theorem iota_inyectiva (p q : Int × Int) (h : iota p = iota q) : p = q
theorem iota_imagen_iff (a c : Int) :
    (∃ u v : Int, iota (u, v) = (a, c)) ↔ ∃ v : Int, c = 2 * v
theorem iota_norma (u v : Int) : Q (u - v) (2 * v) = u * u + 3 * (v * v)
theorem iota_wick (u v : Int) : mulE (iota (u, v)) (1, -1) = (u + v, v - u)
```

Las unidades de `Z[ω]` son las seis raíces sextas de la unidad (`Q a c = 1`). De ellas, sólo `±1`
caen en la imagen de `iota`, de donde el cociente tiene orden `6/2 = 3`; es el contenido aritmético
del conductor `2`:

```lean
theorem Q_unidades (a c : Int) :
    Q a c = 1 ↔ (a = 1 ∧ c = 0) ∨ (a = -1 ∧ c = 0) ∨ (a = 0 ∧ c = 1) ∨
                 (a = -1 ∧ c = 1) ∨ (a = 1 ∧ c = -1) ∨ (a = 0 ∧ c = -1)
theorem unidad_imagen_paridad (a c : Int) (h : Q a c = 1) :
    (∃ v : Int, c = 2 * v) ↔ c = 0
```

Que `iota` sea biyección sobre `{c par}` da, contando representaciones, la relación exacta entre
`r_Q(n) = #{(a, c) : a² + ac + c² = n}` y `r(n) = #{(u, v) : u² + 3v² = n}`: `r_Q = r` para `n` par y
`r_Q = 3r` para `n` impar. El auditor lo confirma para `n = 0 … 199`; en Lean no se formaliza el
recuento, sólo la biyección que lo explica.

**Tramo B: duplicación de Pell.** La evaluación `eval H K n = H·b_n + K·a_n` necesita `a_n, b_n`
para `n` grande, pero `parMu` crece linealmente en `n`. La identidad de duplicación la reduce a
`O(log n)` productos:

```lean
theorem parMu_doble (m : Nat) :
    parMu (2 * m) = (2 * (parMu m).1 * (parMu m).1 - 1,
                     2 * (parMu m).1 * (parMu m).2)
```

Con la mitad impar (`parMu_succ`) se define `pellFast`, que calcula `(a_n, b_n)` por duplicación y
se prueba igual a `parMu`, de donde `evalRapida = eval`:

```lean
def pellFast (n : Nat) : Int × Int :=
  if n = 0 then (1, 0)
  else
    let p := pellFast (n / 2)
    let a2 := 2 * (p.1 * p.1) - 1
    let b2 := 2 * (p.1 * p.2)
    if n % 2 = 0 then (a2, b2) else (2 * a2 + 3 * b2, a2 + 2 * b2)
theorem pellFast_eq (n : Nat) : pellFast n = parMu n
theorem evalRapida_eq (H K : Int) (n : Nat) : evalRapida H K n = eval H K n
```

Para `n = 1024` el auditor cuenta `11` productos recursivos, exactamente `bit_length(1024)`.

**Tramo C: profundidad en `O(log log H)`.** `H61` dio `2^n ≤ a_n ≤ H`, luego la profundidad vive en
`[0, log₂ H]`. La búsqueda binaria sobre ese intervalo necesita `log₂(log₂ H) + 1` evaluaciones, y
se certifica genéricamente: `buscarAux P fuel lo hi` devuelve el **primer** índice con `P`,
supuesto `P` monótono y `hi − lo < 2^fuel`.

```lean
theorem buscarAux_spec_log (P : Nat → Prop) [DecidablePred P]
    (hm : ∀ a b : Nat, a ≤ b → P a → P b) :
    ∀ fuel lo hi, hi - lo < 2 ^ fuel → lo ≤ hi → P hi →
      let r := buscarAux P fuel lo hi
      lo ≤ r ∧ r ≤ hi ∧ P r ∧ ∀ k : Nat, lo ≤ k → k < r → ¬ P k
theorem profundidad_le_log2 (H K : Int) (hH : 0 < H) (n : Nat)
    (hd : EsProfundidad H K n) : n ≤ H.toNat.log2
theorem profundidadRapida_eq_profundidad (H K : Int) (n : Nat)
    (hH : 0 < H) (hK : K < 0) (hd : EsProfundidad H K n) :
    profundidadRapida H K = n
```

`profundidadRapida` es exactamente `buscarAux` sobre `[0, log₂ H]` con combustible
`log₂(log₂ H) + 1`; el teorema dice que devuelve **el mismo** índice que la profundidad de `H60`, no
sólo uno equivalente.

**Auditoría.** `scripts/anillo_conductor2_log_pell_h62.py --verificar` recalcula todo con enteros
exactos: `289` pares del anillo en coordenadas `±8`, con `83 521` productos de norma
multiplicativa, `83 521` de `Q`, `83 521` de homomorfía de `iota`, `289` imágenes, `49` unidades,
`200` relaciones de recuento `r_Q`; `2 001` evaluaciones de `pellFast` hasta `n = 2 000`;
`25 918` búsquedas certificadas y `25 918` profundidades rápidas en `1 ≤ H, |K| ≤ 300`, con
combustible máximo `4` y peor caso `4` pasos en `(256, −128)`. Total: `436 787` comprobaciones,
`0` fallos, `CONFIRMADA`.

El manifiesto vivo pasa a `PUBLICACION_H62.json` (`esquema = "publicacion-h62-v1"`): 67 módulos,
`1 160` teoremas y `110` artefactos. El módulo registra 19 teoremas, 0 `sorry`, 0 `native_decide`;
`lake build` compila 136 jobs, con el único warning preexistente de
`CotizacionPell3ConoMatricialH52.lean:502`.

**Lo que `H62` NO cierra.** (i) `r_Q = r` (par) y `r_Q = 3r` (impar) se verifican numéricamente,
no se demuestran en Lean: falta el recuento de representaciones como teorema. (ii) `pellFast` se
prueba correcto, pero no se formaliza su cota de coste como función (sólo se audita). (iii) La
asintótica de la profundidad máxima en `H` sigue abierta. (iv) `Z[ω]` y `Z[√−3]` se modelan como
pares de enteros con producto explícito, no como `Subring` ni `Ring` de un álgebra de Lean.

## 75. `H63`: multiplicidad de Eisenstein y el coste exacto de `pellFast`

`H62` cerró el anillo y el algoritmo, pero dejó dos enunciados abiertos: la ley de multiplicidad
`r_Q = r` (par) / `r_Q = 3r` (impar) sólo se auditaba numéricamente, y la cota de coste de
`pellFast` y de la búsqueda binaria sólo se medía. `H63` los demuestra en un módulo nuevo,
`MultiplicidadEisensteinYCosteLogPellH63.lean`: 64 teoremas, 9 definiciones, 842 líneas, 0 `sorry`,
0 `native_decide`.

**Tramo A: paridad y multiplicidad.** La forma `Q a c = a² + ac + c²` se reduce a la paridad de las
coordenadas mediante `Q a c = 2t + Q (a%2) (c%2)`; de ahí:

```lean
theorem Q_par_iff_ambos_pares (a c : Int) :
    Q a c % 2 = 0 ↔ a % 2 = 0 ∧ c % 2 = 0
theorem Q_par_cuatro (a c : Int) (h : Q a c % 2 = 0) : Q a c % 4 = 0
theorem Q_dos_mod_cuatro_imposible (a c : Int) : Q a c % 4 ≠ 2
theorem sin_representacion_dos_mod_cuatro (m : Int) (hm : m % 4 = 2) :
    ∀ p : Int × Int, Q p.1 p.2 ≠ m
```

Si `m` es par, toda representación tiene **las dos** coordenadas pares (`multiplicidad_par`), luego
la cuenta total coincide con la de segunda coordenada par: `r_par_igual`, `r_par_igual` y
`cuatro_dvide_representacion`.

Para `m` impar se usan las seis imágenes por las unidades `±1, ±ω, ±ω²`. La relación correcta del
grupo cíclico de orden 6 es `rot1² = rot2`, `rot1∘rot2 = rot2∘rot1 = negP` y **`rot2² = negP∘rot1`**
(no `rot1`: con `ω³ = −1`), junto con `rot1³ = negP`:

```lean
theorem rot1_rot1 (p : Int × Int) : rot1 (rot1 p) = rot2 p
theorem rot1_rot2 (p : Int × Int) : rot1 (rot2 p) = negP p
theorem rot2_rot1 (p : Int × Int) : rot2 (rot1 p) = negP p
theorem rot2_rot2 (p : Int × Int) : rot2 (rot2 p) = negP (rot1 p)
```

Las seis imágenes de un par no nulo son distintas (`sexto_inyectiva`) y, si el testigo tiene segunda
coordenada par, exactamente las posiciones `0` y `3` (testigo y opuesto) vuelven a tener segunda
coordenada par (`segundas_impares`, `sexto_paridades`). Toda representación impar es una de las seis
imágenes de un testigo (`orbita_impar`); quedándose con las tres rotaciones que no cambian el signo
se obtiene una biyección `(testigo, k) ↦ rotK k testigo`, `k < 3`:

```lean
theorem orbita_rotaciones (m : Int) (hm : m % 2 = 1) (p : Int × Int)
    (hp : Q p.1 p.2 = m) :
    ∃ y : Int × Int, Q y.1 y.2 = m ∧ y.2 % 2 = 0 ∧
      ∃ k : Nat, k < 3 ∧ rotK k y = p
theorem rotK_inyectiva ... : k = j ∧ x = y
theorem biyeccion_multiplicidad (m : Int) (hm : m % 2 = 1) : ...
theorem ley_multiplicidad_impar (m : Int) (hm : m % 2 = 1) : ...
```

Esto es la ley `r_Q(m) = 3 r(m)` leída como biyección, sin cardinalidades.

**Tramo B: el coste de `pellFast` es exactamente `log₂ n + 1`.** `pasosPellFast` sigue el mismo
esquema `n → n/2` que `pellFast`, contando una llamada por nivel. Se prueba la doble cota
`n < 2^pasos(n) ≤ 2n` y de ahí la igualdad exacta:

```lean
theorem pasosPellFast_menor (n : Nat) : n < 2 ^ pasosPellFast n
theorem pasosPellFast_bound (n : Nat) (hn : 1 ≤ n) :
    2 ^ pasosPellFast n ≤ 2 * n
theorem pasosPellFast_eq_log2 (n : Nat) (hn : 1 ≤ n) :
    pasosPellFast n = n.log2 + 1
theorem pasosPellFast_itera (n : Nat) :
    Nat.repeat (fun m => m / 2) (pasosPellFast n) n = 0
```

`pasosPellFast_itera` es la cadena real de llamadas: la división por dos se aplica exactamente
`log₂ n + 1` veces hasta cero.

**Tramo C: `O(log log H)`.** La búsqueda binaria de `H62` se reescribe como programa `costeBuscarAux`
que gasta un nivel por paso. Se prueba que nunca supera su combustible y se instancia con
`log₂(log₂ H) + 1`:

```lean
theorem costeBuscarAux_le (P : Nat → Prop) [DecidablePred P] :
    ∀ fuel lo hi, costeBuscarAux P fuel lo hi ≤ fuel
theorem costeProfundidadRapida_le (H K : Int) :
    costeProfundidadRapida H K ≤ (H.toNat.log2).log2 + 1
theorem costeProfundidadRapida_cota (H K : Int) (k : Nat) (hH : 0 < H)
    (hk : H.toNat ≤ 2 ^ (2 ^ k)) : costeProfundidadRapida H K ≤ k + 1
theorem coste_global_log_log ... :
    costeProfundidadRapida H K ≤ k + 1 ∧ pasosPellFast H.toNat ≤ 2 ^ k + 1
```

**Auditoría.** `scripts/multiplicidad_eisenstein_coste_log_pell_h63.py --verificar` recalcula todo
con enteros exactos: `18 225` pares de coordenadas en `±67` con `18 225` comprobaciones de paridad,
`4 489` casos `4 | Q`, `500` enteros `m ≡ 2 (mod 4)` sin representación, `1 001` pares y `1 000`
impares con la ley `r_Q = r` / `r_Q = 3r`, `5 454` órbitas testigo-rotación y `200` inyectividades;
`5 001` valores de `pasosPellFast` hasta `n = 5 000`; `103 797` búsquedas y `103 797` profundidades
rápidas en `1 ≤ H, |K| ≤ 600`, con combustible máximo `4` y peor caso `4` pasos en `(256, −128)`.
La raya `H = 26 650 854 921 601` (la potencia de Pell `a₂₄`) tiene `45` bits, `45` pasos y
`k = 6`. Total: `571 565` comprobaciones, `0` fallos, `CONFIRMADA`.

El manifiesto vivo pasa a `PUBLICACION_H63.json` (`esquema = "publicacion-h63-v1"`): 68 módulos,
`1 186` teoremas y `112` artefactos. El módulo `MultiplicidadEisensteinYCosteLogPellH63.lean`
registra 64 teoremas, 9 definiciones, 0 `sorry`, 0 `native_decide`; `lake build` compila 138 jobs,
con el único warning preexistente de `CotizacionPell3ConoMatricialH52.lean:502`.

**Lo que `H63` NO cierra.** (i) La ley de multiplicidad se prueba como biyección explícita
`(testigo, k) ↦ rotK k testigo`, no como igualdad de cardinales finitos: no se introduce el número
`r(m)` como función contable. (ii) `pasosPellFast` cuenta niveles de recursión, no operaciones
atómicas: el coste `O(log n)` es en llamadas, no en tiempo de máquina. (iii) La cota
`O(log log H)` presupone `H ≤ 2^(2^k)`; no se prueba una cota asintótica uniforme en `H` para la
profundidad máxima. (iv) `Z[ω]` sigue modelado como pares de enteros con producto explícito.

## 76. `H64`: la cota `7/2`, el dominio fundamental de `μ = 2 + √3` y la obstrucción mod 3

`H61` cerró la efectividad de la profundidad con la cota gruesa `2ⁿ ≤ H`, y `H62` dejó el anillo de
conductor 2 como aritmética de pares. `H64` cierra tres piezas algebraicas en
`AsintoticaProfundidadYDominioFundamentalH64.lean`: 28 teoremas, 3 definiciones, 447 líneas, 0
`sorry`, 0 `native_decide`.

**Tramo A: la razón `7/2` es aguda.** Con `aₙ = (parMu n).1` y `bₙ = (parMu n).2`, la holgura
`razon n = 2bₙ − aₙ` satisface la recurrencia de dos pasos `razon (n+2) = 4·razon (n+1) − razon n`
(`parMu_dos_pasos`, `razon_paso`), es no negativa y no decreciente desde `n = 1`
(`razon_desde_uno`, `razon_no_negativa`, `razon_creciente`) y equivale a la razón:

```lean
theorem parMu_razon_siete_medios (n : Nat) (hn : 1 ≤ n) :
    7 * (parMu n).1 ≤ 2 * (parMu (n + 1)).1
theorem parMu_cota_siete_medios (n : Nat) (hn : 1 ≤ n) :
    2 * (7 : Int) ^ (n - 1) ≤ (2 : Int) ^ (n - 1) * (parMu n).1
```

Combinada con `aₙ ≤ H` (`caja_extrema_a` de H61) da la cota de la profundidad
`2·7^(n−1) ≤ 2^(n−1)·H` (`profundidad_cota_siete_medios`). Contra
`600·2^(m+5) < 2·7^(m+5)` (`seiscientos_dos_pow_menor`) se descarta `n ≥ 6`:

```lean
theorem profundidad_le_cinco_de_H_le_600 (H K : Int) (hH : 0 < H)
    (hH600 : H ≤ 600) (n : Nat) (h : EsProfundidad H K n) : n ≤ 5
theorem profundidad_saturada : EsProfundidad 362 (-209) 5
theorem profundidad_cinco_alcanzada :
    ∃ H K : Int, 0 < H ∧ H ≤ 600 ∧ EsProfundidad H K 5
```

La cota no es holgada: `(362, −209)` la satura (es `(a₅, −b₅)`).

**Tramo B: el dominio fundamental de `μ = 2 + √3`.** `reducirPaso (H, K) = (2H + 3K, H + 2K)` es la
multiplicación por `μ`; conserva la forma `H² − 3K²` y es invertible por `2 − √3`:

```lean
theorem reducirPaso_conserva_forma (H K : Int) :
    normaPar (reducirPaso H K).1 (reducirPaso H K).2 = normaPar H K
theorem reducirPaso_inversa_paso (H K : Int) :
    (2 * (reducirPaso H K).1 - 3 * (reducirPaso H K).2,
      2 * (reducirPaso H K).2 - (reducirPaso H K).1) = (H, K)
```

La iteración tiene fórmula cerrada `μᵏ (H, K) = (H·aₖ + 3K·bₖ, eval H K k)`
(`reducirIter_formula`, `reducirIter_snd`) y conserva la forma (`reducirIter_conserva_forma`). Con
`EsProfundidad H K n`, el representante `μ^(n−1) (H, K)` es el primero con `K ≥ 0` leído hacia atrás,
es decir, el único del dominio `H > 0`, `K < 0`, `H + 2K ≥ 0`:

```lean
theorem orbita_fundamental_dominio (H K : Int) (n : Nat) (hn : 1 ≤ n)
    (h : EsProfundidad H K n) :
    0 < (reducirIter (n - 1) (H, K)).1 ∧ (reducirIter (n - 1) (H, K)).2 < 0 ∧
    0 ≤ (reducirIter (n - 1) (H, K)).1 + 2 * (reducirIter (n - 1) (H, K)).2 ∧
    normaPar (reducirIter (n - 1) (H, K)).1 (reducirIter (n - 1) (H, K)).2 = normaPar H K
theorem orbita_fundamental_unica ... : m = n - 1
theorem dominio_fundamental_unico (H K : Int) (n : Nat) (hn : 1 ≤ n)
    (h : EsProfundidad H K n) : ∃ m, ... ∧ ∀ m', ... → m' = m
```

La unicidad usa `eval_nonneg_de_menores` (H61) hacia delante: si `m ≥ n` la evaluación ya es no
negativa, y si `m + 1 < n` todavía es negativa; sólo `m = n − 1` cae en el dominio.

**Tramo C: norma multiplicativa y obstrucción mod 3.** `normaO (u, v) = u² + 3v²` es la forma de
Eisenstein de `iota (u, v) = (u − v, 2v)` en `Z[ω]`, de donde la identidad de Euler–Brahmagupta:

```lean
theorem normaO_iota (p : Int × Int) : normaO p = Q (iota p).1 (iota p).2
theorem normaO_mul (p q : Int × Int) : normaO (mulO p q) = normaO p * normaO q
theorem sq_mod_tres_ne_dos (u : Int) : u * u % 3 ≠ 2
theorem normaO_mod_tres_ne_dos (z : Int × Int) : normaO z % 3 ≠ 2
```

`normaO` no toma nunca el valor `2 (mod 3)`: los primos `p ≡ 2 (mod 3)` son inertes en `Z[√−3]`.

**Auditoría.** `scripts/asintotica_profundidad_dominio_fundamental_h64.py --verificar` recalcula
todo con enteros exactos en el cono `1 ≤ H ≤ 600`, `−600 ≤ K ≤ −1`, `H²−3K² > 0`: `103 797` pares,
profundidades `{1: 90 000, 2: 12 771, 3: 960, 4: 63, 5: 3}`, máximo `5` en `(362, −209)`, y
`H_min(n) = aₙ` para `n = 1..12` (`2, 7, 26, 97, 362, 1 351, 5 042, 18 817, 70 226, 262 087,
978 122, 3 650 401`). La reducción al dominio produce `90 000` representantes con tamaños de órbita
`{1: 77 229, 2: 11 811, 3: 897, 4: 60, 5: 3}`, `103 797` dominios, formas y unicidades exactas. La
norma es multiplicativa en `400` pares, `6 001` cuadrados evitan el residuo `2` y `1 000` enteros
`m ≡ 2 (mod 3)` hasta `3 000` no tienen representación. Total: `4 280 698` comprobaciones, `0`
fallos, `CONFIRMADA`.

El manifiesto vivo pasa a `PUBLICACION_H64.json` (`esquema = "publicacion-h64-v1"`): 69 módulos,
`1 214` teoremas y `114` artefactos. El módulo registra 28 teoremas, 3 definiciones, 0 `sorry`,
0 `native_decide`; `lake build` compila 140 jobs, con el único warning preexistente de
`CotizacionPell3ConoMatricialH52.lean:502`.

**Lo que `H64` NO cierra.** (i) La cota `5` es uniforme sólo en la caja `H ≤ 600`; para `H` mayor el
auditor certifica `H_min(n) = aₙ`, pero no se enuncia una cota `⌈log₂ log_φ H⌉` general. (ii) El
dominio fundamental se prueba para pares con `EsProfundidad` finita, no para toda la órbita de
`(H, K)` en el retículo completo. (iii) La obstrucción mod 3 se demuestra para la norma, no para la
factorización única de `Z[√−3]` (que no es un DFU). (iv) `Z[√−3]` sigue modelado como pares de
enteros con producto explícito.

## 77. `H65`: prismas `Cₙ □ K₂`, la escalera de Pell y el dodecágono

`H64` cerró la cota `7/2`, el dominio fundamental de `μ = 2 + √3` y la obstrucción mod 3.
`H65` cierra la aritmética que comparten tres objetos que hasta ahora vivían separados —los
prismas `Cₙ □ K₂`, la escalera de Pell `cₘ` y el laplaciano del dodecágono— y, de paso, **refuta
las fórmulas de grupo que Gemini había propuesto**: no como conjetura, sino como teorema con
contraejemplo exacto. El módulo `PrismasDodecagonalH65.lean` tiene 34 teoremas, 22 definiciones,
420 líneas, 0 `sorry`, 0 `native_decide`.

**Tramo A: la matriz de transferencia es una unidad de Pell.** Con `T = [[2,3],[1,2]]`:

```lean
theorem potM_eq (n : Nat) :
    potM n = ((parMu n).1, 3 * (parMu n).2, (parMu n).2, (parMu n).1)
theorem TM_det : detM TM = 1
theorem TM_traza : trazaM TM = 4
theorem TM_cayley : subM (mulM TM TM) (escM 4 TM) = (-1, 0, 0, -1)
theorem detM_mul (A B : Int × Int × Int × Int) :
    detM (mulM A B) = detM A * detM B
```
`T` es la multiplicación por `μ = 2 + √3`; sus valores propios son `μ` y `μ⁻¹`, la misma
cuadrática `x² − 4x + 1` de `H64` (`mu_raiz_cuadratica`). Junto con `potM_dos_pasos` esto da la
forma cerrada `Tᵏ = [[aₖ, 3bₖ],[bₖ, aₖ]]` y las identidades de Pell:

```lean
theorem escalera_eq_salto (m : Nat) :
    escalera m = (parMu (m + 1)).1 - (parMu m).1
theorem a_doble_menos_uno (m : Nat) :
    (parMu (2 * m)).1 - 1 = 6 * ((parMu m).2 * (parMu m).2)
theorem a_impar_menos_uno (m : Nat) :
    (parMu (2 * m + 1)).1 - 1 = escalera m * escalera m
theorem b_doble (m : Nat) :
    (parMu (2 * m)).2 = 2 * (parMu m).1 * (parMu m).2
```

**Tramo B: el orden del grupo crítico del prisma.** El número de árboles generadores de
`Cₙ □ K₂` es `τ(n) = n·(aₙ − 1)`, y las dos leyes de paridad lo hacen computable en `O(log n)`:

```lean
theorem ordenPrisma_par (m : Nat) :
    ordenPrisma (2 * m) = 12 * (m : Int) * ((parMu m).2 * (parMu m).2)
theorem ordenPrisma_impar (m : Nat) :
    ordenPrisma (2 * m + 1) =
      (2 * (m : Int) + 1) * (escalera m * escalera m)
```

Casos decididos en el kernel: `τ(3) = 75`, `τ(4) = 384`, `τ(5) = 1805 = 5·19²`,
`τ(6) = 8 100`, `τ(7) = 35 287`. El caso `n = 2` es degenerado: `C₂ □ K₂ = C₄` y `τ(2) = 4 ≠ 12`
(la arista doble colapsa); el auditor lo registra como anomalía explícita.

**Tramo C: las formas de Gemini son falsas, y se demuestra cuándo.** La forma impar
`Z/cₘ ⊕ Z/(n·cₘ)` vale **si y solo si** `gcd(cₘ, n) = 1`; falla en `n = 15` porque
`c₇ = 13 775` es múltiplo de `5`. La forma par `Z/m ⊕ Z/(2bₘ) ⊕ Z/(6bₘ)` vale **si y solo si**
`4 | n`; falla en `n = 6, 10, 14, 18, 22, 26, 30` y acierta en `4, 8, 12, 16, 20, 24, 28, 32`.
En vez de invocar teoría de grupos abstracta, el módulo usa el **rango de torsión prima**
`cuentaDivisores d xs` (cuántas entradas son divisibles por `d`), que distingue grupos sin
necesidad de isomorfismo:

```lean
theorem contraejemplo_quince :
    cuentaDivisores 5 [5, 13775, 41325] = 3 ∧
    cuentaDivisores 5 [13775, 15 * 13775 / 5] = 2
theorem contraejemplo_seis :
    cuentaDivisores 2 [3, 15, 180] = 1 ∧
    cuentaDivisores 2 [3, 2 * (parMu 3).2, 6 * (parMu 3).2] = 2
theorem contraejemplo_diez :
    ¬ ((5 : Int) ∣ 2 * (parMu 5).2) ∧
    ordenPrisma 10 = (parMu 5).2 * (12 * 5 * (parMu 5).2)
```

**Tramo D: el dodecágono.** El polinomio característico entero de `L(C₁₂)` se factoriza
exactamente como `x (x−4) (x−3)² (x−2)² (x−1)² (x²−4x+1)²`; el factor `x² − 4x + 1` de `μ`
aparece con multiplicidad 2 (`dodecagono_factor`, `dodecagono_cociente`). La adyacencia anula
`x⁷ − 8x⁵ + 19x³ − 12x`, y componer con `x = 2 − y` recupera el mínimo del laplaciano salvo signo:
el factor de `μ` reaparece porque `2 − μ = μ⁻¹` es la otra raíz de la misma cuadrática
(`sustitucion_adyacencia`, `caracteristico_por_minimo`).

**Tramo E: escisión de `−3`.** `x² + 3 = 0` tiene dos rayos isótropos mod `p` si `p ≡ 1 (mod 3)`,
ninguno si `p ≡ 2 (mod 3)`, y uno solo en la rama `p = 3` (`escision_pequenos`,
`escision_clase_uno`, `inertes_clase_dos`). `H64` sólo tenía el caso inerte; `H65` demuestra el
caso escindido para los primos pequeños y el auditor lo certifica hasta `p = 2000`.

**Auditoría.** `scripts/prismas_dodecagonal_h65.py --verificar` recalcula todo con enteros
exactos y `Fraction` (sin `float`, sin red): forma normal de Smith exacta del laplaciano reducido
para `n = 3..32` (con control cruzado por dos implementaciones independientes en `n ≤ 12` y por el
determinante de Bareiss en los 30 prismas), órdenes `τ` para `n ≤ 96`, la escalera de Pell hasta
`96`, la factorización del dodecágono y la escisión de `−3` en los `302` primos hasta `2000`.
Resultado: `1 174` comprobaciones, `0` fallos, `CONFIRMADA`. Los grupos exactos quedan en
`EVIDENCIA_PRISMAS_DODECAGONAL_H65.json`; los contraejemplos de Gemini son `n = 6, 10, 14, 18,
22, 26, 30` (par) y `n = 15` (impar).

El manifiesto vivo pasa a `PUBLICACION_H65.json` (`esquema = "publicacion-h65-v1"`): 70 módulos,
`1 248` teoremas y `116` artefactos. `lake build` compila 142 jobs sin warnings nuevos.

**Lo que `H65` NO cierra.** (i) La forma normal de Smith completa y el teorema del árbol siguen
fuera del kernel: el módulo demuestra las leyes de orden y los contraejemplos por `decide`, pero
la igualdad de grupos se certifica en el JSON, no en Lean. (ii) La ley `4 | n` para la forma par y
`gcd(cₘ, n) = 1` para la impar se verifican hasta `n = 32`; no se enuncian como teorema general.
(iii) La reciprocidad cuadrática (la ley `−3 ≡ □` para todo primo) queda como certificado
computacional finito. (iv) El análisis de «geometría sagrada» —`Q(ζ₁₂)` con sus tres subcuerpos
cuadráticos `Q(√3)`, `Q(i)`, `Q(√−3)`— se documenta como analogía estructural, no como teorema.

## 78. `H66`: la ley de tres sumandos, las paridades de `bₘ` y la escalera dorada del antiprisma

`H65` refutó dos formas de grupo concretas (`n = 15` y `n = 6`) pero dejó sin demostrar *por qué*
fallaban y sin explorar el antiprisma. `H66` sube esa razón al kernel, corrige la lista de
resonancias que se había propuesto y abre un frente nuevo: la sucesión de Fibonacci `F₂ₙ` como
escalera del antiprisma. El módulo `LeyTresSumandosAntiprismaH66.lean` tiene 38 teoremas,
3 definiciones, 288 líneas, 0 `sorry`, 0 `native_decide`.

**Tramo A: la obstrucción general, no el caso particular.** Si un primo `p` divide a la vez a `c` y
a `n`, el grupo real `Z/c ⊕ Z/c ⊕ Z/n` tiene `p`-rango 3, mientras que la forma colapsada
`Z/c ⊕ Z/(n·c)` tiene `p`-rango 2. Eso es todo el contenido de la refutación, y no depende de
teoría de grupos abstracta: se cuenta con `cuentaDivisores`:

```lean
theorem rango_primo_comun (p c n : Int) (hc : p ∣ c) (hn : p ∣ n) :
    cuentaDivisores p [c, c, n] = 3 ∧
    cuentaDivisores p [c, n * c] = 2
```

De ahí `refuta_quince` (`p = 5`, `c₇ = 13 775`, `n = 15`) y, en el régimen par, `dos_rango_par`:
si `n = 2m` con `m` impar, `[bₘ, bₘ, 12m]` tiene 2-rango 1 y `[m, 2bₘ, 6bₘ]` tiene 2-rango 2. El
`n = 6` de `H65` era el primer caso de una familia infinita, no una excepción.

**Tramo B: paridades y filtros.** Las tres paridades son exactas y se demuestran por inducción
con `omega`:

```lean
theorem paridad_parMu (m : Nat) :
    (parMu m).1 % 2 = (1 - (m : Int)) % 2 ∧
    (parMu m).2 % 2 = (m : Int) % 2
theorem escalera_impar (m : Nat) : escalera m % 2 = 1
theorem tres_dvide_par (m : Nat) : (3 : Int) ∣ (parMu (2 * m)).1 - 1
```

`bₘ` tiene la paridad de `m`, `aₘ` la contraria y `cₘ` es siempre impar. Esto cierra el filtro
`4 | n` (`cuatro_dv_filtro`: `4 | n` syss `bₘ` es par) y el factor `3` de `τ(2m) = 12m·bₘ²`.

**Tramo C: la ley de tres sumandos, con el orden correcto.** La SNF de `Z/c ⊕ Z/c ⊕ Z/n` es
`Z/g ⊕ Z/c ⊕ Z/l` con `g = gcd(c, n)` y `l = lcm(c, n)`; el orden se conserva porque
`g·c·l = c²·n` (`tres_sumandos_orden`) y la cadena `g | c | l` es la de Smith
(`tres_sumandos_cadena`). El auditor compara esta predicción con la SNF del laplaciano reducido
para `n = 3..64`: 62 prismas, 0 fallos.

La lista de resonancias (`gcd(cₘ, n) > 1`) es la corrección importante. Hasta `n = 201` son
**`15, 45, 75, 95, 105, 135, 165, 195`**, y no `21, 33, 35, 51, 55, 63`, que son coprimos:

```lean
theorem quince_resuena      : Int.gcd (escalera 7) 15 = 5  := by decide
theorem cuarenta_y_cinco_resuena : Int.gcd (escalera 22) 45 = 5 := by decide
theorem veintiuno_no_resuena : Int.gcd (escalera 10) 21 = 1 := by decide
theorem sesenta_y_tres_no_resuena : Int.gcd (escalera 31) 63 = 1 := by decide
```

`n = 75` es una resonancia cuadrática: `c₃₇ = 25 · 79 355 681 557 636 884 004 849`, de modo que
`g = 25` y el tercer factor es `Z/25`; `n = 95` estrena el primo `19` (`g = 19`). Las ocho
resonancias quedan certificadas en el JSON hasta `n = 201`.

**Tramo D: el antiprisma y la escalera dorada.** El antiprisma `A_n` tiene `2n` vértices, `4n`
aristas y es 4-regular. Su número de árboles generadores es

```
τ(A_n) = 2n · F₂ₙ²
```

y el auditor lo comprueba por el determinante de Bareiss del laplaciano reducido para
`n = 3..40` (0 fallos): `τ(A₃) = 384`, `τ(A₄) = 3 528`, `τ(A₅) = 30 250`, `τ(A₆) = 248 832`,
`τ(A₇) = 1 989 806`, `τ(A₈) = 15 586 704`. La SNF exacta se calcula para `n = 3..12`
(`A₃ = [2,8,24]`, `A₄ = [21,168]`, `A₅ = [5,55,110]`, `A₆ = [12,144,144]`, `A₇ = [377,5278]`,
`A₈ = [987,15792]`, …), con cadena y producto iguales a `τ`.

La escalera `Gₙ = F₂ₙ` obedece a `x² − 3x + 1`, la cuadrática de `φ² = (3 + √5)/2`:

```lean
theorem dorado_rec (n : Nat) :
    dorado (n + 2) = 3 * dorado (n + 1) - dorado n
theorem antiprisma_valores :
    ordenAntiprisma 3 = 384 ∧ … ∧ ordenAntiprisma 8 = 15586704
```

**La corrección del mecanismo.** `x² − 3x + 1` es la recurrencia de la *sucesión*, no un factor
del espectro. El auditor calcula el característico entero de `L(A_n)` y divide por `x² − 3x + 1`
para `n = 3..8`: el resto nunca es cero. Por ejemplo, `L(A₅)` tiene característico
`x(x−5)⁴(x−4)(x²−8x+11)²`. El `φ` gobierna el crecimiento de `τ(A_n)`, no los valores propios del
laplaciano; leerlo como «geometría sagrada del espectro» es falso, y `H66` lo deja como
contraejemplo exacto.

**Lectura conceptual: grados de libertad y subcuerpos.** `Q(ζ₁₂) = Q(i, √3)` tiene grupo de Galois
`(Z/2)²` y exactamente tres subcuerpos cuadráticos, que separan un grado de libertad continuo de
dos filtros de torsión:

* `Q(√3)`, discriminante `+12`, rango de unidades 1: la unidad `μ = 2 + √3` da la escalera de Pell
  y la entropía `log μ` del prisma. Es la dirección hiperbólica.
* `Q(i)`, discriminante `−4`, rango 0: el primo 2 ramifica y produce el filtro `4 | n`; `bₘ`
  par syss `m` par es exactamente ese corte.
* `Q(√−3)`, discriminante `−3`, rango 0: el primo 3 ramifica y explica el factor `3` de
  `τ(2m) = 12m·bₘ²`.

El antiprisma cambia de cuerpo real: pasa de `Q(√3)` a `Q(√5)`, con unidad `φ`. La forma de las
dos leyes es la misma —un factor lineal por el cuadrado de una escalera—
`τ(2m+1) = n·cₘ²`, `τ(Aₙ) = 2n·F₂ₙ²`, pero las escaleras viven en cuerpos distintos. En `C₁₂` el
factor de `μ` sí entra en el espectro (`2 − μ = μ⁻¹` es un valor propio del ciclo); en `A_n` no
entra ningún valor propio en `Q(√5)`. La analogía real/imaginaría ↔ hiperbólico/elíptico es
estructural, no un teorema.

**Auditoría.** `scripts/prismas_h66.py --verificar` recalcula con enteros exactos, sin `float` y
sin red: SNF del prisma para `n = 3..64` (62 grupos, cadena, producto y orden `g·c·l = c²n`),
resonancias hasta `n = 201`, paridades hasta `m = 300` (`bₘ`, `aₘ`, `cₘ` y `3 | a₂ₘ − 1`),
`τ(A_n)` por Bareiss para `n = 3..40`, SNF del antiprisma para `n = 3..12` y el característico de
`L(A_n)` para `n = 3..8`. Total: **1 540 comprobaciones, 0 fallos, `CONFIRMADA`**, en
`EVIDENCIA_PRISMAS_H66.json`.

El manifiesto vivo pasa a `PUBLICACION_H66.json` (`esquema = "publicacion-h66-v1"`), con el
recuento de módulos, teoremas y artefactos y los hashes de los archivos sellados.

**Lo que `H66` NO cierra.** (i) La forma normal de Smith general, el isomorfismo de grupos y el
teorema del árbol siguen fuera del kernel: Lean demuestra la obstrucción por rango y los casos
`decide`, pero la igualdad de grupos se certifica en el JSON. (ii) La ley de tres sumandos se
verifica hasta `n = 64`, no como teorema general. (iii) La lista de resonancias se certifica hasta
`n = 201`; no se caracterizan los primos `p` para los que `p | cₘ` y `p | 2m+1`, que es una
pregunta de reciprocidad cuadrática en `Q(√3)`. (iv) `τ(A_n) = 2n·F₂ₙ²` se verifica hasta
`n = 40`; no se enuncia como teorema general del antiprisma. (v) La lectura por subcuerpos de
`Q(ζ₁₂)` y la analogía con `Q(√5)` son interpretación estructural, no teoremas.

## 79. `H67`: la clase cero de la escalera, las resonancias y la reciprocidad que falla

`H66` dejó explícita una deuda: su última sección dice que «no se caracterizan los primos `p` para
los que `p | cₘ` y `p | 2m+1`, que es una pregunta de reciprocidad cuadrática en `Q(√3)`». `H67`
cierra la parte algebraica exacta de esa deuda y, de paso, refuta la respuesta fácil. El módulo
`ReciprocidadResonanciasH67.lean` tiene 37 teoremas, 1 definición, 370 líneas, 0 `sorry`,
0 `native_decide`.

**Tramo A: un cero es un periodo impar.** Con `M = [[2,3],[1,2]]`, `Mⁿ = [[aₙ, 3bₙ],[bₙ, aₙ]]` y
`cₘ = bₘ₊₁ + bₘ`, la identidad que lo une todo es

```lean
theorem b_impar_eq (m : Nat) :
    (parMu (2 * m + 1)).2 = escalera m * ((parMu m).1 + (parMu m).2)
```

Junto con `a₂ₘ₊₁ − 1 = cₘ²` (ya en `H65`) da el puente: si `p | cₘ`, entonces `p | a₂ₘ₊₁ − 1` y
`p | b₂ₘ₊₁`, es decir, `2m+1` es un periodo de `μ = 2 + √3` módulo `p`
(`cero_es_periodo`). Un cero de la escalera **es** un periodo impar. Esto explica por qué la
paridad del periodo es el invariante correcto: un periodo impar no se parte en dos.

**Tramo B: reducción al periodo y ley de resonancia.** Si `T` es periodo (`p | a_T − 1` y
`p | b_T`), la escalera es `T`-periódica módulo `p` (`escalera_suma`), de modo que la clase cero
solo depende de `m mod T`:

```lean
theorem periodo_reduce (p T m : Nat) (hp : EsPeriodo p T) :
    ((p : Int) ∣ escalera m ↔ (p : Int) ∣ escalera (m % T))
theorem cero_clase (p T r : Nat) (hp : EsPeriodo p T) (hT : 0 < T)
    (h : ∀ j : Fin T, ((p : Int) ∣ escalera j.val ↔ j.val = r)) :
    ∀ m, ((p : Int) ∣ escalera m ↔ m % T = r)
```

Con la clase cero única en `m = (T−1)/2 (mod T)`, escribir `m = (T−1)/2 + kT` da
`n = 2m+1 = T(1+2k)`, y `p | n` fuerza `n = pT(1+2j)`, o sea `n = pT (mod 2pT)`. La dirección
universal sube al kernel (`resonancia_familia`: la progresión entera `m + Tpj` vuelve a resonar);
la exhaustividad se certifica en el JSON.

**Tramo C: la reciprocidad que falla.** El lema tentador «`T` impar ⟺ `(6/p) = +1`» es **falso**.
La implicación necesaria sí vale: los 266 primos `< 6000` con periodo impar cumplen `(6/p) = +1`
y por tanto `p ≡ 1, 5, 19, 23 (mod 24)`; pero hay 124 primos `< 6000` con `(6/p) = +1` y periodo
par (`67, 73, 97, 139, 193, …`). La paridad de `T` no es un carácter cuadrático: es una condición
2-ádica superior (el orden de `μ = β²`, `β = (√2+√6)/2`), y los tres subcuerpos de `Q(ζ₂₄)`
controlan solo el «mod 2». La refutación queda como dato exacto, no como teorema: `H67` no
demuestra lo que es falso.

**Tramo D: certificados `decide`.** Ocho primos con periodo impar y clase cero única
(`5: 3, r=1`; `19: 5, r=2`; `23: 11, r=5`; `29: 15, r=7`; `43: 11, r=5`; `47: 23, r=11`;
`53: 9, r=4`; `71: 7, r=3`) y tres inertes de periodo par sin cero (`7: 8`; `11: 10`; `13: 12`)
son `decide` sobre enteros exactos. El `2` nunca divide a la escalera porque `cₘ` es impar
(`dos_no_divide`).

**Auditoría.** `scripts/resonancias_h67.py --verificar` recalcula con enteros exactos, sin `float`
y sin red: orden exacto de `M` en `GL₂(F_p)` para los 781 primos `5 ≤ p < 6000` —con certificado
de minimalidad `M^(T/q) ≠ 1` para cada primo `q | T`—, clase cero por periodo completo, los 266
periodos impares, los 124 contraejemplos, la ley mod 24 y 48, las 4 247 resonancias impares hasta
`n = 100 000` contra la progresión `n = pT (mod 2pT)`, y la tabla de primos `≤ 100`. Total:
**53 453 comprobaciones, 0 fallos, `CONFIRMADA`**, en `EVIDENCIA_RESONANCIAS_H67.json`.

**Lo que `H67` NO cierra.** (i) La minimalidad del orden se certifica primo a primo, no como
teorema de reciprocidad cuadrática. (ii) La exhaustividad de la progresión se verifica hasta
`n = 100 000`. (iii) La ley `T` impar ⟹ `(6/p) = +1` es necesaria pero no suficiente; no se
caracteriza la paridad de `T` por un carácter, y el auditor demuestra que esa caracterización no
puede existir con los tres caracteres cuadráticos. (iv) `p | cₘ² ⟹ p | cₘ` requiere primalidad y
no está en el kernel: se certifica por primo.

## 80. `H68`: la ley 2-ádica de la paridad y la media vuelta universal

`H67` cerró con un resultado negativo: la paridad de `T_p` no es un carácter cuadrático, porque los
tres subcuerpos de `Q(ζ₂₄)` solo controlan el «mod 2». `H68` convierte ese «no» en una ley positiva
y por capas, y encuentra su origen estructural. El módulo `Paridad2AdicaH68.lean` tiene 55 teoremas,
1 definición, 358 líneas, 0 `sorry`, 0 `native_decide`.

**Tramo A: la raíz escalada de `μ`.** La matriz `R = [[1,3],[1,1]]` representa `1 + √3` y cumple,
en `M₂(Z)`,

```lean
theorem parR_cuadrado :
    mulPar parR parR = (2 * (parMu 1).1, 2 * (parMu 1).2)
theorem potR_doble (n : Nat) :
    potPar parR (2 * n) = (2 ^ n * (parMu n).1, 2 ^ n * (parMu n).2)
```

esto es, `R² = 2M` y `R^(2k) = 2^k μ^k`, con `norma(R) = −2`. La raíz escalada duplica el exponente
y saca un factor `2^k`: ahí está el origen del carácter `(6/p)`, que es el signo del cuadrado de
`1 + √3` módulo `p`.

**Tramo B: la media vuelta universal.** Con `n = p − (3/p)` (la ventana de orden), la media vuelta
de `μ` es exactamente el carácter `(6/p)`:

    M^(n/2) ≡ (6/p) · I   (mod p).

El auditor lo verifica sin fallos para los 25 995 primos `5 ≤ p < 3·10⁵`: 12 965 con `+I` y 13 030
con `−I`. El signo de la media vuelta **es** `(6/p)`; no hay más información de signo.

**Tramo C: el criterio 2-ádico (en el kernel).** Si `n = 2^s u` con `u` impar y `T` es el periodo
mínimo de `M` módulo `p`, la paridad de `T` la decide la parte impar de la ventana:

```lean
theorem periodo_dvd (p T n : Nat) (hT : 0 < T) (hper : EsPeriodo p T)
    (hmin : ∀ d : Nat, 0 < d → d < T → ¬ EsPeriodo p d) (hn : EsPeriodo p n) : T ∣ n
theorem periodo_impar_iff ... : T % 2 = 1 ↔ EsPeriodo p u
```

El primero es el algoritmo de la división: si el resto `n % T` no fuera cero, sería un periodo
`0 < n % T < T`, contra la minimalidad. El segundo combina eso con la coprimalidad `Nat.Coprime T 2`
(`gcd_two_of_odd`, vía `Nat.gcd_rec`) para bajar de `T | 2^s u` a `T | u`. El caso `s = 1` se
especializa en `periodo_impar_iff_doble`. **Criterio:** `T` impar ⟺ `M^u = I (mod p)`; verificado en
25 995 / 25 995 primos `< 3·10⁵`, con 8 662 periodos impares y 17 333 pares.

**Tramo D: las capas.** La ley fina escinde la paridad por la valuación `s = v₂(n)`:

* `(6/p) = −1` ⟹ `v₂(T_p) = s` (13 030 casos, 0 fallos);
* `(6/p) = +1` ⟹ `v₂(T_p) ≤ s − 1` (12 965 casos, 0 fallos);
* en la capa `s = 1` es exacto: `T_p` impar ⟺ `(6/p) = +1`.

La ley refinada, falsable y de tipo Chebotarev, es `P(T_p impar | s, (6/p)=+1) = 2^{−(s−1)}`. La
tabla de capas hasta `10⁶` (78 496 primos, 26 216 de periodo impar) la confirma con nitidez:

| `s` | primos | `T_p` impar | `P(T impar \| s)` | modelo `2^{−s}` | `χ₆=+1` | impar con `χ₆=+1` | modelo `2^{−(s−1)}` |
|---|---|---|---|---|---|---|---|
| 1 | 39 265 | 19 636 | 0,5000 | 1/2 | 19 636 | 19 636 | 1 |
| 2 | 19 675 | 4 940 | 0,2511 | 1/4 | 9 843 | 4 940 | 1/2 |
| 3 | 9 798 | 1 219 | 0,1244 | 1/8 | 4 888 | 1 219 | 1/4 |
| 4 | 4 873 | 312 | 0,0640 | 1/16 | 2 411 | 312 | 1/8 |
| 5 | 2 400 | 80 | 0,0333 | 1/32 | 1 191 | 80 | 1/16 |
| 6 | 1 254 | 22 | 0,0175 | 1/64 | 621 | 22 | 1/32 |
| 7 | 614 | 5 | 0,0081 | 1/128 | 319 | 5 | 1/64 |
| 8 | 305 | 1 | 0,0033 | 1/256 | 153 | 1 | 1/128 |

Como `P((6/p)=+1 | s) = 1/2`, se sigue `P(T_p impar | s) = 2^{−s}`, y sumando capas
`Σ_{s≥1} 4^{−s} = 1/3`. La distribución completa de `v₂(T_p)` es
`P(v₂(T)=0) = 1/3`, `P(v₂(T)=j) = (2/3)·2^{−j}` (`j ≥ 1`): medidas 0,3340, 0,3335, 0,1663, 0,0829,
0,0414 para `j = 0..4`, frente a 1/3, 1/3, 1/6, 1/12, 1/24. El auditor cierra **exactamente** las
dos series con `Fraction`, sin `float`: el modelo de distribución suma
`786 431/786 432 + 1/786 432 = 1`, y la suma de capas `4^{−s}` da
`91 625 968 981/274 877 906 944 + 1/824 633 720 832 = 1/3`.

**Tramo E: certificados `decide`.** Nueve `decide` sobre enteros exactos cruzan las dos paridades y
las primeras capas: `(5, 23)` con `s = 1` y `T` impar; `(19, 43)` con `s = 2` y `T` impar —donde la
ley refinada permite período impar en `s ≥ 2`—; `(11, 17)` y `(7)` con `T` par; y `(73, 97)` con
`s = 3, 5` y `T` par. Todos aplican `periodo_impar_iff` / `periodo_impar_iff_doble` sobre la
minimalidad finita `∀ d : Fin T, 0 < d → ¬ EsPeriodo p d` (`min_bounded_of_fin`).

**Auditoría.** `scripts/paridad_2adica_h68.py --verificar` recalcula desde cero, con enteros exactos
y sin red: la identidad `R² = 2M` y `R^(2k) = 2^k μ^k`; la media vuelta universal para 25 995
primos `< 3·10⁵`; el criterio 2-ádico; la tabla de capas y la distribución hasta `10⁶` (78 496
primos); y el contraste con los 9 `decide`. Total: **209 008 comprobaciones, 0 fallos,
`CONFIRMADA`**, en `EVIDENCIA_PARIDAD_2ADICA_H68.json`; el manifiesto vivo es `PUBLICACION_H68.json`.

**Lo que `H68` NO cierra.** (i) La ley de densidad `P(v₂(T)=j)` es de tipo Artin–Hooley y se presenta
como **entrada falsable** verificada hasta `10⁶`, no como teorema del kernel; la suma a `1/3` sí es
rigurosa por dominación de la cola `Σ_{s>S} 2^{−s} = 2^{−S} → 0`. (ii) La media vuelta universal se
certifica hasta `3·10⁵`, no como teorema de reciprocidad. (iii) `periodo_dvd` supone la minimalidad
como hipótesis; su instanciación es finita y `decide`. Lo que sí es teorema: la raíz escalada
`R² = 2M`, el cierre de periodos (suma, múltiplo, resta), `periodo_dvd`, el criterio 2-ádico y su
caso `s = 1`, todos en el kernel sin `sorry`.

## 81. `H69`: la torre de Kummer 2-ádica y la transparencia impar

`H68` dejó la paridad como una ley por capas y el signo de la media vuelta como carácter. `H69` sube
un piso: determina la **valuación** `v₂(T_p)` completa, la desacopla de la parte impar y encuentra que
la coordenada 2-ádica y la `ℓ`-ádica no se hablan. El módulo `TorreKummerH69.lean` tiene 12 teoremas,
336 líneas, 0 `sorry`, 0 `native_decide`.

**Tramo A: la cota y la saturación, ahora en el kernel.** `H68` certificaba las dos capas con una
tabla y nueve `decide`. `H69` las demuestra para todo primo con la única hipótesis de minimalidad:

```lean
theorem cota_chi6_mas ... (hperH : EsPeriodo p (2 ^ (s - 1) * u)) : ¬ 2 ^ s ∣ T
theorem valuacion_dos_saturada ... (hno : ¬ EsPeriodo p (2 ^ (s - 1) * u)) :
    2 ^ s ∣ T ∧ ¬ 2 ^ (s + 1) ∣ T
```

La cota es un argumento de **diferencia de periodos**: si `2^s | T`, entonces `T = 2^s k` con `k | u`
impar y `u = k v` con `v` impar. Escribiendo `v = 2m + 1`, la identidad

    n/2 = 2^(s−1) u = T·m + 2^(s−1)·k

exhibe `2^(s−1) k` como diferencia de dos periodos, positivo y estrictamente menor que `T`; contra la
minimalidad. La saturación va por el otro lado con `dvd_half_of_odd`: si `T | 2^(s+1) u` con `u`
impar y `2^(s+1) ∤ T`, induciendo sobre `s` y partiendo `T` en par/impar se baja a `T | 2^s u`, y de
ahí `n/2` sería periodo. Juntas: `χ₆ = −1 ⟹ v₂(T_p) = s` **es teorema**, no tabla. El lema
`coprime_mul_dvd_iff` (`a b | T ⟺ a | T ∧ b | T` para `a, b` coprimos) transporta la dicotomía a
cualquier factorización coprima de `n`.

**Tramo B: la ley del elemento uniforme.** Dentro de una capa `s` con `χ₆ = +1` el modelo es

    P(v₂(T_p) = 0) = 2^{−(s−1)},   P(v₂(T_p) = j) = 2^{j−s}   (1 ≤ j ≤ s−1),

y no es un ajuste: es la ley de un **elemento uniforme del 2-grupo cíclico de orden `2^s`**,
condicionada a `j ≤ s−1`. En un cíclico de orden `2^s` hay `φ(2^j) = 2^{j−1}` elementos de orden
exacto `2^j` (`j ≥ 1`) y uno de orden `1`, luego `P(j) = 2^{j−1−s}` y `P(j=0) = 2^{−s}`; la masa de
`j = s` vale exactamente `2^{s−1−s} = 1/2`, que **es** la capa `χ₆ = −1`. Condicionar a `χ₆ = +1`
renormaliza por `1/(1 − 1/2) = 2` y produce la ley de arriba. El modelo cierra en `1` exactamente en
las 15 capas con `χ₆ = +1` (`s = 1..14, 18`). El contraste, celda a celda y con `z²` exacto, da 37
celdas probadas y `max z² = 338/147` (`|z| ≈ 1,52`). Ilustración:

| `s` | primos | `j = 0` | `j = 1` | `j = 2` | `j = s−1` |
|---|---|---|---|---|---|
| 3 | 4 888 | 0,2494 (1/4) | 0,2529 (1/4) | 0,4977 (1/2) | — |
| 4 | 2 411 | 0,1294 (1/8) | 0,1261 (1/8) | 0,2476 (1/4) | 0,4969 (1/2) |
| 5 | 1 191 | 0,0672 (1/16) | 0,0705 (1/16) | 0,1184 (1/8) | 0,4962 (1/2) |

Los 39 285 primos con `χ₆ = −1` están **todos** saturados (`v₂(T_p) = s`, 0 excepciones); los 39 211
con `χ₆ = +1` caen siempre en `j ≤ s−1`. La media `P(T_p impar) = 26 216/78 496 = 3277/9812` reproduce
el `1/3` de `H68`.

**Tramo C: transparencia impar.** Para `ℓ` impar la 2-torre no ve a `ℓ`:

    P(ℓ | T_p) = ℓ/(ℓ² − 1),        P(v_ℓ(T_p) = r) = ℓ^{1−r}/(ℓ + 1),
    P(ℓ | T_p | ℓ | n) = ℓ/(ℓ + 1),  P(v_ℓ(T_p) = r | ℓ | n) = (ℓ−1) ℓ^{1−r}/(ℓ + 1).

La derivación es la misma ley uniforme, ahora en la parte `ℓ`: condicionando a `ℓ | n`, la valuación
`a = v_ℓ(n)` es geométrica, `P(a) = (ℓ−1) ℓ^{−a}`; si `T` es uniforme entre los divisores de `n`,
`P(v_ℓ(T) = r | a) = (ℓ−1) ℓ^{r−1}/ℓ^a`; promediar sobre `a` da la ley de niveles, y sumar sobre `r`
da `ℓ/(ℓ+1)`. Como `P(ℓ | n) = 1/(ℓ−1)`, se recupera la marginal `ℓ/(ℓ²−1)`. El contraste:

| `ℓ` | `P(ℓ \| T)` | modelo | `z²` | `P(ℓ \| T \| ℓ \| n)` | modelo | `z²` |
|---|---|---|---|---|---|---|
| 3 | 3 673/9 812 | 3/8 | 5 408/36 795 | 29 384/39 175 | 3/4 | 121/117 525 |
| 5 | 16 355/78 496 | 5/24 | 10/46 607 | 16 355/19 588 | 5/6 | 1 805/4 897 |
| 7 | 11 462/78 496 | 7/48 | 1 408/64 001 | 11 462/13 004 | 7/8 | 111 556/22 757 |

Los niveles de `ℓ = 3` (`r = 1..5`: 0,2498, 0,0827, 0,0281, 0,0093, 0,0029) siguen `1/4, 1/12, 1/36,
1/108, 1/324`. La ley de niveles de los borradores, `(ℓ−1)/ℓ^{2r}`, **no normaliza**: suma `1/(ℓ+1)`
—`1/4, 1/6, 1/8` para `ℓ = 3, 5, 7`— y no `ℓ/(ℓ²−1)` —`3/8, 5/24, 7/48`—. El certificado deja las dos
sumas exactas: `96 855 122/387 420 489 = 1/4`, `1 017 252 604/6 103 515 625 = 1/6`,
`35 309 406/282 475 249 = 1/8`. La truncación del modelo correcto en `r ≤ 9, 7, 5` da
`9 841/26 244`, `19 531/93 750`, `2 801/19 208`, todas por debajo de su límite.

**Tramo D: la celda no es una clase mod 24.** Para `s ≥ 2` la celda `(s, χ₆)` fija `p mod 24` —una
clase— y con ello `p mod 3`; para `s = 1` deja **dos** clases. Si `m` de las `k` clases cumplen
`3 | n`, el modelo exacto es `P(3 | T_p | s, χ₆) = (3/4)(m/k)`, porque en las clases con `3 | n` vale
`P(3 | T | 3 | n) = 3/4` y en las otras `3 ∤ T` (pues `T | n`). Así:

| celda | clases mod 24 | `m/k` | modelo | medido |
|---|---|---|---|---|
| `(1, +1)` | `{5, 23}` | 1/2 | 3/8 | 1 829/4 909 |
| `(1, −1)` | `{11, 17}` | 1/2 | 3/8 | 7 366/19 629 |
| `(2, +1)` | `{19}` | 0 | 0 | 0 |
| `(2, −1)` | `{13}` | 1 | 3/4 | 1 845/2 458 |
| `(s ≥ 3, +1)` | `{1}` | 1 | 3/4 | 3 667/4 888 (`s = 3`) |
| `(s ≥ 3, −1)` | `{7}` | 0 | 0 | 0 |

La supuesta dependencia de `ℓ = 3` con la coordenada 2-ádica era solo la clase mod 3: en `s = 1` la
celda mezcla una clase con `3 | n` y otra sin él. Para `ℓ = 5, 7` (`ℓ ∤ 24`) la celda no fija nada
mod `ℓ` y la independencia es genuina. El auditor comprueba 50 celdas, 15 de ellas deterministas
(modelo `0` o `1`, 0 fallos), con `max z² = 338/63` (`|z| ≈ 2,32`).

**Tramo E: certificados `decide`.** Cinco instancias cruzan las dos capas: `cota_73` (`s = 3`,
`v₂ = 2`), `cota_97` (`s = 5`, `v₂ = 4`), `saturacion_17` (`s = 1`), `saturacion_11` (`s = 1`) y
`saturacion_7` (`s = 3`, `v₂ = 3`), todas sobre la minimalidad finita `min_bounded_of_fin`.

**Auditoría.** `scripts/torre_kummer_h69.py --verificar` recalcula desde cero, con enteros exactos,
sin `float` y sin red: los 78 496 primos `< 10⁶` con orden exacto y certificado de minimalidad, la
cota y la saturación deterministas (78 496 comprobaciones, 0 fallos), el histograma completo de `v₂`
por celda, la ley `ℓ`-ádica marginal y condicional para `ℓ = 3, 5, 7`, las clases mod 24 y el modelo
`(3/4)(m/k)`. Total: **78 638 comprobaciones, 0 fallos, `CONFIRMADA`**, con `max z² = 338/63`
(`|z| ≈ 2,32`) bajo el umbral `25`; en `EVIDENCIA_TORRE_KUMMER_H69.json`, manifiesto vivo
`PUBLICACION_H69.json`. Dos ejecuciones seguidas dan el mismo `sha256`
(`9837aed2db2bade4e3ca140d0e3fad662320324113cf9438735a9242feebb22c`).

**Lo que `H69` NO cierra.** (i) Las leyes de densidad —elemento uniforme 2-ádico y transparencia
`ℓ`-ádica— son de tipo Artin–Hooley: se contrastan con `z²` exacto hasta `10⁶`, no se demuestran. Lo
que sí es teorema es la **cota** y la **saturación** 2-ádicas. (ii) La ley uniforme supone que la
2-parte de `T_p` se distribuye como la de un elemento uniforme del 2-Sylow; es una hipótesis
estructural, no un teorema de equidistribución. (iii) `periodo_dvd` y la minimalidad siguen siendo
hipótesis del kernel, instanciadas finitamente por `decide`. (iv) La clasificación de celdas mod 24 se
certifica por enumeración de las 8 clases, no por reciprocidad.

## 82. `H70`: la ley conjunta de las valuaciones y la corrección 2-ádica

`H69` midió cada primo por separado. `H70` intenta **una sola** ley conjunta para `(v₂(T_p), v_ℓ(T_p))`.
La candidata natural — `T_p` se distribuye como el orden de un elemento uniforme del cíclico `C_n`,
`n = p − (3/p)` — es falsa, y el modo en que falla es el resultado: la 2-parte no es un corolario de
`φ`, es un dato independiente. La ley correcta es la misma `φ` restringida al lado 2-ádico que fija
`χ₆ = (6/p)`. El módulo `LeyConjuntaH70.lean` tiene 28 teoremas, 256 líneas, 0 `sorry`,
0 `native_decide`.

**La ley ingenua y su refutación.** Si `T_p` fuera uniforme entre los divisores de `n`, entonces
`P(2 | T_p | v₂(n) = s) = 1 − 2^{−s}`. Pero fijar la clase `p mod 24` fija a la vez `s` y `χ₆`, y la
cota/saturación de `H69` actúa sin promedio que la diluya:

| clase | `s` | `χ₆` | modelo ingenuo `1 − 2^{−s}` | medido |
|---|---|---|---|---|
| `c = 5` | 1 | +1 | 1/2 | `0` (0 de 6 514) |
| `c = 13` | 2 | −1 | 3/4 | `1` (9 843 de 9 843) |
| `c = 1` | 3 | +1 | 7/8 | `2448/3283` |

La media sobre clases sí reproduce `1 − 2^{−s}` —por eso `H69` no la vio—, pero condicionada a la
clase la 2-parte es degenerada o geométrica truncada, nunca uniforme. La ley ingenua queda refutada.

**La ley correcta: `φ` restringida al lado de `χ₆`.**

    P(T_p = d) = 2 φ(d) / n    si d | n y v₂(d) está en el lado que fija χ₆,
               = 0             en el otro lado.

Las dos mitades 2-ádicas tienen masa `φ` exactamente `n/2`: `φ(2^s) = 2^{s−1}` y, por la misma
identidad geométrica, `Σ_{j<s} φ(2^j) = 1 + S 2 (s−1) = 2^{s−1}` —el lema `masa_mitad_dos` del
kernel—. Por eso el normalizador es el mismo `n/2` en ambos lados y `2φ(d)/n` suma `1`. Equivalentemente:
**la ley `φ` condicionada al suceso 2-ádico de `H69`**, cuyos dos lados pesan `1/2` y renormalizan por
`2`. Los grados de libertad colapsan a `φ` (multiplicativa) más un solo bit clásico, `χ₆`.

**La 2-parte, estrato a estrato.** Con `χ₆ = +1`, `P(v₂ = j) = φ(2^j)/2^{s−1}`; con `χ₆ = −1`,
`v₂ = s` casi seguro. La tabla (fracciones exactas) muestra el ajuste sin parámetros:

| `s` | primos | `j = 0` | `j = 1` | `j = 2` | `j = 3` | `j = s−1` | modelo |
|---|---|---|---|---|---|---|---|
| 2 | 9 843 | 4940/9843 | 4903/9843 | — | — | — | `1/2, 1/2` |
| 3 | 4 888 | 1219/4888 | 309/1222 | 2433/4888 | — | — | `1/4, 1/4, 1/2` |
| 4 | 2 411 | 312/2411 | 304/2411 | 597/2411 | 1198/2411 | — | `1/8, 1/8, 1/4, 1/2` |
| 5 | 1 191 | 80/1191 | 28/397 | 47/397 | 295/1191 | 197/397 | `1/16, 1/16, 1/8, 1/4, 1/2` |
| 6 | 621 | 22/621 | 19/621 | 37/621 | 26/207 | 311/621 | `1/32, 1/32, 1/16, 1/8, 1/4, 1/2` |

Los 39 285 primos con `χ₆ = −1` están **todos** saturados (`v₂ = s`, 0 excepciones), capa a capa: la
2-parte de la ley restringida es determinista en ese lado.

**Independencia 2 ↔ impar, dada la clase.** Es el test que separa la ley ingenua de la correcta. En la
clase `c = 1`, `P(2 | T_p) = 1 − 2^{−(s−1)}` y el producto con `1 − 3^{−a₃}` reproduce
`P(2 | T_p ∧ 3 | T_p)`:

| `a₂` | `a₃` | `N` | `P(2∧3)` medido | modelo `p₂·(1−3^{−a₃})` | `z²` |
|---|---|---|---|---|---|
| 3 | 1 | 3 283 | 1650/3283 | 1/2 | 289/3283 |
| 3 | 2 | 1 062 | 713/1062 | 2/3 | 25/236 |
| 4 | 1 | 1 596 | 230/399 | 7/12 | 1452/4655 |
| 5 | 1 | 788 | 503/788 | 5/8 | 588/985 |
| 6 | 1 | 412 | 263/412 | 31/48 | 5476/54281 |

Fuera de la clase 1 el ajuste es igual de fino: `c = 13` (`χ₆ = −1`, `p₂ = 1`) da
`2192/3291` frente a `2/3`, `1972/2195` frente a `8/9`. Los primos impares son además independientes
entre sí, con o sin la 2-parte: 51 celdas de pares `(q, q′)` con 0 fallos.

**La clase mod 24, otra vez determinista.** `P(3 | T_p | c) = 3/4` en las cuatro clases con `3 | n`
(`{1, 5, 13, 17}`) y `0` en las otras cuatro, porque `T_p | n`:

| `c` | `N` | `3 | n` | `P(3 | T_p)` | modelo |
|---|---|---|---|---|---|
| 1 | 9 732 | sí | 3661/4866 | 3/4 |
| 5 | 9 791 | sí | 7316/9791 | 3/4 |
| 13 | 9 832 | sí | 1845/2458 | 3/4 |
| 17 | 9 820 | sí | 3683/4910 | 3/4 |
| 7, 11, 19, 23 | — | no | `0` | `0` |

**Marginal impar y matriz truncada.** Para `ℓ` impar y `a = v_ℓ(n) ≥ 1`, `P(ℓ | T_p | a) = 1 − ℓ^{−a}`
—`ℓ = 3`: `17446/26157` vs `2/3`, `7718/8675` vs `8/9`, `2783/2896` vs `26/27`; igual para
`ℓ = 5, 7, 11, 13`—. La matriz `(r, j)`, `P(v_ℓ = j | r) = ℓ^{−r}` (`j = 0`) y
`(ℓ−1)ℓ^{j−1−r}` (`1 ≤ j ≤ r`), cierra cada fila en `1` exacto por `1 + (ℓ−1)S_ℓ(r) = ℓ^r`, con 44
celdas probadas. La saturación impar `P(v_ℓ(T_p) = v_ℓ(n) | a) = 1 − 1/ℓ` reproduce el factor
`(ℓ−1)/ℓ` de `φ(n)/n` (`ℓ = 3`: `5229/7835` vs `2/3`; `ℓ = 5`: `3927/4897` vs `4/5`).

**Lectura estructural: un solo grado de libertad sobre el cubo.** `(Z/24)^× ≅ C₂³` es el cubo de
ocho vértices, la clase `c` es un vértice y `χ₆ = (6/p)` una de las tres coordenadas `±1`. La ley
corregida dice que el reparto de `T_p` es el de `φ` en `C_n` y que el único grado de libertad externo
es esa coordenada: elige el lado 2-ádico y `φ` hace el resto. Dicho de otro modo, no hay una familia
de leyes que ajustar, hay **una** ley —la medida armónica del grupo— y un **bit** clásico; la
estructura mod 24 no añade parámetros, solo etiqueta cuál de las dos mitades del cubo está activa.
La lectura visionaria —2-ádica como «eje de la media vuelta» de `H68`, cubo mod 24 como las ocho
simetrías del prisma de `H65`/`H66`, `φ` como medida armónica— se documenta como **analogía**, no
como teorema: lo que el contraste sostiene es el colapso de grados de libertad, no la identificación
geométrica.

**Kernel.** `LeyConjuntaH70.lean` certifica el esqueleto algebraico: soporte y bloqueo
(`soporte`, `bloqueo`, `soporte_potencia`, `periodo_dentro_de_n`), las 8 filas mod 24 con `omega`
(`clase_uno` … `clase_veintitres`, `clases_con_tres`, `clases_con_tres_suma`), la normalización
geométrica (`geom`, `truncada_normaliza`, `cola_divisibilidad`, `masa_mitad_dos`) y 8 testigos
`decide` de `(v₂, v₃)` más `periodo_trece`/`min_trece`. La ley `φ` restringida es el contraste
estadístico; lo que el kernel convierte en teorema es el soporte rectangular, el CRT mod 24 y la
identidad que normaliza la fila truncada.

**Auditoría.** `scripts/ley_conjunta_h70.py --verificar` recalcula desde cero, con enteros exactos,
sin `float` y sin red: 78 496 primos `< 10⁶`, orden exacto con certificado de minimalidad, las dos
masas `φ` de las mitades 2-ádicas (78 496 de 78 496 correctas), y siete tramos de densidad —
marginal impar (12 celdas), 2-ádica (37), truncada (44), independencia de impares (51), independencia
2↔impar (96), clase mod 24 (28), saturación impar (5)—. Total: **273 celdas de densidad, 78 769
comprobaciones, 0 fallos, `CONFIRMADA`**, con `max z² = 2560/243` (`|z| ≈ 3,25`) bajo el umbral `25`;
en `EVIDENCIA_LEY_CONJUNTA_H70.json`, manifiesto vivo `PUBLICACION_H70.json`. Dos ejecuciones seguidas
dan el mismo `sha256` (`c3bcf1643a718cb44d249fbbda4e08d8f670da917fa7bb4455819ef7963068fc`).

**Lo que `H70` NO cierra.** (i) La ley `φ` restringida es una hipótesis estructural de tipo
Artin–Hooley: se contrasta con `z²` exacto hasta `10⁶`, no se demuestra. (ii) Lo que sí es teorema es
el soporte (`T_p | n` y `v_q(T_p) ≤ v_q(n)`), la tabla CRT mod 24, la normalización geométrica y los
testigos `decide`. (iii) La refutación de la ley ingenua es un hallazgo certificado, no un teorema de
imposibilidad: muestra que la 2-parte es una entrada independiente, no un corolario de `φ`.
(iv) `periodo_dvd` y la minimalidad siguen siendo hipótesis del kernel, instanciadas finitamente.

## 83. `H71`: el antiprisma dorado, la ley 2-ádica dual y la identidad `μ = α²`

`H70` cerró el prisma `μ = 2 + √3` en `Q(√3)`, con ventana `n = p − (3/p)` y carácter `χ₆ = (6/p)`.
`H71` (`FormalizacionMonotile/Topologia/Antiprisma2AdicoH71.lean`) hace lo mismo con el antiprisma,
cuya escalera es `F₂ₙ` y cuya unidad es `φ² = (3 + √5)/2`, traza `3`, norma `1`, que anula
`x² − 3x + 1` y actúa por `N = [[2,1],[1,1]] = M_φ²`. El discriminante es `5`, así que la ventana es
`n = p − (5/p)` y el mismo carácter `(5/p)` decide la media vuelta. Son 58 teoremas, 4 definiciones,
499 líneas, sin `sorry` ni `native_decide`.

**El puente entre los dos hitos: `μ` es un cuadrado.** Con `α = 2 cos(π/12) = (√6 + √2)/2` se tiene
`α² = 2 + √3 = μ`; en la base `1, √2, √3, √6` el cuadrado es `(2, 0, 1, 0)`. La unidad del prisma es,
pues, el cuadrado de la traza del 24-gono, y los dos hitos comparten la forma `x² − tx + 1`
(`t = 4` en el prisma, `t = 3` en el antiprisma) con discriminantes `12` y `5`. Es una identidad
exacta, **no** un isomorfismo de cuerpos: `Q(√3)` no contiene a `√5` y el compositum es `Q(√3, √5)`.

**Kernel.** `mulPhi` reproduce el producto que induce `N` sobre pares `(a, b)`, `normaNu a b` es la
forma de norma `a² − ab − b²` de determinante `5`, y `parNu n` la potencia `Nⁿ`. Los teoremas
`mulPhi_conmutativo`, `mulPhi_asociativo` y `normaNu_mul` cierran el álgebra; `normaNu_parNu` da
`normaNu (parNu n) = 1` (la escalera son unidades) y `parNu_form` identifica
`parNu n = (F₂ₙ₊₁, F₂ₙ)`, con `parNu_dorado` recuperando la sucesión dorada de `H66`. El periodo se
define por dos entradas, `EsPeriodoPhi p T := p ∣ (parNu T).1 − 1 ∧ p ∣ (parNu T).2`; de ahí
`periodoPhi_dvd` (`T | n` con minimalidad) y las dos piezas 2-ádicas: `cota_phi2_mas` (`(5/p) = +1`:
`2^s ∤ T`, es decir `v₂(T) ≤ s − 1`) y `saturacion_phi2_menos` (`(5/p) = −1`: `2^s | T`), que
juntas dan `valuacion_dos_phi2` (`2^s | T ∧ ¬2^{s+1} | T` en el lado inerte).

**La ley dual, primo a primo.** El mismo esquema de `H68`–`H69` con `(6/p) → (5/p)`:

    (5/p) = −1  ⟹  v₂(T_p) = s        (saturación inerte),
    (5/p) = +1  ⟹  v₂(T_p) ≤ s − 1    (cota escindida),

y la media vuelta `N^{n/2} = (5/p)·I`. Los 78 495 primos impares `5 < p < 10⁶` la cumplen con **0
fallos**: 39 285 inertes con la 2-parte saturada y 39 210 escindidos con la cota, y la media vuelta
vale `+I` en los 39 210 escindidos y `−I` en los 39 285 inertes, exactamente. Testigos `decide` del
kernel: `p = 11` (`n = 10`, `s = 1`, `T = 5`, `n/2 = 5` periodo), `p = 29` (`n = 28`, `s = 2`,
`T = 7`, `n/2 = 14` periodo), `p = 41` (`n = 40`, `s = 3`, `T = 20 = n/2`, cota justa `v₂ = 2 = s−1`),
`p = 7` (`n = 8`, `s = 3`, `T = 8`, `n/2 = 4` **no** periodo), `p = 13` (`n = 14`, `T = 14`),
`p = 23` (`n = 24`, `T = 24`), `p = 47` (`n = 48`, `T = 16`) y `p = 107` (`n = 108`, `T = 36`).

**La ley restringida: una sola `φ` y un solo bit.** La ley ingenua `P(T_p = d) = φ(d)/n` es falsa
también aquí; la correcta es la de `H70` con `χ₆ → χ₅`:

    P(T_p = d) = 2 φ(d)/n   si d | n y v₂(d) cae del lado 2-ádico de (5/p),   0 en el otro lado.

Las dos mitades 2-ádicas tienen masa `φ` exactamente `n/2` en los 78 495 primos (dos comprobaciones
por primo, 0 fallos), de modo que `2φ(d)/n` normaliza. Estrato a estrato, con `(5/p) = +1`:

| `s` | primos | `j = 0` | `j = 1` | `j = 2` | `j = 3` | `j = 4` | modelo |
|---|---|---|---|---|---|---|---|
| 1 | 19 696 | 1 | — | — | — | — | `1` |
| 2 | 9 785 | 4884/9785 | 4901/9785 | — | — | — | `1/2, 1/2` |
| 3 | 4 875 | 31/125 | 1213/4875 | 2453/4875 | — | — | `1/4, 1/4, 1/2` |
| 4 | 2 399 | 306/2399 | 292/2399 | 595/2399 | 1206/2399 | — | `1/8, 1/8, 1/4, 1/2` |
| 5 | 1 234 | 75/1234 | 63/1234 | 76/617 | 149/617 | 323/617 | `1/16, 1/16, 1/8, 1/4, 1/2` |

El caso `s = 1` es determinista y por eso `H71` lo sube al kernel como `cota_once`: si `n ≡ 2 (mod 4)`
y `(5/p) = +1`, `T_p` es impar. Los 39 285 inertes están todos saturados, capa a capa: 19 660 en
`s = 1`, 9 806 en `s = 2`, 4 903 en `s = 3`, … hasta `s = 19`, sin una sola excepción. Las marginales
impares `P(ℓ | T_p | a) = 1 − ℓ^{−a}` (`ℓ = 3`: `8747/13094` vs `2/3`, `7702/8663` vs `8/9`,
`1415/1472` vs `26/27`), la matriz truncada `(r, j)` (42 celdas), la independencia de impares (51
celdas) y la independencia 2 ↔ impar dada la clase (95 celdas) reproducen `H70` con `(5/p)` en lugar
de `(6/p)`. La clase mod 5 vuelve a ser determinista: `5 | n` syss `p ≡ 1 (mod 5)`, y en esa clase
`P(5 | T_p | a₅ = 1) = 4/5` (`12541/15683`), `0` en las otras tres; `3` y `7` son transparentes.

**Dos densidades exactas, y una convención declarada.** Contando todos los primos impares salvo `3`
(`78 496` primos de `5` a `10⁶`, con el ramificado `p = 5` en el denominador y en ningún numerador):

    P(T_p impar) = 26 197 / 78 496 ≈ 1/3,     P(ord_p(φ) impar) = 13 139 / 78 496 ≈ 1/6.

La segunda no es una propiedad del cuerpo: `φ` solo vive en `F_p` cuando `(5/p) = +1`, y de las dos
raíces de `x² − x − 1` exactamente una tiene orden impar. El auditor fija el convenio —Tonelli–Shanks
con `z` el primer no-residuo, raíz `r` de `5`, y rama `a = (1 + r)/2`—, obtiene `13 139` con esa rama,
`13 058` con la complementaria `b = 1 − a`, y exige que ambas sumen `26 197`. Ninguna de las dos es
«la» raíz de `√5`: el algoritmo elige un representante y la densidad depende de cuál, que es
exactamente lo que el contrato declara. El `1/3` sí es del cuerpo.

**La afirmación de resonancias, refutada.** El plan original sostenía que un primo `q | n` que divide
a `F₂ₙ` es siempre escindido (`q ≡ 1, 4 (mod 5)`). El censo de `n ≤ 1000` lo desmiente: 254 valores de
`n` tienen algún factor resonante `q ≥ 5`, con 291 factores en total —200 son `q = 5`, ramificado y
trivial; 58 inertes y 33 escindidos—. Primeros testigos inertes: `n = 28` con `q = 7` (`7 | F₅₆`) y
`n = 91` con `q = 13` (`13 | F₁₈₂`), que el auditor **exige presentes**; el primer escindido es
`n = 55` con `q = 11` (`11 | F₁₁₀`). Se excluyen `q = 2, 3`, que dividen a `F₂ₙ` por paridad trivial
(`F_k` par syss `3 | k`; `3 | F_k` syss `4 | k`) y no informan la clase. La afirmación no se adopta y
el contraejemplo queda sellado en la evidencia, no solo afirmado.

**Auditoría.** `scripts/antiprisma_2adico_h71.py --verificar` recalcula desde cero, con enteros
exactos, sin `float`, sin red y sin imports internos: 78 495 primos, orden exacto con certificado de
minimalidad, dos masas 2-ádicas por primo, siete tramos de densidad —marginal impar (12 celdas),
2-ádica (36), truncada (42), independencia de impares (51), independencia 2↔impar (95), clase mod 5
(21), saturación impar (5)— y el censo de resonancias. Total: **262 celdas de densidad, 78 757
comprobaciones, 0 fallos, `CONFIRMADA`**, con `max z² = 216/25` (`|z| ≈ 2,94`) bajo el umbral `25`;
en `EVIDENCIA_ANTIPRISMA_2ADICO_H71.json`, manifiesto vivo `PUBLICACION_H71.json`, esquema
`antiprisma-2adico-h71-v1`.

**Lo que `H71` NO cierra.** (i) La ley `φ` restringida es una hipótesis de tipo Artin–Hooley:
se contrasta hasta `10⁶` con `z²` exacto, no se demuestra. (ii) Lo que sí es teorema es el álgebra de
la escalera (`parNu_form`, `normaNu_parNu`), el soporte `T | n`, la dicotomía 2-ádica
`cota_phi2_mas`/`saturacion_phi2_menos` como implicaciones del periodo y los testigos `decide`.
(iii) La densidad `1/6` es dependiente de la rama de Tonelli–Shanks y así se declara; no se enuncia
como densidad intrínseca. (iv) El censo de resonancias es finito (`n ≤ 1000`) y su papel es refutar
una afirmación del plan, no probar una ley de resonancia. (v) `periodoPhi_dvd` y la minimalidad
siguen siendo hipótesis del kernel, instanciadas finitamente.

## 84. `H72`: el rango de aparición proyectivo, la dicotomía `T = α ∨ T = 2α` y la ley geométrica de `ord_p(φ)`

`H71` midió el periodo **matricial** `T_p` de `N = [[2,1],[1,1]] = M_φ²`, el menor `k > 0` con
`N^k = I` en `Z/p`. Pero la geometría del antiprisma no pide la identidad: pide la **media vuelta**
`N^k = ±I`, que es el momento en que la escalera `F₂ₖ` vuelve al eje. Ese es el **periodo proyectivo**
`α_p`, y `H71` ya lo había rozado sin nombrarlo: `min_siete` y `no_periodo_siete_cuatro` certifican
`p = 7` con `T = 8` y `N⁴ = −I`, es decir `α₇ = 4`. `H72`
(`FormalizacionMonotile/Topologia/RangoAparicionH72.lean`) demuestra que eso no es una anécdota
aritmética sino una dicotomía con dos capas: **33 teoremas, 2 definiciones, 357 líneas, sin `sorry`
ni `native_decide`**.

**Kernel.** `EsProyectivoPhi p n := p ∣ (parNu n).2` — la coordenada `F₂ₙ` de `Nⁿ` se anula — y su
puente exacto `proyectivo_iff_fib`: `EsProyectivoPhi p n ↔ p ∣ F₂ₙ`. La suma de periodos
proyectivos lo es (`esProyectivo_suma`, la identidad de `F_{m+n}` leída en `mulPhi`) y los múltiplos
también (`esProyectivo_multiplo`), de modo que `proyectivo_dvd` cierra la minimalidad: el mínimo
divide a todo periodo proyectivo. La cancelación necesaria no pide `p` primo, solo
`gcd(p, a_α) = 1`, y eso sale de la propia capa: si `p ∣ b_α` entonces
`p ∣ a_α² − 1` (`normaNu_parNu` da `a² − ab − b² = 1`, y con `b ≡ 0` queda `a² ≡ 1`), luego `a_α` es
invertible (`gcd_one_of_dvd_sq_sub_one` + `dvd_of_dvd_mul_gcd_one`).

**La dicotomía, y por qué la capa `−I` la cierra.** `esPeriodo_dos_mul_of_esProyectivo` da
`N^{2α} = I` con las dos identidades de `mulPhi`
(`a² + b² − 1 = b(a + 2b)`, `2ab − b² = b(2a − b)`); junto con `α ∣ T` resulta
`periodo_eq_o_doble: T = α ∨ T = 2α`. La capa `N^α = −I` (`EsMenosPhi p α`, es decir
`p ∣ a_α + 1`) **excluye** `T = α`: restar `a + 1` y `a − 1` da `p ∣ 2`, imposible para `p > 2`; luego
`dos_mul_of_menos: T = 2α`. El corolario 2-ádico `valuacion_dos_proyectivo_menos` convierte
`T = 2α` y `2^s ‖ T` en **`v₂(α) = s − 1`**: en la ventana inerte `p + 1 = 2^s u`, la mitad de la
2-parte se la queda el periodo proyectivo y la otra mitad el signo, que es exactamente el reparto que
`H71` veía como `v₂(T) = s` sin poder descomponerlo.

**Testigos del kernel.** `p = 7` (`α = 4`, `T = 8`), `p = 13` (`α = 7`, `T = 14`) y la fila nueva
`p = 17` (`α = 9`, `T = 18`), los tres con `N^α = −I`, cerrados por `decide` sobre enteros exactos.
`p = 17` es además el testigo de resonancia nuevo del censo: `17 ∣ F₃₀₆` y `α₁₇ = 9 ∣ 153`.

**Las dos capas, primo a primo.** `scripts/rango_aparicion_h72.py --verificar` recorre los 78 495
primos `7 ≤ p < 10⁶` con orden exacto certificado por minimalidad:

- **39 285 inertes** `(5/p) = −1`: `N^α = −I`, `T = 2α` y **`v₂(α) = s − 1` con 0 fallos**.
- **39 210 escindidos** `(5/p) = +1`: **`α = ord_p(φ⁴)` con 0 fallos**, y la dicotomía es
  `T = 2α ⟺ v₂(ord_p(φ)) ≥ 2`, también con 0 fallos. La cuarta potencia es el precio del signo:
  `φ^{2α} = ±1` obliga a `ord_p(φ) ∣ 4α` y `α` es lo mínimo que lo cumple.

**La ley geométrica de `ord_p(φ)`.** El objeto con contenido estadístico no es `α` sino
`m = ord_p(φ)`, que bajo el modelo del elemento aleatorio cumple `P(m = d) = φ(d)/n` con
`n = p − 1`. Ese modelo **no es una hipótesis nueva**: es el recuento exacto `Σ_{d|n} φ(d) = n`,
que el auditor comprueba primo a primo. Sus marginales son geométricas truncadas y llevan toda la
masa:

    P(v₂(m) = 0) = 2^{−s},   P(v₂(m) = j) = 2^{j−1−s}  (1 ≤ j ≤ s),   P(3^a ∣ m) = 3^{−a},

y son independientes entre sí. A 10⁶, con `s = v₂(n)`:

| `j = v₂(m)` | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| observado | 13 139 | 13 058 | 6 496 | 3 263 | 1 600 | 865 | 405 | 199 | 77 | 61 | 21 | 14 | 8 |
| esperado | 13 105,04 | 13 105,04 | 6 514,07 | 3 243,14 | 1 611,28 | 823,57 | 413,13 | 203,27 | 97,54 | 49,07 | 21,14 | 10,28 | 8,56 |

y `v₃(m)`: `24 491 / 24 517,13`, `9 831 / 9 804,26` y `4 888 / 4 888,61` para `a = 0, 1, ≥2`. En
total **50 celdas** con esperado `≥ 5` (13 de `v₂`, 3 de `v₃`, 33 conjuntas `(v₂, v₃)` y 1 de `α`),
**`max z² = 4,32`** en la celda `j = 8` (77 frente a 97,54), bajo el umbral `25`. La distribución de
`α` misma es un cambio de variable determinista (`α = m/gcd(m,4)`) que se reparte por miles de
valores y solo deja **una** celda con masa `≥ 5` (`α = 5`, 1 frente a 5,04, `z² = 3,24`); por eso el
contraste se hace donde hay masa, y se declara así en vez de fingir 50 celdas de `α`.

**La resonancia, ahora en una línea.** Con `z(q)` el índice de aparición de Fibonacci y
`D(q) = z(q)/gcd(z(q), 2)` —que es `α_q` y vale `D(2) = 3`, `D(3) = 2`, `D(5) = 5`—, la condición
`q ∣ F₂ₙ` equivale a `D(q) ∣ n`, porque `q ∣ F_t ⟺ z(q) ∣ t` y `z ∣ 2n ⟺ z/gcd(z,2) ∣ n`. Luego

    gcd(F₂ₙ, n) > 1  ⟺  existe q ∣ n con α_q ∣ n  ⟺  existe q ∣ n con lcm(q, α_q) ∣ n.

El auditor compara esa predicción con `gcd(F₂ₙ, n)` calculado con enteros exactos para `n ≤ 2000`:
**0 discordancias**. El censo de `H71` se reproduce exacto (`n ≤ 1000`, `q ≥ 5`: **254** valores de
`n`, **291** factores —**58** inertes, **33** escindidos, **200** con `q = 5`—), con los testigos
`n = 28, q = 7`; `n = 91, q = 13`; `n = 153, q = 17` **exigidos presentes**. La extensión honesta es
que `H71` excluía `q = 2, 3` por paridad trivial: sin exclusión el censo sube a **369** para
`n ≤ 1000` y a **743** para `n ≤ 2000`. Son dos alcances distintos y se certifican por separado.

**Auditoría.** `python3 -B scripts/rango_aparicion_h72.py --verificar` recalcula todo desde cero con
`int`, sin `float`, sin red y sin imports internos: las leyes exactas (carácter, ventana, orden con
certificado de minimalidad, simetría de `N^α`, `±I`, `α ∣ T`, dicotomía, valuación inerte,
`α = ord_p(φ⁴)`, dicotomía 2-ádica), la normalización `Σ_{d|n} φ(d) = n` primo a primo y los cuatro
bloques de distribución. Las esperanzas se acumulan en **punto fijo entero** con intervalo racional
riguroso (`piso/E ≤ E[·] < (piso+terminos)/E`), no en coma flotante. Total: **1 059 966
comprobaciones, 0 fallos, `CONFIRMADA`**, en `EVIDENCIA_RANGO_APARICION_H72.json`; manifiesto vivo
`PUBLICACION_H72.json`, esquema `rango-aparicion-h72-v1`.

**Lo que queda fuera, dicho.** La ley `P(m = d) = φ(d)/n` es un modelo estadístico contrastado, no un
teorema; lo que es teorema es su normalización, la dicotomía `T ∈ {α, 2α}` y la descomposición
`v₂(α) = s − 1` en la capa `−I`. La minimalidad de `T` y de `α` entra al kernel como hipótesis
finitas, instanciadas por los tres testigos `decide`, igual que en `H68`–`H71`. Y `α = ord_p(φ⁴)`
fija la rama de `√5` por Tonelli–Shanks, convención declarada, no una propiedad del cuerpo.


## 85. `H73`: la resonancia compuesta, el bloqueo de las potencias de primo y la fibración `α = m/gcd(m,4)`

`H72` midió el rango proyectivo `α_p` y el matricial `T_p` con **dos leyes separadas**, una para
inertes (`v₂(α) = s − 1`) y otra para escindidos (`α = ord_p(φ⁴)`), como si la dicotomía `±I` partiera
el problema en dos. `H73` muestra que no: ambas son la misma **fibración** `SL₂ → PSL₂` leída en el
orden de `M_φ = [[1,1],[1,0]]`.

**La fibración.** Con `m = ord_p(M_φ) = π(p)` el periodo de Pisano, la proyección al cociente
proyectivo mata exactamente el signo y da, para todo primo impar y sin separar por carácter,

    α_p = m / gcd(m, 4),      T_p = m / gcd(m, 2),

de donde `T_p/α_p = gcd(m,4)/gcd(m,2) ∈ {1,2}` y

    T_p = α_p ⟺ v₂(m) ≤ 1,   T_p = 2α_p ⟺ v₂(m) ≥ 2,   α_p impar ⟺ v₂(m) ≤ 2.

El auditor recorre los **78 495 primos** `7 ≤ p < 10⁶` (39 285 inertes, 39 210 escindidos) con orden
exacto certificado por minimalidad y **0 fallos** en todas las identidades (las dos fórmulas, `α ∣ T`,
`T/α ∈ {1,2}` y las dos equivalencias de paridad). `H72` queda como el caso `v₂(α) = s−1` de la capa
inerte, no como una ley aparte.

**Las densidades, heredadas de `H72`.** En la capa inerte `v₂(m) = s+1` y `m = 4α` son deterministas:
`α` impar syss `s = 1` (19 660 de 39 285, `1/2`) y `T = 2α` siempre. En la escindida, con
`d = ord_p(φ)` el orden del elemento, `M_φ^d = ±I` según la paridad de `d`, luego

    m = d (d par),   m = 2d (d impar),   equivalentemente  v₂(m) = max(v₂(d), 1).

Transportando la ley geométrica de `H72` (`P(v₂(d)=0) = 2^{−s}`, `P(v₂(d)=j) = 2^{j−1−s}`) por ese
`max(·,1)` sale la ley escindida

    P(v₂(m) = 1) = P(v₂(m) = 2) = 2^{1−s},   P(v₂(m) = j) = 2^{j−s−1} (3 ≤ j ≤ s),

y de ahí, sin parámetros libres,

    P(α impar | escindido) = 3/4 + Σ_{k≥3} 2^{−k}·2^{2−k} = 5/6,
    P(T impar | escindido) = Σ_{k≥1} 2^{−2k+1} = 2/3,
    P(α impar) = 1/4 + 5/12 = 2/3,   P(T impar) = 0 + 1/3 = 1/3.

Lo medido: `52 353/78 495` (esperado `52 384,14`, `z² = 0,019`) y `26 197/78 495` (esperado
`26 210,07`, `z² = 0,007`); las 37 celdas `(s, v₂(m))` con masa esperada `≥ 5` cierran con `z²` total
`20,90` y máximo `4,44`. El contraste no se hace celda a celda en `α`: su distribución predicha está
tan repartida que en `10⁶` primos solo una celda (`α = 5`) alcanza masa `5` (obs `1`, esp `5,04`),
así que el test fino vive en la capa 2-ádica y la masa de `α` se deduce de la fibración. El `1/3` de
`T` es exactamente la densidad que `H71` publicó para el prisma:
la fibración la reencuentra, no la postula.

**El bloqueo de las potencias de primo (kernel).** `ResonanciaCompuestaH73.lean` (152 líneas, 17
teoremas, sin `sorry` ni `native_decide`) formaliza la obstrucción: si `α` es el mínimo periodo
proyectivo de `p`, `α ≥ 2` y `Nat.Coprime p α` —que el auditor mide como `α_q ∣ q ∓ 1` para todo
primo—, entonces `proyectivo_dvd` obliga a `α ∣ p^k`, la coprimalidad a `α ∣ 1` y se llega a
contradicción. En la capa ramificada `α₅ = 5` y `esProyectivo_multiplo` da `EsProyectivoPhi 5 (5^k)`
para todo `k > 0`, sin necesidad de divisibilidad de Fibonacci. Los testigos `decide` sobre enteros
exactos son `¬ EsProyectivoPhi 7 7`, `¬ EsProyectivoPhi 7 343` y las valuaciones `v₅(F₁₀) = 1`,
`v₅(F₅₀) = 2`, `v₅(F₂₅₀) = 3`; a ellos se suman los cinco negativos `q = 2, 3, 7, 13, 17` con `k = 1`.

**Solo `5^k` resuena.** De `gcd(F₂ₙ, n) > 1 ⟺ ∃q∣n con α_q ∣ n` y de `gcd(q, α_q) = 1`, una potencia
`q^k` solo puede resonar si `q = 5`. El censo exacto lo confirma: entre las **711** potencias de primo
`≤ 5000` las únicas resonantes son `5, 25, 125, 625, 3125`, **0 excepciones** fuera de `5`. La
valoración fina es `v₅(F₂ₙ) = v₅(n)` (**0 fallos** en las 1000 `n` con `5 ∣ n`); la variante
`v₅(F₂ₙ) = v₅(n) + 1` que circulaba en la propuesta **se refuta con 1000 contraejemplos**, y el
auditor los cuenta en vez de repetir la afirmación.

**El censo compuesto.** `n ≤ 2000`: **743** resonantes, por `ω(n)` = `{1: 4, 2: 194, 3: 464, 4: 81}`;
los `ω = 1` son exactamente `5, 25, 125, 625`. El mínimo global fuera de `5^k` es `n = 6 = 2·3` y el
mínimo con un factor `q > 5` es `n = 28 = 2²·7`. Para `n ≤ 5000` hay **1863**. El censo de `H71`
(`n ≤ 1000`, `q ≥ 5`) da 254 y el censo sin exclusión de `H72` da 369: **alcances distintos,
certificados por separado**, y así se declaran; el 369 de aquí (`{1: 4, 2: 123, 3: 219, 4: 23}`) es el
mismo 369 de `H72`, no un valor nuevo.

**Auditoría.** `python3 -B scripts/resonancia_compuesta_h73.py --verificar` recalcula todo desde cero
con `int` y `Fraction`, sin `float`, sin red y sin imports internos: 78 495 primos con orden
certificado, 37 celdas `(s, v₂(m))`, las dos capas de densidad, las 711 potencias, la ley `v₅` con su
refutación, el censo `ω` y el predicado `D(q) ∣ n` frente al `gcd` exacto para `n ≤ 5000`. Total:
**46 comprobaciones, 0 fallos, `CONFIRMADA`**, en `EVIDENCIA_RESONANCIA_COMPUESTA_H73.json`;
manifiesto `PUBLICACION_H73.json`, esquema `resonancia-compuesta-h73-v1`.

**Lo que queda fuera, dicho.** El teorema de potencias de primo entra al kernel con `Nat.Coprime p α`
como hipótesis: la coprimalidad `α_q ∣ q ∓ 1` se mide hasta `10⁶`, no se demuestra. La ley de
densidades es el transporte de la ley geométrica contrastada de `H72`, no un teorema sobre primos.
`v₅(F₂ₙ) = v₅(n)` se certifica en ventana finita, y la refutación de `+1` es un enunciado finito con
1000 testigos. Nada de esto se apoya en `float` ni en red.

## 86. `H74`: el criterio de rango exacto, el conjunto resonante como `M({m_p})` y la densidad de Sanna–Tron

`H72` midió el rango proyectivo `α_p` y `H73` lo conectó con el periodo de Pisano por la fibración
`α = m/gcd(m,4)`. Las dos piezas dejaban implícito un paso que se usaba como medición: que
`p ∣ F_{2n}` sea equivalente a `α_p ∣ n`. `H74` cierra ese paso como **teorema** y reescribe todo el
censo de resonancias como aritmética de divisores.

**El criterio (kernel).** `CriterioRangoResonanciaH74.lean` (217 líneas, 25 teoremas, sin `sorry` ni
`native_decide`) demuestra `proyectivo_iff_dvd_rango`: si `α` es el mínimo periodo proyectivo de `p`,
entonces `n` es periodo proyectivo syss `α ∣ n`. Las dos direcciones son los dos lemas que ya estaban
en `H72`: `proyectivo_dvd` (la minimalidad transfiere toda divisibilidad) y `esProyectivo_multiplo`
(los múltiplos de un periodo son periodos). En el lenguaje del censo, `fib_iff_dvd_rango`:
`p ∣ F_{2n} ↔ α_p ∣ n`. Las seis fibras quedan como equivalencias exactas para todo `n`:

    2 ∣ F_{2n} ↔ 3 ∣ n,   3 ∣ F_{2n} ↔ 2 ∣ n,   5 ∣ F_{2n} ↔ 5 ∣ n,
    7 ∣ F_{2n} ↔ 4 ∣ n,   13 ∣ F_{2n} ↔ 7 ∣ n,  17 ∣ F_{2n} ↔ 9 ∣ n.

**La forma compuesta.** Con `Resuena n := 1 < gcd(F_{2n}, n)`, `resuena_iff_exists` da
`Resuena n ↔ ∃ d, 2 ≤ d ∧ d ∣ n ∧ d ∣ F_{2n}` (la dirección difícil toma `d = gcd`), y
`resuena_of_periodo` la dirección estructural: si `p ∣ n` y `α_p ∣ n` entonces `n` resuena. Como
`p ∣ n ∧ α_p ∣ n ⟺ lcm(p, α_p) ∣ n`, el conjunto resonante es exactamente

    {n : Resuena n} = M({m_p}),   m_p = lcm(p, α_p) = 6, 6, 5, 28, 55, 91, 153, 171

para `p = 2, 3, 5, 7, 11, 13, 17, 19`. En particular `resuena_de_seis` demuestra que **todo múltiplo de
`6` resuena** (con `Nat.Coprime.mul_dvd_of_dvd_of_dvd` sobre `2 ∣ F_{2n}` y `3 ∣ F_{2n}`), que es la
intersección que `m_2 = m_3 = 6` impone y que ningún producto de independencia puede ver. Los testigos
`decide` son `Resuena 25, 28, 91, 153, 6` y `¬ Resuena 4, 8, 9`; `censo_cien` certifica **36
resonantes en `n ≤ 100`** por `decide` sobre enteros, sin ningún axioma.

**El censo, ahora teorema y no marcado.** El auditor contrasta el criterio con la aritmética modular
directa en **303 primos** (`p < 2000`, un periodo completo de `F mod p` cada uno): **325 942 pasos, 0
fallos**. Después compara tres cantidades para `n ≤ 20 000` —el `gcd` exacto con enteros grandes, la
predicción `∃ p ∣ n con α_p ∣ n` y el marcado por los `m_p`—: **7451 resonantes, 0 discrepancias** en
ambos contrastes. El censo denso por marcado de los `m_p` (aplicando el criterio, ya teorema, con
`α_p` exacto para todo `p ≤ 10⁶`) da

    10² → 36,  10³ → 369,  2·10³ → 743,  5·10³ → 1863,  2·10⁴ → 7451,
    10⁵ → 37 260,  2·10⁵ → 74 516,  5·10⁵ → 186 282,  10⁶ → 372 588.

Esto reencuentra, no postula, los alcances separados de `H71` (254 con `q ≥ 5`), `H72` (369) y `H73`
(743 en `2·10³`, 1863 en `5·10³`). La densidad medida es `372 588/10⁶ = 0,372588`.

**La densidad: Sanna–Tron.** El conjunto resonante es una unión de múltiplos, y para una sucesión de
Lucas el teorema de Sanna–Tron (`arXiv:1705.01805`, Thm 1.4) da la densidad del complemento como
`Σ_{d≥1} μ(d)/lcm(d, z(d))`; aplicado a `F_{2n}`, cuyo rango de aparición es `α_d`, predice

    d({n : gcd(F_{2n}, n) = 1}) = Σ_{d≥1} μ(d)/lcm(d, α_d) = Σ_{d≥1} μ(d)/m_d.

El auditor calcula la suma parcial exacta hasta `D = 5000` como un racional `num/L` con denominador
común `L = lcm_{p≤D} m_p` de **2147 dígitos** (sin `float`), y obtiene `S(5000) = 0,627 382 524`. El
complemento del censo es `0,627 412`, así que `|S(5000) − 0,627412| = 2,9·10⁻⁵ < 10⁻⁴`: la diferencia
es del tamaño de la cola truncada. La convergencia absoluta de la serie es parte del teorema citado;
aquí solo se mide su velocidad, y el último término incluido (`d = 5000`) es del orden de `10⁻⁴`, que
es exactamente el desajuste observado.

**La independencia, refutada.** El producto ingenuo `∏_p (1 − 1/m_p)` trataría los sucesos `m_p ∣ n`
como independientes. Exacto hasta `p ≤ 5000` (denominador de 3894 dígitos) da `1 − ∏ = 0,502 302`,
frente a la densidad real `0,372 588`: error `0,129 714 > 1/10`. La refutación no es numérica sino
estructural —`m_2 = m_3 = 6`— y el auditor la certifica por desigualdad entera.

**La condición que sobra, contada.** `∃ p con α_p ∣ n` **no** implica resonar: para `n = 2` se tiene
`α₃ = 2 ∣ 2` y `gcd(F_4, 2) = 1`; para `n = 3`, `α₂ = 3 ∣ 3` y `gcd(F_6, 3) = 1`. El auditor cuenta
**10 526 contraejemplos** en `n ≤ 20 000` (los primeros: `2, 3, 4, 7`) y así justifica que el conjunto
resonante sea `M({m_p})` y no `M({α_p})`: falta la condición `p ∣ n`.

**Auditoría.** `python3 -B scripts/criterio_rango_resonancia_h74.py --verificar` recalcula todo desde
cero con `int` y `Fraction`, sin `float`, sin red y sin imports internos: **330 354 comprobaciones, 0
fallos, `CONFIRMADA`**, en `EVIDENCIA_CRITERIO_RANGO_H74.json`; manifiesto `PUBLICACION_H74.json`,
esquema `criterio-rango-resonancia-h74-v1`.

**Lo que queda fuera, dicho.** El criterio es un teorema general del kernel (vale para todo `p`), pero
el contraste numérico con la aritmética modular se hace en `p < 2000` y con el `gcd` exacto hasta
`n ≤ 20 000`; el censo hasta `10⁶` usa el teorema, no una fuerza bruta. La densidad de Sanna–Tron es
**literatura**, no un teorema de este árbol: aquí se mide su suma parcial y se contrasta con el censo;
la convergencia y el valor límite no se certifican. El producto de independencia y la condición sin
`p ∣ n` se refutan con conteos exactos, no se adoptan.

## 87. `H75`: el defecto de independencia es el `gcd` y el grafo de colisiones no tiene grados de libertad

`H74` midió que el producto `∏(1−1/m_p)` falla por `0,129714`, pero dejó la causa en una frase:
«`m_2 = m_3 = 6`». `H75` la convierte en una identidad por pares y mide su alcance real.

**El defecto por pares (kernel).** `DefectoIndependenciaH75.lean` (153 líneas, 17 teoremas, sin
`sorry` ni `native_decide`) demuestra `defecto_par`:

    a · b / lcm(a,b) = gcd(a,b),

que es `gcd·lcm = a·b` despejado. El factor que el producto independiente sobrecuenta en cada
intersección es exactamente el `gcd`; no es una cola ni un redondeo. `independencia_iff_coprime` da la
dicotomía exacta:

    a·b / lcm(a,b) = 1  ⟺  Coprime a b.

La base `{5,6}` de `H74` es el caso limpio (`base_sin_defecto`, `lcm 5 6 = 30`); el par
`{m_2,m_3} = {6,6}` es el caso maximamente defectuoso (`defecto_dos_tres`: el cociente es `6`). Las
colisiones no se agotan ahí: `colision_cinco_once` (`gcd(5,55)=5`), `colision_siete_trece`
(`gcd(28,91)=7`), `colision_dos_diecisiete` (`gcd(6,153)=3`), `colision_dos_siete` (`gcd(6,28)=2`).

**La base módulo 30, exacta y trivial.** `M({5,6}) = M(5) ∪ M(6)` porque `M` conmuta con la unión, y
`treinta_iff`/`lcm 5 6 = 30` identifican la intersección con `M(30)`. `resuena_base30` levanta la unión
al kernel. El censo de `n ≤ 100` se parte en `censo_cien_base30` (33) y `censo_cien_residual` (3), y
`residual_cien` identifica los tres: `28`, `56`, `91`; `censo_cien_descompone` cierra `33 + 3 = 36`, el
total de `H74`. Es una partición exacta, pero **no explica la densidad**: solo separa lo que ya estaba
separado.

**La identidad finita.** Para los primeros `k` primos el auditor enumera los `2^k` subconjuntos y
comprueba, con `Fraction`, que

    Σ_T μ(T)/m_T − ∏_{p≤p_k}(1−1/m_p) = Σ_T μ(T)(D(T)−1)/P_T,
    D(T) = ∏_{p∈T} m_p / lcm_{p∈T} m_p.

A `k = 12` son `4096` subconjuntos y la identidad vale exactamente. El defecto no baja: `k=2` da
`5/36 = 0,138889`; `k=12`, `0,126175`. Converge a `0,1297`, no a cero.

**El grafo de colisiones.** Sobre los `669` primos `≤ 5000`, el grafo con arista `gcd(m_p,m_q) > 1`
tiene **una sola componente conexa y cero vértices aislados**: `69 620` aristas, de las cuales `68 841`
no tocan ni a `2` ni a `3`. No hay «grados de libertad» que factorizar: la hipótesis de independencia
no falla en un par, falla en la estructura entera.

**La serie.** `S(5000) = Σ_{d≤5000} μ(d)/m_d = 0,627 382 524` (denominador de `2057` dígitos), y su
defecto frente a `Σ μ(d)/P_d` es `0,129 806 093`, exactamente la suma `Σ μ(d)(D(d)−1)/P_d`. De ese
defecto total, el par `{2,3}` aporta `5/36 = 0,138 889` y **el resto aporta `−0,009 083`**: una
corrección que solo toque `{2,3}` no cierra la identidad, sobrecorrige. Hay `1485` libres de cuadrados
`d ≤ 5000` con `D(d) > 1` (de `3042`), el máximo es `D = 504` en `d = 3486`, y `1484` de esos `1485`
contienen un primo `≥ 5`.

**El censo.** `10^6: 372 588 = 333 333 + 39 255`; la base `M({5,6})` tiene densidad exacta
`1/5 + 1/6 − 1/30 = 1/3` y el residuo `0,039 255`. La tabla por clase módulo 30 está en la evidencia:
las diez clases de la base dan `33 333`/`33 334` cada una; las veinte residuales van de `712` (clase 29)
a `3 153` (clase 2). `ω(n)` de los resonantes `n ≤ 2000` reproduce `H73`: `4 / 194 / 464 / 81`.

**Auditoría.** `python3 -B scripts/defecto_independencia_h75.py --verificar`: **91 263 comprobaciones,
0 fallos, `CONFIRMADA`**, en `EVIDENCIA_DEFECTO_INDEPENDENCIA_H75.json`; manifiesto
`PUBLICACION_H75.json`, esquema `defecto-independencia-h75-v1`.

**Lo que no se prueba.** `defecto_par` es teorema para todo `a,b`; el grafo se mide hasta `5000` y **no**
se demuestra que sea conexo para todo primo; la serie se trunca en `d ≤ 5000`; la densidad de
Sanna–Tron sigue siendo literatura contrastada. La conexión con `exact-lattice-quantiles`
(`H_ELQ_91`, `L₅ = 85 085`) que se propuso como «puente» **no existe en este árbol** —la única mención
de `exact-lattice-quantiles` es la prosa de §18— y no se adopta. El único contacto con la parte
geométrica es el factor `6 = m_2 = m_3`; no hay aquí un teorema que lo conecte con `Z12`, y no se afirma.
## 88. `H76`: anatomía del grafo de colisiones — clasificación de aristas, rango ciclomático y el conector como 2-torsión

`H75` midió que el grafo `gcd(m_p, m_q) > 1` sobre los primos es una sola componente. Este hito
abre el grafo: qué conecta cada arista, cuánta redundancia tiene y de qué depende la conexidad.

**El periodo como `lcm` (kernel).** `periodo p a = lcm(p, a)` con `periodo_dvd_iff : m | n ↔ p | n ∧ a | n`,
`periodo_dvd_mul : m | p·a` y `factor_periodo`: **todo divisor del periodo divide al producto**.
Es la razón estructural de que toda arista venga de un factor de `p` o del rango.

**Las dos construcciones de arista.** `colision_cruzada` (un `r > 1` que divide a los dos rangos crea
arista) y `colision_directa` (un `r > 1` que divide a `p` y al rango del otro) son incondicionales.

**La clasificación es teorema (condicionada a `Primo`).** `Primo n` se define aquí sin `Nat.Prime`
(no existe en este entorno) como `1 < n` + propiedad de Euclides + divisores triviales.
`clasificacion_arista` demuestra que toda arista entre primos distintos `p ≠ q` es de una de tres
formas y **no hay cuarta**:

```
(r = p ∧ r | b)  ∨  (r = q ∧ r | a)  ∨  (r | a ∧ r | b)
```

es decir: directa desde `p` (el conector es el propio nodo y divide el rango del otro), directa desde
`q`, o cruzada (factor común de los dos rangos). Todo lo demás es medición.

**Anatomía medida (`p ≤ 5000`, 669 primos).** De `69 620` aristas, `1 014` son solo directas, `68 253`
solo cruzadas y `353` ambas: **`68 606` (98,5 %) son cruzadas** y solo `1 367` tocan un extremo como
factor. La única arista **mutua** es `(2,3)`: es la única en que cada primo divide al rango del otro.
Hay `165` conectores distintos (`r` con clase de tamaño ≥ 2), de `2` a `2 467`; los tamaños de las
cliques mayores son `n_2 = 224`, `n_3 = 248`, `n_5 = 143`, `n_7 = 97`, `n_11 = 62`, `n_13 = 49`. La
unión de las `Σ C(n_r,2) = 77 467` aristas de clique **contiene** a las `69 620` aristas del grafo
(razón `0,899`): el grafo es casi la unión de sus cliques de conector, pero no exactamente.

**El conector es 2-torsión.** Para todo conector `r ≠ p` de `p` se cumple `r | p − 1` o `r | p + 1`
(`830` y `761` de `1 368` pares, `223` pares cumplen ambas): `p² ≡ 1 (mod r)` y el conector actúa como
involución mód `r`. **Cero violaciones.** Es la consecuencia medida de la ley de aparición
`z(p) | p ± 1` (literatura, no teorema del árbol; la única excepción es `p = 5` con `z = 5`).

**Vecindad exacta y grados.** Para los `669` nodos, el conjunto de vecinos calculado por unión de
clases de factor **coincide** con el calculado por `gcd` directo: la estructura de vecindad es
exactamente la de las cliques de conector. Grados: mínimo `1` (¡hay `42` hojas!), máximo `497` en
`p = 3361`; le siguen `1321` (`482`) y `241` (`464`). Hay **`49` puentes**: el grafo es conexo pero no
2-conexo; la conexidad pasa por pocas aristas y no por vértices dominantes.

**Rango ciclomático = los grados de libertad reales.** `b₁ = E − V + C` mide las aristas que sobran
sobre un árbol generador. En siete cortes:

| cota `p ≤` | V | E | C | `b₁` | `b₁/V²` |
|---|---|---|---|---|---|
| 100 | 25 | 111 | 1 | 87 | 0,1392 |
| 500 | 95 | 1 358 | 1 | 1 264 | 0,1401 |
| 1 000 | 168 | 4 384 | 1 | 4 217 | 0,1494 |
| 2 000 | 303 | 14 444 | 1 | 14 142 | 0,1540 |
| 5 000 | 669 | 69 620 | 1 | 68 952 | 0,1541 |
| 10 000 | 1 229 | 234 773 | 1 | 233 545 | 0,1546 |
| 20 000 | 2 262 | 798 637 | 1 | 796 376 | 0,1556 |

`b₁` **crece como `V²`** con razón estable `0,154–0,156` (`8 b₁ ≥ V²` en los siete cortes): la
redundancia no es un defecto pequeño que se pueda factorizar, es cuadrática. Ésta es la lectura
honesta de «grados de libertad»: **redundancia de restricciones**, no componentes independientes.

**La conexidad no depende de los nodos pequeños.** Al borrar `{2,3}` quedan `68 841` aristas y `1`
componente; `{2,3,5}` → `68 699` y `1`; `{2,3,5,7}` → `68 412` y `1`; `{2,3,5,7,11,13}` → `68 083`
aristas sobre `663` nodos y **sigue siendo una sola componente**. La conexidad no la sostiene ningún
vértice pequeño.

**La ventana pequeña es disconexa, pero el umbral es diminuto.** Entre los ocho primeros primos hay
`10` aristas de `28` parejas, y el grafo tiene **dos componentes**: `{5,11}` (grado de `5` igual a `1`)
y el resto; en la ventana mínima `5` y `7` no se tocan (`sin_arista_cinco_siete`). Eso sugería un
fenómeno asintótico, y **la medición lo refuta**: añadiendo un primo cada vez y contando componentes,
el último primo disconexo es `29` y desde `31` hasta `20 000` el grafo es **conexo en todos los casos**
(`2 254` de `2 262` primos dan una sola componente; los `8` restantes son los de la ventana mínima). El
umbral de conexidad es `31`, no el infinito.

**Densidad de una escala, esqueleto de otra.** Si se permite solo el conector `r ≤ 100`, el grafo ya
tiene el `99,7 %` de las aristas (`68 576` de `69 620`), pero quedan `96` componentes: `574` de los `669`
primos tienen algún conector pequeño y `95` no tienen ninguno. El menor conector que hace falta para
atar el grafo entero, `R*(P)`, cumple `R*/P ∈ [0,47, 0,50)` en los seis cortes (`239/500`,
`499/1 000`, `997/2 000`, `2 467/5 000`, `4 987/10 000`, `9 907/20 000`): **el esqueleto que conecta son
las aristas directas de primo grande** (`p | α_q` con `p ≈ P/2`), no los conectores pequeños.

**El grafo es, numéricamente, un grafo de intersección aleatoria.** Con `n_r` = número de primos con
conector `r` y `ρ_r = n_r/V`, el modelo `E ≈ C(V,2)·(1 − ∏_r (1 − ρ_r²))` —que solo usa los tamaños de
clase— predice las aristas con error `+2,5 %` a `V = 95`, `−0,9 %` a `V = 669` y `−0,8 %` a `V = 2 262`.
Es decir: `0,155` **no es una constante misteriosa**, es la densidad del grafo de intersección aleatoria
asociado al perfil de conectores; su valor límite queda determinado por `Σ_r ρ_r²`. El contraste se
calcula con `Fraction` en el auditor y se exige error `≤ 3 %` en los seis cortes.

**Lo que el grafo NO es: no es el grafo de suavidad de `p² − 1`.** Toda arista de cruce está contenida
en el grafo `gcd((p²−1), (q²−1)) > 1` (un conector `r ≠ p,q` divide a `p ± 1`), con **cero excepciones**,
pero la contención es estricta: el grafo de suavidad tiene `223 445` aristas frente a `68 748` de cruce,
un `30,8 %`. La ley de 2-torsión es **necesaria pero no suficiente**: `z(p)` es un selector mucho más
fino que la suavidad de `p² − 1`, y esa diferencia es justamente lo que hay que explicar.

**Certificado en Lean.** `AnatomiaColisionesH76.lean` (234 líneas, `24` teoremas): `periodo_dvd_iff`,
`periodo_dvd_mul`, `periodo_pos`, `factor_periodo`, `colision_cruzada`, `colision_directa`, `Primo`,
`primo_uno_lt`, `primo_dvd_mul`, `primo_dvd_self`, `clasificacion_arista`, los ocho `periodo_*`, y
cinco testigos por `decide`: `arista_siete_trece`, `arista_cruzada_dos_diecisiete`, `mutua_dos_tres`,
`sin_arista_cinco_siete`, `aristas_ocho = 10`, `cinco_una_arista = 1`. Axiomas: `propext`, `Quot.sound`
(nada más). `0 sorry`, `0 native_decide`, `lake build` RC 0 (164 jobs).

**Auditoría.** `python3 -B scripts/anatomia_colisiones_h76.py --verificar`: **10 499 comprobaciones,
0 fallos, `CONFIRMADA`** en `EVIDENCIA_ANATOMIA_COLISIONES_H76.json`; manifiesto `PUBLICACION_H76.json`,
esquema `anatomia-colisiones-h76-v1`.

**Lo que no se prueba.** `clasificacion_arista` es teorema **condicionado a `Primo`**: la primalidad de
los nodos la comprueba la criba, no el kernel (no hay `Nat.Prime` en este entorno). La conexidad para
todo primo **no se demuestra**: se mide en **todos** los primos entre `31` y `20 000`. El crecimiento
`b₁ ~ 0,155 V²`, la ley `R*/P ≈ 1/2` y el modelo de intersección aleatoria (error `≤ 3 %`) son razones y
contrastes medidos, no límites ni teoremas. `z(p) | p ± 1` y la lectura «2-torsión» son literatura
contrastada más medición exhaustiva, no teorema. Y no se afirma nada sobre `Z12`: el único contacto con
la parte geométrica sigue siendo `6 = m_2 = m_3`.

## 89. `H77`: descenso a la base `{2}` con la excepción `5`, el conector cerrado por `lcm` y la topología del complejo de conectores

`H76` dejó abiertas dos cosas: (a) que las clases de conector `C_r = {p : r | m_p}` son cerradas por
intersección, y (b) de qué depende realmente la conexidad. `H77` demuestra (a) en el kernel, reduce (b) a
**un solo input aritmético** y mide la topología que queda al rellenar las cliques.

**Cierre por `lcm` (teorema).** `clase_cierre` prueba `lcm(r,s) | m ↔ r | m ∧ s | m` con
`Nat.lcm_dvd_iff`; `clase_lcm_es_interseccion` lo lee como `C_r ∩ C_s = C_{lcm(r,s)}`, y
`conectores_cerrados` que el conector `lcm r s` recorta exactamente la intersección. Es la identidad
que convierte la familia `{C_r}` en algo más que un hipergrafo: las intersecciones son otra clase.

**Descenso (teorema).** `arista_de_divisor`: si `r > 1` divide al rango `α_p`, entonces
`(p, α_p) ~ (r, α_r)`. `divisor_menor`: si `α_p < p`, ese vecino es **menor** que `p`. Con el cierre
transitivo `Conecta` de `Colisiona`, `conecta_por_descenso` demuestra que una función que baja
estrictamente fuera de la base y de un conjunto de excepciones conecta todo con la base;
`conecta_de_rangos` y `conexidad_de_alfa_menor` lo instancian en los periodos. El resultado:

> **la conexidad del grafo de colisiones se sigue de `α_p < p` para todo primo `p ∉ {2,5}`, más el
> puente `5 — 31 — 3 — 2`.**

**Un defecto encontrado y corregido al revisar `H77`.** La primera versión de `conecta_por_descenso`
cuantificaba `∀ p, 0 < p` y pedía la bajada `f p < p` también en `p = 1`. Eso hace las hipótesis
**insatisfacibles** (`1 < f 1` por `hr` y `f 1 < 1` por la bajada), de modo que el teorema era
*vacuo*: verdadero y no aplicable. Se corrigió la firma a `2 ≤ p` —el dominio real, los primos— en
`conecta_por_descenso`, `conecta_de_rangos` y `conexidad_de_alfa_menor`; el enunciado de arriba es el
que ahora tiene una instancia posible. Queda anotado porque el modo de fallo (cuantificar de más y
volver vacuo un teorema) no lo detecta el compilador, solo la lectura.

El `5` es la única excepción que no baja: `α_5 = 5`, pero `5 | α_31 = 15`, y `31` baja a `3`. La cadena
correcta es **`11 → 5 → 31 → 3 → 2`**, no `11 → 2` (verificado en el kernel: `cadena_once_cinco`,
`cadena_cinco_tres`, `cadena_cinco_dos`, `cadena_once_dos`).

**El input aritmético, medido sin circularidad.** `α_p = z(p)/gcd(z(p),2)` y `m_p = lcm(p, α_p)`.
`z(p)` se calcula por divisores de `p ± 1` hasta `10⁶` y, para **todo** `p ≤ 20 000`, por iteración
directa de Fibonacci **sin suponer cota**: `0` discrepancias. La prueba de minimalidad (`z/q` no es
período para ningún primo `q | z`) se aplica en todo el rango. Resultado: `z(p) | p ± 1` en todos los
primos `≤ 10⁶` salvo `p = 5` (`z(5) = 5`), y `α_p < p` para todo primo salvo `2` y `5`. El máximo de
`α_p/p` es **`2/3` en `p = 3`** (`α_3 = 2`), no `0,4999…`; incluyendo excepciones, `3/2` en `p = 2`.

**Por qué `α_p < p` no es una «ley empírica».** No se postula aquí: es **corolario del teorema de Lucas
(1878)**, `z(p) | p − (5/p)`, con `(5/p)` el símbolo de Legendre. Si `(5/p) = 1`, `z(p) | p − 1 < p`, y
`α_p ≤ z(p) < p`. Si `(5/p) = −1`, `z(p) | p + 1`, luego `z(p) ≤ p + 1`; como `z(p) = p` es imposible
(`p ∤ p + 1`), o bien `z(p) < p` y ya está, o bien `z(p) = p + 1`, que es **par** (con `p` impar), de
donde `α_p = (p+1)/2 < p`. Escapan solo `p = 2` (`α_2 = 3`) y `p = 5` (`z(5) = 5`, `α_5 = 5`). La
medición hasta `10⁶` no *descubre* la desigualdad: la **contrasta** contra una prueba de 1878, y el
contraste no es circular porque el auditor calcula `z(p)` buscando divisores de `p ± 1` —sin invocar
Lucas— y después comprueba la conclusión. La cadena es: Lucas (cita, `H79` la formaliza) →
`α_p < p` (corolario) → `conecta_por_descenso` (kernel, aquí) → conexidad. Lo que `H77` demuestra es la
**implicación** `α_p < p ⇒ conexidad`.

**La topología: complejo de conectores, no nervio del grafo de conectores.** Cada `C_r` es una clique
del grafo (`colision_cruzada`). Rellenando cada clique se obtiene

```
X = ∪_r Δ(C_r),     C_r = {p primo : r | m_p}.
```

Dos hechos medidos y uno clásico:
- **`X` y el grafo comparten `1`-esqueleto.** Se verifica par a par en `p ≤ 5 000`: `{p,q}` es arista de
  `X` syss `C_p ∩ C_q ≠ ∅` syss `gcd(m_p,m_q) > 1`. Cero discrepancias en los dos sentidos: el grafo es
  el `1`-esqueleto de `X`, no solo un subconjunto.
- **Por tanto `X = grafo` + `2`-celdas (y superiores), luego `b₁(X) ≤ b₁(grafo)`.** Los Betti que se
  calculan son los del nervio de `{Δ(C_r)}`, que por el **lema del nervio** (clásico, no formalizado)
  es homotópicamente equivalente a `X`: la intersección de dos clases es `C_{lcm(r,s)}`, otra clase,
  luego un simplex (`clase_lcm_es_interseccion`, kernel). Se comprueba además
  `|C_r ∩ C_s| = |C_{lcm(r,s)}|` en una ventana de conectores.
- **`X` no es el complejo de bandera del grafo de conectores.** El complejo de bandera de
  `r ~ s ⇔ gcd(m_r,m_s) > 1` (vértices = conectores) **no** es el nervio: rellenar el triángulo de una
  clique cambia `χ`. Ejemplo mínimo: `C₁ = {a,b,c}`, `C₂ = {a,b}`, `C₃ = {b,c}` da `χ(unión) = 1`
  frente a `χ(grafo) = 0`. Lo válido es la cadena `b₁(bandera del grafo de colisiones) ≤ b₁(X) ≤
  b₁(grafo)`: la bandera del grafo de colisiones tiene los mismos vértices y aristas que `X` y rellena
  **todos** los triángulos del grafo, tenga o no conector común, así que es un supercomplejo.

**La medida (8 cortes, `GF(2)` contrastado con `GF(3)` y `GF(5)`; rangos y Betti idénticos en todos).**

| `p ≤` | `V` | simplices | Betti del complejo | `b₁/V` | `b₂/V` | `b₁`(grafo) | `b₁(X)/b₁(grafo)` | dim. hom. |
|---|---|---|---|---|---|---|---|---|
| 1 000 | 168 | `[168,338,166,21]` | `[1,26,0,0]` | 0,1547 | 0 | 4 217 | 0,0062 | 1 |
| 2 000 | 303 | `[303,663,374,65,2]` | `[1,52,2,0,0]` | 0,1716 | 0,0066 | 14 142 | 0,0037 | 2 |
| 5 000 | 669 | `[669,1567,1005,211,9]` | `[1,115,19,0,0]` | 0,1719 | 0,0284 | 68 952 | 0,0017 | 2 |
| 10 000 | 1 229 | `[1229,3018,2112,528,37]` | `[1,216,47,0,0]` | 0,1757 | 0,0382 | 233 545 | 0,0009 | 2 |
| 20 000 | 2 262 | `[2262,5828,4406,1272,115]` | `[1,395,80,3,0]` | 0,1746 | 0,0353 | 796 376 | 0,0005 | 3 |
| 50 000 | 5 133 | `[5133,13720,11200,3678,442,10]` | `[1,871,254,17,0,0]` | 0,1696 | 0,0494 | — | — | 3 |
| 100 000 | 9 592 | `[9592,26367,22650,8093,1141,42]` | `[1,1564,494,50,0,0]` | 0,1630 | 0,0515 | — | — | 3 |
| 200 000 | 17 984 | `[17984,50881,45855,17822,2933,155,1]` | `[1,2938,965,114,1,0,0]` | 0,1633 | 0,0536 | — | — | 4 |

`b₀ = 1` en los ocho cortes. Como `X` y el grafo comparten `1`-esqueleto, `b₀(X) = 1` **certifica** que
el grafo de colisiones es conexo hasta `2·10⁵`; es la misma conclusión que `H76` midió por componentes,
ahora con un invariante que además dice *cuánto* sobra.

**La conjetura puesta a prueba, y refutada.** `H77` formula `H_k = 0` para `k ≥ 2` —la lectura
puramente `1`-dimensional de los «grados de libertad» de `H76`— con falsador explícito: *un corte con
`b₂ > 0`*. `H76` nunca escribió esa conjetura; aquí se declara como conjetura formulada **y medida en
la misma corrida**, no como predicción pre-registrada. Resultado: **refutada desde `P = 2 000`**, y la
dimensión homológica sube `1 → 2 → 3 → 4`.

**El dato geométrico verdadero.** Rellenar las cliques de conector mata el **`99,4 %`–`99,95 %`** de los
ciclos del grafo (`b₁(X)/b₁(grafo)` cae de `0,0062` a `0,0005`): la redundancia cuadrática de `H76` es
casi toda «triángulos que se rellenan», no ciclos independientes. Pero queda un residuo
**genuinamente superior**: `b₁/V` se mantiene en `0,16–0,18` y `b₂/V` **crece** de `0,0066` a `0,0536`.
La lectura `1`-dimensional es insuficiente, y el objeto correcto es el complejo `X`, no el grafo.

**Certificado en Lean.** `DescensoNervioH77.lean` (240 líneas, `22` teoremas): `clase_cierre`,
`clase_interseccion`, `conectores_cerrados`, `clase_lcm_es_interseccion`, `arista_de_factor_comun`,
`periodo_self`, `arista_de_divisor`, `divisor_menor`, `Conecta` (inductivo),
`colisiona_simm`, `conecta_de_arista`, `conecta_por_descenso`, `conecta_de_rangos`,
`conexidad_de_alfa_menor`, y los testigos `cadena_cinco_treinta_y_uno`, `cadena_treinta_y_uno_tres`,
`cadena_dos_tres`, `cadena_once_cinco`, `cadena_cinco_tres`, `cadena_cinco_dos`, `cadena_once_dos`,
`descenso_diecisiete_tres`, `tres_menor_diecisiete`. `#print axioms` ⊆ `[propext, Classical.choice,
Quot.sound]` en las `22`; los siete testigos `cadena_*`, `tres_menor_diecisiete` y
`conecta_por_descenso` no usan ninguno, `divisor_menor` solo `propext`, y el resto `propext` y
`Quot.sound`; `0 sorry`, `0 native_decide`, `lake build` RC 0 (166 jobs).

**Auditoría.** `python3 -B scripts/descenso_nervio_h77.py --verificar`: **1 023 408 comprobaciones,
0 fallos, `CONFIRMADA`** en `EVIDENCIA_DESCENSO_NERVIO_H77.json`; manifiesto `PUBLICACION_H77.json`,
esquema `descenso-nervio-h77-v1`.

**Lo que no se prueba.** `z(p) | p − (5/p)` (Lucas, 1878) es literatura citada, **no** teorema de este
kernel; por eso `α_p < p` entra aquí como corolario de una cita contrastada y no como resultado propio.
El lema del nervio es clásico y **no** está formalizado aquí; del kernel solo se usa el cierre
por `lcm`. Los Betti son de `GF(2)`, coincidentes con `GF(3)` y `GF(5)`: **no se dice nada sobre
torsión**. `b₁/V` y `b₂/V` son razones medidas, no límites. Y no se afirma ninguna lectura `Z12` ni de
«geometría sagrada»: el único contacto con la parte geométrica sigue siendo `6 = m_2 = m_3`.

## 90. `H78`: el kernel de Lucas, la densidad de cada conector, la identidad de `χ` y la forma de Smith sin torsión

`H77` (§89) dejó dos deudas escritas: `α_p < p` era **literatura citada**, no teorema del kernel, y
los Betti se habían medido sólo sobre `GF(2)`, `GF(3)` y `GF(5)` — campos que **no deciden** si
`H_*(X; ℤ)` tiene torsión. `H78` cierra la primera en el kernel y mide la segunda, además de poner
número a lo que `H77` usaba como conjunto: cuántos primos caen en cada `C_r`.

**`H78a`: el input aritmético, ahora teorema.** `LucasDescensoH78.lean` (244 líneas, 11 teoremas)
toma como **hipótesis** la parte aritmética de Lucas (1878) —`z(p) | p − 1` o `z(p) | p + 1` para
`p` primo distinto de `2`— y demuestra:

- `alfa_menor_de_divisor`: si `z | p − 1 ∨ z | p + 1`, entonces `alfa z < p`. Los tres casos de §89:
  divisor propio de `p − 1`; divisor propio de `p + 1` (`2z ≤ p + 1`); y `z = p + 1`, que es **par**
  por `dos_dvd_succ_of_primo`, donde `alfa z = (p+1)/2`. No usa la minimalidad de `z`: vale para
  cualquier múltiplo del período.
- `primo_de_irreducible`: la propiedad de Euclides sale del `gcd`
  (`Nat.Coprime.dvd_of_dvd_mul_right`), sin teorema fundamental de la aritmética.
- `existe_factor_propio` y `existe_primo_dvd`: todo entero `≥ 2` tiene un factor primo, por inducción
  fuerte. Es el reemplazo de `Nat.minFac`/`Nat.find`, que en este árbol core no existen.
- `conexidad_de_lucas`: con `hdiv` (Lucas), `2 ≤ alfa (z p)` y el puente `5 — 31 — 3 — 2`, **todo
  primo conecta con `m_2`**. La inducción fuerte baja por un factor primo `r < p` del rango y usa
  `arista_de_factor_comun` + `Conecta` de `H77`; como el paso aritmético sólo está probado para
  primos, el descenso se cuantifica sobre `Primo`, no sobre `2 ≤ n`.

La cadena queda cerrada en el kernel: **Lucas (cita; su parte aritmética es la hipótesis) →
`α_p < p` (teorema) → factor primo del rango (teorema) → conexidad (teorema)**. `#print axioms`:
`alfa_cuatro/seis/cinco/tres` sin axiomas; `alfa_le` y `dos_dvd_succ_of_primo` sólo `[propext]`;
`alfa_menor_de_divisor` y `primo_de_irreducible` `[propext, Quot.sound]`; los tres últimos
`[propext, Classical.choice, Quot.sound]`. `0 sorry`, `0 native_decide`, `lake build` RC 0 (168 jobs).

**`H78b`, primera medición: la densidad de cada clase.** Sobre los `25 997` primos `≤ 3·10⁵`, con
`p | r` excluido (ahí la pertenencia es trivial), y predicciones en `Fraction` exacta:

| `r` | `δ(C_r)` medido | predicción | desvío |
|---|---|---|---|
| `2` | 0,333962 | `1/3` = 0,333333 | +0,000629 |
| `3` | 0,374582 | `3/8` = 0,375000 | −0,000418 |
| `4` | 0,167135 | `1/6` = 0,166667 | +0,000468 |
| `5` | 0,207601 | `5/24` = 0,208333 | −0,000732 |
| `7` | 0,145748 | `7/48` = 0,145833 | −0,000085 |
| `8` | 0,083471 | `1/12` = 0,083333 | +0,000138 |
| `9` | 0,124861 | `1/8` = 0,125000 | −0,000139 |
| `11` | 0,091857 | `11/120` = 0,091667 | +0,000190 |
| `13` | 0,077394 | `13/168` = 0,077381 | +0,000013 |
| `16` | 0,041774 | `1/24` = 0,041667 | +0,000107 |
| `25` | 0,042043 | `1/24` = 0,041667 | +0,000376 |
| `125` | 0,008655 | `1/120` = 0,008333 | +0,000322 |
| `6` | 0,126053 | `1/8` = 0,125000 | +0,001053 |
| `15` | 0,077817 | `5/64` = 0,078125 | −0,000308 |
| `21` | 0,054660 | `7/128` = 0,054688 | −0,000028 |
| `10` | 0,035543 | `5/72` = 0,069444 | **−0,033901** |

Las leyes: para primo impar `ℓ`, `δ(C_ℓ) = ℓ/(ℓ²−1)`; para `2^e`, `δ(C_{2^e}) = 2/(3·2^e)`; para
potencia impar, `δ(C_{ℓ^e}) = ℓ^{2−e}/(ℓ²−1)`; y el producto de las densidades de las potencias de
primos distintas. La banda pre-registrada es `|desvío| ≤ 1/400 = 0,0025`; el máximo medido en los
`45` primos impares `< 200` es `0,001080` (`ℓ = 19`) y en las `7 + 23` potencias `0,000700`.

**La excepción, y por qué es `10`.** La ley multiplicativa **falla exactamente cuando `10 | r`**, y no
por poco: `δ(C_10)` es `924/25 997 = 0,035543` frente a `5/72 = 0,069444`, cociente `0,5118`. Lo mismo
en `20, 30, 40, 50, 70, 90, 110, 130, 150, 210`, con cociente entre `0,4520` y `0,5773` — la banda
`[1/3, 3/5]` estaba escrita antes de correr. La causa está en dos equivalencias que el auditor
comprueba sobre los `25 997` primos: `2 | m_p ⟺ v_2(z(p)) ≥ 2` (para `p` impar) y `5 | m_p ⟺ 5 | z(p)`
(para `p ≠ 5`). Si los dos sucesos fueran independientes, entre los `5 397` primos con `5 | z` habría
`5 397 · 0,334 ≈ 1 803` con `v_2(z) ≥ 2`; hay **`924`**, es decir `924/5 397 = 44/257 = 0,1712`, la
mitad de la base `8 682/25 997`. Se mide el hecho y se enuncia la excepción como banda, **no** como
ley: la anticorrelación entre `5 | z(p)` y `v_2(z(p)) ≥ 2` no se demuestra aquí.

**Segunda medición: la identidad de `χ`.** Con `n_L = #{p : L | m_p}`, el auditor recorre los
símplices no vacíos del nervio y verifica

```
χ = Σ_{σ ≠ ∅} (−1)^{|σ|−1} · 1[n_{lcm σ} > 0]
```

en tres pasos: el indicador vale `1` en todos los símplices (y hay tantos productos `lcm σ` con
`n_L > 0` como símplices —`135 631` en `P = 2·10⁵`— porque el lcm determina el conjunto por
factorización única); la suma con indicador coincide con el conteo `Σ_k (−1)^k |S[k]|`; y ese número
es el de `H77`:

| `P` | símplices | `χ` | objetivo |
|---|---|---|---|
| 1 000 | 693 | −25 | −25 |
| 2 000 | 1 407 | −49 | −49 |
| 5 000 | 3 461 | −95 | −95 |
| 10 000 | 6 924 | −168 | −168 |
| 20 000 | 13 883 | −317 | −317 |
| 50 000 | 34 183 | −633 | −633 |
| 100 000 | 67 885 | −1 119 | −1 119 |
| 200 000 | 135 631 | −2 085 | −2 085 |

Hasta `P = 20 000` se añade **Euler–Poincaré contra `GF(2)`**: se calculan los Betti del nervio por
rango de las diferenciales y se comprueba `Σ_k (−1)^k b_k = χ`; salen `[1,26,0,0]`, `[1,52,2,0,0]`,
`[1,115,19,0,0]`, `[1,216,47,0,0]` y `[1,395,80,3,0]`, los mismos que `H77` midió para `X`. Que dos
complejos distintos den el mismo Betti es la sombra numérica del lema del nervio, no su prueba.

**Tercera medición: la profundidad del descenso.** Sucesor `s(p) = minFac(α_p)` para `p ∉ {2,5}`,
`s(2)` terminal y `s(5) = 31` (el puente). En los `25 997` primos: `s(p) < p` en **todos** salvo `2` y
`5` —cero excepciones—, `s(31) = 3`, y la cadena de `11` es `11 → 5 → 31 → 3 → 2`, como debía ser.
Los pasos hasta `2`, `h(p)`:

| `h` | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| primos | 1 | 8 682 | 9 386 | 2 930 | 3 568 | 1 116 | 238 | 63 | 8 | 3 | 1 | 1 |

La distribución **no** es monótona: `h = 4` tiene más primos que `h = 3` porque `h(5) = 3` y todos los
que caen en `5` cuentan cuatro. El máximo es `11`, en `p = 86 371`. Es un dato del rango medido, no un
límite.

**Cuarta medición: forma normal de Smith, sin torsión.** Para `P = 1 000, 2 000, 5 000` se lleva cada
diferencial `∂_d` del nervio a forma de Smith con operaciones de fila y columna **unimodulares**
enteras (autotest del algoritmo: `diag(6,10) → (2,30)`, `diag(4,6) → (2,12)`, más una matriz no
diagonal):

| `P` | dimensiones | rangos `∂_1 … ∂_D` | Betti | invariantes `> 1` |
|---|---|---|---|---|
| 1 000 | `[168,338,166,21]` | `[167,145,21]` | `[1,26,0,0]` | ninguno |
| 2 000 | `[303,663,374,65,2]` | `[302,309,63,2]` | `[1,52,2,0,0]` | ninguno |
| 5 000 | `[669,1567,1005,211,9]` | `[668,784,202,9]` | `[1,115,19,0,0]` | ninguno |

Todos los factores invariantes no nulos son `1`. Un `1` ya está en forma de Smith —no hay que imponer
`d_i | d_{i+1}` cuando no queda nada que dividir—, luego `H_*(X; ℤ)` es **libre** en esos tres cortes:
los Betti de `GF(2)` de `H77` no estaban perdiendo `2`-torsión ni `p`-torsión. Los rangos coinciden
uno a uno con los de `GF(2)`, y los Betti con `H77`: medido, no supuesto.

**Auditoría.** `python3 -B scripts/densidades_snf_h78.py --verificar`: **78 177 comprobaciones, 0
fallos, `CONFIRMADA`** en 57 s, en `EVIDENCIA_DENSIDADES_SNF_H78.json`; manifiesto `PUBLICACION_H78.json`,
esquema `densidades-snf-h78-v1`.

**Lo que no se prueba.** Las densidades son **medición con banda**, no un teorema de límite: no se
demuestra que `δ(C_ℓ)` *sea* `ℓ/(ℓ²−1)`, sólo que hasta `3·10⁵` coincide con esa predicción dentro de
`1/400`. La multiplicatividad se refuta en `10 | r` y se describe con una anticorrelación **medida**,
no demostrada. La identidad de `χ` es contabilidad de Euler–Poincaré más el indicador; su lectura
topológica usa el lema del nervio, que es clásico y **no está formalizado**. El SNF se calcula en tres
cortes: no dice nada de torsión por encima de `P = 5 000`. El teorema de Lucas sigue siendo **cita**
(`H79` lo formaliza); aquí sólo se usa su parte aritmética como hipótesis. Y no se afirma ninguna
lectura `Z12` ni de «geometría sagrada»: el único contacto sigue siendo `6 = m_2 = m_3`.

## 91. `H79`: el desplazamiento 2-ádico de `z(p)`, las ocho clases y la cascada del `2`

`H78` (§90) dejó una deuda precisa: el descenso sobre primos se apoyaba en `z(p) | p − (5/p)`, y esa
entrada **no dice nada del `2`**. `H79` afina la entrada en el único primo que la congruencia no ve.
El principio organizador es una sola identidad, la *identidad maestra* de la ventana dorada.

**La identidad maestra.** Sea `φ = (1+√5)/2` y `u = −φ²` en `F_p[√5]`, con `z(p)` su orden
multiplicativo (que coincide con el *rank of apparition* de Fibonacci —el menor `d` con `F_d ≡ 0 mod p`—
y se comprobó la igualdad para todo `p < 200`). Con `n = (p − (5/p))/2`, donde `(5/p)` es el símbolo
de Legendre, vale

```
u^n = (−1/p).
```

La identidad no se demuestra en el kernel —no hay `F_p[√5]` en el árbol core—: entra como **hipótesis**
en `H79a` y como **medición** en `H79b`. Su contenido es una dicotomía:

- signo `+1` (`p ≡ 1 mod 4`): `u^n = 1`, luego `z | n`;
- signo `−1` (`p ≡ 3 mod 4`): `u^n = −1`, luego `z | 2n` y `z ∤ n`.

Y esa dicotomía fija el exponente del `2` sin ambigüedad: si `z | 2n` pero `z ∤ n`, entonces `z` ha
consumido exactamente un factor `2` más que `n`.

**`H79a`: el desplazamiento, ahora teorema.** `ClasesDosAdicasH79.lean` (34 teoremas) construye `v₂`
desde cero, sin `Nat.factorization` ni librerías de valoraciones:

- `existe_descomposicion`: todo `n ≠ 0` se escribe `2^k · o` con `o` impar (inducción fuerte).
- `v₂_dvd_iff`: `2^j | n ⟺ j ≤ v₂ n`, apoyado en `pot_dvd_pot_mul_impar` (el factor impar no aporta
  ningún `2`; lema de Gauss de `H68`).
- `desplazamiento`: de `z | 2n` y `z ∤ n` se sigue `v₂ z = v₂ n + 1`. Se prueba descomponiendo
  `n = 2^a·o`, `z = 2^b·e` (`o, e` impares); `z ∤ n` fuerza `b = a + 1` y `e | o`. No usa ni la
  primalidad ni el signo de `5`: es el contenido **entero** de la identidad maestra por el lado del `2`.
- `v₂_dvd_mono`: de `z | m` se sigue `v₂ z ≤ v₂ m` (la mitad «signo `+1`»).
- Las ocho clases, con la aritmética de `p mod 8` (`v₂_uno_menos`, `v₂_tres_menos`, …) y las seis
  consecuencias deterministas (`clase_uno_menos`, …, `clase_siete_menos`).
- `dos_dvd_periodo_iff`: `2 | periodo p (α z) ⟺ 4 | z`; es la condición `v₂ z ≥ 2` de `H76`, ahora
  como teorema sobre el rango proyectivo.
- `cinco_dvd_de_z`: `5 | z ⟹ p ≡ ±1 mod 5`, el carril complementario que la identidad del `2` no ve.

`#print axioms`: todo dentro de `[propext, Classical.choice, Quot.sound]`; `0 sorry`, `0 native_decide`,
`lake build` RC 0 (170 jobs).

**`H79b`: las ocho clases, medidas.** Sobre los `78 498` primos `≤ 10⁶`, agrupados por
`(p mod 8, (5/p))` (el símbolo `(5/p)` sólo depende de `p mod 5`: `+1` si `p ≡ 1, 4 mod 5`), la
distribución de `v₂(z)` es:

| `p mod 8` | `(5/p)` | `N` | `v₂(z)` observado | predicción |
|---|---|---|---|---|
| `1` | `−1` | 9 823 | todo `0` | `0` (banda 0) |
| `5` | `−1` | 9 837 | todo `0` | `0` (banda 0) |
| `3` | `+1` | 9 846 | todo `1` | `1` (banda 0) |
| `7` | `+1` | 9 850 | todo `1` | `1` (banda 0) |
| `3` | `−1` | 9 807 | todo `2` | `2` (banda 0) |
| `7` | `−1` | 9 819 | `3,4,5,6,…` | `v₂(p+1)` (exacto) |
| `5` | `+1` | 9 785 | `0: 4 901, 1: 4 884` | `≤ 1` |
| `1` | `+1` | 9 729 | cascada (abajo) | geométrica |

Las **cinco constantes** —`0, 0, 1, 1, 2`— y la fórmula `v₂(z) = v₂(p+1)` en `(7, −1)` se cumplen sin
una sola excepción en `58 982` primos. En `(7, −1)`, como `p ≡ 7 mod 8`, `v₂(p+1) ≥ 3`: el mínimo
observado es `3`, y el histograma `4903, 2459, 1217, 622, …` reproduce la valoración de `p+1`. Esta
fórmula es la que `H78` no podía ver: la congruencia `z | p+1` deja `z` con *al menos* un `2` de más,
y aquí queda exactamente uno.

**La cascada de la clase libre `(1, +1)`.** Es la única donde la identidad maestra no fija `v₂(z)` (con
signo `+1`, `z` divide a `n = (p−1)/2` y la parte impar queda libre). La ley medida es geométrica:

| `v₂(z)` | `0` | `1` | `2` | `3` | `4` | `5` | `6` |
|---|---|---|---|---|---|---|---|
| observado | 1 595 | 1 617 | 3 263 | 1 600 | 865 | 405 | 199 |
| predicción | `1/6` | `1/6` | `1/3` | `1/6` | `1/12` | `1/24` | `1/48` |

es decir `P(v₂ z = 0) = P(v₂ z = 1) = 1/6` y `P(v₂ z = j) = 1/(3·2^{j−2})` para `j ≥ 2`. En
particular `P(v₂ z ≥ 2) = 2/3`: medido `6 517/9 729 = 0,66985`, desvío `+0,0032` frente a la banda
`±1/60 = 0,0167` escrita antes de correr. La serie geométrica suma **exactamente** `1`
(`1/6 + 1/6 + 2/3`), comprobado con aritmética de `Fraction`, sin `float`.

**`(5, +1)`: mitad y mitad.** Con `z | (p−1)/2` y `v₂(p−1) = 2`, la cota del kernel es `v₂(z) ≤ 1`; la
medición dice que los dos valores aparecen a partes iguales: `4 901` con `0` y `4 884` con `1`. La
cota es teorema; el reparto es dato.

**El carril del `5`.** `cinco_dvd_de_z` prueba `5 | z ⟹ p ≡ ±1 mod 5`. La medición ve más: de los
`16 350` primos con `5 | z`, **todos** tienen `p ≡ 1 mod 5`; ni uno en `p ≡ 4 mod 5`. El refinamiento
es **medición**; el kernel sólo puede afirmar `±1`, y no se extrapola el `+1`.

**Las equivalencias de `H78`, ahora con `v₂` propio.** El auditor re-comprueba las dos equivalencias
que hacían de bisagra en §90 —`2 | m_p ⟺ v₂(z) ≥ 2` y `5 | m_p ⟺ 5 | z`— con `m_p = lcm(p, z/gcd(z,2))`:
ciertas en los `78 498` primos. La segunda es la que produce la excepción `10 | r` de `H78`; la primera
tiene ahora nombre en el kernel (`dos_dvd_periodo_iff`).

**Auditoría.** `python3 -B scripts/clases_dos_adicas_h79.py --verificar`: **526 669 comprobaciones, 0
fallos, `CONFIRMADA`** en 87 s, en `EVIDENCIA_CLASES_DOS_ADICAS_H79.json`; manifiesto
`PUBLICACION_H79.json`, esquema `clases-dos-adicas-h79-v1`. El bloque de la identidad maestra evalúa
`u^n` en `F_p[√5]` para los `78 496` primos impares `≠ 5`; el del desplazamiento separa `39 174` primos
con signo `+1` y `39 322` con signo `−1` y verifica `z | n` y `z | 2n, z ∤ n` respectivamente.

**Lo que no se prueba.** La identidad maestra (`u^n = (−1/p)`) es **medición** en `H79b` e
**hipótesis** en `H79a`; no se formaliza `F_p[√5]`. La existencia de `z` como orden multiplicativo y su
igualdad con el *rank of apparition* se comprueban numéricamente (`p < 200`), no en el kernel. La
distribución geométrica de la clase libre `(1, +1)` y el reparto mitad-y-mitad de `(5, +1)` son bandas
medidas, no teoremas de límite. Que `5 | z` fuerce `p ≡ 1 mod 5` (y no `±1`) es dato del rango, no
resultado. Y no se afirma ningún puente con `Z12` ni con «geometría sagrada»: el único contacto sigue
siendo `6 = m_2 = m_3`, y dos igualdades no son una teoría.

## 92. `H80`: el carril del `5` cerrado, el defecto de Helly corregido y la ley `ℓ/(ℓ²−1)`

`H79` dejó dos deudas. La primera era aritmética y explícita: `cinco_dvd_de_z` sólo alcanza
`p ≡ ±1 mod 5`, y el `+1` no se seguía de nada. La segunda era topológica y estaba mal planteada:
el plan de `H77` medía `δ_Helly = b₁(X) − b₁(nervio)`, y esa diferencia es **idénticamente cero** por
el lema del nervio. `H80` cierra la primera en el kernel, corrige la segunda contra el complejo
adecuado, y de paso destapa una ley aritmética que nadie había escrito: `P(ℓ | z(p)) = ℓ/(ℓ²−1)`.

**`H80a`: el carril del `5`, hasta el final.** `ClasesDosAdicasH79.lean` §8 añade once teoremas. El
contenido es una tabla de filas. Con `p ≠ 5` primo, `p mod 5 ∈ {1,2,3,4}` y la reciprocidad de Lucas
dice que `z | p − 1` cuando `p ≡ 1, 4 mod 5` y `z | p + 1` cuando `p ≡ 2, 3 mod 5`; de ahí:

- `cinco_no_dvd_de_dos`, `cinco_no_dvd_de_tres`: si `p ≡ 2, 3 mod 5` entonces `5 ∤ p + 1`.
- `cinco_no_dvd_de_cuatro`: si `p ≡ 4 mod 5` entonces `5 ∤ p − 1`.
- `cinco_dvd_z_imp_mod_cinco`: bajo Lucas refinado, `5 | z p ⟹ p ≡ 1 mod 5`.
- `carril_cinco_cerrado`: el enunciado en una línea, para todo primo `p ≠ 5`.
- `carril_cinco_direccion`: `p ≡ 4 mod 5 ⟹ 5 ∤ z p`, que es la forma útil para el grafo (ningún
  conector `5` fuera de `1 mod 5`).
- `cinco_dvd_z_signo`: las cuatro filas empaquetadas con el signo de Lucas como función.
- `cinco_dvd_z_excepcion`: `z 5 = 5 ⟹ 5 | z 5` y `5 mod 5 = 0`; la excepción es real, no un descuido
  de la hipótesis.
- `carril_dos_impar`, `carril_cinco_no_nulo`, `esqueleto_dos_cinco`: el esqueleto `(2, 5)`. Todo
  primo fuera de `{2, 5}` es impar y no nulo mod `5`, luego cae en `4 · 4 = 16` clases — que es
  exactamente `φ(40)`, el número de clases de `Q(ζ₄₀)`.

`#print axioms`: todo dentro de `[propext, Classical.choice, Quot.sound]`; `0 sorry`, `0
native_decide`; `lake build` RC 0 (170 jobs). La forma refinada de Lucas es **hipótesis** del kernel,
igual que en `H78`/`H79`: lo que se formaliza es la aritmética de `p mod 5`, no la reciprocidad.

**El converso se refuta, y el fallo tiene forma.** `p ≡ 1 mod 5` no fuerza `5 | z`. De los `19 617`
primos `≤ 10⁶` con `p ≡ 1 mod 5`, `16 350` tienen `5 | z` y `3 267` no; los testigos empiezan en
`211, 281, 421, 461, 521, 691, 881, 991, 1 031, 1 511, …`. No es ruido: **todos** los fallos cumplen
`(p − 1)/z(p) ≡ 0 mod 5`, es decir, el factor `5` de `p − 1` se queda en el cofactor y no entra en el
periodo. Necesidad y converso no son simétricos y el árbol no debe leerlos como equivalencia.

**Las 16 clases.** El esqueleto `(p mod 8, p mod 5)` es el del campo `Q(ζ₄₀)`, que contiene a
`Q(√5)`: `2` es inerte y `5` ramificado. Chebotarev predice densidad `1/16` en cada clase; medido
sobre `78 496` primos (incluidos `2` y `5`, que caen en sus clases), las `16` cuentas van de `4 850` a
`4 943` frente a `N/16 = 4 906`, desvío máximo `56`, banda `1/100` escrita antes de medir. Es
medición: no hay `Q(ζ₄₀)` en el árbol.

**La ley `ℓ+1`, y la ley que se sigue de ella.** El hallazgo de `H80` no es el `5`: es que el
contenido `ℓ`-ádico de `z` tiene una distribución exacta en forma. Con `n = (p − (5/p))/2` y
condicionando a `ℓ | n` (que es donde el presupuesto de `ℓ` existe), sobre `p ≤ 10⁶`:

| `ℓ` | `N` (`ℓ` divides `n`) | `P(ℓ | z | ℓ | n)` | `ℓ/(ℓ+1)` | `P(ℓ | z)` | `ℓ/(ℓ²−1)` | `P(ℓ | n)` | `1/(ℓ−1)` |
|---|---|---|---|---|---|---|---|---|
| `2` | 78 495 | — | — | 0.666781 | 0.666666 | 1.000000 | 1.000000 |
| `3` | 39 244 | 0.750458 | 0.750000 | 0.375195 | 0.375000 | 0.499955 | 0.500000 |
| `5` | 19 617 | 0.833460 | 0.833333 | 0.208293 | 0.208333 | 0.249914 | 0.250000 |
| `7` | 13 075 | 0.877476 | 0.875000 | 0.146162 | 0.145833 | 0.166571 | 0.166666 |
| `11` | 7 868 | 0.916878 | 0.916666 | 0.091903 | 0.091666 | 0.100235 | 0.100000 |
| `13` | 6 580 | 0.927355 | 0.928571 | 0.077737 | 0.077380 | 0.083826 | 0.083333 |
| `17` | 4 901 | 0.946337 | 0.944444 | 0.059086 | 0.059027 | 0.062437 | 0.062500 |
| `19` | 4 330 | 0.951270 | 0.950000 | 0.052474 | 0.052777 | 0.055162 | 0.055555 |
| `23` | 3 538 | 0.957885 | 0.958333 | 0.043174 | 0.043560 | 0.045072 | 0.045454 |
| `29` | 2 853 | 0.968804 | 0.966666 | 0.035212 | 0.034523 | 0.036346 | 0.035714 |
| `31` | 2 613 | 0.966704 | 0.968750 | 0.032180 | 0.032291 | 0.033288 | 0.033333 |

La fila `ℓ = 2` no lleva columnas condicionales porque `2 | n` siempre (`N = 78 495`): ahí lo
condicional y lo incondicional son la misma medida. Las cifras están copiadas de la salida del
auditor tal cual, **truncadas** a seis decimales (`decimal_racional`, aritmética entera), no
redondeadas; por eso los puntos decimales y no las comas de la prosa.

Las tres columnas no son tres leyes: la tercera es **exactamente** el producto de las dos últimas,
comprobado con `Fraction` y no con decimales,

```
P(ℓ | z) = P(ℓ | n) · P(ℓ | z | ℓ | n) = (1/(ℓ−1)) · (ℓ/(ℓ+1)) = ℓ/(ℓ²−1),
```

y la cola condicional es geométrica: `P(v_ℓ z = 0) = 1/(ℓ+1)`, `P(v_ℓ z = j) = ((ℓ−1)/(ℓ+1))·ℓ^{−(j−1)}`
para `j ≥ 1`. La serie suma `1` exactamente, en `Fraction`.

**La forma afilada de la ley.** La cola geométrica tiene una consecuencia que no usa la cola:
`P(v_ℓ z ≥ 2 | ℓ | n)` es esa misma cola sumada desde `j = 2`, luego
`P(v_ℓ z ≥ 2) = P(v_ℓ z = 0) = 1/(ℓ+1)`. El conteo es exacto sin estimar nada, porque
`v₂ = N − c₀ − c₁` no depende de dónde se corte el histograma:

| `ℓ` | `v_ℓ z = 0` | `v_ℓ z ≥ 2` | diferencia | diferencia / `N` |
|---|---|---|---|---|
| `2` | 26 156 | 26 142 | 14 | 0.000178 |
| `3` | 9 793 | 9 781 | 12 | 0.000305 |
| `5` | 3 267 | 3 278 | 11 | 0.000560 |
| `7` | 1 602 | 1 646 | 44 | 0.003365 |
| `11` | 654 | 673 | 19 | 0.002414 |
| `13` | 478 | 481 | 3 | 0.000455 |
| `17` | 263 | 264 | 1 | 0.000204 |
| `19` | 211 | 241 | 30 | 0.006928 |
| `23` | 149 | 146 | 3 | 0.000847 |
| `29` | 89 | 85 | 4 | 0.001402 |
| `31` | 87 | 73 | 14 | 0.005357 |

Todas dentro de la banda `max(1/200, (1/(ℓ+1))/10) + 30/N` escrita antes de medir. El átomo y la
cola alta pesan exactamente lo mismo —`1/(ℓ+1)` cada uno— y el nivel intermedio se lleva
`(ℓ−1)/(ℓ+1)`. La ley queda así determinada por dos números: el átomo `1/(ℓ+1)` y la razón `1/ℓ` del
escalón. Esa simetría es la predicción pre-registrada de `H81`: un modelo del átomo que no la
reproduzca está mal aunque acierte el átomo.

**Lo que la simetría descarta.** `1/(ℓ+1)` es exactamente `|B|/|GL₂(F_ℓ)|` con `B` un Borel, es decir
el índice del subgrupo que fija una recta de `F_ℓ²`, y también `1/|P¹(F_ℓ)|`. Ninguna de las dos
lecturas da un mecanismo: la condición de Frobenius «escindido/no escindido» tiene densidad `1/2`,
no `1/(ℓ+1)`, así que el átomo no es una condición de escisión disfrazada. Lo que sí es estructural
es la simetría: dice que «no tener `ℓ`» y «tener `ℓ²`» son el mismo suceso, que es lo que produce una
cobertura de grado `ℓ` uniforme en cada escalón — no un grupo de orden `ℓ+1`. Ése es el enunciado que
`H81` tiene que satisfacer, y es más fuerte que el átomo.

**Lo que la ley refuta.** El modelo obvio —`z` se comporta como el orden de un elemento aleatorio del
`ℓ`-Sylow, que da `P(ℓ | z | ℓ | n) = (ℓ−1)/ℓ`— está **medido y es falso**: `ℓ/(ℓ+1) − (ℓ−1)/ℓ =
1/(ℓ(ℓ+1))` es un exceso sistemático, `1/12` para `ℓ = 3`, `1/30` para `ℓ = 5`, muy por encima del
ruido. El otro modelo obvio —`z` es un divisor aleatorio de `n`, que da `1/2` en todas las filas—
también es falso. `z` **retiene** el `ℓ` más que un elemento aleatorio y más que un divisor
aleatorio, y el exceso es exactamente `1/(ℓ(ℓ+1))`. Ese `1/(ℓ+1)` es el único número de `H80` que no
sé explicar, y es lo que abre `H81`: no hay en el árbol ningún grupo de orden `ℓ+1` que lo produzca,
y no voy a inventarlo.

**El átomo del `5` es el mismo número que el fallo del converso.** En la fila `ℓ = 5`, el conjunto
condicionante `5 | n` es exactamente `{p ≡ 1 mod 5}`, y su átomo `P(v₅ z = 0)` son `3 267` primos:
los mismos `3 267` testigos que refutan el converso. El auditor lo exige como igualdad
(`atomo5_converso`), no como coincidencia: una sola estructura contada dos veces.

**`H80b`: el defecto de Helly, corregido.** El plan de `H77` comparaba `X = ⋃_r Δ(C_r)` con el
nervio de `{C_r}`; por el lema del nervio, `X` **tiene** el tipo homotópico del nervio, y `b₁(X) −
b₁(nervio) = 0` por construcción. El defecto con contenido compara `X` con **otro** complejo: el
*flag complex* del grafo de colisiones (`p, q` adyacentes si `gcd(m_p, m_q) > 1`), que llena todo
triángulo cuyos tres pares colisionen, mientras `X` sólo lo llena si hay un primo `r` que divide a los
tres `m_p` a la vez (`gcd(m_i, m_j, m_k) > 1`). Es decir: `δ_Helly = b₁(X) − b₁(Flag) ≥ 0` mide el
fallo de Helly de la familia `{C_r}`. Medido, sobre `m_p = lcm(p, z(p)/gcd(z(p),2))`:

| `P` | `V` | `E` | triángulos `Flag` | triángulos `X` | `b₁(Flag)` | `b₁(X)` | `δ_Helly` |
|---|---|---|---|---|---|---|---|
| 100 | 25 | 111 | 259 | 241 | 0 | 5 | 5 |
| 200 | 46 | 316 | 1 307 | 1 243 | 0 | 10 | 10 |
| 300 | 62 | 623 | 3 916 | 3 721 | 0 | 12 | 12 |
| 500 | 95 | 1 358 | 12 755 | 12 092 | 0 | 18 | 18 |
| 1 000 | 168 | 4 384 | 80 115 | 76 167 | 0 | 26 | 26 |
| 2 000 | 303 | 14 444 | 494 365 | 473 210 | 2 | 52 | 50 |

`b₁(X)` reproduce exactamente el `b₁` del nervio de `H77` en `1 000` (`26`) y `2 000` (`52`): el lema
del nervio, comprobado a mano sobre el mismo objeto. Y el flag es **casi rígido en grado 1**: `b₁(Flag)
= 0` hasta `P = 500` y vale `2` en `2 000`. Casi toda la homología es no-Helly: en `P = 2 000`, de
`494 365` triángulos del flag sólo `21 155` son de `X` (`4 231/98 873`), y esos triángulos que el test
por pares acepta y el test simultáneo rechaza sostienen `50` de los `52` ciclos.

**Torsión: no hay.** Para un `2`-complejo, la torsión de `H₁` es la de `coker(d₂)` (`ker d₁` es
sumando directo de `ℤ^E` porque `d₁` es suprayectiva). Con SNF exacta sobre `ℤ` en `P = 100, 200, 300`
los invariantes son todos `1` (`82`, `261`, `550` invariantes, `0` no triviales) y el rango coincide
con el de `F₂`: `H₁(X)` es **libre**. La detección modular en `P ≤ 500` con `ℓ ∈ {3, 5, 7, …, 31}`
tampoco ve torsión: el rango sobre `F_ℓ` es el mismo que sobre `ℚ` en las diez filas.

**Una corrección del plan, escrita antes de medir.** El plan decía «rango módulo `ℓ^k` con pivoteo en
unidades para ver multiplicidades». No funciona: un entero es unidad módulo `ℓ^k` si y sólo si no es
divisible por `ℓ`, así que `r_{ℓ^k} = r_ℓ` para todo `k` y la multiplicidad es invisible. Por eso la
multiplicidad sólo sale de la SNF exacta y la detección modular se limita a `k = 1`. En el camino, el
auditor se ganó el sueldo: la comprobación «el rango racional no cambia entre dos primos grandes»
disparó un `SystemExit` porque las columnas se construían reducidas con el primer primo y se
re-reducían con el segundo. Era un error real del verificador, no de los datos.

**Auditoría.** `python3 -B scripts/carril_cinco_h80.py --verificar`: **78 713 comprobaciones, 0
fallos, `CONFIRMADA`**, en `EVIDENCIA_CARRIL_CINCO_H80.json` (esquema `carril-cinco-h80-v1`).
`python3 -B scripts/helly_torsion_h80.py --verificar`: **78 comprobaciones, 0 fallos, `CONFIRMADA`**,
en `EVIDENCIA_HELLY_TORSION_H80.json` (esquema `helly-torsion-h80-v1`). Manifiesto
`PUBLICACION_H80.json`, esquema `publicacion-h80-v1`, que sella los diez archivos de los dos carriles
y se autoverifica por `sha256`.

**Lo que no se prueba.** El refinamiento de Lucas (`p ≡ ±1 mod 5 ⟹ z | p − 1`, `p ≡ ±2 ⟹ z | p + 1`)
es **hipótesis** del kernel; sólo su aritmética de `p mod 5` está formalizada. Que `5 | z ⟹ p ≡ 1
mod 5` es teorema **bajo esa hipótesis**, y la excepción `p = 5` es real. La ley `ℓ+1`, la ley
`ℓ/(ℓ²−1)` y la frase «`P(ℓ | n) = 1/(ℓ−1)`» son **mediciones** (la segunda es Dirichlet, no
formalizado); la igualdad del producto sí es exacta como racional. La equidistribución de las `16`
clases es Chebotarev medido, no teorema del árbol. Nada de `H80b` es teorema de kernel: `X` no está
formalizado en Lean, la SNF se calcula sobre `ℤ` en tres cortes y la ausencia de torsión impar sólo se
comprueba para `ℓ ≤ 31` y `P ≤ 500`. Y no se afirma ningún puente con `Z12` ni con «geometría
sagrada»: el único contacto sigue siendo `6 = m₂ = m₃`, y ahora sabemos además que `6 = 5 + 1` es el
denominador del átomo del `5` — un número medido, no una teoría.

## 93. `H81`: la ley no es de Fibonacci, el corrimiento es del orden y el `2` obedece a `p mod 8`

`H80` (§92) dejó dos deudas: el átomo `1/(ℓ+1)` no tenía mecanismo, y su predicción más fuerte
—`P(v ≥ 2) = P(v = 0)` condicionada a `ℓ | n`— sólo estaba comprobada sobre Fibonacci. `H81` no ataca el
átomo de frente. Pregunta antes de qué depende la ley, y la respuesta medida es que **no depende de
`Q(√5)`**: depende de que `u` sea el cociente de las dos raíces de `T² − PT + Q`, que es lo que fuerza
`u^(p − (Δ/p)) = 1`. Seis recurrencias, cuatro discriminantes (`5, 8, 13, 20`), `ℓ` impar hasta `13` y
`p ≤ 10⁶` dan la misma ley. Las dos recurrencias que se desvían —`φ²` y `φ³`— se desvían **exactamente
lo que dice un teorema del kernel** sobre el orden de una potencia, y el `2` no se desvía: obedece a una
regla de residuos, más rígida, que queda medida y no adjudicada.

**El enunciado, escrito antes de correr.** Con `k = v_ℓ(p − (Δ/p))` y `v = v_ℓ(z)`,

```
P(v = 0 | k) = ℓ^(−k),        P(v = j | k) = ((ℓ−1)/ℓ)·ℓ^(−(k−j)),  1 ≤ j ≤ k,
```

es decir `v = max(0, k − G)` con `G` geométrica de razón `1/ℓ`: para `v ≥ 1` el déficit `k − v` es
geométrico, y la masa de `v = 0` es la cola `ℓ^(−k)`. La banda es `4√(p(1−p)/n) + 1/200`, escrita antes
de medir; una celda entra sólo si `n ≥ 200`, y el tope de `k` se fija por regla —mayor `k` con
`N/ℓ^k ≥ 200`— lo que da `K_TOPE = {3: 5, 5: 3, 7: 3, 11: 2, 13: 2}`. Sobre las cuatro familias en que
la ley se adjudica son `80` celdas.

**El corrimiento, y por qué es del orden y no de la recurrencia.** Las seis familias, con
`u = α/β = α²/Q` y `α = (P + √Δ)/2`:

| familia | `(P, Q)` | `Δ` | elemento |
|---|---|---|---|
| `fib` | `(1, −1)` | `5` | `φ = (1+√5)/2` |
| `phi2` | `(3, 1)` | `5` | `φ²` |
| `phi3` | `(4, −1)` | `20` | `φ³` (`√20 = 2√5`) |
| `3+phi` | `(7, 11)` | `5` | `α/β` con `α = (7+√5)/2`, `α²/11` |
| `pell` | `(2, −1)` | `8` | `1+√2` |
| `d13` | `(3, −1)` | `13` | `(3+√13)/2 / ((3−√13)/2)` |

En el anillo, `u_phi2 = u_fib²` y `u_phi3 = u_fib³` en **todos** los primos del rango (comparando en la
base de `√5`, con `√20` escrito como `2√5`). Esa identidad costó un error real del auditor: la primera
versión comparaba `u₃` en la base de `√20` contra `u_fib³` en la de `√5` y producía `5 128` fallos
falsos en `ℓ = 3`. Corregida la base, `0`.

El kernel (`UniversalidadH81.lean`) demuestra `orden_potencia`: bajo la hipótesis `hOrd` —que `a` sea el
orden de `u`, `p | u^y − 1 ↔ a | y`—, el orden de `u^m` es `a / gcd(a, m)`. De ahí

```
v_ℓ(z(u^m)) = max(0, v_ℓ(z(u)) − v_ℓ(m)),
```

que es el enunciado exacto de que **multiplicar el exponente sólo puede bajar las valoraciones de los
primos que dividen a `m`**. El auditor lo comprueba punto a punto en las `12` parejas (dos familias ×
seis `ℓ`) sobre los `78 493` primos: `0` malos. Para `ℓ ∤ m` la regla dice igualdad, y la igualdad es
exacta; para `ℓ | m` el corrimiento es de una unidad y sólo de una. Las `φ³` en `ℓ = 5, 7, 11, 13` y las
`φ²` en `ℓ = 3, 5, 7, 11, 13` no se mueven, como predice el teorema. Eso es lo que hace que la ley sea
del mecanismo del orden y no de `Q(√5)`: la única diferencia entre familias es el corrimiento, y el
corrimiento es aritmética de `m`.

**La ley, celda por celda.** Desvío máximo en cada celda `k ≤ K_TOPE`, con `n ≥ 200`:

| familia | `Δ` | `ℓ` | celdas `k` | peor desvío |
|---|---|---|---|---|
| `fib` | `5` | `3` | 6 | 0.012776 |
| `fib` | `5` | `5` | 4 | 0.018471 |
| `fib` | `5` | `7` | 4 | 0.023809 |
| `fib` | `5` | `11` | 3 | 0.006244 |
| `fib` | `5` | `13` | 3 | 0.015351 |
| `3+phi` | `5` | `3` | 6 | 0.021097 |
| `3+phi` | `5` | `5` | 4 | 0.019872 |
| `3+phi` | `5` | `7` | 4 | 0.014038 |
| `3+phi` | `5` | `11` | 3 | 0.000857 |
| `3+phi` | `5` | `13` | 3 | 0.003756 |
| `pell` | `8` | `3` | 6 | 0.014985 |
| `pell` | `8` | `5` | 4 | 0.021705 |
| `pell` | `8` | `7` | 4 | 0.025974 |
| `pell` | `8` | `11` | 3 | 0.010116 |
| `pell` | `8` | `13` | 3 | 0.008640 |
| `d13` | `13` | `3` | 6 | 0.015308 |
| `d13` | `13` | `5` | 4 | 0.022327 |
| `d13` | `13` | `7` | 4 | 0.010852 |
| `d13` | `13` | `11` | 3 | 0.011851 |
| `d13` | `13` | `13` | 3 | 0.019107 |

El peor desvío de las `80` celdas es `2/77 = 0.025974` en `pell`, `ℓ = 7`; todas las demás están por
debajo. La misma banda, la misma ley, cuatro discriminantes que no comparten campo: `5` y `20` son el
mismo `Q(√5)`, pero `8` y `13` no, y `3+φ` ni siquiera es una potencia de `φ` en el anillo (su elemento
tiene norma `1` en el campo pero no es unidad de `ℤ[φ]`). Si la ley fuera de Fibonacci, `pell` y `d13`
serían el contraejemplo; no lo son.

**Las marginales, con la densidad en su sitio.** Al sumar sobre `k` hay que separar dos objetos que yo
mismo había confundido: `P(ℓ^k | n)` —divisibilidad— y `P(v_ℓ(n) = k)` —la valoración—. Para `k ≥ 1`,

```
P(ℓ^k | n) = 1 / (ℓ^(k−1)·(ℓ−1)),     P(k ≥ 1) = 1/(ℓ−1),     P(k = 0) = (ℓ−2)/(ℓ−1),
```

así que la valoración es la **diferencia**: `P(v_ℓ(n) = k) = 1/ℓ^k` para `k ≥ 1`. Con eso las sumas
cierran:

```
P(v=0) = (ℓ−2)/(ℓ−1) + Σ_{k≥1} ℓ^(−2k) = (ℓ²−ℓ−1)/(ℓ²−1),
P(v=1) = Σ_{k≥1} ((ℓ−1)/ℓ)·ℓ^(−(k−1))·ℓ^(−k) = 1/(ℓ+1),
P(v≥2) = 1 − P(v=0) − P(v=1) = 1/(ℓ²−1),
P(ℓ|z) = 1 − P(v=0) = ℓ/(ℓ²−1),
P(v=0 | ℓ|n) = Σ_{k≥1} P(k | k≥1)·ℓ^(−k) = (ℓ−1)Σ_{k≥1} ℓ^(−2k) = 1/(ℓ+1).
```

El error que esto corrige está en el registro: la primera versión exigía
`P(v=1) + P(v≥2) = 1/(ℓ−1)`, y el auditor lo refutó con `20` fallos `marginal_densidad` a `5·10⁴`
—todos, y sólo, esa comprobación—. La identidad exacta es

```
P(v=1) + P(v≥2) = 1/(ℓ+1) + 1/(ℓ²−1) = ℓ/(ℓ²−1) = P(ℓ|z),
```

que es la forma afilada de `H80` escrita como consecuencia, no como dato. Y aparece una simetría más
limpia que la de `H80`: `P(v=1) = P(v=0 | ℓ|n) = (ℓ−1)Σ ℓ^(−2k)`. Las dos masas son la misma suma
geométrica porque la ley es invariante al corrimiento `k → k−1` dentro de `k ≥ 1`; no es casualidad de
los números.

Las formas cerradas, que son las que usan la densidad:

| `ℓ` | `P(v=0)` | `P(v=1)` | `P(v≥2)` | `ℓ/(ℓ²−1)` | `1/(ℓ−1)` | `1/(ℓ+1)` |
|---|---|---|---|---|---|---|
| `3` | 0.625000 | 0.250000 | 0.125000 | 0.375000 | 0.500000 | 0.250000 |
| `5` | 0.791666 | 0.166666 | 0.041666 | 0.208333 | 0.250000 | 0.166666 |
| `7` | 0.854166 | 0.125000 | 0.020833 | 0.145833 | 0.166666 | 0.125000 |
| `11` | 0.908333 | 0.083333 | 0.008333 | 0.091666 | 0.100000 | 0.083333 |
| `13` | 0.922619 | 0.071428 | 0.005952 | 0.077380 | 0.083333 | 0.071428 |

Y lo medido, familia por familia:

| familia | `ℓ` | `P(v=0)` | `P(v=1)` | `P(v≥2)` | `P(ℓ∣z)` | `P(ℓ∣n)` | `P(v=0∣ℓ∣n)` |
|---|---|---|---|---|---|---|---|
| `fib` | `3` | 0.624794 | 0.250595 | 0.124609 | 0.375205 | 0.499968 | 0.249541 |
| `fib` | `5` | 0.791713 | 0.166524 | 0.041761 | 0.208286 | 0.249907 | 0.166547 |
| `fib` | `7` | 0.853846 | 0.125183 | 0.020970 | 0.146153 | 0.166562 | 0.122533 |
| `fib` | `11` | 0.908093 | 0.083332 | 0.008574 | 0.091906 | 0.100238 | 0.083121 |
| `fib` | `13` | 0.922260 | 0.071611 | 0.006127 | 0.077739 | 0.083829 | 0.072644 |
| `3+phi` | `3` | 0.624654 | 0.251143 | 0.124202 | 0.375345 | 0.499968 | 0.249261 |
| `3+phi` | `5` | 0.791127 | 0.166460 | 0.042411 | 0.208872 | 0.249907 | 0.164202 |
| `3+phi` | `7` | 0.854076 | 0.125195 | 0.020727 | 0.145923 | 0.166562 | 0.123910 |
| `3+phi` | `11` | 0.908131 | 0.083268 | 0.008599 | 0.091868 | 0.100238 | 0.083502 |
| `3+phi` | `13` | 0.921891 | 0.072082 | 0.006026 | 0.078108 | 0.083829 | 0.068237 |
| `pell` | `3` | 0.625355 | 0.248901 | 0.125743 | 0.374644 | 0.498821 | 0.248940 |
| `pell` | `5` | 0.790873 | 0.167632 | 0.041494 | 0.209126 | 0.250442 | 0.164971 |
| `pell` | `7` | 0.854178 | 0.124979 | 0.020842 | 0.145821 | 0.166371 | 0.123516 |
| `pell` | `11` | 0.907711 | 0.083739 | 0.008548 | 0.092288 | 0.100340 | 0.080243 |
| `pell` | `13` | 0.922209 | 0.071789 | 0.006000 | 0.077790 | 0.083739 | 0.071048 |
| `d13` | `3` | 0.624743 | 0.250480 | 0.124775 | 0.375256 | 0.500222 | 0.249821 |
| `d13` | `5` | 0.791892 | 0.166103 | 0.042003 | 0.208107 | 0.249996 | 0.167558 |
| `d13` | `7` | 0.853693 | 0.125132 | 0.021173 | 0.146306 | 0.166932 | 0.123559 |
| `d13` | `11` | 0.908131 | 0.083548 | 0.008319 | 0.091868 | 0.099754 | 0.079054 |
| `d13` | `13` | 0.922604 | 0.071267 | 0.006127 | 0.077395 | 0.083306 | 0.070958 |

El auditor hace **dos lecturas**. La primera agrega la ley con el histograma de `k` realmente medido,
`P(v=j) = Σ_k P(k)·P(v=j|k)`, y no usa ninguna densidad: eso comprueba la ley sin Chebotarev. La
segunda usa las formas cerradas y añade `P(ℓ^j | n) = 1/(ℓ^(j−1)(ℓ−1))`, que es equidistribución de
primos en las unidades módulo `ℓ^j` (Chebotarev, no formalizado). Las dos pasan; la primera es la que
tiene contenido condicional, la segunda es la que produce la tabla.

**El `2` no sigue la ley: sigue a `p mod 8`.** Se documenta, no se adjudica.

| familia | `Δ` | peor desvío | `k=1` fijo por `p mod 8` |
|---|---|---|---|
| `fib` | `5` | 0.031144 | sí |
| `phi2` | `5` | 0.500000 | sí |
| `phi3` | `20` | 0.031144 | sí |
| `3+phi` | `5` | 0.031986 | no |
| `pell` | `8` | 0.500000 | sí |
| `d13` | `13` | 0.022435 | sí |

En `fib`, `phi3` y `d13`, en la celda `k = 1` el valor es función determinista de `p mod 8`: `p ≡ 1, 5
mod 8` (es decir `p ≡ 1 mod 4`) da `v = 0`, y `p ≡ 3, 7 mod 8` da `v = 1`, con cuentas `9 823 / 9 836` y
`9 845 / 9 850` en `fib`. La geométrica de razón `1/2` **no es azar**: es la condición `p ≡ 1 mod 4`. En
`pell` es aún más rígido: `k = 2` sólo ocurre para `p ≡ 3 mod 8` (allí `N = p + 1`), y los `19 651`
primos de esa celda tienen todos `v = 2`. `phi2` cae entera en `v = 0` en `k = 1` porque es `φ²`: es el
corrimiento, no una excepción. Y `3+φ` es la excepción que confirma la regla: en **todas** las clases
`p mod 8` la celda `k = 1` está partida casi por la mitad (`4 909 / 4 914` en `p ≡ 1 mod 8`), porque su
elemento no es una potencia de `φ`. La rigidez 2-ádica es del elemento, no del campo.

Eso deja `H82` con una pregunta concreta: si el átomo de `ℓ` impar también es una rigidez de residuos,
dentro de la fibra `ℓ | n` el suceso `v = g` debería ser unión de clases `p mod ℓ^(g+1)`, y entonces la
geométrica no sería una mezcla al azar sino una condición de congruencia contada por Chebotarev. Es la
primera vez que el `2`, en vez de estorbar, da la forma de la pregunta.

**Qué es kernel y qué es medición.** `UniversalidadH81.lean` (298 líneas, `13` teoremas y una
definición) formaliza la valoración `q`-ádica (`existe_vq`, `vq`, `vq_descomp`, `spec_vq`, `vq_spec`,
`vq_dvd_iff`), su comportamiento en productos y potencias (`vq_mul_pot`, `vq_mul_primo`, `vq_pow_primo`),
el orden de una potencia (`dvd_mul_gcd_iff`, `orden_potencia`) y el caso `m = 3` (`gcd_tres`,
`orden_cubo_libre`, `orden_cubo_partido`). `lake build` RC 0 (`172` jobs), `0 sorry`, `0 native_decide`,
axiomas en `[propext, Classical.choice, Quot.sound]`. La existencia del orden en `F_p[√Δ]` es hipótesis
(`hOrd`), no teorema; la ley de distribución no está en Lean ni se pretende.

**Auditoría.** `python3 -B scripts/universalidad_h81.py --verificar`: **1 117 665 comprobaciones, 0
fallos, `CONFIRMADA`**, en `EVIDENCIA_UNIVERSALIDAD_H81.json` (esquema `universalidad-h81-v1`). El
cruce `orden(u) == zeta_div` de `H80` se rehace en `17 981` primos `≤ 2·10⁵` con `0` malos (por encima
el cálculo exacto del orden cuesta diez veces más y no aporta a esta pregunta).
`--verificar-readme` comprueba que las cuatro tablas de arriba aparecen **literales** en este archivo:
si una cifra cambia en la evidencia, el README deja de verificar. Manifiesto `PUBLICACION_H81.json`,
esquema `publicacion-h81-v1`, ocho archivos sellados por `sha256`.

**Lo que no se prueba.** La ley es **medición con banda**, no un teorema de límite: no se demuestra que
`P(v = j | k)` *sea* la forma cerrada, sólo que hasta `10⁶` no se separa de ella más de `4σ + 1/200` en
ninguna de las `80` celdas. Que `P(ℓ^j | n) = 1/(ℓ^(j−1)(ℓ−1))` es Chebotarev, no formalizado; la
lectura agregada evita esa deuda, las formas cerradas no. El cruce del orden sólo cubre `p ≤ 2·10⁵`. El
`2` no se adjudica: se documenta. El universo excluye `2, 3, 5, 11, 13`, así que nada de esto dice del
`5` en `p = 5` ni del `11` en `p = 11`. La identidad de anillo `u_(4,−1) = u_fib³` se comprueba primo a
primo módulo `p`, no es un teorema sobre `Q(√5)`. Y no hay aquí ningún puente con `Z12`: el único
contacto sigue siendo `6 = m₂ = m₃`, y la ley `ℓ/(ℓ²−1)` es aritmética de un elemento, no geometría.
