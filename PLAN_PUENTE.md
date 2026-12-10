# Puente: motor propio → certificado Lean 4

**Fecha de medición:** 2026-12-01, 19:0x–19:1x UTC (reloj de esta máquina).
**Estado:** plan. Nada compilado. Cero archivos `.lean` escritos todavía.

---

## 0. Lo que se midió antes de planear

| objeto | medición | comando |
|---|---|---|
| toolchain local | `elan`, `lake`, `lean` → **NO_INSTALADO**; `~/.elan` no existe | `command -v elan lake lean` |
| `Mathlib/Combinatorics/Tiling/` | **1 archivo**: `Tile.lean`, 11 391 B, autor Joseph Myers, 2026 | `gh api .../contents/...` |
| qué expone | `Prototile`, `Protoset`, `PlacedTile` (namespace `DiscreteTiling`) | lectura del archivo |
| qué **no** expone | `Tiling`, `Patch`, `MatchingRule`, `Periodic`, `Aperiodic`. El encabezado dice que las *matching rules* «are provided as separate hypotheses where required» | lectura del archivo |
| PR abierto sobre la misma carpeta | **#33928** `feat(Combinatorics/Tiling/TileSet)`, autor `jsm28` (Joseph Myers), abierto desde 2026-01-13, **actualizado 2026-11-29**, +459/−0, 2 archivos | `gh pr view 33928` |
| aperiodicidad | 2 PR abiertos, **ninguno de mosaicos**: #39913 (Quiver), #39926 (Perron–Frobenius, matrices no negativas aperiódicas) | `gh search prs "aperiodic"` |
| `monotile` | 0 archivos, 0 issues | `gh search code` / `gh search issues` |

**Conclusión que cambia el plan: el suelo no está libre.** La capa vacía (aperiodicidad de mosaicos) tiene, debajo, un módulo de 2026 cuyo autor **actualizó su PR hace dos días**, y al lado un PR de la maquinaria clásica de substituciones (Perron–Frobenius aperiódico). No es un campo virgen: es un campo arado con la semilla puesta y nadie ha vertido el agua.

---

## 1. Separación de responsabilidades (el contrato del puente)

**Motor propio (Python, determinista).** Todo lo que es búsqueda o cómputo:

1. Datos exactos de vértices de los 8 prototipos del Hat (coordenadas en `ℤ[ω]`, `ω = e^{iπ/3}`), sin coma flotante.
2. La tabla de substitución, caso por caso: para cada prototipo padre `i` y cada hijo `j`, el conjunto de vértices del hijo y el desplazamiento que lo coloca dentro del padre.
3. Testigos de no-periodicidad en **parches finitos** de radio `R` con traslación `|t| ≤ B`. Esto es **evidencia**, no teorema: un parche finito nunca demuestra aperiodicidad.
4. Emisión del archivo `.lean`: los datos como literales, nada más.

**Lean 4.** No busca. Solo comprueba. Si el motor se equivoca un solo caso, `decide` falla y el build es rojo. Ese es el contrato entero, y es lo que hace que el artefacto sea auditable desde fuera.

**Lo que se gana con esta separación:** el núcleo del motor nunca sale de casa. Lo que se publica es la salida, que cualquiera puede re-verificar sin ejecutar nuestro código.

---

## 2. Primer lemma falsable mínimo

**Enunciado (P0).** La substitución del Hat está bien definida sobre los 8 prototipos: todo hijo generado yace dentro de su padre, sin solaparse con sus hermanos.

Es un enunciado **finito y decidible**: 8 prototipos × sus hijos, aritmética en `Int` con coordenadas escaladas. No requiere `Tiling`, ni `MatchingRule`, ni nada que el módulo hoy no tenga — por eso es el primero.

```lean
-- esbozo; no compilado, no verificado
namespace Hat

structure Pt where
  x : Int
  y : Int

/-- Vértices de cada prototipo, en coordenadas escaladas (×2). -/
def verts : Fin 8 → List Pt := ![ ... ]

/-- Hijos de cada prototipo: índice del prototipo hijo y desplazamiento. -/
def children : Fin 8 → List (Fin 8 × Pt) := ![ ... ]

/-- P0: cada hijo yace dentro de su padre. -/
def inside (i : Fin 8) : Bool := ...

theorem p0_hat : (List.finRange 8).all inside = true := by decide

end Hat
```

**Qué lo falsa:** un solo hijo fuera del padre, o dos hermanos solapados, y `decide` devuelve rojo. **Qué no prueba:** aperiodicidad. P0 es la puerta de entrada del argumento, no el argumento.

**Coste medido de cada pieza:** datos ≈ 120 líneas; enunciado ≈ 20; prueba `by decide` si todo es `Int`. Lo caro no es el compilador: es la **caché de Mathlib** (`lake exe cache get`, varios GB) y el pin. Sin pin no hay evidencia: un `sorry` que sobrevive a un `lake update` es un falso verde.

---

## 3. Camino hasta el teorema, y dónde se puede perder

| paso | qué es | quién lo hace |
|---|---|---|
| P0 | substitución bien definida | motor emite datos, Lean decide |
| P1 | el sistema de substitución es **primitivo** y **no periódico** (matriz con autovalor dominante y sin autovalor raíz de la unidad) | Lean, sobre álgebra lineal ya existente |
| P2 | jerarquía infinita ⇒ ninguna traslación estabiliza el mosaico | Lean, argumento escrito a mano |
| P3 | el Hat es el único mosaico que admite las reglas de emparejamiento | **no se toca**: es el paper de 2023 y no lo vamos a rehacer |

Si Myers publica P1–P2 antes, el activo no desaparece: se convierte en **certificador de parches**, que es lo que un cliente compra. Pero hay que saberlo antes de escribir, no después.

---

## 4. Lo que este plan se prohíbe

- Competir por `TileSet`: es el PR de quien mantiene el módulo, con 11 meses de trabajo y contexto.
- Proponer un reemplazo de Mathlib o de Lean. No hay sujeto ahí: el sustrato no se compite, se alimenta.
- Abrir PR o issue en `mathlib4` para «anunciarse». Un PR es una propuesta técnica, no un megáfono.
- Declarar «más rápido» sin medición. Ver §5.

---

## 5. Cómo se mide «producimos teoremas más rápido»

Con **el mismo teorema por los dos caminos**: P0 escrito a mano por alguien competente vs. P0 emitido por el motor, ambos con el mismo pin y la misma máquina. Se cuentan horas de trabajo humano y minutos de máquina por separado, nunca sumados. Nadie ha hecho esta medición; sin ella, la frase es prosa.

**Predicción falsable:** el motor gana por un factor grande en P0–P1 y pierde en P3. Si no gana en P0, el puente no tiene negocio y se cierra.

---

## 6. Siguiente acto concreto

1. Instalar `elan` y fijar el pin — **requiere aprobación del dueño** (no se instaló nada).
2. Medir el coste real de la caché de Mathlib en esta máquina (GB y minutos).
3. Si el coste es aceptable: escribir los datos de los 8 prototipos y probar P0 en un `.lean` aislado, sin tocar el árbol del corpus.

---

## 7. Actualización 2026-12-02 — lo que se midió y qué cambió en el plan

**Estado:** P0 ejecutado y en verde. `lake build` RC 0, `FormalizacionMonotile/Hat/P0.lean`
(39 572 B). Herramienta instalada (`elan` 4.5.0, `leanprover/lean4:v4.36.0`). Cero escrituras
dentro de `platino-labs`, cero PRs/issus externos.

Cuatro correcciones al plan de §1–§2, cada una con su medición:

1. **El suelo no estaba libre y no hizo falta.** `Mathlib/Combinatorics/Tiling/Tile.lean` no
   expone substitución; la capa de substitución es `TileSet`, todavía en PR (#33928). P0 no
   necesita Mathlib: es aritmética de polígonos enteros. Se hizo **sin Mathlib**, sin caché, sin
   red — 8 GiB de RAM y 10 GiB de disco libre hacían del `lake exe cache get` un suicidio de
   máquina, no una optimización.
2. **El enunciado cambió de sujeto.** §2 proponía «cada hijo yace dentro de su padre». Al portar
   las reglas de `isohedral/hatviz` se midió que el contorno de un metatile **no** es la unión
   exacta de sus hijos (`H`: 73.084240 declarado vs 87.035553 sumado; `T` triangular con un hijo
   `H`). No hay tabla de substitución auditable que importar. Lo certificable son las
   **colocaciones**: los 77 sombreros de media escala que las 28 reglas colocan en el parche de
   nivel 1 tienen interiores disjuntos dos a dos. Ese es P0, y es más fuerte que el esbozo de §2
   porque es el parche, no un metatile aislado.
3. **`by decide` no es gratis.** Medido: el mismo enunciado por kernel puro (`maxHeartbeats 0`,
   `maxRecDepth 4000000`) **no termina en 20 min 43 s** (333 MB). Con `native_decide`: 8.0 s de
   build desde cero. La prueba publicada lleva `native_decide.ax_1_1` en `#print axioms`, y eso
   se dice en el README en vez de esconderse. La ruta para quitarlo está identificada
   (descomposición en 16 triángulos unitarios por sombrero ⇒ disjunción de enteros) y es P1.
   ~~Esa ruta~~ **Corregido en §8: la ruta triangular está refutada.** Se quitó `native_decide`
   por otra vía (coordenadas enteras + conjunción por lotes) y P1 está entregado.
4. **La predicción de §5 tiene ya un dato.** El motor (Python, 6.1 s) más el build (8.0 s)
   produce el certificado de punta a punta; la falsabilidad está medida: desplazar un vértice
   de un sombrero pone `check` en `false`. Falta el otro lado de la comparación —P0 escrito a
   mano por una persona competente— para que la frase «producimos más rápido» sea una medición
   y no una promesa.

**Siguiente acto:** P1 en dos mitades separables — (a) ~~descomposición triangular~~ **hecha por otra
vía, ver §8**; (b) matriz de substitución y Perron–Frobenius, que
es donde Myers tiene terreno (#33928, #39926) y donde hay que decidir si se compite o se
alimenta.

## 8. Actualización 2026-12-01 — P1 hecho, y la ruta de los triángulos refutada

La mitad (a) de P1 está entregada, pero **no por la ruta triangular**. Esa ruta se midió y no se
sostiene, por cuatro razones independientes (§7 del README): los vértices viven en el reticulado de
lado 1/2 y no en el de lado 1; la paridad `3·16 − 13 = 35` prohíbe emparejar el interior; el código
`v₁+v₂+v₃` no es inyectivo bajo rotación de 180°; y el cuello de botella no era el tamaño del
chequeo.

Lo que sí funcionó, y estaba medido antes de escribirse:

1. **Coordenadas enteras `(X, Y) = (2·xu, 2·yv)`.** Fuera `√3` del kernel: el cruz pasa a ser un
   determinante entero. El signo coincide con el cartesiano (reescala positiva fija), comprobado
   sobre 30 000 ternas con 0 discrepancias.
2. **Conjunción por lotes de 64.** El `check` de P0 compartía la cola (`allOK (t :: rest) … &&
   allOK rest`), lo que copia el término y cuesta O(profundidad²). Medido: 600 pares en una cadena,
   40.8 s de CPU (≈68 ms/par) contra 15 ms/par sueltos.

Resultado medido:

| | P0 | P1 |
|---|---|---|
| método | `native_decide` | `by decide` (kernel) |
| `#print axioms` | incluye `native_decide.ax_1_1` | `[propext, Classical.choice, Quot.sound]` |
| `lake build` desde cero | 8.0 s | 32 s |
| líneas | 1 462 | 4 539 |

La frontera de confianza queda limpia sin Mathlib y sin red. El precio es 4× de tiempo y 3× de
tamaño, y está dicho en el README en vez de esconderse.

**Lo que P1 sigue sin resolver.** El puente `Mapeo` prueba que P1 habla de los mismos vértices que
P0 bajo `(2·xu, 2·yv)`, y `Cero` prueba que ese mapa no pierde información; pero que el *signo del
determinante entero* sea el del cruz cartesiano es un argumento algebraico verificado en Python
(30 000 ternas), no un teorema de Lean. Es el siguiente hueco honesto: formalizar esa reescala, que
es un lema general sobre `Int` y productos positivos, no sobre estos 77 sombreros.

**Siguiente acto:** o (i) ese lema de reescala, que cierra el último salto semántico de P1, o
(ii) la mitad (b), matriz de substitución y Perron–Frobenius, donde hay que decidir si se compite
con Myers (#33928, #33926) o se le alimenta. La primera es barata y deja P1 sin ningún hueco; la
segunda es la que da posición pública.

## 9. Actualización — P1 cerrado sin huecos, P2 abierto con la matriz derivada

**Lo que se cerró.** `P1_Reescala.lean` (152 líneas) formaliza la reescala anisótropa positiva
sobre `Int` (`det_scale`), prueba que el cruz de dos puntos limpios de P0 vale `⟨0, det⟩`
(`cross_toXY`, con la parte racional anulándose por la forma de ℤ[√3]) y conecta el predicado
entero de P1 con el predicado en ℤ[√3] de P0 (`cross_sign_bridge`, `properCross_bridge`). La
cleanness de los 232 puntos se **deriva** de `HatP1.cero`, no se postula. Con eso el puente de P1
deja de apoyarse en una verificación de 30 000 ternas en Python.

**Lo que se abrió.** `scripts/generar_p2_sustitucion.py` deriva la matriz de substitución de las
**etiquetas** que `construct_metatiles` declara en `hat.py`, no de una tabla copiada, y emite
`P2_Sustitucion.lean`. Resultado medido:

```
M = [[3,1,2,2],[1,0,0,0],[3,0,1,1],[3,0,2,3]]        (M[i][j] = hijos i dentro del padre j)
chi_M = lambda^4 - 7 lambda^3 + 0 lambda^2 + 7 lambda - 1
      = (lambda^2 - 1)(lambda^2 - 7 lambda + 1)       resto exacto: vacío
M^2 > 0                                              (entrada mínima 1 -> primitiva)
w = (3+sqrt5, 3-sqrt5, 3 sqrt5 - 3, 6), todo > 0, con 2 (M w)_i = (7+3 sqrt5) w_i
137/20 < phi^4 < 343/50                              (67^2 < 5*30^2 y 5*75^2 < 168^2)
hats(k) k=0..10 = 77, 562, 3869, 26551, 182000, 1247479, 8550365, 58605106, 401685389,
                  2753192647, 18870663152          (6^k <= hats(k) para k <= 10)
```

**Tres correcciones nacidas de medir, no de leer.**

1. La reconstrucción previa de `M` (la que se hizo leyendo los *outlines*) tenía las columnas `H` y
   `P` intercambiadas: contaba los hijos del contorno, no los hijos que el metatile declara. La
   matriz buena se obtiene de las etiquetas, y entonces `dot v0 (M^0 h0) = 77` reproduce el número
   de P0 sin geometría. Ése es el control que faltaba.
2. `(4,1,2,2)` no es autovector de `M`: sólo el cociente de la iteración converge a `φ⁴`. La
   identidad exacta que suele atribuírsele es falsa; la que sí vale es la del `w` de arriba.
3. `construct_metatiles` reclama 22 de los 29 hijos del parche; siete quedan huérfanos. El
   ensamblaje de la referencia está incompleto aunque su matriz sea correcta.

**Decisiones que quedan abiertas, con su coste.** (i) `matPow_add` y distributividad, para pasar de
`hats_growth_10` a `∀ k` — es trabajo mecánico de listas, unas 150 líneas, sin riesgo conceptual.
(ii) El paso de Perron–Frobenius en sí: formalizarlo entero es un proyecto de semanas y no es lo que
da posición; lo que da posición es publicar la matriz derivada y el autovector exacto, que es lo que
nadie tiene. (iii) Aperiodicidad: no está certificada, y ninguna tasa de crecimiento la implica sin
el teorema de sustitución primitiva; se declara así.


## 10. Actualización — interfaz, instrumento de poda, lector de estado

Estado: `P0`, `P1_Kernel`, `P1_Reescala`, `P2_Sustitucion` y `P3_Interfaz` compilan (14 jobs,
`lake build` en 2.9 s en caliente). `HatP3.certificado` depende sólo de
`[propext, Classical.choice, Quot.sound]`.

**Decisión 1 — la interfaz como artefacto, no como adorno.** `HatP3.certificado` no demuestra
nada nuevo, pero convierte «cuatro módulos que hay que leer» en «un objeto que se cita». Es el
formato en que esto se puedo publicar sin regalar el motor: el consumidor importa un nombre y
verifica sus axiomas en un segundo. P0 queda fuera del bundle (como `referencia_p0`) porque
arrastra `native_decide.ax_1_1`; incluirlo habría contaminado justo la propiedad que se vende.

**Decisión 2 — la poda se mide antes de formalizarse.** Hipótesis H4: *si dos segmentos se cruzan,
sus cajas envolventes se solapan*, luego podar por caja no pierde cruces. Medida: 40 624 de
42 757 parejas arista × arista (95.0 %, **20.05×**), y las 40 624 se evalúan igualmente para
comprobar que dan falso. La poda **es sonora en el parche**. El lema general —en la forma del
predicado real del kernel, `properCross_false_of_boxDisj`— quedó demostrado después (§11);
`P1_Kernel.lean` sigue congelado y `P3_Interfaz.huecos` ya no lo declara como deuda.

**Decisión 3 — el ahorro se institucionaliza.** `scripts/estado.py` imprime en una invocación lo
que antes costaba abrir seis archivos, y lee la lista de huecos de Lean en vez de copiarla. Un
estado copiado envejece sin lector; uno leído no.

**Siguiente acto, con su coste declarado.** Formalizar la sonoridad de la poda
(`properCross_bbox_disjunto`). El enunciado es corto pero la prueba **no**: se estimó que exigía la
existencia de un punto de intersección por interpolación (dos condiciones de cambio de signo ⇒ dos
puntos sobre las rectas) más la unicidad del corte de rectas no paralelas, en aritmética entera.
Estimación: 150–250 líneas y varias rondas de compilación. La estimación **falló en el método**
(ver §11): la prueba real no interpola ni divide. Retorno esperado: bajar el coste del kernel de P1;
la extrapolación de entonces («de 32–46 s a ~2 s», 20.05×) **falló**: medida después, la poda deja
`P1_Podado` en **88.1 s** (1.70×, §11): el 95 % de productos recortado se traduce en 41 % de CPU
porque el módulo también paga cajas, términos y elaboración, no solo determinantes. Antes de escribirlo, la decisión se
toma con el número: si el tiempo del kernel no importa para publicar, la poda es optimización
gratis de leer y cara de probar.

## 11. Actualización — la poda ya es teorema, sin interpolación

`properCross_false_of_boxDisj` (en `P1_Poda_BBox.lean`) demuestra
*cajas de arista disjuntas ⇒ `properCross = false`* con `#print axioms` igual a
`[propext, Quot.sound]`. El nombre del README, `segIntersect_false_of_bbox_disjoint`, queda como
alias explícito con un docstring que advierte que el kernel no define `segIntersect`: el predicado
de arista es `properCross`.

**El método no fue el previsto.** No hizo falta construir el punto de intersección ni demostrar
unicidad del corte. Bastaron dos identidades bilineales de grado 3
(`cross_bilinear_id`, `cross_bilinear_id_y`) y un núcleo de signos (`core_no_cross`) que sólo usa
monotonía del producto entero. La geometría de convexidad se sustituye por álgebra polinomial
signo-definida sobre `ℤ`: cero divisiones, cero racionales, cero Mathlib. Coste real: ~250 líneas
de prueba, no 150–250 de interpolación.

**Qué queda abierto, sin maquillar.** (a) El contacto degenerado está cubierto **para la poda**:
`not_exists_onSeg_of_boxDisj` demuestra que cajas estrictamente disjuntas no dejan ningún punto en
común (extremos, T, colinealidad incluidos), con `onSeg` sin divisiones y axiomas
`[propext, Quot.sound]`. Lo que sigue abierto es otra cosa, y el README la tenía mal nombrada:
`pairOK_sound`, la semántica del decisor —`pairOK = true` no implica interiores disjuntos en
general; ver el contraejemplo de §18—. La hipótesis `H_contacto_entero` se descartó antes de
gastarla porque su falsador no podía fallar (`boxDisj` es estricto: nada que se toque es podado).
(b) El **ahorro de tiempo** ya está medido: la poda por caja de arista dentro del producto baja
`P1_Podado` de 149.9 s a 88.1 s de CPU (**1.70×**, predicción 40 % → `CONFIRMADA`), con 40 624 de
42 757 productos cerrados sin `properCross`. El piso siguiente son los 2 133 restantes.
(c) El **`native_decide` de P0** no se retira en el mismo archivo, y ahora se sabe por qué: la sonda
de prefijos (`EVIDENCIA_DECIDE_P0.json`) midió 0.413 s por pareja y un exponente log-log de **0.800**
—casi lineal—; las 2 926 parejas extrapolan 20.1 min, que es el «> 20 min 43 s» observado. La
predicción de crecimiento superlineal por copia de términos quedó **`REFUTADA`** en el rango
medido (k ≤ 16). El costo unitario de `pairOK` sobre `(u, v·√3)` es la obstrucción; P1 la resuelve
cambiando de encoding y batiendo, no domando la conjunción.

**Índice de bajo consumo.** `INDICE_PROGRESIVO.json` (con `scripts/indice_progresivo.py
--verificar`) sella por archivo hash, declaraciones e `#print axioms`, para que una sesión futura
lea el mapa antes que los 14 000+ renglones de Lean. El mismo emisor, con `--recibo-merkle`, produce
un recibo determinista a stdout: `sha256` por módulo, axiomas verificados y raíz Merkle, sin
recompilar y sin escribir archivos salvo que se pida.

## 12. Hacia dónde hay probabilidad de avanzar (2026-12-03)

Las deudas del corpus no tienen el mismo valor esperado. Se ordenan por *probabilidad de
cerrarse* × *lo que sirve fuera*, con el falsador escrito antes de gastar la corrida:

**H5 — empaquetar la separación exacta en `ℤ²` como pieza autónoma (`CONFIRMADA`).**
`not_exists_onSeg_of_boxDisj` ya estaba probado con `omega` y axiomas `[propext, Quot.sound]`, sin
racionales. El trabajo no era matemático sino de extracción: `Geometria/SeparacionZ2.lean` declara
`Pt`/`Box`/`bbox`/`onSeg`/`properCross` sin importar nada de `Hat/*`, `P1_Poda_BBox.lean` sólo lo
importa, y `P1_Kernel.lean` se regeneró desde su generador. **Falsador ejecutado:** la extracción no
añade una segunda copia de `Pt`, `Box` ni `bbox` para P1 (única en `Geometria`; la de `HatP0` es
previa y de otro `namespace`) y `HatP3.certificado` conserva sus axiomas. La portabilidad se probó en `Spectre/ContactoZ12.lean`: `ℤ[ζ₁₂]` con cuatro enteros, giro
de 30° exacto, sombra hexagonal en `ℤ²` y dos teoremas de separación con testigos no vacuos
(`aristas_horizontales_separadas`, `aristas_verticales_separadas`) en `[propext, Quot.sound]`,
importando sólo `Geometria.SeparacionZ2`.

**H8 — doble sombra entera en `ℤ[ζ₁₂]` y contorno del Spectre (`CONFIRMADA`).**
`H5` dejó probado que una sola sombra basta para separar dos aristas, pero una sombra puede
colapsar puntos distintos del retículo. `H8` añade la segunda proyección `proj2 (a,b,c,d) = (b,d)`
y demuestra `proj_injective`: `(proj, proj2)` recupera el punto, con axiomas `[propext]`. Sobre
`edgeDisjEither = edgeDisj || edgeDisj2`, `no_contact_of_either_shadow_boxDisj` prueba que cajas
disjuntas en **cualquiera** de las dos sombras implican que ningún punto entero cae en ambos
segmentos (`[propext, Quot.sound]`). `spectreVert` fija los **14 vértices** del Spectre en
`ℤ[ζ₁₂]` sin trigonometría; `spectre_aristas_no_adyacentes` decide las **77** parejas no adyacentes
(154 pares ordenados) y `spectre_contorno_simple` las levanta a segmentos cerrados
(`[propext, Quot.sound]`), y `spectre_par_sin_contacto` cierra las **196** parejas entre el contorno
y su copia girada 30° + traslación `ζ` (`[propext, Quot.sound]`). **Falsador ejecutado:** el motor
`scripts/kernel_separacion_exacta.py` reproduce la decisión en stdlib pura y verifica paridad en
1 693 938 casos (`--self-test`, RC 0), con 0 `float` en geometría; su `--benchmark` mide 94.85 %
de poda y 2.4–2.8× sobre cinco familias del contorno, mientras el parche real conserva 95.01 % y
1.70× (`EVIDENCIA_PODA_ARISTA.json`). La portabilidad comercial se documenta en
`APLICACIONES_EXTERNAS.md` (gate Merkle y verificador sin `ε`). **No** cierra `pairOK_sound`: la
separación de cajas no es la implicación de interiores disjuntos.

**H9 — poda bi-sombra medida sobre 12 copias quirales del Spectre (`CONFIRMADA`).**
`H8` probó que cajas disjuntas en **cualquiera** de las dos sombras excluyen contacto, pero dejó
abierto si `proj2` paga como poda sobre un parche real. `scripts/poda_spectre_z12.py` toma 12
copias de `Tile(1,1)`: la copia `k` es el contorno girado `ζ₁₂^k` y trasladado `5·ζ₁₂^k`, con
`k = 0…11`. El anillo de radio 5 es el primero sin contacto (radios 2, 3 y 4 sí tocan). Sobre sus
**12 936** pares de aristas (66 parejas de baldosas × 196), la intersección exacta de segmentos en
`Q(√3)²` con sólo `int` da **0 contactos**; `proj1` sola cierra **12 044** pares (93.10 %) y deja
**892** falsos solapamientos; `proj1 || proj2` cierra **12 936** (100 %) y resuelve los **892**
(100 %), con 0 sin resolver. `CONFIRMADA` según el criterio preregistrado: cierre doble estricto
> 95 % y resolución del 100 % de los falsos de `proj1`. **Falsador ejecutado:** `--verificar`
recalcula y compara la evidencia byte a byte; dos corridas dan el mismo `sha256` y el script no
usa reloj, red ni `float`. Límite escrito: mide una familia determinista, no demuestra que `proj2`
cierre todo parche, y **no** cierra `H7`.

**H9a — testigo extremo de no-contención (`MEDIDA`, no teorema).**
`scripts/testigos_h9.py` ataca la idea de cerrar `pairOK_sound` con un funcional lineal: para cada
pareja ordenada busca una de las 12 direcciones de 30° y un vértice de una pieza con proyección
mayor o igual que todo el otro polígono. Se confirma sin fallos en las **5 852** parejas ordenadas
del parche de 77 fichas y en las dos orientaciones del par Spectre
(`EVIDENCIA_H9_TESTIGOS.json`, `sha256 a4562e02…`). Pero el testigo es **condición necesaria de no
contención, no certificado de interiores disjuntos**: el mismo script exhibe el par cuadrado /
triángulo de `contraejemplo_pairOK.py`, donde el testigo existe en ambas direcciones y los
interiores se solapan en `(¼, ⅘)`. El salto que falta es exactamente Jordan para polígonos; por eso
`pairOK_sound` **no** se declara cerrado y no se añaden axiomas. Lo que sí se entrega es el
**recibo B2B** de `scripts/kernel_separacion_exacta.py`: una línea canónica con 12 936 pares,
poda exacta `12936/12936`, 0 contactos, veredicto `SIN_COLISION` y `sha256 1480c27f…`, verificable
sin Lean y sin red con `--verificar-recibo`.

**H6 — el piso de 2 133 productos (probabilidad media, valor bajo).** Quedan 2 133 `properCross`
tras la poda por arista. Un barrido por caja ordenada podría bajar ese número, pero el techo es el
`P1_Podado` de 88.1 s y el corpus ya compila en 41 s de pared. **Falsador:** si la poda adicional no
supera el 20 % de los 88.1 s, se revierte; no se formaliza nada antes de medirlo.

**H7 — `pairOK_sound` por Jordan discreto (probabilidad baja, valor medio).** Cerrar la implicación
«(2)+(3) ⇒ interiores disjuntos» exige Jordan para polígonos simples, o un argumento de número de
vueltas igual de costoso. `Disjuntos` es una conjunción booleana: el parche queda certificado sin
ese puente, y la lectura geométrica la sostiene geometría exacta en Python. **No se persigue ahora**;
si se persigue, el falsador ya existe (`scripts/contraejemplo_pairOK.py`) y el refinamiento del
decisor debe hacerlo fallar antes de escribir una línea de Lean.

La lección que sí se exporta: cuando el consumidor necesita «estos dos conjuntos no se tocan», el
enunciado correcto es sobre conjuntos y la prueba es `omega`; cuando necesita el valor de un decisor,
hay que demostrar además que el decisor *significa* lo que se cree. La primera pieza ya viaja; la
segunda es la deuda nombrada.

## 13. H10: oráculo exacto de solape y refutación del parche (2026-12-03)

**Hipótesis preregistrada.** Un oráculo de cuatro cláusulas sobre `Q(√3)` decide el solape de
interiores, incluido el contraejemplo Q/T de H9, y devuelve `SIN_SOLAPE` en el anillo de radio 5 y
en el parche de 77 fichas. `CONFIRMADA` sólo si (1) Q/T sale `COLISION_INTERIOR`, (2) anillo y
parche salen `SIN_SOLAPE` con área entera invariante y (3) dos corridas dan el mismo `sha256`.

**El oráculo.** `scripts/testigos_h10_exacto.py` normaliza ambos polígonos a sentido antihorario y
declara `COLISION_INTERIOR` si se cumple alguna de estas condiciones:

1. alguna arista de un polígono cruza **propiamente** a alguna del otro;
2. dos aristas son colineales, se solapan en un tramo de longitud **positiva** y, normalizadas al
   mismo sentido, apuntan en la **misma** dirección (los interiores quedan del mismo lado);
3. algún vértice de uno está estrictamente dentro del otro;
4. un punto interior exacto de uno está estrictamente dentro del otro.

Si no se cumple ninguna, devuelve `SIN_SOLAPE`. La aritmética es `Fraction` en `Q(√3)` y enteros
en `ℤ[ζ₁₂]`; no hay `float`, red ni reloj. La **completitud** del criterio invoca Jordan para
polígonos simples: es exacto como cómputo determinista, no un teorema Lean nuevo.

**Resultado (1): Q/T, sí.** El cuadrado y el triángulo de H9 comparten el tramo `x = 0`,
`1/2 ≤ y ≤ 1`, con los interiores del mismo lado y sin cruce propio. El oráculo los clasifica
`COLISION_INTERIOR` en ambas direcciones y verifica que `(1/4, 4/5)` cae estrictamente dentro de
los dos. Un test de vértices — el de H9a — no lo ve, porque el punto de solape no es vértice.

**Resultado (2): el anillo, sí; el parche, no.** El anillo de 12 copias del Spectre da **132**
casos ordenados `SIN_SOLAPE` y **12 936** pares de aristas con **0** contactos; `area2_z12` de la
baldosa vale `[24, 24]`, es única e invariante bajo giro y traslación. Pero el parche de 77 fichas
da **5 852** casos ordenados con **2 colisiones**: `(55, 57)` y `(57, 55)`. La arista `A2` de la
ficha 55 contiene a la `B11` de la 57 en el mismo sentido, así que se cumplen las cláusulas 2 y 4;
el punto exacto `(15, −43/10)` está estrictamente dentro de ambas. Las 77 fichas tienen la misma
área exacta en valor absoluto, de modo que no hay contención estricta: es solape de borde.

**Consecuencia: `pairOK` es falso en este parche.** `pairOK` sólo mira cruces propios y un testigo
interior; para `t55`/`t57` devuelve `true` porque cada testigo queda fuera del otro polígono y no
hay cruce propio. El solape colineal se le escapa. Por tanto `pairOK_sound` no está «sin probar»:
es **falso sobre el parche concreto**. El mismo par de vértices aparece en la implementación de
referencia `isohedral/hatviz` (`constructPatch`), de la que este repositorio es un port fiel: no es
un bug del port. La causa es estructural y ya estaba escrita en `README.md` §8: los contornos de
metatil no son la unión de sus hijos, y un hijo del metatil 19 (`P`) se sale y se solapa con uno del
20 (`H`). El teorema Lean `check tiles = true` sigue siendo cierto como proposición booleana; lo
que se refuta es su lectura geométrica.

**Veredicto honesto: `REFUTADA_EN_EL_PARCHE`.** Se cumple (1), se cumple (3) —el `sha256` es el
mismo en dos corridas—, pero (2) falla por el parche. La evidencia queda en
`EVIDENCIA_H10_EXACTO.json` (`sha256 d9872f01…`) con `h10_oraculo_validado = true` y
`h10_confirmada = false`. No se añaden axiomas ni `sorry`; la deuda `pairOK_sound` se actualiza de
«indemostrada» a «refutada en el parche de referencia».

**Paquete B2B autónomo.** `scripts/verificar_geometria_b2b.py` (179 líneas en H10; H11 lo
generaliza en §14) recalcula por su cuenta los 12 936 pares del anillo y acepta el recibo
`RECIBO_B2B.json`; un byte cambiado en el recibo devuelve RC 1. El `--self-test` de
`kernel_separacion_exacta.py` lo ejecuta por `subprocess` en un directorio temporal, comprueba el
RC 0 del recibo válido y el RC 1 de la mutación, y sube el total a **1 693 941** casos
(H11, §14: **1 693 958**).

## 14. H11: `pairOK_exacto` en Lean y recibo de layout para polígonos arbitrarios (2026-12-03)

**Hipótesis preregistrada.** Dos partes independientes, cada una con su criterio.

* `H11_1`: existe un predicado Lean `pairOK_exacto` que coincide con el oráculo de H10 sobre las
  **5 852** parejas ordenadas del parche, devuelve `false` en `(55, 57)` y `(57, 55)`, y no usa
  `sorry` ni `native_decide`.
* `H11_2`: el recibo B2B deja de ser un recuento del anillo y pasa a llevar el **layout entero**,
  de modo que un tercero pueda verificar cualquier conjunto de polígonos en `ℤ[ζ₁₂]` con las
  cuatro cláusulas exactas, incluido un testigo racional del solape.

**`H11_1` — el predicado exacto, en Lean, sobre el parche concreto.**

`FormalizacionMonotile/Geometria/SeparacionZ2.lean` añade tres definiciones sobre `Pt`:

* `dot u v` — producto escalar entero;
* `colSameDirOverlap a b c d` — dos aristas colineales que se solapan en un tramo de longitud
  positiva y, normalizadas, apuntan en el mismo sentido;
* `colSameSideOverlap oa ob a b c d` — lo anterior con el factor de orientación `oa * ob`, que
  normaliza fichas de sentido horario y antihorario.

`scripts/generar_p1_exacto.py` genera `FormalizacionMonotile/Hat/P1_Exacto.lean` (14 849 líneas,
898 011 B) y **verifica** que el conjunto de pares colineales calculado por él es exactamente
`{(55,57), (57,55)}` (RC 1 si cambia). El módulo define `colOverlapTile`, `pairOK_exacto`,
`pairOK_comm`, `pairOK_exacto_of_box` y `pairOK_exacto_of_edges` y contiene:

| bloque | cardinal | prueba |
|---|---|---|
| parejas ordenadas con cajas disjuntas | **5 346** | `pairOK_exacto_of_box` |
| parejas con caja solapada y `colf = false` | **504** | `pairOK_exacto_of_edges` |
| parejas con solape colineal | **2** | `exacto_55_57`, `exacto_57_55` = `false` |
| `exacto_i_j = true` | **5 850** | `decide` sobre `Int` |

`lake build FormalizacionMonotile.Hat.P1_Exacto` da RC 0. `#print axioms` de `pairOK_comm`,
`pairOK_exacto_of_box`, `pairOK_exacto_of_edges`, `exacto_0_1`, `exacto_76_75`, `exacto_55_56`,
`exacto_55_57`, `exacto_57_55` y `col_55_57` devuelve exactamente
`[propext, Classical.choice, Quot.sound]`: los mismos axiomas que `pairOK`, sin `sorryAx` y sin
`native_decide` nuevos. La refutación deja de ser un cómputo externo: **`pairOK_exacto t55 t57 =
false` es un teorema**.

Consecuencia escrita: `pairOK_sound` es falso sobre el parche de referencia; `pairOK_exacto` es el
predicado que sí describe la geometría de las 77 fichas. El sub-parche de 76 fichas (sin la 55 o
sin la 57) es limpio bajo el mismo predicado; lo que no se hace es fingir una recolocación.

**`H11_2` — el recibo de layout (`b2b-layout-v1`).**

`scripts/verificar_geometria_b2b.py` se reescribe (587 líneas, sólo `hashlib`, `json`, `sys`,
`fractions`; **cero imports internos**) para auditar layouts arbitrarios. El recibo lleva dentro:

* `poligonos`: lista de polígonos, cada vértice `[a, b, c, d]` entero de `ℤ[ζ₁₂]` (`z = a + bζ +
  cζ² + dζ³`, `ζ = e^{iπ/6}`), y `escala` entera positiva;
* `aritmetica`, `caso`, `conteo` por veredicto, `n`, `vertices`, `pares_ordenados`;
* `aristas` (auditoría de la poda: `pares`, `poda_proj1`, `poda_num`, `contactos`);
* `testigo` opcional: `{motivo, par, punto}` con el punto como dos fracciones `[num, den]`
  reducidas y con denominador positivo;
* `sha256` del contenido canónico (claves ordenadas, sin espacios).

La decodificación a `Q(√3)²` es exacta y sin denominadores: `x = (2a + c) + b√3`,
`y = (b + 2d) + c√3`, representados como pares enteros `(p, q) = p + q√3`. El verificador
recalcula desde cero, sin confiar en ningún campo: normaliza a antihorario, aplica las cuatro
cláusulas de H10 en orden (cajas, cruce propio, borde colineal del mismo lado, contención estricta
por vértices y por punto interior) y exige que `veredicto`, `conteo`, `aristas` y `testigo`
coincidan con la recalculación. `SIN_COLISION` prohíbe declarar testigo; `COLISION_DETECTADA` exige
que el testigo esté **estrictamente** dentro de los dos polígonos del primer par en colisión.

Tres recibos canónicos, generados con `scripts/generar_layouts_h11.py` y sellados por
`kernel_separacion_exacta.py`:

| recibo | policlígono | pares | aristas | veredicto | `sha256` interno |
|---|---|---|---|---|---|
| `RECIBO_ANILLO_Z12.json` | 12 baldosas, escala 1 | 132 | 12 936 | `SIN_COLISION` | `c6a74ee7…` |
| `RECIBO_PARCHE_Z12.json` | 77 fichas, escala 2 | 5 852 | 494 494 | `COLISION_DETECTADA` | `288f8a49…` |
| `RECIBO_LIMPIO_Z12.json` | 76 fichas, escala 2 | 5 700 | 481 650 | `SIN_COLISION` | `09db0b3a…` |

El recibo del parche declara el testigo `(15, −43/10)` en el par `[55, 57]`, motivo «borde
colineal compartido con interiores del mismo lado». El del anillo reproduce **exactamente** los
recuentos del recibo audit-only `RECIBO_B2B.json` (`12 936` pares, `12 044` los cierra `proj1`
sola, `0` contactos), que se conserva y sigue verificándose: la generalización no rompe el caso
anterior, lo contiene.

**Cierre.** `--self-test` del kernel añade un grupo que verifica los tres recibos con el
verificador autónomo por `subprocess`, comprueba el dictamen de cada uno, la igualdad de recuentos
con `RECIBO_B2B.json` y rechaza (RC 1) un byte mutado del anillo y un veredicto manipulado del
parche **con el `sha256` recalculado**: la geometría manda, no el hash. Total: **11 grupos,
1 693 958 casos, RC 0** (H12 añade un grupo de ingesta: 12 grupos, 1 693 966 casos, §15).

**Límites que quedan escritos.** (1) La completitud del criterio de cuatro cláusulas invoca Jordan
para polígonos simples; es exacto como cómputo determinista, no un teorema Lean de completitud.
(2) `b2b-layout-v1` decide solape de **interiores**; no decide áreas ni factibilidad de empaquetado.
(3) El parche de 77 fichas sigue siendo el de referencia, con su solape; el layout limpio se
obtiene retirando una ficha, no recolocándola. (4) El coste del verificador es cuadrático en pares
de aristas: 494 494 pares del parche en ~5 s por corrida en esta máquina; para mallas grandes, la
poda bi-sombra de H8/H9 sigue siendo el prefiltro.
## 15. H12: el último `native_decide`, el hueco de la ficha 57 y la ingesta externa (2026-12-03)

**Hipótesis preregistrada.** Tres partes, cada una con su falsador escrito antes de medir.

* `H12_1`: `HatP0.patch_disjoint` se demuestra **sin `native_decide`** descomponiendo sus 2 926 parejas
  en las de cajas disjuntas y `decide` sobre las restantes; `lake build` RC 0, **0 warnings**, y
  `#print axioms` contenido en `[propext, Classical.choice, Quot.sound]`. Falsador: si un `decide`
  pasa de 120 s por meta, se documenta y no se rompe el build.
* `H12_2`: barrido determinista de **12 giros × 28 561 traslaciones = 342 732 candidatos** alrededor
  de la ficha retirada 57, contra las 76 restantes, con poda por cajas y las cuatro cláusulas exactas
  de H10; evidencia canónica con `sha256` reproducible. Si aparece una colocación válida, recibo
  `b2b-layout-v1` de 77 fichas `SIN_COLISION`.
* `H12_3`: `scripts/ingestar_layout_b2b.py` (stdlib puro, `Fraction`) que convierte JSON de vértices
  y SVG simple a `b2b-layout-v1`, con RC 0 en flujo válido y RC 1 ante 1 byte mutado.

**`H12_1` — P0 sin `native_decide`.**

`scripts/generar_p0_hat.py` emite ahora `FormalizacionMonotile/Hat/P0.lean` (8 941 líneas,
452 987 B) con **3 242 teoremas** y cero `native_decide`. La descomposición:

| bloque | cardinal | cierre |
|---|---|---|
| `bbox_t*` — caja de cada ficha | 77 | `box_eq_mkP` + 4 `decide` |
| `edges_t*` — aristas de cada ficha | 77 | `decide` sobre literales de `Pt` |
| `self_t*` — `selfOK` | 77 | `decide` |
| `par_i_j` con cajas disjuntas | 2 673 | `pairOK_of_boxLitsP … (by decide)` |
| `par_i_j` con caja solapada | 253 | `pairOK_of_edgesP … (by decide)` |
| `allOK_i` por sufijos | 76 | `rw [allOK_cons]` + `simp` |
| `selfs`, `patch_disjoint` | 2 | `simp` |

El módulo `P0` compila en **190 s** en esta máquina; cada `decide` ve literales de `Q` y de `Pt`,
no `foldl` reconstruidos, y el `decide` monolítico se descartó antes por agotar la recursión.
`Box` no tiene
`DecidableEq`, así que la igualdad de cajas se hace con `box_eq_mkP` (cuatro `decide` sobre `Q`).
`set_option maxRecDepth 100000` es **obligatorio**: sin él Lean agota la recursión al normalizar las
listas de 77 fichas. No hizo falta renombrar nada: `patch_disjoint` y `referencia_p0`
(`P3_Interfaz`) siguen siendo el mismo nombre.

**Corrección semántica, escrita en el módulo.** `check` es el predicado **débil**: cajas disjuntas,
ningún cruce propio de aristas y ningún testigo interior dentro de la otra ficha. Eso **no** equivale
a «interiores disjuntos»: la pareja `(55, 57)` satisface `check` y se solapa, como demuestran el
testigo racional de `RECIBO_PARCHE_Z12.json` y el teorema `pairOK_exacto t55 t57 = false` de
`Hat.P1_Exacto`. El docstring antiguo («los 77 sombreros tienen interiores disjuntos») era falso y
está corregido. Lo que H12_1 compra es que **la afirmación que P0 realmente hace** ya no depende de
`native_decide`.

**`H12_2` — el hueco de la ficha 57 no es un hueco.**

`scripts/resolver_hueco_t57.py` recorre los 342 732 candidatos con `int` en `ℤ[ζ₁₂]` y `Fraction` en
`Q(√3)`, sin `float` y sin red. Poda y resultado:

| etapa | cardinal |
|---|---|
| candidatos (12 giros × 13⁴ traslaciones) | 342 732 |
| caja que toca la de la ficha retirada | 13 601 |
| solape positivo con el footprint retirado | 9 617 |
| colocaciones `SIN_COLISION` con las 76 fichas | **89** |
| de ellas, con algún contacto de borde | **0** |

Las 89 son todas de giro `k = 0` y **ninguna comparte una sola arista completa** con el parche: sólo
2 cubren media arista (longitud 1/2) y las otras 87, cero. En el parche original cada ficha comparte
**al menos 6 aristas completas** (mediana 12, máximo 13). El criterio de cierre —decidido en H12, no
preregistrado, y declarado en la evidencia— exige alcanzar ese mínimo: una ficha del parche encaja
compartiendo bordes, no flotando en el hueco. Veredicto: **`SIN_REINSERCION`**. La ficha 57 es
redundante; el parche limpio se obtiene **retirándola** (76 fichas, `RECIBO_LIMPIO_Z12.json`), no
recolocándola.

La evidencia `EVIDENCIA_H12_HUECO_T57.json` guarda los dos hechos a la vez —89 colocaciones libres de
colisión y 0 con contacto— para que nadie lea «hay 89 soluciones» como «el hueco está resuelto». El
recibo de 77 fichas con la colocación canónica `t57 → (−5, 6, 5, −5)` se emite igualmente, etiquetado
como **ficha libre** (`LAYOUT_H12_77_Z12.json`, `RECIBO_H12_77_Z12.json`, `SIN_COLISION`,
`sha256 4fcf1747…`): es un layout válido, no una reparación.

**`H12_3` — ingesta de formatos poligonales estándar.**

`scripts/ingestar_layout_b2b.py` (stdlib puro: `argparse`, `json`, `re`, `Fraction`) acepta dos
dialectos y sella layout + recibo:

* `--formato json-vertices`: lista de polígonos (o `{"poligonos": …}`), vértices `[x, y]` o
  `{"x": …, "y": …}`. El JSON se lee con `parse_float=str`: los decimales entran como texto exacto y
  nunca pasan por binario.
* `--formato svg`: `polygon`/`polyline` con `points` y `path` con comandos absolutos `M L H V Z`.
  Se rechazan `transform`, comandos relativos y curvas: transformar en silencio sería certificar un
  dibujo que no es el dibujo.

Un vértice racional `(x, y)` se codifica como `[s·x, 0, 0, s·y]` en `ℤ[ζ₁₂]` (`2s·(x, y)` al
decodificar); `s` es el mínimo común múltiplo de los denominadores y `--escala` sólo puede subirlo.
Ejemplo versionado: `EJEMPLO_INGESTA_VERTICES.json` (2 triángulos, escala 2) → `LAYOUT_INGESTA_B2B.json`
y `RECIBO_INGESTA_B2B.json` (`SIN_COLISION`, `sha256 781963e5…`). Los dos dialectos se ejercitan en el
self-test, incluido un `path` con `H`/`V` y el rechazo de `m … l … z`.

**Cierre.** `lake build` RC 0, 0 warnings. `#print axioms HatP0.patch_disjoint` y
`HatP3.certificado` devuelven `[propext, Classical.choice, Quot.sound]`; ya no queda ningún
`native_decide` en el árbol de `Hat`. El self-test del kernel cierra H12 con **12 grupos / 1 693 966
casos** —el grupo nuevo reproduce la ingesta byte a byte, verifica el recibo, lo muta en 1 byte y
exige RC 1—; H13 lo lleva a **13 grupos / 1 693 977 casos**.

**Límites que quedan escritos.** (1) `H12_2` decide una **ventana**: `[−6, 6]⁴` por giro; el negativo
es «no hay reinserción con contacto en esa ventana», no un teorema sobre todo `ℤ⁴`. (2) El criterio de
contacto (≥ mínimo del parche) se decidió en H12 y está declarado en la evidencia; con el criterio
débil «sólo no colisionar» habría 89 soluciones, y por eso se publican ambas cifras. (3) El adaptador
de ingesta sólo acepta coordenadas racionales puras (`b = c = 0`): un vértice con parte `√3` exige
escribir el layout `Z[ζ₁₂]` a mano. (4) SVG sin `transform`, sin comandos relativos y sin curvas; el
eje Y no se invierte, se conserva el dibujo tal cual.

---

## 16. H13: el parche de 77 fichas formalizado sin colisión, el área exacta y el paquete B2B (2026-12-03)

H12 dejó dos hechos separados: el layout de 77 fichas con la ficha 57 reinsertada **no colisiona**,
pero tampoco es una reparación edge-to-edge (`SIN_REINSERCION`: 0 aristas completas compartidas). H13
no vuelve a buscar la ficha: toma ese layout como objeto y demuestra en Lean lo que sí es cierto,
sin venderlo como lo que no es.

**`H13_1` — las 5 852 parejas ordenadas, certificadas.**

`scripts/generar_p1_reparado.py` emite `FormalizacionMonotile/Hat/P1_Reparado.lean` (8 930 líneas).
Las 76 fichas que no son la 57 se declaran como alias definicionales de `Hat.P0`; por eso sus
2 850 parejas citan `HatP0.par_i_j` sin volver a decidir. Sólo se decide lo nuevo:

| bloque | cardinal | cómo se cierra |
|---|---|---|
| caja envolvente (`bbox_t*`) | 77 | `box_eq_mkP` + 4 `decide` sobre `Q` |
| aristas (`edges_t*`) | 77 | `decide` sobre literales de `Pt` |
| `selfOK` de cada ficha | 77 | `decide` |
| área y signo por ficha | 154 | `decide` |
| `areaOK` por ficha | 77 | `decide` |
| parejas con caja solapada: borde colineal (`colf_i_j`) | 250 | literales de aristas + `decide` |
| parejas con caja solapada: `pairOK` | 250 | `pairOK_of_edgesP … (by decide)` |
| parejas con cajas disjuntas | 2 676 | `pairOK_exacto_of_boxP … (by decide)` |
| `exacto_i_j` (i < j) | 2 926 | cita `pairOK` y `colf`, o la caja |
| `allExacto_i` por sufijos | 77 | `rw [allExacto_cons]` + `simp` |

El total son 2 926 parejas no ordenadas, es decir **5 852 ordenadas**, cada una con
`pairOK_exacto = true`. La ficha 57 se traslada por

```
Δ = (−65, 78, −52, 65)   en las coordenadas de P0
  = (−5, 6, 5, −5)       en Z[ζ₁₂],
```

que es exactamente la colocación canónica de H12. Como `c ≠ 0`, sus vértices tienen componente
`√3` y el certificado vive en `Hat.P0` (`Q = u + v√3`), no en el retículo entero de `P1_Kernel`.
La aritmética sigue siendo exacta y sin `native_decide`: el signo se decide comparando `u²` con
`3v²`.

`#print axioms` devuelve:

| teorema | axiomas |
|---|---|
| `HatP1R.parche_reparado` | `[propext, Classical.choice, Quot.sound]` |
| `HatP1R.parche_area` | `[propext]` |
| `HatP1R.parche_selfs` | `[propext, Classical.choice, Quot.sound]` |

**`H13_2` — el área doblada es la misma para las 77, y qué significa.**

Cada ficha satisface un teorema literal de área:

```
area2 t_i.verts = ⟨0, 10816⟩  o  ⟨0, −10816⟩        (en Q(√3), escala de P0)
|area2 t_i.verts| = 10816·√3
```

`parche_area : tiles.all areaOK = true` une los 77 casos. En la reescala entera de `P1_Kernel`
(`X = 2·x_u`, `Y = 2·y_v`) el mismo invariante vale **43 264**: el determinante entero es
`4 · 10816`, porque `x_v = y_u = 0` en todas las fichas y el factor `√3` del eje Y desaparece al
pasar a la sombra entera. Las dos cifras son el mismo hecho en dos unidades; la de P0 es
`10816·√3` y la de P1 es `43 264`.

Este teorema **no** sustituye a Jordan. El área igual no prueba que los interiores sean disjuntos:
una ficha podría estar estrictamente contenida en otra sin cambiar su área. La no-contención se
certifica punto a punto con los testigos de `pairOK_exacto` (vértices y punto interior), que es
justo la cláusula que el predicado decide. H13 deja esa frontera escrita en el módulo y aquí.

**`H13_3` — el paquete B2B de cuatro ficheros.**

`scripts/ingestar_layout_b2b.py` gana un modo que no ingesta dibujos, sino que **empaqueta** un
layout ya codificado:

```bash
python3 -B scripts/ingestar_layout_b2b.py --paquete-b2b \
    --entrada LAYOUT_H12_77_Z12.json --caso h13-parche-reparado-77 \
    --salida-dir PAQUETE_B2B
```

Escribe exactamente:

| fichero | contenido |
|---|---|
| `recibo_layout.json` | recibo `b2b-layout-v1` resellado desde `poligonos` y `escala` |
| `verificar_geometria_b2b.py` | copia autónoma del verificador, sin imports del repositorio |
| `DICTAMEN_GEOMETRICO.md` | veredicto, conteos, cláusulas y límites, en texto |
| `MANIFIESTO_SHA256.txt` | SHA-256 de los otros tres, con nombres relativos |

El paquete no contiene ninguna ruta `/Users/marlene`, ni rutas absolutas, ni marcas de tiempo: dos
ejecuciones producen bytes idénticos (`cmp`). El recibo del layout reparado tiene
`sha256 803e27d7c4dad4663a1fd39fbfb29198a401fa05aab86d9e3608a2bacff17458` y veredicto
`SIN_COLISION` con 77 polígonos, 5 852 pares ordenados y 1 963 contactos de aristas. Un byte
cambiado en el recibo hace que el verificador empaquetado responda `RECHAZADO` con RC 1.

**Cierre.** `lake build` RC 0 y 0 warnings con `P1_Reparado` en la raíz. El self-test del kernel
pasa a **13 grupos / 1 693 977 casos**: el grupo nuevo genera el paquete dos veces, compara los
cuatro ficheros byte a byte, comprueba el manifiesto, ejecuta el verificador empaquetado y muta el
recibo en 1 byte exigiendo RC 1. El índice progresivo se reemite con **14 módulos / 35 teoremas**
(entra `P1_Reparado` con sus tres `#print axioms`) y raíz Merkle `bce30eb1…`; `estado.py` resella
`EVIDENCIA_ESTADO.json` con el módulo nuevo y `scripts/generar_p1_reparado.py`.

**Lo que no se afirma.** (1) El layout de 77 es **sin colisión**, no un embaldosado: la ficha 57
flota, y H12 ya demostró que no hay reinserción con contacto en la ventana explorada. (2) El área
igual no implica interiores disjuntos sin monotonía del área; la contención se descarta con los
testigos, no con Jordan. (3) El paquete certifica las cuatro cláusulas del esquema B2B, no una
disjunción métrica de interiores para polígonos no convexos.

## 17. H14: la ficha 57 encaja por arista, el entero de enrollamiento y la holgura exacta (2026-12-03)

H13 cerró el parche de 77 fichas sin colisión y dejó dos fronteras explícitas: la ficha 57 flotaba
(sin arista completa compartida) y el certificado `pairOK` usaba el `Bool` `inside`, no el entero de
enrollamiento. H14 ataca las dos y amplía el paquete B2B con una decisión métrica que antes no
existía: la **holgura mínima exacta** entre fronteras y la **comparación de revisiones**.

**`H14_1` — la ficha 57 sí tiene encaje de arista, y se adopta.**

`scripts/buscar_encaje_arista_t57.py` enumera las aristas **frontera expuestas** del parche de 76
(arista que ninguna otra ficha cubre con un tramo colineal de longitud positiva): **160 aristas en 38
fichas**. Contra ellas prueba las 24 orientaciones del grupo dihedral de orden 12 (12 giros ×
reflexión) y, para cada orientación, la traslación entera que hace coincidir la arista de la ficha 57
con una arista frontera, con solape de área positiva sobre el hueco retirado. Son **2 427
candidatos únicos**, **190 con solape de hueco** y **5 encajes** que además pasan el oráculo de cuatro
cláusulas contra las 76 fichas.

El mejor encaje es `ref0` —reflexión, giro 0, traslación `T = [14, −6, −17, 1]` en `ℤ[ζ₁₂]`—, que
comparte **4 aristas completas** con la ficha 62 (aristas 62:6, 62:7, 62:8 y 62:9). La mejor
alternativa **sólo con rotación** es `rot6`, `T = [69, 6, −16, −5]`, con **1 contacto**. No se fuerza
la rotación: se adopta la reflexión porque duplica la continuidad de borde y sigue siendo una
isometría del retículo.

`--adoptar` escribe `LAYOUT_H14_77_Z12.json` (la ficha 57 pasa a ser el polígono ganador; las otras
76 se copian literalmente) y guarda la procedencia con el `sha256` de la evidencia. `--verificar`
recalcula la evidencia desde `LAYOUT_H12_77_Z12.json` y comprueba que el layout adoptado deriva del
mejor encaje, sin mirar el reloj ni la red:

```bash
python3 -B scripts/buscar_encaje_arista_t57.py --generar
python3 -B scripts/buscar_encaje_arista_t57.py --adoptar
python3 -B scripts/buscar_encaje_arista_t57.py --verificar
```

La evidencia reproducible es `EVIDENCIA_H14_EDGE_T57.json` (RC 0, veredicto
`ENCAJE_EDGE_ENCONTRADO`) y el layout adoptado da `SIN_COLISION` con 5 852 pares ordenados y
**1 988 contactos** de arista (frente a los 1 963 de H13); el delta son contactos de la ficha
movida y, entre ellos, 4 son aristas completas compartidas con la 62.

**`H14_2` — el entero de enrollamiento, no sólo el `Bool`.**

`FormalizacionMonotile/Geometria/SeparacionZ2.lean` gana `edgesGoZ12`, `windStepZ12`,
`winding2Z12` y `winding2Z12_nil` dentro de `HatP1`, con fachada en `SeparacionZ2`. El entero de
cruces se calcula igual que `inside`, pero se devuelve como `Int` en vez de colapsarse a «distinto
de cero». `scripts/generar_p1_interiores.py` emite entonces
`FormalizacionMonotile/Hat/P1_Interiores.lean` (239 líneas, generado, no editable a mano):
77 teoremas `winding_t*`, 77 `disjRow_t*`, `selfRow_all`, `disjRow_all` y los tres agregados

| teorema | qué dice |
|---|---|
| `HatP1I.winding_self` | cada testigo propio tiene enrollamiento `+1` o `−1` |
| `HatP1I.winding_disjoint` | los 5 852 pares ordenados `i ≠ j` dan enrollamiento `0` |
| `HatP1I.paresOrdenados_eq` | la lista tiene longitud 5 852 |

El reparto propio es **67 fichas con `+1` y 10 con `−1`** (3, 9, 15, 27, 33, 39, 47, 53, 59, 67).
Los axiomas son `[propext, Classical.choice, Quot.sound]` y `paresOrdenados_eq` no depende de
ninguno. `--verificar` regenera el fichero y lo compara byte a byte; la cabecera sella el `sha256` de
`P1_Kernel.lean` usado al generar.

El alcance está escrito en el propio módulo: se ejecuta sobre el parche entero de `P1_Kernel`
(`2ℤ[ζ₁₂]`), no sobre el layout H14, porque la ficha 57 de H12/H14 tiene `c ≠ 0` y sale de
`Q(√3)²`. Además, `winding2Z12 p l = 0` **no** significa «`p` está fuera de `l`»: faltan Jordan y
simplicidad. Lo certificado es el **valor del entero**, no esa equivalencia; el parche satisface el
predicado débil `pairOK` y puede tener interiores solapados, porque un solape no obliga al testigo a
caer dentro.

**`H14_3` — holgura exacta y diff de revisiones en el paquete B2B.**

`verificar_geometria_b2b.py` acepta `--holgura-minima NUM/DEN`. La holgura es la **distancia mínima
exacta al cuadrado entre fronteras**, calculada en `Q(√3)` con `Fraction` y expresada en **unidades
de diseño** (las coordenadas internas son `2·escala` veces las de diseño). No hay `float` ni
raíces: se compara el cuadrado. El veredicto pasa a tener tres valores:

| veredicto | significado |
|---|---|
| `SIN_COLISION` | ninguna de las cuatro cláusulas y holgura ≥ mínimo |
| `HOLGURA_INSUFICIENTE` | sin colisión, pero la separación es menor que el mínimo |
| `COLISION_DETECTADA` | alguna pareja incurre en una cláusula de colisión |

Dos fichas que se tocan tienen holgura 0, así que cualquier umbral positivo las declara
`HOLGURA_INSUFICIENTE`: **el parche H14 lo es** (1 988 contactos), y eso no es un defecto del
verificador sino el hecho geométrico. Con colisión no se emite holgura (`holgura2: null`): la
distancia sólo se afirma entre fronteras disjuntas. Sin `--holgura-minima` el payload y el veredicto
son idénticos a H9–H13, de modo que los recibos anteriores siguen valiendo byte a byte.

`--comparar-contra BASE.json` emite un recibo propio, `b2b-comparacion-v1`, que **embebe las dos
revisiones completas** (polígonos y escala) para ser autónomo:

- `sha256_layout` es una huella de `{escala, poligonos}` independiente del `caso`;
- `cambios` es la lista de índices cuya lista de vértices difiere exactamente, orden incluido;
- `area2` es el área doblada total en unidades de diseño, por lado;
- `veredicto` (y `holgura2` si hay umbral) se recalcula por lado.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json \
    --comparar-contra LAYOUT_H12_77_Z12.json
python3 -B scripts/ingestar_layout_b2b.py --paquete-b2b \
    --entrada LAYOUT_H14_77_Z12.json --caso h14-encaje-arista-t57 \
    --comparar-contra LAYOUT_H12_77_Z12.json --holgura-minima 1/10 \
    --salida-dir PAQUETE_B2B
```

El diff v1→v2 da `cambios = [57]`, misma `n = 77` y misma `escala = 2`, `area2` idéntica
(`[0, 1, 308, 1]`, es decir `308√3` en unidades de diseño) y ambos veredictos `SIN_COLISION`. Con
`--comparar-contra` el paquete pasa de cuatro a cinco ficheros: añade
`comparacion_revisiones.json` y una sección al dictamen; el manifiesto se recalcula.

**Cierre.** `lake build` RC 0 y 0 warnings con 32 trabajos (`P1_Interiores` entra en la raíz). El
self-test del kernel pasa a **14 grupos / 1 693 997 casos**: el grupo nuevo comprueba holgura que
pasa y que falla, contacto con holgura 0, payload sin umbral sin campos nuevos, diff v1→v2, diff
idéntico vacío, rechazo de escalas y cardinalidades distintas, y mutaciones de 1 byte en los recibos
de holgura y de comparación. El índice se reemite con **15 módulos / 39 teoremas** (entran `P1_Interiores` con sus
tres `#print axioms` y `HatP1.winding2Z12_nil` en `SeparacionZ2`) y `estado.py` resella **46
artefactos**.

**Lo que no se afirma.** (1) El encaje `ref0` es el mejor de la ventana explorada, no una
optimalidad global. (2) `winding2Z12` certifica el entero, no la equivalencia con «fuera». (3) La
holgura es una distancia entre **fronteras**: no mide interiores de polígonos no convexos. (4) El
paquete sigue certificando las cuatro cláusulas del esquema B2B, no una disjunción métrica de
interiores.

## 18. H15: la topología del layout de 77 fichas, certificada término a término (2026-12-04)

H14 dejó dos cosas fuera: el encaje de la ficha 57 era un enunciado sobre 5 852 pares ordenados, no
sobre un complejo, y el paquete B2B no decía nada sobre la forma del layout. H15 añade la pieza que
faltaba —la geometría y la topología de H14 como **complejo celular exacto en `ℤ[ζ₁₂]`**— y la lleva
al verificador con un flag que no toca ninguna salida anterior.

### 18.1 `H15_1`: la ficha 57 encaja, en Lean

`scripts/generar_p1_h14_edge.py` emite `FormalizacionMonotile/Hat/P1_H14_Edge.lean` (545 341 B,
generado; `--verificar` lo regenera y compara byte a byte):

| teorema | qué dice |
|---|---|
| `HatP1H14.winding_self_H14` | las 77 fichas del layout adoptado dan enrollamiento entero no nulo (66 con `+1`, 11 con `−1`) |
| `HatP1H14.winding_disjoint_H14` | los 5 852 pares ordenados `i ≠ j` dan enrollamiento `0` |
| `HatP1H14.separacion_H14` | los dos hechos anteriores, juntos |
| `HatP1H14.aristas_57_62_cuatro` | la ficha 57 comparte **cuatro aristas completas** con la 62 (`arista_57_62_0..3`) |

Axiomas `[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `native_decide`; compila en 1 min
28 s (`lake build` secuencial). El alcance sigue siendo el del entero: `winding = 0` **no** es «fuera» (faltan Jordan y
simplicidad).

### 18.2 `H15_2`: el complejo, y el hallazgo incómodo

`scripts/generar_topologia_z12.py` decodifica cada layout a puntos enteros (escala 26) y **subdivide
toda arista original por los vértices que caen estrictamente dentro**. El resultado es un 2-complejo
celular con aristas de incidencia 1 (frontera) o 2 (interiores):

| layout | V | E | F | χ | aristas de frontera | ciclos | T-junctions | 1-esqueleto | dual |
|---|---|---|---|---|---|---|---|---|---|
| H14 (ficha 57 = `ref0`) | 526 | 603 | 77 | **0** | 167 | 157 + 10 | 38 | conexo | conexo |
| H14 sin la ficha 57 | 519 | 594 | 76 | 1 | 163 | 163 | 37 | conexo | conexo |
| H15 (ficha 57 = `rot6`) | 530 | 606 | 77 | **1** | 174 | 174 | 37 | conexo | conexo |
| H12 (referencia) | 532 | 607 | 77 | 2 | — | — | — | — | — |
| `LAYOUT_LIMPIO_Z12` | 519 | 594 | 76 | 1 | — | — | — | — | — |

Dos hechos que el recibo B2B no decía y ahora son teorema:

1. **el layout H14 no es edge-to-edge**: 38 vértices caen estrictamente dentro de la arista de otra
   ficha. Por eso el complejo se **subdivide**; sin subdividir, `E` no contaría aristas sino tramos.
2. **el layout H14 no es un disco**: `V + F = E`, es decir `χ = 0`, y la frontera tiene **dos**
   componentes (157 aristas exteriores y 10 del hueco de área sombra 16). Es un **anillo**.

Y un compromiso de diseño que conviene dejar escrito: `rot6` (1 contacto con la ficha 62) da `χ = 1`
con una sola frontera; `ref0` (4 aristas completas) da `χ = 0`. En esta familia **las cuatro aristas
completas con `t62` y el disco son incompatibles**. H15 no elige en silencio: certifica el anillo
`χ = 0` de H14 y el disco `χ = 1` de la reparación `rot6`, en dos módulos separados.

Teoremas de cada módulo (mismo guion en `TopologiaH14` y `TopologiaH15`):

| teorema | qué dice |
|---|---|
| `V_eq`, `E_eq`, `F_eq` | los cardinales, por `decide` |
| `coords_nodup` | las `V` coordenadas son dos a dos distintas (vía monotonía estricta, no `Nodup`) |
| `incidencias_histograma` | la tabla de incidencias es el histograma de las aristas de cara |
| `incidencia_acotada` | toda arista tiene incidencia 1 o 2 |
| `euler` | `V + F = E + χ`, en forma sin resta truncada |
| `frontera_exacta` | la frontera marcada por los ciclos es exactamente la de incidencia 1 |
| `ciclo1_simple`, `ciclo2_simple`, `ciclos_disjuntos` | cada componente de frontera es un ciclo simple cerrado, y no se tocan (con una sola componente, `ciclo2_vacio`) |
| `cadenas_conteo` | `Σ |∂f| = 77·13 + T` (H14: 1 039 = 1 001 + 38) |
| `conexo` | el 1-esqueleto es conexo, con un árbol BFS explícito y testigo de arista por vértice |
| `dual_conexo` | el grafo dual por aristas compartidas es conexo |
| `tj_sonoras` | cada T-junction es un vértice estrictamente dentro del segmento original de una ficha |

**Coste del kernel, medido.** El primer diseño era inviable: `coords.Nodup` sobre 526 puntos superó
los 12 minutos y `List.range` ni siquiera reduce (agota `maxRecDepth` a 526 elementos). El módulo
final evita las tres trampas con infraestructura reutilizable en `Topologia/Base.lean`:

* `iota n k` (recursión estructural) en lugar de `List.range`;
* `crecientePP` (una pasada de comparaciones consecutivas) más el lema
  `nodup_of_crecientePP` en lugar de un `decide` cuadrático de `Nodup`;
* conectividad del 1-esqueleto con un **árbol BFS explícito** que guarda `padre`, `nivel` y
  `aristaPadre`, certificado por `cadena_de_padre` (niveles estrictamente decrecientes). Las
  coordenadas se conservan ordenadas porque `coords_nodup` se apoya en `nodup_of_crecientePP`; por
  eso no se renumeran los vértices y `cadena_de_padre_lt` queda disponible pero sin usar. La
  renumeración BFS se evaluó y se descartó: con el orden de coordenadas `par i < i` es falso;
* la tabla de incidencias se certifica **una vez** con una identidad de histograma
  (`incidencias_histograma`) y después es una lectura; las propiedades universales sobre aristas se
  enuncian con `List.zip` sobre las tablas literales.

Las coordenadas se emiten en unidades de 26 y desplazadas a un marco no negativo (`MX`, `MY` en
`Int`); `coordDe` las devuelve a `Pt`, así que `onSeg` sigue siendo la geometría exacta de
`SeparacionZ2`.

### 18.3 `H15_3`: el flag `--topologia` en el paquete B2B

`verificar_geometria_b2b.py` y `ingestar_layout_b2b.py` aceptan `--topologia`. Añaden al recibo un
bloque con enteros:

```json
{"topologia": {"V": 526, "E": 603, "F": 77, "chi": 0, "ciclos": [157, 10],
               "componentes": 1, "componentes_dual": 1,
               "componentes_frontera": 2, "frontera": 167, "t_junctions": 38}}
```

Tres garantías verificadas:

1. **sin el flag, la salida es byte a byte la anterior**: `cmp` contra la versión de `HEAD` sobre
   `LAYOUT_H14_77_Z12.json` da idéntico, y el `recibo_layout.json` y el `DICTAMEN_GEOMETRICO.md`
   del paquete también;
2. **dos corridas con el flag son idénticas** (no hay reloj ni orden de `dict` en el hash);
3. **un byte mutado en el recibo da RC 1** (`sha256 no coincide con el contenido`).

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --topologia
python3 -B scripts/ingestar_layout_b2b.py --paquete-b2b --entrada LAYOUT_H15_77_Z12.json \
    --caso h15-rot6-disco --topologia --salida-dir PAQUETE_B2B_H15
```

El self-test del kernel gana `prueba_topologia`: disco (dominó `V=6, E=7, F=2, χ=1`), anillo 3×3 sin
centro (`V=16, E=24, F=8, χ=0`, ciclos `[12, 4]`), islas (`V=8, E=8, F=2, χ=2`), la identidad
`V − E + F = χ` en cada caso, ausencia de la clave sin el flag, rechazo de un vértice fuera de
rejilla y mutación de 1 byte con restauración.

**Cierre.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py` reemitido con los módulos nuevos;
`estado.py` resellado; `kernel_separacion_exacta.py --self-test` RC 0 con los grupos anteriores
intactos.

**Lo que no se afirma.** (1) `χ` y el número de componentes de frontera son **invariantes
combinatorios** del complejo subdividido que construimos, no un teorema de clasificación de
superficies: «anillo» es la lectura de `(χ = 0, dos fronteras, 1-esqueleto y dual conexos)`, no
`H₁ ≅ ℤ`. (2) La subdivisión es nuestra: el layout no es edge-to-edge y el complejo no es el pegado
literal de las fichas. (3) `conexo` es conectividad del 1-esqueleto, no del espacio subyacente.
(4) `dual_conexo` usa adyacencia por arista compartida, no por vecindad de interiores. (5) Nada de
esto decide si el layout es físicamente fabricable: certifica su combinatoria y su geometría de
vértices, no huecos interiores ni espesores.

## 19. H16: homología entera, ley de pegado y corona de 101 fichas (2026-12-04)

H15 dejó la topología contada (`V`, `E`, `F`, `χ`, fronteras). H16 responde lo que el conteo no
decide —los grupos de homología y el efecto de pegar— y lo ejerce sobre una corona grande.

### 19.1 `H16_1`: homología celular exacta sobre `ℤ`

`scripts/homologia_z12.py` reutiliza el complejo subdividido de `generar_topologia_z12.py` y define
los bordes sobre las cadenas libres `C₂ = ℤ^F`, `C₁ = ℤ^E`, `C₀ = ℤ^V`:

* `∂₁(e = (a,b)) = (+1)·b + (−1)·a`;
* `∂₂(f) =` la cadena de aristas de la cara con signo `+1` si el recorrido va de menor a mayor y
  `−1` al revés.

Con esa convención `∂₁∘∂₂ = 0` es telescópica y se comprueba sobre enteros, arista a arista. Los
rangos se calculan por **eliminación entera sin divisiones (Bareiss)**, así que el rango es el de `ℚ`
y el de `ℤ` a la vez; no hay `float` ni red. Los invariantes son
`β₀ = V − rango(∂₁)`, `β₁ = (E − rango(∂₁)) − rango(∂₂)`, `β₂ = F − rango(∂₂)`, y se verifica
`β₀ − β₁ + β₂ = χ`. La ausencia de torsión se certifica con un **menor `F×F` de `∂₂` de determinante
`±1`** obtenido de un árbol BFS del dual; si el dual no es conexo o falta el menor, el campo es
`torsion_libre = false`.

Resultados: H14 anillo `(1,1,0)`, H15 disco y `LAYOUT_LIMPIO_Z12` `(1,0,0)`, corona `(1,1,0)`, todos
con `borde_borde_cero = true`, `euler_poincare = true` y `torsion_libre = true` (islas: `false`).

### 19.2 `H16_2`: leyes de pegado y cavidad en Lean

`FormalizacionMonotile/Topologia/TopologiaH16.lean` (182 líneas, a mano) demuestra en `Int`:

| teorema | enunciado |
|---|---|
| `chi_pegado` | `χ(KA ∪ KB) = χ(KA) + χ(KB) − χ(S)` |
| `chi_cadena` | una cadena simple de `k` aristas tiene `χ = 1` |
| `chi_pegado_cadena` | pegando por una cadena de `k` aristas: `χ(KA ∪ KB) = χ(KA) + χ(KB) − 1` |
| `frontera_pegado` | `|∂(KA ∪ KB)| + 2k = |∂KA| + |∂KB|` |
| `chi_cerrar_cavidad` | rellenar con una cara sube `χ` en 1 |
| `chi_abrir_cavidad` | quitarla lo baja en 1 |
| `testigo_rombo`, `testigo_frontera`, `testigo_cavidad` | testigos literales por `decide` |

Corrección del plan: **rellenar** la cavidad suma 1 a `χ` (H14 anillo `0` → H15 disco `1`); el «baja
1» del enunciado corresponde a abrirla. Axiomas `[propext, Quot.sound]`; 0 `sorry`, 0
`native_decide`; sin `axiom` propio.

### 19.3 `H16_2b`: la corona de 101 fichas

`scripts/generar_corona_z12.py --generar` parte de H14 y pega fichas hacia fuera sobre una arista
**original** del ciclo exterior, resolviendo las sub-aristas por T-junction. Prohíbe coincidencias de
vértices fuera de los extremos compartidos y vértices estrictamente dentro de aristas. El layout
resultante es de **una línea** (el verificador exige `_leer_una_linea`) y lleva `sha256` sellado.

| | V | E | F | χ | frontera | ciclos | T | β | solapes |
|---|---|---|---|---|---|---|---|---|---|
| H14 | 526 | 603 | 77 | 0 | 167 | 157 + 10 | 38 | (1,1,0) | 0 |
| corona | **790** | **891** | **101** | **0** | **431** | **421 + 10** | 38 | **(1,1,0)** | 0 |

`--verificar` exige las seis cláusulas (prefijo H14, conteos, Euler, dos ciclos simples disjuntos,
T-junctions sonoras y 0 solapes). `CoronaH16.lean` (3 522 líneas, generado por el mismo
`generar_topologia_z12.py`) certifica los mismos teoremas que H14/H15. El coste se domina con el
`Mapa` (BST) de `Base.lean`: **≈51 s** de pared, frente a >18 min con listas.

### 19.4 `H16_3`: `--homologia` en el paquete B2B

`verificar_geometria_b2b.py --layout L --homologia` añade el bloque
`{"betti": [...], "borde_borde_cero", "componentes", "euler_poincare", "torsion_libre"}`. Si el
layout trae un bloque `homologia` sellado, lo recalcula y exige igualdad clave por clave. Garantías:

1. sin el flag la salida por defecto es **byte a byte** la de `030702a` en los 8 layouts (`cmp`);
2. un layout `SIN_COLISION` con `--homologia` da RC 0;
3. una coordenada mutada (que genera colisión) o un `betti` alterado da **RC 1**.

```bash
python3 -B scripts/homologia_z12.py --layout LAYOUT_CORONA_Z12.json
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --homologia
python3 -B scripts/generar_corona_z12.py --verificar
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` (H14, H15, corona)
RC 0; `indice_progresivo.py` con **21 módulos / 92 teoremas**; `estado.py` resella **56 artefactos**;
self-test del kernel con **16 grupos / 1 694 026 casos**.

**Lo que no se afirma.** Los Betti son del complejo subdividido, no del espacio físico. `torsion_libre`
sólo se certifica con dual conexo y menor unimodular; en islas es `false`. La corona conserva el
anillo (`χ=0`, dos fronteras), no es un disco. La ley de pegado es aritmética del pushout, no un
cociente de tipos ni una prueba de que un layout concreto se pegue por una cadena dada.

## 20. H17: el generador de H₁, su cociclo dual y Stokes discreto (2026-12-04)

H16 contó los Betti. H17 baja un nivel: extrae un **generador explícito** de `H₁`, un **cociclo**
que lo detecta, y demuestra en Lean el **criterio de obstrucción** al relleno. Tres piezas, más un
flag opt-in en el verificador.

### 20.1 `H17_1`: generadores y cociclo dual

`scripts/homologia_z12.py` añade `generadores(polys)`. Sobre el 2-complejo subdividido de H16
devuelve `z_ext`, `z_int` (las dos componentes de frontera como 1-cadenas orientadas), `z_gen`
(`z_int` cuando `β₁ = 1`) y `alpha` (cociclo del rayo horizontal desde un punto interior de la
cavidad). Las caras se orientan en sentido **horario**, de modo que `∂₂(1_F)` —la suma de caras
con signo— tiene borde `z_ext + σ·z_int`.

| layout | β₁ | `∂₂(1_F)` | σ | `⟨α,z_gen⟩` | `⟨α,z_ext⟩` | winding | rellenable |
|---|---|---|---|---|---|---|---|
| H14 anillo | 1 | `z_ext + z_int` | `+1` | `1` | `−1` | `+1/0` | no |
| corona | 1 | `z_ext + z_int` | `+1` | `1` | `−1` | `+1/0` | no |
| H15 disco | 0 | `z_ext` | — | — | — | — | sí |
| H14\{57} | 0 | `z_ext` | — | — | — | — | sí |

`alpha` tiene 7 entradas `±1` y `z_gen` 10 aristas. Todo con `int`/`Fraction`; cero `float`, cero
red.

### 20.2 `H17_2`: pairing, Stokes y obstrucción en Lean

`CohomologiaH17.lean` (240 líneas, generado desde `generar_topologia_z12.py`) representa una
1-cadena como `List (Nat × Int)` **dispersa**. Define

```
punto α z       = Σ_(i,x)∈α  x · coef z i          (coef suma todas las apariciones)
comb filas w    = concat (zip filas w).map (escala) (concatenación de filas escaladas)
delta α filas   = filas.map (punto α)
```

Sin `suma` ordenada ni Mathlib: la bilinealidad se prueba estructuralmente sobre la concatenación.
Teoremas:

* `punto_append`, `punto_escala` — bilinealidad;
* `stokes`: `punto α (comb filas w) = puntoF (delta α filas) w`, la identidad `∫_M dβ = ∫_∂M β`;
* `obstruccion`: `δ¹α = 0` y `⟨α,z⟩ ≠ 0` ⇒ `¬ ∃ w, comb filas w = z`;
* `delta_cero`, `periodo`, `periodo_ext`, `periodo_int` por `decide` sobre las tablas del anillo;
* `no_relleno`: la cavidad de H14 no se puede rellenar.

Axiomas `[propext, Quot.sound]` en los tres primeros y en `no_relleno`; `[propext]` en
`punto_escala`; ninguno en los `decide`. 0 `sorry`, 0 `native_decide`, 0 `axiom` propio; 0 warnings,
≈9,4 s de módulo.

### 20.3 `H17_3`: `--ciclos-homologia` en el paquete B2B

`verificar_geometria_b2b.py --layout L --ciclos-homologia` añade 15 claves con `z_ext`, `z_int`,
`z_gen`, `alpha`, `sigma`, periodo y enrollamiento, y comprueba `∂₁z_gen = 0`, `δ¹α = 0`,
`⟨α,z_gen⟩ = 1` y la identidad de borde. Garantías:

1. sin el flag, la salida es **byte a byte** la de `0905522` en los 8 layouts (también con
   `--topologia` y `--homologia`, `cmp` idéntico);
2. un layout con el bloque sellado se recalcula y se exige igual clave por clave;
3. mutar **un byte** de `alpha`, `z_gen` o `borde_total` da **RC 1**.

```bash
python3 -B scripts/homologia_z12.py --layout LAYOUT_H14_77_Z12.json
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --ciclos-homologia
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --ciclos-homologia
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py` con **22 módulos / 101 teoremas**; `estado.py` resella los artefactos;
self-test del kernel con **17 grupos / 1 694 043 casos** (incluye `prueba_ciclos_homologia`).

**Lo que no se afirma.** `stokes`/`obstruccion` son álgebra sobre listas, no un cociente de tipos;
las tablas las valida el generador. El certificado Lean cubre el anillo H14; los discos se certifican
como rellenables en Python. El enrollamiento es del complejo subdividido, no del espacio físico.

## 21. H18: Green discreto, áreas exactas e invariancia de clase (2026-12-04)

H17 cerró el pairing, pero dejó tres límites: el área física no estaba certificada, la obstrucción
comparaba listas en vez de clases y el paquete B2B no miraba el área. H18 los ataca en paralelo:
forma de área en `ℤ[√3]`, invariancia de clase en Lean y `--area-green`.

### 21.1 `H18_1`: Green discreto y área exacta

El punto físico es `a + c·ζ₆` (`ζ₆ = ζ₁₂²`). En la rejilla `(X, Y) = (2a + c, c)` se define
`S(f) = Σ_i (X_i·Y_{i+1} − X_{i+1}·Y_i)`, el área doblada con signo. La identidad física es
`2A = (√3/4)·S`, de modo que el área doblada se representa por `(0, S/4)` en `ℤ[√3]`.
`homologia_z12.py` añade `prod_cruzado`, `area_forma`, `doble_area`, `area_cadena`,
`cota_cavidad` y `area_green`; `--self-test` verifica la identidad de Green y la cota de cavidad.

Resultados (todos `int`):

| layout | `S_suma` | `S_borde` | green | `S_ext` | `S_int` | `2A_borde` | `2A_cavidad` |
|---|---|---|---|---|---|---|---|
| H14 anillo | −4928 | −4928 | sí | −4960 | +32 | `(0,−1232)` | `(0,8)` |
| corona H16 | −6464 | −6464 | sí | −6496 | +32 | `(0,−1616)` | `(0,8)` |
| H15 disco | −4928 | −4928 | sí | — | — | `(0,−1232)` | — |
| H14\{57} | −4864 | −4864 | sí | — | — | `(0,−1216)` | — |

Comprobación de cierre: `77·16√3 = 1232√3`, `101·16√3 = 1616√3` y `76·16√3 = 1216√3`; la ficha mide
`2A = 16√3` y la cavidad `2A = 8√3 < 16√3`.

### 21.2 `H18_2`: invariancia de clase en Lean

`InvarianciaH18.lean` (295 líneas, generado) prueba `invariancia`, `obstruccion_clase`,
`relleno_de_borde`, `Corona.no_relleno`, `H15.relleno` y `H14Sin57.relleno`. La novedad es
`EsBorde` (existe 2-cadena con los mismos coeficientes) en vez de igualdad de listas, y la
invariancia `⟨α, z + ∂₂w⟩ = ⟨α, z⟩` cuando `δ¹α = 0`.

La reducibilidad se consigue con `sumaAux` (fusión con combustible) y `borde` casando solo `filas`
con un `match` anidado: así `simp only [borde, suma, escala]; decide` cierra los certificados
concretos sin `WellFounded.fix` ni `native_decide`. Axiomas `[propext, Quot.sound]`; 0 `sorry`,
0 `admit`, 0 `axiom` propio. Compila en **23 s** (48 jobs, 0 warnings).

### 21.3 `H18_3`: `--area-green` en el paquete B2B

`verificar_geometria_b2b.py --layout L --area-green` añade el bloque `area_green` (`S_caras`,
`S_suma_caras`, `S_borde`, `green`, `doble_caras`, `doble_borde`, `anillo`; y en un anillo `S_ext`,
`S_int`, `doble_ext`, `doble_int`, `cota_cavidad`). Garantías:

1. sin el flag, `cmp` idéntico a `40b4835` en los 4 layouts × los modos default/`--topologia`/
   `--homologia`/`--ciclos-homologia` (16 combinaciones);
2. el bloque sellado se recalcula y se exige igual clave por clave;
3. mutar `S_borde` y resellar da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --area-green
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --area-green
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_LIMPIO_Z12.json --area-green
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`homologia_z12.py --self-test` RC 0; kernel **17 grupos / 1 694 043 casos** RC 0; índice con
**23 módulos / 107 teoremas** (22 importados por la raíz); `estado.py` resella **58 artefactos**.

**Lo que no se afirma.** `2A = (√3/4)·S` es exacta para la incrustación afín, no demuestra que el
layout enumere el mosaico ni que el área física sea la del material. El certificado Lean son testigos
concretos de tres layouts; la tabla↔dibujo la validan los scripts de Python. Green es del complejo
subdividido proyectado.

## 22. H19: simetría `D₁₂`, cuantización modular y obstrucción aritmética (2026-12-04)

H18 midió el área. H19 explota una consecuencia aritmética: si cada ficha mide `S = ±64`, cualquier
unión de `F` fichas mide `64·F`, y una cavidad de `S_int = +32` (media ficha) no admite relleno
entero. Es una obstrucción **independiente** de la homología de H17/H18.

### 22.1 `H19_1`: `D₁₂` exacto sobre `ℤ[ζ₁₂]`

Sobre `ℤ[ζ₁₂] ≅ ℤ[x]/(x⁴−x²+1)` con base `(1, ζ, ζ², ζ³)`, `MAT_R` multiplica por `ζ` y `MAT_S` es
la conjugación `ζ ↦ ζ⁻¹`. `elementos_d12()` cierra el grupo: orden **24**, `R¹² = 1`, `S² = 1`,
`S R S = R⁻¹`, `det₄ = +1` en las 24 matrices. La carta física `2×2` sobre `L = ℤ + ℤζ₆` reparte
**12** matrices que fijan `L` y **12** que llevan `L` a `ζL`; los determinantes de carta son `±1`, con
`giro2 = ((0,−1),(1,1))` (`+1`) y `reflejo2 = ((1,1),(0,−1))` (`−1`). `area_simetria()` verifica
`S(g·P) = det(g)·S(P)` para las 24 matrices y todas las caras, y que toda ficha mide `|S| = 64`.

| layout | `F` | comprobaciones | `S_borde` | `S_borde mod 64` | `S_int` | `S_int mod 64` |
|---|---|---|---|---|---|---|
| H14 anillo | 77 | 1848 | −4928 | 0 | +32 | 32 |
| corona H16 | 101 | 2424 | −6464 | 0 | +32 | 32 |
| H15 disco | 77 | 1848 | −4928 | 0 | — | — |
| H14\{57} | 76 | 1824 | −4864 | 0 | — | — |

### 22.2 `H19_2`: cuantización y obstrucción en Lean

`SimetriaAreaH19.lean` (194 líneas, generado) define `AreaCuantizada S := 64 ∣ S` y prueba
`area_cuantizada_cavidad`: de `S_borde = S_ext + σ·S_int` con `S_borde, S_ext` múltiplos de 64 y
`σ = ±1` se sigue `64 ∣ S_int`. Como `¬ 64 ∣ 32`, las cavidades de H14 y de la corona (`±32`) no
admiten relleno entero (`no_relleno_cavidad_h14`, `no_relleno_cavidad_corona`). Los certificados
concretos `cuantizada_h14`, `cuantizada_corona` y `cuantizada_limpio` fijan `−4928`, `−6464`,
`−4864` como múltiplos de 64. `det_giro2` y `det_reflejo2` cierran los determinantes de la carta
física. Axiomas `[propext]`; `det_giro2`/`det_reflejo2` sin axiomas; 0 `sorry`, 0 `admit`, 0 `axiom`
propio, 0 `native_decide`. Compila en **50 jobs / 0 warnings**.

### 22.3 `H19_3`: `--simetria-modular` en el paquete B2B

`verificar_geometria_b2b.py --layout L --simetria-modular` añade el bloque `simetria_modular`
(orden, clausura, relaciones, reparto 12/12, `det_cartas`, `giro2`, `reflejo2`, `caras`,
`comprobaciones`, `S_caras_abs`, `S_borde`, `S_borde_mod64`, `cuantizada_borde`, `S_int`,
`S_int_mod64`). Garantías:

1. sin el flag, `cmp` idéntico a `6ec0977` en los 4 layouts × las 16 combinaciones de
   `--topologia`/`--homologia`/`--ciclos-homologia`/`--area-green` (64 ejecuciones);
2. el bloque sellado se recalcula y se exige igual clave por clave;
3. mutar un byte y resellar da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --simetria-modular
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --simetria-modular
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_LIMPIO_Z12.json --simetria-modular
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`homologia_z12.py --self-test` RC 0; kernel **17 grupos / 1 694 043 casos** RC 0; índice con
**24 módulos / 115 teoremas** (23 importados por la raíz); `estado.py` resella **59 artefactos**.

**Lo que no se afirma.** `D₁₂` es un subgrupo de `GL₄(ℤ)`, no el grupo de Galois de `ℤ[ζ₁₂]`
(orden 4); se certifica la acción elegida y su carta física, no todo automorfismo. El Lean cubre
cuantización, cavidades concretas y los dos determinantes de la carta; la enumeración de las 24
matrices y la equivariancia cara a cara las certifica Python. Nada de esto decide fabricabilidad.

## 23. H20: `Gal(ℚ(ζ₁₂)/ℚ)`, la normalización de `D₁₂` y la isometría exacta (2026-12-04)

H19 dejó escrito que `D₁₂` (orden 24) **no** es el grupo de Galois de `ℤ[ζ₁₂]` (orden 4). H20
cierra esa frontera: identifica el grupo natural, mide su intersección con `D₁₂`, calcula el orden
del grupo generado y certifica que los cuatro automorfismos son isometrías exactas. Dos números
mandan: la intersección es de orden **2** y el grupo generado tiene orden **48**, no 96.

### 23.1 `H20_1`: Galois exacto y normalización sobre `ℤ[ζ₁₂]`

Con `σ_k(ζ) = ζ^k`, `k ∈ {1, 5, 7, 11}`, cada `σ_k` es una matriz entera `4×4` en la base
`(1, ζ, ζ², ζ³)`. `galois_isometria()` comprueba con `int`, sin red ni reloj: clausura, conmutatividad
y orden 2 de los cuatro elementos (`≅ C₂ × C₂`); `det₄ = +1` en los cuatro; `Gal ∩ D₁₂ =
{σ₁, σ₁₁}`; `|⟨D₁₂, Gal⟩| = 24·4/2 = 48`; `σ₅ D σ₅ ∈ D₁₂` para los 24 `D`; `σ₅ R σ₅ = R⁵` y
`σ₅ S σ₅ = S`; cartas físicas `2×2` sobre `L = ℤ + ℤζ₆` con determinantes `(+1, −1, +1, −1)`.

Aquí está la corrección de una sugerencia externa que daba 96: `σ₅` y `σ₇` actúan sobre las raíces
como `ζʲ ↦ ζ⁵ʲ` y `ζʲ ↦ ζ⁷ʲ`, exponentes no afines (`±j + b`), así que no son simetrías del
dodecágono y quedan fuera de `D₁₂`; aun así lo normalizan y el producto es `D₁₂ ⋊ C₂` de orden 48,
donde el factor que falta es exactamente `|Gal ∩ D₁₂| = 2`. Las cartas son `σ₁ ↦ I₂`, `σ₅ ↦ reflejo2`, `σ₇ ↦ I₂`,
`σ₁₁ ↦ reflejo2`, coherentes con `σ₇ = σ₅σ₁₁` y `reflejo2·reflejo2 = I₂`.

La isometría es exacta en `ℤ[√3]`: para `z ∈ ℤ[ζ₁₂]`, `z·conj(z)` tiene la forma `(u, 2v, 0, −v)`,
es decir, vive en el subanillo real `ℤ[√3]`, y cada `σ_k` conserva `N(z) = u + v√3`. Por layout se
recalculan los vértices (norma física `a² + ac + c²` de `a + cζ₆`), las aristas (norma del vector
diferencia) y las áreas dobladas (`S(σ_k·P) = det(σ_k)·S(P)`):

| layout | `F` | vértices | aristas | caras | comprobaciones |
|---|---|---|---|---|---|
| H14 anillo | 77 | 4004 | 4004 | 308 | 8316 |
| H15 disco | 77 | 4004 | 4004 | 308 | 8316 |
| H14\{57} | 76 | 3952 | 3952 | 304 | 8208 |
| corona H16 | 101 | 5252 | 5252 | 404 | 10908 |

### 23.2 `H20_2`: anillo, grupo, cartas e isometría en Lean

`GaloisIsometriaH20.lean` (257 líneas, escrito a mano, sin `ring` ni Mathlib) prueba
`z3norma_mul` (`N(xy) = N(x)N(y)` en `ℤ[√3]`), `normaL_giro`/`normaL_reflejo`/`normaL_ident`,
la estructura de `Gal` (`galMul_conmutativa`, `galMul_asociativa`, `galMul_id_izq/der`,
`galMul_orden_dos`, `gal_solo_cuatro`), `carta_hom`, `det_cartas`, `carta_isometria`, la
equivariancia del producto cruzado (`cruz_carta`) y las matrices `4×4`: `m4_R12`, `m4_S2`,
`m4_SRS`, `sigma4_hom`, `sigma4_orden_dos`, `normaliza_R`, `normaliza_S`, `sig5_fuera_d12`. Cierra
con los totales de §6 (`h14_total`, `h15_total`, `limpio_total`, `corona_total`).

Axiomas: `[propext]` en los teoremas de matrices; `[propext, Quot.sound]` en `z3norma_mul`,
`carta_isometria` y `cruz_carta`; `galMul_conmutativa` y los totales sin axiomas. 0 `sorry`,
0 `admit`, 0 `axiom` propio, 0 `native_decide`; `lake build` 0 warnings.

### 23.3 `H20_3`: `--galois-isometria` en el paquete B2B

`verificar_geometria_b2b.py --layout L --galois-isometria` añade el bloque `galois_isometria`
(elementos, orden, clausura, conmutatividad, orden 2, `det₄`, intersección, `d12_orden`,
`extension_orden`, `normaliza_d12`, `s5_R5`, `s5_S`, `det_cartas`, conteos y las tres banderas
`norma_zeta12_Zsqrt3`/`isometria_exacta`/`area_equivariante`). Garantías:

1. sin el flag, `cmp` idéntico a `7f72b6b` en los 4 layouts × las 32 combinaciones de
   `--topologia`/`--homologia`/`--ciclos-homologia`/`--area-green`/`--simetria-modular`
   (128 ejecuciones);
2. el bloque sellado se recalcula y se exige igual clave por clave;
3. mutar un byte y resellar da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --galois-isometria
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --galois-isometria
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_LIMPIO_Z12.json --galois-isometria
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **25 módulos / 122 teoremas** (24 importados por la
raíz); `estado.py --verificar` RC 0 con **60 artefactos**; kernel **17 grupos / 1 694 043 casos**;
`homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** No se formaliza la teoría de Galois: se certifican cuatro matrices
concretas y sus relaciones. El 48 es el orden de `⟨D₁₂, Gal⟩`, no el de `D₁₂` (24) ni el de `Gal`
(4); la diferencia con 96 es la intersección de orden 2. Las normas viven en `ℤ[√3]` y la longitud
física `a² + ac + c²` es su especialización `b = 0`. Python enumera `D₁₂`, `Gal` y los 35 748
chequeos de los cuatro layouts; Lean certifica el anillo, las cuatro cartas, los generadores y la
isometría simbólica. Nada de esto decide fabricabilidad.

## 24. H21: forma de Eisenstein, estabilizador de `L` e índice de giro exacto (2026-12-04)

H20 dejó `G₄₈ = ⟨D₁₂, Gal⟩` (orden 48) actuando sobre `ℤ[ζ₁₂]`. H21 baja al retículo físico
`L = ℤ + ℤζ₆` y responde tres preguntas concretas: qué subgrupo lo fija, qué forma cuadrática
conserva y cómo se lee el índice de giro de una frontera sin `float`. Los números centrales son
`|H_L| = 24`, índice **2** en `G₄₈`, y giro en `{±1}` sin paso antipodal.

### 24.1 `H21_1`: estabilizador, forma y giro en `homologia_z12.py`

Cada elemento de `G₄₈` es `g = m_b ∘ σ_u`, `u ∈ {1,5,7,11}`, `b ∈ ℤ/12`, con carta `M = R^b·σ_u`.
Sobre las direcciones físicas `k ∈ ℤ/12` actúa como `k ↦ s_u·k + b`, donde `s_u = +1` en
`u ∈ {1,7}` y `−1` en `u ∈ {5,11}`. `giro_estabilidad()` calcula con `int`:

| hecho | resultado |
|---|---|
| `G₄₈` | orden **48**, cerrado (2304 productos) |
| estabilizador `H_L` de `L` | **24** (los `b` pares) |
| índice `[G₄₈ : H_L]` | **2** |
| núcleo de `H_L → GL₂(ℤ)` | `{1, σ₇}`, orden **2** |
| imagen en `GL₂(ℤ)` | orden **12** |
| `det` de las 24 cartas | `+1` en **12**, `−1` en **12** |
| forma de Eisenstein | `Q(a,c) = a² + ac + c²` invariante en las **24** cartas |
| pasos de dirección | `{−3,−2,0,1,2,3,5}`, ningún `±6` |

`Q` es definida positiva por `4Q = (2a+c)² + 3c²`. La dirección de una arista se decodifica desde el
punto físico `a + cζ₆` (no desde la rejilla afín `(2a+c,c)`) probando que `w·ζ^{−k}` es real
positivo en `ℤ[√3]`, forma `(u, 2v, 0, −v)` con valor `u + v√3`.

El índice de giro usa exponentes exactos: `θ_e ∈ ℤ/12`, `Δθ_i ∈ [−5,5]`, `Rot(C) = (1/12)ΣΔθ_i`.
Anillos y discos se separan:

| layout | ciclos (aristas) | `Rot` | índice total | comprobaciones |
|---|---|---|---|---|
| H14 anillo | 157, 10 | `(−1,+1)` | 0 | 96 |
| H15 disco | 174 | `(−1)` | −1 | 48 |
| H14\{57} disco | 163 | `(−1)` | −1 | 48 |
| corona H16 anillo | 421, 10 | `(−1,+1)` | 0 | 96 |
| **total** | **935** | — | — | **288** |

Además, para los 48 elementos se verifica `Rot(g·C) = s_u·Rot(C)`.

### 24.2 `H21_2`: forma e índice en Lean

`GiroEstabilidadH21.lean` (200 líneas, generado, sin `ring` ni Mathlib) prueba `Q_cuatro`,
`Q_nonneg`, `Q_eq_zero` (definida), la lectura `Rot`/`Anillo`/`Indice`, `anillo_no_disco`,
`obstruccion_doble`, `indice_rot`, `indice_anillo`, `paso_no_antipodal`, la tabla de signos
`signo_*`, la acción `dir_identidad`/`dir_reflejo` y los totales de los cuatro layouts. Axiomas:
`[propext, Quot.sound]` en las pruebas de `Q` y en `anillo_no_disco`/`h14_obstruccion_doble`;
`indice_rot`, `h14_anillo` y `h15_disco` sin axiomas. 0 `sorry`, 0 `admit`, 0 `axiom` propio,
0 `native_decide`; `lake build` 0 warnings.

### 24.3 `H21_3`: `--giro-eisenstein` en el paquete B2B

`verificar_geometria_b2b.py --layout L --giro-eisenstein` añade el bloque `giro_eisenstein` con el
estabilizador, la forma, los ciclos, los `rots`, el total, la bandera `anillo`, `antipodal` y la
equivariancia. Garantías:

1. sin el flag, `cmp` idéntico a `d4dd25d` en los 4 layouts × las **64** combinaciones de los seis
   flags anteriores (**256** ejecuciones) más los **6 recibos** base;
2. el bloque sellado se recalcula y se exige igual clave por clave;
3. mutar un byte y resellar da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --giro-eisenstein
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --giro-eisenstein
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_LIMPIO_Z12.json --giro-eisenstein
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **26 módulos / 130 teoremas**; `estado.py --verificar`
RC 0; kernel **17 grupos / 1 694 043 casos**; `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** `Q` se certifica invariante en las **24 cartas de `H_L`**; fuera de `H_L` la
carta a `GL₂(ℤ)` no está definida porque esas `g` llevan `L` a `ζL`. El giro se mide con direcciones
exactas de raíz 12-ésima, no con `_winding`. Python enumera `G₄₈`, `H_L` y los 288 chequeos; Lean
certifica la identidad de `Q`, la lectura `±1` y la separación anillo/disco. Nada de esto decide
fabricabilidad.

## 25. H22: Gauss–Bonnet discreto, `D6` y las seis unidades de Eisenstein (2026-12-05)

H21 dejó el giro de frontera en `{±1}`. H22 lo eleva a **ley**: `∑_{C∈∂K} Rot(C) = −χ(K)` sobre el
complejo subdividido, y clasifica el grupo puntual `D6 ≤ GL₂(ℤ)` que la realiza, con la forma de
Eisenstein `Q(a,c) = a² + ac + c²`.

### 25.1 `H22_1`: Gauss–Bonnet, `D6` y unidades en `homologia_z12.py`

`gauss_bonnet_d6()` reutiliza el complejo de H15 y los ciclos de H21. Resultados con `int`:

| layout | `V` | `E` | `F` | `χ` | ciclos (aristas) | `Rot` | `∑Rot` | frontera |
|---|---|---|---|---|---|---|---|---|
| H14 anillo | 526 | 603 | 77 | 0 | 157, 10 | `(−1,+1)` | 0 | 167 |
| H15 disco | 530 | 606 | 77 | 1 | 174 | `(−1)` | −1 | 174 |
| H14\{57} disco | 519 | 594 | 76 | 1 | 163 | `(−1)` | −1 | 163 |
| corona H16 anillo | 790 | 891 | 101 | 0 | 421, 10 | `(−1,+1)` | 0 | 431 |
| **total** | — | — | — | — | — | — | — | **935** |

En los cuatro casos `∑Rot = −χ` y `12·∑Rot = −12·χ`. Las cuatro fronteras realizan las **12**
direcciones de `ℤ/12`.

**Grupo `D6`.** Las 12 matrices de `⟨giro 60°, reflexión⟩` cierran, cumplen `giro⁶ = 1`,
`reflejo² = 1`, `reflejo·giro·reflejo = giro⁵`, conservan `Q` y reparten `det` en **6 positivos /
6 negativos**. Sobre exponentes actúan como `k ↦ s·k + b`, `b` **par**: las 12 direcciones forman
**dos órbitas de 6** (pares e impares), ambas realizadas en los cuatro layouts. Solo `G₄₈`
(`b` impar incluido) da **una órbita de 12**.

**Unidades.** `4Q = (2a+c)² + 3c²` es definida positiva. `Q = 1` tiene exactamente
`{(1,0),(0,1),(−1,1),(−1,0),(0,−1),(1,−1)}`, y `D6` es **transitivo** sobre ellas (una órbita de 6).

### 25.2 `H22_2`: certificado en Lean

`GaussBonnetD6H22.lean` (210 líneas, generado, sin Mathlib) prueba:

- Gauss–Bonnet: `Chi`, `gauss_bonnet_disco`, `gauss_bonnet_anillo`, `h14_*`, `h15_*`, `limpio_*`,
  `corona_*`, `frontera_total`, `direcciones_realizadas`;
- grupo `D6`: `pot2`, `matricesD6`, `d6_tamano`, `d6_giro_seis`, `d6_reflejo_dos`, `d6_relacion`,
  `d6_cerrado`, `d6_det_positivo`, `d6_det_negativo`;
- unidades: `sq_eq_of_nat`, `sq_le_uno`, `unidades_seis`, `unidades_tamano`, `unidades_satisfacen`,
  `d6_conserva_unidades`, `unidades_orbita`, `unidades_orbita_tamano`;
- órbitas: `pares`, `todas`, `dirD6`, `dirG48`, `orbita`, `orbita_par`, `orbita_impar`,
  `orbitas_d6_dos`, `orbita_g48`.

Axiomas: `[propext, Quot.sound]` en `gauss_bonnet_disco`; sin axiomas en `h14_bonnet`,
`d6_giro_seis` y `d6_relacion`; `[propext, Classical.choice, Quot.sound]` en `d6_det_positivo`,
`unidades_seis`, `unidades_orbita` y `orbitas_d6_dos`. 0 `sorry`, 0 `admit`, 0 `axiom` propio,
0 `native_decide`; `lake build` 0 warnings.

### 25.3 `H22_3`: `--gauss-bonnet-d6` en el paquete B2B

`verificar_geometria_b2b.py --layout L --gauss-bonnet-d6` añade el bloque `gauss_bonnet_d6` con los
conteos, los ciclos, los `rots`, el balance, las órbitas `D6`/`G₄₈`, el grupo y las unidades.
Garantías:

1. sin el flag, `cmp` idéntico a `0ea6b97` en los 4 layouts × las **128** combinaciones de los siete
   flags anteriores (**512** ejecuciones) más los **6 recibos** base: **518/518**;
2. el bloque sellado se recalcula y se exige igual clave por clave;
3. mutar un byte y resellar da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --gauss-bonnet-d6
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --gauss-bonnet-d6
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **27 módulos / 138 teoremas**; `estado.py --verificar`
RC 0 con **62 artefactos**; kernel RC 0; `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** La igualdad **`D6` = imagen de `H_L`** se certifica en Python, no en Lean.
Gauss–Bonnet se comprueba sobre el complejo subdividido concreto, no para un complejo arbitrario. La
frase «una sola órbita de 935 direcciones» es **falsa para `D6`**: hay dos órbitas de 6; solo `G₄₈`
da una de 12. Nada de esto decide fabricabilidad.

## 26. H23: sistema de raíces `A2`, grupo de Weyl y retículo de pesos (2026-12-05)

H22 dejó dos órbitas de direcciones bajo `D6` (pares e impares) sin identificar qué las realiza.
H23 las nombra: **raíces de `A2`** y **pesos minimales** de `P = Q^*`.

### 26.1 `H23_1`: raíces, Weyl y pesos en `homologia_z12.py`

`sistema_raices_a2()` reutiliza `_cargar` y trabaja con `int`:

| objeto | valor certificado |
|---|---|
| raíces | `6`, norma `2`, productos en `{−2,−1,1,2}` |
| Cartan | `[[2,−1],[−1,2]]`, `det = 3` |
| reflexiones | `3` matrices distintas, involuciones `M² = 1`, `det = −1`, permutan las raíces |
| productos | `24` pares con orden `3` (`|⟨α,β⟩| = 1`), `12` pares con `s_α s_β = 1` (`|⟨α,β⟩| = 2`) |
| Weyl | `S₃` de orden `6`, `3+3` determinantes, una órbita de `6`, `6` permutaciones sobre las `3` rectas |
| `D6` | `W ∪ (−W)`, orden `12`, igual a `matricesD6`, transitivo sobre las raíces |
| pesos | `P` contiene a `Q = ℤ²` con índice `3`; seis minimales (`Q = 3`), colores `1,1,1,2,2,2` |

Los seis pesos son `(1,1), (−1,2), (2,−1), (−1,−1), (1,−2), (−2,1)`; las raíces apuntan a los
exponentes pares `{0,2,4,6,8,10}` y los pesos a los impares `{1,3,5,7,9,11}`. Ésa es la
explicación de las dos órbitas de H22.

**Frontera.** Cada arista de frontera usa una dirección de raíz o de peso:

| layout | `V` | frontera | raíz | peso |
|---|---|---|---|---|
| H14 anillo | 526 | 167 | 95 | 72 |
| H15 disco | 530 | 174 | 98 | 76 |
| H14\{57} disco | 519 | 163 | 93 | 70 |
| corona H16 anillo | 790 | 431 | 263 | 168 |
| **total** | **2365** | **935** | **549** | **386** |

Todos los vértices están en `Q = L = ℤ²`.

### 26.2 `H23_2`: certificado en Lean

`SistemaRaicesA2H23.lean` (240 líneas, generado, sin Mathlib) prueba:

- forma y raíces: `gforma`, `raices`, `raices_tamano`, `raices_norma`, `productos_internos`,
  `cartan_diagonal`, `cartan_cruzada`, `cartan_det`;
- reflexiones: `reflex`, `matrizReflex`, `matricesReflex`, `reflexiones_tres`,
  `reflexiones_distintas`, `reflexiones_involucion`, `reflexiones_permutan`, `reflexion_alfa`,
  `reflexion_signo`;
- productos: `productos_orden3`, `productos_identidad`, `pares_orden3`, `pares_identidad`;
- Weyl: `weyl`, `weyl_orden_seis`, `weyl_distintos`, `weyl_contiene_generadores`, `weyl_cerrado`,
  `weyl_determinantes`, `linea`, `lineas`, `weyl_permuta_rectas`, `weyl_seis_permutaciones`,
  `weyl_orbita_raices`, `weyl_transitiva`;
- `D6`: `negM`, `d6`, `d6_doce`, `weyl_sin_negativos`, `d6_coincide_con_matricesD6`,
  `d6_simetria_raices`, `d6_transitiva_raices`;
- pesos: `pesos`, `pesos_tamano`, `pesos_norma`, `pesos_en_P`, `pesos_colores`;
- direcciones: `dirsRaices`, `dirsPesos`, `dirs_raices_pares`, `dirs_pesos_impares`,
  `dirs_raices_orbita`, `dirs_pesos_orbita`, `dirs_particion`;
- censo: `h14_reparto`, `h15_reparto`, `limpio_reparto`, `corona_reparto`, `frontera_total`,
  `raices_total`, `pesos_total`, `vertices_en_Q`.

Axiomas: `[propext, Classical.choice, Quot.sound]` en los ocho teoremas con `#print axioms`;
`cartan_det` no depende de ningún axioma. 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`; `lake build` 0 warnings.

### 26.3 `H23_3`: `--raices-a2` en el paquete B2B

`verificar_geometria_b2b.py --layout L --raices-a2` añade el bloque `raices_a2` con raíces,
norma, Cartan, reflexiones, productos, Weyl, `D6`, pesos, colores, direcciones y el reparto
`aristas_raices`/`aristas_pesos`. Garantías:

1. sin el flag, `cmp` idéntico a `7beb254` en los 4 layouts × las **256** combinaciones de los
   ocho flags anteriores (**1024** ejecuciones) más los **6 recibos** base: **1030/1030**;
2. el bloque sellado se recalcula y se exige igual clave por clave;
3. mutar un byte y resellar da **RC 1**.

```bash
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_H14_77_Z12.json --raices-a2
python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT_CORONA_Z12.json --raices-a2
```

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **28 módulos / 147 teoremas**; `estado.py --verificar`
RC 0 con **63 artefactos**; kernel RC 0; `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** Lean certifica norma y colores de los seis pesos (`pesos_norma`,
`pesos_colores`), pero la **completitud** de la lista (`Q = 3` no tiene más soluciones) se verifica
en Python. Las 12 direcciones **no** son una sola órbita de `D6`: son dos de `6`; H23 sólo les da
nombre. La igualdad `D6 = W ∪ (−W)` con las doce matrices de H22 sí se prueba en Lean. Nada de esto
decide fabricabilidad.

## 27. H24: completitud de `Q = 3`, fusión exacta y color `ℤ/3` (2026-12-05)

H23 probó que los seis pesos tenían norma `3`, pero dejó la **completitud** en Python. H24 la
demuestra en Lean y añade la fusión de los tripletes de color y la conservación del color en los
bordes.

### 27.1 `H24_1`: completitud y fusión en `homologia_z12.py`

`fusion_pesos_a2()` trabaja sólo con `int`. La completitud usa la identidad
`(2a+c)² + 3c² = 4·Q(a,c)`: para `Q = 3` sale `|c| ≤ 2` y `|a| ≤ 2`, y la enumeración exacta de
`[−2,2]²` deja los seis pesos de H23. La fusión parte los pesos por `(a+c) mod 3`:

| producto | sumas | resultado |
|---|---|---|
| `A + A` | `9` | `6` pesos distintos de `B` (`Q = 3`) + `3` dobles `2A` (`Q = 12`) |
| `A + B` | `9` | `3` ceros + `6` raíces distintas, cada una multiplicada por `3` |

La regla de color es `2+2 ≡ 1`, `2+1 ≡ 0`, `1+1 ≡ 2`.

### 27.2 `H24_2`: color en los bordes

Con la convención de que un paso de raíz (exponente par) tiene color `0` y uno de peso tiene
`(Δa+Δc) mod 3`:

| layout | ciclos | frontera | raíces | color `1` | color `2` |
|---|---|---|---|---|---|
| H14 anillo | 2 | 167 | 95 | 36 | 36 |
| H15 disco | 1 | 174 | 98 | 38 | 38 |
| H14\{57} disco | 1 | 163 | 93 | 35 | 35 |
| corona H16 anillo | 2 | 431 | 263 | 84 | 84 |
| **total** | **6** | **935** | **549** | **193** | **193** |

Cada ciclo y cada una de las `331` caras tienen igual número de pasos de color `1` y `2`; el color
total es `0 mod 3`. La razón es general: un ciclo cerrado tiene `ΣΔa = ΣΔc = 0`, luego
`Σ(Δa+Δc) ≡ 0 (mod 3)`.

### 27.3 `H24_3`: certificado en Lean

`FusionPesosA2H24.lean` (235 líneas, generado, sin Mathlib):

- completitud: `cuad`, `cota_lado`, `cota`, `pesos_completos`;
- tripletes y fusión: `A`, `B`, `raices`, `color`, `sumas`, `AA`, `AB`, `AA_tamano`, `AA_q3`,
  `AA_q12`, `AA_solo`, `AA_q3_igual_B`, `AA_q12_igual_2A`, `AA_color`, `AB_tamano`, `AB_cero`,
  `AB_raices`, `AB_tercios`, `AB_color`, `AB_tres_raices`;
- regla `ℤ/3`: `regla_22`, `regla_21`, `regla_11`;
- conservación: `suma_mod`, `suma_coords`, `conservacion`;
- censo: `h14_censo`, `h15_censo`, `limpio_censo`, `corona_censo`, `total_raices`,
  `total_pesos`, `total_frontera`, `total_color`.

Los ocho teoremas con `#print axioms` usan sólo `[propext, Classical.choice, Quot.sound]`
(`conservacion` no usa `Classical.choice`); 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`; `lake build` 0 warnings.

### 27.4 `H24_4`: `--fusion-pesos-a2` en el paquete B2B

`--fusion-pesos-a2` añade el bloque con completitud, fusión, reglas de color, ciclos y censo.
Garantías: (1) sin el flag, salida byte a byte igual a `0d1d99f` en los 4 layouts × (8 flags
sueltos + 28 pares + combo de 8) y los 6 recibos; (2) el bloque sellado se recalcula clave por
clave; (3) mutar un byte da RC 1.

**Cierre.** `lake build` RC 0; `generar_topologia_z12.py --verificar` RC 0; `indice_progresivo.py
--verificar` RC 0 con **29 módulos / 155 teoremas**; `estado.py --verificar` RC 0 con **64
artefactos**; kernel RC 0; `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** Lean prueba la completitud y la conservación general; Python certifica el
censo concreto. `(a−c) mod 3 ≡ 0` sobre `P`, así que no puede ser el color de un peso: el color es
`(a+c) mod 3`. Cualquier funcional lineal conserva `0 mod 3` en un ciclo cerrado; la elección sólo
importa para partir los pesos en `3+3`. No se afirma balance por línea de dirección (falla en el
ciclo grande de H14). Nada de esto decide fabricabilidad.

## 28. H25: inmersión de Coxeter en `H₀` y cúbica de Weyl (2026-12-05)

H24 cerró la completitud de los pesos. H25 añade el objeto que faltaba para leer `A2` dentro del
retículo físico: una inmersión isométrica en el plano de traza cero y una cúbica que separa
espejos de cámaras.

### 28.1 `H25_1`: inmersión y cúbica en `homologia_z12.py`

`coxeter_invariantes_a2()` trabaja sólo con `int`, sin red ni reloj. Comprueba en `[−8,8]²`:

```
iota(a,c) = (a, c, −a−c),          |iota|² = 2·Q(a,c),
y(a,c)    = (2a+c, −a+c, −a−2c),   |y|²    = 6·Q(a,c),
I₃(a,c)   = (2a+c)(−a+c)(−a−2c) = y₁y₂y₃,
I₃² + 27·(a·c·(a+c))² = 4·Q³.
```

Las tres coordenadas de `y` son las formas de espejo `L₁, L₂, L₃`, con `L₁+L₂+L₃ = 0`. El
certificado devuelve `iota_norma = 2`, `weyl_norma = 6`, las listas de pesos, raíces y dobles con
su `I₃`, los seis ciclos y el censo por cara.

### 28.2 `H25_2`: espejos, cámaras y seudo-invariancia

| conjunto | `Q` | `I₃` |
|---|---|---|
| seis pesos (espejos) | `3` | `0` |
| seis raíces mínimas (cámaras) | `1` | `+2` en `(1,0), (−1,1), (0,−1)`; `−2` en `(0,1), (1,−1), (−1,0)` |
| seis raíces duplicadas | `4` | `±16` |

Bajo `W(A2) = S₃`, `I₃(w·v) = det(w)·I₃(v)`: las tres rotaciones lo conservan y las tres
reflexiones lo invierten. Lean prueba además `I₃(a,c) = 0 ⇔ 2a+c = 0 ∨ −a+c = 0 ∨ −a−2c = 0`.

Censo de la frontera (pasos clasificados por `Q` y por el signo de `I₃`):

| layout | ciclos | frontera | mín `+` | mín `−` | doble `+` | doble `−` | espejos | `Σ I₃` |
|---|---|---|---|---|---|---|---|---|
| H14 anillo | 2 | 167 | 42 | 32 | 8 | 13 | 72 | −60 |
| H15 disco | 1 | 174 | 44 | 32 | 8 | 14 | 76 | −72 |
| H14\{57} disco | 1 | 163 | 41 | 31 | 8 | 13 | 70 | −60 |
| corona H16 anillo | 2 | 431 | 138 | 80 | 8 | 37 | 168 | −348 |
| **total** | **6** | **935** | **265** | **175** | **32** | **77** | **386** | **−540** |

`265 + 175 = 440` mínimas, `32 + 77 = 109` duplicadas, `440 + 109 = 549 = 935 − 386` raíces;
`I₃ > 0` en `297` pasos, `I₃ < 0` en `252`, `I₃ = 0` en `386` espejos. Las `331` caras tienen
exactamente `6` pasos de espejo y se reparten en `150` equilibradas, `68` positivas y `113`
negativas.

### 28.3 `H25_3`: certificado en Lean

`CoxeterInvariantesA2H25.lean` (197 líneas, generado, sin Mathlib):

- inmersión: `I3`, `iota`, `ydual`, `coxeter_norma_exacta`, `weyl_norma_dual`, `i3_factores`,
  `discriminante`;
- espejos y cámaras: `mirrores`, `espejos_tres`, `espejos_exactos`, `espejos_lineas`,
  `espejos_cero`, `camaras_raices`, `camaras_positivas`, `camaras_negativas`, `dobles_raices`,
  `dobles_positivas`, `dobles_negativas`;
- Weyl: `reflexion_anti`, `weyl_s3_accion_coxeter`, `weyl_det_signo`;
- censo: `h14_*`, `h15_*`, `limpio_*`, `corona_*`, `total_*`.

Los nueve `#print axioms` usan sólo `[propext, Classical.choice, Quot.sound]`; `espejos_cero`
sólo `[propext]` y `total_frontera` ninguno. 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`; `lake build` 0 warnings.

### 28.4 `H25_4`: `--coxeter-invariantes-a2` en el paquete B2B

`--coxeter-invariantes-a2` añade el bloque `coxeter_invariantes_a2` (normas, listas, ciclos,
censo por layout y caras). Garantías: (1) sin el flag, salida byte a byte igual a `a7c432a` en los
4 layouts × (10 flags sueltos + 45 pares + combo de 10) y los 6 recibos base (`230/230`); (2) el
bloque sellado se recalcula clave por clave; (3) mutar un byte y re-sellar da RC 1.

**Cierre.** `lake build` RC 0; `generar_topologia_z12.py --verificar` RC 0; `indice_progresivo.py
--verificar` RC 0 con **30 módulos / 165 teoremas**; `estado.py --verificar` RC 0 con **65
artefactos**; `kernel_separacion_exacta.py --self-test` RC 0; `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** `I₃` es una cúbica relativa: depende de la carta y cambia de signo bajo
reflexiones; no es un invariante topológico global. Los totales `Σ I₃ = −540` y las `331` caras
con seis espejos son hechos de estos cuatro layouts, no leyes de todo complejo. Nada de esto
decide fabricabilidad.

## 29. H26: dualidad cúbica de Mordell–Eisenstein y color quiral por signo (2026-12-05)

### 29.1 `H26_1`: la cúbica dual `J₃`

H25 dejó el factor `a c (a+c)` dentro de la identidad discriminante. H26 lo nombra:

```
J₃(a,c) = a c (a+c) = -x₁ x₂ x₃,   (x₁,x₂,x₃) = iota(a,c) = (a, c, -a-c).
```

`J₃` es el producto de las tres formas de raíz `a`, `c`, `a+c`; `I₃ = y₁y₂y₃` es el producto de
las tres formas de espejo `ydual(a,c) = (2a+c, -a+c, -a-2c)`. Las dos cúbicas son duales y la
identidad de Mordell–Eisenstein las enlaza para todo `(a,c) ∈ ℤ²`:

```
I₃² + 27 J₃² = 4 Q³.
```

### 29.2 `H26_2`: ceros complementarios y color por signo

- `J₃ = 0` en los tres ejes de raíz `a=0`, `c=0`, `a+c=0` (seis raíces y sus dobles).
- `I₃ = 0` en las tres rectas de espejo `2a+c=0`, `-a+c=0`, `-a-2c=0` (seis pesos).
- En los pesos, `J₃ = +2` en color `2` (`(1,1),(1,-2),(-2,1)`) y `J₃ = -2` en color `1`
  (`(-1,2),(2,-1),(-1,-1)`), de modo que `color = 2 ⇔ J₃ = +2`.

El color `ℤ/3` de H24 se lee del **signo** de `J₃`, sin aritmética modular.

### 29.3 `H26_3`: caracteres de `S3` — dos correcciones al plan

Bajo las seis matrices de `W(A2) = S3`:

- `J₃(w·v) = J₃(v)`: `J₃` es **invariante**;
- `I₃(w·v) = det(w) I₃(v)`: `I₃` es el carácter **alternante**;
- `J₃(-a,-c) = -J₃(a,c)` bajo la inversión central.

El plan original decía que `J₃` era seudo-invariante y que los signos `±2` iban al revés. Ambas
cosas se comprobaron con enteros exactos y se corrigieron aquí.

### 29.4 `H26_4`: frontera y caras

Cada paso de raíz o doble aporta `J₃ = 0`; cada cara tiene `3` pesos de color `2` y `3` de color
`1`, luego `Σ J₃ = 0` en cada cara y en cada ciclo. Total: `193 + 193 = 386` pesos, `549` raíces,
`549 + 386 = 935`, `Σ J₃ = 0`; caras `331`, ciclos `6`. Es consecuencia de la conservación de color
de H24, no una quiralidad nueva.

### 29.5 `H26_5`: certificado Lean y paquete B2B

`MordellDualidadA2H26.lean` (131 líneas, generado, sin Mathlib):

- `j3_iota`, `mordell_eisenstein`;
- `j3_anula_raices`, `j3_anula_dobles`, `j3_pesos`, `j3_positivos`, `j3_negativos`,
  `j3_signo_color`, `dualidad_cubica`;
- `j3_invariante`, `i3_anti`, `j3_impar`;
- censo `h14_j3`, `h15_j3`, `limpio_j3`, `corona_j3`, `total_j3_*`, `total_caras_j3`,
  `total_ciclos`.

Los siete `#print axioms` usan sólo `[propext, Classical.choice, Quot.sound]`; `total_j3` ninguno.
0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`; `lake build` 0 warnings.

`--mordell-dualidad-a2` añade el bloque `mordell_dualidad_a2` (listas de pesos/raíces/dobles,
ciclos, censo y banderas). Garantías: (1) sin el flag, salida byte a byte igual a `6d7a8db` en los
4 layouts × (11 flags sueltos + 55 pares + combo de 11) y los 6 recibos base; (2) el bloque sellado
se recalcula clave por clave; (3) mutar un byte y re-sellar da RC 1.

**Cierre.** `lake build` RC 0; `generar_topologia_z12.py --verificar` RC 0; `indice_progresivo.py
--verificar` RC 0 con **31 módulos / 173 teoremas**; `estado.py --verificar` RC 0 con **66
artefactos**; `kernel_separacion_exacta.py --self-test` RC 0; `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** `J₃` es una cúbica relativa a la carta de Coxeter, no un invariante
topológico global. `Σ J₃ = 0` en toda frontera y `J₃ = 0` en toda cara son consecuencias de que
cada cara tenga pesos balanceados `3+3`; el censo es degenerado y no mide una quiralidad
macroscópica. Nada de esto decide fabricabilidad ni propiedades físicas del material.

## 30. H27: polinomio de Chevalley–Weyl y caracteres de Verlinde sobre `ℤ/3` (2026-12-05)

### 30.1 `H27_1`: el polinomio que contiene la carta entera

H26 dejó dos cúbicas duales, `I₃` y `J₃`. H27 las reúne en el polinomio de Chevalley–Weyl

```
P(t) = t³ − Q(a,c) t + J₃(a,c),   Q = a² + ac + c²,   J₃ = a c (a+c).
```

Para todo `(a,c) ∈ ℤ²`:

```
P(t) = (t − a)(t − c)(t + a + c),
4Q³ − 27J₃² = I₃².
```

Las tres raíces son las coordenadas de Coxeter `iota(a,c) = (a,c,-a-c)`. En las seis raíces
(`Q = 1`, `J₃ = 0`) el polinomio es `t³ − t = t(t−1)(t+1)`, con tres raíces simples; en los pesos
(`Q = 3`) tiene raíz doble: `t³−3t−2 = (t−2)(t+1)²` en color `1` (`J₃ = −2`) y
`t³−3t+2 = (t+2)(t−1)²` en color `2` (`J₃ = +2`). La raíz doble es el espejo donde vive el peso:
`I₃ = 0 ⇔ discriminante nulo ⇔ raíz doble`.

### 30.2 `H27_2`: Verlinde `ℤ/3` en `ℤ[ω]`

Con `ω = ζ₁₂⁴`, `ω² = −1 − ω`, y pares enteros `u + vω`:

```
S[j][k] = ω^{jk}  (j,k ∈ {0,1,2}),
S · conj(S) = 3 I₃,          conj(u+vω) = (u−v) − vω,
N_c[a][b] = 1 ⇔ a ≡ b + c (mod 3),
N_c N_d = N_{c+d},           N_c S = S · diag(ω^{−ck}).
```

Son las matrices de fusión de H24 y sus caracteres, comprobadas con `decide` sobre las 81 entradas
de cada identidad. No hay análisis, ni flotantes, ni `sorry`. La `S` es la de caracteres del grupo
cíclico `ℤ/3`, no una `S` modular de Chern–Simons con nivel.

### 30.3 `H27_3`: carácter de borde real y una corrección al plan

Con el color de H24 (`0` en raíces/dobles, `(p+q) mod 3` en pesos):

```
Φ = n₀ + n₁ω + n₂ω² = (n₀ − n₂) + (n₁ − n₂)ω.
```

En los cuatro layouts, cada ciclo y cada cara tienen `n₁ = n₂`, así que `Φ` es entero:

| layout | `n₀` | `n₁` | `n₂` | frontera | `Φ` | caras |
|---|---|---|---|---|---|---|
| H14 | 95 | 36 | 36 | 167 | 59 | 77 |
| H15 | 98 | 38 | 38 | 174 | 60 | 77 |
| H14\{57} | 93 | 35 | 35 | 163 | 58 | 76 |
| corona H16 | 263 | 84 | 84 | 431 | 179 | 101 |
| **total** | **549** | **193** | **193** | **935** | **356** | **331** |

Caras: `181` con `Φ = 4` y `150` con `Φ = 5`; seis ciclos, todos reales. La corrección al plan
es el término constante: se escribió `(n₀−n₁) + (n₁−n₂)ω`; lo correcto es `(n₀−n₂) + (n₁−n₂)ω`.
Como `n₁ = n₂` en todo borde cerrado de estos layouts, ambos valores coinciden y `Φ = n₀ − n₁`.

### 30.4 `H27_4`: certificado Lean y paquete B2B

`ChevalleyVerlindeA2H27.lean` (176 líneas, generado, sin Mathlib):

- `chevalley_factorizacion`, `chevalley_raices`, `chevalley_discriminante`;
- `chevalley_factor_raices`, `chevalley_factor_peso1`, `chevalley_factor_peso2`,
  `chevalley_pesos_dobles`, `chevalley_raices_simples`;
- `verlinde_ortogonalidad`, `verlinde_fusion`, `verlinde_diagonal`;
- `caracter_borde_real` y los censos `caracter_h14` … `total_caracter`, `total_caras_reales`.

Los `#print axioms` usan sólo `[propext, Classical.choice, Quot.sound]`; los `decide` de censos y
`total_caracter` no dependen de axioma alguno. 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`; `lake build` 0 warnings y el módulo compila en ~9 s (≤35 s).

`--chevalley-verlinde-a2` añade el bloque `chevalley_verlinde_a2` (banderas, ciclos, censo y
`caras_phi`). Garantías: (1) sin el flag, salida byte a byte igual a `6d7a8db` en los 4 layouts ×
(11 flags sueltos + 55 pares + combo de 11) y los 6 recibos base; (2) el bloque se recalcula con
`_chevalley_verlinde_a2_layout`, sin importar `homologia_z12`, y debe coincidir clave por clave;
(3) mutar un byte y re-sellar da RC 1.

**Cierre.** `lake build` RC 0; `generar_topologia_z12.py --verificar` RC 0; `indice_progresivo.py
--verificar` RC 0 con **32 módulos / 185 teoremas**; `estado.py --verificar` RC 0 con **67
artefactos**; `kernel_separacion_exacta.py --self-test` RC 0; `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** Lean certifica identidades algebraicas enteras y los totales de los cuatro
layouts. El carácter `Φ` es una lectura del borde, no una teoría de representaciones del material;
`S` es la matriz de caracteres de `ℤ/3`, no la `S` modular de una teoría con niveles. Que `n₁ = n₂`
sea exacto aquí no garantiza que lo sea en cualquier layout futuro: el certificado Python lo exige
y fallaría si dejara de cumplirse. Nada de esto decide fabricabilidad ni propiedades físicas.

---

## 31. H28: pesos dominantes de `A2`, Casimir `3C₂` y energía exacta del borde (2026-12-05)

### 31.1 `H28_1`: dualidad Cartan–Killing y Casimir

Con `C = [[2,−1],[−1,2]]` y `3C⁻¹ = [[2,1],[1,2]]`:

```
C · (3C⁻¹) = 3I,
3C₂(a,b) = a² + ab + b² + 3a + 3b,
2 · 3C₂ = 2(a²+ab+b²) + 2 · 3(a+b).
```

El primer sumando es la forma de Killing y el segundo el término `rho`. Se comprueba en toda la
caja `[−3,3]²` y en Lean para todo `(a,b) ∈ ℤ²` (`cartan_inversa_escalada`,
`casimir_weyl_identidad`).

### 31.2 `H28_2`: dimensión de Weyl y los 15 dominantes

`dim(a,b) = (a+1)(b+1)(a+b+2)/2` es entera porque el numerador es par (`weyl_par`,
`weyl_dim_entera`). Los 15 pesos dominantes de nivel `≤ 4` dan dimensiones

```
1, 3, 3, 6, 6, 8, 10, 10, 15, 15, 15, 15, 24, 24, 27,
```

`3C₂`

```
0, 4, 4, 10, 10, 9, 18, 18, 16, 16, 28, 28, 25, 25, 24
```

y trialidad `(a−b) mod 3`

```
0, 1, 2, 2, 1, 0, 0, 0, 1, 2, 1, 2, 2, 1, 0.
```

Son las dimensiones de las representaciones de `A2`; la trialidad coincide con el color de H24.

### 31.3 `H28_3`: denominador de Weyl

`Δ = ∏_{i<j}(x_i−x_j)` es la forma alternante y, en coordenadas de Coxeter,
`Δ(a,c,−a−c) = I₃(a,c)` (`denominador_weyl_a2`, `denominador_coxeter`).

### 31.4 `H28_4`: energía exacta del borde y dos correcciones al plan

Con `a` pasos `Q=1`, `b` pasos `Q=4` y `n₁ = n₂` pesos de cada color:

```
E_Q   = a + 4b + 3(n₁+n₂),
E_red = a + b + 6n₁,
E_Q − L = 3b + 4n₁,   E_Q − Φ = 3b + 7n₁,   E_Q − E_red = 3b.
```

| layout | `a` | `b` | `n₁=n₂` | `E_Q` | `E_red` | `L` | `Φ` |
|---|---|---|---|---|---|---|---|
| H14 | 74 | 21 | 36 | 374 | 311 | 167 | 59 |
| H15 | 76 | 22 | 38 | 392 | 326 | 174 | 60 |
| H14\{57} | 72 | 21 | 35 | 366 | 303 | 163 | 58 |
| corona H16 | 218 | 45 | 84 | 902 | 767 | 431 | 179 |
| **total** | **440** | **109** | **193** | **2034** | **1707** | **935** | **356** |

Corrección 1: la frontera sí tiene pasos dobles `Q=4` (109), así que `ΣQ = 2034`; los `1707` del
plan son la energía reducida y `2034 − 1707 = 327 = 3·109`. Corrección 2: las leyes
`E_Q−L = 4n₁` y `E_Q−Φ = 7n₁` sólo valen sin dobles o para `E_red`; las correctas llevan `3b`.

Las 331 caras se reparten en dos clases `(L,a,b,n₁,n₂,Φ,E_Q)`:
`(13,6,1,3,3,4,28)` con **181** caras y `(14,8,0,3,3,5,26)` con **150**.

### 31.5 `H28_5`: certificado Lean y paquete B2B

`WeylCasimirA2H28.lean` (214 líneas, generado, sin Mathlib) prueba `cartan_inversa_escalada`,
`casimir_forma_cartan`, `casimir_rho`, `casimir_weyl_identidad`, `weyl_dim_entera`,
`denominador_weyl_a2`, `denominador_coxeter`, `energia_paso_balanceada`, `energia_reducida`,
`cara_clase_uno`, `cara_clase_dos` y los censos `total_energia`, `total_reducida`, `total_dobles`,
`total_diferencia`, `total_caras`, `total_caras_uno`, `total_caras_dos`.

Los `#print axioms` usan sólo `[propext, Classical.choice, Quot.sound]`; los censos no dependen de
axioma alguno. 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`; `lake build` 0 warnings y
el módulo compila en ~8 s (≤35 s).

`--weyl-casimir-a2` añade el bloque `weyl_casimir_a2` (dominantes, tablas, censo, energía, ciclos y
`caras_clases`). Garantías: (1) sin el flag, salida byte a byte igual a `779afc1` en los 4 layouts ×
(13 flags sueltos + 78 pares + combo de 13) y los 6 recibos base; (2) el bloque se recalcula con
`_weyl_casimir_a2_layout`, sin importar `homologia_z12`, y debe coincidir clave por clave; (3)
mutar un byte y re-sellar da RC 1.

**Cierre.** `lake build` RC 0; `generar_topologia_z12.py --verificar` RC 0; `indice_progresivo.py
--verificar` RC 0 con **33 módulos / 199 teoremas**; `estado.py --verificar` RC 0 con **68
artefactos**; `kernel_separacion_exacta.py --self-test` RC 0; `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** Lean certifica identidades enteras y censos; `E_Q` es una lectura del
borde ponderada por la norma de Eisenstein, no energía física. Acoplar los 15 dominantes al censo
es una lectura algebraica, no una teoría de representaciones del material. Que `n₁=n₂` y que sólo
haya dos clases de cara son hechos de estos cuatro layouts: el certificado Python lo exige y
fallaría si un layout futuro los rompiera. Nada de esto decide fabricabilidad.

---

## 32. H29: leyes por tesela, doble conteo y partición de Kostant–Weyl (2026-12-05)

### 32.1 `H29_1`: ley universal por cara

Con `n₁ = n₂ = 3`, `a` pasos `Q=1` y `b` pasos `Q=4`:

```
L = a + b + 6,   Φ = a + b − 3,   E_Q = a + 4b + 18,
a + 2b = 8,   E_Q + 2L = 54,   E_Q + 2Φ = 36,   L + b = 14,   Φ + b = 5.
```

Las cinco se cumplen en `331/331` caras. Las dos clases de H28 —
`(13,6,1,3,3,4,28)` con `181` caras y `(14,8,0,3,3,5,26)` con `150` — cumplen ambas `a+2b=8`.
Con `n₁=n₂=3` las cuatro últimas se deducen de `a+2b=8`
(`3(a+2b)+30`, `3(a+2b)+12`, `(a+2b)+6`, `(a+2b)−3`) y `a` es par. Lean:
`tesela_conservacion_universal`, `tesela_energia_universal`, `tesela_paridad`.

### 32.2 `H29_2`: doble conteo

Cada arista interior toca dos caras y cada de frontera una:

```
Σ_caras Σ_{e∈C} w(e) = 2 · w(interior) + w(frontera).
```

| layout | caras | `a+2b` | `L` | `E_Q+2L` |
|---|---|---|---|---|
| H14 | 77 | `616 = 2·250+116` | `1039 = 2·436+167` | `4158 = 2·1725+708` |
| H15 | 77 | `616 = 2·248+120` | `1038 = 2·432+174` | `4158 = 2·1709+740` |
| H14\{57} | 76 | `608 = 2·247+114` | `1025 = 2·431+163` | `4104 = 2·1706+692` |
| corona H16 | 101 | `808 = 2·250+308` | `1351 = 2·460+431` | `5454 = 2·1845+1764` |
| **total** | **331** | **`2648 = 8·331`** | **4453** | **`17874 = 54·331`** |

### 32.3 `H29_3`: los ciclos no heredan las constantes

Los seis ciclos suman `L = 935` y `a+2b = 658`; sus larguras son `157, 10` (H14), `174` (H15),
`163` (H14\{57}) y `421, 10` (corona). En un ciclo `n₁=n₂` vale `34, 2, 38, 35, 84, 2`, no `3`, y
`a+2b = 110` en el ciclo de H14, no `8`. `54` y `36` son leyes de cara; en la frontera sólo se
conserva el balance `n₁=n₂` y la clausura.

### 32.4 `H29_4`: partición de Kostant

`K(p,q) = min(p,q)+1` para `pα₁+qα₂`, y `m_λ(μ) = Σ_w (−1)^w K(w(λ+ρ)−(μ+ρ))` sobre `S₃`. En el
adjunto: `m(0,0) = 2`, `Σ m = 8 = 6·1+2` (seis raíces una vez, el cero dos veces). La fórmula
`6·K(1,1)+2 = 14` contaba doble las raíces; la correcta es `6·1+K(1,1) = 8`.

### 32.5 `H29_5`: caracteres y corrección del centro

`diag(1,ω,ω²)` no es central en `SU(3)`; el centro es `ℤ/3 = {I,ωI,ω²I}`. El carácter de Weyl,

```
χ_λ(diag(1,ω,ω²)) = Σ_μ m_λ(μ) ω^{b(μ)},
```

vale `1` en `1,10,10̄`, `−1` en `8` y `0` en el resto. El central verdadero es
`χ_λ(ωI) = ω^{(a−b) mod 3} · dim`. La tabla completa está en Lean (`caracter_central_sl3`) y en el
bloque B2B. Corrección registrada: tratar `diag(1,ω,ω²)` como central era un error.

### 32.6 `H29_6`: certificado Lean y paquete B2B

`ConservacionTeselaWeylA2H29.lean` (230 líneas, generado, sin Mathlib) prueba la ley universal, la
energía, la paridad, las clases de cara, los totales, el doble conteo, Kostant y los caracteres. 0
`sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`, 0 warnings; los teoremas aritméticos no
dependen de axioma alguno y los estructurales usan sólo `[propext, Quot.sound]`.

`--conservacion-tesela-weyl-a2` añade el bloque homónimo. Garantías: (1) sin el flag, salida byte a
byte igual a `8e467fa` en 4 layouts × (13 flags + 78 pares + combo) y 6 recibos (`bad=0`, 374
corridas); (2) el bloque se recalcula con `_conservacion_tesela_weyl_a2_layout`, sin importar
`homologia_z12`, y coincide clave por clave; (3) mutar un byte y re-sellar da RC 1.

**Cierre.** `lake build` RC 0; `generar_topologia_z12.py --verificar` RC 0; `indice_progresivo.py
--verificar` RC 0 con **34 módulos / 219 teoremas**; `estado.py --verificar` RC 0 con **69
artefactos**; `kernel_separacion_exacta.py --self-test` RC 0; `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** `a+2b=8` y las dos clases son hechos de estos cuatro layouts; el
certificado Python los exige y fallaría si un layout futuro los rompiera. El doble conteo sí es
general. Kostant y los caracteres son álgebra de `𝔰𝔩₃`, no una teoría de representaciones del
material. `χ(diag(1,ω,ω²))` no es central; el carácter central es `χ(ωI)`. Nada decide
fabricabilidad.

## 33. H30: índice de Dynkin entero y Euler celular (2026-12-05)

H30 une el álgebra de Lie de `A2` con la topología celular de los cuatro parches mediante dos
invariantes enteros. No introduce geometría nueva: normaliza, certifica y corrige dos datos.

### 33.1 `H30_1`: fórmula extraña de Freudenthal–de Vries

Con `ρ = (1,1)`, `(ρ,ρ) = 2`, `h∨ = 3`, `dim(8) = 8` y `3C₂ = a²+ab+b²+3a+3b`:

```
12·(ρ,ρ) = h∨·dim(8) = 24,        3C₂(ρ) = 9 = 3·h∨.
```

Lean certifica `freudenthal_de_vries_a2` con la forma entera `12·2 = 3·8 = 24` y
`casimir3 1 1 = 9`. No se formaliza el teorema general, sólo la evaluación en `A2`.

### 33.2 `H30_2`: índice de Dynkin entero

Se define `I₂(a,b) = dim(a,b)·3C₂(a,b)/12`, que es **el doble** del índice físico
`T(R) = dim·C₂/dim(adj)` (con `dim(adj) = 8`). En los 15 dominantes con `a+b ≤ 4`:

```
dim      = [1,3,3,6,6,8,10,10,15,15,15,15,24,24,27]
3C₂      = [0,4,4,10,10,9,18,18,16,16,28,28,25,25,24]
I₂       = [0,1,1,5,5,6,15,15,20,20,35,35,50,50,54]
residuos = [0]*15
```

Dos correcciones a la propuesta inicial: `(2,0),(0,2)` dan `5,5` (no `6,5`) y `(2,2)` da `54` (no
`27`; `27` es `dim`). `indice_dynkin_dominantes` fija la integralidad, `indice_dynkin_tabla` la
tabla e `indice_dynkin_caja` la caja `0 ≤ a`, `0 ≤ b`, `a+b ≤ 4` por casos con `omega`. No se
afirma el `∀` general.

### 33.3 `H30_3`: aditividad tensorial

```
3 ⊗ 3̄ = 8 ⊕ 1:   1·3 + 1·3 = 6 = 6 + 0,
3 ⊗ 3  = 6 ⊕ 3̄:  1·3 + 1·3 = 6 = 5 + 1.
```

`dynkin_aditividad_tensorial` prueba ambas igualdades `6 = 6`. Es compatibilidad de `I₂` con las
descomposiciones de `𝔰𝔩₃`, no una descomposición del material.

### 33.4 `H30_4`: Euler celular y escisión

En el 2-complejo de caras, `χ = V − E + F = 2 − b` (con `b` ciclos de frontera) y
`Σ_f L(∂f) = 2·E_int + E_bdr`:

| layout | `V` | `E` | `F` | `χ` | `E_int` | `E_bdr` | ciclos | `ΣL` | tipo |
|---|---|---|---|---|---|---|---|---|---|
| H14 | 526 | 603 | 77 | 0 | 436 | 167 | 2 | 1039 | anillo |
| H15 | 530 | 606 | 77 | 1 | 432 | 174 | 1 | 1038 | disco |
| H14\{57} | 519 | 594 | 76 | 1 | 431 | 163 | 1 | 1025 | disco |
| corona H16 | 790 | 891 | 101 | 0 | 460 | 431 | 2 | 1351 | anillo |
| **total** | **2365** | **2694** | **331** | **2** | **1759** | **935** | **6** | **4453** | |

`Σχ = 0+1+1+0 = 2` y `ΣL = 4453 = 2·1759 + 935`. Quitar una cara pasa un disco (`χ=1`) a anillo
(`χ=0`): es la relación H14 → H14\{57}. **Corrección registrada:** la propuesta inicial invertía
la asignación (H14 disco, H14\{57} anillo); la medición da lo contrario. La escisión algebraica
está en `euler_escision_tesela`; los conteos son de estos cuatro layouts.

### 33.5 `H30_5`: certificado Lean y paquete B2B

`IndiceDynkinEulerA2H30.lean` (120 líneas, 4438 bytes, generado, sin Mathlib) prueba Freudenthal–de
Vries, la integralidad en los 15 dominantes y la caja, la tabla `I₂`, la aditividad tensorial, la
escisión, los `V,E,F,χ,ciclos` por parche, `Σχ = 2` y las cuatro identidades de incidencia más su
total. 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`, 0 warnings.

`--indice-dynkin-euler-a2` añade el bloque homónimo. Garantías: (1) sin el flag, salida byte a byte
igual a `c9beff1` en 4 layouts × (14 flags + 91 pares + combo) y 6 recibos (`bad=0`, 430 corridas);
(2) el bloque se recalcula con `_indice_dynkin_euler_a2_layout` (reutiliza `_topologia_layout` y
`_celdas`, sin importar `homologia_z12`) y coincide clave por clave; (3) mutar un byte y re-sellar
da RC 1.

**Cierre.** `lake build` RC 0; `generar_topologia_z12.py --verificar` RC 0; `indice_progresivo.py
--verificar` RC 0 con **35 módulos / 235 teoremas**; `estado.py --verificar` RC 0 con **70
artefactos**; `kernel_separacion_exacta.py --self-test` RC 0; `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** La integralidad de `I₂` se certifica en los 15 dominantes y en la caja
`a+b ≤ 4`, no para todo `(a,b)`. `I₂` es el doble de `T(R)`; la normalización se declara.
Freudenthal–de Vries se evalúa en `A2`, no en general. Anillo/disco y `V,E,F` son de estos cuatro
layouts; `χ = 2−b` e incidencia son combinatorias. Nada decide fabricabilidad.

## 34. H31: Gauss–Bonnet combinatorio y fusión tensorial de `A2` (2026-12-05)

H31 cierra el lado tensorial de `𝔰𝔩₃` y el defecto angular de los cuatro parches. No introduce
geometría nueva: mide defectos enteros, formaliza su cancelación y verifica las cuatro fusiones.

### 34.1 `H31_1`: defectos de vértice y de cara

En el 2-complejo celular:

```
δ_V(v) = 2 − deg(v) + f(v),        δ_F(f) = 2 − L(∂f).
```

Cada cara aporta sus vértices una vez, luego `Σ_v f(v) = Σ_f L(∂f)` y el término de incidencia se
cancela:

```
Σ_v δ_V + Σ_f δ_F = 2V − 2E + Σ_f L + 2F − Σ_f L = 2(V − E + F) = 2χ.
```

`gauss_bonnet_combinatorio_2d` prueba la cancelación algebraica: si `dV = 2V − 2E + inc` y
`dF = 2F − inc`, entonces `dV + dF = 2(V−E+F)` (por `omega`). No se formaliza el teorema continuo.

### 34.2 `H31_2`: medición en los cuatro parches

| layout | `V` | `E` | `F` | `χ` | `Σδ_V` | `Σδ_F` | interior | borde | pinza | `L=14` / `L=13` |
|---|---|---|---|---|---|---|---|---|---|---|
| H14 | 526 | 603 | 77 | 0 | 885 | −885 | 359 | 167 | 0 | 38 / 39 |
| H15 | 530 | 606 | 77 | 1 | 886 | −884 | 356 | 174 | 0 | 37 / 40 |
| H14\{57} | 519 | 594 | 76 | 1 | 875 | −873 | 356 | 163 | 0 | 37 / 39 |
| corona H16 | 790 | 891 | 101 | 0 | 1149 | −1149 | 359 | 431 | 0 | 38 / 63 |
| **total** | **2365** | **2694** | **331** | **2** | **3795** | **−3791** | **1430** | **935** | **0** | **150 / 181** |

`Σδ_V + Σδ_F = 2χ` en cada fila (`0, 2, 2, 0`) y en el total `3795 − 3791 = 4 = 2·2`. El censo
`2·interior + borde = Σδ_V` vale porque **no hay pinzamientos** (`δ_V ≤ 0`) ni `δ_V > 2`: es una
corrección a la propuesta inicial, que anticipaba vértices de pinzamiento. El defecto negativo está
en las caras: `δ_F = −12` para `L = 14` y `−11` para `L = 13`, con `Σδ_F = −(12·150 + 11·181)`.

### 34.3 `H31_3`: cirugía `H14 → LIMPIO`

Quitar la cara `57` elimina `7` vértices, `9` aristas y `1` cara:

```
(526 − 7) − (603 − 9) + (77 − 1) = 1,        χ: 0 → 1,
7 − 9 + 1 = −1 = χ_antes − χ_despues.
```

`cirugia_pinzamiento_h14_limpio` prueba las tres componentes, la conservación del vector y el salto
de `χ`. El vector `(7, 9, 1)` es exacto para este par de layouts.

### 34.4 `H31_4`: fusiones tensoriales

```
3 ⊗ 3̄ = 8 ⊕ 1:       dim 9 = 9,        I₂ 6 = 6,            Casimir 72 = 72,
3 ⊗ 3  = 6 ⊕ 3̄:       dim 9 = 9,        I₂ 6 = 5 + 1,        Casimir 72 = 60 + 12,
3 ⊗ 8  = 15 ⊕ 6̄ ⊕ 3:  dim 24 = 24,      I₂ 26 = 20 + 5 + 1,  Casimir 312 = 240 + 60 + 12,
8 ⊗ 8  = 27 ⊕ 10 ⊕ 10̄ ⊕ 8 ⊕ 8 ⊕ 1:
                      dim 64 = 64,      I₂ 96 = 54 + 15 + 15 + 6 + 6 + 0,
                      Casimir 1152 = 648 + 180 + 180 + 72 + 72 + 0.
```

`casimir_tensor_sl3_identidades` prueba las doce igualdades (tres por fusión) con las identidades
`dim(U)dim(W) = Σdim(R)`, `I₂(U)dim(W) + I₂(W)dim(U) = ΣI₂(R)` y
`dim(U)dim(W)(3C₂(U)+3C₂(W)) = Σ dim(R)3C₂(R)`. `3⊗8` usa `6̄=(0,2)`; `8⊗8` incluye el adjunto
`(1,1)` con multiplicidad `2`.

### 34.5 `H31_5`: certificado Lean y paquete B2B

`CasimirTensorGaussBonnetA2H31.lean` (131 líneas, 5176 bytes, generado, sin Mathlib) prueba
`gauss_bonnet_combinatorio_2d`, las cuatro evaluaciones `δ_V + δ_F = 2χ`, el total, `censo_vertices`,
la cirugía y las doce identidades tensoriales. 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings.

`--casimir-tensor-gauss-bonnet-a2` añade el bloque homónimo (`gauss_bonnet` y `tensor`). Garantías:
(1) sin el flag, salida byte a byte igual a `3f04e27` en 4 layouts × (15 flags + 105 pares + combo)
y 6 recibos (`bad=0`, 490 corridas); (2) el bloque se recalcula con
`_casimir_tensor_gauss_bonnet_a2_layout` (reutiliza `_topologia_layout` y `_celdas`, sin importar
`homologia_z12`) y coincide clave por clave; (3) mutar un byte y re-sellar da RC 1.

**Cierre.** `lake build` RC 0; `generar_topologia_z12.py --verificar` RC 0; `indice_progresivo.py
--verificar` RC 0 con **36 módulos / 244 teoremas**; `estado.py --verificar` RC 0 con **71
artefactos**; `kernel_separacion_exacta.py --self-test` RC 0; `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** Gauss–Bonnet se certifica en forma combinatoria `Σδ_V + Σδ_F = 2χ` y en
estos cuatro layouts; el censo sin pinzamientos es de estos parches, no de todo complejo. La
integralidad de `I₂` sigue acotada a los 15 dominantes y a la caja `a+b ≤ 4`. Las fusiones son
identidades numéricas de `dim`, `I₂` y Casimir, no reglas de Littlewood–Richardson generales. Nada
decide fabricabilidad ni el valor físico de una representación.

## 35. H32: norma ciclotómica de `Z[ζ₁₂]`, anomalía cúbica de `A2` y Hodge–Euler discreto (2026-12-06)

H32 une tres piezas que hasta ahora vivían separadas: la **norma** del anillo ciclotómico
`ℤ[ζ₁₂]`, la **anomalía cúbica** de las representaciones dominantes de `A2` y el **pegado
discreto** de Euler–Hodge y Mayer–Vietoris. No introduce geometría nueva: conecta invariantes ya
medidos y los cierra en Lean.

### 35.1 `H32_1`: la norma y su forma cuadrática

Con `x = ζ₁₂`, la presentación es `x⁴ = x² − 1`; un elemento se escribe
`z = a₀ + a₁x + a₂x² + a₃x³`. Se definen

```
U = a₀² − a₂² + 2a₁a₃ + a₃²,        W = 2a₀a₂ + a₂² − a₁² − 2a₁a₃,
N(z) = U² + UW + W².
```

La identidad

```
4N = (2U + W)² + 3W²
```

da `N ≥ 0` (`norma_no_negativa`, vía `Int.mul_nonneg` sobre los dos cuadrados) y
`N(z) = 0 ↔ U = W = 0` (`norma_cero_iff`, usando que un cuadrado entero nulo obliga a la base a
ser cero). `norma_suma` registra que `N` es un polinomio homogéneo de grado `4` en las coordenadas:
`N(t·z) = t⁴·N(z)`. El cálculo se hace con `omega`/`ring` sobre `Int`; `cuadrado_no_negativo`
prueba `0 ≤ x·x` sin depender de lemas que el core no trae.

### 35.2 `H32_2`: multiplicatividad y puente con el Casimir

El producto de `ℤ[ζ₁₂]` se escribe explícitamente (`mulZ12`) y se aplica el homomorfismo

```
φ(z) = (U, W) ∈ ℤ × ℤ,
```

que lleva el producto de `ℤ[ζ₁₂]` al producto de Eisenstein de `ℤ[ω]` (`ω² + ω + 1 = 0`):
`mulOmega (x₁,w₁) (x₂,w₂) = (x₁x₂ − w₁w₂, x₁w₂ + w₁x₂ − w₁w₂)`. `phi_mul` prueba
`φ(zw) = φ(z)·φ(w)` componente a componente (`ring`), `normaOmega_mul` prueba
`N_ω(uv) = N_ω(u)N_ω(v)` y `norma_multiplicativa` concluye

```
N(z·w) = N(z)·N(w).
```

Los generadores canónicos dan:

| `z` | `1` | `ζ₁₂` | `1 − ζ₁₂` | `1 + ζ₁₂²` |
|---|---|---|---|---|
| `N(z)` | 1 | 1 | 1 | 9 |
| puente `A2` | `dim(1) = 1` | `dim(1) = 1` | `dim(1) = 1` | `3C₂(8) = 9` |

`norma_puente_casimir` fija la coincidencia `N(1 + ζ₁₂²) = 9 = 3·C₂(1,1)`: la norma ciclotómica
del generador `1 + ζ₁₂²` es el Casimir cuadrático del adjunto `8` de `A2`. No se afirma que esta
coincidencia sea un isomorfismo de teorías; se certifica el valor entero.

### 35.3 `H32_3`: anomalía cúbica de `A2`

Para la representación dominante `(p,q)`,

```
A3(p,q) = (p−q)(p+2q+3)(2p+q+3)(p+1)(q+1)(p+q+2) / 120.
```

`anomalia_caja_entera` prueba la divisibilidad por `120` en la caja `p, q ≥ 0`, `p + q ≤ 4`
(enumerada por `decide`, igual que `indice_dynkin_caja` en H30). `anomalia_autoconjugada` da
`A3(p,p) = 0` y `anomalia_antisimetrica` da `A3(p,q) + A3(q,p) = 0` en la caja. La tabla en orden
`(0,0),(1,0),(0,1),(2,0),(0,2),(1,1),(3,0),(0,3),(2,1),(1,2),(4,0),(0,4),(3,1),(1,3),(2,2)` es

```
0, 1, −1, 7, −7, 0, 27, −27, 14, −14, 77, −77, 64, −64, 0.
```

Las cinco fusiones se comprueban con `dim(W)·A3(U) + dim(U)·A3(W) = Σ_R A3(R)`:

```
3 ⊗ 3̄ = 8 ⊕ 1:            3·1 + 3·(−1) = 0   = 0 + 0,
3 ⊗ 3  = 6 ⊕ 3̄:            3·1 + 3·1    = 6   = 7 + (−1),
3 ⊗ 6  = 10 ⊕ 8:           6·1 + 3·7    = 27  = 27 + 0,
3 ⊗ 8  = 15 ⊕ 6̄ ⊕ 3:       8·1 + 3·0    = 8   = 14 + (−7) + 1,
8 ⊗ 8  = 27 ⊕ 10 ⊕ 10̄ ⊕ 8 ⊕ 8 ⊕ 1:
                           8·0 + 8·0    = 0   = 0 + 27 − 27 + 0 + 0 + 0.
```

Cada igualdad es una identidad numérica de enteros (`anomalia_fusion_3_3b` … `anomalia_fusion_8_8`),
no una regla de Littlewood–Richardson general.

### 35.4 `H32_4`: Hodge–Euler y pegado Mayer–Vietoris

Se define `eulerHodge b0 b1 b2 = b0 − b1 + b2`. `hodge_euler_rango` prueba la cancelación de
rangos de Euler–Poincaré: si `b0 = c0 − r1`, `b1 = c1 − r1 − r2` y `b2 = c2 − r2`, entonces
`b0 − b1 + b2 = c0 − c1 + c2` (`omega`). Los parches dan:

| layout | `b = (b0,b1,b2)` | `χ` |
|---|---|---|
| H14 (anillo) | `(1,2,1)` | 0 |
| H15 (disco) | `(1,0,0)` | 1 |
| LIMPIO (disco) | `(1,0,0)` | 1 |
| CORONA (anillo) | `(1,2,1)` | 0 |
| total (esfera) | `(1,0,1)` | 2 |

`hodge_suma_parches` prueba `0 + 1 + 1 + 0 = 2`; `euler_encolado` y `curvatura_encolado` prueban
que `Σ(V−E+F)` y `Σ(δ_V+δ_F)` se reparten sin término cruzado. En números,
`mayer_vietoris_euler` verifica a la vez las dos lecturas de la suma de `V−E+F` (parche a parche y
total) y `mayer_vietoris_curvatura` hace lo mismo con los defectos: `3795 + (−3791) = 4`.
`mayer_vietoris_total` cierra `4 = 2·χ(esfera) = 2·2`. Mayer–Vietoris se comprueba como suma de
enteros, no como sucesión exacta general.

### 35.5 `H32_5`: certificado Lean y paquete B2B

`AnomaliaCubicaHodgeNormaZ12H32.lean` (338 líneas, 13 624 bytes, sin Mathlib) declara 11
definiciones y prueba 34 teoremas; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`, 0
warnings. Los teoremas aritméticos no dependen de axioma alguno; los estructurales usan sólo
`[propext, Quot.sound]`.

`--anomalia-cubica-hodge-norma-z12` añade el bloque homónimo (`norma`, `anomalia`, `hodge`).
Garantías: (1) sin el flag, salida byte a byte igual a `a82c830` en 4 layouts × 18 combinaciones de
flags y los 6 recibos base (`bad=0`, 78 corridas); (2) el bloque se recalcula con
`_anomalia_cubica_hodge_norma_z12_layout` (reutiliza `_topologia_layout` y `_celdas`, sin importar
`homologia_z12`) y coincide clave por clave; (3) mutar un valor y re-sellar da RC 1.

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **37 módulos y 270 teoremas** con axiomas;
`estado.py --verificar` RC 0; `kernel_separacion_exacta.py --self-test` RC 0;
`homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** La norma se certifica para la presentación `x⁴ = x² − 1` y sobre los
generadores indicados; la multiplicatividad usa el homomorfismo explícito a `ℤ[ω]`, no teoría
algebraica de números general. La anomalía es una identidad polinómica entera en la caja
`p + q ≤ 4`; no se clasifican anomalías globales. Hodge–Euler es combinatorio en estos cuatro
parches; Mayer–Vietoris es una suma de enteros, no una sucesión exacta general. Nada decide
fabricabilidad ni el valor físico de una representación.

## 36. H33: acción de `D12` sobre `Z[ζ₁₂]`, Weyl `A2` y dualidad de Poincaré–Lefschetz (2026-12-06)

H32 cerró la norma ciclotómica, la anomalía cúbica y el Hodge–Euler de los cuatro parches. Quedaban
tres estructuras discretas sin certificar: el grupo dihedral que multiplica en `Z[ζ₁₂]`, la capa
unitaria con el grupo de Weyl de `A2`, y la dualidad que empareja un complejo con su dual. H33 las
añade con aritmética exacta y mantiene intacta toda la cadena anterior.

### 36.1 `H33_1`: `D12` como multiplicación y conjugación

Con `x = ζ₁₂`, `x⁴ = x² − 1`, la multiplicación por `x` es

```
T(a₀,a₁,a₂,a₃) = (−a₃, a₀, a₁ + a₃, a₂),
σ(a₀,a₁,a₂,a₃) = (a₀ + a₂, a₁, −a₂, −a₁ − a₃).
```

`T` es multiplicar por `x` y `σ` es la conjugación `x ↦ x⁻¹`. Se prueban `T⁶ = −1`, `T¹² = 1`,
`σ² = 1`, `TσT = σ` equivalente a `σTσ = T¹¹`, y que ambas conservan la norma de H32. Las `24`
aplicaciones `Tᵏ` y `σTᵏ` se separan por su huella en `(1, x)`, el conjunto es cerrado bajo
composición y la órbita de `1` tiene `12` elementos.

### 36.2 `H33_2`: capa unitaria hexagonal

`u² + uw + w² = 1` tiene exactamente seis soluciones enteras, las unidades de Eisenstein
`(1,0)`, `(−1,0)`, `(0,1)`, `(0,−1)`, `(1,−1)`, `(−1,1)`. Las doce raíces `xᵏ` tienen norma `1` y
su imagen en `Z[ω]` son las tres raíces cúbicas `(1,0)`, `(0,−1)`, `(−1,1)`, cada una con
multiplicidad `4`; la suma de multiplicidades es `12`.

### 36.3 `H33_3`: Weyl `A2 = S3` y Casimir desplazado

Las reflexiones `s₁(m₁,m₂) = (−m₁,m₁+m₂)` y `s₂(m₁,m₂) = (m₁+m₂,−m₂)` son involuciones, conservan
`Q = m₁² + m₁m₂ + m₂²` y cumplen la trenza `s₁s₂s₁ = s₂s₁s₂`; sus seis elementos quedan separados
por la huella en `(1,0),(0,1)`. El corrimiento `(p,q) ↦ (p+1,q+1)` da

```
C₂(p,q) = Q(p+1,q+1) − Q(1,1) = p² + pq + q² + 3p + 3q,
```

y el denominador `(p+1)(q+1)(p+q+2)` cambia de signo bajo las dos reflexiones afines.

### 36.4 `H33_4`: Poincaré y Lefschetz

La dualidad `(V,E,F) ↦ (F,E,V)` conserva `χ = V − E + F`; para la identidad, `Λ = t₀ − t₁ + t₂`
coincide con `χ`. En el `12`-gono, `T` no fija vértice ni arista (`Λ = 0`) y `σ` fija dos vértices
y ninguna arista (`Λ = 2 = χ(Fix σ)`). Los cinco complejos quedan sellados:

| complejo | `V` | `E` | `F` | `χ` | dual `χ` |
|---|---:|---:|---:|---:|---:|
| H14 | 526 | 603 | 77 | 0 | 0 |
| H15 | 530 | 606 | 77 | 1 | 1 |
| limpio | 519 | 594 | 76 | 1 | 1 |
| corona | 790 | 891 | 101 | 0 | 0 |
| total | 2365 | 2694 | 331 | 2 | 2 |

### 36.5 `H33_5`: certificado Lean y paquete B2B

`WeylA2DihedroD12PoincareH33.lean` (392 líneas, 14 125 bytes, sin Mathlib) declara 17 definiciones,
1 abreviatura y prueba 38 teoremas; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`, 0
warnings. Los teoremas de decisión no dependen de axioma alguno; los estructurales usan sólo
`[propext, Quot.sound]`.

`--weyl-a2-dihedro-d12-poincare` añade el bloque homónimo (`d12`, `capa`, `weyl`, `poincare`).
Garantías: (1) sin el flag, salida byte a byte igual a `5cad300` en 7 layouts × 20 combinaciones de
flags (`bad=0`, 140 corridas); (2) el bloque se recalcula con
`_weyl_a2_dihedro_d12_poincare_layout` (reutiliza `_topologia_layout`, sin importar
`homologia_z12`) y coincide clave por clave; (3) mutar un byte y re-sellar o mutar un número y
re-sellar da RC 1.

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **38 módulos y 308 teoremas** con axiomas;
`estado.py --verificar` RC 0; `kernel_separacion_exacta.py --self-test` RC 0;
`homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** `D12` actúa sobre la presentación concreta `x⁴ = x² − 1`, no sobre una
clausura integral maximal arbitraria. La capa unitaria se enumera por cotas enteras, no por teoría
general de unidades. Weyl `S3` se comprueba sobre generadores y una caja de pesos, sin reconstruir
toda la teoría de representaciones. El Lefschetz es una instancia concreta en el `12`-gono y la
identidad en los parches, no un teorema general de punto fijo. Nada decide fabricabilidad ni el
valor físico de una representación.

## 37. H34: contorno del Spectre, universalidad de `W(A2)`/`sl3` y Lefschetz combinatorio (2026-12-06)

H33 dejó `D12`, la capa unitaria, Weyl `A2` y la dualidad de Poincaré como instancias medidas en el
`12`-gono. H34 las universaliza y cierra el contorno del Spectre. El Lean de H34 ya estaba escrito
y compilando; esta fase completó la mitad Python/B2B, la contabilidad y el sellado.

### 37.1 `H34_1`: alternancia universal de la altura y `Q` invariante

Con `P(m) = m₁m₂(m₁+m₂)`, `s₁(m₁,m₂) = (−m₁,m₁+m₂)` y `s₂(m₁,m₂) = (m₁+m₂,−m₂)`, se prueba para
todo `m ∈ Z²` que `P` cambia de signo bajo `s₁` y `s₂`, se conserva bajo `s₁s₂` y `s₂s₁`, y vuelve
a cambiar de signo bajo `s₁s₂s₁ = s₂s₁s₂`; `Q(m) = m₁²+m₁m₂+m₂²` es invariante bajo los seis
elementos. En Lean se usa `grind` sobre `Int × Int`; en Python se sustituye simbólicamente en
`Z[X,Y]` y se comparan coeficientes, sin caja.

### 37.2 `H34_2`: identidades maestras de `sl3`

`12·I₂ = dim·C₂` y `120·A₃ = 2·dim·(p−q)(p+2q+3)(2p+q+3)` para todo `(p,q) ∈ Z²`. Lean prueba
`2 | dim`, `24 | denWeyl·C₂` y `120 | numerador` por clases módulo `2`, `3`, `5`, `8` y luego aplica
`Int.mul_ediv_cancel'`. Python recorre completos los residuos módulo `2`, `24` y `120`, lo que para
un polinomio entero cubre todos los enteros, y contrasta las identidades en una ventana de control
`[−8,8]²`.

### 37.3 `H34_3`: subredes `Λ_par ⊕ Λ_impar`

`N(a,0,c,0) = Q(a,c)²` y `N(0,b,0,d) = Q(b,d)²`, probados como identidades polinómicas exactas en
Python y por `grind` en Lean. La ventana de control del B2B es `[−6,6]²`.

### 37.4 `H34_4`: contorno exacto de `14` aristas

Los `14` vértices del contorno en `Z[ζ₁₂]` dan `14` aristas unitarias de suma `(0,0,0,0)`, con `12`
direcciones distintas invariantes bajo las `24` aplicaciones de `D12`. Lean lo decide con
`decide`; Python lo recalcula en `aristas_spectre14` y en
`_spectre_contorno_weyl_lefschetz_layout`.

### 37.5 `H34_5`: Lefschetz combinatorio general

Para listas `(V,E,F)` y endomorfismos `(f_V,f_E,f_F)`, `Λ = tr_V − tr_E + tr_F = χ(Fix)`, y los
puntos fijos forman un subcomplejo. Instancias: `12`-gono (`T`: `0`, `σ`: `2`), contorno del
Spectre (`T`: `1`, `σ`: `1`) y parches (`Λ = χ`). Python expone
`lefschetz_combinatorio_general` y lo verifica en `_self_test`.

### 37.6 `H34_6`: extensión B2B y cierre

`--spectre-contorno-weyl-lefschetz` añade el bloque homónimo (`weyl`, `sl3`, `subredes`,
`contorno`, `lefschetz`) con recálculo independiente. `LAYOUT_H34_Z12.json` lo almacena re-sellado.
Garantías: (1) sin el flag, salida byte a byte igual a `6847443` en 7 layouts × 20 combinaciones de
flags (`bad=0`, 140 corridas); (2) el bloque se recalcula desde cero y coincide clave por clave;
(3) mutar un byte sin re-sellar o mutar un número y re-sellar da RC 1.

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 con **39 módulos**; `estado.py --verificar` RC 0 con **74
artefactos frescos**; `kernel_separacion_exacta.py --self-test` RC 0; `homologia_z12.py
--self-test` RC 0.

**Lo que no se afirma.** La universalidad es aritmética sobre `Int`, no teoría de representaciones.
El contorno de `14` aristas es un modelo exacto de un contorno de parche, no la frontera del mosaico
infinito ni una prueba de aperiodicidad. El Lefschetz es combinatorio sobre listas, no el teorema
topológico general. Las subredes son identidades de norma, no una descomposición de módulos con
estructura adicional. Nada decide fabricabilidad ni valor físico.

## 38. H35: inflación exacta del Spectre en `Z[ζ₁₂]` y Euler–Poincaré por rangos (2026-12-06)

H34 dejó dos fronteras: el contorno de `14` aristas no tenía inflación y el B2B usaba una ventana
`[-8,8]²` como control. H35 cierra ambas con aritmética exacta: `√3` y `μ = 2 + √3` viven en
`Z[ζ₁₂]`, el cierre se propaga a todas las generaciones, y las identidades polinómicas se comparan
por coeficientes en `Z[X,Y]` (la divisibilidad entera, que no es un polinomio, por residuos
completos módulo `2`, `24` y `120`).

### 38.1 `H35_1`: `√3` y el factor de inflación dentro de `Z[ζ₁₂]`

Con `x⁴ = x² − 1`,

```
s = 2ζ₁₂ − ζ₁₂³ = (0,2,0,−1),    s² = 3,    N(s) = 9,
μ = 2 + s = (2,2,0,−1),          μ² − 4μ + 1 = 0,    μ(2 − s) = 1,    N(μ) = 1.
```

`μ` es una unidad ciclotómica de polinomio mínimo entero `t² − 4t + 1`. La norma de `s` es `9` y no
`3` porque el subcuerpo `Q(√3)` tiene índice `2` en `Q(ζ₁₂)`.

### 38.2 `H35_2`: inflación jerárquica y cierre del contorno

`μⁿ = aₙ + bₙ√3` con `(a₀,b₀) = (1,0)` y `(aₙ₊₁,bₙ₊₁) = (2aₙ+3bₙ, aₙ+2bₙ)`, es decir
`M_μⁿ(1,0)` con `M_μ = [[2,3],[1,2]]` (`tr = 4`, `det = 1`). En coordenadas de `Z[ζ₁₂]`,
`μⁿ = (aₙ, 2bₙ, 0, −bₙ)` y `N(μⁿ) = 1`.

| `n` | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `aₙ` | 1 | 2 | 7 | 26 | 97 | 362 | 1351 | 5042 |
| `bₙ` | 0 | 1 | 4 | 15 | 56 | 209 | 780 | 2911 |

La linealidad de `mulZ12` da `Σ vⱼ = 0 → Σ μⁿvⱼ = 0` para todo `n`; instanciado en las `14`
aristas del Spectre, las ocho primeras generaciones siguen cerradas exactamente.

### 38.3 `H35_3`: matriz del Spectre y corrección de la propuesta

`M_Spec = [[3,2],[1,1]]` cumple `tr = 4`, `det = 1` y `M_Spec² − 4M_Spec + I = 0`. La propuesta
inicial decía que `(aₙ,bₙ)ᵀ = M_Specⁿ(1,0)ᵀ`; es falso en `n = 1` (`M_Spec(1,0) = (3,1)`). Lo
cierto es la conjugación entera

```
P = [[3,5],[1,2]],   det P = 1,   M_Spec · P = P · M_μ,
```

de modo que `M_Spec` es la matriz de sustitución (autovalor de Perron `μ`) y `M_μ` la de
multiplicación por `μ` en la base `(1,√3)`. La sucesión se lee en `M_μ`.

### 38.4 `H35_4`: Euler–Poincaré por rangos de borde

Con `β₀ = C₀ − r₁`, `β₁ = (C₁ − r₁) − r₂`, `β₂ = C₂ − r₂`,

```
β₀ − β₁ + β₂ = C₀ − C₁ + C₂.
```

| complejo | `C₀` | `C₁` | `C₂` | `r₁` | `r₂` | Betti | `χ` |
|---|---:|---:|---:|---:|---:|---|---:|
| H14 | 526 | 603 | 77 | 525 | 77 | `(1,1,0)` | 0 |
| H15 | 530 | 606 | 77 | 529 | 77 | `(1,0,0)` | 1 |
| limpio | 519 | 594 | 76 | 518 | 76 | `(1,0,0)` | 1 |
| corona | 790 | 891 | 101 | 789 | 101 | `(1,1,0)` | 0 |
| total (unión disjunta) | 2365 | 2694 | 331 | 2361 | 331 | `(4,2,0)` | 2 |

El «total» es la unión disjunta de los cuatro parches, no una esfera conexa.

### 38.5 `H35_5`: certificado Lean

`InflacionSpectreZ12EulerHodgeH35.lean` (430 líneas, 14 935 bytes): 24 definiciones/estructuras y
37 teoremas; 25 sin axioma alguno y 12 con `[propext, Classical.choice, Quot.sound]`; 0 `sorry`,
0 `admit`, 0 `axiom` propio, 0 `native_decide`, 0 warnings. Los teoremas de decisión (cuadrado de
`√3`, polinomio mínimo y unidad de `μ`, matrices, Euler por complejo) no dependen de axioma alguno.

### 38.6 `H35_6`: extensión B2B y cierre

`--inflacion-spectre-z12-euler` añade el bloque homónimo recalculado con
`_inflacion_spectre_z12_euler_layout` (sin importar `homologia_z12`). Las identidades de `W(A2)` y
`Q` se comparan por **coeficientes exactos en `Z[X,Y]`**, sin ventana; la divisibilidad universal
por residuos completos módulo `2`, `24` y `120`; y se verifican las ocho generaciones de `μ`,
`N(μⁿ) = 1`, el cierre del contorno y Euler–Poincaré en el complejo actual y en los cinco del
corpus. `LAYOUT_H35_Z12.json` (13 523 bytes) guarda el payload re-sellado. Garantías: (1) sin el
flag, salida byte a byte igual a `73f3101` en 8 layouts × 21 combinaciones (`bad = 0`, 168
corridas); (2) el
bloque se recalcula y coincide clave por clave; (3) mutar un byte sin re-sellar o un número con
re-sello da RC 1.

**Cierre.** `lake build` RC 0 y 0 warnings; `generar_topologia_z12.py --verificar` RC 0;
`indice_progresivo.py --verificar` RC 0 (**40 módulos, 369 teoremas**); `estado.py --verificar`
RC 0 (**75 artefactos**); `kernel_separacion_exacta.py --self-test` RC 0 (17 grupos, 1 694 043
casos); `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** La inflación certifica el contorno cerrado de `14` aristas, no la
generación del mosaico infinito ni aperiodicidad. `M_Spec` se identifica por su polinomio
característico y su conjugación entera con `M_μ`, no por una teoría de sustituciones. Euler–
Poincaré es aritmética de rangos de cadenas libres. El «total» es una unión disjunta. Nada decide
fabricabilidad ni valor físico.

## 39. H36: Pell-3, Cartan `C_{A₂}` y Euler–Poincaré en 4 y 5 términos (2026-12-06)

H35 unificó `√3`, `μ` y el contorno inflado en `Z[ζ₁₂]`, pero dejó separadas la sucesión de Pell
del Spectre y la estructura de `sl3`. H36 las enlaza con aritmética entera y fija la base correcta
de cada forma.

### 39.1 `H36_1`: raíz ciclotómica del factor de inflación

```
u = 1 + ζ₁₂ = (1,1,0,0),   u² = ζ₁₂ · μ = (1,2,1,0),   N(u) = N(ζ₁₂) = 1.
```

`u` es la raíz algebraica exacta de `μ` salvo el giro elemental `ζ₁₂` de `30°`.

### 39.2 `H36_2`: colapso de Pell-3

Para `a, b ∈ ℤ`, `a + b√3 = (a, 2b, 0, −b)` tiene `U = a² − 3b²`, `W = 0`, luego
`N(a + b√3) = (a² − 3b²)²`. Las potencias `μⁿ = aₙ + bₙ√3` dan las soluciones
`aₙ² − 3bₙ² = 1`: `(1,0)`, `(2,1)`, `(7,4)`, `(26,15)`, `(97,56)`, `(362,209)`,
`(1351,780)`, `(5042,2911)`.

### 39.3 `H36_3`: Cartan, Killing y las dos bases

`C = [[2,−1],[−1,2]]`, `det C = 3`; `A = adj(C) = 3C⁻¹ = [[2,1],[1,2]]`, `C·A = 3I`.
En la base de pesos `mᵀ A m = 3 mᵀ C⁻¹ m = 2Q(m)` con `Q = m₁² + m₁m₂ + m₂²`, y la forma de
Killing es `B = 2h^∨C = 6C`.

Corrección registrada: `mᵀ C m` **no** es `2Q`; la identidad con `2Q` es la de `adj(C)`. `C` y `B`
se prueban invariantes bajo `r₁(m) = (m₂−m₁, m₂)` y `r₂(m) = (m₁, m₁−m₂)` en la base de raíces
simples (contragredientes de `s₂, s₁` de H33); la forma adjunta, bajo `s₁, s₂` en pesos. Cada
invariancia se certifica en su propia base.

### 39.4 `H36_4`: sustitución unimodular y Euler–Poincaré en 4 y 5 términos

`M_Spec = [[3,2],[1,1]]` cumple `det(M_Specⁿ) = 1` para todo `n` (unimodularidad, no conteo de
teselas). La alternancia de rangos de borde se extiende:

```
β₀ − β₁ + β₂ − β₃ = C₀ − C₁ + C₂ − C₃,
β₀ − β₁ + β₂ − β₃ + β₄ = C₀ − C₁ + C₂ − C₃ + C₄.
```

| términos | `C` | rangos | Betti | `χ` |
|---|---|---|---|---:|
| 4 | `(10,14,8,1)` | `(9,5,1)` | `(1,0,2,0)` | 3 |
| 5 | `(12,20,15,6,1)` | `(11,8,5,1)` | `(1,1,2,0,0)` | 2 |

### 39.5 `H36_5`: certificado Lean

`Pell3CartanKillingSpectreH36.lean` (437 líneas, 16 858 bytes): 24 definiciones y 33 teoremas;
11 sin axioma alguno y 22 con `[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`,
0 `axiom` propio, 0 `native_decide`, 0 warnings.

### 39.6 `H36_6`: extensión B2B y cierre

`--pell3-cartan-killing-spectre` añade el bloque homónimo recalculado con
`_pell3_cartan_killing_spectre_layout` (sin importar `homologia_z12`): la identidad de Pell-3 como
identidad exacta de coeficientes en `ℤ[a,b]`, las invariancias de Cartan/Killing/adjunta por
coeficientes exactos en `ℤ[X,Y]`, las potencias de `M_Spec` y Euler–Poincaré. En
`homologia_z12.py`, `pell3_cartan_killing_spectre()` repite las identidades con aritmética entera.
`LAYOUT_H36_Z12.json` (13 601 bytes) guarda el payload re-sellado. Garantías: (1) sin el flag, la
salida es byte a byte la de `9dbf15e`; (2) el bloque se recalcula y coincide clave por clave;
(3) mutar un byte sin re-sellar o un número con re-sello da RC 1.

**Cierre.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0 (**41 módulos,
402 teoremas**); `estado.py --verificar` RC 0; `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** Pell-3 es la sucesión del Spectre, no una clasificación de todas las
soluciones. `det = 1` es unimodularidad, no aperiodicidad ni conteo de metateselas. Cartan y
Killing son formas cuadráticas enteras en sus bases, no teoría de representaciones. Euler–Poincaré
es aritmética de rangos de cadenas libres. El «actual» es el complejo del layout. Nada decide
fabricabilidad ni valor físico.

## 40. H37: entrelazamiento `A2`, factor de área `μ²` y Euler–Poincaré en 6 términos (2026-12-06)

H36 dejó dos bases de `A2` certificadas por separado. H37 demuestra que son la misma acción de
Weyl cambiada de base, cierra el factor de área del Spectre con su matriz de poblaciones y lleva la
cancelación alternante a `6` términos con Mayer–Vietoris.

### 40.1 `H37_1`: entrelazamiento raíces ↔ pesos

Con `m = C_{A₂}k = (2k₁ − k₂, −k₁ + 2k₂)`:

```
s₁(C k) = C(r₁ k),   s₂(C k) = C(r₂ k),   2 Q_{A₂}(C k) = 3 (kᵀC_{A₂}k).
```

La segunda identidad se obtiene de la **adjunta**: `mᵀ adj(C) m = kᵀ C adj(C) C k = 3 kᵀCk` porque
`C·adj(C) = 3I`. Frontera de base: `formaCartan(C k) = 14` para `k = (1,0)`, no `2`; la forma de
Cartan en raíces no se transporta, la adjunta sí.

### 40.2 `H37_2`: factor de área `μ² = 7 + 4√3`

`μ² = (7,8,0,−4)` es el cuadrado exacto de `μ = 2 + √3`, con `(μ²)² − 14μ² + 1 = 0`, `N(μ²) = 1` y
`M_Spec² = [[11,8],[4,3]]` (traza `14`, det `1`, `M_Spec⁴ − 14M_Spec² + I = 0`,
`M_Spec² P = P M_μ²`, `P = [[3,5],[1,2]]`).

### 40.3 `H37_3`: poblaciones Spectre/Mystic

`M_pop = [[7,1],[6,1]]` cumple `tr = 8`, `det = 1`, `M_pop² − 8M_pop + I = 0` y
`det(M_popⁿ) = 1`; `(Sₙ, Mₙ) = M_popⁿ(1,0)` da `(1,0)`, `(7,6)`, `(55,48)`, `(433,378)`,
`(3409,2976)`, `(26839,23430)`, `(211303,184464)`. Modela especies de sustitución, no
aperiodicidad.

### 40.4 `H37_4`: Euler–Poincaré en 6 términos y Mayer–Vietoris

```
β₀ − β₁ + β₂ − β₃ + β₄ − β₅ = C₀ − C₁ + C₂ − C₃ + C₄ − C₅,
χ(A ∪ B) + χ(A ∩ B) = χ(A) + χ(B).
```

Instancias: `(14,26,30,20,6,1)`/`(13,12,10,2,1)` → `(1,1,8,8,3,0)`, `χ = 3`; corpus truncado
`(2365,2694,331,0,0,0)`/`(2361,331,0,0,0)` → `(4,2,0,0,0,0)`, `χ = 2`; `h14 ∪ h15 = corona` con
intersección `limpio`: `0 + 1 − 1 = 0`.

### 40.5 `H37_5`: certificado Lean

`EntrelazamientoA2AreaSpectreEuler6H37.lean` (427 líneas, 16 878 bytes): 15 definiciones y 36
teoremas; 22 sin axioma alguno y 14 con `[propext, Classical.choice, Quot.sound]`; 0 `sorry`,
0 `admit`, 0 `axiom` propio, 0 `native_decide`, 0 warnings.

### 40.6 `H37_6`: extensión B2B y cierre

`--entrelazamiento-a2-area-spectre` añade el bloque homónimo recalculado con
`_entrelazamiento_a2_area_spectre_layout` (sin importar `homologia_z12`): entrelazamiento e
identidad métrica por coeficientes exactos en `ℤ[k₁,k₂]`, potencias de `μ²`, `M_Spec²`, `M_pop`
con poblaciones, Euler–Poincaré en `6` términos (incluido el complejo actual) y Mayer–Vietoris. En
`homologia_z12.py`, `entrelazamiento_a2_area_spectre_euler6()` repite las identidades con
aritmética entera. `LAYOUT_H37_Z12.json` (13 829 bytes, sha256 `9cc9f972…b663a182`) guarda el
payload re-sellado. Garantías: (1) sin el flag, la salida es byte a byte la de `f5ea7aa`;
(2) el bloque se recalcula y coincide clave por clave; (3) mutar un byte sin re-sellar o un número
con re-sello da RC 1.

**Cierre.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0 (**42 módulos,
438 teoremas**); `estado.py --verificar` RC 0; `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** `M_pop` es dinámica de especies de sustitución, no aperiodicidad ni
clasificación de teselas. El entrelazamiento es identidad de coeficientes en `ℤ[k₁,k₂]`, no teoría
de representaciones de `sl3`. Euler–Poincaré en `6` términos y Mayer–Vietoris son aritmética de
rangos de cadenas libres, no el teorema para complejos con torsión. El «actual» es el complejo del
layout. Nada decide fabricabilidad ni valor físico.

## 41. H38: métrica hermítica de `Z[ζ₁₂]`, deflación bilateral y cono de cadenas (2026-12-06)

H37 dejó el Spectre con su factor de área. H38 une la forma hermítica que produce la norma, la
deflación bilateral `μ^{-n} = μ̄ⁿ`, la dualidad de la anomalía cúbica y el cono de una aplicación
de cadena.

### 41.1 `H38_1`: conjugación y forma hermítica

`conj(a₀,a₁,a₂,a₃) = (a₀+a₂, a₁, −a₂, −(a₁+a₃))` es involutiva y automorfismo de anillo, y
coincide con `x ↦ x⁻¹ = x − x³` sobre las unidades de norma `1`. El producto por el conjugado es
real:

```
z · conj z = H(z) + K(z)√3,
H = a₀²+a₁²+a₂²+a₃²+a₀a₂+a₁a₃,   K = a₀a₁+a₁a₂+a₂a₃,
N(z) = H(z)² − 3 K(z)².
```

`H` es definida positiva por `4H = (2a₀+a₂)² + 3a₂² + (2a₁+a₃)² + 3a₃²`, y es invariante bajo el
giro `ζ₁₂`.

### 41.2 `H38_2`: deflación bilateral

`u = 1+ζ₁₂ = (1,1,0,0)` cumple `u·ū = μ = 2+√3 = (2,2,0,−1)` con `H(u) = 2`, `K(u) = 1`,
`N(u) = 1`; `μ̄ = 2−√3 = (2,−2,0,1)` y `μ·μ̄ = 1`. Con `deflacion n = μ̄ⁿ = realZ3 pₙ (−qₙ)`:

```
p_{n+1} = 2pₙ + 3qₙ,  q_{n+1} = pₙ + 2qₙ,  p_{n+2} = 4p_{n+1} − pₙ,  q_{n+2} = 4q_{n+1} − qₙ,
μⁿ · μ̄ⁿ = 1,   N(μ̄ⁿ) = 1.
```

Primeras deflaciones: `(1,0,0,0)`, `(2,−2,0,1)`, `(7,−8,0,4)`, `(26,−30,0,15)`, `(97,−112,0,56)`,
`(362,−418,0,209)`.

### 41.3 `H38_3`: dualidad de la anomalía y cono

`weylDim p q = weylDim q p` y `A3(p,q) + A3(q,p) = 0` para todo `p, q ∈ ℤ` (sin caja), con `289`
pares comprobados simbólicamente. El cono de una aplicación entre complejos de `3` términos tiene
`4` términos `(D₀, D₁+C₀, D₂+C₁, C₂)` y

```
χ(Cono) = χ(D) − χ(C).
```

Instancias: `h14 → h15` (`χ` de `0` a `1`) y `limpio → total` (`χ` de `1` a `2`); cono `1` en
ambos casos, sobre `15 625` séxtuplos.

### 41.4 `H38_4`: certificado Lean

`HermiticaZ12DeflacionSpectreConoH38.lean` (430 líneas, 15 786 bytes): 7 definiciones y 34
teoremas; 11 sin axioma alguno, 21 con `[propext, Classical.choice, Quot.sound]` y 2 con
`[propext, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`, 0 warnings.

### 41.5 `H38_5`: extensión B2B y cierre

`--hermitica-z12-deflacion-spectre-cono` añade el bloque homónimo recalculado con
`_hermitica_z12_deflacion_spectre_cono_layout` (sin importar `homologia_z12`): coeficientes
exactos en `ℤ[a₀,a₁,a₂,a₃]`, positividad y giro, `u·ū = μ`, potencias deflactadas, dualidad y
cono. En `homologia_z12.py`, `hermitica_z12_deflacion_spectre_cono()` repite las identidades con
aritmética entera. `LAYOUT_H38_Z12.json` (13 778 bytes, sha256 `d078d600…a9c007079`) guarda el
payload re-sellado. Garantías: (1) sin el flag, la salida es byte a byte la de `e6406aa` (66
comparaciones, `bad=0`); (2) el bloque se recalcula y coincide clave por clave; (3) 6 mutaciones
—un byte sin re-sellar y valores numéricos con re-sello— dan RC 1.

**Cierre.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0 (**43 módulos,
472 teoremas**); `estado.py --verificar` RC 0 (78 artefactos); `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** La conjugación es el automorfismo de `Z[ζ₁₂]` descrito, no toda la
teoría de Galois del cuerpo. `H` definida positiva es álgebra exacta sobre `ℤ`, no una métrica
riemanniana completa. `μ̄ⁿ` es la deflación aritmética de la unidad de Pell, no una ley de
crecimiento de teselas. La dualidad de la anomalía es una identidad polinomial en `ℤ[p,q]`, no el
teorema de índices completo de `sl₃`. El cono es la relación de Euler característica de complejos
de cadenas libres, no el teorema para complejos con torsión. Nada decide fabricabilidad, física ni
periodicidad.

## 42. H39: retículo hermítico `G_H ≅ A₂ ⊕ A₂`, acoplamiento por `√3` y cono diferencial (2026-12-06)

H38 dejó la forma hermítica y el cono como relación de Euler. H39 cierra la matriz de Gram de `H`
y su isometría a dos copias de `A2`, el acoplamiento por `√3`, la conjugación de la deflación
inversa y el diferencial del cono con la ley universal de adjunción celular.

### 42.1 `H39_1`: retículo hermítico y Gram

En la base `(1, x, x², x³)`,

```
G_H = [[2,0,1,0],[0,2,0,1],[1,0,2,0],[0,1,0,2]],   det G_H = 9 = 3²,
G_K = [[0,1,0,0],[1,0,1,0],[0,1,0,1],[0,0,1,0]],   det G_K = 1,
```

con `vᵀG_H v = 2H(v)` y `vᵀG_K v = 2K(v)`. La matriz unimodular
`S = [[1,0,0,0],[0,0,1,0],[0,−1,0,0],[0,0,0,−1]]` (`det S = −1`) cumple
`SᵀG_H S = C_{A2} ⊕ C_{A2}`, `C_{A2} = [[2,−1],[−1,2]]`: el retículo hermítico es isométrico a
`A₂ ⊕ A₂` (`det = 9`).

### 42.2 `H39_2`: acoplamiento por `√3`

La multiplicación por `√3 = (0,2,0,−1)` es
`M_s = [[0,1,0,−1],[2,0,1,0],[0,1,0,2],[−1,0,1,0]]`, con

```
M_s² = 3I,   M_sᵀG_H = 3G_K,   M_sᵀG_K = G_H,
M_sᵀG_H M_s = 3G_H,   M_sᵀG_H = G_H M_s.
```

### 42.3 `H39_3`: conjugación de la deflación inversa

Con `M_Spec = [[3,2],[1,1]]`, `M_μ = [[2,3],[1,2]]` y `P = [[3,5],[1,2]]`:

```
M_Spec⁻¹ = [[1,−2],[−1,3]],   M_μ̄ = [[2,−3],[−1,2]],
M_Spec⁻¹P = P M_μ̄ = [[1,1],[0,1]],
```

identidad dual de `M_Spec P = P M_μ`, con ambas matrices inversas exactas sobre `ℤ`.

### 42.4 `H39_4`: cono diferencial y adjunción

El diferencial del cono `d₁^Cono(y,x) = d₁y+f₀x`,
`d₂^Cono(z,x) = (d₂z+f₁x, −c₁x)`, `d₃^Cono(w) = (f₂w, −c₂w)` cumple
`d₁^Cono∘d₂^Cono = 0` y `d₂^Cono∘d₃^Cono = 0` bajo `d₁d₂ = 0`, `c₁c₂ = 0`, `d₁f₁ = f₀c₁`,
`d₂f₂ = f₁c₂`; el ejemplo `d₁=0, c₁=1, c₂=0, f₀=f₁=f₂=1` se decide. La ley universal de
adjunción `χ(C+Δ) = χ(C) + d₀ − d₁ + d₂` se instancia en `h14 → h15` (`Δ=(4,3,0)`, `χ: 0→1`),
`limpio → total` (`Δ=(1846,2100,255)`, `χ: 1→2`) y `corona → total` (`Δ=(1575,1803,230)`,
`χ: 0→2`), sobre `15 625` complejos.

### 42.5 `H39_5`: certificado Lean

`ReticuloHermiticoConoDiferencialH39.lean` (425 líneas, 15 911 bytes): 19 definiciones/estructuras
y 29 teoremas; 22 sin axioma alguno, 6 con `[propext, Classical.choice, Quot.sound]` y 1 con
`[propext, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`, 0 warnings.

### 42.6 `H39_6`: extensión B2B y cierre

`--reticulo-hermitico-cono-diferencial` añade el bloque homónimo recalculado con
`_reticulo_hermitico_cono_diferencial_layout` (sin importar `homologia_z12`): Gram, determinantes e
isometría exactos, `2 401` puntos de forma cuadrática, acoplamiento por `√3`, conjugaciones
inversas, doble anulación del cono y `15 625` celdas de adjunción. En `homologia_z12.py`,
`reticulo_hermitico_y_cono_diferencial()` repite las identidades con aritmética entera.
`LAYOUT_H39_Z12.json` (13 876 bytes, sha256 `9a651115…5784bc4`) guarda el payload re-sellado.
Garantías: (1) sin el flag, la salida es byte a byte la de `5b2e385` (`bad=0`); (2) el bloque se
recalcula y coincide clave por clave; (3) las mutaciones —un byte sin re-sellar y valores
numéricos con re-sello— dan RC 1.

**Cierre.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0 (**44 módulos,
501 teoremas**); `estado.py --verificar` RC 0 (79 artefactos); `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** `G_H ≅ A₂ ⊕ A₂` es una isometría entera explícita, no una clasificación
de formas hermíticas indefinidas. El acoplamiento por `√3` es álgebra exacta sobre `ℤ`. La
identidad `M_Spec⁻¹P = P M_μ̄` es matricial, no una teoría completa de la dinámica de Spectre. El
cono es la anulación de diferenciales de complejos de cadenas libres escalares, no el teorema
general sobre módulos o torsión. La ley de adjunción es la aditividad de Euler bajo pegado de
celdas, no una construcción topológica de espacios. Nada decide fabricabilidad, física ni
periodicidad.

## 43. H40: norma maestra, Cassini bilateral y cono de la identidad (2026-12-06)

H30–H39 dejaron cuatro capas separadas: norma ciclotómica, retículo hermítico `G_H ≅ A₂ ⊕ A₂`,
flujo de Pell-3 con inflación/deflación y cono de una aplicación de cadena. H40 las une en una
identidad maestra y una maquinaria constructiva, y cierra el ciclo H30–H40.

### 43.1 `H40_1`: identidad maestra de norma

Con `G_H` y `G_K` las Gram de `2H` y `2K` (las de H39, `det G_H = 9`, `det G_K = 1`), para todo
`v ∈ ℤ⁴`:

```
4·N(v) = (vᵀG_H v)² − 3·(vᵀG_K v)²,     N = H² − 3K².
```

La prueba usa `gram_H_cuadratica`/`gram_K_cuadratica` y `norma_eq_pell` de H38. Sobre las
potencias `μⁿ` la identidad vale `4` (`norma_maestra_unidad`), y el giro `ζ₁₂` preserva la norma
(`norma_giro_zeta12`).

### 43.2 `H40_2`: Cassini bilateral

Con `μ = 2 + √3`, `μⁿ = aₙ + bₙ√3` y las recurrencias `a_{n+2} = 4a_{n+1} − aₙ`,
`b_{n+2} = 4b_{n+1} − bₙ`:

```
a_{n+2}·a_n − a_{n+1}² = 3,     b_{n+2}·b_n − b_{n+1}² = −1.
```

La inducción reduce `C_{n+1} = a_{n+3}a_{n+1} − a_{n+2}²` a `C_n` con
`chebyshev_p`/`chebyshev_q`, y `decide` fija la base. La unidad bilateral
`μⁿ·μ⁻ⁿ = 1` con `N(μ⁻ⁿ) = 1` se hereda de `producto_bilateral` y `norma_deflacion` de H38.

### 43.3 `H40_3`: cono de la identidad y aciclicidad exacta

Sobre `Complejo3Int` (`d₁,d₂ : ℤ → ℤ`, aditivas, `d₁d₂ = 0`), el cono de `id` tiene

```
∂₁(y,x) = d₁y + x,   ∂₂(z,x) = (d₂z + x, −d₁x),   ∂₃(w) = (w, −d₂w).
```

Se prueba `∂₁∂₂ = 0`, `∂₂∂₃ = 0` y la exactitud constructiva en grados `1`, `2`, `3` con
preimágenes explícitas `(0,y)`, `z` y `w = 0`. El grado `0` queda como `C₀/im ∂₁` y no se declara
acíclico.

### 43.4 `H40_4`: certificado Lean

`UnificacionMaestraH40.lean` (386 líneas, 15 365 bytes): 4 definiciones/estructuras y 26 teoremas;
3 sin axioma alguno, 12 con `[propext, Classical.choice, Quot.sound]` y 11 con
`[propext, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`, 0 warnings.
`cierre_h40` junta norma maestra, Cassini, unidad bilateral y exactitud positiva del cono.

### 43.5 `H40_5`: extensión B2B, manifiesto y cierre

`--unificacion-maestra-h40` añade el bloque homónimo recalculado con
`_unificacion_maestra_h40_layout`: identidad maestra en `625` puntos, Cassini en `9` términos,
unidad bilateral en `9` potencias y cono en `225` ternas. `LAYOUT_H40_Z12.json` (13 190 bytes,
sha256 `278bd9fc…d643a1c`) guarda el payload re-sellado. `PUBLICACION_H40.json`
(`esquema = "publicacion-h40-v1"`) sella hito, conteos, axiomas, payload y los hashes de 12
archivos; `--emitir-publicacion` lo regenera y `--auditar-publicacion` lo verifica.

Garantías: (1) sin flags, la salida es byte a byte la de `5ff7a53` (`bad=0`); (2) el bloque se
recalcula y coincide clave por clave; (3) las mutaciones —un byte sin re-sellar y valores
numéricos con re-sello— dan RC 1; (4) el manifiesto se audita entero.

**Cierre.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0 (**45 módulos,
527 teoremas**); `estado.py --verificar` RC 0 (80 artefactos); `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** La identidad maestra es álgebra exacta sobre `ℤ`, no una clasificación de
formas hermíticas indefinidas. Cassini es una recurrencia, no curvatura física. El cono es la
anulación y exactitud de complejos de cadenas libres escalares sobre `ℤ`, no el teorema general
sobre módulos o torsión. El manifiesto sella bytes, no semántica externa. Nada decide
fabricabilidad, física ni periodicidad.

## 44. H41: acción dihedral `D12`, conector exacto del cono y adición de Pell-3 (2026-12-07)

H40 dejó una identidad y un cono de la identidad. H41 añade tres piezas que faltaban para que el
marco sea cerrado: el grupo integral de simetrías del retículo, la exactitud del cono para
cualquier aplicación de cadena y las leyes algebraicas del flujo de Pell-3.

### 44.1 `H41_1`: acción integral de `D12` sobre el retículo hermítico

Los generadores `M_ζ12` (giro de `30` grados) y `M_conj` (conjugación `ζ ↦ ζ⁻¹`) actúan sobre
`ℤ⁴` y cumplen `M_ζ12¹² = 1`, `M_ζ12⁶ = −1`, `M_conj² = 1`,
`M_conj·M_ζ12·M_conj = M_ζ12¹¹` y determinante `+1`. El grupo generado tiene `24` elementos y
cada uno satisface `MᵀG_H M = G_H` y `MᵀG_K M = G_K`, con `G_H`, `G_K` las Gram de H39. La prueba
de clausura es estructural (`isometria_mul`), no una decisión sobre las `24` matrices; la
no-duplicación se reduce a la firma de columnas.

### 44.2 `H41_2`: conector exacto del cono de una aplicación de cadena

Para `f : C → D` entre `Complejo3Int`, el cono tiene

```
∂₁(y,x) = d₁^D y + f₀ x,   ∂₂(z,x₁) = (d₂^D z + f₁ x₁, −d₁^C x₁),
∂₃(x₂) = (f₂ x₂, −d₂^C x₂).
```

Se prueba `∂₁∂₂ = 0`, `∂₂∂₃ = 0`, `δd = −d^Cδ`, que `j(y) = (y,0)` preserva ciclos y fronteras,
y `ker δ = im j` sobre ciclos. El resultado es general en `f`; los casos `h14 → h15` y
`limpio → total` se instancian con el modelo de rangos exactos de `COMPLEJOS_H35`.

### 44.3 `H41_3`: adición y duplicación de Pell-3

Con `μ = 2 + √3` y `μⁿ = aₙ + bₙ√3`, para `0 ≤ m,n ≤ 6`:

```
a_{m+n} = a_m a_n + 3b_m b_n,   b_{m+n} = a_m b_n + b_m a_n,
a_{2n} = 2a_n² − 1 = a_n² + 3b_n²,   b_{2n} = 2a_n b_n,
```

y `μ^{m+n} = μ^m μ^n` en `Z[ζ₁₂]`. Son `49` pares de adición y `7` duplicaciones exactas.

### 44.4 `H41_4`: certificado Lean

`DiedralD12ConectorConoAdicionSpectreH41.lean` (543 líneas, 19 814 bytes): 16
definiciones/estructuras y 47 teoremas; 16 sin axioma alguno, 4 con `[propext]`, 14 con
`[propext, Quot.sound]` y 13 con `[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0
`admit`, 0 `axiom` propio, 0 `native_decide`, 0 warnings. `cierre_h41` junta las tres piezas.

### 44.5 `H41_5`: extensión B2B, manifiesto y cierre

`--diedral-d12-conector-spectre` añade el bloque recalculado con
`_diedral_d12_conector_spectre_layout`: `24` matrices y `48` isometrías, `1645` aplicaciones de
cadena escalares, `757` y `1001` comprobaciones en los dos encajes del corpus, y `49 + 7` de
Pell. `LAYOUT_H41_Z12.json` (13 620 bytes, sha256 `3d43c36d…acef63b0a`) guarda el payload
re-sellado. `PUBLICACION_H41.json` (`esquema = "publicacion-h41-v1"`) sella hito, conteos,
axiomas, payload y hashes de 12 archivos; `--emitir-publicacion` lo regenera y
`--auditar-publicacion` lo verifica.

Garantías: (1) sin flags, la salida es byte a byte la de `1c549fc` (`bad=0`); (2) el bloque se
recalcula y coincide clave por clave; (3) las mutaciones —un byte sin re-sellar y valores
numéricos con re-sello— dan RC 1; (4) el manifiesto se audita entero.

**Cierre.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0 (**46 módulos,
574 teoremas**); `estado.py --verificar` RC 0 (81 artefactos); `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** `D12` es el grupo integral de isometrías de las Gram dadas, no una
clasificación de simetrías del Spectre físico. El conector es exactitud de complejos de cadenas
libres escalares sobre `ℤ`, no el teorema general sobre módulos o torsión; los encajes del corpus
son movimientos de conteo de celdas, no inclusiones literales. Las leyes de Pell son recurrencias,
no física. El manifiesto sella bytes, no semántica externa. Nada decide fabricabilidad,
periodicidad ni física.

## 45. H42: centralizador diedral del Spectre, exactitud completa del cono y D'Ocagne Pell-3 (2026-12-07)

H41 cerró el grupo de simetrías, la exactitud del cono para aplicaciones de cadena y la adición de
Pell-3. H42 añade cuatro piezas que completan el cuadro: la matriz que centraliza `D12`, la
cancelación y el escalado de la acción orbital, la exactitud completa en `H₀,H₁,H₂` con su
corolario de cuasi-isomorfismo, y las leyes de D'Ocagne y divisibilidad de escalas.

### 45.1 `H42_1`: el centralizador integral del Spectre

La multiplicación por `μ = 2 + √3` en `Z[ζ₁₂]` se escribe como matriz `4×4` con columnas `μ·eⱼ`:

```
specM = [[2,1,0,−1],[2,2,1,0],[0,1,2,2],[−1,0,1,2]].
```

Se prueba `specM · Mᵍ = Mᵍ · specM` para las `24` simetrías `g ∈ D12` y para todas las potencias
`specMⁿ` (`1 ≤ n ≤ 6`), junto con `formaCuadratica4 G (actM4 M v) = formaCuadratica4 (MᵀGM) v`.
`specM` está, por tanto, en el centralizador integral de `D12` dentro de `M₄(ℤ)`.

### 45.2 `H42_2`: cancelación orbital y energía por `24`

Las sumas sobre las órbitas se anulan y la energía escala por el orden del grupo:

```
∑_{k<12} rotᵏ = 0,   ∑_{k<6} rot^{2k} = 0,
∑_{g∈D12} (Mᵍv)ᵀG_H(Mᵍv) = 24·vᵀG_H v,   ∑_{g∈D12} (Mᵍv)ᵀG_K(Mᵍv) = 24·vᵀG_K v.
```

### 45.3 `H42_3`: exactitud completa del cono y cuasi-isomorfismo

Para `f : C → D`, el cono de H41 satisface las seis equivalencias

```
H₀(D): d₁y = z − f₀x,           H₀(C): d₁y = f₀x ⟺ d₁(−y) + f₀x = 0,
H₁(D): d₂y + f₁x = z ∧ c₁x = 0, H₁(C): c₁x = 0 ∧ d₂y = f₁x,
H₂(D): f₂x = y ∧ c₂x = 0,       H₂(C): c₂x = 0 ∧ f₂x = 0,
```

y de ellas `cuasi_isomorfismo`: si el cono es acíclico, `f_*` es isomorfismo en grados `0,1,2`.
General en `d₁,d₂,c₁,c₂,f₀,f₁,f₂`.

### 45.4 `H42_4`: D'Ocagne y divisibilidad de escalas Pell-3

```
b_{m+1}b_n − b_m b_{n+1} = b_{n−m}      (0 ≤ m ≤ n ≤ 12),
b_m | b_{k·m}                            (1 ≤ m,k ≤ 8),
```

la primera derivada de `pell_adicion` y la segunda por inducción en `k` sobre
`pell3_invariante_inflacion`.

### 45.5 `H42_5`: certificado Lean, extensión B2B y cierre

`CentralizadorSpectreSucesionConoPellH42.lean` (664 líneas, 26 594 bytes): 40 teoremas; 6 sin
axioma alguno, 1 con `[propext]`, 12 con `[propext, Quot.sound]` y 21 con
`[propext, Classical.choice, Quot.sound]`; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`, 0 warnings. `cierre_h42` junta las cuatro piezas.

`--centralizador-spectre-sucesion-cono` añade el bloque recalculado con
`_centralizador_spectre_sucesion_cono_layout`: `175` comprobaciones de centralización, `17` de
anulación orbital y energía (`×24`), `1645` aplicaciones de cadena escalares con `80 605`
comprobaciones de exactitud, `91` de D'Ocagne y `64` de divisibilidad. `LAYOUT_H42_Z12.json`
(13 551 bytes, sha256 `f275a8e9…025b5b6d`) guarda el payload re-sellado. `PUBLICACION_H42.json`
(`esquema = "publicacion-h42-v1"`) sella hito, conteos, axiomas, payload y hashes de 12 archivos;
`--emitir-publicacion` lo regenera y `--auditar-publicacion` lo verifica.

Garantías: (1) sin flags, la salida es byte a byte la de `db0bf37` (`bad=0`); (2) el bloque se
recalcula y coincide clave por clave; (3) las mutaciones —un byte sin re-sellar y valores
numéricos con re-sello— dan RC 1; (4) el manifiesto se audita entero.

**Cierre.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0 (**47 módulos,
614 teoremas**); `estado.py --verificar` RC 0; `homologia_z12.py --self-test` RC 0.

**Lo que no se afirma.** `specM` está en el centralizador de `D12` como grupo de isometrías
integrales de las Gram dadas, no como clasificación de simetrías del Spectre físico. La
cancelación orbital es álgebra sobre `ℤ`, no un enunciado espectral. La exactitud completa es de
complejos de cadenas libres escalares sobre `ℤ`, no el teorema general sobre módulos o torsión.
D'Ocagne y la divisibilidad son recurrencias, no física ni aritmética de primos más allá de la
enunciada. El manifiesto sella bytes, no semántica externa. Nada decide fabricabilidad,
periodicidad ni física.

## 46. H43: Cayley–Hamilton del Spectre, naturalidad del cono y ecuación de Pell-3 (2026-12-07)

H42 dejó `specM` en el centralizador integral de `D12`; H43 mira dentro de esa matriz y cierra su
álgebra: polinomio característico doble, traza y determinante de todas sus potencias, norma de
Gram, naturalidad del cono de H41 bajo signos y flujo completo de Pell-3. El módulo nuevo es
`FormalizacionMonotile/Topologia/CayleyHamiltonSpectreNaturalidadConoPellH43.lean` (347 líneas,
13 380 bytes, namespace `CayleyHamiltonSpectreNaturalidadConoPellH43`).

**Álgebra de `specM`.** Se prueba `specM² = 4specM − I` y, calculando el determinante de
`tI − specM` en forma cerrada,

```
χ(t) = t⁴ − 8t³ + 18t² − 8t + 1 = (t² − 4t + 1)²,      χ(specM) = 0,
tr(specMⁿ) = 4aₙ,     det(specMⁿ) = 1,     specMᵀ G_H specM = 7G_H + 12G_K.
```

La traza se obtiene de la forma `specMⁿ = uI + v·specM` con `(u,v) = (aₙ,−bₙ)` (`potencia_specM_forma`,
`mul_specM_combinacion`), y el determinante de `det(uI+vS) = (u²+4uv+v²)²` cerrando con
`aₙ²−3bₙ²=1` (`det_combinacion`, `determinante_potencia_spectre`). `traza_y_norma_spectre`
empaqueta las dos conclusiones.

**Naturalidad del cono.** El automorfismo `Φ(α,β)(x,y) = (αx, βy)`, con signos `α,β ∈ {−1,+1}`,
respeta los diferenciales `∂₁,∂₂`, las inclusiones `i₁,i₂`, los conectores `p₁,p₂` y es morfismo de
cadenas en la diagonal `Φ(s,s)` (`phi_conoD1`, `phi_conoD2`, `phi_inclusion`, `phi_conector`,
`phi_diagonal_diferencial`). `naturalidad_phi_cono` empaqueta las cinco familias. Con signos
independientes el cono no es de cadenas; el enunciado lo restringe en vez de silenciarlo.

**Pell-3, con una identidad refutada.** `ecuacion_pell3` instancia `aₙ²−3bₙ²=1`; la par da
`a_{2n}=aₙ²+3bₙ²` y `b_{2n}=2aₙbₙ`; la impar, `a_{2n+1}=a_{n+1}aₙ+3b_{n+1}bₙ` y
`b_{2n+1}=b_{n+1}²−bₙ²`. La identidad difundida `b_{2n+1}=bₙ²+b_{n+1}²` es **falsa**:
`identidad_ingenua_falsa` prueba `¬ (b₃ = b₁²+b₂²)` porque `b₃=15` y `1+16=17`.

**Verificador y manifiesto.** `--cayley-hamilton-spectre-naturalidad` recalcula el bloque con
`_cayley_hamilton_spectre_naturalidad_layout` (`96` comprobaciones de Cayley–Hamilton, `4` signos,
`1 645` cadenas y `98 940` de naturalidad, `78` de Pell-3 y `13` de refutación). `LAYOUT_H43_Z12.json`
(13 381 bytes, sha256 `57ed50e8…1297c8a6`) guarda el payload re-sellado. `PUBLICACION_H43.json`
(`esquema = "publicacion-h43-v1"`) sella hito, conteos, axiomas, payload y hashes de 12 archivos;
`--emitir-publicacion` lo regenera y `--auditar-publicacion` lo verifica. En `homologia_z12.py`,
`cayley_hamilton_spectre_naturalidad_cono_pell()` repite las cuentas dentro de `--self-test`.

Garantías: (1) sin flags, la salida es byte a byte la de `d642acdd` (`bad=0`); (2) el bloque se
recalcula y coincide clave por clave; (3) las mutaciones —un byte sin re-sellar y valores
numéricos con re-sello— dan RC 1; (4) el manifiesto se audita entero.

**Cierre.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0 (**48 módulos,
642 teoremas**); `estado.py --verificar` RC 0 (83 artefactos); `homologia_z12.py --self-test` RC 0.
El certificado Lean reparte 28 teoremas en 5 sin axioma, 2 con `[propext]`, 4 con
`[propext, Quot.sound]` y 17 con los tres; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`.

**Lo que no se afirma.** La traza `4aₙ` y el determinante `1` son álgebra sobre `ℤ`, no espectro
físico. La naturalidad es de los complejos de cadenas libres escalares sobre `ℤ` de H41, no del
cono general de una categoría derivada ni de módulos con torsión. La refutación de la identidad
ingenua es aritmética de Pell-3, no un juicio sobre la fuente. El manifiesto sella bytes, no
semántica externa. Nada decide fabricabilidad, periodicidad ni física.

## 47. H44: deflación entera del Spectre, escalado cuadrático, homotopía de conos y Bézout de Pell-3 (2026-12-07)

H43 cerró el álgebra de `specM` (polinomio característico, traza, determinante y norma de Gram).
H44 la usa para tres cosas nuevas y una corrección: la inversa entera `D = 4I − specM`, el escalado
cuadrático de las formas de Gram por la sucesión par de Pell-3, la homotopía de cadena que induce
isomorfismos entre los conos de H41 y la identidad de Bézout con el signo que de verdad tiene. El
módulo nuevo es `FormalizacionMonotile/Topologia/DeflacionSpectreHomotopiaConoBezoutPellH44.lean`
(477 líneas, 18 717 bytes, namespace `DeflacionSpectreHomotopiaConoBezoutPellH44`).

**Deflación entera.** `deflacionM := combinacionM4 4 (-1) = 4I − specM`. Se prueba
`D specM = specM D = I` (`inversa_spectre_izquierda_derecha`), `det D = 1`
(`determinante_deflacion_uno`) y las formas conjugadas

```
Dᵀ G_H D = 7G_H − 12G_K,      Dᵀ G_K D = −4G_H + 7G_K,
```

con el signo de `G_K` **negativo**: el pre-check de H43 lo tenía invertido y se corrigió.
`deflacion_conmuta_mem_d12M` extiende la conmutación de `D` a las 24 simetrías `M ∈ d12M` de H42.

**Escalado cuadrático.** `gramM4 G M = MᵀGM`, `gramM4_escala`, `gramM4_suma` y `gramM4_mul`
(esta última vía `transposeM4_mul` y `mulM4_asoc`) sostienen la inducción
`escalado_cuadratico_potencia_spectre`:

```
(specMⁿ)ᵀ G_H specMⁿ = a_{2n}G_H + 3b_{2n}G_K,
(specMⁿ)ᵀ G_K specMⁿ = b_{2n}G_H + a_{2n}G_K.
```

El paso usa `parMu_pares_dos_pasos n : parMu(2n+2) = (7a_{2n}+12b_{2n}, 4a_{2n}+7b_{2n})` y las
normalizaciones `combinacion_gram_H`/`combinacion_gram_K`.

**Homotopía e isomorfismo de conos.** `HomotopiaCadena3 f g` empaqueta `h₀,h₁` con
`f₀−g₀ = D.d₁∘h₀`, `f₁−g₁ = h₀∘C.d₁ + D.d₂∘h₁`, `f₂−g₂ = h₁∘C.d₂`.
`homotopia_induce_igualdad_homologia` traduce eso a homología: frontera en grado 0, frontera sobre
ciclos en grado 1 y cero sobre ciclos en grado 2. `Psi` y `PsiInv` implementan
`(y,x) ↦ (y − h₀x, x)` y su versión de grado 2; `isomorfismo_conos_homotopicos` los empaqueta como
`AplicacionCono3 g f` y `AplicacionCono3 f g` con las cuatro inversas bilaterales.

**Bézout y pares.** La identidad difundida `a_{n+1}bₙ − aₙb_{n+1} = 1` tiene el signo invertido.
`bezout_pell3` prueba `aₙb_{n+1} − a_{n+1}bₙ = 1`, `bezout_pell3_signo_invertido` la variante
`−1`, y `identidades_pares_pell3`/`dualidad_paridad_pell3` dan
`a_{2n} = 2aₙ²−1 = 6bₙ²+1`, `b_{2n} = 2aₙbₙ`, `a_{2n+1} = 2a_{2n}+3b_{2n}`,
`b_{2n+1} = a_{2n}+2b_{2n}`.

**Verificador y manifiesto.** `--deflacion-spectre-homotopia-cono` recalcula el bloque con
`_deflacion_spectre_homotopia_cono_layout` (`13` conmutaciones de la deflación, `20`
comprobaciones de escalado, `1 645` cadenas y `292 995` de homotopía, `26` de Bézout, `39` de
identidades pares y `13` de dualidad). `LAYOUT_H44_Z12.json` (13 397 bytes, sha256
`29b86c4a…526800ee`) guarda el payload re-sellado. `PUBLICACION_H44.json`
(`esquema = "publicacion-h44-v1"`) sella hito, conteos, axiomas, payload y hashes de 12 archivos.
En `homologia_z12.py`, `deflacion_spectre_homotopia_cono_bezout_pell()` repite las cuentas en
`--self-test`.

Garantías: (1) sin flags, la salida es byte a byte la de `f5a396e` (`bad=0`, 124 comparaciones);
(2) el bloque se recalcula y coincide clave por clave; (3) las mutaciones —un byte sin re-sellar y
cinco valores re-sellados, incluida la matriz de `D`— dan RC 1; (4) el manifiesto se audita entero.

**Cierre.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0 (**49 módulos,
666 teoremas**); `estado.py --verificar` RC 0 (84 artefactos); `homologia_z12.py --self-test` RC 0.
El certificado Lean reparte 24 teoremas en 6 sin axioma, 3 con `[propext, Quot.sound]` y 15 con los
tres; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`.

**Lo que no se afirma.** `4I − specM` es una inversa exacta sobre `ℤ`, no un operador físico ni un
esquema numéricamente estable. La homotopía es de los complejos libres escalares sobre `ℤ` de H41,
no del cono general de una categoría derivada ni de módulos con torsión. La corrección de Bézout es
aritmética de Pell-3, no un juicio sobre la fuente. El manifiesto sella bytes, no semántica externa.
Nada decide fabricabilidad, periodicidad ni física.

## 48. H45: reducción lineal del Spectre, invariancia de norma, lema de los cinco en conos y Cassini de Pell-3 (2026-12-07)

H44 dejó `specM` invertible, con formas de Gram escaladas por la subsucesión par de Pell-3 y una
homotopía que transporta isomorfismos entre conos. H45 exprime la relación `specM² = 4specM − I`
hasta el final: reduce toda potencia a dos coeficientes consecutivos, prueba que la acción conserva
la norma ciclotómica y la forma bicuadrática, convierte los conos de H41 en una categoría, formula
el lema de los cinco constructivo y lee Cassini y la adición de Pell-3 como determinante y suma de
índices. El módulo nuevo es
`FormalizacionMonotile/Topologia/InvarianciaNormaSpectreCincoConoCassiniPellH45.lean` (554 líneas,
21 449 bytes, namespace `InvarianciaNormaSpectreCincoConoCassiniPellH45`).

**Reducción lineal.** Con `a_{n+1} − 2b_{n+1} = −b_n` (`parMu_a_sub_dos_b`) se elimina el término
`a_n` de la forma normal de H43:

```
potencia_spectre_lineal: potenciaM4 specM (n+1) = combinacionM4 (−(parMu n).2) ((parMu (n+1)).2),
potencia_spectre_lineal_forma / _explicito: lectura en la base de H43 y muestra decidible.
```

**Invariancia de la norma.** `actM4_potencia_specM` identifica la acción de `specM^n` con la
multiplicación por `μ^n` en `Z[ζ₁₂]`; `invariancia_norma_spectre` concluye `N(specM^n·v) = N(v)`.
Con `normaBicuadratica v = Q_H(v)² − 3Q_K(v)²`, `norma_bicuadratica_cuatro_norma` prueba
`Q_H² − 3Q_K² = 4N` y `invariancia_norma_bicuadratica_spectre` que también se conserva.

**Funtorialidad del cono.** `idCono` y `compCono` (identidad y composición grado a grado) satisfacen
`funtorialidad_cono_id_izq`, `funtorialidad_cono_id_der` y `funtorialidad_cono_asoc`: los conos de
un par de aplicaciones de cadena forman una categoría.

**Lema de los cinco constructivo.** `IsomorfismoCono F` empaqueta `psi0…psi3`, la preservación del
cero y las inversas bilaterales. `lema_cinco_cono_aciclico` transporta `ConoAciclico f` a
`ConoAciclico g`; `aciclicidad_conos_homotopicos` da la equivalencia para `f,g` homotópicas y
`lema_cinco_cono_cuasi_isomorfismo` hereda el cuasi-isomorfismo de H42.

**Cassini y suma de índices.** `cassini_determinante_pell3` prueba
`a_{n+2}a_n − a_{n+1}² = 3` y `b_{n+2}b_n − b_{n+1}² = −1`. De la adición `pell_adicion` se siguen
`suma_indices_b_pell3` (`b_{m+n+1} = b_{m+1}b_{n+1} − b_m b_n`),
`suma_indices_a_pell3` (`a_{m+n+1} = a_{m+1}a_n + 3b_{m+1}b_n`) y
`suma_indices_b_simetrica`; `suma_indices_explicito` es la muestra decidible.

**Verificador y manifiesto.** `--invariancia-norma-spectre-cinco` recalcula el bloque con
`_invariancia_norma_spectre_cinco_layout` (`26` comprobaciones de reducción lineal, `2 916` de norma
sobre `81` vectores hasta `n=8`, `52 488` de funtorialidad, `219` cadenas y `53 217` de isomorfismo
de conos, `26` de Cassini y `192` de suma de índices). `LAYOUT_H45_Z12.json` (13 399 bytes, sha256
`21b1aee0…08b50f5e`) guarda el payload re-sellado. `PUBLICACION_H45.json`
(`esquema = "publicacion-h45-v1"`) sella hito, conteos, axiomas, payload y hashes de 12 archivos.
En `homologia_z12.py`, `invariancia_norma_spectre_cinco_cono_cassini_pell()` repite las cuentas en
`--self-test`.

Garantías: (1) sin flags, la salida es byte a byte la de `193f12b` (`bad=0`, 125 comparaciones);
(2) el bloque se recalcula y coincide clave por clave; (3) las mutaciones dan RC 1; (4) el manifiesto
se audita entero.

**Cierre.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0 (**50 módulos,
692 teoremas**); `estado.py --verificar` RC 0 (85 artefactos); `homologia_z12.py --self-test` RC 0.
El certificado Lean reparte 26 teoremas en 11 sin axioma, 1 con `[propext]`, 3 con
`[propext, Quot.sound]` y 11 con los tres; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`.

**Lo que no se afirma.** La reducción lineal y la invariancia de norma son álgebra exacta sobre `ℤ`,
no estabilidad numérica ni espectro físico. La categoría de conos es la de los complejos libres
escalares sobre `ℤ` de H41, no una categoría derivada general ni módulos con torsión. El lema de
los cinco se prueba con inversas explícitas. Cassini y la suma de índices son aritmética de Pell-3.
El manifiesto sella bytes, no semántica externa; nada decide fabricabilidad, periodicidad ni física.

## 49. H46: ecuación cuadrática universal de `M_Spec^n`, polinomio característico, polarización, rotación de Puppe y álgebra de Pell-3 (2026-12-07)

H45 dejó la potencia `specM^n` escrita con dos coeficientes consecutivos y probó que la acción
conserva la norma ciclotómica y bicuadrática. H46 cierra la descripción algebraica de `specM^n` con
cuatro piezas nuevas: la ecuación cuadrática universal `X² − 2a_n X + I = 0`, el polinomio
característico `(t² − 2a_n t + 1)²` con su traza doble, la polarización del par de Gram
`(G_H, G_K)` y la rotación de Puppe `Cono(j) ≃ C[1]`; además completa el álgebra de Pell-3 con
multiplicación, diferencia y triple escala. El módulo nuevo es
`FormalizacionMonotile/Topologia/MinimoPotenciaSpectrePuppeConoPellH46.lean` (581 líneas, 22 937
bytes, namespace `MinimoPotenciaSpectrePuppeConoPellH46`).

**Ecuación cuadrática universal.** De `specM² = 4specM − I` y la forma normal de H43 se deduce
`X² − 2a_n X + I = 0` para `X = specM^n`, junto con
`specM^n = (a_n − 2b_n)·I + b_n·specM`:

```
cuadratica_potencia_spectre n,
combinacionM4_suma / _escala / _uno / _cero / _mul.
```

**Polinomio característico.** `polinomioPotencia a_n t` se define como el desarrollo
`t⁴ − 4a_n t³ + (4a_n² + 2)t² − 4a_n t + 1`; `polinomio_potencia_expansion` prueba que coincide con
`(t² − 2a_n t + 1)²`, `traza_potencia_doble` prueba `tr(specM^{2n}) = 8a_n² − 4 = 4a_{2n}` y
`caracteristico_potencia_spectre` reúne ambas lecturas.

**Polarización.** `formaCuadratica4_suma`, `_escala` y `_act_gram` preparan la linealidad de la
forma; `polarizacion_formas_potencia_spectre` prueba, para todo `n` y todo `v ∈ ℤ⁴`,

```
Q_H(specM^n v) = a_{2n} Q_H(v) + 3 b_{2n} Q_K(v),
Q_K(specM^n v) = b_{2n} Q_H(v) + a_{2n} Q_K(v).
```

**Rotación de Puppe.** Para la inclusión `j : D → Cono(f)` se define `Cono(j)` en grados `0..4`:

```
cjD1 ((y,x),w) = d₁^D y + f₀ x + w,
cjD2 ((y,x),w) = ((d₂^D y + f₁ x + w, −d₁^C x), −d₁^D w),
cjD3 (z,w)     = ((f₂ z + w, −d₂^C z), −d₂^D w),
cjD4 : PEmpty → ℤ × ℤ.
```

La proyección `π : Cono(j) → C[1]` es `puppePi0…puppePi3`, con `puppePi0 = 0`, `puppePi1 p = p.1.2`,
`puppePi2 p = p.1.2` y `puppePi3 p = p.1`. `cono_inclusion_cuadra` prueba que los diferenciales
cuadran; `pi_cono_inclusion_morfismo` que `π` conmuta con signo; `puppe_H0_trivial` que `H₀ = 0`;
`puppe_ciclo{1,2,3}_lift` y `puppe_borde{1,2,3}_lift` construyen los liftings e inversos explícitos
en grados `1, 2, 3`. `PuppeCuasi` empaqueta las cuatro condiciones y `puppe_cuasi_isomorfismo`
concluye `Cono(j) ≃ C[1]`. La definición se separó del teorema porque anidar cuatro conjunciones en
un campo desbordaba la elaboración.

**Álgebra de Pell-3.** `multiplicacion_pell3` prueba la adición de índices
(`a_{m+n} = a_m a_n + 3b_m b_n`, `b_{m+n} = a_m b_n + b_m a_n`), `diferencia_pell3` la resta para
`m ≤ n`, `triple_escala_pell3` las leyes `a_{3n} = 4a_n³ − 3a_n` y `b_{3n} = 12b_n³ + 3b_n`, y
`triple_escala_pell3_valores` fija `(26,15)` y `(1351,780)`.

**Verificador y manifiesto.** `--minimo-potencia-spectre-puppe` recalcula el bloque con
`_minimo_potencia_spectre_puppe_layout` (sin importar `homologia_z12`): `39` comprobaciones de la
ecuación cuadrática hasta `n=12`, `117` del polinomio y la traza, `1 458` de polarización sobre `81`
vectores hasta `n=8`, `219` cadenas y `27 717` comprobaciones de la rotación de Puppe, `200` de
multiplicación, `110` de diferencia y `20` de triple escala. `LAYOUT_H46_Z12.json` (13 329 bytes,
sha256 `4417755f…501630bf`) guarda el payload re-sellado. `PUBLICACION_H46.json`
(`esquema = "publicacion-h46-v1"`) sella hito, conteos, axiomas, payload y hashes de 12 archivos.
En `homologia_z12.py`, `minimo_potencia_spectre_puppe_cono_pell()` repite las cuentas en
`--self-test`.

Garantías: (1) sin flags, la salida es byte a byte la de `a39d251` (`bad=0`, 137 comparaciones);
(2) el bloque se recalcula y coincide clave por clave; (3) las mutaciones dan RC 1; (4) el manifiesto
se audita entero.

**Cierre.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0 (**51 módulos,
720 teoremas**); `estado.py --verificar` RC 0 (86 artefactos); `homologia_z12.py --self-test` RC 0.
El certificado Lean reparte 28 teoremas en 4 sin axioma, 0 con `[propext]`, 3 con
`[propext, Quot.sound]` y 21 con los tres; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0
`native_decide`.

**Lo que no se afirma.** La ecuación cuadrática, el polinomio característico y la polarización son
álgebra exacta sobre `ℤ`, no estabilidad numérica ni espectro físico. La rotación de Puppe se prueba
para complejos de cadenas libres escalares sobre `ℤ` de grados `0..3` con el modelo explícito
`cjD1…cjD4`, no en una categoría derivada general ni con módulos con torsión. La multiplicación,
diferencia y triple escala son aritmética de Pell-3. El manifiesto sella bytes y conteos, no
semántica externa; nada decide fabricabilidad, física ni periodicidad.

## 50. H47: generador hiperbólico `J = M_Spec − 2I`, potencias bilaterales, exactitud del cono y Catalan de Pell-3 (2026-12-07)

**Objetivo.** Pasar de la descripción polinómica de `specM^n` (H46) a la estructura de anillo del
generador hiperbólico, cerrar la equivalencia entre aciclicidad del cono y cuasi-isomorfismo, y
completar Catalan y divisibilidad de Pell-3.

**Generador.** `J_Spec = combinacionM4 (−2) 1 = M_Spec − 2I`, con `J_Spec_matriz`,
`cuadrado_generador_hiperbolico` (`J² = 3I`), `traza_generador_hiperbolico` (`tr J = 0`),
`determinante_generador_hiperbolico` (`det J = 9`) y `accion_generador_formas_GH_GK`
(`Jᵀ G_H J = 3G_H`, `Jᵀ G_K J = 3G_K`, `Jᵀ G_H + G_H J = 6G_K`, `Jᵀ G_K + G_K J = 2G_H`).
`combinacionJ u v = u I + v J` y `combinacionJ_mul` dan el anillo `ℤ[J]`, con
`combinacionJ_specM : combinacionJ 2 1 = specM` y `combinacionJ_generador : combinacionJ 0 1 = J_Spec`.

**Potencias bilaterales.** `inversaSpec = combinacionM4 4 (−1)` es `2I − J`
(`inversaSpec_forma`), inversa de `specM` (`inversa_spectre_bilateral`). Para todo `n`,
`potencia_specM_combinacionJ : M^n = a_n I + b_n J`, `potencia_inversa_combinacionJ :
M^{-n} = a_n I − b_n J`, `cosh_sinh_potencias` (`M^n ± M^{-n}`) y
`descomposicion_hiperbolica_bilateral` (productos inversos y trazas).

**Exactitud del cono.** `sucesion_exacta_larga_cono` enumera las seis equivalencias en `H₀,H₁,H₂`
de `D` y `C`; `ConoCuasi` las empaqueta; `aciclico_implica_cuasi` y `cuasi_implica_aciclico`
(recíproco constructivo) dan `cuasi_isomorfismo_ssi_cono_aciclico`.

**Catalan y divisibilidad.** `catalan_a_pell3 : a_{n−k}a_{n+k} − a_n² = 3b_k²` y
`catalan_b_pell3 : b_n² − b_{n−k}b_{n+k} = b_k²` para `k ≤ n`, con `catalan_ejemplos`.
`divisibilidad_b_pell3 : b_m | b_{km}`; `resto_a_doble_pell3 : a_k | a_{2k}+1` con
`a_{2k}+1 = 2a_k²`; `paso_divisibilidad_a_pell3 : a_k | a_m ⇒ a_k | a_{m+2k}`;
`divisibilidad_a_impar_pell3 : a_k | a_{(2q+1)k}`; `divisibilidad_ejemplos_h47`.

**Verificador y manifiesto.** `--generador-hiperbolico-spectre-exacta` recalcula el bloque con
`_generador_hiperbolico_spectre_exacta_layout` (sin importar `homologia_z12`): `10` comprobaciones
del generador, `90` de potencias bilaterales hasta `n=14`, `1 645` cadenas y `1 233 750`
comprobaciones de exactitud, `182` de Catalan hasta `n=12` y `130` de divisibilidad.
`LAYOUT_H47_Z12.json` (13 498 bytes, sha256 `a7fc70eb…00572d`) guarda el payload re-sellado.
`PUBLICACION_H47.json` (`esquema = "publicacion-h47-v1"`) sella hito, conteos, axiomas, payload y
hashes de 12 archivos. En `homologia_z12.py`,
`generador_hiperbolico_spectre_exacta_cono_catalan_pell()` repite las cuentas en `--self-test`.

Garantías: (1) sin flags, la salida es byte a byte la de `d36fb0b` (`bad=0`, 69 comparaciones);
(2) el bloque se recalcula y coincide clave por clave; (3) las mutaciones dan RC 1; (4) el manifiesto
se audita entero.

**Cierre.** `lake build` RC 0 (106 jobs) y 0 warnings; `indice_progresivo.py --verificar` RC 0
(**52 módulos, 755 teoremas**); `estado.py --verificar` RC 0 (87 artefactos);
`kernel_separacion_exacta.py --self-test` RC 0; `homologia_z12.py --self-test` RC 0. El certificado
Lean reparte 35 teoremas en 14 sin axioma, 2 con `[propext]`, 2 con `[propext, Quot.sound]` y 17 con
los tres; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`.

**Lo que no se afirma.** `J = M_Spec − 2I` y `ℤ[J]` son álgebra exacta sobre `ℤ`, no un generador
físico ni estabilidad numérica. La equivalencia «cono acíclico ⇔ cuasi-isomorfismo» se prueba para
aplicaciones de cadena escalares libres sobre `ℤ` en grados `0..3` con el modelo explícito de H42,
no en una categoría derivada general ni con torsión. Catalan y divisibilidad son aritmética de
Pell-3. El manifiesto sella bytes y conteos, no semántica externa; nada decide fabricabilidad,
física ni periodicidad.

## 51. H48: simetría generacional `M_Spec^{±n}`, escisión del cono y congruencias de Pell-3 (2026-12-07)

**Objetivo.** Explotar la simetría bilateral `M_Spec^{±n}` de H47 para descomponer las formas de
Gram, aislar la recurrencia generacional con coeficiente `14`, escindir el cono por retracción y
sección naturales, y cerrar puentes y congruencias de Pell-3.

**Polarización bilateral.** `gramM4_combinacionJ_GH : Q_H(u,v) = (u²+3v²)G_H + 6uv G_K` y
`gramM4_combinacionJ_GK : Q_K(u,v) = 2uv G_H + (u²+3v²)G_K`. Con `pell_duplicacion`,
`gramM4_potencia_GH/GK` y `gramM4_potencia_inversa_GH/GK` dan
`Q_H^{(±n)} = a_{2n}G_H ± 3b_{2n}G_K`, `Q_K^{(±n)} = ±b_{2n}G_H + a_{2n}G_K`; las cuatro
combinaciones `suma_gram_*_bilateral` y `diferencia_gram_*_bilateral` producen `2a_{2n}Q_H`,
`6b_{2n}G_K`, `2a_{2n}G_K`, `2b_{2n}G_H`.

**Recurrencia de generación.** `recurrencia_generacional_a/b : a_{2(n+2)} = 14a_{2(n+1)} − a_{2n}`,
`potencia_par_recurrencia_catorce : M^{2(n+2)} = 14M^{2(n+1)} − M^{2n}`; el polinomio
`caracteristicoJ t = det(tI − J)` verifica `caracteristicoJ_polinomio : (t²−3)²` y
`caracteristicoJ_expandido : t⁴ − 6t² + 9`.

**Escisión del cono.** `proyeccionD1/D2` y `seccionD1/D2 = inclusion1/2` dan
`retraccion_seccion_uno/dos`, `escision_componentes_uno/dos`,
`seccion_diferencial_uno/dos` y `esision_cono` (léase `escision_cono`), que empaqueta retracción,
sección, descomposición y compatibilidad con ambos diferenciales y conectores. `phi_proyeccion` y
`naturalidad_escision` transportan todo por el automorfismo de signo `Φ(α,β)`.

**Puentes y congruencias.** `puente_a_diferencia`, `puente_a_suma`, `identidad_producto_pell3`,
`determinante_pell3`, `a_indice_impar_doble`, `b_indice_impar_izquierda/derecha`;
`a_par_es_impar`, `a_impar_es_par`, `b_par_es_par`, `b_impar_es_impar`; `tres_no_dvd_a`,
`b_multiplo_de_tres`, `b_no_multiplo_tres_uno/dos`, `paridad_sistema`, `dos_dvd_b_iff` y
`tres_dvd_b_iff : 3 | b_n ⟺ 3 | n`.

**Verificador y manifiesto.** `--simetria-generacional-spectre-escision` recalcula el bloque con
`_simetria_generacional_spectre_escision_layout` (sin importar `homologia_z12`): `88`
comprobaciones bilaterales hasta `n=10`, `59` del característico/recurrencia, `1 645` cadenas y
`66 040` comprobaciones de escisión, `217` de puentes hasta `n=30` y `248` de congruencias.
`LAYOUT_H48_Z12.json` (13 585 bytes, sha256 `a6e4bb41…4c63521b`) guarda el payload re-sellado.
`PUBLICACION_H48.json` (`esquema = "publicacion-h48-v1"`) sella hito, conteos, axiomas, payload y
hashes de 12 archivos. En `homologia_z12.py`,
`simetria_generacional_spectre_escision_cono_congruencia_pell()` repite las cuentas en `--self-test`.

Garantías: (1) sin flags, la salida es byte a byte la de `e0ea0a8` (`bad=0`, 88 comparaciones: 22
layouts por defecto y 36 flags históricos sobre `LAYOUT_H12_77_Z12.json` y `LAYOUT_H47_Z12.json`); (2) el bloque se
recalcula y coincide clave por clave; (3) las mutaciones dan RC 1; (4) el manifiesto se audita
entero.

**Cierre.** `lake build` RC 0 (108 jobs) y 0 warnings; `indice_progresivo.py --verificar` RC 0
(**53 módulos, 798 teoremas**); `estado.py --verificar` RC 0 (88 artefactos);
`kernel_separacion_exacta.py --self-test` RC 0; `homologia_z12.py --self-test` RC 0. El certificado
Lean reparte 43 teoremas en 4 sin axioma, 2 con `[propext]`, 9 con `[propext, Quot.sound]` y 28 con
los tres; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`.

**Lo que no se afirma.** La polarización bilateral y la recurrencia `14` son álgebra exacta sobre
`ℤ`, no dinámica física ni estabilidad numérica. La escisión del cono se prueba para aplicaciones de
cadena escalares libres sobre `ℤ` en grados `0..3` con el modelo explícito de H42, no en una
categoría derivada general ni con torsión. Las congruencias son aritmética de Pell-3. El manifiesto
sella bytes y conteos, no semántica externa; nada decide fabricabilidad, física ni periodicidad.

## 52. H49: unidades de `ℤ[√3]`, descenso de Pell-3, Markov–Vieta y cono de la identidad (2026-12-07)

**Objetivo.** Cerrar la estructura multiplicativa de `ℤ[√3]`: producto y norma de pares, descenso
que clasifica las soluciones positivas de `x² − 3y² = 1`, invariantes de Markov y Vieta,
coprimalidad de `a_n` y `b_n`, divisibilidad fuerte en rango finito y el cono de la identidad como
eslabón base de la torre.

**Álgebra de pares.** `mulPar p q = (p.1q.1 + 3p.2q.2, p.1q.2 + p.2q.1)` y
`normaPar p = p.1² − 3p.2²` son conmutativos, asociativos, con neutro `(1,0)`; `normaPar_mul` da
`N(pq) = N(p)N(q)`. `muPar = (2,1)` cumple `normaPar_mu`, `normaPar_inversa`,
`mulPar_mu_inversa` y `mulPar_inversa_mu` con `inversaMuPar = (2,−1)`.
`parMu_mulPar : parMu m · parMu n = parMu (m+n)`, `potPar_mu : potPar muPar n = parMu n` y
`parMu_norma_multiplicativa : N(parMu(m+n)) = N(parMu m)N(parMu n)`.

**Descenso y clasificación.** `descensoPar (x,y) = (2x−3y, 2y−x) = (x,y)·μ⁻¹`.
`descenso_norma` conserva `x²−3y² = 1`; con `x > 0`, `y ≥ 1`, `descenso_fst_pos`,
`descenso_snd_nonneg` y `descenso_fst_lt` dan `0 < 2x−3y`, `0 ≤ 2y−x` y `2x−3y < x`.
`descenso_parMu : descensoPar (parMu(n+1)) = parMu n`. Por inducción fuerte en `x.toNat`,
`clasificacion_pell3 : ∀ x y, 0 < x → 0 ≤ y → x²−3y² = 1 → ∃ n, parMu n = (x,y)`; el caso `y = 0`
usa `Int.eq_one_of_mul_eq_one_right`. No se afirma nada para `y < 0`.

**Markov y Vieta.** `markov_a : a_n² + a_{n+1}² − 4a_na_{n+1} = −3` y
`markov_b : b_n² + b_{n+1}² − 4b_nb_{n+1} = 1`. `vieta_suma_a/b : u_n + u_{n+2} = 4u_{n+1}` y
`vieta_producto_a : a_na_{n+2} = a_{n+1}² + 3`, `vieta_producto_b : b_nb_{n+2} = b_{n+1}² − 1`.

**Coprimalidad y divisibilidad.** `gcd_pell3 : Int.gcd a_n b_n = 1`, porque el divisor común divide
a `a_n² − 3b_n² = 1`. `gcd_escalas_pell3_finito` certifica por `decide` los 169 pares
`0 ≤ m,n < 13`; `gcd_escalas_pell3_rango` lo expone como
`gcd(b_m,b_n) = b_{gcd(m,n)}` bajo esas cotas. **No** se postula la divisibilidad fuerte general.

**Cono de la identidad.** Sobre `complejoTrivial` (`d₁ = d₂ = 0`) y `identidadCadena`,
`cono_identidad_d1/d2/d3` calculan `p ↦ p.2`, `p ↦ (p.2,0)` y `x ↦ (x,0)`;
`cono_identidad_aciclico` prueba las cuatro condiciones de `ConoAciclico` e
`identidad_es_cuasi_iso` aplica la equivalencia de H42. `torre_conos_estable` empaqueta ambas.

**Verificador y manifiesto.** `--unidades-pell3-torre-conos-markov` recalcula el bloque con
`_unidades_pell3_torre_conos_markov_layout` (sin importar `homologia_z12`): `906` comprobaciones de
álgebra hasta `n=20` (462 productos, 444 normas), `42` de descenso (`x` hasta `130`, 5 soluciones),
`62` de Markov y `124` de Vieta hasta `n=30`, `41` de coprimalidad hasta `n=40`, `169` de
divisibilidad en rango `13` y `189` del cono de la identidad. `LAYOUT_H49_Z12.json` (13 364 bytes,
sha256 `d2d80483…5f496f57`) guarda el payload re-sellado. `PUBLICACION_H49.json`
(`esquema = "publicacion-h49-v1"`) sella hito, conteos, axiomas, payload y hashes de 12 archivos.
En `homologia_z12.py`, `unidades_pell3_torre_conos_markov()` repite las cuentas en `--self-test`.

Garantías: (1) sin flags, la salida es byte a byte la de `36b1eda` (`bad=0`, 91 comparaciones: 23
layouts por defecto y 34 flags históricos sobre `LAYOUT_H12_77_Z12.json` y
`LAYOUT_H48_Z12.json`);
(2) el bloque se recalcula y coincide clave por clave; (3) las mutaciones dan RC 1; (4) el
manifiesto se audita entero.

**Cierre.** `lake build` RC 0 (110 jobs) y 0 warnings; `indice_progresivo.py --verificar` RC 0
(**54 módulos, 841 teoremas**); `estado.py --verificar` RC 0 (89 artefactos);
`kernel_separacion_exacta.py --self-test` RC 0; `homologia_z12.py --self-test` RC 0. El certificado
Lean reparte 43 teoremas en 7 sin axioma, 10 con `[propext]`, 3 con `[propext, Quot.sound]` y 23 con
los tres; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`.

**Lo que no se afirma.** El álgebra de pares es aritmética exacta sobre `ℤ`, no análisis real. La
clasificación cubre `x > 0`, `y ≥ 0` y no enumera las unidades con `y < 0`. La divisibilidad fuerte
se limita al rango certificado `0 ≤ m,n < 13`. El cono de la identidad se prueba sobre el complejo
trivial explícito, no en una categoría derivada general. El manifiesto sella bytes y conteos, no
semántica externa; nada decide fabricabilidad, física ni periodicidad.

## 53. H50: cierre del ciclo H41–H50 — Pell-3 negativa, clasificación firmada, divisibilidad universal y cono general (2026-12-07)

**Objetivo.** Levantar los tres límites que H49 dejó escritos —la obstrucción `x²−3y² = −1`, la
clasificación de unidades sólo en el cuadrante positivo, la divisibilidad fuerte en rango finito y
el cono de la identidad— y cerrar el ciclo H41–H50.

**Pell-3 negativa.** `cuadrado_mod_tres : x² ≡ 0 ∨ x² ≡ 1 (mod 3)` se prueba con `Int.mul_emod`,
la cota y no negatividad del resto, y `omega`. `no_solucion_pell3_negativa : x² − 3y² ≠ −1` para
todo `x, y : Int`, porque la ecuación exigiría `x² ≡ 2 (mod 3)`.

**Clasificación total.** `aN n = |a_n|`, `bN n = |b_n|`, con `aN_cast` y `bN_cast`. H49 da
`(x.natAbs, y.natAbs) = parMu n`; `clasificacion_unidades_pell3` elige los signos de forma
independiente y concluye

```
(x,y) = (±a_n, ±b_n),   n ∈ ℕ,
```

con el mismo índice en ambas coordenadas.

**Simetría firmada.** `inversaSpec_act` y `actM4_potencia_inversaSpec` identifican
`±M_Spec^{±n}` con `combinacionJ (±a_n) (±b_n)`; `firmas_matriciales` y
`invariancia_norma_firmada` prueban `Q_H² − 3Q_K² = 4N` para todo `n` y todo `v : Z12`. La
identidad vale a la vez en la rama positiva (`actM4_potencia` de H43) y en la deflación
(`invariancia_norma_deflacion`).

**Divisibilidad fuerte universal.** `bN_adicion : b_{m+n} = a_m b_n + b_m a_n` da
`bN_dvd_mul : b_n | b_{q n}`. `gcd_pell3_nat : gcd(a_n,b_n) = 1` y
`gcd_mul_coprime_izq`/`coprime_aN_qn_bN` prueban `gcd(a_{q n}, b_n) = 1`; el paso euclídeo
`paso_euclides : gcd(b_{q n + r}, b_n) = gcd(b_r, b_n)` y `gcd_bN :
gcd(b_m,b_n) = b_{gcd(m,n)}` cierran la inducción de Euclides para **todo** `m, n : ℕ`.
`divisibilidad_fuerte_universal_b_pell3` añade `b_m | b_n` cuando `m | n`.

**Cono general.** `IsomorfismoCadena3` reúne las conmutaciones `∂₁ f₀ = g₀ ∂₁` y
`∂₂ f₁ = g₁ ∂₂`; `ContratacionCono3` empaqueta `s₀, s₁, s₂`, y `contratacion_aciclico` verifica
las ecuaciones de contracción. `contraS0/S1/S2` y `contratacion_de_iso` construyen la contracción
para todo isomorfismo de cadena, y `cono_contractil_general : ContratacionCono3 C D f` junto con
`cono_iso_aciclico : ConoAciclico (cono f)` concluyen que `Cone(f)` es acíclico sin restringir
`f` a la identidad.

**Verificador y manifiesto.** `--cierre-ciclo-h41-h50` recalcula el bloque con
`_cierre_ciclo_h41_h50_layout` (sin importar `homologia_z12`): `3722` comprobaciones de
obstrucción (tope `30`, residuos `{0,1}`), `24` de clasificación (tope `200`, 18 soluciones, 5
generaciones, 4 ramas), `7128` de simetría firmada (`n = 0..10`, 81 vectores), `961` de
divisibilidad (`0 ≤ m,n ≤ 30`) y `540` de contracción del cono sobre los cinco complejos del
corpus. En total `12 375` comprobaciones. `LAYOUT_H50_Z12.json` (13 117 bytes, sha256
`27f2549c…32f80558`) guarda el payload re-sellado; `PUBLICACION_H50.json`
(`esquema = "publicacion-h50-v1"`) sella hito, conteos, axiomas, payload y hashes de 12 archivos.
En `homologia_z12.py`, `cierre_ciclo_unidades_pell3_divisibilidad_cono()` repite las cuentas en
`--self-test`.

Garantías: (1) sin flags, la salida es byte a byte la de `301e46a` (`bad=0`); (2) el bloque se
recalcula y coincide clave por clave; (3) las mutaciones dan RC 1; (4) el manifiesto se audita
entero.

**Cierre.** `lake build` RC 0 (112 jobs) y 0 warnings; `indice_progresivo.py --verificar` RC 0
(**55 módulos, 868 teoremas**); `estado.py --verificar` RC 0 (90 artefactos);
`kernel_separacion_exacta.py --self-test` RC 0; `homologia_z12.py --self-test` RC 0. El certificado
Lean reparte 27 teoremas en 1 sin axioma, 3 con `[propext]`, 7 con `[propext, Quot.sound]` y 16 con
los tres; 0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`.

**Lo que no se afirma.** La aritmética es exacta sobre `ℤ`, no análisis real ni dinámica física. La
clasificación enumera unidades de Pell-3, no las de otros órdenes cuadráticos. La divisibilidad
fuerte se prueba para la sucesión `b_n` de Pell-3, no para sucesiones arbitrarias. La contracción
del cono es explícita para complejos escalares de tres términos sobre `ℤ`, no en una categoría
derivada general. El manifiesto sella bytes y conteos, no semántica externa; nada decide
fabricabilidad, física ni periodicidad.

## 54. H51: apertura del ciclo H51–H60 — aproximación diofántica óptima de `√3`, complejo equivariante y homotopía (2026-12-07)

**Objetivo.** Abrir el ciclo H51–H60 con tres pilares exactos e independientes: la optimalidad
diofántica de los convergentes de Pell-3, un complejo de cadenas `D12`-equivariante sobre
`ℤ[ζ₁₂]` y la invariancia homotópica de la homología.

**Aproximación diofántica.** Con `a_n + b_n√3 = (2+√3)^n`, `pell_adicion` y
`pell3_invariante_inflacion` dan `determinante_convergentes_pell3` y `salto_dos_pasos_pell3`:

```
a_n b_{n+1} − a_{n+1} b_n = 1,        a_n b_{n+2} − a_{n+2} b_n = 4.
```

El determinante `1` hace de dos convergentes consecutivos una base unimodular de `ℤ²`;
`descomposicion_bezout_convergentes` exhibe los coeficientes enteros que escriben cualquier
`(p,q)` en esa base. `tres_dvd_cuadrado` se prueba por residuos módulo `3` (`Nat.mul_mod`,
`Nat.mod_lt`, `omega`, `Nat.dvd_of_mod_eq_zero`), y el descenso infinito con `Nat.strongRecOn`
cierra `irracionalidad_nat : a² = 3b² ⇒ a = b = 0`; `irracionalidad_cuadratica_tres` lo traslada a
`ℤ` vía `Int.natAbs`. La forma norma es entera, así que `minimalidad_residuo_pell3` da
`|p²−3q²| ≥ 1` para todo residuo no nulo y `optimalidad_convergentes_pell3` añade la igualdad
`|a_n²−3b_n²| = 1` que alcanzan los convergentes.

**Complejo equivariante.** `algebraJ := combinacionJ 0 1`, con
`algebraJ_es_generador : algebraJ = J_Spec`. La acción `actJ := actM4 algebraJ` es aditiva y
compatible con el escalado (`actM4_add`, `actM4_escala`). Las diferenciales

```
dif1 (p,q) = p + q,        dif2 v = (v, −v)
```

son no nulas (`dif1_no_nulo`, `dif2_no_nulo`) y `dif1_dif2 : dif1 ∘ dif2 = 0`. Cada una es
equivariante (`dif1_equivariante`, `dif2_equivariante`), y
`combinacionM4_conmuta_mem_d12M` propaga la conmutación de `M_Spec` con las `24` simetrías de
`D12` a todo `uI + vM_Spec`; en particular `conmutatividad_algebra_J_D12` y
`equivariancia_cono_matricial_spectre` empaquetan la equivariancia completa.

**Homotopía.** Sobre el modelo `AplicacionCadena3`/`HomotopiaCadena3` de H44,
`homotopia_simetria` construye `−H : g ~ f`, y `homotopia_cuasi_adelante` propaga la propiedad de
cuasi-isomorfismo de `f` a `g` graduando las correcciones con `∂₁h₀` y `∂₂h₁`.
`equivalencia_homotopica_casi_isomorfismo` concluye la equivalencia exacta: representantes
homotópicos inducen la misma homología.

**Verificador y manifiesto.** `--aproximacion-diofantica-equivariancia-homotopia` recalcula el
bloque con `_aproximacion_diofantica_equivariancia_homotopia_layout` (sin importar
`homologia_z12`): `31` comprobaciones de determinante (tope `30`), `29` de salto (tope `28`), `810`
de Bezout (`n ≤ 9`, rango `4`), `3722` de irracionalidad (tope `30`, residuos `{0,1}`), `31` de
optimalidad, `269` de equivariancia (81 vectores, 24 matrices de `D12`) y `218 970` de homotopía
(1 645 cadenas). En total `223 862` comprobaciones. `LAYOUT_H51_Z12.json` (13 360 bytes, sha256
`e6a3831e…49775c52`) guarda el payload re-sellado; `PUBLICACION_H51.json`
(`esquema = "publicacion-h51-v1"`) sella hito, conteos, axiomas, payload y hashes de 12 archivos.
En `homologia_z12.py`, `aproximacion_diofantica_sqrt3_equivariancia_z12_homotopia()` repite las
cuentas en `--self-test`.

Garantías: (1) sin flags, la salida es byte a byte la de `2977309` (`bad=0`); (2) el bloque se
recalcula y coincide clave por clave; (3) las mutaciones dan RC 1; (4) el manifiesto se audita
entero.

**Cierre.** `lake build` RC 0 y 0 warnings; `indice_progresivo.py --verificar` RC 0 (**56 módulos,
892 teoremas**); `estado.py --verificar` RC 0 (91 artefactos); `kernel_separacion_exacta.py
--self-test` RC 0; `homologia_z12.py --self-test` RC 0. El certificado Lean reparte 24
declaraciones en 1 sin axioma, 2 con `[propext]`, 6 con `[propext, Quot.sound]` y 15 con los tres;
0 `sorry`, 0 `admit`, 0 `axiom` propio, 0 `native_decide`.

**Lo que no se afirma.** La optimalidad es la de la forma norma entera `|p²−3q²|`, no una cota
arquimediana de `|p/q − √3|`. El complejo es un modelo finito de tres términos sobre `ℤ[ζ₁₂]`; no
se invoca una categoría derivada general ni un espectro estable. La homotopía se formula para
complejos escalares de tres términos sobre `ℤ`. El manifiesto sella bytes y conteos, no semántica
externa; nada decide fabricabilidad, física ni periodicidad.

## 55. H52: la cotización racional de `√3` y la obstrucción de rango 4 (2026-12-07)

**Lo que se cerró.** `CotizacionPell3ConoMatricialH52.lean` (556 líneas, 36 teoremas) prueba:

1. **Cotización racional exacta.** `lo_n = (a c−1)/(b c)` con `c = a+b` y
   `hi_n = (a c'−1)/(b c')` con `c' = a+2b` cumplen `lo_n² < 3 < hi_n²` porque
   `3(bc)² − (ac−1)² = 2b²` y `(ac'−1)² − 3(bc')² = b²`; el ancho es
   `1/((a+b)(a+2b)) < 1/b²`. La prueba es entera y usa la recurrencia de Pell-3, no una
   aproximación.
2. **Rigidez del centralizador.** `centralizador_forma`: toda `M` que conmuta con `rotM` y `conjM`
   es `u I + v J`; `centralizador_libre` da unicidad. Con `cuadrado_forma` y `det_forma` se sigue
   `nilpotente_forma` (el único nilpotente es `0`) y `obstruccion_diferencial`: **no hay
   diferencial equivariante no nula de rango 4**.
3. **Cono matricial.** `dc1_dc2`, `dc2_dc3`, `dc_equivariantes` (para toda `g` que conmute con
   `F`), `dc_equivariantes_d12`, `dc_equivariantes_espectre`, y `cono_aciclico`: con inversa
   entera `G` de `F`, `d₁` es sobre, `ker d₁ = im d₂`, `ker d₂ = im d₃` y `d₃` es inyectiva.
   `cono_espectre_aciclico` lo instancia en `M_Spec` con `2I − J`.
4. **Naturalidad de la SES.** `ses_exacta_y_natural`: inclusión, proyección y sección son mapas de
   cadenas; el cuadrado `u F = F' v` conmuta con las tres diferenciales y con `i` y `p`.

**Lo que se midió y no se copió de H51.** La cotización de H51 era la optimalidad entera
`|a²−3b²|=1`; aquí se añade el **intervalo racional** con sus dos extremos y su ancho. El
centralizador de H42 probaba que `J` centraliza `D12`; aquí se prueba que **no hay nada más** y
que eso obstruye toda diferencial equivariante. El cono de H42/H47 era un modelo escalar de tres
términos; aquí es la **aplicación matricial** `F = uI+vJ` con sus diferenciales de bloques y su
aciclicidad por inversa explícita.

**Lo que se auditó fuera de Lean.** `scripts/cotizacion_pell3_cono_matricial_h52.py` recalcula
409 873 comprobaciones con `int` y `Fraction` (3 963 / 1 237 / 295 323 / 109 350) y `--self-test`
exige tres mutaciones detectadas. El verificador B2B reproduce el mismo payload de forma
independiente y coincide bloque a bloque; `LAYOUT_H52_Z12.json` (sha256 `41a9e788…`) lo sella.

**Lo que queda abierto, dicho sin maquillar.** (a) La dimensión `2` sobre `Q` se decide con
eliminación gaussiana en Python; en Lean la rigidez es entrada a entrada sobre `ℤ`. (b) La
aciclicidad requiere inversa entera; `det ≠ 0` racional no se formaliza. (c) El anidamiento de las
cotizaciones se comprueba en Python, no en Lean. (d) El cono es de complejos triviales: no se
invoca una categoría derivada. Ninguna de las cuatro es deuda nueva de `pairOK` ni de geometría;
son los límites del modelo, y están escritos en el módulo.

**Siguiente acto.** H53 puede atacar el paso que H52 deja medido: sustituir la inversa entera por
un criterio de invertibilidad sobre `Q` (determinante y adjunta), o llevar la cotización racional
al anidamiento formalizado. La primera cierra la aciclicidad para toda `F` no singular; la segunda
es la que un analista numérico reconoce como «intervalo certificado».

## 56. H53: rango 8, variedad nilpotente y conos homotópicos (2026-12-07)

**Lo que se cerró.** `EndomorfismosD12Rango8AproximacionConoHomotopicoH53.lean` (546 líneas, 30
teoremas) prueba cuatro bloques encadenados:

* `clasificacion_centralizador_rango8`: toda `T = [[A,B],[C,E]]` que conmuta con `diag(g,g)`
  para `rotM` y `conjM` tiene sus cuatro bloques en `ℤ[J]`, con coeficientes únicos
  (`coeficientes_unicos`). La prueba descompone la conmutación bloque a bloque y reutiliza la
  rigidez de rango 4 de H52.
* `identidad_cayley_hamilton_rango8`: para bloques en `ℤ[J]`, `T² − (A+E)T + (AE−BC)I₈ = 0`. La
  identidad se reduce a coeficientes con `combinacionJ_mul`; no se invoca `ring` ni dimensión.
* `familiaNilpotente_cuadrado` y `familiaNilpotente_no_nula`: `D(u,v)² = 0` para todo `(u,v)` y
  `D(u,v) ≠ 0` fuera del origen. `familiaNilpotente_conmuta_d12` y
  `familiaNilpotente_conmuta_espectre` dan la equivariancia bajo `D12`, `M_Spec^{±n}` y su inversa.
  Es la contraprueba exacta de la obstrucción de rango 4: el fenómeno nilpotente empieza en rango 8.
* `ventana_crecimiento_pell3`, `determinante_nulo_multiplo` y `separacion_denominadores_menores`:
  `3 b_{n+1} < b_{n+2} < 4 b_{n+1}` desde `n ≥ 1`; `p b_n − q a_n = 0` si y sólo si `(p,q)` es un
  múltiplo entero de `(a_n,b_n)`; para `1 ≤ q < b_{n+1}` y `q` no múltiplo de `b_n`, el valor
  absoluto del determinante es al menos `1`. `identidad_residuo_pell3` y `no_mejora_residuo_pell3`
  cierran la no-mejora del residuo unitario.
* `PsiCono_inverso_bilateral`, `PsiCono_conserva_inclusion` y `PsiCono_conserva_proyeccion`: la
  homotopía `h : f ~ g` induce `Ψ_h(y,x) = (y + h₀x, x)`, con inverso bilateral `Ψ_{−h}` que fija
  la inclusión y la proyección del cono.

**Una corrección explícita al enunciado.** La separación no puede exigir sólo
`(p,q) ≠ (a_n,b_n)`: `(2a_n, 2b_n)` también anula el determinante y `2 b_n < b_{n+1}`. El teorema
formalizado excluye **todos** los múltiplos, y el auditor comprueba el contraejemplo; la versión
literal habría sido falsa.

**Lo que se auditó fuera de Lean.** `homologia_z12.py` recalcula 370 262 comprobaciones con `int`
puro (2 054 de rango 8, 1 666 de la variedad nilpotente, 198 542 de Pell-3 y 168 000 de conos) y
`--self-test` exige el payload exacto. El verificador B2B reproduce el mismo payload de forma
independiente y coincide byte a byte; `LAYOUT_H53_Z12.json` (sha256 `7c88d651…`) lo sella.

**Lo que queda abierto, dicho sin maquillar.** (a) La cota superior de crecimiento falla por
igualdad en `n = 0`; el teorema lo declara con `1 ≤ n`. (b) La dimensión `8` es `4 × 2` sobre `Q`
medida en Python, no una noción formalizada. (c) Cayley–Hamilton se prueba para bloques en `ℤ[J]`,
que es el caso de la clasificación, no para bloques arbitrarios. (d) El isomorfismo de conos usa
complejos escalares de tres términos; no se invoca una categoría derivada. Ninguna es deuda
nueva de `pairOK` ni de geometría.

**Siguiente acto.** H54 puede cerrar la aciclicidad para toda `F` no singular con determinante y
adjunta sobre `Q`, o formalizar el anidamiento de las cotizaciones racionales de H52/H53.

## 57. H54: ocho grados de libertad, cono nilpotente y ventana bilateral de `√3` (2026-12-07)

H54 cierra la estructura algebraica que H53 dejó abierta. El centralizador de `diag(g, g)` en
`M₈(ℤ)` es `M₂(ℤ[J])`: ocho coordenadas enteras, inyectivas (rango `8` de la matriz `64 × 8`).
La nilpotencia `T² = 0` equivale a `tr_J(T) = 0` y `det_J(T) = 0`, y a las cuatro ecuaciones
`g = −a`, `h = −b`, `a² + 3b² + ce + 3df = 0`, `2ab + cf + de = 0`; Lean prueba la cadena completa
para cualesquiera ocho enteros y Python la contrasta en las `6 561` coordenadas de `[−1, 1]⁸`.

El determinante relativo `det_J = AE − BC` es multiplicativo y el determinante entero `8 × 8`
satisface `det_{ℤ⁸}(T) = (u² − 3v²)²` cuando `det_J(T) = u + vJ`. El cuadrado es la norma desde
`ℚ(ζ₁₂)` (rango `4`), no la norma de `ℤ[√3]`; se comprueba con `100` muestras y el determinante
`8 × 8` por Bareiss. La ventana de `√3` añade `a_n² − 3b_n² = 1`, `3b_n² < a_n²`, monotonía de las
dos cotas y contracción `12 a_n b_n < a_{n+1}b_{n+1}` para `n ≥ 1`.

El cono de rango 8 usa `A = D(u, v)`, `C = D`, `d₁ = A`, `d₂ = 0`, `F = (A, A, 0)`, `G = 0`,
`h₀ = I`; `Ψ_h(y, x) = (y + x, x)` es de cadena, tiene inverso bilateral, fija inclusión y
proyección y conmuta con las `24` simetrías de `D12`. El auditor recorre `12 000` testigos
(`84 000` comprobaciones) y el total B2B asciende a `97 539`.

El manifiesto vivo pasa a `PUBLICACION_H54.json` (`esquema = "publicacion-h54-v1"`): 59 módulos,
1 001 teoremas y 95 artefactos. `LAYOUT_H54_Z12.json` (13 252 bytes, sha256 `14ee57bc…`) re-sella
el parche de 77 fichas y 1 001 vértices. `lake build` compila 120 jobs sin warnings; los 43
teoremas de H54 no usan `sorry`, `admit`, `axiom` propio ni `native_decide`.

**Límites declarados.** La identidad del determinante `8 × 8` no se formaliza en Lean (requeriría
un determinante explícito y su multiplicatividad). La caja `[−1, 1]⁸` del auditor es una muestra
exhaustiva local, no una prueba de todo `ℤ⁸`; la equivalencia algebraica sí es un teorema. El
modelo de conos es el de tres términos con `d₂ = 0`, sin categoría derivada general. H54 no añade
geometría: el layout es el mismo parche de referencia.

## 58. H55: escisión `T₂ ⊕ T₂`, complejo de cuatro términos y umbral de separación (2026-12-08)

H55 responde la pregunta que H54 dejó implícita: por qué el rango es `8`. El bloque es
`T₂ = [[u, 3v], [v, u]]`, el generador `J` se escinde como `Q⁻¹JQ = diag(B, B)` con `B = [[0,3],[1,0]]`
y cambio de base entero `t = (x₀−x₂, −x₃, x₁+2x₃, x₂)` de inverso
`x = (t₀+t₃, 2t₁+t₂, t₃, −t₁)`. Lean prueba la intertwinación, las dos inversas laterales, la
conservación del cero y de la nilpotencia, y la factorización `det₈ = (u² − 3v²)²`.

El complejo de cuatro términos `D = D₁ ⊕ D₂ ⊕ D₃` con `D₂ ≠ 0` conserva `d² = 0`, no se anula
sobre la familia nilpotente y conmuta con las `24` simetrías de `D₁₂`. El auditor recorre `4`
familias, `400` testigos y `1 700` comprobaciones.

La ventana de Pell-3 necesita umbral: para `H + K√3 > 0` el signo se conserva desde `n ≥ −K + 1`.
El enunciado sin umbral es falso y queda registrado con `(H, K) = (2, −1)`, donde `n = 0` da `−1`
y `n = 1` da `0`. La separación se audita con `8` funcionales, ventana `12`, `3` umbrales, `2`
contraejemplos y `820` pares geométricos: `4 339` comprobaciones, más `300` de escisión y `2 125`
del payload B2B. La homología H55 totaliza `6 764`.

El manifiesto vivo pasa a `PUBLICACION_H55.json` (`esquema = "publicacion-h55-v1"`): 60 módulos,
1 027 teoremas y 96 artefactos. `LAYOUT_H55_Z12.json` (13 090 bytes, sha256 `6ad240d0…`) re-sella
el parche de 77 fichas, 1 001 vértices y 5 852 pares. `lake build` compila 122 jobs sin warnings;
los 26 teoremas de H55 no usan `sorry`, `admit`, `axiom` propio ni `native_decide`.

**Límites declarados.** La invariancia del determinante bajo cambio de base unimodular queda fuera
de Lean (sin Mathlib no hay determinantes); se verifica en Python con Bareiss sobre `40` muestras.
El umbral es suficiente y exacto para la ventana probada, no clasifica todos los `(H, K)`. El
complejo es el modelo mínimo con `D₂ ≠ 0`, sin categoría derivada. H55 no añade geometría.

## 59. H56: clasificación completa de la ventana `(H, K)` y equivariancia bajo la unidad fundamental (2026-12-08)

H56 cierra el límite que H55 había declarado: el umbral `n ≥ −K + 1` era suficiente, no una
clasificación. La pieza estructural es que `μ = 2 + √3` **desplaza el índice**:
`eval (μ(H,K)) n = eval (H,K) (n+1)`, e iterando `eval (μ^k(H,K)) n = eval (H,K) (n+k)`, con la
norma `H² − 3K²` conservada. La ventana entera es una sola órbita; el contraejemplo `(2,−1)` de
H55 es la preimagen de `(1,0)`, no una excepción.

El criterio exacto de signo es `0 < H b_n + K a_n ⇔ (−K) a_n < H b_n`, y el cociente de
convergentes es estrictamente decreciente porque la diferencia entera vale exactamente la norma de
Pell, `a_n b_{n+1} − a_{n+1} b_n = 1`. De ahí que los índices malos formen un prefijo inicial y
que el cambio de régimen ocurra antes de `−K + 1`. La propagación se prueba sin divisiones con
`eval(n+1) = 2·eval(n) + evalInf(n)` y `evalInf > 0` de `separacion_inferior` (H55).

El auditor `scripts/ventana_pell3_h56.py --verificar` recorre `2 114` funcionales (`H ≤ 60`,
`|K| ≤ 40`, `H² − 3K² > 0`, `n ≤ 70`) con enteros puros: `385 582` comprobaciones, `0` fallos,
`CONFIRMADA`. El peor primer índice bueno en la rejilla es `4` en `(26,−15)`, frente al `16` que
predice la cota lineal de H55; `1 087` de `2 114` pares tienen prefijo malo no vacío.

El manifiesto vivo pasa a `PUBLICACION_H56.json` (`esquema = "publicacion-h56-v1"`): 61 módulos,
`1 044` teoremas, `PUBLICACION_H56.json` sella el hito. El módulo
`VentanaPell3ClasificacionOrbitaUnidadH56.lean` registra 17 teoremas, 0 `sorry`, 0
`native_decide`; `lake build` compila 124 jobs sin warnings.

**Límites declarados.** La invariancia del determinante bajo cambio de base sigue fuera de Lean
(`grind` de 32 variables: 3m51s, medida y no comprada). La cota `−K + 1` es correcta pero holgada;
no se sustituye por `O(log)` en este hito. El complejo de cuatro términos sigue siendo el modelo
mínimo, sin cohomología explícita.

## 60. H57: la órbita de `μ` lee las dos evaluaciones, fórmula de adición y descenso al cono (2026-12-08)

H57 responde qué calcula la órbita de H56: sus dos coordenadas **son** las dos evaluaciones del
funcional original, `muIter k (H,K) = (evalInf H K k, eval H K k)`. De ahí salen tres leyes sin
álgebra lineal ni divisiones.

**Fórmula de adición.** `eval (n+k) = evalInf k · b_n + eval k · a_n`: la ley `μ^(n+k) = μ^n μ^k`
de `ℤ[√3]` escrita como emparejamiento, sin multiplicar unidades.

**Autodualidad.** El funcional avanza por `M = [[2,3],[1,2]]` y el convergente por `Mᵀ`, y el
emparejamiento es invariante: `emparejamiento (μ(H,K)) v = emparejamiento (H,K) (μAdj v)`. La
evaluación es `emparejamiento (H,K) (vecConvergente n)`, así que la ventana de H55–H56 es un caso
de la adjunción de Mordell.

**Descenso al cono.** El signo de `eval` es el signo de la coordenada `K` de la órbita
(`signo_orbita`); y en cuanto `eval` es positivo, la órbita tiene **ambas** coordenadas positivas
(`cono_descendido`), porque `evalInf > 0` por `separacion_inferior`. Como el umbral de H55 da un
testigo en `n = −K + 1`, el descenso termina con cota explícita (`entrada_al_cono`). Con
`ya_en_el_cono` para `K ≥ 0`, ésta es la forma canónica del algoritmo de descenso euclídeo de
`ℤ[√3]` sobre la ventana.

El auditor `scripts/autodualidad_pell3_h57.py --verificar` recorre los mismos `2 114` funcionales
con `n ≤ 40`: `1 271 367` comprobaciones, `0` fallos, `CONFIRMADA`. Profundidad máxima `4` en
`(26,−15)`; profundidad media `0.596`; `2 114` de `2 114` pares donde la profundidad coincide con
el primer `K > 0` de la órbita, y `1 087` con prefijo malo no vacío.

El manifiesto vivo pasa a `PUBLICACION_H57.json` (`esquema = "publicacion-h57-v1"`): 62 módulos,
`1 060` teoremas y `100` artefactos. El módulo
`AutodualidadVentanaPell3DescensoConoH57.lean` registra 16 teoremas, 0 `sorry`, 0
`native_decide`; `lake build` compila 126 jobs sin warnings.

**Límites declarados.** El determinante bajo cambio de base unimodular sigue sin formalizarse; la
cohomología explícita `H¹ = ker D₂ / im D₁`, `H² = ker D₃ / im D₂` sigue abierta; la cota `−K + 1`
es correcta pero holgada. El manifiesto de H56 es una instantánea y su auditor de publicación
rechaza al avanzar el índice a 62 módulos, como estaba documentado.

## 61. H58: bisección exacta de `K`, cota exponencial y contracción del complejo (2026-12-08)

H58 cierra dos deudas de H57 con aritmética entera. Primero, el descenso de `K` no sólo es
monótono: mientras sigue negativo, se corta al menos a la mitad,
`2|K_{k+1}| ≤ |K_k| − 1` (`biseccion_paso_negativo`), con una prueba diofántica de cuatro líneas
(`4H² ≤ 9K²` contra `12K² < 4H²`). La frontera `H + 2K = 0` se caracteriza aparte: allí
`H = 2(−K)` y `μ²(H,K) = (2(−K),−K)` ya es positivo (`caracterizacion_cero_orbita`). Encadenando
la bisección sale la cota exponencial `2^d > −K ⇒ ∃k ≤ d+1, K_k > 0`
(`cota_exponencial_profundidad`), muy por debajo del `−K + 1` de H55.

Segundo, el complejo de cuatro términos de H55 admite una contracción explícita. Con
`D = [[uvJ, u²I],[−3v²I, −uvJ]]` y `S = [[0,−I],[I,0]]` en `M₂(ℤ[J_Spec])`, se prueba
`D S + S D = (u²+3v²) I₈`, que da los dos eslabones `D₂S₁+S₀D₁` y `D₃S₂+S₁D₂` con
`S₀ = S₁ = S₂ = S`. El escalar `c = u²+3v²` es positivo fuera del origen, y `S` conmuta con
`diag(g,g)` para toda `g`, en particular con `D12` y con `diag(±M_Spec^{±n}, ±M_Spec^{±n})`.

El auditor `scripts/biseccion_pell3_contraccion_h58.py --verificar` recorre los `2 114`
funcionales y `48` pares `(u,v)`: `6 770` comprobaciones, `0` fallos, `CONFIRMADA`. Bisección con
`0` violaciones; profundidad no negativa máxima `3` y positiva máxima `4`, ambas en `(26,−15)`;
un solo par (`(2,−1)`) necesita el paso extra de la frontera; `30` pares frontera verificados.
La evidencia `EVIDENCIA_BISECCION_PELL3_H58.json` es determinista.

El manifiesto vivo pasa a `PUBLICACION_H58.json` (`esquema = "publicacion-h58-v1"`): 63 módulos,
`1 077` teoremas y `102` artefactos. El módulo
`BiseccionProfundidadPell3ContraccionComplejo4H58.lean` registra 17 teoremas, 0 `sorry`, 0
`native_decide`; `lake build` compila 128 jobs sin warnings.

**Límites declarados.** La cohomología explícita del complejo sigue abierta: H58 da la contracción,
no la descomposición. La contracción se construye para el caso `d₁ = d₂ = d₃ = D` propio de H55;
una cadena con diferenciales distintas pediría tres `S_i` no iguales. El manifiesto de H57 es una
instantánea y su auditor de publicación rechaza al avanzar el índice a 63 módulos, como estaba
documentado.

## 62. H59: rapidez entera de Pell-3, factor tres y cierre nilpotente de la homología media (2026-12-08)

H59 cierra en un solo enunciado las tres deudas de H56–H58. Primero, el signo de la evaluación ya
no necesita cocientes ni logaritmos: con `K < 0` y el funcional en el cono,
`0 ≤ eval H K k ⇔ K² ≤ (H²−3K²) b_k²`, y lo análogo estricto (`rapidez_no_negativa`,
`rapidez_positiva`). La prueba es `(−K)a_k ≤ H b_k`, ambos lados no negativos, y `a_k²−3b_k²=1`.

Segundo, mientras el paso sigue negativo el descenso se acelera de factor `2` a factor `3`:
`K_{k+1} < 0 ⇒ 3|K_{k+1}| ≤ |K_k| − 1` (`factor_tres_paso_negativo`), sin casos pequeños
(`9H² > 25K²`). La raya extremal `(a_n,−b_n)` prueba que la cota es exacta: vale `−1`, `0`, `+1`
en `n−1`, `n`, `n+1` (`ley_raya_unidades`), y satura la caja `H ≤ a_n ⇒ K_n ≥ 0`
(`caja_no_negativa`, `caja_positiva`, `caja_siguiente_positivo`).

Tercero, la contracción `S` de H58 aniquila la homología media: si `D X = 0` entonces
`D(S X) = (u²+3v²) X` (`aniquilacion_ciclo_por_c`), que en `c = 1` es la exactitud entera
`D(S X) = X` (`exactitud_entera_c_uno`). La rotación de Wick `T = D + cS` cierra nilpotente,
`T² = 0` (`cierre_nilpotente_rotacion_wick`), porque `S² = −I₈` (`rotacion_cuadrado`),
`D² = 0` y `{D,S} = cI`; y conmuta con `diag(g,g)` para las `24` simetrías de `D12`
(`rotacion_wick_conmuta_d12`). Las identidades de `mulM8` que faltaban (asociatividad,
distributividad, escalado, identidad y cero) se prueban por bloques.

El auditor `scripts/rapidez_pell3_torsion_h59.py --verificar` recorre los `2 114` funcionales
(`1 027` con `K < 0`), los `134` pasos que siguen negativos y los `48` pares `(u,v)`;
`139 975` comprobaciones, `0` fallos, `CONFIRMADA`. La profundidad no negativa máxima es `3` en
la rejilla `H ≤ 60` (testigo `(26,−15)`) y `4` en la extendida `H ≤ 100` (testigo
`(97,−56) = μ⁴(1,0)`). La evidencia `EVIDENCIA_RAPIDEZ_PELL3_H59.json` es determinista.

El manifiesto vivo pasa a `PUBLICACION_H59.json` (`esquema = "publicacion-h59-v1"`): 64 módulos,
`1 108` teoremas y `104` artefactos. El módulo
`RapidezPell3TorsionMediaCierreNilpotenteH59.lean` registra 31 teoremas, 0 `sorry`, 0
`native_decide`; `lake build` compila 130 jobs, con el único warning preexistente de
`CotizacionPell3ConoMatricialH52.lean:502`.

**Límites declarados.** La cohomología explícita del complejo sigue abierta: H59 anula la
homología media sobre ciclos de la familia, no descompone el complejo. El factor `3` es una cota
inferior, no la velocidad óptima. La rotación de Wick se prueba para `familiaNilpotente u v` con
`c = u²+3v²`. Los manifiestos H56–H58 son instantáneas y sus auditores rechazan por conteo al
avanzar el índice, como estaba documentado.

## 63. H60: giro de Wick, norma de Eisenstein y ley extremal de la fracción continua (2026-12-08)

H60 completa la lectura de la profundidad que H59 dejó en forma de evaluación. El tramo A prueba
que el giro de Wick `(a,c) = (u+v, v−u)` transporta la forma de Eisenstein `Q a c = a²+ac+c²` a la
norma de `Z[√−3]`: `Q (u+v) (v−u) = u²+3v²` (`Q_wick`). Con ello la contracción de H58 deja de
ser un escalar huérfano: `D S + S D = (u²+3v²) I₈` (`contraccion_D_S_wick`). La misma norma
clasifica las unidades —dos de norma `1`, seis de norma `4`— y nunca vale `2 mod 4`
(`c_no_es_dos_mod_cuatro`, `unidades_norma_uno`, `unidades_norma_cuatro`).

El tramo B define `EsProfundidad H K n` como `0 ≤ eval H K n` con todos los índices anteriores
negativos, y prueba que equivale a la desigualdad de razones `(−K)a_n ≤ H b_n`
(`eval_nonneg_iff_ratio_general`, `profundidad_es_ratio`). La evaluación es homogénea de grado uno,
así que una homotecia positiva no mueve la profundidad (`profundidad_invariante_escala`). La caja
`H ≥ a_n` de H59 es suficiente pero no necesaria: con `K = −1` y `H = a_{m+3}` la profundidad es
`1` y la holgura `H − a_1` crece sin cota (`holgura_no_acotada`).

El tramo C prueba la ley extremal: si `n > 0` es la profundidad, entonces `a_n ≤ H` y `b_n ≤ −K`
(`profundidad_extrema`). La prueba es álgebra lineal sobre `Z[√3]`: con `X = eval n ≥ 0` e
`Y = eval (n−1) ≤ −1`, las identidades `b_n Y − b_{n−1} X = K` y `a_{n−1} X − a_n Y = H` dan las
dos cotas. La profundidad es única (`profundidad_unica`) y la raya `(a_N, −b_N)` la realiza en
`n = N` (`raya_profundidad`), saturando la rejilla exactamente hasta `k = N`
(`raya_satura_rejilla`).

El auditor `scripts/fraccion_continua_pell3_eisenstein_h60.py --verificar` recorre `169` pares de
Wick, `14 641` residuos, `2 340` funcionales (`968` con profundidad, máximo `3`, testigo
`(26,−15)`), `4 013` cotas extremales y `200` saturaciones de raya; `40 588` comprobaciones, `0`
fallos, `CONFIRMADA`. La evidencia `EVIDENCIA_FRACCION_CONTINUA_PELL3_H60.json` es determinista.

El manifiesto vivo pasa a `PUBLICACION_H60.json` (`esquema = "publicacion-h60-v1"`): 65 módulos,
`1 125` teoremas y `106` artefactos. El módulo
`FraccionContinuaPell3WickEisensteinH60.lean` registra 38 teoremas, 0 `sorry`, 0
`native_decide`; `lake build` compila 132 jobs, con el único warning preexistente de
`CotizacionPell3ConoMatricialH52.lean:502`.

**Límites declarados.** La ley extremal se prueba para `n > 0`; el caso `n = 0` no tiene índice
anterior. La saturación de la rejilla es un enunciado sobre la raya de unidades, no una
clasificación de todos los funcionales que saturan hasta `N`. La identificación con `Z[√−3]` es
algebraica: no se construye el anillo de enteros de Eisenstein ni se prueba su número de clase.
Los manifiestos H56–H59 son instantáneas y sus auditores rechazan por conteo al avanzar el índice,
como estaba documentado.

**Corrección (H61).** La norma `u² + 3v²` es la del orden de conductor 2 `Z[√−3]`, no la de los
enteros de Eisenstein `Z[ω]` (`a² + ac + c²`); el puente es `4(a² + ac + c²) = (2a + c)² + 3c²`.
Las dos unidades y los seis elementos de norma `4` son los del orden: `Z[ω]` tiene seis unidades.
La frase «la norma de un entero de Eisenstein» del párrafo anterior debe leerse como «la norma de
un elemento de `Z[√−3]`».

## 64. H61: teoría efectiva de la profundidad — cruce único, escala logarítmica y totalidad (2026-12-08)

H61 cierra los dos huecos que H60 dejó abiertos, uno declarado (`n = 0`) y otro no: la escala de
la profundidad. El tramo A prueba que el signo de la evaluación tiene un solo cruce
(`eval_nonneg_de_menores`, `eval_neg_de_menores`), de donde salen la ley local de dos evaluaciones
(`profundidad_local_succ`), la ley de paso por `mu` (`profundidad_paso`) y la dicotomía total
`n = 0 ⟺ 0 ≤ K` (`profundidad_cero`, `profundidad_dicotomia`). El tramo B cambia la escala: como
`a_{n+1} = 2a_n + 3b_n ≥ 2a_n`, vale `2^n ≤ a_n` (`parMu_a_ge_dos_pow`) y por la caja de H60
`2^n ≤ H` (`profundidad_dos_pow_le`). La cota lineal `n ≤ H` de H60 era exponencialmente holgada:
en la raya `N = 24`, `H = 26 650 854 921 601` para profundidad `24`, un factor `1 110 452 288 400`.
El factor `3` es la constante entera óptima: `3(2|K| − H) ≤ |K|` se prueba sólo con `H > 0` y
`H² > 3K²` (`factor_tres_universal`) y toda `c ≥ 4` falla con el mismo testigo `(26, −15)`
(`factor_grande_no_universal`). El tramo C prueba la existencia bajo el cono por inducción fuerte
sobre el umbral de Pell (`existe_profundidad_acotada`, `existe_profundidad`), la necesidad del cono
(fuera de él la evaluación tiende a `−∞`), y que saturar la rejilla es saturar en el último índice
(`saturacion_iff_extremo`). El testigo `(8, −4)` separa saturación de profundidad
(`saturacion_no_implica_profundidad`).

El auditor `scripts/profundidad_efectiva_pell3_h61.py --verificar` recorre `103 797` pares del cono
(`1 ≤ H ≤ 600`, `−600 ≤ K ≤ −1`), todos con profundidad, distribución
`{1: 90 000, 2: 12 771, 3: 960, 4: 63, 5: 3}` y máximo `5` en `(362, −209)`; `518 985` cruces,
`430 080` leyes locales, `430 080` leyes de paso, `9 720` dicotomías, `103 797` cotas
logarítmicas, `23 210` factor `3`, `8 384` existencias y `10 268` no existencias fuera del cono,
`87 480` saturaciones y `24` rayas; `1 840 660` comprobaciones, `0` fallos, `CONFIRMADA`.

El manifiesto vivo pasa a `PUBLICACION_H61.json` (`esquema = "publicacion-h61-v1"`): 66 módulos,
`1 142` teoremas y `108` artefactos. El módulo `ProfundidadEfectivaPell3H61.lean` registra 17
teoremas, 0 `sorry`, 0 `native_decide`; `lake build` compila 134 jobs, con el único warning
preexistente de `CotizacionPell3ConoMatricialH52.lean:502`.

**Límites declarados.** La búsqueda binaria en `O(log log H)` no se formaliza como programa: se
prueban las leyes, no el algoritmo. No hay asintótica de la profundidad máxima en `H`. `Z[√−3]`
sigue sin construirse como anillo. El cruce único se prueba con `K < 0`; para `K ≥ 0` la
profundidad es `0`.

## 65. H62: anillo de conductor 2 y profundidad en `O(log log H)` (2026-12-08)

H62 cierra las dos tareas que H61 declaró abiertas: el algoritmo y el anillo. El tramo A construye
`Z[√−3]` como subanillo de índice 2 de `Z[ω]` (`ω² = ω − 1`): producto `mulO`, norma
`normaO = u² + 3v²`, el producto de Eisenstein `mulE` —con `(a,c)(a',c') = (aa'−cc', ac'+ca'+cc')`,
el último término con signo `+`— y el embebimiento `iota (u,v) = (u−v, 2v)`. Se prueba que `iota`
es homomorfismo inyectivo (`iota_mul`, `iota_inyectiva`), que su imagen es exactamente `{c par}`
(`iota_imagen_iff`) y no `{a ≡ c (mod 2)}`, que lleva `u² + 3v²` a `Q` (`iota_norma`), que las
unidades de `Z[ω]` son las seis raíces sextas (`Q_unidades`) y que dentro de la imagen sólo quedan
`±1` (`unidad_imagen_paridad`), de donde el cociente de orden 3. La rotación de Wick de H60 es
`iota` seguida de la unidad `ω² = (1,−1)` (`iota_wick`, `Q_mulE_wick`). El tramo B prueba la
duplicación `a_{2n} = 2a_n² − 1`, `b_{2n} = 2a_nb_n` (`parMu_doble`), define `pellFast` y prueba
`pellFast = parMu` (`pellFast_eq`), de donde `evalRapida = eval` (`evalRapida_eq`). El tramo C
formaliza la búsqueda binaria genérica certificada (`buscarAux_spec_log`, `buscarAux_es_primero`),
la cota `n ≤ log₂ H` (`profundidad_le_log2`) y la corrección `profundidadRapida = profundidad`
(`profundidadRapida_eq_profundidad`).

El auditor `scripts/anillo_conductor2_log_pell_h62.py --verificar` recorre `289` pares del anillo
(`±8`) con `83 521` productos de norma, `83 521` de `Q`, `83 521` de homomorfía, `49` unidades y
`200` recuentos `r_Q`; `2 001` evaluaciones de `pellFast` hasta `n = 2 000` (coste máximo `11`
productos en `n = 1024`); y `25 918` búsquedas certificadas y `25 918` profundidades rápidas con
`1 ≤ H, |K| ≤ 300`, combustible máximo `4` y peor caso `4` pasos en `(256, −128)`. Total:
`436 787` comprobaciones, `0` fallos, `CONFIRMADA`.

El manifiesto vivo pasa a `PUBLICACION_H62.json` (`esquema = "publicacion-h62-v1"`): 67 módulos,
`1 160` teoremas y `110` artefactos. El módulo `AnilloConductor2EisensteinYLogPellH62.lean`
registra 19 teoremas, 9 definiciones, 0 `sorry`, 0 `native_decide`; `lake build` compila 136 jobs,
con el único warning preexistente de `CotizacionPell3ConoMatricialH52.lean:502`.

**Límites declarados.** `r_Q = r` (par) y `r_Q = 3r` (impar) se verifican numéricamente, no se
demuestran. `pellFast` se prueba correcto pero su cota de coste sólo se audita. La asintótica de la
profundidad máxima en `H` sigue abierta. `Z[ω]` y `Z[√−3]` son pares de enteros con producto
explícito, no `Subring` ni `Ring`.

## 66. H63: multiplicidad de Eisenstein y coste exacto de `pellFast` (2026-12-08)

H63 cierra los dos huecos que H62 declaró: la ley de multiplicidad `r_Q = r` (par) / `r_Q = 3r`
(impar), que sólo se auditaba, y la cota de coste de `pellFast` y de la búsqueda binaria, que sólo
se medía. El módulo `MultiplicidadEisensteinYCosteLogPellH63.lean` tiene 64 teoremas, 9
definiciones y 842 líneas.

El tramo A reduce la paridad de `Q a c = a² + ac + c²` a la de sus coordenadas
(`Q_decomp`, `Q_mod2`): `Q` es par si y sólo si `a` y `c` son pares (`Q_par_iff_ambos_pares`), y
entonces `4 | Q` (`Q_par_cuatro`), de donde `Q a c ≠ 2 (mod 4)` (`Q_dos_mod_cuatro_imposible`,
`sin_representacion_dos_mod_cuatro`). En `m` par toda representación tiene las dos coordenadas
pares (`multiplicidad_par`, `r_par_igual`). En `m` impar se usan las seis unidades
`±1, ±ω, ±ω²`; la relación correcta es `rot1² = rot2`, `rot1 rot2 = rot2 rot1 = negP` y
`rot2² = negP rot1` (con `ω³ = −1`), no `rot1`. Las seis imágenes de un par no nulo son distintas
(`sexto_inyectiva`); si el testigo tiene segunda coordenada par, sólo el testigo y su opuesto
conservan esa paridad (`segundas_impares`, `sexto_paridades`). Toda representación impar es una
imagen de un testigo (`orbita_impar`, `orbita_rotaciones`) y la parametrización por las tres
rotaciones es inyectiva (`rotK_inyectiva`), lo que da la biyección `biyeccion_multiplicidad` y la
ley `ley_multiplicidad_impar`. Es la lectura exacta de `r_Q = 3r`, sin contar cardinales.

El tramo B define `pasosPellFast` con el esquema `n → n/2` de `pellFast` y prueba la doble cota
`n < 2^pasosPellFast n ≤ 2n` (`pasosPellFast_menor`, `pasosPellFast_bound`), de donde
`pasosPellFast n = log₂ n + 1` para `n ≥ 1` (`pasosPellFast_eq_log2`). La iteración
`Nat.repeat (·/2) (pasosPellFast n) n = 0` (`pasosPellFast_itera`) es la cadena real de llamadas.
El tramo C reescribe la búsqueda como `costeBuscarAux`, prueba que gasta a lo sumo su combustible
(`costeBuscarAux_le`) y lo instancia en `log₂(log₂ H) + 1` (`costeProfundidadRapida_le`,
`costeProfundidadRapida_cota`, `coste_global_log_log`).

El auditor `scripts/multiplicidad_eisenstein_coste_log_pell_h63.py --verificar` recalcula con
enteros exactos `18 225` pares de coordenadas en `±67`, `18 225` paridades, `4 489` casos `4 | Q`,
`500` enteros `2 (mod 4)` sin representación, `1 001` pares y `1 000` impares con la ley,
`5 454` órbitas y `200` inyectividades; `5 001` valores de `pasosPellFast`; `103 797` búsquedas y
`103 797` profundidades rápidas con `1 ≤ H, |K| ≤ 600`, combustible máximo `4` y peor caso `4`
pasos en `(256, −128)`. La raya `H = 26 650 854 921 601` (`a₂₄`) tiene `45` bits, `45` pasos y
`k = 6`. Total: `571 565` comprobaciones, `0` fallos, `CONFIRMADA`.

El manifiesto vivo pasa a `PUBLICACION_H63.json` (`esquema = "publicacion-h63-v1"`): 68 módulos,
`1 186` teoremas y `112` artefactos. El módulo registra 64 teoremas, 9 definiciones, 0 `sorry`,
0 `native_decide`; `lake build` compila 138 jobs, con el único warning preexistente de
`CotizacionPell3ConoMatricialH52.lean:502`.

**Límites declarados.** La ley de multiplicidad es una biyección explícita, no una igualdad de
cardinales finitos. `pasosPellFast` cuenta niveles de recursión, no operaciones atómicas. La cota
`O(log log H)` presupone `H ≤ 2^(2^k)`; no hay asintótica uniforme de la profundidad máxima en `H`.
`Z[ω]` y `Z[√−3]` siguen siendo pares de enteros con producto explícito.

## 67. H64: cota `7/2`, dominio fundamental de `μ = 2 + √3` y obstrucción mod 3 (2026-12-08)

H64 cierra la cota asintótica aguda que H61 dejó abierta (`2ⁿ ≤ H` sólo daba una cota gruesa) y
explicita la dinámica de `μ = 2 + √3` sobre el cono de Pell. El módulo
`AsintoticaProfundidadYDominioFundamentalH64.lean` tiene 28 teoremas, 3 definiciones y 447 líneas.

El tramo A usa la holgura `razon n = 2bₙ − aₙ`. Con `aₙ`, `bₙ` la sucesión de `parMu`, cumple la
recurrencia de dos pasos `razon (n+2) = 4·razon (n+1) − razon n` (`parMu_dos_pasos`, `razon_paso`),
es no negativa y no decreciente desde `n = 1` (`razon_desde_uno`, `razon_no_negativa`,
`razon_creciente`) y equivale a `aₙ ≤ 2bₙ`, es decir, a `7aₙ ≤ 2aₙ₊₁`
(`parMu_razon_siete_medios`). Induciendo sale `2·7^(n−1) ≤ 2^(n−1)·aₙ`
(`parMu_cota_siete_medios`) y, con `aₙ ≤ H`, la cota `2·7^(n−1) ≤ 2^(n−1)·H`
(`profundidad_cota_siete_medios`). La desigualdad `600·2^(m+5) < 2·7^(m+5)`
(`seiscientos_dos_pow_menor`) descarta `n ≥ 6`, de modo que `profundidad H K ≤ 5` para
`0 < H ≤ 600` (`profundidad_le_cinco_de_H_le_600`), cota saturada en `(362, −209)`
(`profundidad_saturada`, `profundidad_cinco_alcanzada`).

El tramo B identifica `reducirPaso (H, K) = (2H + 3K, H + 2K)` con la multiplicación por `μ`:
conserva `H² − 3K²` (`reducirPaso_conserva_forma`) y se invierte con `2 − √3`
(`reducirPaso_inversa_paso`). La iteración `reducirIter` tiene fórmula cerrada
`(H·aₖ + 3K·bₖ, eval H K k)` (`reducirIter_formula`, `reducirIter_snd`) y conserva la forma
(`reducirIter_conserva_forma`). Si `EsProfundidad H K n`, el par `μ^(n−1)(H, K)` es el único de la
órbita en el dominio `H > 0`, `K < 0`, `H + 2K ≥ 0` (`orbita_fundamental_dominio`,
`orbita_fundamental_unica`, `dominio_fundamental_unico`); la unicidad hacia delante usa
`eval_nonneg_de_menores` de H61.

El tramo C prueba la identidad de Euler–Brahmagupta en `Z[√−3]` a través del embebimiento `iota` en
`Z[ω]` (`normaO_iota`, `normaO_mul`) y la obstrucción mod 3: ningún cuadrado es `2 (mod 3)`
(`sq_mod_tres_ne_dos`), luego ninguna norma `u² + 3v²` lo es (`normaO_mod_tres_ne_dos`).

El auditor `scripts/asintotica_profundidad_dominio_fundamental_h64.py --verificar` recalcula con
enteros exactos los `103 797` pares del cono `1 ≤ H ≤ 600`, `−600 ≤ K ≤ −1`, `H² − 3K² > 0`:
distribución de profundidades `{1: 90 000, 2: 12 771, 3: 960, 4: 63, 5: 3}`, máximo `5` en
`(362, −209)`, y `H_min(n) = aₙ` para `n = 1..12` (hasta `3 650 401`). La reducción al dominio da
`90 000` representantes con órbitas `{1: 77 229, 2: 11 811, 3: 897, 4: 60, 5: 3}`, `103 797`
comprobaciones de dominio, forma y unicidad; la norma es multiplicativa en `400` pares, `6 001`
cuadrados evitan el residuo `2` y `1 000` enteros `m ≡ 2 (mod 3)` hasta `3 000` no son normas.
Total: `4 280 698` comprobaciones, `0` fallos, `CONFIRMADA`.

El manifiesto vivo pasa a `PUBLICACION_H64.json` (`esquema = "publicacion-h64-v1"`): 69 módulos,
`1 214` teoremas y `114` artefactos. El módulo registra 28 teoremas, 3 definiciones, 0 `sorry`,
0 `native_decide`; `lake build` compila 140 jobs, con el único warning preexistente de
`CotizacionPell3ConoMatricialH52.lean:502`.

**Límites declarados.** La cota `5` es uniforme sólo en `H ≤ 600`; fuera de esa caja se certifica el
extremo `H_min(n) = aₙ` pero no una fórmula `⌈log₂ log_φ H⌉` general. El dominio fundamental se
prueba para pares con `EsProfundidad` finita, no para toda la órbita en el retículo completo. La
obstrucción mod 3 es sobre la norma, no sobre la factorización de `Z[√−3]` (que no es DFU).
`Z[√−3]` sigue siendo pares de enteros con producto explícito.

---

## Cierre `H65`: prismas, escalera de Pell y dodecágono

`H65` (`FormalizacionMonotile/Topologia/PrismasDodecagonalH65.lean`) reúne tres objetos que
estaban separados: los prismas `Cₙ □ K₂`, la escalera `cₘ` y el laplaciano de `C₁₂`. Son 34
teoremas y 22 definiciones, todos decidibles en el kernel.

La matriz de transferencia `T = [[2,3],[1,2]]` es la multiplicación por `μ = 2 + √3`. Sus
potencias son `Tⁿ = [[aₙ, 3bₙ],[bₙ, aₙ]]` (`potM_eq`), con `det T = 1` (`TM_det`), `traza T = 4`
(`TM_traza`) y `T² = 4T − 1` (`TM_cayley`); la recurrencia de dos pasos coincide con la de
`parMu` (`potM_dos_pasos`) y `μ` anula `x² − 4x + 1` (`mu_raiz_cuadratica`). Con esto se prueba
la escalera `cₘ = bₘ₊₁ + bₘ = aₘ₊₁ − aₘ` (`escalera_eq_salto`) y las tres identidades de Pell
`a₂ₘ − 1 = 6bₘ²` (`a_doble_menos_uno`), `b₂ₘ = 2aₘbₘ` (`b_doble`) y `a₂ₘ₊₁ − 1 = cₘ²`
(`a_impar_menos_uno`).

El orden del grupo crítico del prisma es `τ(n) = n(aₙ − 1)`, con las formas cerradas
`τ(2m) = 12m·bₘ²` (`ordenPrisma_par`) y `τ(2m+1) = (2m+1)cₘ²` (`ordenPrisma_impar`). Se deciden
`τ(3) = 75`, `τ(4) = 384`, `τ(5) = 1805`. El caso `n = 2` es degenerado (`C₂ □ K₂ = C₄`,
`τ = 4`).

La contribución más importante es negativa: las fórmulas de grupo propuestas para el prisma
**no valen en general**, y el módulo lo demuestra con el rango de torsión prima
`cuentaDivisores d xs` en vez de teoría de grupos abstracta. La forma impar `Z/cₘ ⊕ Z/(n·cₘ)`
sólo vale si `gcd(cₘ, n) = 1`, y falla en `n = 15` (`c₇ = 13 775 = 5·2 755`):
`contraejemplo_quince`. La forma par `Z/m ⊕ Z/(2bₘ) ⊕ Z/(6bₘ)` sólo vale si `4 | n`, y falla en
`n = 6` (`contraejemplo_seis`) y `n = 10` (`contraejemplo_diez`).

El dodecágono: `L(C₁₂)` tiene característico `x(x−4)(x−3)²(x−2)²(x−1)²(x²−4x+1)²`
(`espectro_dodecagono`, `dodecagono_factor`), el factor de `μ` con multiplicidad 2; la adyacencia
anula `x⁷ − 8x⁵ + 19x³ − 12x` (`adyacencia_minimal`) y componer con `x = 2 − y` recupera el
mínimo del laplaciano salvo signo (`sustitucion_adyacencia`, `caracteristico_por_minimo`). La
escisión de `−3` se decide en los primos pequeños (`escision_pequenos`, `escision_clase_uno`,
`inertes_clase_dos`): residuo si `p ≡ 1 (mod 3)`, inerte si `p ≡ 2 (mod 3)`, rama en `p = 3`.

El auditor `scripts/prismas_dodecagonal_h65.py --verificar` recalcula con enteros exactos la
forma normal de Smith del laplaciano reducido para `n = 3..32` (control cruzado por dos SNF
independientes hasta `n = 12` y por el determinante de Bareiss en los 30 prismas), los órdenes
hasta `n = 96`, las identidades de Pell hasta `96`, la factorización del dodecágono y la escisión
de `−3` en los `302` primos hasta `2000`. Total: `1 174` comprobaciones, `0` fallos,
`CONFIRMADA`; los grupos exactos y los contraejemplos quedan en
`EVIDENCIA_PRISMAS_DODECAGONAL_H65.json`.

El manifiesto vivo pasa a `PUBLICACION_H65.json` (`esquema = "publicacion-h65-v1"`): 70 módulos,
`1 248` teoremas y `116` artefactos; `lake build` compila 142 jobs.

**Límites declarados.** La SNF completa y el teorema del árbol siguen fuera del kernel: las leyes
de orden y los contraejemplos se demuestran por `decide`, pero la igualdad de grupos se certifica
en el JSON. Las leyes `4 | n` y `gcd(cₘ, n) = 1` se verifican hasta `n = 32`, no como teorema
general. La reciprocidad cuadrática para `−3` queda como certificado finito. La lectura de
`Q(ζ₁₂)` con sus tres subcuerpos cuadráticos `Q(√3)`, `Q(i)`, `Q(√−3)` es analogía estructural,
no teorema.

---

## Cierre `H66`: ley de tres sumandos, paridades y escalera dorada

`H66` (`FormalizacionMonotile/Topologia/LeyTresSumandosAntiprismaH66.lean`) cierra la deuda
negativa de `H65`. Aquel módulo refutaba dos formas de grupo con dos contraejemplos (`n = 15`,
`n = 6`); `H66` demuestra la obstrucción general, generaliza la refutación par a todo
`n ≡ 2 (mod 4)` y abre el frente del antiprisma. Son 38 teoremas y 3 definiciones decidibles en el
kernel.

La obstrucción es un rango: si `p` divide a `c` y a `n`, `Z/c ⊕ Z/c ⊕ Z/n` tiene `p`-rango 3 y
`Z/c ⊕ Z/(n·c)` tiene `p`-rango 2 (`rango_primo_comun`). De ahí salen `refuta_quince` y, en el
régimen par, `dos_rango_par`: para `n = 2m` con `m` impar, `[bₘ, bₘ, 12m]` tiene 2-rango 1 y
`[m, 2bₘ, 6bₘ]` tiene 2-rango 2. La refutación de `n = 6` era el primer caso de una familia
infinita.

Las paridades suben al kernel: `bₘ ≡ m (mod 2)`, `aₘ ≡ 1 − m (mod 2)`, `cₘ` siempre impar y
`3 | a₂ₘ − 1` (`paridad_parMu`, `escalera_impar`, `tres_dvide_par`). Con eso se decide el filtro
`4 | n` (`cuatro_dv_filtro`) y el factor `3` del orden par.

La ley de tres sumandos queda como `Z/g ⊕ Z/c ⊕ Z/l` con `g = gcd(c, n)`, `l = lcm(c, n)` y
`g·c·l = c²·n` (`tres_sumandos_orden`, `tres_sumandos_cadena`). La lista de resonancias propuesta
era falsa: hasta `n = 201` resuenan `15, 45, 75, 95, 105, 135, 165, 195`; `21, 33, 35, 51, 55, 63`
son coprimos. `n = 75` es cuadrática (`g = 25`, porque `25 | c₃₇`) y `n = 95` estrena el primo
`19`. Las ocho quedan como `decide` en el módulo y como certificado en el JSON.

El antiprisma `A_n` (`2n` vértices, `4n` aristas, 4-regular) tiene `τ(A_n) = 2n·F₂ₙ²`; el auditor
lo verifica por Bareiss para `n = 3..40` y calcula la SNF exacta para `n = 3..12`. La escalera
`Gₙ = F₂ₙ` obedece a `x² − 3x + 1` (`dorado_rec`), la cuadrática de `φ²`, con traza 3 en lugar de la
traza 4 de `μ`. Pero esa cuadrática es de la sucesión, no del espectro: `x² − 3x + 1` no divide al
característico de `L(A_n)` para `n = 3..8` (restos no nulos; `L(A₅)` da
`x(x−5)⁴(x−4)(x²−8x+11)²`). La lectura espectral de `φ` queda refutada como mecanismo.

La lectura por subcuerpos se mantiene como analogía: `Q(ζ₁₂)` tiene tres subcuerpos cuadráticos
—`Q(√3)` (rango de unidades 1, dirección hiperbólica), `Q(i)` (filtro 2-ádico, `4 | n`) y
`Q(√−3)` (filtro 3-ádico, factor 3)—; el antiprisma apunta a `Q(√5)`, otro cuerpo real con rango
de unidades 1. Las dos leyes tienen la misma forma —factor lineal por cuadrado de una escalera—
pero las escaleras viven en cuerpos distintos.

El auditor `scripts/prismas_h66.py --verificar` recalcula todo: SNF del prisma `n = 3..64`,
resonancias `n ≤ 201`, paridades `m ≤ 300`, `τ(A_n)` por Bareiss `n ≤ 40`, SNF del antiprisma
`n ≤ 12` y característico `n ≤ 8`. Total: `1 540` comprobaciones, `0` fallos, `CONFIRMADA`, en
`EVIDENCIA_PRISMAS_H66.json`; el manifiesto vivo es `PUBLICACION_H66.json`.

**Límites declarados.** La SNF general, el isomorfismo de grupos y el teorema del árbol siguen
fuera del kernel: se demuestra la obstrucción por rango y los casos `decide`, pero la igualdad de
grupos se certifica en el JSON. La ley de tres sumandos se verifica hasta `n = 64` y `τ(A_n) =
2n·F₂ₙ²` hasta `n = 40`; no se enuncian como teoremas generales. La lista de resonancias se
certifica hasta `n = 201` y no caracteriza los primos comunes, que es una pregunta de reciprocidad
cuadrática en `Q(√3)`. La lectura por subcuerpos y la analogía `Q(√3)`/`Q(√5)` son interpretación
estructural, no teoremas.

## Cierre `H67`: clase cero, resonancias y la reciprocidad que falla

`H67` (`FormalizacionMonotile/Topologia/ReciprocidadResonanciasH67.lean`) cierra la deuda que
`H66` declaraba: caracterizar los primos que dividen a la escalera `cₘ` y con qué periodo
resuenan. Son 37 teoremas y 1 definición en el kernel, sin `sorry` ni `native_decide`.

El puente es la identidad `b₂ₘ₊₁ = cₘ(aₘ + bₘ)` (`b_impar_eq`) junto con `a₂ₘ₊₁ − 1 = cₘ²`
(`H65`): si `p | cₘ`, entonces `2m+1` es un periodo de `μ = 2 + √3` módulo `p`
(`cero_es_periodo`). Un cero de la escalera es un periodo impar, y por eso la paridad del periodo
es el invariante correcto.

Si `T` es periodo, la escalera es `T`-periódica (`escalera_suma`), así que la clase cero depende
solo de `m mod T` (`periodo_reduce`). Cuando en un periodo completo hay un único residuo `r`, la
clase es exactamente `m = r (mod T)` (`cero_clase`); si no hay ninguno, `p` nunca divide a la
escalera (`cero_nunca`). Escribir `m = (T−1)/2 + kT` y `p | 2m+1` da `n = pT(1+2j)`, esto es,
`n = pT (mod 2pT)`; la dirección universal sube al kernel (`resonancia_familia`).

La reciprocidad tentadora es falsa y se refuta con datos exactos. `T` impar implica `(6/p) = +1`
(266/266 primos `< 6000`), y de ahí la ley necesaria `p ≡ 1, 5, 19, 23 (mod 24)`; pero el
recíproco falla en 124 primos `< 6000` con `(6/p) = +1` y periodo par (`67, 73, 97, …`). La
paridad de `T` es una condición 2-ádica superior, no un carácter cuadrático: los tres subcuerpos
de `Q(ζ₂₄)` controlan el «mod 2» pero no el «2-ádico». `H67` no demuestra lo falso; lo deja como
contraejemplo certificado.

Ocho primos con periodo impar y clase cero (`5, 19, 23, 29, 43, 47, 53, 71`) y tres inertes de
periodo par (`7, 11, 13`) son `decide` sobre enteros exactos.

El auditor `scripts/resonancias_h67.py --verificar` recalcula todo: orden exacto de `M` en
`GL₂(F_p)` para los 781 primos `5 ≤ p < 6000` con certificado de minimalidad, clase cero por
periodo completo, los 266 periodos impares, los 124 contraejemplos, las leyes mod 24 y 48, las
4 247 resonancias hasta `n = 100 000` contra la progresión `n = pT (mod 2pT)`, y la tabla de
primos `≤ 100`. Total: `53 453` comprobaciones, `0` fallos, `CONFIRMADA`, en
`EVIDENCIA_RESONANCIAS_H67.json`; el manifiesto vivo es `PUBLICACION_H67.json`.

**Límites declarados.** La minimalidad del orden y la exhaustividad de la progresión se certifican
hasta `n = 100 000`, no como teoremas de reciprocidad cuadrática. La ley `T` impar ⟹ `(6/p) = +1`
es necesaria pero no suficiente; no existe caracterización por los tres caracteres cuadráticos, y
eso es justamente el resultado negativo. `p | cₘ² ⟹ p | cₘ` requiere primalidad fuera del kernel
y se certifica primo a primo.

## Cierre `H68`: la ley 2-ádica de la paridad y la media vuelta universal

`H68` (`FormalizacionMonotile/Topologia/Paridad2AdicaH68.lean`) convierte el resultado negativo de
`H67` —la paridad de `T_p` no es un carácter cuadrático— en una ley positiva, por capas y con origen
estructural. Son 55 teoremas y 1 definición en el kernel, sin `sorry` ni `native_decide`.

**La raíz escalada.** `R = [[1,3],[1,1]]` representa `1 + √3` y cumple `R² = 2M` en `M₂(Z)`, con
`norma(R) = −2` (`parR_cuadrado`); de ahí `R^(2k) = 2^k μ^k` (`potR_doble`). La raíz escalada
duplica el exponente y saca un `2^k`: es el origen del carácter `(6/p)`, el signo del cuadrado de
`1 + √3` módulo `p`.

**La media vuelta universal.** Con `n = p − (3/p)`, la media vuelta de `μ` es el carácter:
`M^(n/2) ≡ (6/p)·I (mod p)`. Verificado en 25 995 primos `5 ≤ p < 3·10⁵` (12 965 con `+I`, 13 030
con `−I`), 0 fallos. El signo de la media vuelta **es** `(6/p)`.

**El criterio 2-ádico (kernel).** El conjunto de periodos es cerrado por suma, múltiplo y resta
(`esPeriodo_suma`, `esPeriodo_multiplo`, `esPeriodo_resta`). Con eso, el periodo mínimo divide a todo
periodo (`periodo_dvd`): si el resto `n % T` no fuera cero sería un periodo `0 < n % T < T`, contra
la minimalidad —algoritmo de la división, sin GCD—. La coprimalidad `Nat.Coprime T 2` para `T` impar
(`gcd_two_of_odd`, por `Nat.gcd_rec`) permite bajar de `T | 2^s u` a `T | u`. De ahí el criterio:
con `n = 2^s u`, `u` impar y `T` mínimo,

    T impar  ⟺  EsPeriodo p u     (`periodo_impar_iff`),

y su caso `s = 1` (`periodo_impar_iff_doble`). Verificado en 25 995 / 25 995 primos `< 3·10⁵`.

**Las capas.** Si `(6/p) = −1` entonces `v₂(T_p) = s`; si `(6/p) = +1` entonces `v₂(T_p) ≤ s − 1`
(13 030 y 12 965 casos, 0 fallos). En `s = 1` la ley es exacta: `T_p` impar ⟺ `(6/p) = +1`. La ley
refinada falsable es `P(T_p impar | s, (6/p)=+1) = 2^{−(s−1)}`; la tabla hasta `10⁶` (78 496 primos)
la confirma (s = 1: 1; s = 2: 4 940/9 843; s = 3: 1 219/4 888; s = 4: 312/2 411; …). Como
`P((6/p)=+1 | s) = 1/2`, resulta `P(T_p impar | s) = 2^{−s}` y, sumando, `P(T_p impar) = 1/3`. La
distribución es `P(v₂(T)=0) = 1/3`, `P(v₂(T)=j) = (2/3)·2^{−j}` (`j ≥ 1`). El auditor cierra ambas
series con `Fraction`: `786 431/786 432 + 1/786 432 = 1` y
`91 625 968 981/274 877 906 944 + 1/824 633 720 832 = 1/3`.

**Certificados `decide`.** Nueve casos cruzan las dos paridades y las primeras capas: `(5, 23)` con
`s = 1` y `T` impar; `(19, 43)` con `s = 2` y `T` impar; `(11, 17)` y `(7)` con `T` par; y `(73, 97)`
con `s = 3, 5` y `T` par. La minimalidad finita se inyecta como `∀ d : Fin T, 0 < d → ¬ EsPeriodo p d`
(`min_bounded_of_fin`).

El auditor `scripts/paridad_2adica_h68.py --verificar` recalcula todo con enteros exactos y sin red:
`R² = 2M` y `R^(2k) = 2^k μ^k`, la media vuelta universal (25 995 primos), el criterio, la tabla de
capas y la distribución (78 496 primos `< 10⁶`) y el contraste con los 9 `decide`. Total:
**209 008 comprobaciones, 0 fallos, `CONFIRMADA`**, en `EVIDENCIA_PARIDAD_2ADICA_H68.json`; el
manifiesto vivo es `PUBLICACION_H68.json`.

**Límites declarados.** La ley de densidad se presenta como entrada falsable (tipo Artin–Hooley)
verificada hasta `10⁶`, no como teorema del kernel; la suma a `1/3` sí es rigurosa por dominación de
la cola `Σ_{s>S} 2^{−s} = 2^{−S} → 0`. La media vuelta universal se certifica hasta `3·10⁵`. Lo que
es teorema: `R² = 2M`, el cierre de periodos, `periodo_dvd`, el criterio 2-ádico y su caso `s = 1`.

## Cierre `H69`: la torre de Kummer 2-ádica y la transparencia impar

`H69` (`FormalizacionMonotile/Topologia/TorreKummerH69.lean`) sube un piso sobre `H68`: no la
paridad, sino la valuación `v₂(T_p)` completa, separada de la parte impar. Son 12 teoremas en el
kernel, 336 líneas, sin `sorry` ni `native_decide`.

**La cota y la saturación, ya como teoremas.** `H68` las certificaba con tabla; `H69` las demuestra
con la minimalidad como única hipótesis. Si `χ₆ = +1` (`n/2` es periodo) entonces `2^s ∤ T_p`
(`cota_chi6_mas`): si `T = 2^s k` con `k | u` impar y `u = k v`, `v = 2m+1`, la identidad
`n/2 = T·m + 2^(s−1)·k` exhibe un periodo menor que `T`. Si `χ₆ = −1`, `2^s | T_p` y `2^(s+1) ∤ T_p`
(`valuacion_dos_saturada`): `dvd_half_of_odd` baja de `T | 2^(s+1) u` a `T | 2^s u` por inducción
sobre `s`, y `pow_succ_not_dvd` impide subir. `coprime_mul_dvd_iff` separa la parte 2-ádica de
cualquier factor coprimo.

**La ley del elemento uniforme.** En la capa `χ₆ = +1`, `P(v₂ = 0) = 2^{−(s−1)}` y
`P(v₂ = j) = 2^{j−s}` (`1 ≤ j ≤ s−1`) es exactamente la ley de un elemento uniforme del 2-grupo
cíclico de orden `2^s` condicionada a `j ≤ s−1`: en un cíclico de orden `2^s` la masa de `j = s` es
`1/2`, que es la capa `χ₆ = −1`. Condicionar renormaliza por `2`. El modelo cierra en `1` en las 15
capas con `χ₆ = +1`; 37 celdas probadas, `max z² = 338/147` (`|z| ≈ 1,52`). Los 39 285 primos con
`χ₆ = −1` están todos saturados; `P(T_p impar) = 26 216/78 496 = 1/3` reproduce `H68`.

**Transparencia impar.** Para `ℓ` impar, `P(ℓ | T_p) = ℓ/(ℓ²−1)` y `P(v_ℓ = r) = ℓ^{1−r}/(ℓ+1)`;
condicionando a `ℓ | n`, `P(ℓ | T_p) = ℓ/(ℓ+1)` y `P(v_ℓ = r) = (ℓ−1) ℓ^{1−r}/(ℓ+1)`. La derivación
es la misma ley uniforme en la parte `ℓ`: `v_ℓ(n)` geométrica de parámetro `(ℓ−1)ℓ^{−a}` y `T`
uniforme entre los divisores. Contraste con `z²` exacto:

    ℓ = 3:  3 673/9 812 vs 3/8 (z² = 5 408/36 795);  29 384/39 175 vs 3/4 (z² = 121/117 525)
    ℓ = 5: 16 355/78 496 vs 5/24 (z² = 10/46 607);   16 355/19 588 vs 5/6 (z² = 1 805/4 897)
    ℓ = 7: 11 462/78 496 vs 7/48 (z² = 1 408/64 001); 11 462/13 004 vs 7/8 (z² = 111 556/22 757)

La ley de niveles de los borradores, `(ℓ−1)/ℓ^{2r}`, suma `1/(ℓ+1)` y no `ℓ/(ℓ²−1)`: `1/4, 1/6, 1/8`
frente a `3/8, 5/24, 7/48`. El certificado guarda las dos sumas con `Fraction`.

**La celda no es una clase mod 24.** Para `s ≥ 2` la celda `(s, χ₆)` fija `p mod 24`; para `s = 1`
deja dos clases (`{5, 23}` con `+1`, `{11, 17}` con `−1`). Con `m` clases de `k` que cumplen `3 | n`,
`P(3 | T_p | s, χ₆) = (3/4)(m/k)`: en las clases con `3 | n` vale `3/4`, y en las demás `3 ∤ T` porque
`T | n`. Así `s = 1` da `3/8` en ambas celdas, `s = 2` da `0` (`p ≡ 19`) y `3/4` (`p ≡ 13`), y `s ≥ 3`
da `3/4` (`p ≡ 1`) y `0` (`p ≡ 7`). La dependencia aparente de `ℓ = 3` era la clase mod 3; para
`ℓ = 5, 7` la independencia es genuina. 50 celdas, 15 deterministas, `max z² = 338/63` (`|z| ≈ 2,32`).

**Certificados y auditoría.** Cinco `decide` (`73, 97, 17, 11, 7`) instancian las dos capas sobre la
minimalidad finita. `scripts/torre_kummer_h69.py --verificar` recalcula todo con enteros exactos y sin
red —78 496 primos `< 10⁶`, orden exacto con certificado de minimalidad, histograma de `v₂`, ley
`ℓ`-ádica, clases mod 24—: **78 638 comprobaciones, 0 fallos, `CONFIRMADA`**, `max z² = 338/63`, en
`EVIDENCIA_TORRE_KUMMER_H69.json`; el manifiesto vivo es `PUBLICACION_H69.json`. Dos ejecuciones
seguidas coinciden en `sha256 = 9837aed2…eebb22c`.

**Límites declarados.** Las leyes de densidad son de tipo Artin–Hooley: se contrastan hasta `10⁶`, no
se demuestran. La ley uniforme es una hipótesis estructural sobre la 2-parte de `T_p`, no
equidistribución. Lo que sí es teorema: la cota (`χ₆ = +1 ⟹ v₂ ≤ s−1`), la saturación
(`χ₆ = −1 ⟹ v₂ = s`), la descomposición coprima de la divisibilidad y los cinco `decide`.

## Cierre `H70`: la ley conjunta de las valuaciones y la corrección 2-ádica

`H70` (`FormalizacionMonotile/Topologia/LeyConjuntaH70.lean`) ensaya una sola ley conjunta para
`(v₂(T_p), v_ℓ(T_p))`, condicionada a la clase `p mod 24`. La candidata natural —`T_p` como el orden
de un elemento uniforme de `C_n`, `n = p − (3/p)`— es **falsa**, y ese fallo es el contenido del
hito: la 2-parte no se deduce de `φ`, es una entrada independiente. Son 28 teoremas en el kernel,
256 líneas, sin `sorry` ni `native_decide`.

**Por qué falla la ley uniforme.** Fijar `p mod 24` fija `s = v₂(n)` y `χ₆ = (6/p)`, y la
cota/saturación de `H69` deja de promediarse. La ley uniforme predice `P(2 | T_p) = 1 − 2^{−s}`;
medido por clase: `c = 5` (`s = 1`, `χ₆ = +1`) da `0` de 6 514; `c = 13` (`s = 2`, `χ₆ = −1`) da
9 843 de 9 843; `c = 1` (`s = 3`, `χ₆ = +1`) da `2448/3283` frente a `7/8`. La media entre clases
reproduce `1 − 2^{−s}` —de ahí que `H69` no lo viera—, pero condicionada a la clase la 2-parte es
determinista o geométrica truncada, nunca uniforme.

**La ley correcta.** `P(T_p = d) = 2 φ(d)/n` sobre los divisores `d | n` cuyo `v₂(d)` cae del lado
que fija `χ₆`, y `0` en el otro. Cada mitad tiene masa `φ` exactamente `n/2`
(`masa_mitad_dos`: `1 + S 2 (s−1) = 2^{s−1}`, gemela de `φ(2^s) = 2^{s−1}`), así que el normalizador
es el mismo en ambos lados. Equivalentemente: **la ley `φ` condicionada al suceso 2-ádico de `H69`**,
cuyos dos lados pesan `1/2` y renormalizan por `2`. Los grados de libertad colapsan a `φ` más el bit
clásico `χ₆`, sin parámetros libres.

**Contraste exacto.** Con `χ₆ = +1`, `P(v₂ = j) = φ(2^j)/2^{s−1}` (`j = 0`: `2^{1−s}`; `j ≥ 1`:
`2^{j−s}`); con `χ₆ = −1`, `v₂ = s` en los 39 285 primos, sin excepciones. La independencia 2 ↔ impar
dada la clase se cumple: en `c = 1`, `P(2∧3)` medido es `1650/3283` (`a₂ = 3, a₃ = 1`) frente a
`1/2`, `713/1062` frente a `2/3`, `230/399` frente a `7/12`; en `c = 13` (`p₂ = 1`), `2192/3291`
frente a `2/3`. Los primos impares son independientes entre sí (51 celdas, 0 fallos). La marginal
impar `P(ℓ | T_p | a) = 1 − ℓ^{−a}` (`ℓ = 3`: `17446/26157` vs `2/3`), la matriz truncada `(r, j)`
(44 celdas, cierra por `geom`) y la saturación `P(v_ℓ = a | a) = 1 − 1/ℓ` completan el cuadro. La
tabla mod 24 vuelve a ser determinista: `P(3 | T_p | c) = 3/4` en `{1, 5, 13, 17}` y `0` en el resto,
porque `T_p | n`.

**Lectura estructural (analogía, no teorema).** `(Z/24)^× ≅ C₂³` es el cubo de ocho vértices; la
clase `p mod 24` es un vértice y `χ₆` una de sus tres coordenadas. Tras la corrección 2-ádica no hay
una familia de leyes: hay **una** —`φ` en `C_n`, la medida armónica del grupo— y **un** bit clásico,
`χ₆`, que selecciona la mitad del cubo. Los grados de libertad colapsan, y ese colapso es lo que el
contraste sostiene; la identificación con la «media vuelta» de `H68` o con las simetrías del prisma de
`H65`/`H66` se documenta como lectura, no como teorema.

**Kernel.** Soporte y bloqueo (`soporte`, `bloqueo`, `soporte_potencia`, `periodo_dentro_de_n`), las
8 clases con `omega`, `clases_con_tres`, `geom`, `truncada_normaliza`, `cola_divisibilidad`,
`masa_mitad_dos`, ocho testigos `decide` de `(v₂, v₃)` y `periodo_trece`/`min_trece`. Lo que el
kernel convierte en teorema es el soporte rectangular, el CRT mod 24 y la normalización geométrica;
la ley `φ` restringida es el contraste estadístico.

**Auditoría.** `scripts/ley_conjunta_h70.py --verificar` recalcula todo con enteros exactos y sin
red —78 496 primos `< 10⁶`, orden exacto con certificado de minimalidad, las dos masas 2-ádicas
correctas en 78 496 de 78 496, y siete tramos de densidad: 12 + 37 + 44 + 51 + 96 + 28 + 5 = 273
celdas—: **78 769 comprobaciones, 0 fallos, `CONFIRMADA`**, `max z² = 2560/243` (`|z| ≈ 3,25`), en
`EVIDENCIA_LEY_CONJUNTA_H70.json`; el manifiesto vivo es `PUBLICACION_H70.json`. Dos ejecuciones
seguidas coinciden en `sha256 = c3bcf164…63068fc`.

**Límites declarados.** La ley `φ` restringida es de tipo Artin–Hooley: se contrasta hasta `10⁶`, no
se demuestra. Lo que sí es teorema: el soporte (`T_p | n`, `v_q(T_p) ≤ v_q(n)`), la tabla CRT mod 24,
la normalización `1 + (ℓ−1)S_ℓ(r) = ℓ^r` y los testigos `decide`. La refutación de la ley ingenua es
un hallazgo certificado —la 2-parte es independiente de `φ`—, no un teorema de imposibilidad.
`periodo_dvd` y la minimalidad siguen siendo hipótesis del kernel, instanciadas finitamente.

## Cierre `H71`: el antiprisma dorado y la ley 2-ádica dual

`H71` (`FormalizacionMonotile/Topologia/Antiprisma2AdicoH71.lean`) traslada el esquema de `H68`–`H70`
al antiprisma: unidad `φ² = (3 + √5)/2` (traza `3`, norma `1`, `x² − 3x + 1`), escalera `F₂ₙ`,
acción `N = [[2,1],[1,1]] = M_φ²`, discriminante `5`, ventana `n = p − (5/p)`. Son 58 teoremas,
4 definiciones, 499 líneas, sin `sorry` ni `native_decide`.

**Puente exacto con `H70`.** `μ = 2 + √3` es un cuadrado: con `α = 2 cos(π/12) = (√6 + √2)/2`,
`α² = μ` (en la base `1, √2, √3, √6`, `(2, 0, 1, 0)`). Los dos hitos comparten `x² − tx + 1` con
`t = 4` y `t = 3` y discriminantes `12` y `5`; no hay isomorfismo de cuerpos (`√5 ∉ Q(√3)`).

**Kernel.** `mulPhi` (producto inducido por `N`), `normaNu` (forma `a² − ab − b²`), `parNu`
(`Nⁿ`); `mulPhi_conmutativo/asociativo`, `normaNu_mul`, `normaNu_parNu`, `parNu_form`
(`parNu n = (F₂ₙ₊₁, F₂ₙ)`), `parNu_dorado`. Periodo por dos entradas (`EsPeriodoPhi p T`);
`periodoPhi_dvd`, `cota_phi2_mas` (`(5/p) = +1 ⟹ 2^s ∤ T`), `saturacion_phi2_menos`
(`(5/p) = −1 ⟹ 2^s | T`), `valuacion_dos_phi2` (`2^s | T ∧ ¬2^{s+1} | T`). Ocho testigos `decide`
más los tres de la cota escindida (`p = 11, 29, 41`) y los cinco de la saturación inerte
(`p = 7, 13, 23, 47, 107`).

**La ley dual.** `(5/p) = −1 ⟹ v₂(T_p) = s`; `(5/p) = +1 ⟹ v₂(T_p) ≤ s − 1`; media vuelta
`N^{n/2} = (5/p) I`. Los 78 495 primos impares `5 < p < 10⁶` la cumplen con **0 fallos**: 39 285
inertes saturados y 39 210 escindidos, con `+I` y `−I` en la media vuelta exactamente por clase.

**La ley restringida.** `P(T_p = d) = 2 φ(d)/n` sobre los divisores cuyo `v₂(d)` cae del lado 2-ádico
de `(5/p)`, `0` en el otro; las dos mitades tienen masa `φ` exactamente `n/2` en los 78 495 primos.
Con `(5/p) = +1`, `P(v₂ = j) = φ(2^j)/2^{s−1}` (`j = 0`: `2^{1−s}`; `j ≥ 1`: `2^{j−s}`); `s = 1`
(`n ≡ 2 mod 4` escindido) fuerza `T_p` impar en los 19 696 primos, que es `cota_once` en el kernel.
Los inertes están todos saturados capa a capa (19 660 en `s = 1`, 9 806 en `s = 2`, 4 903 en `s = 3`,
… hasta `s = 19`). Marginal impar `P(ℓ | T_p | a) = 1 − ℓ^{−a}`, matriz truncada `(r, j)`,
independencia de impares e independencia 2↔impar dada la clase se replican con `(5/p)`; `5 | n` syss
`p ≡ 1 (mod 5)` y en esa clase `P(5 | T_p | a₅ = 1) = 4/5`, `0` en las otras.

**Densidades exactas.** `P(T_p impar) = 26 197/78 496 ≈ 1/3` (del cuerpo) y
`P(ord_p(φ) impar) = 13 139/78 496 ≈ 1/6` (convenio de raíz: Tonelli–Shanks con `z` el primer
no-residuo; la otra rama da 13 058 y ambas suman 26 197). El `1/6` se declara dependiente de la rama,
no intrínseco.

**Resonancias: la afirmación del plan se refuta.** «Solo `q ≡ 1, 4 (mod 5)` resuena» es falso: el
censo de `n ≤ 1000` da 254 `n` con factor resonante y 291 factores (200 ramificados `q = 5`, 58
inertes, 33 escindidos). Testigos inertes exigidos por el auditor: `n = 28` con `q = 7` (`7 | F₅₆`) y
`n = 91` con `q = 13` (`13 | F₁₈₂`); primer escindido, `n = 55` con `q = 11`. Se excluyen `q = 2, 3`
por paridad trivial. No se adopta la afirmación.

**Auditoría.** `scripts/antiprisma_2adico_h71.py --verificar` recalcula todo con enteros exactos y
sin red: 78 495 primos, dos masas 2-ádicas por primo, siete tramos de densidad
(12 + 36 + 42 + 51 + 95 + 21 + 5 = 262 celdas) y el censo de resonancias: **78 757 comprobaciones, 0
fallos, `CONFIRMADA`**, `max z² = 216/25` (`|z| ≈ 2,94`), en `EVIDENCIA_ANTIPRISMA_2ADICO_H71.json`;
manifiesto vivo `PUBLICACION_H71.json`.

**Límites declarados.** La ley `φ` restringida es Artin–Hooley: se contrasta hasta `10⁶`, no se
demuestra. Lo que sí es teorema: el álgebra de la escalera, `T_p | n`, la dicotomía 2-ádica como
implicación del periodo y los testigos `decide`. La densidad `1/6` es dependiente de la rama de
Tonelli–Shanks y así se enuncia. El censo de resonancias es finito y refuta una afirmación, no prueba
una ley. `periodoPhi_dvd` y la minimalidad siguen siendo hipótesis del kernel, instanciadas
finitamente.

## Cierre `H72`: el rango de aparición proyectivo y la ley geométrica del orden

`H72` (`FormalizacionMonotile/Topologia/RangoAparicionH72.lean`, 33 teoremas, 2 definiciones, 357
líneas, sin `sorry` ni `native_decide`) separa dos nociones que `H71` usaba como una sola: el periodo
**matricial** `T_p` (`N^T = I`) y el **proyectivo** `α_p` (`N^α = ±I`), que es el índice de
aparición `p ∣ F₂ₐ`. `proyectivo_iff_fib` tiende el puente, `esProyectivo_suma`/`_multiplo` dan la
clausura y `proyectivo_dvd` la minimalidad, con una cancelación que solo necesita `gcd(p, a_α) = 1`
—y eso sale de la capa, no de que `p` sea primo—. `periodo_eq_o_doble` demuestra `T ∈ {α, 2α}` por
`N^{2α} = I`; `dos_mul_of_menos` cierra el caso `N^α = −I` (si `T = α`, `p ∣ 2`, imposible), y
`valuacion_dos_proyectivo_menos` traduce eso en `v₂(α) = s − 1` para la ventana inerte `p + 1 = 2^s u`.

**Lo medido.** 78 495 primos `7 ≤ p < 10⁶`: los 39 285 inertes cumplen `N^α = −I`, `T = 2α` y
`v₂(α) = s − 1` con **0 fallos**; los 39 210 escindidos cumplen `α = ord_p(φ⁴)` y
`T = 2α ⟺ v₂(ord_p(φ)) ≥ 2`, también con 0 fallos. Testigos `decide`: `(7, 4, 8)`, `(13, 7, 14)` y
la fila nueva `(17, 9, 18)`, los tres con `N^α = −I`.

**La ley que sí tiene masa.** `α` es un cambio de variable determinista de `m = ord_p(φ)`, y se
reparte por miles de valores: a 10⁶ solo deja una celda con esperado `≥ 5`. El contenido estadístico
está en las marginales de `m`, que bajo el modelo del elemento aleatorio —recuento exacto
`Σ_{d|n} φ(d) = n`, comprobado primo a primo— son geométricas truncadas e independientes:

    P(v₂(m) = 0) = 2^{−s},  P(v₂(m) = j) = 2^{j−1−s},  P(3^a ∣ m) = 3^{−a}.

Contraste a 10⁶: 50 celdas (13 de `v₂(m)`, 3 de `v₃(m)`, 33 conjuntas y 1 de `α`), `max z² = 4,32`
en `j = 8` (77 observados frente a 97,54 esperados), umbral `25`. El `1/3` y el `2/3` de `v₂` no son
una corrección empírica: son la masa exacta `1/2 + 1/4 + 1/8 + …` del reparto 2-ádico de un elemento
aleatorio de `F_p^*`.

**La resonancia en una línea.** Con `D(q) = z(q)/gcd(z(q), 2)` (`D(2) = 3`, `D(3) = 2`, `D(5) = 5`
y `D(q) = α_q` para `q ≥ 7`), resulta `q ∣ F₂ₙ ⟺ D(q) ∣ n`, luego

    gcd(F₂ₙ, n) > 1  ⟺  existe q ∣ n con α_q ∣ n  ⟺  existe q ∣ n con lcm(q, α_q) ∣ n.

Comparado con `gcd(F₂ₙ, n)` exacto para `n ≤ 2000`: **0 discordancias**. El censo de `H71` se
reproduce exacto (`n ≤ 1000`, `q ≥ 5`: 254 `n`, 291 factores = 200 `q = 5` + 58 inertes + 33
escindidos) y se amplía con el testigo `n = 153, q = 17` (`17 ∣ F₃₀₆`, `α₁₇ = 9 ∣ 153`). Sin la
exclusión de `q = 2, 3` el censo es 369 para `n ≤ 1000` y 743 para `n ≤ 2000`: dos alcances, ambos
certificados por separado.

**Auditoría.** `scripts/rango_aparicion_h72.py --verificar` recalcula desde cero con `int` —sin
`float`, sin red, sin imports internos—, acumula las esperanzas en punto fijo entero con intervalo
racional riguroso y cierra en **1 059 966 comprobaciones, 0 fallos, `CONFIRMADA`**
(`EVIDENCIA_RANGO_APARICION_H72.json`, manifiesto `PUBLICACION_H72.json`, esquema
`rango-aparicion-h72-v1`).

**Límites declarados.** `P(m = d) = φ(d)/n` es un modelo contrastado hasta `10⁶`, no un teorema; lo
demostrado es su normalización, la dicotomía `T ∈ {α, 2α}` y `v₂(α) = s − 1` en la capa `−I`. La
minimalidad de `T` y `α` sigue entrando como hipótesis finitas y `α = ord_p(φ⁴)` depende de la rama
de Tonelli–Shanks, convención declarada.


## Cierre `H73`: la fibración `α = m/gcd(m,4)`, el bloqueo `q^k` y la refutación de `v₅ + 1`

`H73` (`FormalizacionMonotile/Topologia/ResonanciaCompuestaH73.lean`, 152 líneas, 17 teoremas, sin
`sorry` ni `native_decide`) cierra la línea abierta por `H72` en dos frentes: unifica las dos leyes
que `H72` midió por separado y extrae de la ley de resonancia su consecuencia estructural sobre las
potencias de primo.

**La fibración.** Con `m = ord_p(M_φ) = π(p)`, la proyección `SL₂ → PSL₂` da, para todo primo impar y
sin separar por carácter, `α_p = m/gcd(m,4)` y `T_p = m/gcd(m,2)`; por tanto `T_p/α_p ∈ {1,2}` y
`T_p = α_p ⟺ v₂(m) ≤ 1`, `α_p impar ⟺ v₂(m) ≤ 2`. A 10⁶ y sobre 78 495 primos, **0 fallos**. La ley
inerte `v₂(α) = s−1` de `H72` es el caso particular de la capa `−I`, no una segunda ley.

**Las densidades.** En la capa escindida, `d = ord_p(φ)` cumple `m = d` si `d` es par y `m = 2d` si es
impar, es decir `v₂(m) = max(v₂(d),1)`. Transportar la ley geométrica de `H72` por ese `max(·,1)` da
`P(v₂(m)=1) = P(v₂(m)=2) = 2^{1−s}` y `P(v₂(m)=j) = 2^{j−s−1}` para `3 ≤ j ≤ s`, de donde
`P(α impar | escindido) = 5/6`, `P(T impar | escindido) = 2/3` y, promediando con la capa inerte,
`P(α impar) = 1/4 + 5/12 = 2/3`, `P(T impar) = 1/3`. Medido: 52 353 y 26 197 sobre 78 495 (esperados
52 384,14 y 26 210,07; `z² = 0,019` y `0,007`), con 37 celdas `(s, v₂(m))` de masa `≥ 5`, `z²` total
20,90 y máximo 4,44. El `1/3` es el de `H71`: se reencuentra, no se postula. El contraste no se hace
celda a celda en `α`: en `10⁶` primos solo una celda (`α = 5`) llega a masa `5` (obs `1`, esp `5,04`),
de modo que el test fino vive en `(s, v₂(m))` y la masa de `α` se deduce de la fibración.

**El bloqueo.** `no_proy_potencia` demuestra que si `α` es el mínimo periodo proyectivo de `p`,
`α ≥ 2` y `Nat.Coprime p α`, entonces `α ∤ p^k` para todo `k > 0`: `proyectivo_dvd` da `α ∣ p^k` y la
coprimalidad lo reduce a `α ∣ 1`. La coprimalidad es el contenido `α_q ∣ q ∓ 1`, medido hasta 10⁶ e
hipótesis del kernel. En la capa ramificada `α₅ = 5` y `esProyectivo_multiplo` da `5^k` proyectivo
para todo `k > 0`. Testigos `decide`: `¬ EsProyectivoPhi 7 7`, `¬ EsProyectivoPhi 7 343`,
`v₅(F₁₀) = 1`, `v₅(F₅₀) = 2`, `v₅(F₂₅₀) = 3` y los cinco negativos `q = 2, 3, 7, 13, 17`.

**Solo `5^k`.** Entre las 711 potencias de primo `≤ 5000` las únicas resonantes son `5, 25, 125, 625,
3125`, con **0 excepciones**. `v₅(F₂ₙ) = v₅(n)` en las 1000 `n` con `5 ∣ n` (**0 fallos**); la
variante `v₅(F₂ₙ) = v₅(n) + 1` **se refuta con 1000 contraejemplos** y el auditor los cuenta.
Censo: 743 resonantes para `n ≤ 2000` (`ω` = `{1: 4, 2: 194, 3: 464, 4: 81}`), 1863 para `n ≤ 5000`,
mínimo fuera de `5^k` `n = 6` y mínimo con `q > 5` `n = 28`. Los alcances 254 (`H71`, `q ≥ 5`) y 369
(sin exclusión) siguen separados; el 369 se reproduce aquí con reparto `{1: 4, 2: 123, 3: 219, 4: 23}`.

**Auditoría.** `scripts/resonancia_compuesta_h73.py --verificar` recalcula todo con `int` y
`Fraction`, sin `float`, sin red y sin imports internos: **46 comprobaciones, 0 fallos,
`CONFIRMADA`** (`EVIDENCIA_RESONANCIA_COMPUESTA_H73.json`, manifiesto `PUBLICACION_H73.json`, esquema
`resonancia-compuesta-h73-v1`).

**Límites declarados.** El teorema de potencias de primo depende de `Nat.Coprime p α`, medido y no
demostrado. Las densidades son el transporte de un modelo contrastado, no un teorema. La ley `v₅` y
la refutación de `+1` son enunciados finitos. Índice: 78 módulos, 1470 teoremas, 132 artefactos.

## Cierre `H74`: el criterio de rango exacto, `M({m_p})` y la densidad de Sanna–Tron

`H74` (`FormalizacionMonotile/Topologia/CriterioRangoResonanciaH74.lean`, 217 líneas, 25 teoremas, sin
`sorry` ni `native_decide`) convierte en teorema el paso que `H72` y `H73` usaban como medición: el
rango de aparición par `α_p` **genera** el semigrupo de periodos.

**El criterio.** `proyectivo_iff_dvd_rango` demuestra `EsProyectivoPhi p n ↔ α ∣ n` cuando `α` es el
mínimo periodo proyectivo de `p`; las dos direcciones son `proyectivo_dvd` (minimalidad) y
`esProyectivo_multiplo` (múltiplos). En lenguaje de Fibonacci, `fib_iff_dvd_rango`: `p ∣ F_{2n} ↔ α_p ∣
n`, y las seis fibras quedan como equivalencias para todo `n`: `2↔3`, `3↔2`, `5↔5`, `7↔4`, `13↔7`,
`17↔9`.

**La forma compuesta.** `Resuena n := 1 < gcd(F_{2n}, n)`; `resuena_iff_exists` la reduce a
`∃ d ≥ 2` con `d ∣ n` y `d ∣ F_{2n}`, y `resuena_of_periodo` da la dirección estructural
`p ∣ n ∧ α_p ∣ n ⇒ Resuena n`. Luego el conjunto resonante es `M({m_p})` con `m_p = lcm(p, α_p)`:
`6, 6, 5, 28, 55, 91, 153, 171` para `2, 3, 5, 7, 11, 13, 17, 19`. `resuena_de_seis` demuestra que todo
múltiplo de `6` resuena, que es la intersección `m_2 = m_3 = 6` que ningún modelo de independencia ve.
Testigos `decide`: `Resuena 6, 25, 28, 91, 153`, `¬ Resuena 4, 8, 9`, y `censo_cien` con 36
resonantes en `n ≤ 100` **sin axiomas**.

**El censo.** 303 primos `p < 2000` con un periodo completo de `F mod p`: 325 942 pasos, 0 fallos.
Contraste triple para `n ≤ 20 000` (`gcd` exacto, `∃ p ∣ n con α_p ∣ n`, marcado por `m_p`): 7451
resonantes, 0 discrepancias. Censo denso por el criterio: 36, 369, 743, 1863, 7451, 37 260, 74 516,
186 282 y **372 588 en `10⁶`** (densidad `0,372588`). Reencuentra los alcances 254 (`H71`), 369
(`H72`) y 743/1863 (`H73`) sin confundirlos.

**La densidad.** Sanna–Tron (`arXiv:1705.01805`, Thm 1.4) aplicado a `F_{2n}` predice
`d({gcd(F_{2n},n) = 1}) = Σ μ(d)/m_d`. La suma parcial exacta hasta `D = 5000`, con denominador común
de **2147 dígitos**, da `0,627 382 524`; el complemento del censo es `0,627 412`, diferencia
`2,9·10⁻⁵ < 10⁻⁴`, del tamaño de la cola. El producto de independencia exacto hasta `p ≤ 5000` da
`0,502 302`, error `0,129 714 > 1/10`: **refutado** por desigualdad entera, con causa estructural
`m_2 = m_3`.

**La condición que sobra.** `∃ p con α_p ∣ n` no basta: `n = 2` tiene `α₃ = 2 ∣ 2` y `gcd(F_4,2) = 1`;
`n = 3` tiene `α₂ = 3 ∣ 3` y `gcd(F_6,3) = 1`. Son **10 526 contraejemplos** en `n ≤ 20 000`; de ahí
que el conjunto sea `M({m_p})` y no `M({α_p})`.

**Auditoría.** `scripts/criterio_rango_resonancia_h74.py --verificar` recalcula todo con `int` y
`Fraction`, sin `float`, sin red y sin imports internos: **330 354 comprobaciones, 0 fallos,
`CONFIRMADA`** (`EVIDENCIA_CRITERIO_RANGO_H74.json`, manifiesto `PUBLICACION_H74.json`, esquema
`criterio-rango-resonancia-h74-v1`).

**Límites declarados.** El criterio es un teorema general; el contraste modular se hace en `p < 2000` y
el `gcd` directo hasta `n ≤ 20 000`, mientras que el censo hasta `10⁶` aplica el teorema. La densidad de
Sanna–Tron es literatura contrastada, no un teorema del árbol: se mide la suma parcial, no el límite.

## Cierre `H75`: el defecto de independencia es el `gcd` y el grafo de colisiones es conexo

**El defecto por pares (kernel).** `defecto_par` demuestra `a·b / lcm(a,b) = gcd(a,b)` despejando
`gcd·lcm = a·b`; `independencia_iff_coprime` da la dicotomía `a·b/lcm = 1 ↔ Coprime a b`. La base
`{5,6}` de `H74` es el caso limpio (`base_sin_defecto`) y `{m_2,m_3} = {6,6}` el maximamente defectuoso
(`defecto_dos_tres`, cociente `6`). Colisiones fuera de `{2,3}`: `gcd(5,55)=5`, `gcd(28,91)=7`,
`gcd(6,153)=3`, `gcd(6,28)=2`.

**La base módulo 30.** `treinta_iff` identifica `M(5)∩M(6)` con `M(30)`; `resuena_base30` levanta la
unión al kernel; el censo de `n ≤ 100` se parte en `33` (base) + `3` residuales `[28,56,91]` =
`36` (`censo_cien_descompone`). Es exacto, pero no explica la densidad: separa lo ya separado.

**La identidad finita.** Para los primeros `k` primos el auditor enumera `2^k` subconjuntos y comprueba
con `Fraction` que `Σ_T μ(T)/m_T − ∏(1−1/m_p) = Σ_T μ(T)(D(T)−1)/P_T`. A `k = 12` (`4096`
subconjuntos) vale exactamente; el defecto va de `5/36 = 0,138 889` (`k=2`) a `0,126 175` (`k=12`) y
converge a `0,1297`, no a cero.

**El grafo de colisiones.** Sobre los `669` primos `≤ 5000`, el grafo `gcd(m_p,m_q) > 1` es **una sola
componente conexa, 0 aislados**: `69 620` aristas, `68 841` sin tocar `{2,3}`. No hay grados de libertad
que factorizar: la hipótesis falla en la estructura entera.

**La serie.** `S(5000) = 0,627 382 524` (denominador de `2057` dígitos); su defecto frente a
`Σ μ/P_d` es `0,129 806 093`. El par `{2,3}` aporta `5/36 = 0,138 889` y el resto `−0,009 083`:
corregir solo `{2,3}` sobrecorrige. `1485/3042` libres `d ≤ 5000` tienen `D(d) > 1` (máximo `504` en
`d = 3486`); `1484` de esos `1485` contienen un primo `≥ 5`.

**El censo.** `10⁶: 372 588 = 333 333 + 39 255`; la base tiene densidad exacta `1/3` y el residuo
`0,039 255`. `ω(n)` de los resonantes `n ≤ 2000` reproduce `H73`: `4/194/464/81`.

**Auditoría.** `scripts/defecto_independencia_h75.py --verificar`: **91 263 comprobaciones, 0 fallos,
`CONFIRMADA`** (`EVIDENCIA_DEFECTO_INDEPENDENCIA_H75.json`, manifiesto `PUBLICACION_H75.json`,
esquema `defecto-independencia-h75-v1`).

**Límites declarados.** `defecto_par` es teorema para todo `a,b`; el grafo se mide hasta `5000` y **no**
se demuestra conexo para todo primo; la serie se trunca en `d ≤ 5000`; Sanna–Tron sigue siendo
literatura contrastada. El «puente» con `exact-lattice-quantiles` (`H_ELQ_91`, `L₅ = 85 085`) **no
existe en este árbol** y no se adopta; el único contacto geométrico es `6 = m_2 = m_3`, sin teorema que
lo ligue a `Z12`.

## Cierre `H76`: anatomía del grafo de colisiones — clasificación, rango ciclomático y 2-torsión

**El periodo y sus divisores (kernel).** `periodo p a = lcm(p, a)`; `periodo_dvd_iff` da la
intersección, `periodo_dvd_mul` que divide a `p·a`, y `factor_periodo` que **todo divisor del periodo
divide al producto**. De ahí que toda arista venga de un factor de `p` o del rango, no de otra parte.

**Dos construcciones y una clasificación.** `colision_cruzada` y `colision_directa` son
incondicionales. `clasificacion_arista` demuestra, con `Primo` definido a mano (`1 < n` + Euclides +
divisores triviales, porque `Nat.Prime` no existe aquí), que toda arista entre `p ≠ q` es
`(r = p ∧ r | b) ∨ (r = q ∧ r | a) ∨ (r | a ∧ r | b)`: directa desde `p`, directa desde `q` o cruzada.
No hay cuarta forma.

**Anatomía (`p ≤ 5000`).** `69 620` aristas: `1 014` solo directas, `68 253` solo cruzadas, `353` ambas;
`68 606` (98,5 %) cruzadas. Única arista mutua: `(2,3)`. `165` conectores (`r` con clase `≥ 2`), de `2` a
`2 467`; `n_2 = 224`, `n_3 = 248`, `n_5 = 143`, `n_7 = 97`, `n_11 = 62`, `n_13 = 49`. La unión de las
cliques de conector da `77 467 = Σ C(n_r,2)` aristas y contiene al grafo (razón `0,899`). Vecindad por
factor **idéntica** a vecindad por `gcd` en los `669` nodos. Grados: mínimo `1`, máximo `497` en `3361`
(luego `1321` con `482` y `241` con `464`), `42` hojas y **`49` puentes**: conexo pero no 2-conexo.

**Rango ciclomático.** `b₁ = E − V + C` en siete cortes: `87 / 1 264 / 4 217 / 14 142 / 68 952 /
233 545 / 796 376` para `p ≤ 100 / 500 / 1 000 / 2 000 / 5 000 / 10 000 / 20 000`. La razón `b₁/V²` va
de `0,1392` a `0,1556` y es **creciente**: `8 b₁ ≥ V²` en los siete cortes. La redundancia es cuadrática,
no factorizable. Ésa es la lectura honesta de «grados de libertad»: redundancia de restricciones.

**El conector es 2-torsión.** En los `1 368` pares `(p, r)` con `r ≠ p` conector, `r | p − 1` en `830`,
`r | p + 1` en `761`, ambas en `223`, **cero violaciones**: `p² ≡ 1 (mod r)`. Consecuencia medida de
`z(p) | p ± 1` (literatura; excepción `p = 5`).

**La conexidad no es local ni asintótica: el umbral es `31`.** Quitar `{2,3}` deja `68 841` aristas y `1`
componente; quitar `{2,3,5,7,11,13}` deja `68 083` aristas sobre `663` nodos y **sigue conexo**. Entre los
ocho primeros primos solo hay `10` aristas de `28` parejas y **dos componentes** (`{5,11}` y el resto, con
`grado(5) = 1`). Añadiendo un primo cada vez, el último disconexo es `29` y de `31` a `20 000` el grafo es
**conexo en todos los casos** (`2 254` de `2 262` primos): el umbral es `31`, no el infinito.

**Dos escalas.** Con conectores `r ≤ 100` ya están el `99,7 %` de las aristas pero quedan `96` componentes
(`574` de `669` primos tienen conector pequeño, `95` no). El menor conector que ata el grafo, `R*(P)`,
cumple `R*/P ∈ [0,47, 0,50)` en los seis cortes: **el esqueleto son las aristas directas de primo grande**.

**El `0,155` tiene fórmula.** Con `ρ_r = n_r/V`, el modelo de intersección aleatoria
`E ≈ C(V,2)(1 − ∏_r (1 − ρ_r²))` predice las aristas con error `+2,5 %` (`V = 95`) y `−0,8 %` (`V = 2 262`);
la razón `b₁/V²` es la densidad de ese modelo, no una constante mágica.

**Lo que el grafo no es.** Toda arista de cruce vive en el grafo de suavidad de `p² − 1` (cero excepciones),
pero ese grafo tiene `223 445` aristas y el de colisión `68 748`: la 2-torsión es necesaria, no suficiente.

**Auditoría.** `scripts/anatomia_colisiones_h76.py --verificar`: **10 499 comprobaciones, 0 fallos,
`CONFIRMADA`** (`EVIDENCIA_ANATOMIA_COLISIONES_H76.json`, manifiesto `PUBLICACION_H76.json`, esquema
`anatomia-colisiones-h76-v1`).

**Límites declarados.** `clasificacion_arista` es teorema **condicionado a `Primo`**; la primalidad la
comprueba la criba. La conexidad para todo primo **no se demuestra**, se mide en todos los primos entre
`31` y `20 000`. `b₁ ~ 0,155 V²`, `R*/P ≈ 1/2` y el modelo de intersección aleatoria (error `≤ 3 %`) son
razones medidas, no límites. `z(p) | p ± 1` y la 2-torsión son literatura más medición. No se afirma
nada sobre `Z12`; el único contacto geométrico sigue siendo `6 = m_2 = m_3`.

## Hipótesis abiertas tras `H76`: qué es teorema, qué es medición y qué falta

**Lo que ya es teorema (kernel).** `clasificacion_arista` cierra la anatomía: toda arista entre primos
distintos es directa desde `p`, directa desde `q` o cruzada. De ahí se sigue sin trabajo nuevo que la
clase de un conector `C_r = {p : r | m_p}` es una **clique** (`colision_cruzada`). Lo que falta y es
demostrable con lo que hay: `r | m_p ∧ s | m_p ↔ lcm(r,s) | m_p` (`Nat.lcm_dvd_iff`), es decir **la
familia de clases es cerrada por intersección**. Eso convierte el grafo en el `1`-esqueleto de un nervio
computable y explica el `0,899`: las `77 467` aristas de clique se repiten en las `69 620` del grafo y la
diferencia (`7 847`) se cuenta exactamente por pares de conectores. Identidad candidata:
`E = Σ_r C(n_r,2) − Σ_{r<s} C(n_{lcm(r,s)},2) + …` sobre el retículo de `lcm`.

**Lo que es medición y no teorema.**
- Conexidad: `C(P) = 1` para **todo** primo `31 ≤ P ≤ 20 000` (`2 254/2 262`); el último disconexo es
  `29`. Una prueba general pediría un sistema de cobertura de los primos por las clases `{p ≡ ±1 mod r}`
  (programa de Erdős; Hough 2015 para el problema del módulo mínimo). Es el camino real, no un atajo.
- `R*(P)/P ∈ [0,47, 0,50)`: el esqueleto lo dan las aristas directas de primo grande.
- `E ≈ C(V,2)(1 − ∏_r (1 − ρ_r²))` con error `≤ 3 %` (`Fraction`, seis cortes): el grafo se comporta
  como un **grafo de intersección aleatoria** con perfil de clases `n_r`. Predicción falsable: a
  `P = 10⁵` (`V = 9 592`) el error debe bajar de `±0,5 %`.
- El grafo de colisión es el `30,8 %` del grafo de suavidad de `p² − 1` y está contenido en él: la
  2-torsión es necesaria, no suficiente; `z(p)` selecciona mucho más que la suavidad.

**Dónde esto puede servir fuera de las matemáticas (con nombre y sin humo).**
- Los grafos de intersección aleatoria son el modelo estándar de la **predistribución de claves en redes
  de sensores** (Eschenauer–Gligor) y de la compartición segura de grupos: allí la conectividad del grafo
  de intersección es una pregunta de ingeniería. Nuestro perfil `n_r` es el análogo del tamaño de las
  clases de claves.
- La familia de clases es una **cubierta por cliques**: asignar canales o desfases a sistemas periódicos
  es colorear esa cubierta, y `b₁` mide el margen. Es el mismo objeto que el *periodic event scheduling*
  de horarios y que los conjuntos de tareas armónicas en tiempo real: el defecto por pares es la
  interferencia de liberación simultánea.
- La densidad exacta de uniones de progresiones aritméticas (con el defecto de intersecciones de orden
  superior) es la misma combinatoria que la **fiabilidad exacta de redes** y el análisis de árboles de
  fallo; y el sistema de cobertura es el lenguaje del **cribado**.

**Lo que no se va a afirmar.** Que esto sea una tecnología, que la conexidad valga para todo primo, que
`b₁/V²` tenga límite (solo razón medida), ni que el puente con `Z12` exista: el único contacto sigue
siendo `6 = m_2 = m_3`.

## Cierre `H77`: descenso a la base, cierre por `lcm` y la topología del complejo de conectores

**Lo que quedó demostrado (kernel).** `clase_cierre` da `lcm(r,s) | m ↔ r | m ∧ s | m`
(`Nat.lcm_dvd_iff`), y `clase_lcm_es_interseccion` lo lee como `C_r ∩ C_s = C_{lcm(r,s)}`: la familia
de clases de conector es cerrada por intersección. Ese era el pendiente (a) de `H76`, y era exactamente
la pieza que hacía falta para que `∪_r Δ(C_r)` fuera un complejo.

El pendiente (b), la conexidad, queda reducido a aritmética. `arista_de_divisor` da la arista
`p ~ minFac(α_p)`; `divisor_menor` la hace bajar cuando `α_p < p`; `conecta_por_descenso` prueba que
una función que decrece estrictamente fuera de la base y de las excepciones conecta todo con la base;
`conecta_de_rangos` y `conexidad_de_alfa_menor` lo instancian. Conclusión:

> conexidad de todo primo ⟸ `α_p < p` para `p ∉ {2,5}`, más el puente `5 — 31 — 3 — 2`.

**Un defecto corregido en la revisión.** La primera firma de `conecta_por_descenso` cuantificaba
`∀ p, 0 < p` y exigía la bajada en `p = 1`: `1 < f 1` y `f 1 < 1` a la vez, hipótesis insatisfacibles,
teorema vacuo. Se restringió el enunciado a `2 ≤ p` (los primos) en las tres declaraciones afectadas.
El compilador no ve este fallo; solo la lectura del enunciado.

`5` no desciende (`α_5 = 5`), pero sube a `31` y `31` baja a `3`; `11` baja a `5`. La cadena es
`11 → 5 → 31 → 3 → 2`, y es teorema por `decide`. El `2` es la raíz.

**El input aritmético, contrastado sin circularidad.** `z(p)` por divisores de `p ± 1` hasta `10⁶`, y
por iteración directa de Fibonacci sin suponer cota hasta `20 000` (0 discrepancias). Con la prueba de
minimalidad `z/q`: `z(p) | p ± 1` en todos los primos salvo `p = 5`, y `α_p < p` salvo `2,5`. Máximo
`α_p/p = 2/3` en `p = 3`.

**Ese input tiene prueba, y es de 1878.** `α_p < p` no es una ley empírica: es corolario del teorema de
Lucas, `z(p) | p − (5/p)`. Con `(5/p) = 1`, `z(p) | p − 1` y `α_p ≤ z(p) < p`. Con `(5/p) = −1`,
`z(p) | p + 1`, luego `z(p) ≤ p + 1`; `z(p) = p` es imposible (`p ∤ p+1`), así que o `z(p) < p`, o
`z(p) = p + 1`, que es par, y entonces `α_p = (p+1)/2 < p`. Solo escapan `p = 2` y `p = 5`. La medición
hasta `10⁶` **contrasta** la prueba, no la sustituye: el auditor computa `z(p)` por divisores, sin usar
Lucas, y luego verifica la conclusión — eso es lo que la hace no circular. El kernel aporta la
implicación `α_p < p ⇒ conexidad`; `H79` lleva Lucas misma al kernel.

**La corrección de encuadre, y por qué importa.** El objeto topológico es
`X = ∪_r Δ(C_r)` (cliques de conector rellenadas), **no** el complejo de bandera del grafo de
conectores `r ~ s ⇔ gcd(m_r,m_s) > 1`. La equivalencia «nervio ≃ bandera del grafo de conectores» es
**falsa**: rellenar el triángulo de una clique cambia `χ` (con `C₁={a,b,c}`, `C₂={a,b}`, `C₃={b,c}`,
`χ(unión)=1` y `χ(grafo)=0`). Lo que sí vale es la cadena

```
b₁(bandera del grafo de colisiones) ≤ b₁(X) ≤ b₁(grafo),
```

porque `X` y el grafo comparten `1`-esqueleto (verificado par a par en `p ≤ 5 000`), `X` se obtiene del
grafo adjuntando `2`-celdas, y la bandera del grafo de colisiones tiene los mismos vértices y aristas que
`X` y rellena todos los triángulos. El nervio de `{Δ(C_r)}` sí es equivalente a `X` (lema del nervio,
clásico), y es lo que se calcula: sus simplices son los `σ` con `lcm(σ) | m_p` para algún `p`.

**Medición (`GF(2)`, contrastado `GF(3)` y `GF(5)`, rangos y Betti idénticos).** Ocho cortes hasta
`2·10⁵`; `b₀ = 1` en todos (el complejo es conexo, luego el grafo también). `b₁` del complejo:
`26, 52, 115, 216, 395, 871, 1564, 2938`; `b₁` del grafo en los cinco primeros:
`4 217, 14 142, 68 952, 233 545, 796 376`. El cociente `b₁(X)/b₁(grafo)` cae de `0,0062` a `0,0005`:
rellenar las cliques mata el **`99,4 %`–`99,95 %`** de los ciclos del grafo. La redundancia cuadrática de
`H76` es casi toda «triángulos que se rellenan», no ciclos independientes.

**La conjetura, refutada.** `H77` formula `H_k = 0` para `k ≥ 2` (falsador: un corte con `b₂ > 0`) y la
mide en la misma corrida —no es una predicción pre-registrada de `H76`. Sale **refutada desde
`P = 2 000`**: `b₂ = 2, 19, 47, 80, 254, 494, 965`, con `b₂/V` creciendo de `0,0066` a `0,0536`, y la
dimensión homológica subiendo `1 → 2 → 3 → 4` (`P = 2·10⁵`). La lectura puramente `1`-dimensional es
insuficiente; hay homología superior genuina que crece.

## Hipótesis abiertas tras `H77`: qué es teorema, qué es medición y qué falta

**Lo que ya es teorema (kernel).** Cierre por `lcm` de las clases (`clase_cierre`,
`clase_lcm_es_interseccion`, `conectores_cerrados`), arista desde un divisor del rango
(`arista_de_divisor`), decrecimiento del vecino (`divisor_menor`), y **conexidad condicional**
(`conecta_por_descenso`, `conecta_de_rangos`, `conexidad_de_alfa_menor`) con el puente `5-31-3-2`
cerrado por `decide`. Falta como kernel, y es el siguiente objetivo algebraico, la **identidad de
inclusión–exclusión sobre el retículo de `lcm`**:
`E = Σ_r C(n_r,2) − Σ_{r<s} C(n_{lcm(r,s)},2) + …`, que es la cara combinatoria del lema del nervio y
explicaría el `0,899` de `H76` término a término.

**Lo que es medición y no teorema.**
- `α_p < p` (equivalentemente `z(p) | p ± (5/p)`): ley de aparición de Fibonacci, medida hasta `10⁶`
  con prueba de minimalidad y contrastada exhaustivamente hasta `20 000`; **pero no es un hueco
  abierto**: es el teorema de Lucas (1878). Lo que falta es su formalización en este kernel (`H79`).
- Escala de `b_k`: `b₁/V ∈ [0,16, 0,18]` y `b₂/V` creciente (`0,0066 → 0,0536`). Hipótesis falsable:
  para cada `k` fijo, `b_k/V` converge. Falsador: un `k` cuyo cociente deja de estabilizarse entre
  `5·10⁵` y `10⁶`. Requiere los cortes grandes; el cálculo exacto sobre `GF(2)` es viable pero costoso.
- Torsión: los Betti coinciden en `GF(2)`, `GF(3)` y `GF(5)`, pero eso no prueba que `H_*(X;ℤ)` sea
  libre. Falta la forma normal de Smith sobre `ℤ`.
- Lectura espectral: el `1`-esqueleto es, numéricamente, un grafo de intersección aleatoria con perfil
  `n_r` (`H76`, error `≤ 3 %`). La pregunta real es si el gap espectral de `PGL₂(F_p)` que produce la
  ley de aparición se ve en el grafo de colisiones; hoy no hay ni enunciado preciso.

**Dónde esto sirve fuera de las matemáticas (con nombre y sin humo).** El complejo `X` es una
**cubierta por cliques con intersecciones contractibles**: es el objeto estándar de la *coordinación de
sistemas periódicos* (asignación de fases y canales, *periodic event scheduling*) y de la **fiabilidad
exacta de redes** (uniones de progresiones aritméticas con defecto de orden superior). `b₁(X)` mide el
margen de redundancia que **no** se puede eliminar reasignando; `b₂` mide los obstáculos de orden
superior. `X` es casi un árbol de cliques (`b₁ ≈ V/6`) pero tiene homología superior que crece: eso es
una afirmación medible, no una metáfora.

**Lo que no se va a afirmar.** Que `z(p) | p − (5/p)` esté formalizado aquí (es de Lucas, 1878, y
`H79` lo lleva al kernel), que `b_k/V` tenga límite, que `X` sea libre
de torsión, ni que exista un puente con `Z12` o con «geometría sagrada»: el único contacto sigue siendo
`6 = m_2 = m_3`, y dos igualdades no son una teoría.

## Cierre `H78`: Lucas en el kernel, la densidad de cada conector y la forma de Smith

**Lo que quedó demostrado (kernel).** `LucasDescensoH78.lean` cierra el input aritmético que `H77`
dejó como cita. De la parte aritmética de Lucas —`z(p) | p − 1 ∨ z(p) | p + 1`, que entra como
hipótesis `hdiv`— se sigue `alfa z < p` (`alfa_menor_de_divisor`, tres casos, sin usar la minimalidad
del período); todo entero `≥ 2` tiene un factor primo (`existe_primo_dvd`, inducción fuerte, sin
`Nat.minFac` ni teorema fundamental); y con el puente `5 — 31 — 3 — 2` **todo primo conecta con
`m_2`** (`conexidad_de_lucas`). La diferencia con `H77` no es de grado: allí la conexidad era
`α_p < p ⇒ conexidad` con `α_p < p` medido; aquí la implicación se instancia con un teorema, y el
descenso se cuantifica sobre `Primo` porque el paso aritmético sólo está probado para primos.

**Lo que quedó medido (densidades).** `δ(C_ℓ) = ℓ/(ℓ²−1)` para primo impar,
`δ(C_{2^e}) = 2/(3·2^e)`, `δ(C_{ℓ^e}) = ℓ^{2−e}/(ℓ²−1)`, y el producto de las potencias de primos
distintas. Sobre los `25 997` primos `≤ 3·10⁵` y con banda exacta `1/400`, el máximo desvío es
`0,001080`. La ley multiplicativa **falla si y sólo si `10 | r`**: `δ(C_10) = 0,035543` frente a
`5/72 = 0,069444`. La fuente está comprobada, no supuesta: `2 | m_p ⟺ v_2(z(p)) ≥ 2` y
`5 | m_p ⟺ 5 | z(p)`, y entre los primos con `5 | z` sólo `924/5 397 = 44/257` tienen `v_2(z) ≥ 2`
frente a la base `8 682/25 997`. La anticorrelación se mide; no se demuestra.

**La identidad de `χ`, con indicador.** `χ = Σ_{σ≠∅} (−1)^{|σ|−1} 1[n_{lcm σ} > 0]` con
`n_L = #{p : L | m_p}`: los ocho valores de `H77` (`−25, −49, −95, −168, −317, −633, −1119,
−2085`) se reproducen desde los símplices, y hasta `P = 20 000` coinciden con `Σ_k (−1)^k b_k` de
`GF(2)`. Que el nervio y `X` den el mismo Betti es la sombra numérica del lema del nervio, no su
prueba.

**Profundidad.** `s(p) = minFac(α_p)` baja estrictamente fuera de `{2,5}`, `s(5) = 31`,
`s(31) = 3`; la cadena de `11` es `11 → 5 → 31 → 3 → 2`. `h(p)` llega a `11` en `p = 86 371`; la
distribución no es monótona (`h = 4` tiene más primos que `h = 3`, por el paso por `5`).

**La torsión, respondida en tres cortes.** La forma normal de Smith de cada diferencial del nervio en
`P = 1000, 2000, 5000` no tiene un solo factor invariante mayor que `1`: `H_*(X; ℤ)` es **libre** en
esos cortes, y los Betti (`[1,26,0,0]`, `[1,52,2,0,0]`, `[1,115,19,0,0]`) coinciden con `H77`. Es la
deuda «falta la forma normal de Smith sobre `ℤ`» de la lista anterior, cerrada donde el álgebra lineal
es barata: la respuesta no se extrapola a `P > 5 000`.

**Lo que no se afirma.** Que `δ(C_r)` *sea* esa fracción en el límite (es banda medida, no teorema);
que la multiplicatividad valga sin excepción (se refuta en `10 | r` y se explica con una
anticorrelación medida); que el lema del nervio esté formalizado (es clásico y aquí sólo se usa el
cierre por `lcm` de `H77`); que no haya torsión por encima de `P = 5 000`; y nada sobre `Z12` o
«geometría sagrada»: el único contacto con la parte geométrica sigue siendo `6 = m_2 = m_3`.

## Cierre `H79`: el desplazamiento 2-ádico de `z(p)`, las ocho clases y la cascada del `2`

**Lo que quedó demostrado (kernel).** `ClasesDosAdicasH79.lean` formaliza las consecuencias
2-ádicas de la congruencia `z | p − (5/p)`, en el único primo que la congruencia no ve. La fuente es
la *identidad maestra* `u^n = (−1/p)` con `u = −φ²` y `n = (p − (5/p))/2`; como no hay `F_p[√5]` en el
core, entra como **hipótesis** y el kernel demuestra lo que de ella se sigue: `existe_descomposicion`
(todo `n ≠ 0` es `2^k · o` con `o` impar), `v₂_dvd_iff`, y sobre todo **`desplazamiento`** —de
`z | 2n` y `z ∤ n` sale `v₂ z = v₂ n + 1`—, que es el contenido entero de la identidad por el lado
del `2` y no usa ni la primalidad ni el signo de `5`. Con `v₂_dvd_mono` (`z | m ⟹ v₂ z ≤ v₂ m`) se
prueban las ocho clases: cinco valores exactos (`0, 0, 1, 1, 2`), la fórmula `v₂ z = v₂(p+1)` en
`(7, −1)`, la cota `v₂ z ≤ 1` en `(5, +1)` y la cota `v₂ z ≤ v₂((p−1)/2)` en `(1, +1)`. Además
`dos_dvd_periodo_iff` (`2 | periodo ⟺ 4 | z`) y `cinco_dvd_de_z` (`5 | z ⟹ p ≡ ±1 mod 5`).

**Lo que quedó medido (las ocho clases).** Sobre los `78 498` primos `≤ 10⁶`, agrupados por
`(p mod 8, (5/p))`: las cinco constantes y la fórmula de `(7, −1)` se cumplen sin excepción en
`58 982` primos. En `(5, +1)` la cota `≤ 1` se reparte mitad y mitad (`4 901` con `0`, `4 884` con
`1`). En la clase libre `(1, +1)` la cascada es geométrica: `P(v₂ z = 0) = P(v₂ z = 1) = 1/6`,
`P(v₂ z = j) = 1/(3·2^{j−2})` para `j ≥ 2`, y `P(v₂ z ≥ 2) = 2/3` medido `0,66985` dentro de `±1/60`.
La serie geométrica suma exactamente `1` en `Fraction`.

**La identidad maestra, medida.** El auditor evalúa `u^n` en `F_p[√5]` para los `78 496` primos
impares `≠ 5` y comprueba `u^n = (−1/p)`; el desplazamiento separa `39 174` primos con signo `+1`
(`z | n`) de `39 322` con signo `−1` (`z | 2n`, `z ∤ n`). Es medición, no teorema.

**El carril del `5`.** `cinco_dvd_de_z` sólo prueba `p ≡ ±1 mod 5`. La medición ve que de los
`16 350` primos con `5 | z`, **todos** tienen `p ≡ 1 mod 5`; el refinamiento es dato.

**Auditoría.** `python3 -B scripts/clases_dos_adicas_h79.py --verificar`: **526 669 comprobaciones, 0
fallos, `CONFIRMADA`** en 87 s, en `EVIDENCIA_CLASES_DOS_ADICAS_H79.json`; manifiesto
`PUBLICACION_H79.json`, esquema `clases-dos-adicas-h79-v1`.

**Lo que no se afirma.** Que la identidad maestra esté formalizada (entra como hipótesis); que `z`
sea el orden en `F_p[√5]` (se comprueba numéricamente para `p < 200`, no en el kernel); que la
cascada o el reparto mitad-y-mitad sean leyes de límite (son bandas medidas); que `5 | z ⟹ p ≡ 1
mod 5` sea teorema (es dato del rango); y nada sobre `Z12` o «geometría sagrada»: el único contacto
sigue siendo `6 = m_2 = m_3`.

## Cierre `H80`: el carril del `5` cerrado, el defecto de Helly corregido y la ley `ℓ/(ℓ²−1)`

**Lo que quedó demostrado (kernel).** `ClasesDosAdicasH79.lean` §8 añade once teoremas que cierran el
carril del `5` por el lado de la necesidad. Bajo la forma refinada de Lucas —`p ≡ ±1 mod 5 ⟹ z | p−1`,
`p ≡ ±2 mod 5 ⟹ z | p+1`, **hipótesis**— la tabla de filas `cinco_no_dvd_de_dos`,
`cinco_no_dvd_de_tres`, `cinco_no_dvd_de_cuatro` da `cinco_dvd_z_imp_mod_cinco` y su versión de una
línea `carril_cinco_cerrado`: para todo primo `p ≠ 5`, `5 | z(p) ⟹ p ≡ 1 mod 5`. La excepción `p = 5`
está formalizada aparte (`cinco_dvd_z_excepcion`), la dirección útil para el grafo también
(`carril_cinco_direccion`: `p ≡ 4 mod 5 ⟹ 5 ∤ z(p)`), y el esqueleto `(2, 5)` queda como `4 · 4 = 16`
clases (`esqueleto_dos_cinco`, `carril_dos_impar`, `carril_cinco_no_nulo`), que es `φ(40)`.

**El converso, refutado.** `p ≡ 1 mod 5` no fuerza `5 | z`: de `19 617` primos `≤ 10⁶` en esa clase,
`3 267` no lo cumplen, y **todos** los fallos tienen `(p − 1)/z(p) ≡ 0 mod 5` — el `5` se queda en el
cofactor. Necesidad y converso no son intercambiables y el puente ya no los trata como equivalencia.

**La ley que apareció midiendo.** Con `n = (p − (5/p))/2`, condicionando a `ℓ | n` y sobre los
`78 495` primos `≤ 10⁶` salvo `2, 3, 5`, se cumple para `ℓ ≤ 31`:

```
P(ℓ | z) = P(ℓ | n) · P(ℓ | z | ℓ | n) = 1/(ℓ−1) · ℓ/(ℓ+1) = ℓ/(ℓ²−1),
```

con cola geométrica `P(v_ℓ z = 0) = 1/(ℓ+1)`, `P(v_ℓ z = j) = ((ℓ−1)/(ℓ+1))ℓ^{−(j−1)}` (`j ≥ 1`). El
producto es exacto en `Fraction`; las tres densidades son mediciones con bandas escritas antes de
correr. El modelo del elemento aleatorio del `ℓ`-Sylow —`(ℓ−1)/ℓ`— queda **refutado**: el exceso es
`1/(ℓ(ℓ+1))` en todas las filas (`1/12` en `ℓ = 3`, `1/30` en `ℓ = 5`). En `ℓ = 5` el conjunto
condicionante es exactamente `{p ≡ 1 mod 5}` y su átomo son los mismos `3 267` testigos del converso.

**La forma afilada, exacta sin estimar la cola.** Como `P(v_ℓ z ≥ 2 | ℓ | n)` es la cola geométrica
sumada desde `j = 2`, la ley predice `P(v_ℓ z ≥ 2) = P(v_ℓ z = 0) = 1/(ℓ+1)`. El conteo `N − c₀ − c₁`
no depende del corte del histograma, así que la comprobación es exacta: `ℓ = 2, 3, 5, 7, 11, 13, 17,
19, 23, 29, 31` dan `26 156/26 142`, `9 793/9 781`, `3 267/3 278`, `1 602/1 646`, `654/673`,
`478/481`, `263/264`, `211/241`, `149/146`, `89/85`, `87/73` (átomo frente a cola alta), todas dentro
de la banda `max(1/200, (1/(ℓ+1))/10) + 30/N`. El átomo y la cola alta pesan lo mismo y el nivel
intermedio se lleva `(ℓ−1)/(ℓ+1)`: la ley queda determinada por el átomo y la razón `1/ℓ`.
`1/(ℓ+1)` es también `|B|/|GL₂(F_ℓ)|` (un Borel, índice `ℓ+1`) y `1/|P¹(F_ℓ)|`, pero eso no da
mecanismo: una condición de escisión tiene densidad `1/2`, no `1/(ℓ+1)`. La simetría
`P(v ≥ 2) = P(v = 0)` es la predicción pre-registrada de `H81`, más fuerte que el átomo.

**El defecto de Helly, corregido.** `b₁(X) − b₁(nervio)` es cero por el lema del nervio; el defecto con
contenido compara `X` con el *flag complex* del grafo de colisiones. Medido: `b₁(Flag) = 0` hasta
`P = 500` y `2` en `P = 2 000`, frente a `b₁(X) = 5, 10, 12, 18, 26, 52`: `δ_Helly` es `b₁(X)` salvo
dos unidades en el corte mayor. En `P = 2 000` sólo `21 155` de `494 365` triángulos del flag son de
`X`, y esos triángulos no-Helly sostienen `50` de los `52` ciclos. `b₁(X)` reproduce el nervio de `H77`
en `1 000` (`26`) y `2 000` (`52`).

**Torsión: `H₁` es libre donde se mide.** SNF exacta sobre `ℤ` en `P = 100, 200, 300`: `82`, `261`,
`550` invariantes, todos `1`, rango igual al de `F₂`. Detección modular con `ℓ ≤ 31` en `P ≤ 500`: el
rango sobre `F_ℓ` coincide con el de `ℚ` en todas las filas. Corrección del plan, escrita antes de
medir: el rango módulo `ℓ^k` con pivoteo en unidades es el mismo que módulo `ℓ`, así que las
multiplicidades exigen SNF exacta y la detección modular se limita a `k = 1`.

**Auditoría.** `scripts/carril_cinco_h80.py --verificar`: **78 713 comprobaciones, 0 fallos,
`CONFIRMADA`**; `scripts/helly_torsion_h80.py --verificar`: **78 comprobaciones, 0 fallos,
`CONFIRMADA`**; evidencias `EVIDENCIA_CARRIL_CINCO_H80.json` y `EVIDENCIA_HELLY_TORSION_H80.json`,
manifiesto `PUBLICACION_H80.json` (esquema `publicacion-h80-v1`) con los diez archivos sellados por
`sha256`.

**Lo que no se afirma.** El refinamiento de Lucas es hipótesis; el converso está refutado, no
demostrado en negativo. Las leyes `ℓ+1` y `ℓ/(ℓ²−1)`, la densidad `1/(ℓ−1)` y la equidistribución de
las `16` clases de `Q(ζ₄₀)` son mediciones (la segunda apoyada en Dirichlet, no formalizado). Nada de
`H80b` es teorema: `X` no está en Lean, la SNF cubre tres cortes y la torsión impar se descarta sólo
para `ℓ ≤ 31` y `P ≤ 500`. Y el `1/(ℓ+1)` sigue sin modelo: es la deuda abierta de `H81`, no una
pista de «geometría sagrada».

## Cierre `H81`: la ley es del orden, el corrimiento es de la potencia y el `2` es de residuos

**La pregunta y la respuesta.** `H80` dejó el átomo `1/(ℓ+1)` sin mecanismo y la simetría
`P(v ≥ 2 | ℓ|n) = P(v = 0 | ℓ|n)` medida sólo sobre Fibonacci. `H81` no ataca el átomo: comprueba de qué
depende la ley. Seis recurrencias, `Δ ∈ {5, 8, 13, 20}`, `ℓ ∈ {3, 5, 7, 11, 13}`, `p ≤ 10⁶` (`78 493`
primos). La ley `v = max(0, k − G)` con `G` geométrica de razón `1/ℓ` se cumple en las cuatro familias
libres en `80` celdas, peor desvío `2/77 = 0.025974` en `pell`/`ℓ = 7`; las bandas `4σ + 1/200` y el
tope de celdas se fijaron por regla antes de medir. `Q(√5)` no es la causa.

**El corrimiento, que sí es teorema.** `u_phi2 = u_fib²` y `u_phi3 = u_fib³` en todos los primos
(comparando en la base de `√5`, `√20 = 2√5`; una versión anterior mezclaba bases y daba `5 128` fallos
falsos). El kernel demuestra `orden_potencia`: bajo `hOrd`, `ord(u^m) = a/gcd(a,m)`, de donde
`v_ℓ(z(u^m)) = max(0, v_ℓ(z(u)) − v_ℓ(m))`. Comprobado punto a punto en `12` parejas familia × `ℓ`
sobre `78 493` primos, `0` malos: sólo se mueven los primos que dividen a `m`, y se mueven exactamente
una unidad.

**Las marginales, con la densidad separada.** `P(ℓ^k | n) = 1/(ℓ^(k−1)(ℓ−1))` es divisibilidad;
la valoración es la diferencia, `P(v_ℓ(n) = k) = 1/ℓ^k` (`k ≥ 1`). De ahí, en `Fraction`,
`P(v=0) = (ℓ²−ℓ−1)/(ℓ²−1)`, `P(v=1) = 1/(ℓ+1)`, `P(v≥2) = 1/(ℓ²−1)`, y la identidad de `H80` sale
como consecuencia: `1 − P(v=0) = ℓ/(ℓ²−1)`. La identidad exacta correcta es
`P(v=1) + P(v≥2) = P(ℓ|z) = ℓ/(ℓ²−1)`; la demanda anterior `= 1/(ℓ−1)` era error propio, refutado por
el auditor con `20` fallos `marginal_densidad` y ya corregido. Aparece además
`P(v=1) = P(v=0 | ℓ|n) = 1/(ℓ+1)`, que es la simetría de `H80` en su forma más limpia. El auditor hace
dos lecturas: agregando la ley con el histograma de `k` medido (sin densidad) y con las formas cerradas
(con Chebotarev); las dos pasan.

**El `2`, documentado y no adjudicado.** En `fib`, `phi3` y `d13`, en `k = 1` el valor es determinista
por `p mod 8`: `p ≡ 1 mod 4` da `v = 0`, `p ≡ 3 mod 4` da `v = 1`. En `pell`, `k = 2` sólo ocurre para
`p ≡ 3 mod 8` y los `19 651` primos tienen todos `v = 2`. `phi2` cae en `v = 0` por el corrimiento. Y
`3+φ` está partido casi por la mitad en todas las clases: la rigidez es del elemento, no del campo. La
pregunta para `H82` queda concreta: dentro de `ℓ | n`, ¿es `v = g` una unión de clases `p mod ℓ^(g+1)`?

**Auditoría.** `scripts/universalidad_h81.py --verificar`: **1 117 665 comprobaciones, 0 fallos,
`CONFIRMADA`** (`EVIDENCIA_UNIVERSALIDAD_H81.json`, esquema `universalidad-h81-v1`); cruce
`orden(u) == zeta_div` en `17 981` primos `≤ 2·10⁵`, `0` malos. `--verificar-readme` exige las cuatro
tablas **literales** en `README.md` §93. `PUBLICACION_H81.json` (esquema `publicacion-h81-v1`) sella
ocho archivos por `sha256`. Kernel: `UniversalidadH81.lean`, `13` teoremas y una definición, `172` jobs,
`0 sorry`, axiomas estándar.

**Lo que no se afirma.** La ley es medición con banda, no teorema de límite. `P(ℓ^j | n)` es Chebotarev,
no formalizado; sólo la lectura agregada lo evita. El cruce del orden se limita a `2·10⁵`. El `2` no se
adjudica. El universo excluye `2, 3, 5, 11, 13`. `u_(4,−1) = u_fib³` se comprueba módulo `p`, no es
teorema sobre `Q(√5)`. Y no hay puente con `Z12`: el único contacto sigue siendo `6 = m₂ = m₃`.
