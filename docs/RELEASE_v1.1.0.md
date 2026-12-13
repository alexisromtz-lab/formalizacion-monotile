# v1.1.0 — el bloque H115–H123 y una auditoría de axiomas independiente del índice

Esta nota describe el árbol de trabajo desde `8d79ddf`. **No sustituye ni republica `v1.0.0`**:
el artefacto de 118 módulos con su DOI sigue siendo la referencia citable, y esta versión no lo
toca. Lo que cambia es el árbol (127 módulos) y la evidencia que lo acompaña.

## 1. Qué añade el árbol

Nueve módulos nuevos, `H115`–`H123`, que cierran la cadena del signo y del periodo de Pisano para
todo `m`, no solo para primos, y caracterizan el único caso que el criterio binario no puede decidir.

| Módulo | Contenido | Teoremas |
|---|---|---|
| `ClaseUnoModCuatroH115` | la clase `p = 1 (mod 4)` **no** decide el signo: `29` da `+1`, `41` da `-1` | 19 |
| `CriterioEscisionH116` | en primos escindidos el signo es un solo bit: `c = -1` si y solo si `4 ∣ ord(phi)` | 26 |
| `CriterioUniversalH117` | el criterio vale para todo `m ≥ 3`; lo único que lo rompe es el tercer caso de `H111` | 26 |
| `PisanoOrdenH118` | el periodo de Pisano **es** el orden de `phi`, así que hereda `H117` sin primalidad | 16 |
| `ExistenciaPisanoH119` | el periodo existe para todo `m ≥ 1`, con cota `m * m` | 20 |
| `RangoIncondicionalH120` | dicotomía, parte 2-ádica y criterio sin tercer caso, sin pedir `EsRango` como dato | 6 |
| `AparicionPisanoH121` | el rango de aparición clásico `α(m)` y el teorema de Wall | 19 |
| `TorreDosTercerCasoH122` | el escalar de la torre de `2` es `c = 2^(k-1)+1`, luego **todo** `2^k` con `k ≥ 3` es tercer caso | 12 |
| `TercerCasoExponentesH123` | dos bloques coprimos: el tercer caso es `σ_u ≠ σ_v`, con `σ_q = ε_q^(a/a_q)`; el exponente puede cambiar el signo | 9 |

Total: **153 teoremas**, todos en `[propext, Quot.sound]`.

El núcleo constructivo (`H92` en adelante) queda en **32 módulos y 546 teoremas con nombre** sin
`Classical.choice`; desde `H82`, **42 módulos y 737 teoremas**. Sobre el entorno compilado, esos 32
módulos son 1 208 constantes y ninguna usa `Classical.choice` (§2).

### 1.1 El escalar exacto de la torre de `2` (`H122`)

`H117` dejó dicho que `4 ∣ o` solo mide `c ≠ +1`, y `H113` localizó el tercer caso en la torre de
`2` o en el desacuerdo `CRT` entre bloques, pero no había ley para la torre: se conocían `c_8 = 5`,
`c_16 = 9`, `c_32 = 17` y nada más. `H122` prueba en el kernel, para todo `k ≥ 3`,

| teorema | contenido |
|---|---|
| `fib_cuad` | `F_(4a-1) = F_(2a-1)^2 + F_(2a)^2`, la parte racional de `phi^(4a) = (phi^(2a))^2` |
| `escalar_torre_dos` | `F_(2·α(2^k)-1) = 2^(k-1) + 1 (mod 2^k)`, con `α(2^k) = 3·2^(k-3)` de `H106` |
| `tercer_caso_torre_dos` | `c ≠ 1` y `c ≠ -1 (mod 2^k)`: **todo** `2^k`, `k ≥ 3`, es tercer caso |
| `involucion_escalar_torre_dos` | `c^2 = 1 (mod 2^k)`: el escalar tiene orden exactamente `2` |
| `criterio_falla_torre_dos` | `4 ∣ ord(phi)` y `c ≠ -1`: el criterio de `H116` no se refuerza ni en potencias de primo |

The paso inductivo no usa congruencias nuevas: `α(2^(k+1)) = 2α(2^k)`, así que
`c_(k+1) = c_k^2 + F_(2α)^2` es una igualdad exacta en `Int`, y `2^k ∣ F_(2α)` hace invisible el
cuadrado. La base es `c_8 = F_5 = 5`. Todo el módulo queda en `[propext, Quot.sound]`, sin
`Classical.choice`, y compila en **6.3 s** (254 jobs). Falsador: tres instancias en el kernel
(`c_8 = 5`, `c_16 = 9`, `c_32 = 17`) y la fórmula verificada numéricamente para `k = 3…15` antes de
escribir Lean; el recibo de axiomas no ve `Classical.choice` en ninguna de sus 12 constantes.

### 1.2 El tercer caso entre dos bloques, con exponentes (`H123`)

`H113` comparaba los signos **finales** de los bloques, pero el signo que ve un bloque es su
potencia `ε_q^(a/a_q)`, no su escalar local. `H123` separa las dos capas:

| teorema | contenido |
|---|---|
| `uniforme_sube_gen` | un signo uniforme sube al producto coprimo para un `c` cualquiera |
| `tercer_caso_dos_bloques` | con `u, v` coprimos y `≥ 3`, y `u ∣ c - su`, `v ∣ c - sv`, se tiene `(u v ∤ c ∓ 1) ⇔ su ≠ sv` |
| `tercer_caso_exponentes` | versión con `EsRango`: `(u v ∤ c ∓ 1) ⇔ ε_u^(a/a_u) ≠ ε_v^(a/a_v)` |
| `quince_exponentes`, `veintiuno_exponentes` | `15` y `21`: los dos bloques ven `-1` en local, pero el exponente invierte uno |

El umbral `3` es el contenido real: en `u = 2` los representantes `+1` y `-1` coinciden, el bloque
no fija nada, y por eso `6` no es tercer caso aunque `c_3 = -1`. La prueba solo usa `natAbs`,
`Nat.le_of_dvd` y `omega`; el módulo queda en `[propext, Quot.sound]` y compila en **7.1 s**
(193 jobs). El mismo recibo lo ve como 9 teoremas y ninguna constante con `Classical.choice`.

**Oráculo (H125).** `scripts/evidencia_tercer_caso_h125.py` sella en
`EVIDENCIA_TERCER_CASO.json` la tabla completa del tercer caso hasta `m = 10000` (37 034
comprobaciones, 0 fallos) y la ley de dos bloques sobre 7 040 pares coprimos. Escrito para que un
tercero lo rompa sin instalar Lean: `--verificar` recalcula desde cero y exige igualdad byte a byte
con el sello `sha256`; `--sellar` lo reescribe. La densidad medida es `6998 / 9998`.

## 2. La auditoría de axiomas

El índice curado (`INDICE_PROGRESIVO.json`) pregunta los axiomas de 2 311 teoremas. Este recibo
pregunta los de **todas** las constantes, con dos pasadas que no comparten método.

**Pasada textual.** Enumera por su cuenta cada `theorem` del árbol, con nombre cualificado, y
consulta `#print axioms` en lotes; si un lote falla lo **biseca** (antes bajaba a consultas
individuales: con 5 000 nombres y un solo nombre que Lean no sabe parsear, eso son 5 000 procesos
de dos segundos).

| | |
|---|---|
| módulos | 126 |
| teoremas declarados / resueltos | 25 927 / 25 927 |
| fuera del techo declarado | 0 |
| sin resolver | 0 |
| `sorryAx` | 0 |

Reparto: `propext` 24 610, `Quot.sound` 23 978, `Classical.choice` 23 092. Es decir, 1 317
teoremas no usan ningún axioma y 2 835 no usan `Classical.choice`.

**Pasada sobre el entorno compilado.** La textual tiene un techo propio: solo ve lo que un regex
encuentra en el fuente. La segunda pasada pregunta al `.olean` —`env.constants`, con el módulo que
Lean le asigna a cada constante— y calcula los axiomas con `Lean.collectAxioms`, el mismo colector
que usa `#print axioms`; así entran también las constantes **privadas**, que `#print` no sabe
parsear. Sobre este árbol, tras `lake build` (254 jobs, RC 0):

| | |
|---|---|
| módulos con constantes | 125 (el de raíz solo importa) |
| constantes | 31 237 |
| con respuesta | 31 237 |
| fuera del techo declarado | 0 |
| `sorryAx` | 0 |
| constantes de clase `axiom` u `opaque` propias | 0 |

Por clase: `thm` 29 172, `def` 1 923, `ctor` 50, `induct` 38, `rec` 38. El árbol **no declara
axiomas propios**: todo lo que aparece viene de Lean core.

Lo que la pasada textual no veía son **3 245 teoremas (12 %)**. No son
teoremas nuevos demostrados a mano: son los `have` anónimos (`foo._proof_1_3`), los `_simp_*` y las
ecuaciones que genera el compilador (`Box.mk.injEq`, `Pt.mk.sizeOf_spec`). Aun así son constantes
con prueba, y una prueba puede arrastrar un axioma: por eso se auditan.

El núcleo constructivo, medido sobre el entorno y no sobre el texto: **32 módulos, 1 208
constantes, 0 con `Classical.choice`**. En total, 23 824 de las 31 237 constantes usan
`Classical.choice` en algún punto; el techo lo permite y el README lo declara como deuda.

El recibo guarda `sha256` por módulo y el commit auditado, así que es reproducible sin depender de
la fecha ni del entorno.

### Qué mide y qué no

Mide que **ninguna constante del árbol excede el techo declarado** `[propext, Quot.sound,
Classical.choice]`, tanto en el texto como en lo compilado. No afirma que el árbol sea libre de
`Classical.choice`: 75 de los 127 módulos lo arrastran en al menos un teorema, y eso es deuda
declarada en el README, no un hallazgo.

Lo que sigue fuera de alcance, dicho sin adornos: la pasada de entorno lee el `.olean`, así que vale
exactamente lo que valga el build del que sale (el recibo anota el commit y el `sha256` de cada
fuente); no recompila ni compara fuente contra binario. Y `Lean.collectAxioms` recorre el valor y el
tipo de cada constante: no inspecciona, por ejemplo, el contenido de un `opaque` ajeno —no hay
inguno propio— ni prueba que los `.olean` no estén manipulados, que es otro problema distinto.

## 3. Deuda declarada

1. **`Classical.choice`** en 75 de 127 módulos, concentrado en los certificados `Hat` y en la
   topología de `H21`–`H90`. El techo público lo incluye; el núcleo constructivo `H92`+ no lo usa.
2. **El tercer caso de `H111`.** `H122` lo caracteriza en la torre de `2` y `H123` resuelve el
   desacuerdo entre dos bloques coprimos con signos locales `±1`. Queda la tabla completa para
   `m = 2^k·n` en Lean: el bloque `2` no distingue `±1` cuando `k ≤ 1`, y para `k ≥ 3` el bloque
   `2^k` es uniforme solo si `a/α(2^k)` es par. La regla está sellada numéricamente en
   `EVIDENCIA_TERCER_CASO.json` (0 discrepancias hasta `10^4`) pero **no formalizada**; ese es
   `H123b`.
3. **La crónica del README.** Llega hasta `H81`; los 42 módulos siguientes están documentados en
   sus docstrings y en el índice, no en la narración.
4. **El remoto.** El repositorio no tiene ningún remoto configurado (`git remote -v` vacío): lo que
   hay en `main` es local. Ni el DOI `v1.0.0` ni esta nota publican nada por sí solos.

## 4. Verificar

```bash
lake build && python3 scripts/auditar_axiomas.py     # build + recibo: 31 237 constantes, ~1 min 46 s
python3 scripts/auditar_axiomas.py --stdout          # el recibo a pantalla, sin escribir archivo
python3 scripts/indice_progresivo.py --verificar     # índice vs árbol: INTACTO (127 módulos)
python3 -B scripts/evidencia_tercer_caso_h125.py --verificar   # oráculo del tercer caso
```

El recibo es byte-determinista: dos corridas seguidas dan el mismo `sha256`
(`RECIBO_AUDITORIA_AXIOMAS.json`), porque no lleva fecha. Sale con RC 1 si alguna constante excede el techo o si la
sonda de entorno no devuelve tantas filas como constantes declara.
