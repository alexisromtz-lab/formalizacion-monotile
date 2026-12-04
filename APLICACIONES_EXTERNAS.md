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

* **12 módulos** `.lean`, **12 hojas** Merkle, **27 teoremas** con axiomas preguntados a Lean.
* Raíz Merkle: `12a8e69aaf75ce2bb8c373dc1865e1baecb73553a12ed55e2b6aa922dc8fc8b5`.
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

Para el paquete autónomo, `scripts/verificar_geometria_b2b.py` (179 líneas, stdlib pura, sin
imports internos) recalcula el anillo y valida `RECIBO_B2B.json`; un byte cambiado en el recibo
devuelve RC 1. El `--self-test` del kernel lo ejecuta extremo a extremo y comprueba ambos RC.

---

## Cómo reproducir

```bash
# motor: paridad con Lean y benchmark, sin instalar Lean
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/kernel_separacion_exacta.py --self-test
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/kernel_separacion_exacta.py --benchmark

# recibo B2B y su verificacion autonoma
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/kernel_separacion_exacta.py --recibo-b2b
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/kernel_separacion_exacta.py --verificar-recibo

# testigo extremo H9a (mide, no prueba)
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/testigos_h9.py

# oraculo H10 y su evidencia (refutacion del parche incluida)
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/testigos_h10_exacto.py --generar
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/testigos_h10_exacto.py --verificar

# verificador B2B autonomo (sin imports internos)
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verificar_geometria_b2b.py RECIBO_B2B.json

# recibo y gate (requiere Lean en PATH, p. ej. ~/.elan/bin)
export PATH="$HOME/.elan/bin:$PATH"
python3 scripts/indice_progresivo.py --verificar
python3 scripts/indice_progresivo.py --recibo-merkle
```

El `--self-test` tarda ~17 s y cubre 1 693 938 casos; el `--benchmark` es determinista en sus
conteos (la raíz no cambia), aunque los milisegundos dependen de la máquina, por eso el cociente
se calcula dentro de la misma corrida.

---

## Resumen en una tabla

| oferta | quién la usa | qué se lleva | cifra que la sostiene |
|---|---|---|---|
| **A. Gate Merkle Lean 4** | equipos con CI de Lean 4 | índice + recibo determinista, RC por contenido | 12 módulos, 27 teoremas, raíz `12a8e69a…`, 0 axiomas nuevos |
| **B. Verificador sin ε** | nesting textil, CAD, prensa de corte | prefiltro entero de separación en `ℤ[ζ₁₂]` | 95.01 % en el parche real, 1.70× CPU; 94.85 % y 2.4–2.8× en benchmark; 0 error de redondeo |

Las dos ofertas comparten la misma frontera de confianza: lo que está probado se cita con su
nombre y sus axiomas; lo que no, se declara como hueco y tiene falsador. Esa separación es el
producto, no un detalle de presentación.
