# v1.1.0 — el bloque H115–H121 y una auditoría de axiomas independiente del índice

Esta nota describe el árbol de trabajo desde `8d79ddf`. **No sustituye ni republica `v1.0.0`**:
el artefacto de 118 módulos con su DOI sigue siendo la referencia citable, y esta versión no lo
toca. Lo que cambia es el árbol (125 módulos) y la evidencia que lo acompaña.

## 1. Qué añade el árbol

Siete módulos nuevos, `H115`–`H121`, que cierran la cadena del signo y del periodo de Pisano para
todo `m`, no solo para primos.

| Módulo | Contenido | Teoremas |
|---|---|---|
| `ClaseUnoModCuatroH115` | la clase `p = 1 (mod 4)` **no** decide el signo: `29` da `+1`, `41` da `-1` | 19 |
| `CriterioEscisionH116` | en primos escindidos el signo es un solo bit: `c = -1` si y solo si `4 ∣ ord(phi)` | 26 |
| `CriterioUniversalH117` | el criterio vale para todo `m ≥ 3`; lo único que lo rompe es el tercer caso de `H111` | 26 |
| `PisanoOrdenH118` | el periodo de Pisano **es** el orden de `phi`, así que hereda `H117` sin primalidad | 16 |
| `ExistenciaPisanoH119` | el periodo existe para todo `m ≥ 1`, con cota `m * m` | 20 |
| `RangoIncondicionalH120` | dicotomía, parte 2-ádica y criterio sin tercer caso, sin pedir `EsRango` como dato | 6 |
| `AparicionPisanoH121` | el rango de aparición clásico `α(m)` y el teorema de Wall | 19 |

Total: **132 teoremas**, todos en `[propext, Quot.sound]`.

El núcleo constructivo (`H92` en adelante) queda en **30 módulos y 525 teoremas** sin
`Classical.choice`; desde `H82`, **40 módulos y 716 teoremas**.

## 2. La auditoría de axiomas

El índice curado (`INDICE_PROGRESIVO.json`) pregunta los axiomas de 2 292 teoremas. Este recibo
pregunta los de **todos**.

- `scripts/auditar_axiomas.py` enumera por su cuenta cada `theorem` del árbol, con nombre
  cualificado, y consulta `#print axioms` en lotes (biseca a consultas individuales si un lote
  falla).
- Resultado sobre `8d79ddf` → `RECIBO_AUDITORIA_AXIOMAS.json`:

| | |
|---|---|
| módulos | 125 |
| teoremas declarados / resueltos | 25 915 / 25 915 |
| fuera del techo declarado | 0 |
| sin resolver | 0 |
| `sorryAx` | 0 |

Reparto: `propext` 24 598, `Quot.sound` 23 968, `Classical.choice` 23 092. Es decir, 1 317
teoremas no usan ningún axioma y 2 823 no usan `Classical.choice`.

El recibo guarda `sha256` por módulo y el commit auditado, así que es reproducible sin depender de
la fecha ni del entorno.

### Qué mide y qué no

Mide que **ningún teorema del árbol excede el techo declarado** `[propext, Quot.sound,
Classical.choice]`. No afirma que el árbol sea libre de `Classical.choice`: 75 de los 125 módulos
lo arrastran en al menos un teorema, y eso es deuda declarada en el README, no un hallazgo.

La enumeración es textual: reconoce declaraciones `theorem` con nombre al inicio de línea. Las
declaraciones generadas por macros y los `instance` sin nombre quedan fuera del recuento.

## 3. Deuda declarada

1. **`Classical.choice`** en 75 de 125 módulos, concentrado en los certificados `Hat` y en la
   topología de `H21`–`H90`. El techo público lo incluye; el núcleo constructivo `H92`+ no lo usa.
2. **El tercer caso de `H111`.** `criterio_incondicional` deja una única hipótesis: que el escalar
   no sea un idempotente no trivial módulo `m`. Ningún dato del orden separa ese caso de `-1`.
3. **La crónica del README.** Llega hasta `H81`; los 40 módulos siguientes están documentados en
   sus docstrings y en el índice, no en la narración.

## 4. Verificar

```bash
python3 scripts/indice_progresivo.py --verificar     # índice vs árbol
python3 scripts/auditar_axiomas.py --stdout          # 25 915 teoremas, ~31 s
lake build                                           # requiere Lean; no detecta axiomas
```
