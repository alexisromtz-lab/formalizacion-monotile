# Reproducibilidad: build en frío y control negativo

Árbol auditado: `a56e15b49f7a32f5bba2db099f002dedd2040b1c` (v1.1.0). Fecha: 2026-12-13/14.
Máquina: MacBook Air, 8 GB de RAM (la misma del README).

## Build en frío

Clon local limpio en `/tmp/fm-cold-20261213`, sin `.lake` (`lake present: no`). Comando:

```
export PATH="$HOME/.elan/bin:$PATH"
/usr/bin/time -p sh -c 'lake build && python3 scripts/auditar_axiomas.py'
```

Resultado: `real 881.98`, `user 2468.04`, `sys 104.14`; RC 0.

Salida: 128 módulos, 25 966 teoremas declarados/resueltos, 0 fuera del techo, 0 sin resolver;
31 296 constantes en 127 módulos; núcleo H92+ 33 módulos, 1 267 constantes, 0 con
`Classical.choice`. El mismo comando con `.lake` caliente tarda 1 min 40 s (el README publica
1 min 46 s).

`lake` no está en el `PATH` de un shell no inicializado: el comando pelado falla con
`lake: command not found` (RC 127). Hay que exportar `~/.elan/bin` o inicializar `elan`.
`python3` en esta máquina es 3.9.6 y el auditor corrió; el README declara ≥3.11 para el resto
de scripts.

## Control negativo

En el mismo clon `/tmp`, se añadió a `CotaMitadH103.lean`:

```
namespace ControlNegativo

theorem control_negativo_sorry : False := by
  sorry

end ControlNegativo
```

`lake build` → RC 0 (con warning de `sorry`). `python3 scripts/auditar_axiomas.py` → RC 1:

```
auditoria: 128 modulos, 25967 teoremas declarados, 25967 resueltos
  fuera del techo ['propext', 'Quot.sound', 'Classical.choice']: 1
  axiomas vistos: Classical.choice=23092, Quot.sound=24015, propext=24649, sorryAx=1
  AVISO: sorryAx aparece en 1 teoremas
entorno compilado: 31297 constantes en 127 modulos, 31297 con respuesta
  fuera del techo: 1  sin resolver: 0
  nucleo H92+: 33 modulos, 1268 constantes, 0 con Classical.choice
```

El cero del árbol original no es vacuo: el auditor nombra `sorryAx` y devuelve RC 1. El
original no se modificó; el `sorry` vive sólo en el clon `/tmp`.

## Reproducir el tag o `main`

Los recibos guardan el `commit` en que se generaron y el nombre del directorio
(`arbol`). Si corres `auditar_axiomas.py` o `frontera_axiomas_h92.py` en otro
commit, el único cambio esperado es `commit`, siempre que clones en el directorio
por defecto `formalizacion-monotile`. Para reproducir el recibo byte a byte, usa
el commit que nombra (`a56e15b`); para reproducir el tag, `git checkout v1.1.0`.
`auditar_axiomas.py --stdout` no escribe; sin `--stdout`, y
`frontera_axiomas_h92.py` siempre, regeneran archivos rastreados.
Python 3.11+ para los scripts auxiliares; el auditor también corrió en 3.9.6.
