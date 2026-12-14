# Show HN — v1.1.0

Estado: congelado hasta el lunes. No publicar ni hacer `git push` antes.
El remoto todavía no existe: al publicar, pon la URL del repositorio en el campo URL de HN.
El cuerpo no lleva enlace para no abrir con autopromoción.

## Título (61 caracteres)

```
Show HN: 25,966 Lean 4 theorems, 576 without Classical.choice
```

## Cuerpo

```
I have been building a Lean 4 formalization around the hat/spectre monotile and the number theory needed to decide the sign of the Fibonacci/Pisano orbit. The current tree is v1.1.0: 128 modules and 25,966 named theorems. It is self-contained, with no Mathlib dependency, and the kernel checks the result.

The number I care about most is not the total. It is this: 33 modules and 576 theorems with no Classical.choice. Inside that constructive core, 38 theorems use no axioms at all, 92 use only propext, and 446 use propext + Quot.sound. The frontier audit resolves all 576; there are zero unverified names in the table.

The audit has two passes. The first reads the source. The second asks the compiled .olean environment with Lean.collectAxioms, the same collector behind #print axioms. On this tree it sees 31,296 constants in 127 modules, 0 outside the declared ceiling [propext, Quot.sound, Classical.choice], and 0 without an answer. The 33-module core is 1,267 constants, 0 with Classical.choice.

v1.1.0 adds H115-H123b. The new part closes the sign and Pisano-period chain for all m, not just primes, and handles the third case m = 2^k * n without factoring n or using lcm.

Reproduce from a clean clone:

    export PATH="$HOME/.elan/bin:$PATH"
    lake build && python3 scripts/auditar_axiomas.py
    python3 -B scripts/frontera_axiomas_h92.py

The first command is the gate. The second prints the 576 and the 38/92/446 split. A cold build took 14m42s on an 8 GB MacBook Air; the warm audit takes 1m46s. No Mathlib, no sorry in the tree.

I also ran a negative control. In a /tmp clone I injected:

    theorem control_negativo_sorry : False := by
      sorry

The build still succeeded, but the audit returned RC 1 and named sorryAx. Without that control, the zero would not mean much.

What this is not: the geometric reading of the 77-hat patch still relies on Jordan's theorem for polygons, which is not formalized here. The kernel-checked statement is the boolean check tiles = true; the audit is about axioms, not about replacing that geometric argument. Outside the 33-module core, Classical.choice is allowed by the declared ceiling; 23,824 of the 31,296 compiled constants use it somewhere.

I would especially like feedback on the frontier: is 446 theorems on [propext, Quot.sound] a reasonable place to stop, or should I try to eliminate Quot.sound from the smallest modules first? The narrowest cases are CotaMitadH103 (4 theorems, all with Quot.sound), RangoIncondicionalH120 (5 with Quot.sound, 1 with none), and TercerCasoExponentesH123 (8 with Quot.sound, 1 only propext).

Code, receipts, and the frontier table are in the repository linked above.
```

## Primer comentario del autor

```
Author here. The two receipts behind the post are RECIBO_AUDITORIA_AXIOMAS.json (128 modules / 25,966 theorems; 31,296 constants; 33 modules / 1,267 constants in the core) and RECIBO_FRONTERA_AXIOMAS_H92.json (576 theorems; 38 / 92 / 446 by axiom set). The table is docs/FRONTERA_AXIOMAS_H92.md. Happy to go deeper on the audit or the negative control.
```

## Notas de publicación (no copiar)

- El tag `v1.1.0` está en `7f806cf`; este archivo es un commit posterior. No mover el tag.
- Al publicar, crear el remoto y hacer `git push` con el tag; después poner la URL del repo en el campo URL de HN. No inventar una URL.
- Antes de publicar, verificar que un clon limpio devuelva `RC 0` con el comando de arriba.
- Cifras permitidas: `128` módulos / `25,966` teoremas; `33` módulos / `576` teoremas; `38` con `[]`, `92` con `[propext]`, `446` con `[propext, Quot.sound]`; `1,267` constantes del núcleo; `31,296` constantes compiladas; `23,824` con `Classical.choice` en algún punto.
- No usar `604`, `795`, `211` ni `58`: eran conteos híbridos ya reconciliados.
