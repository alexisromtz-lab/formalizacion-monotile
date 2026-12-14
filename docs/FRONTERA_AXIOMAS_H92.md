# Frontera de axiomas del núcleo constructivo (`H92`+)

Commit auditado: `a56e15b49f7a32f5bba2db099f002dedd2040b1c`. Fuente: `RECIBO_AUDITORIA_AXIOMAS.json` + `#print axioms` por teorema.

Módulos: **33**. Teoremas declarados: **576**. Constantes compiladas del núcleo: **1 267**.

| modulo | teoremas | `[]` | `[propext]` | `[propext, Quot.sound]` | otros | sin resolver |
|---|---:|---:|---:|---:|---:|---:|
| `PuenteAlphaTorreH92` | 17 | 1 | 2 | 14 | 0 | 0 |
| `TorreAlphaExactaH93` | 16 | 0 | 1 | 15 | 0 | 0 |
| `OrdenConstructivoH94` | 11 | 0 | 0 | 11 | 0 | 0 |
| `BinomioUnaVariableH95` | 20 | 10 | 1 | 9 | 0 | 0 |
| `FrobeniusZPhiH96` | 16 | 5 | 2 | 9 | 0 | 0 |
| `FrobeniusPhiH97` | 17 | 4 | 3 | 10 | 0 | 0 |
| `CotaAlphaIncondicionalH98` | 16 | 0 | 3 | 13 | 0 | 0 |
| `TorrePotenciasPrimoH99` | 19 | 0 | 6 | 13 | 0 | 0 |
| `CierreCompuestoH100` | 16 | 1 | 6 | 9 | 0 | 0 |
| `CierreFinitoH101` | 19 | 4 | 2 | 13 | 0 | 0 |
| `FactorizacionGeneralH102` | 12 | 0 | 1 | 11 | 0 | 0 |
| `CotaMitadH103` | 4 | 0 | 0 | 4 | 0 | 0 |
| `PrimosConcretosH104` | 20 | 0 | 3 | 17 | 0 | 0 |
| `PotenciasCincoH105` | 21 | 0 | 2 | 19 | 0 | 0 |
| `PotenciasDosH106` | 20 | 0 | 6 | 14 | 0 | 0 |
| `ClasificacionExcepcionesH107` | 28 | 0 | 2 | 26 | 0 | 0 |
| `ColapsoProyectivoH108` | 14 | 5 | 4 | 5 | 0 | 0 |
| `CassiniOrbitasH109` | 13 | 3 | 2 | 8 | 0 | 0 |
| `OrdenExactoOrbitaH110` | 22 | 0 | 4 | 18 | 0 | 0 |
| `SimetriaCentralH111` | 15 | 0 | 0 | 15 | 0 | 0 |
| `SignoLocalH112` | 15 | 0 | 3 | 12 | 0 | 0 |
| `ComposicionSignoH113` | 24 | 0 | 3 | 21 | 0 | 0 |
| `EscindidosTresModCuatroH114` | 18 | 0 | 4 | 14 | 0 | 0 |
| `ClaseUnoModCuatroH115` | 19 | 2 | 7 | 10 | 0 | 0 |
| `CriterioEscisionH116` | 26 | 1 | 13 | 12 | 0 | 0 |
| `CriterioUniversalH117` | 26 | 0 | 2 | 24 | 0 | 0 |
| `PisanoOrdenH118` | 16 | 0 | 0 | 16 | 0 | 0 |
| `ExistenciaPisanoH119` | 20 | 0 | 1 | 19 | 0 | 0 |
| `RangoIncondicionalH120` | 6 | 1 | 0 | 5 | 0 | 0 |
| `AparicionPisanoH121` | 19 | 1 | 5 | 13 | 0 | 0 |
| `TorreDosTercerCasoH122` | 12 | 0 | 2 | 10 | 0 | 0 |
| `TercerCasoCompletoH123b` | 30 | 0 | 1 | 29 | 0 | 0 |
| `TercerCasoExponentesH123` | 9 | 0 | 1 | 8 | 0 | 0 |
| **total** | **576** | **38** | **92** | **446** | **0** | **0** |

## Lectura

- Módulos ya sin `Quot.sound`: **0** (ninguno).
- Módulos con `Quot.sound`: **33** (`PuenteAlphaTorreH92`, `TorreAlphaExactaH93`, `OrdenConstructivoH94`, `BinomioUnaVariableH95`, `FrobeniusZPhiH96`, `FrobeniusPhiH97`, `CotaAlphaIncondicionalH98`, `TorrePotenciasPrimoH99`, `CierreCompuestoH100`, `CierreFinitoH101`, `FactorizacionGeneralH102`, `CotaMitadH103`, `PrimosConcretosH104`, `PotenciasCincoH105`, `PotenciasDosH106`, `ClasificacionExcepcionesH107`, `ColapsoProyectivoH108`, `CassiniOrbitasH109`, `OrdenExactoOrbitaH110`, `SimetriaCentralH111`, `SignoLocalH112`, `ComposicionSignoH113`, `EscindidosTresModCuatroH114`, `ClaseUnoModCuatroH115`, `CriterioEscisionH116`, `CriterioUniversalH117`, `PisanoOrdenH118`, `ExistenciaPisanoH119`, `RangoIncondicionalH120`, `AparicionPisanoH121`, `TorreDosTercerCasoH122`, `TercerCasoCompletoH123b`, `TercerCasoExponentesH123`).
- Candidatos a eliminar `Quot.sound` (tienen teoremas `[]` o `[propext]` además de teoremas con `Quot.sound`): **29** (`PuenteAlphaTorreH92`, `TorreAlphaExactaH93`, `BinomioUnaVariableH95`, `FrobeniusZPhiH96`, `FrobeniusPhiH97`, `CotaAlphaIncondicionalH98`, `TorrePotenciasPrimoH99`, `CierreCompuestoH100`, `CierreFinitoH101`, `FactorizacionGeneralH102`, `PrimosConcretosH104`, `PotenciasCincoH105`, `PotenciasDosH106`, `ClasificacionExcepcionesH107`, `ColapsoProyectivoH108`, `CassiniOrbitasH109`, `OrdenExactoOrbitaH110`, `SignoLocalH112`, `ComposicionSignoH113`, `EscindidosTresModCuatroH114`, `ClaseUnoModCuatroH115`, `CriterioEscisionH116`, `CriterioUniversalH117`, `ExistenciaPisanoH119`, `RangoIncondicionalH120`, `AparicionPisanoH121`, `TorreDosTercerCasoH122`, `TercerCasoCompletoH123b`, `TercerCasoExponentesH123`).
- Sin ningún teorema libre de `Quot.sound`: **4** (`OrdenConstructivoH94`, `CotaMitadH103`, `SimetriaCentralH111`, `PisanoOrdenH118`).

Un módulo de la lista de candidatos no queda libre de `Quot.sound` por editar la tabla: hay que re-probar los teoremas que lo usan. La tabla sólo localiza la frontera; no afirma una eliminación.
