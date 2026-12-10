#!/usr/bin/env python3
"""Indice progresivo del arbol: leer ~18 KB antes que 14 000 lineas de Lean.

  python3 scripts/indice_progresivo.py --emitir          # escribe INDICE_PROGRESIVO.json
  python3 scripts/indice_progresivo.py --verificar       # RC 0 si el indice no envejecio
  python3 scripts/indice_progresivo.py --recibo-merkle   # recibo Merkle determinista a stdout

Por que existe
--------------
Una sesion nueva no necesita leer `P1_Podado.lean` (13 000 lineas) para saber que
contiene. Necesita saber que declaraciones publicas expone, de que depende y con
que axiomas se demuestran sus teoremas principales. Eso es exactamente lo que se
sella aqui, por archivo y sin timestamps: el JSON es determinista, asi que dos
emisiones seguidas son byte a byte iguales.

Los axiomas no se copian a mano: se piden a Lean con `#print axioms` sobre un
probe generado, y se guarda la linea exacta que imprime el kernel. Un indice que
declara axiomas sin preguntarselos a Lean es una copia que envejece.

`--verificar` recalcula todo (fuentes + axiomas) y compara con el JSON sellado:
RC 1 si algo se movio, nombrando el campo. No reescribe nada; sellar es un acto
explicito, no un efecto secundario de verificar.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DESTINO = os.path.join(ROOT, "INDICE_PROGRESIVO.json")
PROBE_DIR = os.path.join(ROOT, ".lake", "indice_probe")

# Teoremas principales por archivo. La lista es corta a proposito: el indice
# sirve para decidir que abrir, no para duplicar el arbol de pruebas.
AXIOMAS = {
    "FormalizacionMonotile/Geometria/SeparacionZ2.lean": [
        "HatP1.properCross_false_of_boxDisj",
        "HatP1.segIntersect_false_of_bbox_disjoint",
        "HatP1.not_exists_onSeg_of_boxDisj",
        "HatP1.winding2Z12_nil",
    ],
    "FormalizacionMonotile/Spectre/ContactoZ12.lean": [
        "ContactoZ12.no_contact_of_edgeDisj",
        "ContactoZ12.aristas_horizontales_separadas",
        "ContactoZ12.aristas_verticales_separadas",
        "ContactoZ12.proj_injective",
        "ContactoZ12.no_contact_of_either_shadow_boxDisj",
        "ContactoZ12.spectre_contorno_simple",
        "ContactoZ12.spectre_par_sin_contacto",
    ],
    "FormalizacionMonotile/Hat/P0.lean": [
        "HatP0.patch_disjoint",
    ],
    "FormalizacionMonotile/Hat/P1_Kernel.lean": [
        "HatP1.patch_disjoint_kernel",
        "HatP1.puente",
    ],
    "FormalizacionMonotile/Hat/P1_Reescala.lean": [
        "HatP1b.bridge_en_el_parche",
    ],
    "FormalizacionMonotile/Hat/P1_Poda_BBox.lean": [
        "HatP1.pairOK_of_boxDisj",
        "HatP1.edgeOK_sound",
        "HatP1.pairOK_of_edges_pruned",
    ],
    "FormalizacionMonotile/Hat/P1_Podado.lean": [
        "HatP1.patch77_disjoint_podado",
    ],
    "FormalizacionMonotile/Hat/P1_Exacto.lean": [
        "HatP1.pairOK_comm",
        "HatP1.pairOK_exacto_of_box",
        "HatP1.pairOK_exacto_of_edges",
        "HatP1.exacto_55_57",
        "HatP1.exacto_57_55",
    ],
    "FormalizacionMonotile/Hat/P1_Reparado.lean": [
        "HatP1R.parche_reparado",
        "HatP1R.parche_selfs",
        "HatP1R.parche_area",
    ],
    "FormalizacionMonotile/Hat/P1_Interiores.lean": [
        "HatP1I.winding_self",
        "HatP1I.winding_disjoint",
        "HatP1I.paresOrdenados_eq",
    ],
    "FormalizacionMonotile/Hat/P1_H14_Edge.lean": [
        "HatP1H14.winding_self_H14",
        "HatP1H14.winding_disjoint_H14",
        "HatP1H14.separacion_H14",
        "HatP1H14.aristas_57_62_cuatro",
    ],
    "FormalizacionMonotile/Topologia/Base.lean": [
        "TopologiaZ12.histograma_append",
        "TopologiaZ12.iota_mem",
        "TopologiaZ12.cadena_de_padre",
        "TopologiaZ12.cadena_de_padre_lt",
        "TopologiaZ12.nodup_of_crecientePP",
    ],
    "FormalizacionMonotile/Topologia/TopologiaH14.lean": [
        "TopologiaH14.coords_nodup",
        "TopologiaH14.incidencias_histograma",
        "TopologiaH14.euler",
        "TopologiaH14.frontera_exacta",
        "TopologiaH14.ciclo1_simple",
        "TopologiaH14.ciclo2_simple",
        "TopologiaH14.ciclos_disjuntos",
        "TopologiaH14.padre_hechos",
        "TopologiaH14.conexo",
        "TopologiaH14.dual_conexo",
        "TopologiaH14.tj_sonoras",
    ],
    "FormalizacionMonotile/Topologia/TopologiaH15.lean": [
        "TopologiaH15.coords_nodup",
        "TopologiaH15.incidencias_histograma",
        "TopologiaH15.euler",
        "TopologiaH15.frontera_exacta",
        "TopologiaH15.ciclo1_simple",
        "TopologiaH15.ciclo2_vacio",
        "TopologiaH15.padre_hechos",
        "TopologiaH15.conexo",
        "TopologiaH15.dual_conexo",
        "TopologiaH15.tj_sonoras",
    ],
    "FormalizacionMonotile/Topologia/TopologiaH16.lean": [
        "TopologiaH16.chi",
        "TopologiaH16.chi_pegado",
        "TopologiaH16.chi_pegado_cadena",
        "TopologiaH16.frontera_pegado",
        "TopologiaH16.chi_cerrar_cavidad",
        "TopologiaH16.chi_abrir_cavidad",
        "TopologiaH16.costura_es_cadena",
        "TopologiaH16.testigo_rombo",
        "TopologiaH16.testigo_frontera",
        "TopologiaH16.testigo_cavidad",
    ],
    "FormalizacionMonotile/Topologia/CoronaH16.lean": [
        "CoronaH16.V_eq",
        "CoronaH16.coords_nodup",
        "CoronaH16.incidencias_histograma",
        "CoronaH16.euler",
        "CoronaH16.frontera_exacta",
        "CoronaH16.marca_desde_ciclos",
        "CoronaH16.ciclo1_simple",
        "CoronaH16.ciclo2_simple",
        "CoronaH16.ciclos_disjuntos",
        "CoronaH16.padre_hechos",
        "CoronaH16.conexo",
        "CoronaH16.dual_conexo",
        "CoronaH16.tj_sonoras",
    ],
    "FormalizacionMonotile/Topologia/CohomologiaH17.lean": [
        "CohomologiaH17.punto_append",
        "CohomologiaH17.punto_escala",
        "CohomologiaH17.stokes",
        "CohomologiaH17.obstruccion",
        "CohomologiaH17.delta_cero",
        "CohomologiaH17.periodo",
        "CohomologiaH17.periodo_ext",
        "CohomologiaH17.periodo_int",
        "CohomologiaH17.no_relleno",
    ],
    "FormalizacionMonotile/Topologia/InvarianciaH18.lean": [
        "InvarianciaH18.invariancia",
        "InvarianciaH18.obstruccion_clase",
        "InvarianciaH18.relleno_de_borde",
        "InvarianciaH18.Corona.no_relleno",
        "InvarianciaH18.H15.relleno",
        "InvarianciaH18.H14Sin57.relleno",
    ],
    "FormalizacionMonotile/Topologia/SimetriaAreaH19.lean": [
        "SimetriaAreaH19.area_cuantizada_cavidad",
        "SimetriaAreaH19.no_relleno_modular_cavidad_32",
        "SimetriaAreaH19.no_relleno_cavidad_h14",
        "SimetriaAreaH19.no_relleno_cavidad_corona",
        "SimetriaAreaH19.cavidad_h14_es_media",
        "SimetriaAreaH19.cavidad_corona_es_media",
        "SimetriaAreaH19.det_giro2",
        "SimetriaAreaH19.det_reflejo2",
    ],
    "FormalizacionMonotile/Topologia/GaloisIsometriaH20.lean": [
        "GaloisIsometriaH20.z3norma_mul",
        "GaloisIsometriaH20.carta_isometria",
        "GaloisIsometriaH20.cruz_carta",
        "GaloisIsometriaH20.sigma4_hom",
        "GaloisIsometriaH20.normaliza_R",
        "GaloisIsometriaH20.normaliza_S",
        "GaloisIsometriaH20.sig5_fuera_d12",
    ],
    "FormalizacionMonotile/Topologia/GiroEstabilidadH21.lean": [
        "GiroEstabilidadH21.Q_cuatro",
        "GiroEstabilidadH21.Q_nonneg",
        "GiroEstabilidadH21.Q_eq_zero",
        "GiroEstabilidadH21.anillo_no_disco",
        "GiroEstabilidadH21.indice_rot",
        "GiroEstabilidadH21.h14_obstruccion_doble",
        "GiroEstabilidadH21.h14_anillo",
        "GiroEstabilidadH21.h15_disco",
    ],
    "FormalizacionMonotile/Topologia/GaussBonnetD6H22.lean": [
        "GaussBonnetD6H22.gauss_bonnet_disco",
        "GaussBonnetD6H22.h14_bonnet",
        "GaussBonnetD6H22.d6_giro_seis",
        "GaussBonnetD6H22.d6_relacion",
        "GaussBonnetD6H22.d6_det_positivo",
        "GaussBonnetD6H22.unidades_seis",
        "GaussBonnetD6H22.unidades_orbita",
        "GaussBonnetD6H22.orbitas_d6_dos",
    ],
    "FormalizacionMonotile/Topologia/SistemaRaicesA2H23.lean": [
        "SistemaRaicesA2H23.raices_norma",
        "SistemaRaicesA2H23.cartan_det",
        "SistemaRaicesA2H23.reflexiones_tres",
        "SistemaRaicesA2H23.reflexiones_involucion",
        "SistemaRaicesA2H23.productos_orden3",
        "SistemaRaicesA2H23.weyl_orden_seis",
        "SistemaRaicesA2H23.weyl_seis_permutaciones",
        "SistemaRaicesA2H23.d6_doce",
        "SistemaRaicesA2H23.pesos_colores",
    ],
    "FormalizacionMonotile/Topologia/FusionPesosA2H24.lean": [
        "FusionPesosA2H24.pesos_completos",
        "FusionPesosA2H24.pesos_lista_color",
        "FusionPesosA2H24.AA_q3_igual_B",
        "FusionPesosA2H24.AA_q12_igual_2A",
        "FusionPesosA2H24.AB_tercios",
        "FusionPesosA2H24.AB_tres_raices",
        "FusionPesosA2H24.conservacion",
        "FusionPesosA2H24.total_frontera",
    ],
    "FormalizacionMonotile/Topologia/CoxeterInvariantesA2H25.lean": [
        "CoxeterInvariantesA2H25.coxeter_norma_exacta",
        "CoxeterInvariantesA2H25.weyl_norma_dual",
        "CoxeterInvariantesA2H25.i3_factores",
        "CoxeterInvariantesA2H25.discriminante",
        "CoxeterInvariantesA2H25.espejos_exactos",
        "CoxeterInvariantesA2H25.espejos_cero",
        "CoxeterInvariantesA2H25.camaras_raices",
        "CoxeterInvariantesA2H25.dobles_raices",
        "CoxeterInvariantesA2H25.weyl_s3_accion_coxeter",
        "CoxeterInvariantesA2H25.total_frontera",
    ],
    "FormalizacionMonotile/Topologia/MordellDualidadA2H26.lean": [
        "MordellDualidadA2H26.j3_iota",
        "MordellDualidadA2H26.mordell_eisenstein",
        "MordellDualidadA2H26.j3_signo_color",
        "MordellDualidadA2H26.dualidad_cubica",
        "MordellDualidadA2H26.j3_invariante",
        "MordellDualidadA2H26.i3_anti",
        "MordellDualidadA2H26.j3_impar",
        "MordellDualidadA2H26.total_j3",
    ],
    "FormalizacionMonotile/Topologia/ChevalleyVerlindeA2H27.lean": [
        "ChevalleyVerlindeA2H27.chevalley_factorizacion",
        "ChevalleyVerlindeA2H27.chevalley_raices",
        "ChevalleyVerlindeA2H27.chevalley_discriminante",
        "ChevalleyVerlindeA2H27.chevalley_factor_raices",
        "ChevalleyVerlindeA2H27.chevalley_factor_peso1",
        "ChevalleyVerlindeA2H27.chevalley_factor_peso2",
        "ChevalleyVerlindeA2H27.chevalley_pesos_dobles",
        "ChevalleyVerlindeA2H27.verlinde_ortogonalidad",
        "ChevalleyVerlindeA2H27.verlinde_fusion",
        "ChevalleyVerlindeA2H27.verlinde_diagonal",
        "ChevalleyVerlindeA2H27.caracter_borde_real",
        "ChevalleyVerlindeA2H27.total_caracter",
    ],
    "FormalizacionMonotile/Topologia/WeylCasimirA2H28.lean": [
        "WeylCasimirA2H28.cartan_inversa_escalada",
        "WeylCasimirA2H28.casimir_weyl_identidad",
        "WeylCasimirA2H28.weyl_dim_entera",
        "WeylCasimirA2H28.denominador_weyl_a2",
        "WeylCasimirA2H28.denominador_coxeter",
        "WeylCasimirA2H28.energia_paso_balanceada",
        "WeylCasimirA2H28.energia_reducida",
        "WeylCasimirA2H28.total_energia",
        "WeylCasimirA2H28.total_reducida",
        "WeylCasimirA2H28.total_dobles",
        "WeylCasimirA2H28.total_diferencia",
        "WeylCasimirA2H28.total_caras",
        "WeylCasimirA2H28.cara_clase_uno",
        "WeylCasimirA2H28.cara_clase_dos",
    ],
    "FormalizacionMonotile/Topologia/ConservacionTeselaWeylA2H29.lean": [
        "ConservacionTeselaWeylA2H29.tesela_conservacion_universal",
        "ConservacionTeselaWeylA2H29.tesela_energia_universal",
        "ConservacionTeselaWeylA2H29.tesela_paridad",
        "ConservacionTeselaWeylA2H29.cara_clase_uno_h29",
        "ConservacionTeselaWeylA2H29.cara_clase_dos_h29",
        "ConservacionTeselaWeylA2H29.total_dosb_caras",
        "ConservacionTeselaWeylA2H29.total_eql_caras",
        "ConservacionTeselaWeylA2H29.total_eqphi_caras",
        "ConservacionTeselaWeylA2H29.total_ciclos",
        "ConservacionTeselaWeylA2H29.kostant_particion_a2",
        "ConservacionTeselaWeylA2H29.kostant_multiplicidad_adjunta",
        "ConservacionTeselaWeylA2H29.kostant_dim_adjunta",
        "ConservacionTeselaWeylA2H29.mult_adjunta_cero",
        "ConservacionTeselaWeylA2H29.mult_adjunta_raiz",
        "ConservacionTeselaWeylA2H29.mult_adjunta_suma",
        "ConservacionTeselaWeylA2H29.carDiag_trivial",
        "ConservacionTeselaWeylA2H29.carDiag_adjunta",
        "ConservacionTeselaWeylA2H29.carDiag_diez",
        "ConservacionTeselaWeylA2H29.carDiag_veintisiete",
        "ConservacionTeselaWeylA2H29.caracter_central_sl3",
    ],
    "FormalizacionMonotile/Topologia/IndiceDynkinEulerA2H30.lean": [
        "IndiceDynkinEulerA2H30.freudenthal_de_vries_a2",
        "IndiceDynkinEulerA2H30.indice_dynkin_dominantes",
        "IndiceDynkinEulerA2H30.indice_dynkin_tabla",
        "IndiceDynkinEulerA2H30.indice_dynkin_caja",
        "IndiceDynkinEulerA2H30.dynkin_aditividad_tensorial",
        "IndiceDynkinEulerA2H30.euler_escision_tesela",
        "IndiceDynkinEulerA2H30.euler_h14",
        "IndiceDynkinEulerA2H30.euler_h15",
        "IndiceDynkinEulerA2H30.euler_limpio",
        "IndiceDynkinEulerA2H30.euler_corona",
        "IndiceDynkinEulerA2H30.euler_suma",
        "IndiceDynkinEulerA2H30.incidencia_h14",
        "IndiceDynkinEulerA2H30.incidencia_h15",
        "IndiceDynkinEulerA2H30.incidencia_limpio",
        "IndiceDynkinEulerA2H30.incidencia_corona",
        "IndiceDynkinEulerA2H30.incidencia_total",
    ],
    "FormalizacionMonotile/Topologia/CasimirTensorGaussBonnetA2H31.lean": [
        "CasimirTensorGaussBonnetA2H31.gauss_bonnet_combinatorio_2d",
        "CasimirTensorGaussBonnetA2H31.gauss_bonnet_h14",
        "CasimirTensorGaussBonnetA2H31.gauss_bonnet_h15",
        "CasimirTensorGaussBonnetA2H31.gauss_bonnet_limpio",
        "CasimirTensorGaussBonnetA2H31.gauss_bonnet_corona",
        "CasimirTensorGaussBonnetA2H31.gauss_bonnet_total",
        "CasimirTensorGaussBonnetA2H31.censo_vertices",
        "CasimirTensorGaussBonnetA2H31.cirugia_pinzamiento_h14_limpio",
        "CasimirTensorGaussBonnetA2H31.casimir_tensor_sl3_identidades",
    ],
    "FormalizacionMonotile/Topologia/AnomaliaCubicaHodgeNormaZ12H32.lean": [
        "AnomaliaCubicaHodgeNormaZ12H32.norma_suma",
        "AnomaliaCubicaHodgeNormaZ12H32.norma_no_negativa",
        "AnomaliaCubicaHodgeNormaZ12H32.norma_cero_iff",
        "AnomaliaCubicaHodgeNormaZ12H32.norma_multiplicativa",
        "AnomaliaCubicaHodgeNormaZ12H32.norma_uno",
        "AnomaliaCubicaHodgeNormaZ12H32.norma_zeta12",
        "AnomaliaCubicaHodgeNormaZ12H32.norma_uno_menos_zeta12",
        "AnomaliaCubicaHodgeNormaZ12H32.norma_uno_mas_zeta12_cuadrado",
        "AnomaliaCubicaHodgeNormaZ12H32.norma_puente_casimir",
        "AnomaliaCubicaHodgeNormaZ12H32.anomalia_caja_entera",
        "AnomaliaCubicaHodgeNormaZ12H32.anomalia_tabla",
        "AnomaliaCubicaHodgeNormaZ12H32.anomalia_autoconjugada",
        "AnomaliaCubicaHodgeNormaZ12H32.anomalia_antisimetrica",
        "AnomaliaCubicaHodgeNormaZ12H32.anomalia_fusion_3_3b",
        "AnomaliaCubicaHodgeNormaZ12H32.anomalia_fusion_3_3",
        "AnomaliaCubicaHodgeNormaZ12H32.anomalia_fusion_3_6",
        "AnomaliaCubicaHodgeNormaZ12H32.anomalia_fusion_3_8",
        "AnomaliaCubicaHodgeNormaZ12H32.anomalia_fusion_8_8",
        "AnomaliaCubicaHodgeNormaZ12H32.hodge_euler_rango",
        "AnomaliaCubicaHodgeNormaZ12H32.hodge_total",
        "AnomaliaCubicaHodgeNormaZ12H32.hodge_suma_parches",
        "AnomaliaCubicaHodgeNormaZ12H32.euler_encolado",
        "AnomaliaCubicaHodgeNormaZ12H32.curvatura_encolado",
        "AnomaliaCubicaHodgeNormaZ12H32.mayer_vietoris_euler",
        "AnomaliaCubicaHodgeNormaZ12H32.mayer_vietoris_curvatura",
        "AnomaliaCubicaHodgeNormaZ12H32.mayer_vietoris_total",
    ],
    "FormalizacionMonotile/Topologia/WeylA2DihedroD12PoincareH33.lean": [
        "WeylA2DihedroD12PoincareH33.T_seis",
        "WeylA2DihedroD12PoincareH33.T_doce",
        "WeylA2DihedroD12PoincareH33.sigma_invol",
        "WeylA2DihedroD12PoincareH33.T_sigma_T",
        "WeylA2DihedroD12PoincareH33.sigma_T_sigma",
        "WeylA2DihedroD12PoincareH33.norma_T",
        "WeylA2DihedroD12PoincareH33.norma_sigma",
        "WeylA2DihedroD12PoincareH33.d12_longitud",
        "WeylA2DihedroD12PoincareH33.d12_huellas_nodup",
        "WeylA2DihedroD12PoincareH33.cota_cuadrado",
        "WeylA2DihedroD12PoincareH33.capa_unitaria_exacta",
        "WeylA2DihedroD12PoincareH33.raices12_norma_uno",
        "WeylA2DihedroD12PoincareH33.phi_raices12",
        "WeylA2DihedroD12PoincareH33.cuentas_phi_raices12",
        "WeylA2DihedroD12PoincareH33.s1_invol",
        "WeylA2DihedroD12PoincareH33.s2_invol",
        "WeylA2DihedroD12PoincareH33.s1_Q",
        "WeylA2DihedroD12PoincareH33.s2_Q",
        "WeylA2DihedroD12PoincareH33.braid",
        "WeylA2DihedroD12PoincareH33.weyl_huellas_nodup",
        "WeylA2DihedroD12PoincareH33.weyl_seis_distintas",
        "WeylA2DihedroD12PoincareH33.casimir_desplazado",
        "WeylA2DihedroD12PoincareH33.denWeyl_s1",
        "WeylA2DihedroD12PoincareH33.denWeyl_s2",
        "WeylA2DihedroD12PoincareH33.dualidad_chi",
        "WeylA2DihedroD12PoincareH33.lefschetz_identidad",
        "WeylA2DihedroD12PoincareH33.lefschetz_dualidad",
        "WeylA2DihedroD12PoincareH33.poincare_h14",
        "WeylA2DihedroD12PoincareH33.poincare_h15",
        "WeylA2DihedroD12PoincareH33.poincare_limpio",
        "WeylA2DihedroD12PoincareH33.poincare_corona",
        "WeylA2DihedroD12PoincareH33.poincare_total",
        "WeylA2DihedroD12PoincareH33.lefschetz_parches",
        "WeylA2DihedroD12PoincareH33.fijos_gono_T",
        "WeylA2DihedroD12PoincareH33.fijos_gono_sigma",
        "WeylA2DihedroD12PoincareH33.lefschetz_gono_T",
        "WeylA2DihedroD12PoincareH33.lefschetz_gono_sigma",
        "WeylA2DihedroD12PoincareH33.poincare_gono",
    ],
    "FormalizacionMonotile/Topologia/SpectreContornoWeylUniversalLefschetzH34.lean": [
        "SpectreContornoWeylUniversalLefschetzH34.altura_s1",
        "SpectreContornoWeylUniversalLefschetzH34.altura_s2",
        "SpectreContornoWeylUniversalLefschetzH34.altura_s1s2",
        "SpectreContornoWeylUniversalLefschetzH34.altura_s2s1",
        "SpectreContornoWeylUniversalLefschetzH34.altura_s1s2s1",
        "SpectreContornoWeylUniversalLefschetzH34.Q_s1s2",
        "SpectreContornoWeylUniversalLefschetzH34.Q_s2s1",
        "SpectreContornoWeylUniversalLefschetzH34.Q_s1s2s1",
        "SpectreContornoWeylUniversalLefschetzH34.Q_weyl_seis",
        "SpectreContornoWeylUniversalLefschetzH34.indice_dynkin_universal",
        "SpectreContornoWeylUniversalLefschetzH34.anomalia_universal",
        "SpectreContornoWeylUniversalLefschetzH34.norma_subred_par",
        "SpectreContornoWeylUniversalLefschetzH34.norma_subred_impar",
        "SpectreContornoWeylUniversalLefschetzH34.descomposicion_subredes",
        "SpectreContornoWeylUniversalLefschetzH34.spectre14_longitud",
        "SpectreContornoWeylUniversalLefschetzH34.spectre14_norma_uno",
        "SpectreContornoWeylUniversalLefschetzH34.spectre14_suma",
        "SpectreContornoWeylUniversalLefschetzH34.spectre14_direcciones",
        "SpectreContornoWeylUniversalLefschetzH34.spectre14_d12_invariante",
        "SpectreContornoWeylUniversalLefschetzH34.contorno_spectre_exacto",
        "SpectreContornoWeylUniversalLefschetzH34.trazaBase_eq_fijos",
        "SpectreContornoWeylUniversalLefschetzH34.fijos_estable",
        "SpectreContornoWeylUniversalLefschetzH34.lefschetz_general",
        "SpectreContornoWeylUniversalLefschetzH34.lefschetz_gono_general_T",
        "SpectreContornoWeylUniversalLefschetzH34.lefschetz_gono_general_sigma",
        "SpectreContornoWeylUniversalLefschetzH34.lefschetz_spectre_general_T",
        "SpectreContornoWeylUniversalLefschetzH34.lefschetz_spectre_general_sigma",
    ],
    "FormalizacionMonotile/Topologia/InflacionSpectreZ12EulerHodgeH35.lean": [
        "InflacionSpectreZ12EulerHodgeH35.raiz3_cuadrado",
        "InflacionSpectreZ12EulerHodgeH35.raiz3_norma",
        "InflacionSpectreZ12EulerHodgeH35.mu_cuadrado",
        "InflacionSpectreZ12EulerHodgeH35.mu_polinomio_minimo",
        "InflacionSpectreZ12EulerHodgeH35.mu_unidad",
        "InflacionSpectreZ12EulerHodgeH35.mu_norma",
        "InflacionSpectreZ12EulerHodgeH35.muConjugado_norma",
        "InflacionSpectreZ12EulerHodgeH35.mu_es_raiz",
        "InflacionSpectreZ12EulerHodgeH35.sumaLista_map_mul",
        "InflacionSpectreZ12EulerHodgeH35.sumaLista_potencia",
        "InflacionSpectreZ12EulerHodgeH35.inflacion_preserva_cierre",
        "InflacionSpectreZ12EulerHodgeH35.spectre14_suma_lista",
        "InflacionSpectreZ12EulerHodgeH35.spectre_inflacion_cierra",
        "InflacionSpectreZ12EulerHodgeH35.potencia_mu_norma",
        "InflacionSpectreZ12EulerHodgeH35.matSpec_traza",
        "InflacionSpectreZ12EulerHodgeH35.matSpec_det",
        "InflacionSpectreZ12EulerHodgeH35.matSpec_cayley_hamilton",
        "InflacionSpectreZ12EulerHodgeH35.matMu_det",
        "InflacionSpectreZ12EulerHodgeH35.matMu_cayley_hamilton",
        "InflacionSpectreZ12EulerHodgeH35.matP_det",
        "InflacionSpectreZ12EulerHodgeH35.matSpec_conjugada",
        "InflacionSpectreZ12EulerHodgeH35.parMu_succ",
        "InflacionSpectreZ12EulerHodgeH35.parMu_cero",
        "InflacionSpectreZ12EulerHodgeH35.parMu_uno",
        "InflacionSpectreZ12EulerHodgeH35.parMu_dos",
        "InflacionSpectreZ12EulerHodgeH35.potencia_mu_coordenadas",
        "InflacionSpectreZ12EulerHodgeH35.euler_poincare_rangos",
        "InflacionSpectreZ12EulerHodgeH35.euler_poincare_betti",
        "InflacionSpectreZ12EulerHodgeH35.euler_poincare_h14",
        "InflacionSpectreZ12EulerHodgeH35.euler_poincare_h15",
        "InflacionSpectreZ12EulerHodgeH35.euler_poincare_limpio",
        "InflacionSpectreZ12EulerHodgeH35.euler_poincare_corona",
        "InflacionSpectreZ12EulerHodgeH35.euler_poincare_total",
        "InflacionSpectreZ12EulerHodgeH35.euler_poincare_corpus",
    ],
    "FormalizacionMonotile/Topologia/Pell3CartanKillingSpectreH36.lean": [
        "Pell3CartanKillingSpectreH36.uSpectre_cuadrado_rotado",
        "Pell3CartanKillingSpectreH36.norma_uSpectre",
        "Pell3CartanKillingSpectreH36.norma_zeta12Z",
        "Pell3CartanKillingSpectreH36.eisenstein_realZ3",
        "Pell3CartanKillingSpectreH36.norma_realZ3_pell",
        "Pell3CartanKillingSpectreH36.mu_potencia_es_realZ3",
        "Pell3CartanKillingSpectreH36.pell3_invariante_inflacion",
        "Pell3CartanKillingSpectreH36.norma_mu_potencia_pell",
        "Pell3CartanKillingSpectreH36.pell3_norma_uno",
        "Pell3CartanKillingSpectreH36.pell3_primeras",
        "Pell3CartanKillingSpectreH36.det_cA2",
        "Pell3CartanKillingSpectreH36.det_cA2_es_raiz3",
        "Pell3CartanKillingSpectreH36.cA2_mul_adjA2",
        "Pell3CartanKillingSpectreH36.det_adjA2",
        "Pell3CartanKillingSpectreH36.cartan_eisenstein",
        "Pell3CartanKillingSpectreH36.formaAdj_eq",
        "Pell3CartanKillingSpectreH36.killing_es_seis_cartan",
        "Pell3CartanKillingSpectreH36.formaAdj_weyl_s1",
        "Pell3CartanKillingSpectreH36.formaAdj_weyl_s2",
        "Pell3CartanKillingSpectreH36.cartan_weyl_r1",
        "Pell3CartanKillingSpectreH36.cartan_weyl_r2",
        "Pell3CartanKillingSpectreH36.killing_weyl_r1",
        "Pell3CartanKillingSpectreH36.killing_weyl_r2",
        "Pell3CartanKillingSpectreH36.cartan_killing_weyl_seis",
        "Pell3CartanKillingSpectreH36.cartan_pell_puente",
        "Pell3CartanKillingSpectreH36.det_mulM2",
        "Pell3CartanKillingSpectreH36.det_potencia_matSpec",
        "Pell3CartanKillingSpectreH36.sustitucion_unimodular",
        "Pell3CartanKillingSpectreH36.euler_poincare_4",
        "Pell3CartanKillingSpectreH36.euler_poincare_5",
        "Pell3CartanKillingSpectreH36.euler_poincare_4_ejemplo",
        "Pell3CartanKillingSpectreH36.euler_poincare_5_ejemplo",
        "Pell3CartanKillingSpectreH36.euler_poincare_4_corpus",
    ],
    "FormalizacionMonotile/Topologia/EntrelazamientoA2AreaSpectreEuler6H37.lean": [
        "EntrelazamientoA2AreaSpectreEuler6H37.entrelazamiento_weyl_s1",
        "EntrelazamientoA2AreaSpectreEuler6H37.entrelazamiento_weyl_s2",
        "EntrelazamientoA2AreaSpectreEuler6H37.formaCartanK_eq_cartan",
        "EntrelazamientoA2AreaSpectreEuler6H37.identidad_metrica_raices_pesos",
        "EntrelazamientoA2AreaSpectreEuler6H37.formaAdj_raicesAPesos",
        "EntrelazamientoA2AreaSpectreEuler6H37.entrelazamiento_a2_completo",
        "EntrelazamientoA2AreaSpectreEuler6H37.mu2Spectre_eq_cuadrado",
        "EntrelazamientoA2AreaSpectreEuler6H37.mu2Spectre_es_realZ3",
        "EntrelazamientoA2AreaSpectreEuler6H37.mu2Spectre_polinomio_minimo",
        "EntrelazamientoA2AreaSpectreEuler6H37.mu2Spectre_polinomio_minimo_cero",
        "EntrelazamientoA2AreaSpectreEuler6H37.mu2Spectre_unidad",
        "EntrelazamientoA2AreaSpectreEuler6H37.norma_mu2Spectre",
        "EntrelazamientoA2AreaSpectreEuler6H37.pell3_mu2",
        "EntrelazamientoA2AreaSpectreEuler6H37.matSpec2_datos",
        "EntrelazamientoA2AreaSpectreEuler6H37.matSpec2_traza",
        "EntrelazamientoA2AreaSpectreEuler6H37.matSpec2_det",
        "EntrelazamientoA2AreaSpectreEuler6H37.matSpec_ch_cuadrado",
        "EntrelazamientoA2AreaSpectreEuler6H37.matSpec2_conjugada",
        "EntrelazamientoA2AreaSpectreEuler6H37.matMu2_datos",
        "EntrelazamientoA2AreaSpectreEuler6H37.area_spectre_completa",
        "EntrelazamientoA2AreaSpectreEuler6H37.matPop_traza",
        "EntrelazamientoA2AreaSpectreEuler6H37.matPop_det",
        "EntrelazamientoA2AreaSpectreEuler6H37.matPop_cayley_hamilton",
        "EntrelazamientoA2AreaSpectreEuler6H37.det_potencia_matPop",
        "EntrelazamientoA2AreaSpectreEuler6H37.poblacionesPop_succ",
        "EntrelazamientoA2AreaSpectreEuler6H37.primera_columna_succ",
        "EntrelazamientoA2AreaSpectreEuler6H37.poblacionesPop_matriz",
        "EntrelazamientoA2AreaSpectreEuler6H37.poblacionesPop_primeras",
        "EntrelazamientoA2AreaSpectreEuler6H37.especies_unimodulares",
        "EntrelazamientoA2AreaSpectreEuler6H37.euler_poincare_6",
        "EntrelazamientoA2AreaSpectreEuler6H37.euler_poincare_6_ejemplo",
        "EntrelazamientoA2AreaSpectreEuler6H37.euler_poincare_6_corpus",
        "EntrelazamientoA2AreaSpectreEuler6H37.mayer_vietoris",
        "EntrelazamientoA2AreaSpectreEuler6H37.mayer_vietoris_union",
        "EntrelazamientoA2AreaSpectreEuler6H37.mayer_vietoris_corpus",
        "EntrelazamientoA2AreaSpectreEuler6H37.cierre_h37",
    ],
    "FormalizacionMonotile/Topologia/HermiticaZ12DeflacionSpectreConoH38.lean": [
        "HermiticaZ12DeflacionSpectreConoH38.conj_invol",
        "HermiticaZ12DeflacionSpectreConoH38.conj_mul",
        "HermiticaZ12DeflacionSpectreConoH38.mul_conj_real",
        "HermiticaZ12DeflacionSpectreConoH38.herm_autoconjugada",
        "HermiticaZ12DeflacionSpectreConoH38.norma_eq_pell",
        "HermiticaZ12DeflacionSpectreConoH38.H_cuatro",
        "HermiticaZ12DeflacionSpectreConoH38.H_no_neg",
        "HermiticaZ12DeflacionSpectreConoH38.H_definida",
        "HermiticaZ12DeflacionSpectreConoH38.hermitica_definida_positiva",
        "HermiticaZ12DeflacionSpectreConoH38.hermitica_invariante_rotacion",
        "HermiticaZ12DeflacionSpectreConoH38.uSpectre_mul_conj",
        "HermiticaZ12DeflacionSpectreConoH38.H_K_uSpectre",
        "HermiticaZ12DeflacionSpectreConoH38.muConjugado_realZ3",
        "HermiticaZ12DeflacionSpectreConoH38.deflacion_cero",
        "HermiticaZ12DeflacionSpectreConoH38.deflacion_succ",
        "HermiticaZ12DeflacionSpectreConoH38.deflacion_es_potencia",
        "HermiticaZ12DeflacionSpectreConoH38.realZ3_mul",
        "HermiticaZ12DeflacionSpectreConoH38.producto_bilateral",
        "HermiticaZ12DeflacionSpectreConoH38.norma_deflacion",
        "HermiticaZ12DeflacionSpectreConoH38.deflacion_primeras",
        "HermiticaZ12DeflacionSpectreConoH38.chebyshev_p_succ",
        "HermiticaZ12DeflacionSpectreConoH38.chebyshev_q_succ",
        "HermiticaZ12DeflacionSpectreConoH38.chebyshev_p",
        "HermiticaZ12DeflacionSpectreConoH38.chebyshev_q",
        "HermiticaZ12DeflacionSpectreConoH38.parMu_primeras",
        "HermiticaZ12DeflacionSpectreConoH38.weyl_dim_simetrica",
        "HermiticaZ12DeflacionSpectreConoH38.anomalia_dual",
        "HermiticaZ12DeflacionSpectreConoH38.anomalia_dual_eq",
        "HermiticaZ12DeflacionSpectreConoH38.chi_cono",
        "HermiticaZ12DeflacionSpectreConoH38.chi_cono_exacto",
        "HermiticaZ12DeflacionSpectreConoH38.h14_sub_h15",
        "HermiticaZ12DeflacionSpectreConoH38.limpio_sub_total",
        "HermiticaZ12DeflacionSpectreConoH38.cono_encajes",
        "HermiticaZ12DeflacionSpectreConoH38.cierre_h38",
    ],
    "FormalizacionMonotile/Topologia/ReticuloHermiticoConoDiferencialH39.lean": [
        "ReticuloHermiticoConoDiferencialH39.GH_simetrica",
        "ReticuloHermiticoConoDiferencialH39.GK_simetrica",
        "ReticuloHermiticoConoDiferencialH39.gram_H_cuadratica",
        "ReticuloHermiticoConoDiferencialH39.gram_K_cuadratica",
        "ReticuloHermiticoConoDiferencialH39.det_GH",
        "ReticuloHermiticoConoDiferencialH39.det_GK",
        "ReticuloHermiticoConoDiferencialH39.det_S",
        "ReticuloHermiticoConoDiferencialH39.isometria_A2_suma_directa",
        "ReticuloHermiticoConoDiferencialH39.det_bloque_A2",
        "ReticuloHermiticoConoDiferencialH39.Ms_cuadrada",
        "ReticuloHermiticoConoDiferencialH39.acoplamiento_Ms_GH_GK",
        "ReticuloHermiticoConoDiferencialH39.GH_es_Ms_traspuesta_GK",
        "ReticuloHermiticoConoDiferencialH39.Ms_conmuta_GH",
        "ReticuloHermiticoConoDiferencialH39.Ms_escala_GH",
        "ReticuloHermiticoConoDiferencialH39.inversa_M_spec",
        "ReticuloHermiticoConoDiferencialH39.inversa_M_mu",
        "ReticuloHermiticoConoDiferencialH39.conjugacion_deflacion",
        "ReticuloHermiticoConoDiferencialH39.conjugacion_inflacion",
        "ReticuloHermiticoConoDiferencialH39.conjugaciones_dual",
        "ReticuloHermiticoConoDiferencialH39.cono_d1_d2_cero",
        "ReticuloHermiticoConoDiferencialH39.cono_d2_d3_cero",
        "ReticuloHermiticoConoDiferencialH39.cono_diferencial_cuadrado_cero",
        "ReticuloHermiticoConoDiferencialH39.cono_ejemplo",
        "ReticuloHermiticoConoDiferencialH39.ley_universal_adjuncion_celular",
        "ReticuloHermiticoConoDiferencialH39.adjuncion_h14_h15",
        "ReticuloHermiticoConoDiferencialH39.adjuncion_limpio_total",
        "ReticuloHermiticoConoDiferencialH39.adjuncion_corona_total",
        "ReticuloHermiticoConoDiferencialH39.cono_adjuncion_uno",
        "ReticuloHermiticoConoDiferencialH39.cierre_h39",
    ],
    "FormalizacionMonotile/Topologia/UnificacionMaestraH40.lean": [
        "UnificacionMaestraH40.gram_H_es_dos_H",
        "UnificacionMaestraH40.gram_K_es_dos_K",
        "UnificacionMaestraH40.norma_maestra",
        "UnificacionMaestraH40.norma_maestra_HK",
        "UnificacionMaestraH40.norma_maestra_unidad",
        "UnificacionMaestraH40.norma_giro_zeta12",
        "UnificacionMaestraH40.norma_maestra_ejemplos",
        "UnificacionMaestraH40.cassini_a",
        "UnificacionMaestraH40.cassini_b",
        "UnificacionMaestraH40.cassini_constantes",
        "UnificacionMaestraH40.cassini_bilateral",
        "UnificacionMaestraH40.cassini_primeros",
        "UnificacionMaestraH40.inflacion_deflacion_norma",
        "UnificacionMaestraH40.d1_cero",
        "UnificacionMaestraH40.d2_cero",
        "UnificacionMaestraH40.d1_neg",
        "UnificacionMaestraH40.d2_neg",
        "UnificacionMaestraH40.cono_d1_d2_cero",
        "UnificacionMaestraH40.cono_d2_d3_cero",
        "UnificacionMaestraH40.cono_diferencial_cuadrado_cero",
        "UnificacionMaestraH40.cono_exacto_grado1",
        "UnificacionMaestraH40.cono_exacto_grado2",
        "UnificacionMaestraH40.cono_exacto_grado3",
        "UnificacionMaestraH40.cono_exacto_positivo",
        "UnificacionMaestraH40.cono_identidad_contratible",
        "UnificacionMaestraH40.cierre_h40",
    ],
    "FormalizacionMonotile/Topologia/DiedralD12ConectorConoAdicionSpectreH41.lean": [
        "DiedralD12ConectorConoAdicionSpectreH41.mulM4_asoc",
        "DiedralD12ConectorConoAdicionSpectreH41.transposeM4_mul",
        "DiedralD12ConectorConoAdicionSpectreH41.mulM4_id_izq",
        "DiedralD12ConectorConoAdicionSpectreH41.mulM4_id_der",
        "DiedralD12ConectorConoAdicionSpectreH41.transposeM4_id",
        "DiedralD12ConectorConoAdicionSpectreH41.isometria_id",
        "DiedralD12ConectorConoAdicionSpectreH41.isometria_mul",
        "DiedralD12ConectorConoAdicionSpectreH41.isometria_rot_GH",
        "DiedralD12ConectorConoAdicionSpectreH41.isometria_rot_GK",
        "DiedralD12ConectorConoAdicionSpectreH41.isometria_conj_GH",
        "DiedralD12ConectorConoAdicionSpectreH41.isometria_conj_GK",
        "DiedralD12ConectorConoAdicionSpectreH41.isometria_potencia_rot_GH",
        "DiedralD12ConectorConoAdicionSpectreH41.isometria_potencia_rot_GK",
        "DiedralD12ConectorConoAdicionSpectreH41.isometria_reflejo_GH",
        "DiedralD12ConectorConoAdicionSpectreH41.isometria_reflejo_GK",
        "DiedralD12ConectorConoAdicionSpectreH41.d12M_longitud",
        "DiedralD12ConectorConoAdicionSpectreH41.nodup_of_map_nodup",
        "DiedralD12ConectorConoAdicionSpectreH41.d12M_firmas_nodup",
        "DiedralD12ConectorConoAdicionSpectreH41.d12M_nodup",
        "DiedralD12ConectorConoAdicionSpectreH41.orden_rotacion_doce",
        "DiedralD12ConectorConoAdicionSpectreH41.rotacion_seis_menos_uno",
        "DiedralD12ConectorConoAdicionSpectreH41.det_rot",
        "DiedralD12ConectorConoAdicionSpectreH41.involucion_conjugacion",
        "DiedralD12ConectorConoAdicionSpectreH41.det_conj",
        "DiedralD12ConectorConoAdicionSpectreH41.relacion_conjugacion",
        "DiedralD12ConectorConoAdicionSpectreH41.rot_por_once",
        "DiedralD12ConectorConoAdicionSpectreH41.isometria_de_mem_d12M",
        "DiedralD12ConectorConoAdicionSpectreH41.certificado_d12",
        "DiedralD12ConectorConoAdicionSpectreH41.aditivo_cero",
        "DiedralD12ConectorConoAdicionSpectreH41.aditivo_neg",
        "DiedralD12ConectorConoAdicionSpectreH41.cono_d1_d2_cero",
        "DiedralD12ConectorConoAdicionSpectreH41.cono_d2_d3_cero",
        "DiedralD12ConectorConoAdicionSpectreH41.cono_diferencial_cuadrado_cero",
        "DiedralD12ConectorConoAdicionSpectreH41.inclusion_es_cadena",
        "DiedralD12ConectorConoAdicionSpectreH41.inclusion_ciclos",
        "DiedralD12ConectorConoAdicionSpectreH41.inclusion_fronteras",
        "DiedralD12ConectorConoAdicionSpectreH41.conector1_diferencial",
        "DiedralD12ConectorConoAdicionSpectreH41.conector2_diferencial",
        "DiedralD12ConectorConoAdicionSpectreH41.ker_conector1_ciclos",
        "DiedralD12ConectorConoAdicionSpectreH41.ker_conector2_ciclos",
        "DiedralD12ConectorConoAdicionSpectreH41.ker_conector_igual_imagen_ciclos",
        "DiedralD12ConectorConoAdicionSpectreH41.pell_adicion",
        "DiedralD12ConectorConoAdicionSpectreH41.pell_duplicacion",
        "DiedralD12ConectorConoAdicionSpectreH41.pell_ejemplos",
        "DiedralD12ConectorConoAdicionSpectreH41.isometria_simultanea_GH_GK",
        "DiedralD12ConectorConoAdicionSpectreH41.conector_exacto",
        "DiedralD12ConectorConoAdicionSpectreH41.cierre_h41",
    ],
    "FormalizacionMonotile/Topologia/CentralizadorSpectreSucesionConoPellH42.lean": [
        "CentralizadorSpectreSucesionConoPellH42.specM_act",
        "CentralizadorSpectreSucesionConoPellH42.act_mulM4",
        "CentralizadorSpectreSucesionConoPellH42.spectre_conmuta_rotacion",
        "CentralizadorSpectreSucesionConoPellH42.spectre_conmuta_conjugacion",
        "CentralizadorSpectreSucesionConoPellH42.conmuta_mul",
        "CentralizadorSpectreSucesionConoPellH42.conmuta_potencia",
        "CentralizadorSpectreSucesionConoPellH42.spectre_conmuta_potencia_rot",
        "CentralizadorSpectreSucesionConoPellH42.spectre_conmuta_reflejo",
        "CentralizadorSpectreSucesionConoPellH42.spectre_conmuta_mem_d12M",
        "CentralizadorSpectreSucesionConoPellH42.potencia_specM_conmuta_mem",
        "CentralizadorSpectreSucesionConoPellH42.act_sumaM4",
        "CentralizadorSpectreSucesionConoPellH42.act_sumaMat",
        "CentralizadorSpectreSucesionConoPellH42.suma_potencias_rot",
        "CentralizadorSpectreSucesionConoPellH42.suma_potencias_rot_par",
        "CentralizadorSpectreSucesionConoPellH42.anulacion_orbita_dodecagonal",
        "CentralizadorSpectreSucesionConoPellH42.anulacion_orbita_hexagonal",
        "CentralizadorSpectreSucesionConoPellH42.energia_isometria",
        "CentralizadorSpectreSucesionConoPellH42.suma_energia",
        "CentralizadorSpectreSucesionConoPellH42.energia_orbita_GH",
        "CentralizadorSpectreSucesionConoPellH42.energia_orbita_GK",
        "CentralizadorSpectreSucesionConoPellH42.cancelacion_orbital_y_energia",
        "CentralizadorSpectreSucesionConoPellH42.aditivo_sub",
        "CentralizadorSpectreSucesionConoPellH42.exactitud_H0_D",
        "CentralizadorSpectreSucesionConoPellH42.exactitud_H1_D",
        "CentralizadorSpectreSucesionConoPellH42.exactitud_H2_D",
        "CentralizadorSpectreSucesionConoPellH42.exactitud_H0_C",
        "CentralizadorSpectreSucesionConoPellH42.exactitud_H1_C",
        "CentralizadorSpectreSucesionConoPellH42.exactitud_H2_C",
        "CentralizadorSpectreSucesionConoPellH42.sucesion_larga_exacta",
        "CentralizadorSpectreSucesionConoPellH42.cuasi_iso_grado0",
        "CentralizadorSpectreSucesionConoPellH42.cuasi_iso_grado1",
        "CentralizadorSpectreSucesionConoPellH42.cuasi_iso_grado2",
        "CentralizadorSpectreSucesionConoPellH42.cuasi_isomorfismo",
        "CentralizadorSpectreSucesionConoPellH42.parMu_a_eq",
        "CentralizadorSpectreSucesionConoPellH42.docagne_aux",
        "CentralizadorSpectreSucesionConoPellH42.docagne_pell3",
        "CentralizadorSpectreSucesionConoPellH42.divisibilidad_escalas_pell3",
        "CentralizadorSpectreSucesionConoPellH42.docagne_ejemplos",
        "CentralizadorSpectreSucesionConoPellH42.divisibilidad_ejemplos",
        "CentralizadorSpectreSucesionConoPellH42.cierre_h42",
    ],
    "FormalizacionMonotile/Topologia/CayleyHamiltonSpectreNaturalidadConoPellH43.lean": [
        "CayleyHamiltonSpectreNaturalidadConoPellH43.specM_cuadrado",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.cayley_hamilton_spectre",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.chi_factorizado",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.mul_specM_combinacion",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.potencia_specM_forma",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.traza_combinacion",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.traza_potencia_specM",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.parMu_dos_pasos",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.traza_specM_recurrencia",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.det_combinacion",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.determinante_spectre_uno",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.determinante_potencia_spectre",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.norma_espectral_gram",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.traza_y_norma_spectre",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.aditivo_escala_signo",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.phi_conoD1",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.phi_conoD2",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.phi_diagonal_diferencial",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.phi_inclusion",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.phi_conector",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.naturalidad_phi_cono",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.ecuacion_pell3",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.pell3_indice_par_suma_cuadrados",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.pell3_indice_par_producto",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.pell3_indice_impar_productos",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.pell3_indice_impar_diferencia_cuadrados",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.pell3_indice_impar_norma",
        "CayleyHamiltonSpectreNaturalidadConoPellH43.identidad_ingenua_falsa",
    ],
    "FormalizacionMonotile/Topologia/DeflacionSpectreHomotopiaConoBezoutPellH44.lean": [
        "DeflacionSpectreHomotopiaConoBezoutPellH44.deflacion_forma_combinacion",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.inversa_spectre_izquierda_derecha",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.determinante_deflacion_uno",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.gramM4_escala",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.gramM4_suma",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.gramM4_mul",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.deflacion_formas_GH_GK",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.mulM4_suma_izq",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.mulM4_suma_der",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.mulM4_escala_izq",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.mulM4_escala_der",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.deflacion_conmuta_mem_d12M",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.parMu_pares_dos_pasos",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.combinacion_gram_H",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.combinacion_gram_K",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.escalado_cuadratico_potencia_spectre",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.homotopia_induce_igualdad_homologia",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.isomorfismo_conos_homotopicos",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.bezout_pell3",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.bezout_pell3_signo_invertido",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.bezout_pell3_explicito",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.identidades_pares_pell3",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.dualidad_paridad_pell3",
        "DeflacionSpectreHomotopiaConoBezoutPellH44.cierre_h44",
    ],
    "FormalizacionMonotile/Topologia/InvarianciaNormaSpectreCincoConoCassiniPellH45.lean": [
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.parMu_a_sub_dos_b",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.potencia_spectre_lineal",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.potencia_spectre_lineal_forma",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.potencia_spectre_lineal_explicito",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.mulZ12_uno_izq",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.actM4_potencia_specM",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.invariancia_norma_spectre",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.norma_bicuadratica_cuatro_norma",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.invariancia_norma_bicuadratica_spectre",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.invariancia_norma_explicita",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.funtorialidad_cono_id_izq",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.funtorialidad_cono_id_der",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.funtorialidad_cono_asoc",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.isomorfismoCono_inyectivo_psi0",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.isomorfismoCono_inyectivo_psi1",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.isomorfismoCono_inyectivo_psi2",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.isomorfismoCono_inyectivo_psi3",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.lema_cinco_cono_aciclico",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.lema_cinco_cono_cuasi_isomorfismo",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.aciclicidad_conos_homotopicos",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.cassini_determinante_pell3",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.suma_indices_b_pell3",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.suma_indices_a_pell3",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.suma_indices_b_simetrica",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.suma_indices_explicito",
        "InvarianciaNormaSpectreCincoConoCassiniPellH45.cierre_h45",
    ],
    "FormalizacionMonotile/Topologia/MinimoPotenciaSpectrePuppeConoPellH46.lean": [
        "MinimoPotenciaSpectrePuppeConoPellH46.combinacionM4_suma",
        "MinimoPotenciaSpectrePuppeConoPellH46.combinacionM4_escala",
        "MinimoPotenciaSpectrePuppeConoPellH46.combinacionM4_uno",
        "MinimoPotenciaSpectrePuppeConoPellH46.combinacionM4_cero",
        "MinimoPotenciaSpectrePuppeConoPellH46.combinacionM4_mul",
        "MinimoPotenciaSpectrePuppeConoPellH46.cuadratica_potencia_spectre",
        "MinimoPotenciaSpectrePuppeConoPellH46.polinomio_potencia_expansion",
        "MinimoPotenciaSpectrePuppeConoPellH46.traza_potencia_doble",
        "MinimoPotenciaSpectrePuppeConoPellH46.caracteristico_potencia_spectre",
        "MinimoPotenciaSpectrePuppeConoPellH46.formaCuadratica4_suma",
        "MinimoPotenciaSpectrePuppeConoPellH46.formaCuadratica4_escala",
        "MinimoPotenciaSpectrePuppeConoPellH46.formaCuadratica4_act_gram",
        "MinimoPotenciaSpectrePuppeConoPellH46.polarizacion_formas_potencia_spectre",
        "MinimoPotenciaSpectrePuppeConoPellH46.pi_cono_inclusion_morfismo",
        "MinimoPotenciaSpectrePuppeConoPellH46.cono_inclusion_cuadra",
        "MinimoPotenciaSpectrePuppeConoPellH46.puppe_H0_trivial",
        "MinimoPotenciaSpectrePuppeConoPellH46.puppe_ciclo1_lift",
        "MinimoPotenciaSpectrePuppeConoPellH46.puppe_borde1_lift",
        "MinimoPotenciaSpectrePuppeConoPellH46.puppe_ciclo2_lift",
        "MinimoPotenciaSpectrePuppeConoPellH46.puppe_borde2_lift",
        "MinimoPotenciaSpectrePuppeConoPellH46.puppe_ciclo3_lift",
        "MinimoPotenciaSpectrePuppeConoPellH46.puppe_borde3_lift",
        "MinimoPotenciaSpectrePuppeConoPellH46.puppe_cuasi_isomorfismo",
        "MinimoPotenciaSpectrePuppeConoPellH46.multiplicacion_pell3",
        "MinimoPotenciaSpectrePuppeConoPellH46.diferencia_pell3",
        "MinimoPotenciaSpectrePuppeConoPellH46.triple_escala_pell3",
        "MinimoPotenciaSpectrePuppeConoPellH46.triple_escala_pell3_valores",
        "MinimoPotenciaSpectrePuppeConoPellH46.cierre_h46",
    ],
    "FormalizacionMonotile/Topologia/GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.lean": [
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.J_Spec_matriz",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.cuadrado_generador_hiperbolico",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.traza_generador_hiperbolico",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.determinante_generador_hiperbolico",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.accion_generador_formas_GH_GK",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.combinacionJ_suma",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.combinacionJ_escala",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.combinacionJ_mul",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.combinacionJ_uno",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.combinacionJ_cero",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.combinacionJ_cero_der",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.combinacionJ_cero_izq",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.combinacionJ_specM",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.combinacionJ_generador",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.combinacionJ_inversa",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.potencia_specM_combinacionJ",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.inversaSpec_es_deflacion",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.inversaSpec_forma",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.inversa_spectre_bilateral",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.potencia_inversa_combinacionJ",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.cosh_sinh_potencias",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.descomposicion_hiperbolica_bilateral",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.sucesion_exacta_larga_cono",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.aciclico_implica_cuasi",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.cuasi_implica_aciclico",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.cuasi_isomorfismo_ssi_cono_aciclico",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.catalan_a_pell3",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.catalan_b_pell3",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.catalan_ejemplos",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.divisibilidad_b_pell3",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.resto_a_doble_pell3",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.paso_divisibilidad_a_pell3",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.divisibilidad_a_impar_pell3",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.divisibilidad_ejemplos_h47",
        "GeneradorHiperbolicoSpectreExactaConoCatalanPellH47.cierre_h47",
    ],
    "FormalizacionMonotile/Topologia/SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.lean": [
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.gramM4_combinacionJ_GH",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.gramM4_combinacionJ_GK",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.gramM4_potencia_GH",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.gramM4_potencia_inversa_GH",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.gramM4_potencia_GK",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.gramM4_potencia_inversa_GK",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.suma_gram_GH_bilateral",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.diferencia_gram_GH_bilateral",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.suma_gram_GK_bilateral",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.diferencia_gram_GK_bilateral",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.caracteristicoJ_polinomio",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.caracteristicoJ_expandido",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.recurrencia_generacional_a",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.recurrencia_generacional_b",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.potencia_par_recurrencia_catorce",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.retraccion_seccion_uno",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.retraccion_seccion_dos",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.escision_componentes_uno",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.escision_componentes_dos",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.seccion_diferencial_uno",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.seccion_diferencial_dos",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.escision_cono",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.phi_proyeccion",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.naturalidad_escision",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.puente_a_diferencia",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.puente_a_suma",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.identidad_producto_pell3",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.determinante_pell3",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.a_indice_impar_doble",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.b_indice_impar_izquierda",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.b_indice_impar_derecha",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.a_par_es_impar",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.a_impar_es_par",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.b_par_es_par",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.b_impar_es_impar",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.tres_no_dvd_a",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.b_multiplo_de_tres",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.b_no_multiplo_tres_uno",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.b_no_multiplo_tres_dos",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.paridad_sistema",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.dos_dvd_b_iff",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.tres_dvd_b_iff",
        "SimetriaGeneracionalSpectreEscisionConoCongruenciaPellH48.cierre_h48",
    ],
    "FormalizacionMonotile/Topologia/UnidadesPell3TorreConosMarkovH49.lean": [
        "UnidadesPell3TorreConosMarkovH49.mulPar_cero_izq",
        "UnidadesPell3TorreConosMarkovH49.mulPar_cero_der",
        "UnidadesPell3TorreConosMarkovH49.mulPar_uno_izq",
        "UnidadesPell3TorreConosMarkovH49.mulPar_uno_der",
        "UnidadesPell3TorreConosMarkovH49.mulPar_conmutativo",
        "UnidadesPell3TorreConosMarkovH49.mulPar_asociativo",
        "UnidadesPell3TorreConosMarkovH49.normaPar_mul",
        "UnidadesPell3TorreConosMarkovH49.normaPar_mu",
        "UnidadesPell3TorreConosMarkovH49.normaPar_inversa",
        "UnidadesPell3TorreConosMarkovH49.mulPar_mu_inversa",
        "UnidadesPell3TorreConosMarkovH49.mulPar_inversa_mu",
        "UnidadesPell3TorreConosMarkovH49.normaPar_parMu",
        "UnidadesPell3TorreConosMarkovH49.potPar_cero",
        "UnidadesPell3TorreConosMarkovH49.potPar_succ",
        "UnidadesPell3TorreConosMarkovH49.parMu_mulPar",
        "UnidadesPell3TorreConosMarkovH49.potPar_mu",
        "UnidadesPell3TorreConosMarkovH49.parMu_norma_multiplicativa",
        "UnidadesPell3TorreConosMarkovH49.cuadrado_no_negativo",
        "UnidadesPell3TorreConosMarkovH49.cuadrado_positivo",
        "UnidadesPell3TorreConosMarkovH49.descensoPar_aplicado",
        "UnidadesPell3TorreConosMarkovH49.descensoPar_mulPar",
        "UnidadesPell3TorreConosMarkovH49.descenso_norma",
        "UnidadesPell3TorreConosMarkovH49.descenso_fst_pos",
        "UnidadesPell3TorreConosMarkovH49.descenso_snd_nonneg",
        "UnidadesPell3TorreConosMarkovH49.descenso_fst_lt",
        "UnidadesPell3TorreConosMarkovH49.descenso_parMu",
        "UnidadesPell3TorreConosMarkovH49.clasificacion_pell3",
        "UnidadesPell3TorreConosMarkovH49.markov_a",
        "UnidadesPell3TorreConosMarkovH49.markov_b",
        "UnidadesPell3TorreConosMarkovH49.vieta_suma_a",
        "UnidadesPell3TorreConosMarkovH49.vieta_suma_b",
        "UnidadesPell3TorreConosMarkovH49.vieta_producto_a",
        "UnidadesPell3TorreConosMarkovH49.vieta_producto_b",
        "UnidadesPell3TorreConosMarkovH49.gcd_pell3",
        "UnidadesPell3TorreConosMarkovH49.gcd_escalas_pell3_finito",
        "UnidadesPell3TorreConosMarkovH49.gcd_escalas_pell3_rango",
        "UnidadesPell3TorreConosMarkovH49.cono_identidad_d1",
        "UnidadesPell3TorreConosMarkovH49.cono_identidad_d2",
        "UnidadesPell3TorreConosMarkovH49.cono_identidad_d3",
        "UnidadesPell3TorreConosMarkovH49.cono_identidad_aciclico",
        "UnidadesPell3TorreConosMarkovH49.identidad_es_cuasi_iso",
        "UnidadesPell3TorreConosMarkovH49.torre_conos_estable",
        "UnidadesPell3TorreConosMarkovH49.cierre_h49",
    ],
    "FormalizacionMonotile/Topologia/CierreCicloUnidadesPell3DivisibilidadConoH50.lean": [
        "CierreCicloUnidadesPell3DivisibilidadConoH50.cuadrado_mod_tres",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.no_solucion_pell3_negativa",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.parMu_nonneg",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.aN_cast",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.bN_cast",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.clasificacion_unidades_pell3",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.bN_cero",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.bN_adicion",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.gcd_pell3_nat",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.gcd_mul_coprime_izq",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.bN_dvd_mul",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.coprime_aN_qn_bN",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.paso_euclides",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.gcd_bN",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.divisibilidad_fuerte_universal_b_pell3",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.inversaSpec_act",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.actM4_potencia_inversaSpec",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.invariancia_norma_deflacion",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.escala_neg_combinacionJ",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.escala_neg_combinacionJ_inv",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.firmas_matriciales",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.invariancia_norma_firmada",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.sumaPar_cero_der",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.sumaPar_cero_izq",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.contratacion_aciclico",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.cono_iso_aciclico",
        "CierreCicloUnidadesPell3DivisibilidadConoH50.cierre_ciclo_h41_h50",
    ],
    "FormalizacionMonotile/Topologia/AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.lean": [
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.determinante_convergentes_pell3",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.salto_dos_pasos_pell3",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.descomposicion_bezout_convergentes",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.tres_dvd_cuadrado",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.irracionalidad_nat",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.irracionalidad_cuadratica_tres",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.minimalidad_residuo_pell3",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.optimalidad_convergentes_pell3",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.algebraJ_es_generador",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.actM4_add",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.actM4_escala",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.dif1_dif2",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.dif1_no_nulo",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.dif2_no_nulo",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.dif1_equivariante",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.dif2_equivariante",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.combinacionM4_conmuta_mem_d12M",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.conmutatividad_algebra_J_D12",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.equivariancia_cono_matricial_spectre",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.aditivo_suma_sub",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.homotopia_simetria",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.homotopia_cuasi_adelante",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.equivalencia_homotopica_casi_isomorfismo",
        "AproximacionDiofanticaSqrt3EquivarianciaZ12HomotopiaH51.cierre_h51",
    ],
    "FormalizacionMonotile/Topologia/CotizacionPell3ConoMatricialH52.lean": [
        "CotizacionPell3ConoMatricialH52.parMu_pos",
        "CotizacionPell3ConoMatricialH52.parMu_b_pos",
        "CotizacionPell3ConoMatricialH52.cotizacion_inferior",
        "CotizacionPell3ConoMatricialH52.cotizacion_superior",
        "CotizacionPell3ConoMatricialH52.ancho_cotizacion",
        "CotizacionPell3ConoMatricialH52.cotizacion_pell3",
        "CotizacionPell3ConoMatricialH52.int_cuadrado_no_negativo",
        "CotizacionPell3ConoMatricialH52.centralizador_forma",
        "CotizacionPell3ConoMatricialH52.centralizador_libre",
        "CotizacionPell3ConoMatricialH52.cuadrado_forma",
        "CotizacionPell3ConoMatricialH52.det_forma",
        "CotizacionPell3ConoMatricialH52.nilpotente_forma",
        "CotizacionPell3ConoMatricialH52.obstruccion_diferencial",
        "CotizacionPell3ConoMatricialH52.dc1_dc2",
        "CotizacionPell3ConoMatricialH52.dc2_dc3",
        "CotizacionPell3ConoMatricialH52.dc_dos_nulo",
        "CotizacionPell3ConoMatricialH52.dc_equivariantes",
        "CotizacionPell3ConoMatricialH52.combinacionJ_conmuta",
        "CotizacionPell3ConoMatricialH52.combinacionJ_conmuta_mem_d12M",
        "CotizacionPell3ConoMatricialH52.dc_equivariantes_d12",
        "CotizacionPell3ConoMatricialH52.dc_equivariantes_espectre",
        "CotizacionPell3ConoMatricialH52.dc3_inyectiva",
        "CotizacionPell3ConoMatricialH52.dc1_sobre",
        "CotizacionPell3ConoMatricialH52.dc1_exacto",
        "CotizacionPell3ConoMatricialH52.dc2_exacto",
        "CotizacionPell3ConoMatricialH52.cono_aciclico",
        "CotizacionPell3ConoMatricialH52.cono_espectre_aciclico",
        "CotizacionPell3ConoMatricialH52.proyeccion_inclusion",
        "CotizacionPell3ConoMatricialH52.proyeccion_seccion",
        "CotizacionPell3ConoMatricialH52.inclusion_inyectiva",
        "CotizacionPell3ConoMatricialH52.exacta_en_el_medio",
        "CotizacionPell3ConoMatricialH52.naturalidad_diferenciales",
        "CotizacionPell3ConoMatricialH52.naturalidad_inclusion",
        "CotizacionPell3ConoMatricialH52.naturalidad_proyeccion",
        "CotizacionPell3ConoMatricialH52.ses_exacta_y_natural",
        "CotizacionPell3ConoMatricialH52.cierre_h52",
    ],
    "FormalizacionMonotile/Topologia/"
    "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.lean": [
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.mulM4_cero_der",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.mulM4_cero_izq",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.sumaM4_cero_der",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.sumaM4_cero_izq",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.escalaM4_cero",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.diagM8_conmuta_bloques",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.clasificacion_centralizador_rango8",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.coeficientes_unicos",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.combinacionJ_ext",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.identidad_cayley_hamilton_rango8",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.familiaNilpotente_cuadrado",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.familiaNilpotente_no_nula",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.familiaNilpotente_conmuta",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.familiaNilpotente_conmuta_d12",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.potencia_conmuta_generador",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.potencia_inversa_conmuta_generador",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.familiaNilpotente_conmuta_espectre",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.denominador_menor_que_numerador",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.crecimiento_denominadores_pell3",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.crecimiento_exponencial_pell3",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.crecimiento_exponencial_pell3_superior",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.ventana_crecimiento_pell3",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.determinante_nulo_multiplo",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.separacion_denominadores_menores",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.identidad_residuo_pell3",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.no_mejora_residuo_pell3",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.PsiCono_inverso_bilateral",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.PsiCono_conserva_inclusion",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.PsiCono_conserva_proyeccion",
        "EndomorfismosD12Rango8AproximacionConoHomotopicoH53.cierre_h53",
    ],
    "FormalizacionMonotile/Topologia/ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.lean": [
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.bloques_inyectiva",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.existe_representacion",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.representacion_unica",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.ocho_grados_libertad",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.normaPar_mul",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.normaPar_cero",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.combinacionJ_cero_iff",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.combinacionJ_mul_cero_iff",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.trazaBloques_bloques",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.detBloques_bloques",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.escalaM4_neg_neg",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.neg_de_suma_cero",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.nilpotente_implica_traza_det",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.traza_det_implica_nilpotente",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.nilpotente_iff_traza_det",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.ecuaciones_cono_iff",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.familiaNilpotente_ecuaciones",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.pell3_norma",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.cota_superior_decreciente",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.cota_inferior_creciente",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.encierro_bilateral",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.ancho_ventana",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.numerador_acotado",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.contraccion_ventana",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.sumaV8_asoc",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.sumaV8_comm",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.sumaV8_cero_der",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.sumaV8_neg_der",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.negV8_neg",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.negV8_suma",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.actM8_add",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.actM8_neg",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.actM8_cero",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.actM8_negM8",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.actDiag8_add",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.actDiag8_neg",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.cono8_d1_d2_cero",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.cono8_d2_d3_cero",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.Psi8_inverso_bilateral",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.Psi8_conserva_inclusion",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.Psi8_conserva_proyeccion",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.Psi8_equivariante",
        "ConoNilpotenteRango8VentanaSqrt3EquivarianciaConoH54.cierre_h54",
    ],
    "FormalizacionMonotile/Topologia/DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.lean": [
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.det_bloqueReducido",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.det_bloqueReducidoOcho",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.determinante_escision_cuadrado",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.escision_intertwina",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.escision_inversa_izquierda",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.escision_inversa_derecha",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.escision_cero",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.escision_inversa_cero",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.escision_conserva_cuadrado",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.escision_nilpotente_iff",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.actM8_mulM8",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.actM8_ceroM8",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.complejo4_no_nula",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.familiaNilpotente_act_no_nula",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.cono4_d1_d2",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.cono4_d2_d3",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.actM8_conmuta",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.complejo4_equivariante",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.complejo4_equivariante_d12",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.separacion_superior",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.separacion_inferior",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.parMu_b_ge",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.umbral_pell",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.umbral_pell_inferior",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.contraejemplo_ventana",
        "DeterminanteBloquesRango8Complejo4TerminosSeparacionH55.cierre_h55",
    ],
    "FormalizacionMonotile/Topologia/VentanaPell3ClasificacionOrbitaUnidadH56.lean": [
        "VentanaPell3ClasificacionOrbitaUnidadH56.norma_mu",
        "VentanaPell3ClasificacionOrbitaUnidadH56.eval_desplazamiento",
        "VentanaPell3ClasificacionOrbitaUnidadH56.eval_muIter",
        "VentanaPell3ClasificacionOrbitaUnidadH56.norma_muIter",
        "VentanaPell3ClasificacionOrbitaUnidadH56.eval_cero",
        "VentanaPell3ClasificacionOrbitaUnidadH56.eval_pos_iff_ratio",
        "VentanaPell3ClasificacionOrbitaUnidadH56.ratio_diferencia",
        "VentanaPell3ClasificacionOrbitaUnidadH56.ratio_decreciente",
        "VentanaPell3ClasificacionOrbitaUnidadH56.parMu_b_pos",
        "VentanaPell3ClasificacionOrbitaUnidadH56.eval_succ_pos_of_pos",
        "VentanaPell3ClasificacionOrbitaUnidadH56.existe_positivo",
        "VentanaPell3ClasificacionOrbitaUnidadH56.clasificacion_ventana",
        "VentanaPell3ClasificacionOrbitaUnidadH56.regimen_no_negativo",
        "VentanaPell3ClasificacionOrbitaUnidadH56.contraejemplo_como_desplazamiento",
        "VentanaPell3ClasificacionOrbitaUnidadH56.contraejemplo_cero",
        "VentanaPell3ClasificacionOrbitaUnidadH56.orbita_equivariante",
        "VentanaPell3ClasificacionOrbitaUnidadH56.cierre_h56",
    ],
    "FormalizacionMonotile/Topologia/AutodualidadVentanaPell3DescensoConoH57.lean": [
        "AutodualidadVentanaPell3DescensoConoH57.eval_succ_rec",
        "AutodualidadVentanaPell3DescensoConoH57.evalInf_succ_rec",
        "AutodualidadVentanaPell3DescensoConoH57.par_evaluaciones_succ",
        "AutodualidadVentanaPell3DescensoConoH57.orbita_lee_evaluaciones",
        "AutodualidadVentanaPell3DescensoConoH57.orbita_segunda",
        "AutodualidadVentanaPell3DescensoConoH57.orbita_primera",
        "AutodualidadVentanaPell3DescensoConoH57.signo_orbita",
        "AutodualidadVentanaPell3DescensoConoH57.formula_adicion",
        "AutodualidadVentanaPell3DescensoConoH57.formula_adicion_cero",
        "AutodualidadVentanaPell3DescensoConoH57.vecConvergente_succ",
        "AutodualidadVentanaPell3DescensoConoH57.adjuncion",
        "AutodualidadVentanaPell3DescensoConoH57.eval_como_emparejamiento",
        "AutodualidadVentanaPell3DescensoConoH57.cono_descendido",
        "AutodualidadVentanaPell3DescensoConoH57.entrada_al_cono",
        "AutodualidadVentanaPell3DescensoConoH57.ya_en_el_cono",
        "AutodualidadVentanaPell3DescensoConoH57.cierre_h57",
    ],
    "FormalizacionMonotile/Topologia/BiseccionProfundidadPell3ContraccionComplejo4H58.lean": [
        "BiseccionProfundidadPell3ContraccionComplejo4H58.muH_pos_paso_negativo",
        "BiseccionProfundidadPell3ContraccionComplejo4H58.biseccion_paso_negativo",
        "BiseccionProfundidadPell3ContraccionComplejo4H58.caracterizacion_cero_orbita",
        "BiseccionProfundidadPell3ContraccionComplejo4H58.cota_profundidad_eval",
        "BiseccionProfundidadPell3ContraccionComplejo4H58.cota_exponencial_profundidad",
        "BiseccionProfundidadPell3ContraccionComplejo4H58.escalaM4_id_J",
        "BiseccionProfundidadPell3ContraccionComplejo4H58.contraccion_D_S_suma",
        "BiseccionProfundidadPell3ContraccionComplejo4H58.contraccion_identidad_1",
        "BiseccionProfundidadPell3ContraccionComplejo4H58.contraccion_identidad_2",
        "BiseccionProfundidadPell3ContraccionComplejo4H58.contraccion_conmuta_diag",
        "BiseccionProfundidadPell3ContraccionComplejo4H58.contraccion_conmuta_d12",
        "BiseccionProfundidadPell3ContraccionComplejo4H58.contraccion_conmuta_potencias",
        "BiseccionProfundidadPell3ContraccionComplejo4H58.contraccion_eslabones_conmutan_d12",
        "BiseccionProfundidadPell3ContraccionComplejo4H58.cuadrado_no_neg",
        "BiseccionProfundidadPell3ContraccionComplejo4H58.cuadrado_pos_de_ne",
        "BiseccionProfundidadPell3ContraccionComplejo4H58.contraccion_escalar_pos",
        "BiseccionProfundidadPell3ContraccionComplejo4H58.cierre_h58",
    ],
    "FormalizacionMonotile/Topologia/RapidezPell3TorsionMediaCierreNilpotenteH59.lean": [
        "RapidezPell3TorsionMediaCierreNilpotenteH59.sq_le_sq_iff_nonneg",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.sq_lt_sq_iff_nonneg",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.coord_muIter",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.eval_nonneg_iff_ratio",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.rapidez_no_negativa",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.rapidez_positiva",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.factor_tres_paso_negativo",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.raya_unidades_cero",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.raya_unidades_uno",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.raya_unidades_anterior",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.ley_raya_unidades",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.caja_no_negativa",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.caja_positiva",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.caja_siguiente_positivo",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.mulM8_asoc",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.mulM8_suma_izq",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.mulM8_suma_der",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.mulM8_escala_izq",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.mulM8_escala_der",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.mulM8_id_izq",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.mulM8_cero_der",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.escalaM8_escala",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.sumaM8_escala",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.sumaM8_cero_der",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.escalaM8_uno",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.rotacion_cuadrado",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.aniquilacion_ciclo_por_c",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.exactitud_entera_c_uno",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.cierre_nilpotente_rotacion_wick",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.rotacion_wick_conmuta_d12",
        "RapidezPell3TorsionMediaCierreNilpotenteH59.cierre_h59",
    ],
    "FormalizacionMonotile/Topologia/FraccionContinuaPell3WickEisensteinH60.lean": [
        "FraccionContinuaPell3WickEisensteinH60.Q_wick",
        "FraccionContinuaPell3WickEisensteinH60.norma_wick_no_negativa",
        "FraccionContinuaPell3WickEisensteinH60.norma_wick_cero",
        "FraccionContinuaPell3WickEisensteinH60.contraccion_D_S_wick",
        "FraccionContinuaPell3WickEisensteinH60.residuo_cuadrado_mod_cuatro",
        "FraccionContinuaPell3WickEisensteinH60.c_no_es_dos_mod_cuatro",
        "FraccionContinuaPell3WickEisensteinH60.unidades_norma_uno",
        "FraccionContinuaPell3WickEisensteinH60.unidades_norma_cuatro",
        "FraccionContinuaPell3WickEisensteinH60.profundidad_es_ratio",
        "FraccionContinuaPell3WickEisensteinH60.profundidad_invariante_escala",
        "FraccionContinuaPell3WickEisensteinH60.holgura_no_acotada",
        "FraccionContinuaPell3WickEisensteinH60.identidades",
        "FraccionContinuaPell3WickEisensteinH60.det_raza",
        "FraccionContinuaPell3WickEisensteinH60.raya_profundidad",
        "FraccionContinuaPell3WickEisensteinH60.profundidad_unica",
        "FraccionContinuaPell3WickEisensteinH60.profundidad_extrema",
        "FraccionContinuaPell3WickEisensteinH60.raya_satura_rejilla",
    ],
    "FormalizacionMonotile/Topologia/ProfundidadEfectivaPell3H61.lean": [
        "ProfundidadEfectivaPell3H61.profundidad_cero",
        "ProfundidadEfectivaPell3H61.eval_neg_de_menores",
        "ProfundidadEfectivaPell3H61.eval_nonneg_de_menores",
        "ProfundidadEfectivaPell3H61.profundidad_local_succ",
        "ProfundidadEfectivaPell3H61.profundidad_paso",
        "ProfundidadEfectivaPell3H61.profundidad_dicotomia",
        "ProfundidadEfectivaPell3H61.parMu_a_ge_dos_pow",
        "ProfundidadEfectivaPell3H61.profundidad_dos_pow_le",
        "ProfundidadEfectivaPell3H61.factor_tres_universal",
        "ProfundidadEfectivaPell3H61.factor_grande_no_universal",
        "ProfundidadEfectivaPell3H61.existe_profundidad_acotada",
        "ProfundidadEfectivaPell3H61.existe_profundidad",
        "ProfundidadEfectivaPell3H61.saturacion_iff_extremo",
        "ProfundidadEfectivaPell3H61.eval_testigo_uno",
        "ProfundidadEfectivaPell3H61.profundidad_testigo",
        "ProfundidadEfectivaPell3H61.rejilla_testigo",
        "ProfundidadEfectivaPell3H61.saturacion_no_implica_profundidad",
    ],
    "FormalizacionMonotile/Topologia/AnilloConductor2EisensteinYLogPellH62.lean": [
        "AnilloConductor2EisensteinYLogPellH62.buscarAux_spec",
        "AnilloConductor2EisensteinYLogPellH62.buscarAux_spec_log",
        "AnilloConductor2EisensteinYLogPellH62.buscarAux_es_primero",
        "AnilloConductor2EisensteinYLogPellH62.parMu_doble",
        "AnilloConductor2EisensteinYLogPellH62.pellFast_eq",
        "AnilloConductor2EisensteinYLogPellH62.evalRapida_eq",
        "AnilloConductor2EisensteinYLogPellH62.iota_norma",
        "AnilloConductor2EisensteinYLogPellH62.mulE_Q",
        "AnilloConductor2EisensteinYLogPellH62.iota_uno",
        "AnilloConductor2EisensteinYLogPellH62.iota_mul",
        "AnilloConductor2EisensteinYLogPellH62.iota_inyectiva",
        "AnilloConductor2EisensteinYLogPellH62.iota_imagen_iff",
        "AnilloConductor2EisensteinYLogPellH62.Q_unidades",
        "AnilloConductor2EisensteinYLogPellH62.unidad_imagen_paridad",
        "AnilloConductor2EisensteinYLogPellH62.iota_wick",
        "AnilloConductor2EisensteinYLogPellH62.Q_mulE_wick",
        "AnilloConductor2EisensteinYLogPellH62.profundidad_le_log2",
        "AnilloConductor2EisensteinYLogPellH62.profundidadRapida_eq_profundidad",
    ],
    "FormalizacionMonotile/Topologia/MultiplicidadEisensteinYCosteLogPellH63.lean": [
        "MultiplicidadEisensteinYCosteLogPellH63.Q_par_iff_ambos_pares",
        "MultiplicidadEisensteinYCosteLogPellH63.Q_par_cuatro",
        "MultiplicidadEisensteinYCosteLogPellH63.Q_dos_mod_cuatro_imposible",
        "MultiplicidadEisensteinYCosteLogPellH63.biyeccion_par_conductor2",
        "MultiplicidadEisensteinYCosteLogPellH63.rot1_rot1",
        "MultiplicidadEisensteinYCosteLogPellH63.rot2_rot2",
        "MultiplicidadEisensteinYCosteLogPellH63.rot1_rot2",
        "MultiplicidadEisensteinYCosteLogPellH63.rot2_rot1",
        "MultiplicidadEisensteinYCosteLogPellH63.sexto_inyectiva",
        "MultiplicidadEisensteinYCosteLogPellH63.segundas_impares",
        "MultiplicidadEisensteinYCosteLogPellH63.sexto_paridades",
        "MultiplicidadEisensteinYCosteLogPellH63.orbita_impar",
        "MultiplicidadEisensteinYCosteLogPellH63.rotK_Q",
        "MultiplicidadEisensteinYCosteLogPellH63.orbita_rotaciones",
        "MultiplicidadEisensteinYCosteLogPellH63.rotK_inyectiva",
        "MultiplicidadEisensteinYCosteLogPellH63.biyeccion_multiplicidad",
        "MultiplicidadEisensteinYCosteLogPellH63.ley_multiplicidad_impar",
        "MultiplicidadEisensteinYCosteLogPellH63.multiplicidad_par",
        "MultiplicidadEisensteinYCosteLogPellH63.cuatro_dvide_representacion",
        "MultiplicidadEisensteinYCosteLogPellH63.r_par_igual",
        "MultiplicidadEisensteinYCosteLogPellH63.sin_representacion_dos_mod_cuatro",
        "MultiplicidadEisensteinYCosteLogPellH63.pasosPellFast_eq_log2",
        "MultiplicidadEisensteinYCosteLogPellH63.pasosPellFast_itera",
        "MultiplicidadEisensteinYCosteLogPellH63.costeProfundidadRapida_le",
        "MultiplicidadEisensteinYCosteLogPellH63.coste_global_log_log",
        "MultiplicidadEisensteinYCosteLogPellH63.cierre_h63",
    ],
    "FormalizacionMonotile/Topologia/AsintoticaProfundidadYDominioFundamentalH64.lean": [
        "AsintoticaProfundidadYDominioFundamentalH64.parMu_dos_pasos",
        "AsintoticaProfundidadYDominioFundamentalH64.razon_paso",
        "AsintoticaProfundidadYDominioFundamentalH64.razon_desde_uno",
        "AsintoticaProfundidadYDominioFundamentalH64.razon_no_negativa",
        "AsintoticaProfundidadYDominioFundamentalH64.razon_creciente",
        "AsintoticaProfundidadYDominioFundamentalH64.parMu_razon_siete_medios",
        "AsintoticaProfundidadYDominioFundamentalH64.parMu_cota_shift",
        "AsintoticaProfundidadYDominioFundamentalH64.parMu_cota_siete_medios",
        "AsintoticaProfundidadYDominioFundamentalH64.profundidad_cota_siete_medios",
        "AsintoticaProfundidadYDominioFundamentalH64.seiscientos_dos_pow_menor",
        "AsintoticaProfundidadYDominioFundamentalH64.profundidad_le_cinco_de_H_le_600",
        "AsintoticaProfundidadYDominioFundamentalH64.profundidad_saturada",
        "AsintoticaProfundidadYDominioFundamentalH64.profundidad_cinco_alcanzada",
        "AsintoticaProfundidadYDominioFundamentalH64.reducirPaso_conserva_forma",
        "AsintoticaProfundidadYDominioFundamentalH64.reducirPaso_inversa_paso",
        "AsintoticaProfundidadYDominioFundamentalH64.reducirIter_succ",
        "AsintoticaProfundidadYDominioFundamentalH64.reducirIter_formula",
        "AsintoticaProfundidadYDominioFundamentalH64.reducirIter_snd",
        "AsintoticaProfundidadYDominioFundamentalH64.reducirIter_snd_succ",
        "AsintoticaProfundidadYDominioFundamentalH64.reducirIter_conserva_forma",
        "AsintoticaProfundidadYDominioFundamentalH64.orbita_fundamental_dominio",
        "AsintoticaProfundidadYDominioFundamentalH64.orbita_fundamental_unica",
        "AsintoticaProfundidadYDominioFundamentalH64.dominio_fundamental_unico",
        "AsintoticaProfundidadYDominioFundamentalH64.normaO_iota",
        "AsintoticaProfundidadYDominioFundamentalH64.normaO_mul",
        "AsintoticaProfundidadYDominioFundamentalH64.sq_mod_tres_ne_dos",
        "AsintoticaProfundidadYDominioFundamentalH64.normaO_mod_tres_ne_dos",
        "AsintoticaProfundidadYDominioFundamentalH64.cierre_h64",
    ],
    "FormalizacionMonotile/Topologia/PrismasDodecagonalH65.lean": [
        "PrismasDodecagonalH65.potM_eq",
        "PrismasDodecagonalH65.TM_det",
        "PrismasDodecagonalH65.TM_traza",
        "PrismasDodecagonalH65.TM_cayley",
        "PrismasDodecagonalH65.detM_mul",
        "PrismasDodecagonalH65.potM_det",
        "PrismasDodecagonalH65.potM_dos_pasos",
        "PrismasDodecagonalH65.mu_raiz_cuadratica",
        "PrismasDodecagonalH65.escalera_eq_salto",
        "PrismasDodecagonalH65.a_doble_menos_uno",
        "PrismasDodecagonalH65.a_impar_menos_uno",
        "PrismasDodecagonalH65.b_doble",
        "PrismasDodecagonalH65.ordenPrisma_par",
        "PrismasDodecagonalH65.ordenPrisma_impar",
        "PrismasDodecagonalH65.ordenPrisma_tres",
        "PrismasDodecagonalH65.ordenPrisma_cuatro",
        "PrismasDodecagonalH65.ordenPrisma_cinco",
        "PrismasDodecagonalH65.ordenPrisma_par_dos",
        "PrismasDodecagonalH65.ordenPrisma_impar_dos",
        "PrismasDodecagonalH65.escalera_siete",
        "PrismasDodecagonalH65.quince_no_coprimo",
        "PrismasDodecagonalH65.ordenPrisma_quince",
        "PrismasDodecagonalH65.contraejemplo_quince",
        "PrismasDodecagonalH65.contraejemplo_seis",
        "PrismasDodecagonalH65.contraejemplo_diez",
        "PrismasDodecagonalH65.espectro_dodecagono",
        "PrismasDodecagonalH65.dodecagono_factor",
        "PrismasDodecagonalH65.dodecagono_cociente",
        "PrismasDodecagonalH65.adyacencia_minimal",
        "PrismasDodecagonalH65.sustitucion_adyacencia",
        "PrismasDodecagonalH65.caracteristico_por_minimo",
        "PrismasDodecagonalH65.escision_pequenos",
        "PrismasDodecagonalH65.escision_clase_uno",
        "PrismasDodecagonalH65.inertes_clase_dos",
    ],
    "FormalizacionMonotile/Topologia/LeyTresSumandosAntiprismaH66.lean": [
        "LeyTresSumandosAntiprismaH66.paridad_parMu",
        "LeyTresSumandosAntiprismaH66.b_paridad",
        "LeyTresSumandosAntiprismaH66.b_par_iff",
        "LeyTresSumandosAntiprismaH66.cuatro_dv_filtro",
        "LeyTresSumandosAntiprismaH66.escalera_impar",
        "LeyTresSumandosAntiprismaH66.tres_dvide_par",
        "LeyTresSumandosAntiprismaH66.tres_sumandos_orden",
        "LeyTresSumandosAntiprismaH66.tres_sumandos_cadena",
        "LeyTresSumandosAntiprismaH66.rango_primo_comun",
        "LeyTresSumandosAntiprismaH66.refuta_quince",
        "LeyTresSumandosAntiprismaH66.quince_orden_smith",
        "LeyTresSumandosAntiprismaH66.quince_cadena_smith",
        "LeyTresSumandosAntiprismaH66.dos_rango_par",
        "LeyTresSumandosAntiprismaH66.refuta_seis",
        "LeyTresSumandosAntiprismaH66.quince_resuena",
        "LeyTresSumandosAntiprismaH66.veintiuno_no_resuena",
        "LeyTresSumandosAntiprismaH66.treinta_y_tres_no_resuena",
        "LeyTresSumandosAntiprismaH66.treinta_y_cinco_no_resuena",
        "LeyTresSumandosAntiprismaH66.cuarenta_y_cinco_resuena",
        "LeyTresSumandosAntiprismaH66.cincuenta_y_uno_no_resuena",
        "LeyTresSumandosAntiprismaH66.cincuenta_y_cinco_no_resuena",
        "LeyTresSumandosAntiprismaH66.sesenta_y_tres_no_resuena",
        "LeyTresSumandosAntiprismaH66.fib_desplaza",
        "LeyTresSumandosAntiprismaH66.dorado_rec",
        "LeyTresSumandosAntiprismaH66.dorado_dos",
        "LeyTresSumandosAntiprismaH66.dorado_tres",
        "LeyTresSumandosAntiprismaH66.dorado_cuatro",
        "LeyTresSumandosAntiprismaH66.dorado_cinco",
        "LeyTresSumandosAntiprismaH66.dorado_seis",
        "LeyTresSumandosAntiprismaH66.antiprisma_valores",
        "LeyTresSumandosAntiprismaH66.dos_escaleras",
    ],
    "FormalizacionMonotile/Topologia/ReciprocidadResonanciasH67.lean": [
        "ReciprocidadResonanciasH67.b_impar_eq",
        "ReciprocidadResonanciasH67.dv_a_iff_dv_cuadrado",
        "ReciprocidadResonanciasH67.dv_c_imp_dv_a",
        "ReciprocidadResonanciasH67.dv_c_imp_dv_b",
        "ReciprocidadResonanciasH67.cero_es_periodo",
        "ReciprocidadResonanciasH67.dos_no_divide",
        "ReciprocidadResonanciasH67.parMu_suma",
        "ReciprocidadResonanciasH67.escalera_suma",
        "ReciprocidadResonanciasH67.periodo_reduce",
        "ReciprocidadResonanciasH67.cero_clase",
        "ReciprocidadResonanciasH67.cero_nunca",
        "ReciprocidadResonanciasH67.escalera_suma_multiplo",
        "ReciprocidadResonanciasH67.resonancia_familia",
        "ReciprocidadResonanciasH67.periodo_cinco",
        "ReciprocidadResonanciasH67.cinco_cero",
        "ReciprocidadResonanciasH67.periodo_siete",
        "ReciprocidadResonanciasH67.siete_nunca",
        "ReciprocidadResonanciasH67.periodo_once",
        "ReciprocidadResonanciasH67.once_nunca",
        "ReciprocidadResonanciasH67.periodo_trece",
        "ReciprocidadResonanciasH67.trece_nunca",
        "ReciprocidadResonanciasH67.periodo_diecinueve",
        "ReciprocidadResonanciasH67.diecinueve_cero",
        "ReciprocidadResonanciasH67.periodo_veintitres",
        "ReciprocidadResonanciasH67.veintitres_cero",
        "ReciprocidadResonanciasH67.periodo_veintinueve",
        "ReciprocidadResonanciasH67.veintinueve_cero",
        "ReciprocidadResonanciasH67.periodo_cuarenta_y_tres",
        "ReciprocidadResonanciasH67.cuarenta_y_tres_cero",
        "ReciprocidadResonanciasH67.periodo_cuarenta_y_siete",
        "ReciprocidadResonanciasH67.cuarenta_y_siete_cero",
        "ReciprocidadResonanciasH67.periodo_cincuenta_y_tres",
        "ReciprocidadResonanciasH67.cincuenta_y_tres_cero",
        "ReciprocidadResonanciasH67.periodo_setenta_y_uno",
        "ReciprocidadResonanciasH67.setenta_y_uno_cero",
    ],
    "FormalizacionMonotile/Topologia/Paridad2AdicaH68.lean": [
        "Paridad2AdicaH68.parR",
        "Paridad2AdicaH68.parR_cuadrado",
        "Paridad2AdicaH68.potR_doble",
        "Paridad2AdicaH68.dvd_mul_der",
        "Paridad2AdicaH68.dvd_mul_izq",
        "Paridad2AdicaH68.esPeriodo_suma",
        "Paridad2AdicaH68.esPeriodo_multiplo",
        "Paridad2AdicaH68.esPeriodo_resta",
        "Paridad2AdicaH68.gcd_two_of_odd",
        "Paridad2AdicaH68.coprime_dos_of_impar",
        "Paridad2AdicaH68.impar_dvd_pot_dos",
        "Paridad2AdicaH68.impar_de_divisor",
        "Paridad2AdicaH68.periodo_dvd",
        "Paridad2AdicaH68.periodo_impar_iff",
        "Paridad2AdicaH68.periodo_impar_iff_doble",
        "Paridad2AdicaH68.min_bounded_of_fin",
        "Paridad2AdicaH68.periodo_n_cinco",
        "Paridad2AdicaH68.periodo_cinco",
        "Paridad2AdicaH68.min_cinco",
        "Paridad2AdicaH68.cinco_impar_iff",
        "Paridad2AdicaH68.periodo_n_veintitres",
        "Paridad2AdicaH68.periodo_veintitres",
        "Paridad2AdicaH68.min_veintitres",
        "Paridad2AdicaH68.veintitres_impar_iff",
        "Paridad2AdicaH68.periodo_n_once",
        "Paridad2AdicaH68.periodo_once",
        "Paridad2AdicaH68.no_periodo_once_cinco",
        "Paridad2AdicaH68.min_once",
        "Paridad2AdicaH68.once_par_iff",
        "Paridad2AdicaH68.periodo_n_diecisiete",
        "Paridad2AdicaH68.periodo_diecisiete",
        "Paridad2AdicaH68.no_periodo_diecisiete_nueve",
        "Paridad2AdicaH68.min_diecisiete",
        "Paridad2AdicaH68.diecisiete_par_iff",
        "Paridad2AdicaH68.periodo_n_diecinueve",
        "Paridad2AdicaH68.periodo_diecinueve",
        "Paridad2AdicaH68.min_diecinueve",
        "Paridad2AdicaH68.diecinueve_impar_iff",
        "Paridad2AdicaH68.periodo_n_cuarenta_y_tres",
        "Paridad2AdicaH68.periodo_cuarenta_y_tres",
        "Paridad2AdicaH68.min_cuarenta_y_tres",
        "Paridad2AdicaH68.cuarenta_y_tres_impar_iff",
        "Paridad2AdicaH68.periodo_n_noventa_y_siete",
        "Paridad2AdicaH68.periodo_noventa_y_siete",
        "Paridad2AdicaH68.no_periodo_noventa_y_siete_tres",
        "Paridad2AdicaH68.min_noventa_y_siete",
        "Paridad2AdicaH68.noventa_y_siete_par_iff",
        "Paridad2AdicaH68.periodo_n_setenta_y_tres",
        "Paridad2AdicaH68.periodo_setenta_y_tres",
        "Paridad2AdicaH68.no_periodo_setenta_y_tres_nueve",
        "Paridad2AdicaH68.min_setenta_y_tres",
        "Paridad2AdicaH68.setenta_y_tres_par_iff",
        "Paridad2AdicaH68.periodo_n_siete",
        "Paridad2AdicaH68.periodo_siete",
        "Paridad2AdicaH68.min_siete",
        "Paridad2AdicaH68.siete_par_iff",
    ],
    "FormalizacionMonotile/Topologia/TorreKummerH69.lean": [
        "TorreKummerH69.coprime_mul_dvd_iff",
        "TorreKummerH69.dvd_half_of_odd",
        "TorreKummerH69.pow_succ_not_dvd",
        "TorreKummerH69.cota_aux",
        "TorreKummerH69.cota_chi6_mas",
        "TorreKummerH69.saturacion_chi6_menos",
        "TorreKummerH69.valuacion_dos_saturada",
        "TorreKummerH69.cota_73",
        "TorreKummerH69.cota_97",
        "TorreKummerH69.saturacion_17",
        "TorreKummerH69.saturacion_11",
        "TorreKummerH69.saturacion_7",
    ],
    "FormalizacionMonotile/Topologia/LeyConjuntaH70.lean": [
        "LeyConjuntaH70.soporte",
        "LeyConjuntaH70.bloqueo",
        "LeyConjuntaH70.soporte_potencia",
        "LeyConjuntaH70.periodo_dentro_de_n",
        "LeyConjuntaH70.clase_uno",
        "LeyConjuntaH70.clase_cinco",
        "LeyConjuntaH70.clase_siete",
        "LeyConjuntaH70.clase_once",
        "LeyConjuntaH70.clase_trece",
        "LeyConjuntaH70.clase_diecisiete",
        "LeyConjuntaH70.clase_diecinueve",
        "LeyConjuntaH70.clase_veintitres",
        "LeyConjuntaH70.clases_con_tres",
        "LeyConjuntaH70.clases_con_tres_suma",
        "LeyConjuntaH70.geom",
        "LeyConjuntaH70.truncada_normaliza",
        "LeyConjuntaH70.cola_divisibilidad",
        "LeyConjuntaH70.masa_mitad_dos",
        "LeyConjuntaH70.testigo_clase_uno",
        "LeyConjuntaH70.testigo_clase_cinco",
        "LeyConjuntaH70.testigo_clase_siete",
        "LeyConjuntaH70.testigo_clase_once",
        "LeyConjuntaH70.testigo_clase_trece",
        "LeyConjuntaH70.testigo_clase_diecisiete",
        "LeyConjuntaH70.testigo_clase_diecinueve",
        "LeyConjuntaH70.testigo_clase_veintitres",
        "LeyConjuntaH70.periodo_trece",
        "LeyConjuntaH70.min_trece",
    ],
    "FormalizacionMonotile/Topologia/Antiprisma2AdicoH71.lean": [
        "Antiprisma2AdicoH71.normaNu_mul",
        "Antiprisma2AdicoH71.parNu_form",
        "Antiprisma2AdicoH71.parNu_dorado",
        "Antiprisma2AdicoH71.normaNu_parNu",
        "Antiprisma2AdicoH71.periodoPhi_dvd",
        "Antiprisma2AdicoH71.cota_phi2_mas",
        "Antiprisma2AdicoH71.saturacion_phi2_menos",
        "Antiprisma2AdicoH71.valuacion_dos_phi2",
        "Antiprisma2AdicoH71.periodo_once",
        "Antiprisma2AdicoH71.min_once",
        "Antiprisma2AdicoH71.cota_once",
        "Antiprisma2AdicoH71.periodo_mitad_veintinueve",
        "Antiprisma2AdicoH71.min_veintinueve",
        "Antiprisma2AdicoH71.cota_veintinueve",
        "Antiprisma2AdicoH71.periodo_cuarenta_y_uno",
        "Antiprisma2AdicoH71.min_cuarenta_y_uno",
        "Antiprisma2AdicoH71.cota_cuarenta_y_uno",
        "Antiprisma2AdicoH71.min_siete",
        "Antiprisma2AdicoH71.no_periodo_siete_cuatro",
        "Antiprisma2AdicoH71.saturacion_siete",
        "Antiprisma2AdicoH71.min_trece",
        "Antiprisma2AdicoH71.no_periodo_trece_siete",
        "Antiprisma2AdicoH71.saturacion_trece",
        "Antiprisma2AdicoH71.min_veintitres",
        "Antiprisma2AdicoH71.no_periodo_veintitres_doce",
        "Antiprisma2AdicoH71.saturacion_veintitres",
        "Antiprisma2AdicoH71.periodo_cuarenta_y_siete",
        "Antiprisma2AdicoH71.min_cuarenta_y_siete",
        "Antiprisma2AdicoH71.no_periodo_cuarenta_y_siete_veinticuatro",
        "Antiprisma2AdicoH71.saturacion_cuarenta_y_siete",
        "Antiprisma2AdicoH71.periodo_ciento_siete",
        "Antiprisma2AdicoH71.min_ciento_siete",
        "Antiprisma2AdicoH71.no_periodo_ciento_siete_cincuenta_y_cuatro",
        "Antiprisma2AdicoH71.saturacion_ciento_siete",
    ],
    "FormalizacionMonotile/Topologia/RangoAparicionH72.lean": [
        "RangoAparicionH72.esProyectivo_of_esPeriodo",
        "RangoAparicionH72.proyectivo_iff_fib",
        "RangoAparicionH72.esProyectivo_suma",
        "RangoAparicionH72.esProyectivo_multiplo",
        "RangoAparicionH72.esPeriodo_dos_mul_of_esProyectivo",
        "RangoAparicionH72.dvd_of_dvd_mul_gcd_one",
        "RangoAparicionH72.proyectivo_dvd",
        "RangoAparicionH72.periodo_eq_o_doble",
        "RangoAparicionH72.dos_mul_of_menos",
        "RangoAparicionH72.valuacion_dos_proyectivo_menos",
        "RangoAparicionH72.dos_alpha_siete",
        "RangoAparicionH72.dos_alpha_trece",
        "RangoAparicionH72.dos_alpha_diecisiete",
    ],
    "FormalizacionMonotile/Topologia/ResonanciaCompuestaH73.lean": [
        "ResonanciaCompuestaH73.no_proy_potencia",
        "ResonanciaCompuestaH73.proy_cinco",
        "ResonanciaCompuestaH73.proy_cinco_potencia",
        "ResonanciaCompuestaH73.v5_cinco",
        "ResonanciaCompuestaH73.v5_veinticinco",
        "ResonanciaCompuestaH73.v5_ciento_veinticinco",
        "ResonanciaCompuestaH73.cinco_resuena",
        "ResonanciaCompuestaH73.no_potencia_dos",
        "ResonanciaCompuestaH73.no_potencia_tres",
        "ResonanciaCompuestaH73.no_potencia_siete",
        "ResonanciaCompuestaH73.no_potencia_trece",
        "ResonanciaCompuestaH73.no_potencia_diecisiete",
        "ResonanciaCompuestaH73.cinco_negativos",
    ],
    "FormalizacionMonotile/Topologia/CriterioRangoResonanciaH74.lean": [
        "CriterioRangoResonanciaH74.proyectivo_iff_dvd_rango",
        "CriterioRangoResonanciaH74.fib_iff_dvd_rango",
        "CriterioRangoResonanciaH74.resuena_of_periodo",
        "CriterioRangoResonanciaH74.resuena_iff_exists",
        "CriterioRangoResonanciaH74.min_proy_cinco",
        "CriterioRangoResonanciaH74.dos_iff",
        "CriterioRangoResonanciaH74.tres_iff",
        "CriterioRangoResonanciaH74.cinco_iff",
        "CriterioRangoResonanciaH74.siete_iff",
        "CriterioRangoResonanciaH74.trece_iff",
        "CriterioRangoResonanciaH74.diecisiete_iff",
        "CriterioRangoResonanciaH74.resuena_de_multiplo_siete",
        "CriterioRangoResonanciaH74.resuena_de_multiplo_trece",
        "CriterioRangoResonanciaH74.resuena_de_multiplo_diecisiete",
        "CriterioRangoResonanciaH74.resuena_de_multiplo_cinco",
        "CriterioRangoResonanciaH74.resuena_de_seis",
        "CriterioRangoResonanciaH74.resuena_veinticinco",
        "CriterioRangoResonanciaH74.resuena_veintiocho",
        "CriterioRangoResonanciaH74.resuena_noventa_y_uno",
        "CriterioRangoResonanciaH74.resuena_ciento_cincuenta_y_tres",
        "CriterioRangoResonanciaH74.resuena_seis",
        "CriterioRangoResonanciaH74.no_resuena_cuatro",
        "CriterioRangoResonanciaH74.no_resuena_ocho",
        "CriterioRangoResonanciaH74.no_resuena_nueve",
        "CriterioRangoResonanciaH74.censo_cien",
    ],
    "FormalizacionMonotile/Topologia/DefectoIndependenciaH75.lean": [
        "DefectoIndependenciaH75.defecto_par",
        "DefectoIndependenciaH75.independencia_iff_coprime",
        "DefectoIndependenciaH75.base_sin_defecto",
        "DefectoIndependenciaH75.defecto_dos_tres",
        "DefectoIndependenciaH75.no_independencia_dos_tres",
        "DefectoIndependenciaH75.interseccion_multiplos",
        "DefectoIndependenciaH75.treinta_iff",
        "DefectoIndependenciaH75.colision_dos_tres",
        "DefectoIndependenciaH75.colision_cinco_once",
        "DefectoIndependenciaH75.colision_siete_trece",
        "DefectoIndependenciaH75.colision_dos_diecisiete",
        "DefectoIndependenciaH75.colision_dos_siete",
        "DefectoIndependenciaH75.resuena_base30",
        "DefectoIndependenciaH75.censo_cien_base30",
        "DefectoIndependenciaH75.censo_cien_residual",
        "DefectoIndependenciaH75.residual_cien",
        "DefectoIndependenciaH75.censo_cien_descompone",
    ],
    "FormalizacionMonotile/Topologia/AnatomiaColisionesH76.lean": [
        "AnatomiaColisionesH76.periodo_dvd_iff",
        "AnatomiaColisionesH76.periodo_dvd_mul",
        "AnatomiaColisionesH76.periodo_pos",
        "AnatomiaColisionesH76.factor_periodo",
        "AnatomiaColisionesH76.colision_cruzada",
        "AnatomiaColisionesH76.colision_directa",
        "AnatomiaColisionesH76.primo_uno_lt",
        "AnatomiaColisionesH76.primo_dvd_mul",
        "AnatomiaColisionesH76.primo_dvd_self",
        "AnatomiaColisionesH76.clasificacion_arista",
        "AnatomiaColisionesH76.periodo_dos",
        "AnatomiaColisionesH76.periodo_tres",
        "AnatomiaColisionesH76.periodo_cinco",
        "AnatomiaColisionesH76.periodo_siete",
        "AnatomiaColisionesH76.periodo_once",
        "AnatomiaColisionesH76.periodo_trece",
        "AnatomiaColisionesH76.periodo_diecisiete",
        "AnatomiaColisionesH76.periodo_diecinueve",
        "AnatomiaColisionesH76.arista_siete_trece",
        "AnatomiaColisionesH76.arista_cruzada_dos_diecisiete",
        "AnatomiaColisionesH76.mutua_dos_tres",
        "AnatomiaColisionesH76.sin_arista_cinco_siete",
        "AnatomiaColisionesH76.aristas_ocho",
        "AnatomiaColisionesH76.cinco_una_arista",
    ],
    "FormalizacionMonotile/Topologia/DescensoNervioH77.lean": [
        "DescensoNervioH77.clase_cierre",
        "DescensoNervioH77.clase_interseccion",
        "DescensoNervioH77.conectores_cerrados",
        "DescensoNervioH77.clase_lcm_es_interseccion",
        "DescensoNervioH77.arista_de_factor_comun",
        "DescensoNervioH77.periodo_self",
        "DescensoNervioH77.arista_de_divisor",
        "DescensoNervioH77.divisor_menor",
        "DescensoNervioH77.colisiona_simm",
        "DescensoNervioH77.conecta_de_arista",
        "DescensoNervioH77.conecta_por_descenso",
        "DescensoNervioH77.conecta_de_rangos",
        "DescensoNervioH77.conexidad_de_alfa_menor",
        "DescensoNervioH77.cadena_cinco_treinta_y_uno",
        "DescensoNervioH77.cadena_treinta_y_uno_tres",
        "DescensoNervioH77.cadena_dos_tres",
        "DescensoNervioH77.cadena_once_cinco",
        "DescensoNervioH77.cadena_cinco_tres",
        "DescensoNervioH77.cadena_cinco_dos",
        "DescensoNervioH77.cadena_once_dos",
        "DescensoNervioH77.descenso_diecisiete_tres",
        "DescensoNervioH77.tres_menor_diecisiete",
    ],
    "FormalizacionMonotile/Hat/P2_Sustitucion.lean": [
        "HatP2.perron_eigen",
        "HatP2.perron_w_pos",
        "HatP2.perron_lower",
        "HatP2.perron_upper",
        "HatP2.hats_growth_10",
    ],
    "FormalizacionMonotile/Hat/P2_Potencias.lean": [
        "HatP2P.hatsF_cota_k3",
    ],
    "FormalizacionMonotile/Hat/P2_Asintotico_K.lean": [
        "HatP2K.totalHats_all_k",
    ],
    "FormalizacionMonotile/Hat/P3_Interfaz.lean": [
        "HatP3.certificado",
        "HatP3.poda_arista",
    ],
}

DECL = re.compile(r"^(theorem|def|structure|inductive|abbrev)\s+([A-Za-z_][\w'.!?]*)")
NS_OPEN = re.compile(r"^namespace\s+(\S+)\s*$")
NS_CLOSE = re.compile(r"^end(?:\s+(\S+))?\s*$")
CABEZA = re.compile(r"^'([^']+)' (depends on axioms:|does not depend on any axioms)")


def sha256(ruta):
    h = hashlib.sha256()
    with open(ruta, "rb") as fh:
        for b in iter(lambda: fh.read(65536), b""):
            h.update(b)
    return h.hexdigest()


def fuentes():
    out = []
    for dp, _, fs in os.walk(os.path.join(ROOT, "FormalizacionMonotile")):
        out += [os.path.join(dp, f) for f in fs if f.endswith(".lean")]
    out.append(os.path.join(ROOT, "FormalizacionMonotile.lean"))
    return sorted(out)


def colapsar(nombres):
    """Colapsa familias numericas consecutivas (`par_0_1`, `par_0_2`, ...).

    P1_Podado declara 3 127 literales; listarlos uno a uno convierte el indice
    en otra copia del arbol. Un rango con su cardinalidad conserva la forma y
    deja el archivo en unos pocos KB.
    """
    salida, i = [], 0
    while i < len(nombres):
        m = re.match(r"^(.*?)(\d+)$", nombres[i])
        if not m:
            salida.append(nombres[i])
            i += 1
            continue
        prefijo, n0 = m.group(1), int(m.group(2))
        j = i + 1
        while j < len(nombres):
            m2 = re.match(r"^(.*?)(\d+)$", nombres[j])
            if not m2 or m2.group(1) != prefijo or int(m2.group(2)) != n0 + (j - i):
                break
            j += 1
        if j - i >= 3:
            salida.append(f"{prefijo}{n0}..{prefijo}{n0 + (j - i) - 1} ({j - i})")
        else:
            salida.extend(nombres[i:j])
        i = j
    return salida


def declaraciones(texto):
    """Declaraciones publicas, agrupadas por tipo y con familias colapsadas."""
    stack, por_tipo = [], {"structure": [], "def": [], "theorem": [], "inductive": [], "abbrev": []}
    for linea in texto.splitlines():
        s = linea.strip()
        m = NS_OPEN.match(s)
        if m:
            stack.append(m.group(1))
            continue
        m = NS_CLOSE.match(s)
        if m:
            if stack:
                stack.pop()
            continue
        m = DECL.match(s)
        if m:
            nombre = ".".join(stack + [m.group(2)]) if stack else m.group(2)
            por_tipo[m.group(1)].append(nombre)
    return {k: colapsar(v) for k, v in por_tipo.items() if v}


def modulo_de(ruta):
    rel = os.path.relpath(ruta, ROOT)[:-5]
    return rel.replace(os.sep, ".")


def unidades():
    salida = {}
    for ruta in fuentes():
        rel = os.path.relpath(ruta, ROOT)
        with open(ruta) as fh:
            texto = fh.read()
        lineas = texto.count("\n") + (0 if texto.endswith("\n") else 1)
        imports = re.findall(r"^import\s+(\S+)\s*$", texto, re.M)
        salida[rel] = {
            "bytes": os.path.getsize(ruta),
            "lineas": lineas,
            "sha256_16": sha256(ruta)[:16],
            "dependencias": imports,
            "declaraciones": declaraciones(texto),
        }
    return salida


def partir_axiomas(texto):
    """Una entrada por `#print axioms`, aunque Lean la envuelva en varias lineas."""
    entradas, actual = [], None
    for linea in texto.splitlines():
        s = linea.strip()
        if not s:
            continue
        if CABEZA.match(s):
            if actual is not None:
                entradas.append(" ".join(actual))
            actual = [s]
        elif actual is not None:
            actual.append(s)
    if actual is not None:
        entradas.append(" ".join(actual))
    return entradas


def axiomas():
    """Pide los axiomas a Lean: el indice no inventa fronteras de confianza."""
    consultas = [(f, t) for f, ts in AXIOMAS.items() for t in ts]
    if not consultas:
        return {}
    os.makedirs(PROBE_DIR, exist_ok=True)
    probe = os.path.join(PROBE_DIR, "probe.lean")
    with open(probe, "w") as fh:
        fh.write("import FormalizacionMonotile\n")
        for _, t in consultas:
            fh.write(f"#print axioms {t}\n")
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")
    r = subprocess.run(["lake", "env", "lean", os.path.relpath(probe, ROOT)],
                       cwd=ROOT, env=env, capture_output=True, text=True)
    if r.returncode != 0:
        sys.stderr.write(r.stdout + r.stderr)
        raise SystemExit("indice: el probe de axiomas no compilo")
    try:
        lineas = partir_axiomas(r.stdout)
    finally:
        try:
            os.remove(probe)
            os.rmdir(PROBE_DIR)
        except OSError:
            pass
    if len(lineas) != len(consultas):
        raise SystemExit(f"indice: esperaba {len(consultas)} salidas de axiomas, "
                         f"Lean imprimio {len(lineas)}")
    salida, i = {}, 0
    for archivo, nombre in consultas:
        linea = lineas[i]
        i += 1
        if f"'{nombre}'" not in linea:
            raise SystemExit(f"indice: desalineado en {nombre}: {linea}")
        salida.setdefault(archivo, []).append(linea)
    return salida


def construir():
    mods = unidades()
    axs = axiomas()
    for archivo, lineas in axs.items():
        if archivo in mods:
            mods[archivo]["axiomas"] = lineas
    for archivo in mods:
        mods[archivo].setdefault("axiomas", [])
    return {
        "leyenda": ("Indice determinista del arbol Lean. Antes de abrir un .lean, "
                    "leer este archivo y EVIDENCIA_ESTADO.json. Regenerar con "
                    "python3 scripts/indice_progresivo.py --emitir; comprobar con --verificar."),
        "modulos": mods,
    }


PERMITIDOS = ("propext", "Quot.sound", "Classical.choice")


def _canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False).encode("utf-8")


def _hash_hoja(hoja):
    return hashlib.sha256(_canon(hoja)).hexdigest()


def _raiz_merkle(hashes):
    """Raiz de un arbol binario: pares con `sha256(izq||der)`; impar se promueve."""
    nivel = list(hashes)
    if not nivel:
        return hashlib.sha256(b"").hexdigest()
    while len(nivel) > 1:
        siguiente = []
        for i in range(0, len(nivel), 2):
            if i + 1 < len(nivel):
                siguiente.append(
                    hashlib.sha256(bytes.fromhex(nivel[i]) + bytes.fromhex(nivel[i + 1])).hexdigest())
            else:
                siguiente.append(nivel[i])
        nivel = siguiente
    return nivel[0]


def _axiomas_de(linea):
    """Conjunto de axiomas de una salida de `#print axioms`; vacio si es pura."""
    m = re.search(r"\[(.*?)\]", linea)
    if m:
        return [a.strip() for a in m.group(1).split(",") if a.strip()]
    return []


def _commit_head():
    """Commit que el recibo ancla; el sha256 de cada fuente cubre el arbol sucio."""
    r = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT,
                       capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit("recibo: no se pudo leer HEAD con git rev-parse")
    return r.stdout.strip()


def recibo_merkle():
    """Recibo deterministico: hash por modulo, axiomas pedidos a Lean y raiz Merkle.

    No escribe nada por si mismo: el llamador decide si va a stdout o a un archivo.
    Las hojas se ordenan por ruta, de modo que dos ejecuciones sobre el mismo arbol
    producen el mismo JSON y la misma raiz. El campo `algoritmo` deja escrito como
    recalcular la raiz sin Lean: basta sha256 sobre JSON canonico por hoja y sobre
    la concatenacion de bytes de los dos hijos.
    """
    axs = axiomas()
    mapa, verificados, sucios = [], [], []
    for ruta in fuentes():
        rel = os.path.relpath(ruta, ROOT)
        lineas = axs.get(rel, [])
        hoja = {
            "ruta": rel,
            "sha256": sha256(ruta),
            "teoremas_y_axiomas": lineas,
        }
        mapa.append(hoja)
        for linea in lineas:
            nombre = linea.split("'")[1] if "'" in linea else "?"
            conjunto = _axiomas_de(linea)
            limpio = set(conjunto) <= set(PERMITIDOS)
            verificados.append({"teorema": nombre, "axiomas": conjunto, "limpio": limpio})
            if not limpio:
                sucios.append(nombre)
    hashes = [_hash_hoja(h) for h in mapa]
    return {
        "esquema": "recibo-merkle-v2",
        "arbol": os.path.basename(ROOT),
        "commit": _commit_head(),
        "conteo_modulos": len(mapa),
        "mapa": mapa,
        "algoritmo": {
            "hoja": "sha256(utf8(json_canonico({ruta,sha256,teoremas_y_axiomas})))",
            "nodo": "sha256(bytes_del_hex_izquierdo || bytes_del_hex_derecho)",
            "desbalance": "si un nivel tiene cardinalidad impar, el ultimo nodo sube sin cambios",
            "orden": "hojas ordenadas por ruta; sin timestamps",
        },
        "hojas_merkle": hashes,
        "axiomas_verificados": verificados,
        "axiomas_fuera_de_permitidos": sorted(sucios),
        "permitidos": list(PERMITIDOS),
        "raiz_merkle": _raiz_merkle(hashes),
    }


def diferencias(viejo, nuevo):
    out = []
    vm, nm = viejo.get("modulos", {}), nuevo.get("modulos", {})
    for k in sorted(set(vm) | set(nm)):
        if k not in vm:
            out.append(f"+ {k}")
            continue
        if k not in nm:
            out.append(f"- {k}")
            continue
        for campo in ("bytes", "lineas", "sha256_16", "dependencias", "declaraciones", "axiomas"):
            if vm[k].get(campo) != nm[k].get(campo):
                out.append(f"~ {k}: {campo}")
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--emitir", action="store_true")
    ap.add_argument("--verificar", action="store_true")
    ap.add_argument("--recibo-merkle", action="store_true",
                    help="emite un recibo Merkle determinista (stdout por defecto)")
    ap.add_argument("--recibo-salida", metavar="RUTA", default=None,
                    help="con --recibo-merkle, escribe el recibo en RUTA en vez de stdout")
    a = ap.parse_args()
    if a.recibo_merkle:
        recibo = recibo_merkle()
        texto = json.dumps(recibo, indent=1, sort_keys=True, ensure_ascii=False) + "\n"
        if a.recibo_salida:
            with open(a.recibo_salida, "w", encoding="utf-8") as fh:
                fh.write(texto)
            print(f"recibo: {a.recibo_salida} "
                  f"({recibo['conteo_modulos']} hojas, raiz {recibo['raiz_merkle']})")
        else:
            sys.stdout.write(texto)
        return 0
    if not (a.emitir or a.verificar):
        ap.error("usa --emitir, --verificar o --recibo-merkle")
    nuevo = construir()
    if a.emitir:
        with open(DESTINO, "w") as fh:
            json.dump(nuevo, fh, separators=(",", ":"), ensure_ascii=False, sort_keys=True)
            fh.write("\n")
        print(f"indice: {len(nuevo['modulos'])} modulos, "
              f"{sum(len(m['axiomas']) for m in nuevo['modulos'].values())} teoremas con axiomas")
        return 0
    if not os.path.exists(DESTINO):
        print("indice: falta INDICE_PROGRESIVO.json")
        return 1
    with open(DESTINO) as fh:
        viejo = json.load(fh)
    ds = diferencias(viejo, nuevo)
    if ds:
        print("indice: MUTADO")
        for d in ds:
            print("  " + d)
        return 1
    print(f"indice: INTACTO ({len(nuevo['modulos'])} modulos)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
