#!/usr/bin/env python3
"""H12_2 — busqueda exacta del hueco de la ficha 57 del parche del Hat.

  python3 -B scripts/resolver_hueco_t57.py            # escribe la evidencia
  python3 -B scripts/resolver_hueco_t57.py --verificar # reproduce y compara

El parche de 77 fichas (`LAYOUT_PARCHE_Z12.json`) tiene un unico par con los
interiores solapados: (55, 57). H11 lo refuto con un testigo racional exacto y
publico el sub-parche limpio de 76 fichas (`LAYOUT_LIMPIO_Z12.json`).

Aqui se busca, sin `float` y sin red, si la ficha 57 se puede **reinsertar**:

  * 12 giros `zeta^k` de la ficha original;
  * traslaciones enteras `(da, db, dc, dd)` en `[-6, 6]^4` (13^4 = 28 561);
  * 342 732 candidatos en total.

Un candidato pasa si (1) su caja toca la caja de la ficha retirada, (2) solapa
con area positiva el footprint retirado (filtro decidido en H12: rellenar el
hueco, no meter una ficha suelta en cualquier sitio), y (3) las cuatro clausulas
exactas de H10 dan `SIN_SOLAPE` contra las 76 fichas restantes.

Criterio de cierre (decidido en H12 y medido, no preregistrado): una ficha del
parche comparte aristas completas con sus vecinas. En el parche original cada
una de las 76 fichas comparte al menos 6 aristas completas (mediana 12). Una
reinsercion solo cuenta como tal si alcanza ese minimo. Si ninguna lo alcanza,
el veredicto es `SIN_REINSERCION`: el hueco no es un hueco, la ficha 57 sobra.

Salidas:

* `EVIDENCIA_H12_HUECO_T57.json` — barrido, poda, 89 libres, contacto medido,
  veredicto y sha256 canonico;
* `LAYOUT_H12_77_Z12.json` y `RECIBO_H12_77_Z12.json` — el layout de 77 fichas
  con la colocacion canonica (la primera en orden lexicografico). Es un layout
  `SIN_COLISION` valido, pero la evidencia lo etiqueta como ficha libre: no es
  una reparacion del parche. La reparacion geometrica es el recibo de 76.
"""
import argparse
import hashlib
import json
import os
import sys
from fractions import Fraction
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import verificar_geometria_b2b as V
import kernel_separacion_exacta as K

LAYOUT = os.path.join(ROOT, "LAYOUT_PARCHE_Z12.json")
EVIDENCIA = os.path.join(ROOT, "EVIDENCIA_H12_HUECO_T57.json")
LAYOUT77 = os.path.join(ROOT, "LAYOUT_H12_77_Z12.json")
RECIBO77 = os.path.join(ROOT, "RECIBO_H12_77_Z12.json")
RECIBO_LIMPIO = os.path.join(ROOT, "RECIBO_LIMPIO_Z12.json")

ESQUEMA = "h12-hueco-t57-v1"
RETIRADA = 57
RANGO = 6
GIROS = 12


# ---------------------------------------------------------------------------
# Contacto de aristas: longitud exacta compartida con las 76 fichas.
# ---------------------------------------------------------------------------


def _psub(x, y):
    return (V._sub(x[0], y[0]), V._sub(x[1], y[1]))


def _q3div(x, y):
    s, t = y[0], y[1]
    den = s * s - 3 * t * t
    if den == 0:
        raise ZeroDivisionError("division por cero en Q(sqrt 3)")
    return ((x[0] * s - 3 * x[1] * t) / den, (x[1] * s - x[0] * t) / den)


def _param(p, a, b):
    u = _psub(p, a)
    v = _psub(b, a)
    return _q3div(V._dot(u, v), V._dot(v, v))


def _caja_arista(e):
    (x0, y0), (x1, y1) = e[0], e[1]
    lo_x, hi_x = (x0, x1) if V._le(x0, x1) else (x1, x0)
    lo_y, hi_y = (y0, y1) if V._le(y0, y1) else (y1, y0)
    return (lo_x, hi_x, lo_y, hi_y)


def _cajas_arista_disjuntas(A, B):
    return (V._lt(A[1], B[0]) or V._lt(B[1], A[0])
            or V._lt(A[3], B[2]) or V._lt(B[3], A[2]))


def _tramo_cubierto(edge, caja_edge, aristas):
    """Longitud de `edge` cubierta por `aristas` colineales, en Q(sqrt 3)."""
    a, b = edge
    intervalos = []
    for f in aristas:
        if _cajas_arista_disjuntas(caja_edge, _caja_arista(f)):
            continue
        c, d = f
        if (V._sign(V._cross(b, a, c)) != 0
                or V._sign(V._cross(b, a, d)) != 0):
            continue
        t1 = _param(c, a, b)
        t2 = _param(d, a, b)
        lo, hi = (t1, t2) if V._sign(V._sub(t2, t1)) >= 0 else (t2, t1)
        lo = (max(lo[0], Fraction(0)), lo[1])
        hi = (min(hi[0], Fraction(1)), hi[1])
        if V._sign(V._sub(hi, lo)) > 0:
            intervalos.append((lo, hi))
    intervalos.sort(key=lambda z: (z[0][0], z[0][1]))
    total = (Fraction(0), Fraction(0))
    actual = None
    for lo, hi in intervalos:
        if actual is None:
            actual = [lo, hi]
        elif V._sign(V._sub(lo, actual[1])) <= 0:
            if V._sign(V._sub(hi, actual[1])) > 0:
                actual[1] = hi
        else:
            total = V._add(total, V._sub(actual[1], actual[0]))
            actual = [lo, hi]
    if actual is not None:
        total = V._add(total, V._sub(actual[1], actual[0]))
    return total


def _contacto(poly, aristas_base):
    """(aristas completas, longitud compartida) de `poly` con las aristas dadas."""
    completas = 0
    total = (Fraction(0), Fraction(0))
    for e in V._aristas(poly):
        caja = _caja_arista(e)
        cubierto = _tramo_cubierto(e, caja, aristas_base)
        if V._sign(V._sub((Fraction(1), Fraction(0)), cubierto)) <= 0:
            completas += 1
        total = V._add(total, cubierto)
    return completas, total


def _par_exacto(x):
    return [str(Fraction(x[0])), str(Fraction(x[1]))]


# ---------------------------------------------------------------------------
# Busqueda.
# ---------------------------------------------------------------------------


def _prep(poly):
    q = V._ccw(poly)
    return q, V._caja(q), V._aristas(q)


def _rotaciones(tile):
    p = [tuple(v) for v in tile]
    out = []
    for _ in range(GIROS):
        out.append(p)
        p = [K.rot30(v) for v in p]
    return out


def medir_contactos(P, escala, soluciones):
    """Contacto exacto de las 76 fichas originales y de cada solucion."""
    base76 = [p for i, p in enumerate(P) if i != RETIRADA]
    polys76 = [V._ccw(x) for x in V._decodificar(base76, escala)]
    aristas76 = [V._aristas(p) for p in polys76]
    planas = [e for lista in aristas76 for e in lista]

    referencia = []
    for i, p in enumerate(polys76):
        otras = [e for j, lista in enumerate(aristas76) if j != i for e in lista]
        completas, _ = _contacto(p, otras)
        referencia.append(completas)

    medidos = []
    for s in soluciones:
        polysol = V._ccw(V._decodificar([s["poligono"]], escala)[0])
        completas, longitud = _contacto(polysol, planas)
        medidos.append({
            "giro": s["giro"],
            "traslacion": s["traslacion"],
            "aristas_completas": completas,
            "longitud_compartida": _par_exacto(longitud),
        })
    return referencia, medidos


def construir(P, canonica):
    Q = [[list(v) for v in poly] for poly in P]
    Q[RETIRADA] = [list(v) for v in canonica["poligono"]]
    return Q


def calcular():
    d = json.load(open(LAYOUT, encoding="utf-8"))
    P, escala = d["poligonos"], d["escala"]
    crudo = P[RETIRADA]
    base76 = [p for i, p in enumerate(P) if i != RETIRADA]
    preps = [_prep(x) for x in V._decodificar(base76, escala)]
    hueco, caja_hueco, aristas_hueco = _prep(
        V._decodificar([crudo], escala)[0])

    trans = list(product(range(-RANGO, RANGO + 1), repeat=4))
    rotaciones = _rotaciones(crudo)
    cerca = positivo = 0
    soluciones = []
    for k in range(GIROS):
        for t in trans:
            cand = [K.add(v, t) for v in rotaciones[k]]
            q, caja, aristas = _prep(V._decodificar([cand], escala)[0])
            if V._cajas_disjuntas(caja, caja_hueco):
                continue
            cerca += 1
            if V._clasificar(q, hueco, aristas, aristas_hueco,
                             caja, caja_hueco)[0] != "COLISION_INTERIOR":
                continue
            positivo += 1
            libre = True
            for (q2, caja2, aristas2) in preps:
                if V._cajas_disjuntas(caja, caja2):
                    continue
                if V._clasificar(q, q2, aristas, aristas2,
                                 caja, caja2)[0] != "SIN_SOLAPE":
                    libre = False
                    break
            if libre:
                soluciones.append({"giro": k, "traslacion": list(t),
                                   "poligono": [list(v) for v in cand]})

    referencia, medidos = medir_contactos(P, escala, soluciones)
    referencia.sort()
    minimo = referencia[0]
    mediana = referencia[len(referencia) // 2]

    if not soluciones:
        veredicto = "SIN_SOLUCION"
        canonica = None
    else:
        canonica = min(soluciones, key=lambda s: (s["giro"], tuple(s["traslacion"])))
        mejor = max(m["aristas_completas"] for m in medidos)
        veredicto = ("REINSERCION_CON_CONTACTO" if mejor >= minimo
                     else "SIN_REINSERCION")

    recibo = None
    if canonica is not None:
        Q = construir(P, canonica)
        recibo = V.sellar(V.calcular(Q, escala, "h12-ficha-libre-t57"))
        if recibo["veredicto"] != "SIN_COLISION":
            raise SystemExit("RC 1: el layout canonico de H12 no es SIN_COLISION")

    evidencia = {
        "aritmetica": ("int exacto en Z[zeta12] y Fraction en Q(sqrt3); "
                       "sin float; sin red"),
        "busqueda": {
            "giros": GIROS,
            "rango_traslaciones": [-RANGO, RANGO],
            "traslaciones_por_giro": len(trans),
            "candidatos": GIROS * len(trans),
            "orden": "giro k ascendente; traslacion lexicografica (da,db,dc,dd)",
        },
        "canonica": None if canonica is None else {
            "giro": canonica["giro"],
            "traslacion": canonica["traslacion"],
            "regla": "minimo lexicografico (giro, da, db, dc, dd)",
        },
        "caso": "parche-hat-ficha-57",
        "contacto_parche": {
            "aristas_completas_minimo": minimo,
            "aristas_completas_mediana": mediana,
            "aristas_completas_maximo": referencia[-1],
            "criterio": ("una reinsercion cierra el parche solo si comparte al "
                         "menos el minimo de aristas completas que comparte una "
                         "ficha del parche original"),
            "soluciones": medidos,
            "soluciones_maximo": max(
                (m["aristas_completas"] for m in medidos), default=None),
        },
        "esquema": ESQUEMA,
        "layout_base": {
            "ficha_retirada": RETIRADA,
            "n": len(P),
            "ruta": os.path.basename(LAYOUT),
            "sha256_fichero": hashlib.sha256(
                open(LAYOUT, "rb").read()).hexdigest(),
            "nota": "digesto de los bytes del layout, no de su contenido canonico",
        },
        "parche_limpio_76": {
            "ruta": os.path.basename(RECIBO_LIMPIO),
            "sha256_recibo": json.load(
                open(RECIBO_LIMPIO, encoding="utf-8"))["sha256"],
            "nota": "sha256 interno del recibo (contenido canonico sin el campo)",
        },
        "poda": {
            "con_caja_sobre_el_hueco": cerca,
            "con_solape_positivo_del_hueco": positivo,
        },
        "recibo_77": None if recibo is None else {
            "ruta": os.path.basename(RECIBO77),
            "sha256": recibo["sha256"],
            "veredicto": recibo["veredicto"],
            "nota": ("layout valido de 77 fichas; la ficha 57 es libre (sin "
                     "contacto con el parche), no una reparacion"),
        },
        "soluciones": len(soluciones),
        "veredicto": veredicto,
    }
    evidencia["sha256"] = hashlib.sha256(
        V.canonico(evidencia).encode("utf-8")).hexdigest()
    return evidencia, recibo


# ---------------------------------------------------------------------------
# E/S y CLI.
# ---------------------------------------------------------------------------


def _texto_evidencia(d):
    return V.canonico(d) + "\n"


def _texto_recibo(d):
    return V.canonico(d) + "\n"


def escribir():
    evidencia, recibo = calcular()
    with open(EVIDENCIA, "w", encoding="utf-8") as fh:
        fh.write(_texto_evidencia(evidencia))
    if recibo is not None:
        with open(RECIBO77, "w", encoding="utf-8") as fh:
            fh.write(_texto_recibo(recibo))
        Q = recibo["poligonos"]
        with open(LAYOUT77, "w", encoding="utf-8") as fh:
            fh.write(V.canonico({
                "caso": recibo["caso"],
                "escala": recibo["escala"],
                "esquema": recibo["esquema"],
                "n": recibo["n"],
                "poligonos": Q,
                "vertices": recibo["vertices"],
            }) + "\n")
    return evidencia, recibo


def verificar():
    evidencia, recibo = calcular()
    if not os.path.exists(EVIDENCIA):
        print(f"RC 1: falta {os.path.basename(EVIDENCIA)}")
        return 1
    if open(EVIDENCIA, encoding="utf-8").read() != _texto_evidencia(evidencia):
        print("RC 1: la evidencia en disco no es la que produce el buscador")
        return 1
    if recibo is not None:
        if not os.path.exists(RECIBO77):
            print(f"RC 1: falta {os.path.basename(RECIBO77)}")
            return 1
        if open(RECIBO77, encoding="utf-8").read() != _texto_recibo(recibo):
            print("RC 1: el recibo en disco no es el que produce el buscador")
            return 1
        if V.verificar(RECIBO77) != 0:
            print("RC 1: el recibo de 77 fichas no verifica")
            return 1
    return 0


def resumen(d):
    print(f"{'candidatos':26s}: {d['busqueda']['candidatos']}")
    print(f"{'con caja sobre el hueco':26s}: {d['poda']['con_caja_sobre_el_hueco']}")
    print(f"{'con solape positivo':26s}: {d['poda']['con_solape_positivo_del_hueco']}")
    print(f"{'soluciones sin colision':26s}: {d['soluciones']}")
    print(f"{'contacto minimo parche':26s}: {d['contacto_parche']['aristas_completas_minimo']}")
    print(f"{'contacto maximo solucion':26s}: {d['contacto_parche']['soluciones_maximo']}")
    print(f"{'veredicto':26s}: {d['veredicto']}")
    if d["canonica"] is not None:
        print(f"{'canonica':26s}: giro {d['canonica']['giro']} "
              f"traslacion {d['canonica']['traslacion']}")
        print(f"{'recibo 77 sha256':26s}: {d['recibo_77']['sha256']}")
    print(f"{'sha256 evidencia':26s}: {d['sha256']}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--verificar", action="store_true")
    a = ap.parse_args()
    if a.verificar:
        rc = verificar()
        if rc == 0:
            print("RC 0")
        return rc
    evidencia, recibo = escribir()
    resumen(evidencia)
    print(f"escrito: {os.path.basename(EVIDENCIA)}"
          + ("" if recibo is None else
             f", {os.path.basename(RECIBO77)}, {os.path.basename(LAYOUT77)}"))
    print("RC 0")
    return 0


if __name__ == "__main__":
    sys.exit(main())
