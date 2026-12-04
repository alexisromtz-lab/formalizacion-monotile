#!/usr/bin/env python3
"""H14_1 — encaje de arista de la ficha 57 en la frontera expuesta de las 76.

  python3 -B scripts/buscar_encaje_arista_t57.py            # escribe la evidencia
  python3 -B scripts/buscar_encaje_arista_t57.py --verificar # recomputa y compara
  python3 -B scripts/buscar_encaje_arista_t57.py --json      # imprime el JSON canonico

Pregunta exacta
---------------
El certificado H13 (`LAYOUT_H12_77_Z12.json`) coloca la ficha 57 en la posicion
que encontro H12: sin colision, pero **sin compartir ninguna arista completa**
con las otras 76 fichas (H12 la llamo «ficha libre»). H12 solo exploro 12 giros y
traslaciones en `[-6, 6]^4`, y midio el contacto con una definicion estricta.

Aqui se elimina la ventana y se anade la reflexion: se buscan las 24
orientaciones del grupo diedrico (12 giros `zeta^k` por 12 reflexiones), y las
traslaciones que alinean **una arista completa** de la ficha 57 con una arista
**frontera expuesta** de las 76. Un candidato es un encaje si:

  1. comparte una arista completa con una arista frontera expuesta de las 76;
  2. solapa con area positiva el hueco que dejo la ficha 57 original
     (`LAYOUT_PARCHE_Z12.json`, indice 57);
  3. el oraculo de cuatro clausulas de `verificar_geometria_b2b.py`
     (`SIN_SOLAPE`: sin cruce propio, sin borde colineal del mismo lado, sin
     vertice ni punto interior contenido) lo acepta contra las 76 fichas.

Definicion de arista frontera expuesta: arista de una ficha que **ninguna otra
ficha cubre** con un tramo colineal de longitud positiva. No basta con que no
coincida exactamente: una arista tapada a medias tampoco es frontera.

El veredicto es `ENCAJE_EDGE_ENCONTRADO` si existe al menos un encaje, y
`IMPOSIBLE_EDGE_EN_FRONTERA_76` si no. La evidencia guarda el mejor (mas aristas
compartidas) y todos los demas, ordenados, con la traslacion en `Z[zeta12]`
(entera) y en la sombra `Q(sqrt3)^2`.

Frontera declarada
------------------
Que exista un encaje **no cambia** el certificado H13: `P1_Reparado` sigue
describiendo la posicion de H12, que flota. Adoptar la posicion de encaje exige
regenerar el certificado Lean y sale de H14. Lo que H14 cierra es la pregunta:
H12 no lo encontro en su ventana; H14 demuestra que existe fuera de ella (o que
no existe en absoluto, si el veredicto fuese IMPOSIBLE).

Sin `float`, sin red, sin reloj: todos los enteros y `Fraction`; dos corridas
producen bytes identicos.
"""
import argparse
import hashlib
import json
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import kernel_separacion_exacta as K
import verificar_geometria_b2b as V

BASE = os.path.join(ROOT, "LAYOUT_H12_77_Z12.json")
PARCHE = os.path.join(ROOT, "LAYOUT_PARCHE_Z12.json")
EVIDENCIA = os.path.join(ROOT, "EVIDENCIA_H14_EDGE_T57.json")
LAYOUT = os.path.join(ROOT, "LAYOUT_H14_77_Z12.json")

RETIRADA = 57
ESQUEMA = "h14-edge-t57-v1"
CASO = "parche-hat-ficha-57-encaje-arista"
ZERO = (0, 0)


# ---------------------------------------------------------------------------
# Aritmetica exacta en Q(sqrt3): (u, v) representa u + v*sqrt3.
# ---------------------------------------------------------------------------


def qsub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def qadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def qmul(a, b):
    return (a[0] * b[0] + 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qsign(a):
    return V._sign(a)


def qlt(a, b):
    return V._lt(a, b)


def qdot(p, q):
    return qadd(qmul(p[0], q[0]), qmul(p[1], q[1]))


def qmin(a, b):
    return a if qlt(a, b) else b


def qmax(a, b):
    return a if qlt(b, a) else b


# ---------------------------------------------------------------------------
# Orientaciones del grupo diedrico sobre Z[zeta12].
# ---------------------------------------------------------------------------


def _rot30(p):
    return K.rot30(p)


def _pows():
    p = [(1, 0, 0, 0)]
    for _ in range(11):
        p.append(_rot30(p[-1]))
    return p


POWS = _pows()


def _rotk(p, k):
    for _ in range(k):
        p = _rot30(p)
    return p


def _conj(p):
    return K.add(K.add(K.add((p[0], 0, 0, 0),
                             tuple(p[1] * x for x in POWS[11])),
                      tuple(p[2] * x for x in POWS[10])),
                tuple(p[3] * x for x in POWS[9]))


def orientaciones(raw):
    """Las 24 orientaciones, en orden determinista (giros 0..11, luego reflejos)."""
    out = []
    for k in range(12):
        out.append((k, False, [_rotk(v, k) for v in raw]))
    for k in range(12):
        out.append((k, True, [_rotk(_conj(v), k) for v in raw]))
    return out


def nombre(k, reflejo):
    return f"ref{k}" if reflejo else f"rot{k}"


# ---------------------------------------------------------------------------
# Aristas frontera expuestas.
# ---------------------------------------------------------------------------


def _flat(p):
    return (p[0][0], p[0][1], p[1][0], p[1][1])


def _mapa_lat(tile_lat, escala):
    """Punto decodificado -> vertice de Z[zeta12], para una ficha orientada."""
    pts = V._decodificar([tile_lat], escala)[0]
    return {_flat(p): tuple(v) for p, v in zip(pts, tile_lat)}


def _cubre(e, f):
    """`true` si el segmento `f` tapa un tramo colineal positivo de `e`."""
    a, b = e
    c, d = f
    if V._sign(V._cross(a, b, c)) != 0 or V._sign(V._cross(a, b, d)) != 0:
        return False
    ex = V._sub(b[0], a[0])
    ey = V._sub(b[1], a[1])
    ee = qdot((ex, ey), (ex, ey))
    if qsign(ee) <= 0:
        return False
    ac = ((V._sub(c[0], a[0])), (V._sub(c[1], a[1])))
    ad = ((V._sub(d[0], a[0])), (V._sub(d[1], a[1])))
    ta = qdot(ac, (ex, ey))
    tb = qdot(ad, (ex, ey))
    lo = qmax(qmin(ta, tb), ZERO)
    hi = qmin(qmax(ta, tb), ee)
    return qsign(qsub(hi, lo)) > 0


def frontera_expuesta(polys):
    """Lista de aristas (ficha, indice, punto a, punto b, zeta a, zeta b)."""
    aristas = [V._aristas(p) for p in polys]
    out = []
    for i, lista in enumerate(aristas):
        for k, e in enumerate(lista):
            tapada = False
            for j, otras in enumerate(aristas):
                if j == i:
                    continue
                for f in otras:
                    if _cubre(e, f):
                        tapada = True
                        break
                if tapada:
                    break
            if not tapada:
                out.append((i, k, e[0], e[1]))
    return out


# ---------------------------------------------------------------------------
# Busqueda.
# ---------------------------------------------------------------------------


def _mismo_segmento(e, f):
    return ((e[0] == f[0] and e[1] == f[1])
            or (e[0] == f[1] and e[1] == f[0]))


def _vector(a, b):
    return (V._sub(b[0], a[0]), V._sub(b[1], a[1]))


def _shift(pts, T):
    return [(V._add(p[0], T[0]), V._add(p[1], T[1])) for p in pts]


def _leer(ruta):
    with open(ruta, encoding="utf-8") as fh:
        return json.load(fh, parse_float=str)


def buscar():
    base = _leer(BASE)
    parche = _leer(PARCHE)
    escala = base["escala"]
    lat = base["poligonos"]
    raw = lat[RETIRADA]
    resto = [p for i, p in enumerate(lat) if i != RETIRADA]
    base_idx = [i for i in range(len(lat)) if i != RETIRADA]
    heredado = parche["poligonos"][RETIRADA]

    polys = [V._ccw(V._decodificar([p], escala)[0]) for p in resto]
    cajas = [V._caja(p) for p in polys]
    expuestas = frontera_expuesta(polys)

    hueco = V._ccw(V._decodificar([heredado], escala)[0])
    caja_hueco = V._caja(hueco)
    aristas_hueco = V._aristas(hueco)

    # indice de aristas expuestas por vector del segmento, en ambos sentidos
    por_vector = {}
    for (i, k, a, b) in expuestas:
        por_vector.setdefault(_vector(a, b), []).append((i, k, a, b))

    candidatos = {}
    for k, reflejo, tile_lat in orientaciones(raw):
        dec = V._decodificar([tile_lat], escala)[0]
        mapa = _mapa_lat(tile_lat, escala)
        q = V._ccw(dec)
        for e in V._aristas(q):
            a, b = e
            v = _vector(a, b)
            for signo in (1, -1):
                vv = v if signo == 1 else (V._neg(v[0]), V._neg(v[1]))
                for (i, kf, f0, f1) in por_vector.get(vv, []):
                    if signo == 1:
                        T = (V._sub(f0[0], a[0]), V._sub(f0[1], a[1]))
                    else:
                        T = (V._sub(f1[0], a[0]), V._sub(f1[1], a[1]))
                    qq = _shift(dec, T)
                    clave = tuple(sorted(_flat(p) for p in qq))
                    if clave in candidatos:
                        continue
                    candidatos[clave] = {
                        "giro": k,
                        "reflexion": reflejo,
                        "tile_lat": tile_lat,
                        "dec": dec,
                        "T": T,
                        "src_a": a,
                        "mapa": mapa,
                        "ficha_expuesta": i,
                        "arista_expuesta": kf,
                    }

    # filtros exactos
    con_hueco = []
    for clave, c in candidatos.items():
        q = V._ccw(_shift(c["dec"], c["T"]))
        caja = V._caja(q)
        if V._cajas_disjuntas(caja, caja_hueco):
            continue
        clas, motivo = V._clasificar(q, hueco, V._aristas(q), aristas_hueco,
                                     caja, caja_hueco)
        if clas == "SIN_SOLAPE":
            continue
        c["q"] = q
        c["caja"] = caja
        c["hueco_clasificacion"] = clas
        c["hueco_motivo"] = motivo
        con_hueco.append((clave, c))

    encajes = []
    for clave, c in con_hueco:
        q = c["q"]
        caja = c["caja"]
        aristas = V._aristas(q)
        ok = True
        for idx in range(len(polys)):
            if V._cajas_disjuntas(caja, cajas[idx]):
                continue
            clas = V._clasificar(q, polys[idx], aristas,
                                 V._aristas(polys[idx]), caja, cajas[idx])[0]
            if clas != "SIN_SOLAPE":
                ok = False
                break
        if not ok:
            continue
        compartidas = []
        for idx in range(len(aristas)):
            if any(_mismo_segmento(aristas[idx], (a, b))
                   for (_, _, a, b) in expuestas):
                for (j, kj, a, b) in expuestas:
                    if _mismo_segmento(aristas[idx], (a, b)):
                        compartidas.append((j, kj))
        # traslacion entera en Z[zeta12]: delta = vertice base - vertice orientado
        a0 = c["src_a"]
        lv = c["mapa"][_flat(a0)]
        ficha = c["ficha_expuesta"]
        exp = None
        for (j, kj, fa, fb) in expuestas:
            if j == ficha and kj == c["arista_expuesta"]:
                exp = (fa, fb)
                break
        lfmap = _mapa_lat(lat[base_idx[ficha]], escala)
        if (V._sub(exp[0][0], a0[0]), V._sub(exp[0][1], a0[1])) == c["T"]:
            lf = lfmap[_flat(exp[0])]
        else:
            assert (V._sub(exp[1][0], a0[0]),
                    V._sub(exp[1][1], a0[1])) == c["T"]
            lf = lfmap[_flat(exp[1])]
        delta = tuple(x - y for x, y in zip(lf, lv))
        nueva = [tuple(x + d for x, d in zip(v, delta)) for v in c["tile_lat"]]
        # el layout entero debe decodificar exactamente al candidato
        assert sorted(_flat(p) for p in V._decodificar([nueva], escala)[0]) == \
            sorted(_flat(p) for p in c["q"]), (clave, delta)
        encajes.append({
            "giro": c["giro"],
            "reflexion": c["reflexion"],
            "nombre": nombre(c["giro"], c["reflexion"]),
            "traslacion_zeta12": list(delta),
            "traslacion_decodificada": [list(c["T"][0]), list(c["T"][1])],
            "contactos": len(compartidas),
            "aristas_compartidas": [{"ficha": base_idx[j], "arista": kj}
                                    for j, kj in sorted(compartidas)],
            "hueco_clasificacion": c["hueco_clasificacion"],
            "hueco_motivo": c["hueco_motivo"],
            "poligono_zeta12": [list(v) for v in nueva],
        })

    orden = {(nombre(k, r)): n for n, (k, r, _) in enumerate(orientaciones(raw))}
    encajes.sort(key=lambda e: (-e["contactos"], orden[e["nombre"]],
                                e["traslacion_zeta12"]))

    veredicto = ("ENCAJE_EDGE_ENCONTRADO" if encajes
                 else "IMPOSIBLE_EDGE_EN_FRONTERA_76")
    return {
        "aritmetica": ("int exacto en Z[zeta12] y Fraction/Q(sqrt3) en el plano; "
                       "sin float; sin red; sin reloj"),
        "base": {
            "ruta": os.path.basename(BASE),
            "sha256_fichero": _sha256(BASE),
            "ficha_retirada": RETIRADA,
        },
        "caso": CASO,
        "esquema": ESQUEMA,
        "hueco": {
            "ruta": os.path.basename(PARCHE),
            "sha256_fichero": _sha256(PARCHE),
            "ficha": RETIRADA,
        },
        "busqueda": {
            "orientaciones": 24,
            "aristas_frontera_expuestas": len(expuestas),
            "fichas_frontera": len({i for (i, _, _, _) in expuestas}),
            "candidatos_unicos": len(candidatos),
            "con_solape_de_hueco": len(con_hueco),
            "encajes": len(encajes),
        },
        "criterio": {
            "frontera": ("arista de una ficha que ninguna otra cubre con un tramo "
                         "colineal de longitud positiva"),
            "encaje": ("comparte una arista completa con una arista frontera; "
                       "solapa con area positiva el hueco retirado; el oraculo de "
                       "cuatro clausulas devuelve SIN_SOLAPE contra las 76"),
            "oraculo": "verificar_geometria_b2b._clasificar",
            "orden": "contactos descendente, luego orientacion y traslacion ascendentes",
        },
        "mejor": encajes[0] if encajes else None,
        "encajes": encajes,
        "veredicto": veredicto,
    }


def _sha256(ruta):
    with open(ruta, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def layout_h14(d):
    """Layout `b2b-layout-v1` con la ficha 57 en el mejor encaje de la evidencia.

    Es una derivacion pura de `d`: los 76 poligonos se copian tal cual de
    `LAYOUT_H12_77_Z12.json` y el 57 se toma de `mejor.poligono_zeta12`. La
    procedencia cita el sha256 de la evidencia ya sellada, de modo que el
    layout no se puede editar sin romper `--verificar`.
    """
    mejor = d["mejor"]
    if mejor is None:
        raise ValueError("no hay encaje que adoptar")
    base = _leer(BASE)
    poligonos = [list(map(list, p)) for p in base["poligonos"]]
    poligonos[RETIRADA] = [list(v) for v in mejor["poligono_zeta12"]]
    return {
        "adopcion": {
            "contactos": mejor["contactos"],
            "evidencia": os.path.basename(EVIDENCIA),
            "sha256_evidencia": sellar(d)["sha256"],
            "traslacion_zeta12": mejor["traslacion_zeta12"],
            "orientacion": mejor["nombre"],
            "aristas_compartidas": mejor["aristas_compartidas"],
        },
        "caso": "h14-encaje-arista-t57",
        "escala": base["escala"],
        "esquema": base["esquema"],
        "n": base["n"],
        "poligonos": poligonos,
        "vertices": sum(len(p) for p in poligonos),
    }


def texto_layout(d):
    return json.dumps(layout_h14(d), sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False) + "\n"


def canonico(d):
    return json.dumps(d, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def sellar(d):
    out = dict(d)
    out["sha256"] = hashlib.sha256(canonico(d).encode("utf-8")).hexdigest()
    return out


def texto(d):
    return canonico(sellar(d)) + "\n"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--generar", action="store_true")
    ap.add_argument("--verificar", action="store_true")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--adoptar", action="store_true")
    a = ap.parse_args(argv)
    if not (a.generar or a.verificar or a.json or a.adoptar):
        a.generar = True
    d = buscar()
    salida = texto(d)
    if a.json:
        sys.stdout.write(salida)
    if a.verificar:
        if not os.path.exists(EVIDENCIA):
            print(f"RC 1: falta {os.path.basename(EVIDENCIA)}")
            return 1
        with open(EVIDENCIA, encoding="utf-8") as fh:
            actual = fh.read()
        if actual != salida:
            print(f"RC 1: {os.path.basename(EVIDENCIA)} no es el que produce la busqueda")
            return 1
        if os.path.exists(LAYOUT):
            with open(LAYOUT, encoding="utf-8") as fh:
                if fh.read() != texto_layout(d):
                    print(f"RC 1: {os.path.basename(LAYOUT)} no deriva de la evidencia")
                    return 1
        print(f"RC 0: {os.path.basename(EVIDENCIA)} reproduce "
              f"{d['veredicto']} ({d['busqueda']['encajes']} encajes)")
        if os.path.exists(LAYOUT):
            print(f"RC 0: {os.path.basename(LAYOUT)} deriva del mejor encaje")
        return 0
    if a.adoptar:
        if d["mejor"] is None:
            print("RC 1: no hay encaje que adoptar")
            return 1
        with open(LAYOUT, "w", encoding="utf-8") as fh:
            fh.write(texto_layout(d))
        m = d["mejor"]
        print(f"escrito: {os.path.basename(LAYOUT)}")
        print(f"{'ficha adoptada':24s}: {RETIRADA}")
        print(f"{'orientacion':24s}: {m['nombre']}")
        print(f"{'traslacion':24s}: {m['traslacion_zeta12']}")
        print(f"{'contactos':24s}: {m['contactos']}")
        print(f"{'aristas':24s}: {m['aristas_compartidas']}")
        return 0
    if a.generar:
        with open(EVIDENCIA, "w", encoding="utf-8") as fh:
            fh.write(salida)
        print(f"escrito: {os.path.basename(EVIDENCIA)}")
        print(f"{'aristas frontera':24s}: {d['busqueda']['aristas_frontera_expuestas']}")
        print(f"{'candidatos':24s}: {d['busqueda']['candidatos_unicos']}")
        print(f"{'con solape de hueco':24s}: {d['busqueda']['con_solape_de_hueco']}")
        print(f"{'encajes':24s}: {d['busqueda']['encajes']}")
        print(f"{'veredicto':24s}: {d['veredicto']}")
        if d["mejor"]:
            m = d["mejor"]
            print(f"{'mejor':24s}: {m['nombre']} contactos {m['contactos']} "
                  f"traslacion {m['traslacion_zeta12']}")
        print(f"{'sha256':24s}: {sellar(d)['sha256']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
