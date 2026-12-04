#!/usr/bin/env python3
"""Genera y verifica la corona H16 de 101 fichas en `Z[zeta12]`.

  python3 -B scripts/generar_corona_z12.py --generar
  python3 -B scripts/generar_corona_z12.py --verificar

Que hace
--------
Parte del anillo H14 (`LAYOUT_H14_77_Z12.json`, 77 fichas, `chi = 0`, dos
ciclos de frontera) y **crece hacia fuera** anadiendo fichas por aristas de la
frontera *exterior*: cada candidato comparte exactamente una arista completa con
el complejo y ningun otro vertice, de modo que el anillo no cambia de tipo. Se
para a las 101 fichas. El hueco interior de H14 (10 aristas) queda intacto.

La regla es determinista: se recorren las aristas exteriores en el orden del
complejo y, para cada una, las 24 orientaciones del prototile; gana la primera
colocacion sin solape y sin contacto de vertice fuera de la arista compartida.
La generacion tarda ~20 s; `--verificar` la repite y compara el fichero.

Que certifica `--verificar`
---------------------------
* 101 fichas de 13 vertices, todas en la subretrcula `(a, 0, c, 0)`;
* **cero solapes interiores** recalculados desde cero con el oraculo de cuatro
  clausulas de `verificar_geometria_b2b.py` (poligonos en sentido antihorario);
* las 77 primeras fichas son exactamente las de H14 (comprobado byte a byte
  sobre las coordenadas crudas);
* el complejo subdividido: `V = 790`, `E = 891`, `F = 101`, `chi = 0`,
  `frontera = 431` y dos ciclos simples y disjuntos de longitudes `421` y `10`;
* homologia exacta sobre `Z`: `(beta0, beta1, beta2) = (1, 1, 0)`,
  `d1 o d2 = 0`, Euler-Poincare y `H2` sin torsion (`torsion_libre`);
* el bloque `topologia`/`homologia` guardado en el JSON coincide con lo
  recalculado (una mutacion de un byte en esos campos da RC 1).

Solo biblioteca estandar, `int` y `Fraction`; sin `float`, sin red y sin reloj
en los datos guardados.
"""
import argparse
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import buscar_encaje_arista_t57 as B  # noqa: E402
import generar_topologia_z12 as G  # noqa: E402
import homologia_z12 as H  # noqa: E402
import verificar_geometria_b2b as V  # noqa: E402

BASE = os.path.join(ROOT, "LAYOUT_H14_77_Z12.json")
SALIDA = os.path.join(ROOT, "LAYOUT_CORONA_Z12.json")
CASO = "corona-101-fichas-z12"
OBJETIVO = 101
ESCALA = 2


# --------------------------------------------------------------------------- geometria
def _dec(p):
    """Ficha `[a, b, c, d]` -> poligono en la rejilla de `Q(sqrt3)^2`."""
    return V._decodificar([p], 1)[0]


def _complejo(polys):
    """Puntos, aristas subdivididas, incidencias y frontera del complejo."""
    g = [[G.decodificar(list(v)) for v in f] for f in polys]
    pts = sorted({p for f in g for p in f})
    idx = {p: i for i, p in enumerate(pts)}
    pares = set()
    for f in g:
        for k in range(len(f)):
            a, b = f[k], f[(k + 1) % len(f)]
            dentro = [p for p in pts
                      if p != a and p != b and G.on_seg(a, b, p)]
            dentro.sort(key=lambda p: G.dot((p[0] - a[0], p[1] - a[1]),
                                            (b[0] - a[0], b[1] - a[1])))
            sec = [a] + dentro + [b]
            for uu, vv in zip(sec, sec[1:]):
                u, v = idx[uu], idx[vv]
                pares.add((u, v) if u < v else (v, u))
    aristas = sorted(pares)
    inc = {e: 0 for e in aristas}
    for f in g:
        for k in range(len(f)):
            a, b = f[k], f[(k + 1) % len(f)]
            dentro = [p for p in pts
                      if p != a and p != b and G.on_seg(a, b, p)]
            dentro.sort(key=lambda p: G.dot((p[0] - a[0], p[1] - a[1]),
                                            (b[0] - a[0], b[1] - a[1])))
            sec = [a] + dentro + [b]
            for uu, vv in zip(sec, sec[1:]):
                u, v = idx[uu], idx[vv]
                e = (u, v) if u < v else (v, u)
                inc[e] += 1
    frontera = [i for i, e in enumerate(aristas) if inc[e] == 1]
    return g, pts, idx, aristas, inc, frontera


def _ciclos(aristas, frontera):
    """Descompone la frontera en ciclos simples (falla si hay pinzas)."""
    adjf = {}
    for e in frontera:
        a, b = aristas[e]
        adjf.setdefault(a, []).append(e)
        adjf.setdefault(b, []).append(e)
    for v, es in adjf.items():
        assert len(es) == 2, (v, es)
    usadas = set()
    ciclos = []
    for e0 in frontera:
        if e0 in usadas:
            continue
        a, b = aristas[e0]
        inicio, actual = a, b
        es = [e0]
        usadas.add(e0)
        prev = e0
        while actual != inicio:
            cand = [e for e in adjf[actual] if e != prev]
            assert len(cand) == 1, (actual, cand)
            e = cand[0]
            assert e not in usadas, e
            usadas.add(e)
            es.append(e)
            x, y = aristas[e]
            actual = y if x == actual else x
            prev = e
        ciclos.append(es)
    assert usadas == set(frontera), "frontera mal recorrida"
    return ciclos


def _leer(ruta):
    obj = json.load(open(ruta, encoding="utf-8"))
    return [[tuple(v) for v in f] for f in obj["poligonos"]]


def crecer(objetivo):
    """Crece el anillo de H14 hacia fuera; devuelve las fichas crudas."""
    polys = [list(p) for p in _leer(BASE)]
    orientaciones = B.orientaciones([list(v) for v in polys[0]])
    while len(polys) < objetivo:
        g, pts, idx, aristas, inc, frontera = _complejo(polys)
        ciclos = _ciclos(aristas, frontera)
        ciclos.sort(key=len)
        hueco = set(ciclos[0])
        exterior = [e for e in frontera if e not in hueco]
        pts_set = {p for f in g for p in f}
        orig = set()
        orig_raw = {}
        for fi, gf in enumerate(g):
            for k in range(len(gf)):
                a2, b2 = gf[k], gf[(k + 1) % len(gf)]
                orig.add((a2, b2))
                orig.add((b2, a2))
                ra = polys[fi][k]
                rb = polys[fi][(k + 1) % len(polys[fi])]
                orig_raw[(a2, b2)] = (ra, rb)
                orig_raw[(b2, a2)] = (rb, ra)
        dec = [_dec(p) for p in polys]
        boxes = [V._caja(d) for d in dec]
        edges = [V._aristas(d) for d in dec]
        colocada = False
        for be in exterior:
            u, v = aristas[be]
            pu, pv = pts[u], pts[v]
            arista = None
            for (a2, b2), (ra, rb) in orig_raw.items():
                if G.on_seg(a2, b2, pu) and G.on_seg(a2, b2, pv):
                    arista = (a2, b2, ra, rb)
                    break
            assert arista is not None, ("original no encontrada", pu, pv)
            a2, b2, a_raw, b_raw = arista
            for _k, _refl, ot in orientaciones:
                L = len(ot)
                for j in range(L):
                    c_raw, d_raw = ot[j], ot[(j + 1) % L]
                    for swap in (False, True):
                        if not swap:
                            T = tuple(a_raw[x] - c_raw[x] for x in range(4))
                            if tuple(d_raw[x] + T[x] for x in range(4)) != b_raw:
                                continue
                            shared = (a2, b2)
                        else:
                            T = tuple(b_raw[x] - c_raw[x] for x in range(4))
                            if tuple(d_raw[x] + T[x] for x in range(4)) != a_raw:
                                continue
                            shared = (b2, a2)
                        nueva = [tuple(vv[x] + T[x] for x in range(4))
                                 for vv in ot]
                        ng = [G.decodificar(list(vv)) for vv in nueva]
                        cand_edges = set()
                        for q in range(len(ng)):
                            x, y = ng[q], ng[(q + 1) % len(ng)]
                            cand_edges.add((x, y))
                            cand_edges.add((y, x))
                        if len(cand_edges & orig) != 2:
                            continue
                        cand_pts = set(ng)
                        if (cand_pts & pts_set) - {shared[0], shared[1]}:
                            continue
                        malo = False
                        for p in cand_pts - {shared[0], shared[1]}:
                            for (ea, eb) in aristas:
                                if p == pts[ea] or p == pts[eb]:
                                    continue
                                if G.on_seg(pts[ea], pts[eb], p):
                                    malo = True
                                    break
                            if malo:
                                break
                        if malo:
                            continue
                        for (ca, cb) in cand_edges:
                            if ca == cb:
                                continue
                            if (ca, cb) == shared or (cb, ca) == shared:
                                continue
                            for p in pts_set:
                                if p == ca or p == cb:
                                    continue
                                if G.on_seg(ca, cb, p):
                                    malo = True
                                    break
                            if malo:
                                break
                        if malo:
                            continue
                        nd = _dec(nueva)
                        nb = V._caja(nd)
                        Enew = V._aristas(nd)
                        buena = True
                        for q, vieja in enumerate(dec):
                            if V._cajas_disjuntas(nb, boxes[q]):
                                continue
                            cls, _ = V._clasificar(nd, vieja, Enew, edges[q],
                                                   nb, boxes[q])
                            if cls != "SIN_SOLAPE":
                                buena = False
                                break
                        if not buena:
                            continue
                        polys.append(nueva)
                        colocada = True
                        break
                    if colocada:
                        break
                if colocada:
                    break
            if colocada:
                break
        assert colocada, "crecimiento atascado en %d fichas" % len(polys)
    return polys


# --------------------------------------------------------------------------- verificacion
def _solapes(polys):
    """Oraculo de cuatro clausulas sobre todos los pares, en sentido antihorario."""
    verts = V._decodificar(polys, ESCALA)
    ccw = [V._ccw(p) for p in verts]
    cajas = [V._caja(p) for p in ccw]
    ejes = [V._aristas(p) for p in ccw]
    malos = []
    for i in range(len(ccw)):
        for j in range(i + 1, len(ccw)):
            cls, _ = V._clasificar(ccw[i], ccw[j], ejes[i], ejes[j],
                                   cajas[i], cajas[j])
            if cls != "SIN_SOLAPE":
                malos.append((i, j, cls))
    assert not malos, malos[:5]


def _verificar():
    assert os.path.exists(SALIDA), "falta LAYOUT_CORONA_Z12.json"
    obj = json.load(open(SALIDA, encoding="utf-8"))
    polys = [[tuple(v) for v in f] for f in obj["poligonos"]]
    assert obj.get("n") == len(polys) == OBJETIVO, (obj.get("n"), len(polys))
    assert obj.get("escala") == ESCALA
    assert obj.get("vertices") == OBJETIVO * 13, obj.get("vertices")
    for i, f in enumerate(polys):
        assert len(f) == 13, (i, len(f))
        for v in f:
            assert v[1] == 0 and v[3] == 0, (i, v)

    # 1. Reproducibilidad: crecer otra vez desde H14 y comparar coordenadas.
    assert crecer(OBJETIVO) == [[tuple(v) for v in f] for f in polys], \
        "el layout no se reproduce desde H14"
    # 2. Las 77 primeras fichas son H14.
    assert [[list(v) for v in f] for f in polys[:77]] == \
        [[list(v) for v in f] for f in _leer(BASE)], "las 77 primeras no son H14"
    # 3. Cero solapes interiores.
    _solapes(polys)

    # 4. Topologia del complejo subdividido.
    puntos = [[G.decodificar(list(v)) for v in f] for f in polys]
    d = G.topologia(puntos)
    assert (d["V"], d["E"], d["F"], d["chi"]) == (790, 891, 101, 0), d
    assert len(d["frontera"]) == 431, d
    longitudes = [len(c[1]) for c in d["ciclos"]]
    assert longitudes == [421, 10], longitudes
    assert d["subdivisiones"] == 38, d["subdivisiones"]

    # 5. Homologia exacta sobre Z.
    h = H.homologia(puntos)
    assert h["betti"] == [1, 1, 0], h
    assert h["componentes"] == 1 and h["chi"] == 0, h
    assert h["borde_borde_cero"] and h["euler_poincare"], h
    assert h["torsion_libre"], h

    # 6. Los bloques guardados no envejecieron.
    dec_top = obj.get("topologia") or {}
    assert dec_top == {
        "V": 790, "E": 891, "F": 101, "chi": 0, "frontera": 431,
        "ciclos": [421, 10], "t_junctions": 38,
    }, dec_top
    dec_hom = obj.get("homologia") or {}
    assert dec_hom == {
        "betti": [1, 1, 0], "componentes": 1, "torsion_libre": True,
        "borde_borde_cero": True, "euler_poincare": True,
    }, dec_hom
    return {
        "n": len(polys),
        "V": d["V"], "E": d["E"], "F": d["F"], "chi": d["chi"],
        "frontera": len(d["frontera"]),
        "ciclos": longitudes,
        "t_junctions": d["subdivisiones"],
        "betti": h["betti"],
        "torsion_libre": h["torsion_libre"],
    }


def _layout(polys):
    return {
        "caso": CASO,
        "escala": ESCALA,
        "esquema": "b2b-layout-v1",
        "n": len(polys),
        "poligonos": [[list(v) for v in f] for f in polys],
        "vertices": sum(len(f) for f in polys),
        "base": os.path.basename(BASE),
        "generacion": ("H14 + fichas pegadas por una arista exterior cada una; "
                       "regla determinista de primera arista/orientacion sin "
                       "solape ni contacto de vertice"),
        "topologia": {
            "V": 790, "E": 891, "F": 101, "chi": 0, "frontera": 431,
            "ciclos": [421, 10], "t_junctions": 38,
        },
        "homologia": {
            "betti": [1, 1, 0], "componentes": 1, "torsion_libre": True,
            "borde_borde_cero": True, "euler_poincare": True,
        },
    }


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--generar", action="store_true")
    ap.add_argument("--verificar", action="store_true")
    a = ap.parse_args(argv)
    if a.generar:
        polys = crecer(OBJETIVO)
        json.dump(_layout(polys), open(SALIDA, "w", encoding="utf-8"),
                  sort_keys=True, separators=(",", ":"))
        print("escrito %s (%d fichas)" % (os.path.basename(SALIDA), len(polys)))
    if a.verificar:
        try:
            r = _verificar()
        except AssertionError as e:
            print(f"RC 1: {e}")
            return 1
        print(json.dumps(r, sort_keys=True, separators=(",", ":")))
        print("RC 0")
        return 0
    if not a.generar:
        ap.error("se requiere --generar o --verificar")
    return 0


if __name__ == "__main__":
    sys.exit(main())
