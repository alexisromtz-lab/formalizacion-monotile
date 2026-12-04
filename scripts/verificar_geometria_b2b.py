#!/usr/bin/env python3
"""Verificador B2B autonomo de layouts exactos en Z[zeta12].

  python3 -B scripts/verificar_geometria_b2b.py [RECIBO.json]
  python3 -B scripts/verificar_geometria_b2b.py --layout LAYOUT.json

Sin imports internos, sin `float`, sin red: solo `hashlib`, `json`, `sys` y
`fractions.Fraction`. El recibo (`esquema = "b2b-layout-v1"`) lleva dentro el
layout completo: `poligonos` con vertices `[a, b, c, d]` enteros de
Z[zeta12] (`a + b*zeta + c*zeta^2 + d*zeta^3`) y una `escala` entera positiva.
El verificador recalcula, desde cero y con aritmetica exacta en Q(sqrt 3), el
dictamen de las cuatro clausulas de H10:

  1. cajas de vertices disjuntas  -> SIN_SOLAPE;
  2. cruce propio de aristas      -> COLISION_INTERIOR;
  3. borde colineal del mismo lado con tramo positivo -> COLISION_INTERIOR;
  4. vertice o punto interior de un poligono estrictamente dentro del otro
     -> COLISION_INTERIOR.

`SIN_COLISION` exige cero colisiones en todas las parejas ordenadas;
`COLISION_DETECTADA` exige al menos una. Si el recibo declara un testigo, se
comprueba que sea un punto racional exacto estrictamente interior a los dos
poligonos del primer par en colision.

Un recibo es una sola linea JSON con `sha256` del contenido canonico. Un byte
cambiado, un veredicto manipulado, un campo de menos o un testigo falso dan
RC 1. La geometria de las aristas (`contactos`, `poda_num`, `poda_proj1`) usa
enteros de Z[zeta12] y se recalcula tambien.
"""
import hashlib
import json
import sys
from fractions import Fraction
from itertools import product

ESQUEMA = "b2b-layout-v1"
ARITMETICA = ("int exacto en Z[zeta12] y Fraction en Q(sqrt3); "
              "sin float; sin red")


# ---------------------------------------------------------------------------
# Q(sqrt 3) exacto: (u, v) representa u + v*sqrt(3), con u, v racionales.
# ---------------------------------------------------------------------------


def q3(u, v=0):
    return (u, v)


def _add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def _sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def _mul(x, y):
    return (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def _neg(x):
    return (-x[0], -x[1])


def _scale(x, c):
    c = Fraction(c)
    return (x[0] * c, x[1] * c)


def _sign(x):
    u, v = x
    if u == 0:
        return 0 if v == 0 else (1 if v > 0 else -1)
    if v == 0:
        return 1 if u > 0 else -1
    a, b = u * u, 3 * v * v
    if a == b:
        return 0
    if a > b:
        return 1 if u > 0 else -1
    return 1 if v > 0 else -1


def _lt(x, y):
    return _sign(_sub(x, y)) < 0


def _le(x, y):
    return _sign(_sub(x, y)) <= 0


# ---------------------------------------------------------------------------
# Puntos y predicados geometricos exactos.
# ---------------------------------------------------------------------------


def _cross(o, a, b):
    return _sub(_mul(_sub(a[0], o[0]), _sub(b[1], o[1])),
                _mul(_sub(a[1], o[1]), _sub(b[0], o[0])))


def _dot(u, v):
    return _add(_mul(u[0], v[0]), _mul(u[1], v[1]))


def _area2(poly):
    s = q3(0)
    n = len(poly)
    for i in range(n):
        p, q = poly[i], poly[(i + 1) % n]
        s = _add(s, _sub(_mul(p[0], q[1]), _mul(q[0], p[1])))
    return s


def _ccw(poly):
    if _sign(_area2(poly)) == 0:
        raise ValueError("poligono degenerado: area doblada cero")
    return list(poly) if _sign(_area2(poly)) > 0 else list(reversed(poly))


def _aristas(poly):
    return [(poly[i], poly[(i + 1) % len(poly)]) for i in range(len(poly))]


def _caja(poly):
    xs = [p[0] for p in poly]
    ys = [p[1] for p in poly]
    x0, x1 = xs[0], xs[0]
    y0, y1 = ys[0], ys[0]
    for x in xs[1:]:
        if _lt(x, x0):
            x0 = x
        if _lt(x1, x):
            x1 = x
    for y in ys[1:]:
        if _lt(y, y0):
            y0 = y
        if _lt(y1, y):
            y1 = y
    return (x0, x1, y0, y1)


def _cajas_disjuntas(A, B):
    return (_lt(A[1], B[0]) or _lt(B[1], A[0])
            or _lt(A[3], B[2]) or _lt(B[3], A[2]))


def _seg_proper_cross(a, b, c, d):
    d1 = _sign(_cross(a, b, c))
    d2 = _sign(_cross(a, b, d))
    d3 = _sign(_cross(c, d, a))
    d4 = _sign(_cross(c, d, b))
    return d1 * d2 < 0 and d3 * d4 < 0


def _en_arista(p, a, b):
    if _sign(_cross(a, b, p)) != 0:
        return False
    return (_le(a[0], p[0]) and _le(p[0], b[0])
            or _le(b[0], p[0]) and _le(p[0], a[0])) and \
           (_le(a[1], p[1]) and _le(p[1], b[1])
            or _le(b[1], p[1]) and _le(p[1], a[1]))


def _point_in_poly(p, poly):
    w = 0
    n = len(poly)
    for i in range(n):
        a, b = poly[i], poly[(i + 1) % n]
        if _le(a[1], p[1]):
            if _lt(p[1], b[1]) and _sign(_cross(a, b, p)) > 0:
                w += 1
        else:
            if _le(b[1], p[1]) and _sign(_cross(a, b, p)) < 0:
                w -= 1
    return w != 0


def _dentro_estricto(p, poly):
    return _point_in_poly(p, poly) and not any(
        _en_arista(p, a, b) for a, b in _aristas(poly))


def _interior_point(poly):
    n = len(poly)
    cx = q3(0)
    cy = q3(0)
    for p in poly:
        cx = _add(cx, p[0])
        cy = _add(cy, p[1])
    cand = (_scale(cx, Fraction(1, n)), _scale(cy, Fraction(1, n)))
    if _point_in_poly(cand, poly):
        return cand
    for i in range(n):
        for j in range(i + 2, n):
            if i == 0 and j == n - 1:
                continue
            a, b = poly[i], poly[j]
            m = (_scale(_add(a[0], b[0]), Fraction(1, 2)),
                 _scale(_add(a[1], b[1]), Fraction(1, 2)))
            if _point_in_poly(m, poly):
                return m
    raise ValueError("no se encontro punto interior exacto")


def _intervalo(a, b):
    if a[0] == b[0]:
        u, v = a[1], b[1]
    else:
        u, v = a[0], b[0]
    return (u, v) if _le(u, v) else (v, u)


def _solapan(a, b, c, d):
    a1, a2 = _intervalo(a, b)
    b1, b2 = _intervalo(c, d)
    return _lt(b1, a2) and _lt(a1, b2)


def _colineal_mismo_lado(e1, e2):
    (a, b), (c, d) = e1, e2
    if not (_sign(_cross(a, b, c)) == 0 and _sign(_cross(a, b, d)) == 0):
        return False
    if not _solapan(a, b, c, d):
        return False
    dot = _add(_mul(_sub(b[0], a[0]), _sub(d[0], c[0])),
               _mul(_sub(b[1], a[1]), _sub(d[1], c[1])))
    return _sign(dot) > 0


def _clasificar(A, B, E1, E2, boxA, boxB):
    if _cajas_disjuntas(boxA, boxB):
        return "SIN_SOLAPE", "cajas de vertices disjuntas"
    for e in E1:
        for f in E2:
            if _seg_proper_cross(e[0], e[1], f[0], f[1]):
                return "COLISION_INTERIOR", "cruce propio de aristas"
    for e in E1:
        for f in E2:
            if _colineal_mismo_lado(e, f):
                return ("COLISION_INTERIOR",
                        "borde colineal compartido con interiores del mismo lado")
    for v in A:
        if _dentro_estricto(v, B):
            return "COLISION_INTERIOR", "vertice de P1 estrictamente dentro de P2"
    for v in B:
        if _dentro_estricto(v, A):
            return "COLISION_INTERIOR", "vertice de P2 estrictamente dentro de P1"
    p = _interior_point(A)
    if _dentro_estricto(p, B):
        return "COLISION_INTERIOR", "punto interior de P1 dentro de P2"
    return "SIN_SOLAPE", "sin cruce propio, sin borde colineal del mismo lado, sin contencion"


# ---------------------------------------------------------------------------
# Z[zeta12]: contactos de aristas (auditoria de poda).
# ---------------------------------------------------------------------------

_BOX1, _BOX2 = {}, {}


def _proj(p):
    return (p[0], p[2])


def _proj2(p):
    return (p[1], p[3])


def _caja2(pts):
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    return (min(xs), max(xs), min(ys), max(ys))


def _edge_box(e):
    A = _BOX1.get(e)
    if A is None:
        A = _caja2([_proj(e[0]), _proj(e[1])])
        _BOX1[e] = A
    return A


def _edge_box2(e):
    A = _BOX2.get(e)
    if A is None:
        A = _caja2([_proj2(e[0]), _proj2(e[1])])
        _BOX2[e] = A
    return A


def _disj_box(A, B):
    return A[1] < B[0] or B[1] < A[0] or A[3] < B[2] or B[3] < A[2]


def _edge_disj(e1, e2):
    return _disj_box(_edge_box(e1), _edge_box(e2))


def _edge_disj_either(e1, e2):
    if _edge_disj(e1, e2):
        return True
    return _disj_box(_edge_box2(e1), _edge_box2(e2))


def _on_seg_z(a, b, q):
    for i in range(4):
        if not (min(a[i], b[i]) <= q[i] <= max(a[i], b[i])):
            return False
    for i in range(4):
        for j in range(i + 1, 4):
            if (q[i] - a[i]) * (b[j] - a[j]) != (q[j] - a[j]) * (b[i] - a[i]):
                return False
    return True


def _puntos_caja(A, B):
    x0, x1 = max(A[0], B[0]), min(A[1], B[1])
    y0, y1 = max(A[2], B[2]), min(A[3], B[3])
    if x0 > x1 or y0 > y1:
        return []
    return list(product(range(x0, x1 + 1), range(y0, y1 + 1)))


def _contacto_z(e1, e2):
    if _edge_disj_either(e1, e2):
        return False
    for (x, y), (u, v) in product(_puntos_caja(_edge_box(e1), _edge_box(e2)),
                                  _puntos_caja(_edge_box2(e1), _edge_box2(e2))):
        q = (x, u, y, v)
        if _on_seg_z(e1[0], e1[1], q) and _on_seg_z(e2[0], e2[1], q):
            return True
    return False


def _auditoria_aristas(poligonos):
    aristas = [[(tuple(p[i]), tuple(p[(i + 1) % len(p)]))
                for i in range(len(p))] for p in poligonos]
    pares = poda1 = poda2 = contactos = 0
    for i in range(len(aristas)):
        for j in range(i + 1, len(aristas)):
            for e1 in aristas[i]:
                for e2 in aristas[j]:
                    pares += 1
                    if _edge_disj(e1, e2):
                        poda1 += 1
                    if _edge_disj_either(e1, e2):
                        poda2 += 1
                    elif _contacto_z(e1, e2):
                        contactos += 1
    return {"contactos": contactos, "pares": pares,
            "poda_num": poda2, "poda_proj1": poda1}


# ---------------------------------------------------------------------------
# Layout: decodificacion Z[zeta12] -> Q(sqrt3)^2 y dictamen.
# ---------------------------------------------------------------------------


def _decodificar(poligonos, escala):
    """Vertices enteros de Z[zeta12] -> puntos en Q(sqrt3)^2.

    Con z = a + b*zeta + c*zeta^2 + d*zeta^3, zeta = e^{i*pi/6}:

        2x = 2a + c + b*sqrt(3)
        2y = b + 2d + c*sqrt(3)

    Se multiplica ademas por 2 para no arrastrar denominadores:
        x -> (2a + c) + b*sqrt(3),   y -> (b + 2d) + c*sqrt(3),
    representados como pares enteros `(p, q)` = `p + q*sqrt(3)`. El factor
    uniforme 2 no cambia ningun predicado. El testigo, en coordenadas de
    diseno, se multiplica por `2 * escala` para hablar en la misma unidad.
    """
    verts = []
    for poly in poligonos:
        fila = []
        for v in poly:
            a, b, c, d = v
            fila.append(((2 * a + c, b), (b + 2 * d, c)))
        verts.append(fila)
    return verts


def _validar_layout(poligonos, escala):
    if not isinstance(poligonos, (list, tuple)) or len(poligonos) < 2:
        raise ValueError("`poligonos` debe ser una lista de al menos 2 poligonos")
    if not isinstance(escala, int) or isinstance(escala, bool) or escala <= 0:
        raise ValueError("`escala` debe ser un entero positivo")
    for k, poly in enumerate(poligonos):
        if not isinstance(poly, (list, tuple)) or len(poly) < 3:
            raise ValueError(f"poligono {k}: hacen falta al menos 3 vertices")
        for v in poly:
            if (not isinstance(v, (list, tuple)) or len(v) != 4
                    or not all(isinstance(x, int) and not isinstance(x, bool)
                               for x in v)):
                raise ValueError(f"poligono {k}: vertice {v!r} no es [a,b,c,d] entero")


def _fraccion(pair):
    if (not isinstance(pair, list) or len(pair) != 2
            or not all(isinstance(x, int) and not isinstance(x, bool) for x in pair)):
        raise ValueError("fraccion no canonica: se espera [num, den] entero")
    n, d = pair
    if d == 0:
        raise ValueError("fraccion con denominador cero")
    f = Fraction(n, d)
    if (f.numerator, f.denominator) != (n, d):
        raise ValueError(f"fraccion no reducida ni con denominador positivo: {pair}")
    return f


def _testigo_normalizado(testigo):
    if testigo is None:
        return None
    if not isinstance(testigo, dict) or set(testigo) != {"motivo", "par", "punto"}:
        raise ValueError("`testigo` debe tener exactamente motivo, par y punto")
    par = testigo["par"]
    if (not isinstance(par, list) or len(par) != 2
            or not all(isinstance(x, int) and not isinstance(x, bool) for x in par)):
        raise ValueError("`testigo.par` debe ser [i, j]")
    punto = testigo["punto"]
    if not isinstance(punto, list) or len(punto) != 2:
        raise ValueError("`testigo.punto` debe ser [[num,den],[num,den]]")
    x = _fraccion(punto[0])
    y = _fraccion(punto[1])
    if not isinstance(testigo["motivo"], str):
        raise ValueError("`testigo.motivo` debe ser texto")
    return {"motivo": testigo["motivo"], "par": list(par),
            "punto": [[x.numerator, x.denominator], [y.numerator, y.denominator]]}


def calcular(poligonos, escala, caso, testigo=None):
    """Payload canonico completo de un layout, recalculado desde cero."""
    _validar_layout(poligonos, escala)
    if not isinstance(caso, str) or not caso:
        raise ValueError("`caso` debe ser texto no vacio")
    testigo = _testigo_normalizado(testigo)

    verts = _decodificar(poligonos, escala)
    polys = [_ccw(p) for p in verts]
    cajas = [_caja(p) for p in polys]
    ejes = [_aristas(p) for p in polys]

    conteo = {"COLISION_INTERIOR": 0, "SIN_SOLAPE": 0}
    primero = None
    primero_motivo = None
    for i in range(len(polys)):
        for j in range(len(polys)):
            if i == j:
                continue
            v, m = _clasificar(polys[i], polys[j], ejes[i], ejes[j],
                               cajas[i], cajas[j])
            conteo[v] += 1
            if v != "SIN_SOLAPE" and primero is None:
                primero, primero_motivo = (i, j), m

    veredicto = ("SIN_COLISION" if conteo["COLISION_INTERIOR"] == 0
                 else "COLISION_DETECTADA")

    if veredicto == "SIN_COLISION":
        if testigo is not None:
            raise ValueError("un layout sin colision no puede declarar testigo")
    else:
        if testigo is not None:
            if testigo["par"] != list(primero):
                raise ValueError(
                    f"el testigo apunta a {testigo['par']}, pero el primer par "
                    f"en colision es {list(primero)}")
            if testigo["motivo"] != primero_motivo:
                raise ValueError(
                    f"motivo del testigo {testigo['motivo']!r} != {primero_motivo!r}")
            factor = 2 * escala
            px = _scale((_fraccion(testigo["punto"][0]), 0), factor)
            py = _scale((_fraccion(testigo["punto"][1]), 0), factor)
            punto = (px, py)
            i, j = primero
            if not (_dentro_estricto(punto, polys[i])
                    and _dentro_estricto(punto, polys[j])):
                raise ValueError("el testigo no esta estrictamente dentro de ambos poligonos")

    aristas = _auditoria_aristas(poligonos)
    return {
        "aritmetica": ARITMETICA,
        "aristas": aristas,
        "caso": caso,
        "conteo": conteo,
        "escala": escala,
        "esquema": ESQUEMA,
        "n": len(poligonos),
        "pares_ordenados": len(poligonos) * (len(poligonos) - 1),
        "poligonos": poligonos,
        "testigo": testigo,
        "veredicto": veredicto,
        "vertices": sum(len(p) for p in poligonos),
    }


def canonico(d):
    return json.dumps(d, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def sellar(d):
    """Devuelve el payload con `sha256` (sin mutar el original)."""
    out = dict(d)
    out["sha256"] = hashlib.sha256(canonico(d).encode("utf-8")).hexdigest()
    return out


# ---------------------------------------------------------------------------
# CLI.
# ---------------------------------------------------------------------------


def _leer_una_linea(ruta):
    with open(ruta, "r", encoding="utf-8") as fh:
        texto = fh.read().strip()
    if "\n" in texto:
        raise ValueError("el archivo debe ser una sola linea")
    return texto


def verificar(ruta):
    texto = _leer_una_linea(ruta)
    try:
        obj = json.loads(texto)
    except ValueError as e:
        print(f"RECHAZADO: JSON invalido ({e})")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el recibo debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None:
        print("RECHAZADO: falta sha256")
        return 1
    if sha != hashlib.sha256(canonico(obj).encode("utf-8")).hexdigest():
        print("RECHAZADO: sha256 no coincide con el contenido")
        return 1
    try:
        esperado = calcular(obj.get("poligonos"), obj.get("escala"),
                            obj.get("caso"), obj.get("testigo"))
    except (ValueError, KeyError, TypeError) as e:
        print(f"RECHAZADO: layout invalido ({e})")
        return 1
    if set(obj) != set(esperado):
        print(f"RECHAZADO: campos distintos {sorted(set(obj) ^ set(esperado))}")
        return 1
    for k, v in esperado.items():
        if obj[k] != v:
            print(f"RECHAZADO: {k}: {obj[k]!r} != {v!r}")
            return 1
    t = obj.get("testigo")
    extra = "" if t is None else f", testigo {t['punto']} en {t['par']}"
    print(f"RECIBO VALIDO: {obj['caso']} ({obj['n']} poligonos, "
          f"{obj['pares_ordenados']} pares, {obj['aristas']['pares']} pares de "
          f"aristas, veredicto {obj['veredicto']}{extra})")
    print(f"sha256 {sha}")
    return 0


def verificar_layout(ruta):
    try:
        obj = json.loads(_leer_una_linea(ruta))
        d = calcular(obj.get("poligonos"), obj.get("escala"),
                     obj.get("caso", "layout"), obj.get("testigo"))
    except (ValueError, KeyError, TypeError) as e:
        print(f"RECHAZADO: layout invalido ({e})")
        return 1
    print(f"LAYOUT VALIDO: {d['caso']} ({d['n']} poligonos, "
          f"{d['pares_ordenados']} pares, veredicto {d['veredicto']})")
    print(canonico(sellar(d)))
    return 0


def main(argv):
    if len(argv) > 1 and argv[1] == "--layout":
        if len(argv) != 3:
            print("uso: verificar_geometria_b2b.py --layout LAYOUT.json")
            return 2
        return verificar_layout(argv[2])
    ruta = argv[1] if len(argv) > 1 else "RECIBO_B2B.json"
    return verificar(ruta)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
