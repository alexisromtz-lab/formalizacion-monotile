#!/usr/bin/env python3
"""H12_3 — ingesta de formatos poligonales estandar a `b2b-layout-v1`.

  python3 -B scripts/ingestar_layout_b2b.py --formato json-vertices \\
      --entrada EJEMPLO_INGESTA_VERTICES.json
  python3 -B scripts/ingestar_layout_b2b.py --formato svg --entrada plano.svg
  python3 -B scripts/ingestar_layout_b2b.py --formato json-vertices \\
      --entrada EJEMPLO_INGESTA_VERTICES.json --verificar

Convierte un dibujo de poligonos en coordenadas de diseno al layout entero
`Z[zeta12]` que consume `verificar_geometria_b2b.py`, y sella el recibo. Acepta
dos dialectos:

* `json-vertices`: lista de poligonos (o `{"poligonos": [...]}` /
  `{"polygons": [...]}`), cada poligono una lista de vertices. Un vertice es
  `[x, y]`, `{"x": .., "y": ..}` o `{"punto": [x, y]}`. Las coordenadas se
  parsean con `Fraction` desde enteros, `"num/den"` o decimales; nunca pasan
  por `float` (el JSON se lee con `parse_float=str`).

* `svg`: `polygon` y `polyline` con `points="x,y x,y ..."`, y `path` con
  comandos absolutos `M L H V Z`. Se rechazan `transform`, comandos relativos
  y curvas: transformar en silencio seria certificar un dibujo que no es el
  dibujo. El eje Y no se invierte: el layout conserva las coordenadas tal cual.

Codificacion. Un vertice de diseno `(x, y)` (racional puro) se escribe como
`[s*x, 0, 0, s*y]` en `Z[zeta12]`, que decodifica a `2*s*(x, y)`. El factor 2 es
el comun de todo layout `b2b-layout-v1`; `s` es la menor escala entera que hace
enteros todos los vertices (`--escala` la puede fijar, y debe ser multiplo).
Los poligonos se normalizan a sentido antihorario (`_ccw`), lo que no mueve
ningun vertice.

Salidas: el layout (`LAYOUT_INGESTA_B2B.json`) y su recibo sellado
(`RECIBO_INGESTA_B2B.json`). RC 0 si el dibujo es `SIN_COLISION`; RC 1 si hay
colision, entrada invalida, o `--verificar` no reproduce los ficheros byte a
byte.
"""
import argparse
import json
import os
import re
import sys
from fractions import Fraction
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import verificar_geometria_b2b as V

ESQUEMA = "b2b-layout-v1"
FORMATOS = ("json-vertices", "svg")
LAYOUT_POR_DEFECTO = os.path.join(ROOT, "LAYOUT_INGESTA_B2B.json")
RECIBO_POR_DEFECTO = os.path.join(ROOT, "RECIBO_INGESTA_B2B.json")


# ---------------------------------------------------------------------------
# Coordenadas: siempre exactas.
# ---------------------------------------------------------------------------


def _frac(valor, donde):
    """Entero, `"num/den"` o decimal -> Fraction. Los float se rechazan."""
    if isinstance(valor, bool):
        raise ValueError(f"{donde}: booleano no es una coordenada")
    if isinstance(valor, int):
        return Fraction(valor)
    if isinstance(valor, str):
        try:
            return Fraction(valor.strip())
        except (ValueError, ZeroDivisionError) as e:
            raise ValueError(f"{donde}: coordenada no exacta {valor!r} ({e})")
    raise ValueError(f"{donde}: se esperaba entero o texto exacto, no {valor!r}")


def _vertice_json(v, donde):
    if isinstance(v, dict):
        if "x" in v and "y" in v:
            return _frac(v["x"], donde + ".x"), _frac(v["y"], donde + ".y")
        if "punto" in v:
            v = v["punto"]
        else:
            raise ValueError(f"{donde}: vertice sin x/y ni punto")
    if not isinstance(v, (list, tuple)) or len(v) != 2:
        raise ValueError(f"{donde}: el vertice debe ser [x, y]")
    return _frac(v[0], donde + "[0]"), _frac(v[1], donde + "[1]")


def _constante_json(c):
    raise ValueError(f"constante JSON no exacta: {c}")


def _poligonos_json(obj):
    if isinstance(obj, dict):
        for clave in ("poligonos", "polygons"):
            if clave in obj:
                obj = obj[clave]
                break
        else:
            raise ValueError("JSON sin lista de poligonos (`poligonos`/`polygons`)")
    if not isinstance(obj, (list, tuple)):
        raise ValueError("la lista de poligonos no es una lista")
    poligonos = []
    for k, poly in enumerate(obj):
        if isinstance(poly, dict):
            for clave in ("vertices", "puntos", "points"):
                if clave in poly:
                    poly = poly[clave]
                    break
            else:
                raise ValueError(f"poligono {k}: sin vertices")
        if not isinstance(poly, (list, tuple)):
            raise ValueError(f"poligono {k}: los vertices no son una lista")
        poligonos.append([_vertice_json(v, f"poligono {k} vertice {i}")
                          for i, v in enumerate(poly)])
    return poligonos


# ---------------------------------------------------------------------------
# SVG: polygon, polyline y path absoluto.
# ---------------------------------------------------------------------------

_NUM = r"[-+]?(?:\d+\.\d*|\.\d+|\d+)(?:[eE][-+]?\d+)?"
_TOKEN = re.compile(r"([A-Za-z])|(" + _NUM + ")")
_ATRIBUTO = r"""\b{0}\s*=\s*(?:"([^"]*)"|'([^']*)')"""


def _atributo(cuerpo, nombre):
    m = re.search(_ATRIBUTO.format(nombre), cuerpo, re.I | re.S)
    if not m:
        return None
    return m.group(1) if m.group(1) is not None else m.group(2)


def _puntos(texto, donde):
    tokens = re.findall(_NUM, texto)
    if len(tokens) % 2:
        raise ValueError(f"{donde}: numero impar de coordenadas")
    return [(_frac(tokens[i], f"{donde}[{i}]"),
             _frac(tokens[i + 1], f"{donde}[{i + 1}]"))
            for i in range(0, len(tokens), 2)]


def _path(d, donde):
    """Subcaminos de un `path` con M/L/H/V/Z absolutos."""
    piezas = _TOKEN.findall(d)
    i = 0
    sub = []
    actual = None
    inicio = None
    primer_m = True
    while i < len(piezas):
        letra, num = piezas[i]
        if not letra:
            raise ValueError(f"{donde}: numero fuera de un comando")
        if letra != letra.upper():
            raise ValueError(f"{donde}: comando relativo {letra!r} no soportado")
        if letra not in "MLHVZ":
            raise ValueError(f"{donde}: comando {letra!r} no soportado")
        i += 1
        args = []
        while i < len(piezas) and not piezas[i][0]:
            args.append(_frac(piezas[i][1], f"{donde} argumento {i}"))
            i += 1
        if letra == "M":
            primer_m = True
        if letra == "Z":
            if args:
                raise ValueError(f"{donde}: Z con argumentos")
            if len(sub) >= 3:
                if len(sub) > 3 and sub[0] == sub[-1]:
                    sub.pop()
                yield sub
            sub = []
            actual = inicio
            continue
        if letra == "H":
            if actual is None or len(args) < 1:
                raise ValueError(f"{donde}: H sin punto actual")
            for a in args:
                actual = (a, actual[1])
                sub.append(actual)
        elif letra == "V":
            if actual is None or len(args) < 1:
                raise ValueError(f"{donde}: V sin punto actual")
            for a in args:
                actual = (actual[0], a)
                sub.append(actual)
        else:
            if len(args) < 2 or len(args) % 2:
                raise ValueError(f"{donde}: {letra} necesita pares x,y")
            for j in range(0, len(args), 2):
                p = (args[j], args[j + 1])
                if letra == "M" and primer_m:
                    if sub:
                        if len(sub) >= 3:
                            yield sub
                        sub = []
                    inicio = p
                    primer_m = False
                sub.append(p)
                actual = p
    if len(sub) >= 3:
        yield sub


def _poligonos_svg(texto):
    poligonos = []
    for m in re.finditer(r"<(polygon|polyline)\b([^>]*)>", texto, re.I | re.S):
        tag, cuerpo = m.group(1).lower(), m.group(2)
        if _atributo(cuerpo, "transform") is not None:
            raise ValueError(f"<{tag}>: atributo transform no soportado")
        pts = _atributo(cuerpo, "points")
        if pts is None:
            raise ValueError(f"<{tag}> sin atributo points")
        poly = _puntos(pts, f"<{tag}> points")
        if len(poly) < 3:
            raise ValueError(f"<{tag}> con menos de 3 puntos")
        poligonos.append(poly)
    for m in re.finditer(r"<path\b([^>]*)>", texto, re.I | re.S):
        cuerpo = m.group(1)
        if _atributo(cuerpo, "transform") is not None:
            raise ValueError("<path>: atributo transform no soportado")
        d = _atributo(cuerpo, "d")
        if d is None:
            raise ValueError("<path> sin atributo d")
        poligonos.extend(_path(d, "<path> d"))
    if not poligonos:
        raise ValueError("el SVG no contiene polygon, polyline ni path utilizables")
    return poligonos


# ---------------------------------------------------------------------------
# Normalizacion y codificacion Z[zeta12].
# ---------------------------------------------------------------------------


def _limpiar(poligonos):
    """Quita vertices repetidos consecutivos y el cierre implicito del anillo."""
    out = []
    for k, poly in enumerate(poligonos):
        puntos = []
        for p in poly:
            if not puntos or puntos[-1] != p:
                puntos.append(p)
        if len(puntos) > 1 and puntos[0] == puntos[-1]:
            puntos.pop()
        if len(puntos) < 3:
            raise ValueError(f"poligono {k}: menos de 3 vertices distintos")
        if _area_doble(puntos) == 0:
            raise ValueError(f"poligono {k}: area nula (degenerado)")
        out.append(puntos)
    if len(out) < 2:
        raise ValueError("hacen falta al menos 2 poligonos")
    return out


def _area_doble(puntos):
    a = Fraction(0)
    for i in range(len(puntos)):
        x0, y0 = puntos[i]
        x1, y1 = puntos[(i + 1) % len(puntos)]
        a += x0 * y1 - x1 * y0
    return a


def _lcm(a, b):
    return a * b // gcd(a, b) if a and b else 0


def escala_minima(poligonos):
    s = 1
    for poly in poligonos:
        for x, y in poly:
            s = _lcm(s, x.denominator)
            s = _lcm(s, y.denominator)
    return s


def codificar(poligonos, escala):
    """Puntos racionales de diseno -> `[a, b, c, d]` enteros de `Z[zeta12]`."""
    salida = []
    for k, poly in enumerate(poligonos):
        fila = []
        for x, y in poly:
            a = x * escala
            d = y * escala
            if a.denominator != 1 or d.denominator != 1:
                raise ValueError(
                    f"poligono {k}: la escala {escala} no hace entero ({x}, {y}); "
                    f"usa un multiplo de {escala_minima(poligonos)}")
            fila.append([int(a), 0, 0, int(d)])
        salida.append(fila)
    return salida


def preparar(formato, texto, escala=None):
    if formato == "json-vertices":
        crudo = json.loads(texto, parse_float=str, parse_constant=_constante_json)
        poligonos = _poligonos_json(crudo)
    elif formato == "svg":
        poligonos = _poligonos_svg(texto)
    else:
        raise ValueError(f"formato desconocido {formato!r}")
    poligonos = _limpiar(poligonos)
    minima = escala_minima(poligonos)
    if escala is None:
        escala = minima
    if not isinstance(escala, int) or isinstance(escala, bool) or escala <= 0:
        raise ValueError("la escala debe ser un entero positivo")
    if escala % minima:
        raise ValueError(f"la escala {escala} no es multiplo de {minima}")
    return poligonos, escala, codificar(poligonos, escala)


# ---------------------------------------------------------------------------
# Emision y verificacion.
# ---------------------------------------------------------------------------


def _layout(poligonos, escala, caso):
    recibo = V.sellar(V.calcular(poligonos, escala, caso))
    layout = {
        "caso": recibo["caso"],
        "escala": recibo["escala"],
        "esquema": recibo["esquema"],
        "n": recibo["n"],
        "poligonos": recibo["poligonos"],
        "vertices": recibo["vertices"],
    }
    return layout, recibo


def _texto(obj):
    return V.canonico(obj) + "\n"


def ingestar(ruta, formato, caso, escala, ruta_layout, ruta_recibo):
    with open(ruta, "r", encoding="utf-8") as fh:
        texto = fh.read()
    poligonos, escala, z = preparar(formato, texto, escala)
    layout, recibo = _layout(z, escala, caso)
    with open(ruta_layout, "w", encoding="utf-8") as fh:
        fh.write(_texto(layout))
    with open(ruta_recibo, "w", encoding="utf-8") as fh:
        fh.write(_texto(recibo))
    return poligonos, escala, layout, recibo


def verificar(ruta, formato, caso, escala, ruta_layout, ruta_recibo):
    with open(ruta, "r", encoding="utf-8") as fh:
        texto = fh.read()
    poligonos, escala, z = preparar(formato, texto, escala)
    layout, recibo = _layout(z, escala, caso)
    if not os.path.exists(ruta_layout):
        print(f"RC 1: falta {os.path.basename(ruta_layout)}")
        return 1
    if open(ruta_layout, encoding="utf-8").read() != _texto(layout):
        print(f"RC 1: {os.path.basename(ruta_layout)} no es el que produce la ingesta")
        return 1
    if not os.path.exists(ruta_recibo):
        print(f"RC 1: falta {os.path.basename(ruta_recibo)}")
        return 1
    if open(ruta_recibo, encoding="utf-8").read() != _texto(recibo):
        print(f"RC 1: {os.path.basename(ruta_recibo)} no es el que produce la ingesta")
        return 1
    if V.verificar(ruta_recibo) != 0:
        print("RC 1: el recibo no verifica")
        return 1
    return 0


def resumen(poligonos, escala, layout, recibo):
    r = recibo
    print(f"{'poligonos':24s}: {len(poligonos)}")
    print(f"{'vertices de diseno':24s}: {sum(len(p) for p in poligonos)}")
    print(f"{'escala':24s}: {escala}")
    print(f"{'vertices Z[zeta12]':24s}: {r['vertices']}")
    print(f"{'pares ordenados':24s}: {r['pares_ordenados']}")
    print(f"{'clasificacion':24s}: {r['conteo']}")
    print(f"{'veredicto':24s}: {r['veredicto']}")
    print(f"{'sha256 recibo':24s}: {r['sha256']}")


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--formato", choices=FORMATOS, required=True)
    ap.add_argument("--entrada", required=True)
    ap.add_argument("--caso", default=None)
    ap.add_argument("--escala", type=int, default=None)
    ap.add_argument("--salida", default=LAYOUT_POR_DEFECTO)
    ap.add_argument("--recibo", default=RECIBO_POR_DEFECTO)
    ap.add_argument("--verificar", action="store_true")
    a = ap.parse_args(argv)
    caso = a.caso or os.path.splitext(os.path.basename(a.entrada))[0]
    try:
        if a.verificar:
            rc = verificar(a.entrada, a.formato, caso, a.escala, a.salida, a.recibo)
            if rc == 0:
                print("RC 0")
            return rc
        poligonos, escala, layout, recibo = ingestar(
            a.entrada, a.formato, caso, a.escala, a.salida, a.recibo)
    except (ValueError, OSError) as e:
        print(f"RC 1: {e}")
        return 1
    resumen(poligonos, escala, layout, recibo)
    print(f"escrito: {os.path.basename(a.salida)}, {os.path.basename(a.recibo)}")
    if recibo["veredicto"] != "SIN_COLISION":
        print("RC 1: el dibujo tiene colisiones; el layout no es utilizable")
        return 1
    print("RC 0")
    return 0


if __name__ == "__main__":
    sys.exit(main())
