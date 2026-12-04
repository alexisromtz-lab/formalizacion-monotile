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

Paquete B2B autonomo. `--paquete-b2b --entrada LAYOUT.json --salida-dir DIR`
toma un layout `b2b-layout-v1` ya codificado (o su recibo), recalcula la
geometria desde `poligonos` y `escala`, y escribe exactamente cuatro ficheros:
`recibo_layout.json`, `verificar_geometria_b2b.py` (copia autonomada, sin
imports internos), `DICTAMEN_GEOMETRICO.md` y `MANIFIESTO_SHA256.txt`. El
paquete no contiene rutas absolutas ni marcas de tiempo: dos ejecuciones
producen bytes identicos. RC 0 si el veredicto es `SIN_COLISION`; el paquete se
escribe igualmente cuando hay colision, con RC 1.

Con `--holgura-minima NUM/DEN` el veredicto puede ser `HOLGURA_INSUFICIENTE`
(tambien RC 1). Con `--comparar-contra BASE.json` el paquete pasa a cinco
ficheros: anade `comparacion_revisiones.json` (`b2b-comparacion-v1`) y una
seccion de diff al dictamen; el manifiesto se recalcula.
"""
import argparse
import hashlib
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
PAQUETE = (
    ("recibo_layout.json", None),
    ("verificar_geometria_b2b.py", "verificar_geometria_b2b.py"),
    ("DICTAMEN_GEOMETRICO.md", None),
    ("MANIFIESTO_SHA256.txt", None),
)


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


def _layout(poligonos, escala, caso, holgura_minima=None, topologia=False):
    recibo = V.sellar(V.calcular(poligonos, escala, caso, None, holgura_minima,
                                 topologia))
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


def ingestar(ruta, formato, caso, escala, ruta_layout, ruta_recibo,
             holgura_minima=None, topologia=False):
    with open(ruta, "r", encoding="utf-8") as fh:
        texto = fh.read()
    poligonos, escala, z = preparar(formato, texto, escala)
    layout, recibo = _layout(z, escala, caso, holgura_minima, topologia)
    with open(ruta_layout, "w", encoding="utf-8") as fh:
        fh.write(_texto(layout))
    with open(ruta_recibo, "w", encoding="utf-8") as fh:
        fh.write(_texto(recibo))
    return poligonos, escala, layout, recibo


def verificar(ruta, formato, caso, escala, ruta_layout, ruta_recibo,
              holgura_minima=None, topologia=False):
    with open(ruta, "r", encoding="utf-8") as fh:
        texto = fh.read()
    poligonos, escala, z = preparar(formato, texto, escala)
    layout, recibo = _layout(z, escala, caso, holgura_minima, topologia)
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
    if r.get("holgura_minima") is not None:
        print(f"{'holgura minima':24s}: {r['holgura_minima'][0]}/"
              f"{r['holgura_minima'][1]}")
        print(f"{'holgura2 (diseno)':24s}: {r['holgura2']}")
    print(f"{'veredicto':24s}: {r['veredicto']}")
    print(f"{'sha256 recibo':24s}: {r['sha256']}")


# ---------------------------------------------------------------------------
# Paquete B2B autonomo: recibo + verificador + dictamen + manifiesto.
# ---------------------------------------------------------------------------


def _leer_una_linea(ruta):
    with open(ruta, "r", encoding="utf-8") as fh:
        texto = fh.read().strip()
    if "\n" in texto:
        raise ValueError("el layout debe ser una sola linea JSON")
    return texto


def _comparacion_md(c):
    base, nuevo = c["base"], c["nuevo"]
    lineas = [
        "## Comparacion con la revision base",
        "",
        f"- base: `{base['caso']}` (huella `{base['sha256_layout']}`)",
        f"- revision: `{nuevo['caso']}` (huella `{nuevo['sha256_layout']}`)",
        f"- poligonos: {c['n']} en ambas revisiones",
        f"- cambios exactos: {len(c['cambios'])} {c['cambios']}",
        f"- area doblada (diseno): base {base['area2']}, revision {nuevo['area2']}",
        f"- veredictos: base `{base['veredicto']}`, revision `{nuevo['veredicto']}`",
    ]
    if c.get("holgura_minima") is not None:
        lineas.append(
            f"- holgura minima {c['holgura_minima'][0]}/{c['holgura_minima'][1]}: "
            f"base {base['holgura2']}, revision {nuevo['holgura2']}")
    lineas += [
        "",
        "Un cambio es un indice cuya lista de vertices difiere exactamente; el",
        "diff es reproducible desde `comparacion_revisiones.json`, que embebe",
        "las dos revisiones completas.",
        "",
    ]
    return lineas


def _dictamen(recibo, comparacion=None):
    """Markdown deterministico: sin rutas, sin reloj, sin `float`."""
    c = recibo["conteo"]
    ar = recibo["aristas"]
    lineas = [
        "# Dictamen geometrico B2B",
        "",
        "Este paquete es autonomo: no importa codigo del repositorio que lo",
        "genero, no usa red y no usa coma flotante. Todo se recalcula desde",
        "`recibo_layout.json` con aritmetica entera exacta en `Z[zeta12]` y",
        "`Fraction` sobre `Q(sqrt3)`.",
        "",
        "## Identidad del layout",
        "",
        f"- caso: `{recibo['caso']}`",
        f"- esquema: `{recibo['esquema']}`",
        f"- poligonos: {recibo['n']}",
        f"- vertices: {recibo['vertices']}",
        f"- escala entera: {recibo['escala']}",
        f"- pares ordenados: {recibo['pares_ordenados']}",
        "",
        "## Veredicto",
        "",
        f"**{recibo['veredicto']}**",
        "",
        f"- `SIN_SOLAPE`: {c['SIN_SOLAPE']}",
        f"- `COLISION_INTERIOR`: {c['COLISION_INTERIOR']}",
    ]
    if recibo.get("holgura_minima") is not None:
        lineas += [
            "",
            f"Holgura minima exigida: `{recibo['holgura_minima'][0]}/"
            f"{recibo['holgura_minima'][1]}` (unidades de diseno). Distancia",
            f"minima exacta al cuadrado entre fronteras: `{recibo['holgura2']}`",
            "en `Q(sqrt3)`. `HOLGURA_INSUFICIENTE` no es colision: las fichas",
            "no se solapan pero su separacion es menor que el minimo exigido",
            "(un contacto de frontera da holgura 0).",
        ]
    lineas += [
        "",
        "## Auditoria de aristas",
        "",
        f"- parejas de aristas: {ar['pares']}",
        f"- podadas por la primera sombra: {ar['poda_proj1']}",
        f"- podadas por la doble sombra: {ar['poda_num']}",
        f"- contactos exactos: {ar['contactos']}",
        "",
        "Un contacto de aristas es un contacto de frontera: no es colision. El",
        "veredicto `SIN_COLISION` no afirma que el layout sea un embaldosado",
        "edge-to-edge ni que las fichas no floten; solo que ninguna pareja",
        "incurre en las cuatro clausulas de colision del esquema.",
        "",
        "## Clausulas verificadas",
        "",
        "1. cajas de vertices disjuntas;",
        "2. cruce propio de aristas;",
        "3. borde colineal del mismo lado con tramo positivo;",
        "4. vertice o punto interior estrictamente dentro del otro poligono.",
        "",
        "Queda fuera del contrato la monotonia del area (teorema de Jordan): la",
        "no-contencion se certifica punto a punto con los testigos anteriores,",
        "no por area. Un consumidor que necesite interiores metricamente",
        "disjuntos para poligonos no convexos debe anadir esa prueba.",
        "",
    ]
    if comparacion is not None:
        lineas += _comparacion_md(comparacion)
    lineas += [
        "## Reproducir",
        "",
        "```",
        "python3 -B verificar_geometria_b2b.py recibo_layout.json",
        "python3 -B verificar_geometria_b2b.py --layout recibo_layout.json",
    ]
    if recibo.get("holgura_minima") is not None:
        h = recibo["holgura_minima"]
        lineas.append(
            f"python3 -B verificar_geometria_b2b.py --layout recibo_layout.json "
            f"--holgura-minima {h[0]}/{h[1]}")
    if comparacion is not None:
        lineas.append(
            "python3 -B verificar_geometria_b2b.py comparacion_revisiones.json")
    lineas += [
        "```",
        "",
        "## Sello",
        "",
        f"- `sha256` del recibo: `{recibo['sha256']}`",
    ]
    if comparacion is not None:
        lineas.append(f"- `sha256` del diff: `{comparacion['sha256']}`")
    lineas += [
        "- manifiesto: `MANIFIESTO_SHA256.txt`",
        "",
    ]
    return "\n".join(lineas)


def _manifiesto(salida_dir, nombres):
    lineas = []
    for nombre in sorted(nombres):
        with open(os.path.join(salida_dir, nombre), "rb") as fh:
            h = hashlib.sha256(fh.read()).hexdigest()
        lineas.append(f"{h}  {nombre}")
    return "\n".join(lineas) + "\n"


NOMBRE_COMPARACION = "comparacion_revisiones.json"


def paquete_b2b(entrada, salida_dir, caso=None, holgura_minima=None,
                comparar_contra=None, topologia=False):
    """Escribe el paquete autonomo. Devuelve (recibo, rutas).

    Con `comparar_contra` anade `comparacion_revisiones.json`, un recibo
    `b2b-comparacion-v1` que embebe las dos revisiones completas: un tercero
    puede recalcular el diff y los veredictos sin tener el fichero base.
    """
    texto = _leer_una_linea(entrada)
    try:
        obj = json.loads(texto)
    except ValueError as e:
        raise ValueError(f"layout JSON invalido ({e})")
    if not isinstance(obj, dict):
        raise ValueError("el layout debe ser un objeto JSON")
    if obj.get("esquema") not in (None, ESQUEMA):
        raise ValueError(f"esquema no soportado: {obj.get('esquema')!r}")
    sha = obj.get("sha256")
    if sha is not None:
        sin_sello = dict(obj)
        sin_sello.pop("sha256")
        if sha != hashlib.sha256(V.canonico(sin_sello).encode("utf-8")).hexdigest():
            raise ValueError("el sha256 de la entrada no coincide con su contenido")
    nombre = caso or obj.get("caso") or "layout"
    recibo = V.sellar(V.calcular(obj.get("poligonos"), obj.get("escala"),
                                 nombre, obj.get("testigo"), holgura_minima,
                                 topologia))
    comparacion = None
    if comparar_contra is not None:
        base = V.cargar_layout(comparar_contra)
        nuevo = {"caso": nombre, "escala": obj.get("escala"),
                 "poligonos": obj.get("poligonos")}
        comparacion = V.sellar(V.calcular_comparacion(base, nuevo,
                                                      holgura_minima))
    os.makedirs(salida_dir, exist_ok=True)
    rutas = {}
    for nombre_fichero, copia in PAQUETE:
        ruta = os.path.join(salida_dir, nombre_fichero)
        if copia is None:
            if nombre_fichero == "recibo_layout.json":
                contenido = V.canonico(recibo) + "\n"
            elif nombre_fichero == "DICTAMEN_GEOMETRICO.md":
                contenido = _dictamen(recibo, comparacion)
            else:
                contenido = None
        else:
            with open(os.path.join(HERE, copia), "r", encoding="utf-8") as fh:
                contenido = fh.read()
        if contenido is not None:
            with open(ruta, "w", encoding="utf-8") as fh:
                fh.write(contenido)
        rutas[nombre_fichero] = ruta
    if comparacion is not None:
        ruta = os.path.join(salida_dir, NOMBRE_COMPARACION)
        with open(ruta, "w", encoding="utf-8") as fh:
            fh.write(V.canonico(comparacion) + "\n")
        rutas[NOMBRE_COMPARACION] = ruta
    nombres = ["recibo_layout.json", "verificar_geometria_b2b.py",
               "DICTAMEN_GEOMETRICO.md"]
    if comparacion is not None:
        nombres.append(NOMBRE_COMPARACION)
    manifiesto = _manifiesto(salida_dir, nombres)
    with open(rutas["MANIFIESTO_SHA256.txt"], "w", encoding="utf-8") as fh:
        fh.write(manifiesto)
    return recibo, rutas


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--formato", choices=FORMATOS)
    ap.add_argument("--entrada", required=True)
    ap.add_argument("--caso", default=None)
    ap.add_argument("--escala", type=int, default=None)
    ap.add_argument("--salida", default=LAYOUT_POR_DEFECTO)
    ap.add_argument("--recibo", default=RECIBO_POR_DEFECTO)
    ap.add_argument("--paquete-b2b", action="store_true")
    ap.add_argument("--salida-dir", default=None)
    ap.add_argument("--verificar", action="store_true")
    ap.add_argument("--holgura-minima", default=None, metavar="NUM/DEN")
    ap.add_argument("--comparar-contra", default=None, metavar="BASE.json")
    ap.add_argument("--topologia", action="store_true")
    a = ap.parse_args(argv)
    try:
        hm = (None if a.holgura_minima is None
              else V.holgura_desde_texto(a.holgura_minima))
    except ValueError as e:
        print(f"RC 1: {e}")
        return 1
    if a.paquete_b2b:
        if not a.salida_dir:
            print("RC 1: --paquete-b2b requiere --salida-dir")
            return 1
        if a.verificar:
            print("RC 1: --paquete-b2b no combina con --verificar")
            return 1
        try:
            recibo, rutas = paquete_b2b(a.entrada, a.salida_dir, a.caso, hm,
                                        a.comparar_contra, a.topologia)
        except (ValueError, OSError) as e:
            print(f"RC 1: {e}")
            return 1
        print(f"{'caso':24s}: {recibo['caso']}")
        print(f"{'poligonos':24s}: {recibo['n']}")
        print(f"{'pares ordenados':24s}: {recibo['pares_ordenados']}")
        if recibo.get("holgura_minima") is not None:
            print(f"{'holgura minima':24s}: {recibo['holgura_minima'][0]}/"
                  f"{recibo['holgura_minima'][1]}")
            print(f"{'holgura2 (diseno)':24s}: {recibo['holgura2']}")
        print(f"{'veredicto':24s}: {recibo['veredicto']}")
        print(f"{'sha256 recibo':24s}: {recibo['sha256']}")
        if NOMBRE_COMPARACION in rutas:
            with open(rutas[NOMBRE_COMPARACION], encoding="utf-8") as fh:
                c = json.loads(fh.read())
            print(f"{'comparacion':24s}: {len(c['cambios'])} cambios "
                  f"{c['cambios']} ({c['base']['caso']} -> "
                  f"{c['nuevo']['caso']})")
            print(f"{'sha256 diff':24s}: {c['sha256']}")
        print("escrito: " + ", ".join(sorted(rutas)))
        if recibo["veredicto"] == "COLISION_DETECTADA":
            print("RC 1: el layout tiene colisiones; el dictamen lo declara")
            return 1
        if recibo["veredicto"] == "HOLGURA_INSUFICIENTE":
            print("RC 1: el layout no alcanza la holgura minima; el dictamen lo declara")
            return 1
        print("RC 0")
        return 0
    if not a.formato:
        print("RC 1: hace falta --formato o --paquete-b2b")
        return 1
    if a.verificar and a.comparar_contra is not None:
        print("RC 1: --comparar-contra no combina con --verificar")
        return 1
    caso = a.caso or os.path.splitext(os.path.basename(a.entrada))[0]
    try:
        if a.verificar:
            rc = verificar(a.entrada, a.formato, caso, a.escala, a.salida,
                           a.recibo, hm, a.topologia)
            if rc == 0:
                print("RC 0")
            return rc
        poligonos, escala, layout, recibo = ingestar(
            a.entrada, a.formato, caso, a.escala, a.salida, a.recibo, hm,
            a.topologia)
    except (ValueError, OSError) as e:
        print(f"RC 1: {e}")
        return 1
    resumen(poligonos, escala, layout, recibo)
    print(f"escrito: {os.path.basename(a.salida)}, {os.path.basename(a.recibo)}")
    if a.comparar_contra is not None:
        try:
            base = V.cargar_layout(a.comparar_contra)
            c = V.calcular_comparacion(
                base, {"caso": caso, "escala": escala,
                       "poligonos": layout["poligonos"]}, hm)
        except (ValueError, KeyError, TypeError, OSError) as e:
            print(f"RC 1: comparacion invalida ({e})")
            return 1
        print(f"{'comparacion':24s}: {len(c['cambios'])} cambios {c['cambios']} "
              f"({c['base']['caso']} -> {c['nuevo']['caso']})")
    if recibo["veredicto"] == "COLISION_DETECTADA":
        print("RC 1: el dibujo tiene colisiones; el layout no es utilizable")
        return 1
    if recibo["veredicto"] == "HOLGURA_INSUFICIENTE":
        print("RC 1: el dibujo no alcanza la holgura minima")
        return 1
    print("RC 0")
    return 0


if __name__ == "__main__":
    sys.exit(main())
