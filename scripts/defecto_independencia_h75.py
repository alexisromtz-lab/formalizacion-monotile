#!/usr/bin/env python3
"""Defecto de independencia del conjunto resonante (H75).

  python3 -B scripts/defecto_independencia_h75.py --verificar
  python3 -B scripts/defecto_independencia_h75.py --emitir-publicacion
  python3 -B scripts/defecto_independencia_h75.py --auditar-publicacion

Por que existe
--------------
H74 describio el conjunto resonante como `M({m_p})`, `m_p = lcm(p, alpha_p)`,
y contrasto la densidad de Sanna--Tron `sum_d mu(d)/m_d` con el censo exacto.
El producto ingenuo `prod_p (1 - 1/m_p)` fallo por `0.129714`.  Aqui se mide
exactamente de donde sale esa diferencia.

La identidad
------------
Para cualquier conjunto finito de primos, la densidad del complemento es la
esperanza de `prod_p (1 - 1_{m_p | n})`.  Si los sucesos fueran independientes
valdria `prod_p (1 - 1/m_p)`.  El defecto de cada interseccion es

    prod_{p in T} m_p / lcm_{p in T} m_p = producto / lcm,

y para dos enteros la identidad `gcd * lcm = a * b` lo reduce a

    a * b / lcm(a, b) = gcd(a, b).

No hay defecto syss los dos enteros son coprimos.  El par `{m_2, m_3} = {6, 6}`
tiene defecto `6`, el maximo posible; pero el defecto reaparece fuera de
`{2, 3}`: `gcd(m_5, m_11) = 5`, `gcd(m_7, m_13) = 7`.  Por eso ninguna
correccion finita sobre `{2, 3}` convierte el producto en identidad.

Lo que NO se prueba aqui
------------------------
La densidad de Sanna--Tron sigue siendo literatura (`arXiv:1705.01805`); se
mide su suma parcial.  La conectividad del grafo de colisiones se mide hasta
`p <= 5000`; no se demuestra que sea infinita.  El kernel prueba el defecto
por pares, no la serie completa.
"""

import hashlib
import json
import math
import sys
from fractions import Fraction

ESQUEMA = "defecto-independencia-h75-v1"
EVIDENCIA = "EVIDENCIA_DEFECTO_INDEPENDENCIA_H75.json"
PUBLICACION = "PUBLICACION_H75.json"
ARCHIVOS_PUBLICACION_H75 = (
    "FormalizacionMonotile/Topologia/DefectoIndependenciaH75.lean",
    "FormalizacionMonotile/Topologia/CriterioRangoResonanciaH74.lean",
    "FormalizacionMonotile/Topologia/ResonanciaCompuestaH73.lean",
    "FormalizacionMonotile/Topologia/RangoAparicionH72.lean",
    "FormalizacionMonotile/Topologia/Antiprisma2AdicoH71.lean",
    "FormalizacionMonotile/Topologia/LeyTresSumandosAntiprismaH66.lean",
    "FormalizacionMonotile.lean",
    "scripts/defecto_independencia_h75.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
)

MAX = 1000000          # techo del censo denso
P_COLISION = 5000      # primos del grafo de colisiones
D_TRON = 5000          # truncacion de la serie de Sanna--Tron
K_EXACTO = 12          # primos de la identidad finita exacta (2^12 subconjuntos)
CENSO_NUM = 372588     # censo exacto en MAX
CENSO_DEN = 1000000
BASE30 = 333333        # multiplos de 5 o de 6 en n <= MAX
RESIDUAL = 39255       # resonantes que no son multiplos de 5 ni de 6
M_P = {2: 6, 3: 6, 5: 5, 7: 28, 11: 55, 13: 91, 17: 153, 19: 171}
OMEGA_2000 = {1: 4, 2: 194, 3: 464, 4: 81}


# --- 0. Aritmetica exacta --------------------------------------------


def criba(n):
    spf = list(range(n + 1))
    i = 2
    while i * i <= n:
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    return spf


def divisores(n, spf):
    ds = [1]
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds


def fib_mod(k, m):
    a, b = 0, 1
    for bit in bin(k)[2:]:
        c = a * ((2 * b - a) % m) % m
        d = (a * a + b * b) % m
        if bit == "1":
            a, b = d, (c + d) % m
        else:
            a, b = c, d
    return a


def zeta(p, spf):
    if p == 2:
        return 3
    if p == 3:
        return 4
    if p == 5:
        return 5
    cand = []
    for n in (p - 1, p + 1):
        for d in divisores(n, spf):
            if fib_mod(d, p) == 0:
                cand.append(d)
    return min(cand)


def alpha(p, spf):
    z = zeta(p, spf)
    return z // math.gcd(z, 2)


def m_de(p, a):
    return p * a // math.gcd(p, a)


def mobius(n, spf):
    k = 0
    while n > 1:
        p = spf[n]
        n //= p
        if n % p == 0:
            return 0
        k += 1
    return -1 if k % 2 else 1


def factores_distintos(n, spf):
    res = []
    while n > 1:
        p = spf[n]
        res.append(p)
        while n % p == 0:
            n //= p
    return res


def decimal_racional(num, den, digitos=9):
    """Parte entera y `digitos` decimales de `num/den`, por division entera."""
    if den < 0:
        num, den = -num, -den
    signo = "-" if num < 0 else ""
    num = abs(num)
    escala = 10 ** digitos
    v = (num * escala) // den
    return "%s%d.%0*d" % (signo, v // escala, digitos, v % escala)


class Fallas:
    def __init__(self, tope=200):
        self.total = 0
        self.lista = []
        self.tope = tope

    def add(self, etiqueta, *detalle):
        self.total += 1
        if len(self.lista) < self.tope:
            self.lista.append([etiqueta, *detalle])

    def json(self):
        return {"total": self.total, "primeros": self.lista}


class Auditor:
    def __init__(self):
        self.comprobaciones = 0
        self.fallas = Fallas()

    def exigir(self, cond, etiqueta, *detalle):
        self.comprobaciones += 1
        if not cond:
            self.fallas.add(etiqueta, *detalle)

    def absorber(self, otro):
        self.comprobaciones += otro.comprobaciones
        self.fallas.total += otro.fallas.total
        for item in otro.fallas.lista:
            if len(self.fallas.lista) < self.fallas.tope:
                self.fallas.lista.append(list(item))


# --- 1. El defecto por pares -----------------------------------------


def defecto_por_pares():
    """`a * b / lcm(a,b) = gcd(a,b)`, y vale 1 syss coprimos."""
    aud = Auditor()
    tope = 200
    for a in range(1, tope + 1):
        for b in range(1, tope + 1):
            l = a * b // math.gcd(a, b)
            d = a * b // l
            aud.exigir(d == math.gcd(a, b), "defecto_gcd", a, b, d)
            aud.exigir((d == 1) == (math.gcd(a, b) == 1),
                       "defecto_coprimo", a, b, d)
    return {"aud": aud, "tope": tope, "pares": tope * tope}


# --- 2. La identidad finita exacta -----------------------------------


def identidad_finita(alfa, primos):
    """Para los primeros `K` primos, `sum mu/m_d = sum mu/lcm + defecto`,
    donde `defecto = sum mu (producto/lcm - 1)/producto`."""
    aud = Auditor()
    salida = []
    for k in range(1, K_EXACTO + 1):
        ps = primos[:k]
        ms = [m_de(p, alfa[p]) for p in ps]
        prod = Fraction(1)
        for m in ms:
            prod *= Fraction(m - 1, m)
        tron = Fraction(0)
        defecto = Fraction(0)
        for sub in range(1 << k):
            elegidos = [i for i in range(k) if (sub >> i) & 1]
            signo = -1 if len(elegidos) % 2 else 1
            l = 1
            pr = 1
            for i in elegidos:
                l = l * ms[i] // math.gcd(l, ms[i])
                pr *= ms[i]
            tron += Fraction(signo, l)
            aud.exigir(pr % l == 0, "defecto_entero", k, sub)
            defecto += Fraction(signo * (pr // l - 1), pr)
        aud.exigir(tron - prod == defecto, "identidad_defecto", k,
                   tron - prod, defecto)
        salida.append({
            "k": k,
            "prod": decimal_racional(prod.numerator, prod.denominator),
            "tron": decimal_racional(tron.numerator, tron.denominator),
            "defecto": decimal_racional(defecto.numerator, defecto.denominator),
            "subconjuntos": 1 << k,
        })
    return {"aud": aud, "K": K_EXACTO, "filas": salida}


# --- 3. El grafo de colisiones ---------------------------------------


def grafo_colisiones(alfa, primos):
    """Componentes conexas del grafo `gcd(m_p, m_q) > 1` hasta `P_COLISION`."""
    aud = Auditor()
    ps = [p for p in primos if p <= P_COLISION]
    ms = {p: m_de(p, alfa[p]) for p in ps}
    # factorizar m_p por division con la lista de primos
    def factores(m):
        res = []
        x = m
        for q in primos:
            if q * q > x:
                break
            if x % q == 0:
                res.append(q)
                while x % q == 0:
                    x //= q
        if x > 1:
            res.append(x)
        return res
    fac = {p: factores(ms[p]) for p in ps}
    padre = {p: p for p in ps}

    def find(x):
        while padre[x] != x:
            padre[x] = padre[padre[x]]
            x = padre[x]
        return x

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            padre[ra] = rb

    por_factor = {}
    for p in ps:
        for r in fac[p]:
            por_factor.setdefault(r, []).append(p)
    for r, lista in por_factor.items():
        for p in lista[1:]:
            union(lista[0], p)
    comp = {}
    for p in ps:
        comp.setdefault(find(p), []).append(p)
    tamanos = sorted((len(v) for v in comp.values()), reverse=True)
    aislados = sum(1 for v in comp.values() if len(v) == 1)
    # pares en colision
    colisiones = 0
    sin_23 = 0
    for i, p in enumerate(ps):
        for q in ps[i + 1:]:
            if math.gcd(ms[p], ms[q]) > 1:
                colisiones += 1
                if p >= 5 and q >= 5:
                    sin_23 += 1
    aud.exigir(len(comp) == 1, "grafo_conexo", len(comp))
    aud.exigir(aislados == 0, "grafo_sin_aislados", aislados)
    aud.exigir(colisiones > 0, "grafo_colisiones", colisiones)
    aud.exigir(sin_23 > 0, "grafo_colisiones_sin_23", sin_23)
    return {
        "aud": aud, "P": P_COLISION, "primos": len(ps),
        "componentes": len(comp), "tamanos": tamanos[:10],
        "aislados": aislados, "colisiones": colisiones,
        "colisiones_sin_2_3": sin_23,
        "muestra": [
            [p, q, ms[p], ms[q], math.gcd(ms[p], ms[q])]
            for p, q in [(2, 3), (5, 11), (7, 13), (2, 17)]
        ],
    }


# --- 4. El defecto por enteros libres de cuadrados -------------------


def defecto_libres(alfa, primos, spf):
    """`D(d) = prod_{p|d} m_p / lcm_{p|d} m_p` para `d <= D_TRON`."""
    aud = Auditor()
    ms = {p: m_de(p, alfa[p]) for p in primos if p <= D_TRON}
    libres = [d for d in range(1, D_TRON + 1) if mobius(d, spf) != 0]
    con_defecto = []
    maximo = None
    for d in libres:
        l = 1
        pr = 1
        for p in factores_distintos(d, spf):
            l = l * ms[p] // math.gcd(l, ms[p])
            pr *= ms[p]
        aud.exigir(pr % l == 0, "defecto_divisible", d)
        dd = pr // l
        if dd > 1:
            con_defecto.append([d, pr, l, dd])
            if maximo is None or dd > maximo[3]:
                maximo = [d, pr, l, dd]
    aud.exigir(len(con_defecto) > 0, "defecto_presente", len(con_defecto))
    return {
        "aud": aud, "D": D_TRON, "libres": len(libres),
        "con_defecto": len(con_defecto),
        "primeros": con_defecto[:10],
        "maximo": maximo,
    }


# --- 5. Las sumas parciales ------------------------------------------


def sumas_parciales(alfa, primos, spf):
    """Suma exacta de Sanna--Tron y su contraste con el producto."""
    aud = Auditor()
    ms = {p: m_de(p, alfa[p]) for p in primos if p <= D_TRON}
    libres = [d for d in range(1, D_TRON + 1) if mobius(d, spf) != 0]
    S_m = Fraction(0)
    S_p = Fraction(0)
    defecto = Fraction(0)
    for d in libres:
        mu = mobius(d, spf)
        l = 1
        pr = 1
        for p in factores_distintos(d, spf):
            l = l * ms[p] // math.gcd(l, ms[p])
            pr *= ms[p]
        S_m += Fraction(mu, l)
        S_p += Fraction(mu, pr)
        defecto += Fraction(mu * (pr // l - 1), pr)
    aud.exigir(S_m - S_p == defecto, "defecto_suma", S_m - S_p, defecto)
    # producto completo sobre los primos <= D_TRON
    prod = Fraction(1)
    for p in primos:
        if p > D_TRON:
            break
        m = ms[p]
        prod *= Fraction(m - 1, m)
    uno_menos = 1 - prod
    dif = uno_menos - Fraction(CENSO_NUM, CENSO_DEN)
    refutada = dif > Fraction(1, 10)
    aud.exigir(refutada, "independencia_refutada", dif)
    # defecto del par {2,3} aislado: solo d = 6 aporta, 5/36
    defecto_23 = Fraction(5, 36)
    resto = defecto - defecto_23
    aud.exigir(resto != 0, "defecto_no_finito", resto)
    # d = 6 es el unico libre <= D con radical dentro de {2,3} y defecto > 1
    cuenta_23 = 0
    for d in libres:
        fac = set(factores_distintos(d, spf))
        if fac <= {2, 3} and fac:
            l = 1
            pr = 1
            for p in fac:
                l = l * ms[p] // math.gcd(l, ms[p])
                pr *= ms[p]
            if pr // l > 1:
                cuenta_23 += 1
    aud.exigir(cuenta_23 == 1, "defecto_solo_23", cuenta_23)
    return {
        "aud": aud, "D": D_TRON,
        "S_m": decimal_racional(S_m.numerator, S_m.denominator),
        "S_p": decimal_racional(S_p.numerator, S_p.denominator),
        "defecto": decimal_racional(defecto.numerator, defecto.denominator),
        "prod": decimal_racional(prod.numerator, prod.denominator),
        "uno_menos_prod": decimal_racional(uno_menos.numerator,
                                           uno_menos.denominator),
        "censo": decimal_racional(CENSO_NUM, CENSO_DEN),
        "dif": decimal_racional(dif.numerator, dif.denominator),
        "refutada": refutada,
        "defecto_23": decimal_racional(5, 36),
        "resto": decimal_racional(resto.numerator, resto.denominator),
        "digitos_den": len(str(S_m.denominator)),
    }


# --- 6. La base modulo 30 y los censos -------------------------------


def base30(alfa, primos, spf):
    """Descomposicion `M({5,6})` mas residuo, y censo por clase modulo 30."""
    aud = Auditor()
    # censo denso por marcado de los m_p (aplica H74, ya teorema)
    marca = bytearray(MAX + 1)
    for p in primos:
        m = m_de(p, alfa[p])
        if m <= MAX:
            marca[m::m] = bytearray([1]) * len(range(m, MAX + 1, m))
    base = [n for n in range(1, MAX + 1)
            if n % 5 == 0 or n % 6 == 0]
    total = 0
    residual = []
    clases = {}
    clases_res = {}
    for n in range(1, MAX + 1):
        if not marca[n]:
            continue
        total += 1
        r = n % 30
        clases[r] = clases.get(r, 0) + 1
        if not (n % 5 == 0 or n % 6 == 0):
            residual.append(n)
            clases_res[r] = clases_res.get(r, 0) + 1
    aud.exigir(len(base) == BASE30, "base30_conteo", len(base))
    aud.exigir(total == CENSO_NUM, "base30_censo", total)
    aud.exigir(len(residual) == RESIDUAL, "base30_residual", len(residual))
    aud.exigir(len(base) + len(residual) == total, "base30_suma")
    aud.exigir(total - len(residual) == BASE30, "base30_identidad")
    # n <= 100
    r100 = [n for n in range(1, 101) if marca[n]
            and not (n % 5 == 0 or n % 6 == 0)]
    b100 = sum(1 for n in range(1, 101) if n % 5 == 0 or n % 6 == 0)
    t100 = sum(1 for n in range(1, 101) if marca[n])
    aud.exigir(b100 == 33, "cien_base", b100)
    aud.exigir(r100 == [28, 56, 91], "cien_residual", r100)
    aud.exigir(t100 == 36, "cien_total", t100)
    aud.exigir(b100 + len(r100) == t100, "cien_descompone")
    return {
        "aud": aud, "MAX": MAX, "base": len(base), "residual": len(residual),
        "total": total, "clases": {str(k): v for k, v in sorted(clases.items())},
        "residual_clases": {str(k): v for k, v in sorted(clases_res.items())},
        "cien": {"base": b100, "residual": r100, "total": t100},
    }


def distribucion_omega(alfa, primos, spf):
    """`omega(n)` de los resonantes `n <= 2000`: reproduce el censo de H73."""
    aud = Auditor()
    marca = bytearray(2001)
    for p in primos:
        m = m_de(p, alfa[p])
        if m <= 2000:
            marca[m::m] = bytearray([1]) * len(range(m, 2001, m))
    om = {}
    for n in range(1, 2001):
        if marca[n]:
            k = len(factores_distintos(n, spf))
            om[k] = om.get(k, 0) + 1
    aud.exigir(om == OMEGA_2000, "omega_2000", om)
    return {"aud": aud, "por_omega": {str(k): v for k, v in sorted(om.items())}}


# --- 7. Evidencia ----------------------------------------------------


def auditar():
    spf = criba(MAX)
    primos = [p for p in range(2, MAX + 1) if spf[p] == p]
    alfa = {p: alpha(p, spf) for p in primos}
    aud = Auditor()
    pares = defecto_por_pares()
    finita = identidad_finita(alfa, primos)
    grafo = grafo_colisiones(alfa, primos)
    libres = defecto_libres(alfa, primos, spf)
    sumas = sumas_parciales(alfa, primos, spf)
    base = base30(alfa, primos, spf)
    omega = distribucion_omega(alfa, primos, spf)
    for bloque in (pares, finita, grafo, libres, sumas, base, omega):
        aud.absorber(bloque["aud"])
    veredicto = "CONFIRMADA" if aud.fallas.total == 0 else "REFUTADA"
    alcances = [
        "defecto por pares: teorema de kernel, todo a,b",
        "identidad finita: primeros %d primos, 2^%d subconjuntos"
        % (K_EXACTO, K_EXACTO),
        "grafo de colisiones: medido hasta p <= %d" % P_COLISION,
        "defecto por d: libres de cuadrados d <= %d" % D_TRON,
        "serie de Sanna--Tron: truncada en d <= %d" % D_TRON,
        "censo denso: aplica H74, no fuerza bruta",
        "conectividad infinita: NO demostrada",
    ]
    return {
        "esquema": ESQUEMA,
        "MAX": MAX,
        "P_COLISION": P_COLISION,
        "D_TRON": D_TRON,
        "K_EXACTO": K_EXACTO,
        "defecto_par": {"tope": pares["tope"], "pares": pares["pares"]},
        "base": {"cinco_seis": 1, "dos_tres": 6},
        "identidad_finita": {k: v for k, v in finita.items() if k != "aud"},
        "grafo": {k: v for k, v in grafo.items() if k != "aud"},
        "defecto_libres": {k: v for k, v in libres.items() if k != "aud"},
        "sumas": {k: v for k, v in sumas.items() if k != "aud"},
        "base30": {k: v for k, v in base.items() if k != "aud"},
        "omega": {k: v for k, v in omega.items() if k != "aud"},
        "M_P": {str(p): M_P[p] for p in sorted(M_P)},
        "comprobaciones": aud.comprobaciones,
        "fallos": aud.fallas.json(),
        "veredicto": veredicto,
        "alcances": alcances,
    }


def canonico(obj):
    return json.dumps(obj, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"))


def sha256_texto(texto):
    return hashlib.sha256(texto.encode("utf-8")).hexdigest()


def sha256_archivo(ruta):
    h = hashlib.sha256()
    with open(ruta, "rb") as fh:
        for bloque in iter(lambda: fh.read(65536), b""):
            h.update(bloque)
    return h.hexdigest()


def emitir_evidencia():
    ev = auditar()
    with open(EVIDENCIA, "w", encoding="utf-8") as fh:
        fh.write(canonico(ev) + "\n")
    par = ev["defecto_par"]
    grafo = ev["grafo"]
    libres = ev["defecto_libres"]
    sumas = ev["sumas"]
    base = ev["base30"]
    print(f"DEFECTO-INDEPENDENCIA-H75: pares {par['pares']} "
          f"(a*b/lcm=gcd), grafo p<={grafo['P']} primos {grafo['primos']} "
          f"componentes {grafo['componentes']} aislados {grafo['aislados']} "
          f"colisiones {grafo['colisiones']} (sin 2,3: "
          f"{grafo['colisiones_sin_2_3']}), libres d<={libres['D']} "
          f"{libres['con_defecto']}/{libres['libres']} con defecto "
          f"(max {libres['maximo'][3]} en d={libres['maximo'][0]}), "
          f"S({sumas['D']})={sumas['S_m']} defecto {sumas['defecto']} "
          f"(solo 2,3: {sumas['defecto_23']}, resto {sumas['resto']}), "
          f"1-prod={sumas['uno_menos_prod']} dif {sumas['dif']} "
          f"> 1/10: {sumas['refutada']}, base30 {base['base']} + residual "
          f"{base['residual']} = {base['total']}, "
          f"{ev['comprobaciones']} comprobaciones, veredicto {ev['veredicto']}")
    if ev["fallos"]["total"]:
        print("fallos:", ev["fallos"]["primeros"][:8])
    return 0 if ev["veredicto"] == "CONFIRMADA" else 1


def _conteos():
    with open("INDICE_PROGRESIVO.json", encoding="utf-8") as fh:
        indice = json.load(fh)
    with open("EVIDENCIA_ESTADO.json", encoding="utf-8") as fh:
        estado = json.load(fh)
    return {
        "modulos": len(indice["modulos"]),
        "teoremas": sum(len(m["axiomas"]) for m in indice["modulos"].values()),
        "artefactos": len(estado["artefactos"]),
    }


def emitir_publicacion():
    with open(EVIDENCIA, encoding="utf-8") as fh:
        ev = json.load(fh)
    if canonico(ev) != canonico(auditar()):
        raise SystemExit("PUBLICACION-H75: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H75}
    obj = {
        "esquema": "publicacion-h75-v1",
        "hito": "H75",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "defecto_independencia_h75": {
            "veredicto": ev["veredicto"],
            "MAX": ev["MAX"],
            "defecto_par": ev["defecto_par"],
            "base": ev["base"],
            "identidad_finita": ev["identidad_finita"],
            "grafo": ev["grafo"],
            "defecto_libres": ev["defecto_libres"],
            "sumas": ev["sumas"],
            "base30": ev["base30"],
            "omega": ev["omega"],
            "M_P": ev["M_P"],
            "comprobaciones": ev["comprobaciones"],
            "fallos": ev["fallos"],
            "leyes": [
                "a * b / lcm(a,b) = gcd(a,b): el defecto por pares es el gcd",
                "el defecto es 1 syss a y b son coprimos",
                "m_2 = m_3 = 6 y m_5 = 5, m_11 = 55, m_7 = 28, m_13 = 91",
                "gcd(m_5,m_11)=5 y gcd(m_7,m_13)=7: el defecto no es solo de 2,3",
                "M({5,6}) = M(5) union M(6); 30 = lcm(5,6)",
                "censo 10^6 = 333333 (base 30) + 39255 (residual)",
                "censo n<=100 = 33 (base 30) + [28,56,91]",
            ],
            "alcances": ev["alcances"],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H75: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H75.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h75-v1" or obj.get("hito") != "H75":
        print("RECHAZADO: esquema u hito invalido")
        return 1
    conteos = _conteos()
    for campo in ("modulos", "teoremas", "artefactos"):
        if obj.get(campo) != conteos[campo]:
            print(f"RECHAZADO: {campo}: {obj.get(campo)} != {conteos[campo]}")
            return 1
    for rel, esperado in obj.get("archivos", {}).items():
        try:
            actual = sha256_archivo(rel)
        except OSError:
            print(f"RECHAZADO: falta {rel}")
            return 1
        if actual != esperado:
            print(f"RECHAZADO: sha256 de {rel} no coincide")
            return 1
    with open(EVIDENCIA, encoding="utf-8") as fh:
        ev = json.load(fh)
    if canonico(ev) != canonico(auditar()):
        print("RECHAZADO: la evidencia no coincide con la reaplicacion")
        return 1
    bloque = obj.get("defecto_independencia_h75", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("defecto_par", {}).get("pares")
            != ev["defecto_par"]["pares"]
            or bloque.get("grafo", {}).get("componentes")
            != ev["grafo"]["componentes"]
            or bloque.get("grafo", {}).get("colisiones")
            != ev["grafo"]["colisiones"]
            or bloque.get("defecto_libres", {}).get("con_defecto")
            != ev["defecto_libres"]["con_defecto"]
            or bloque.get("sumas", {}).get("S_m") != ev["sumas"]["S_m"]
            or bloque.get("sumas", {}).get("defecto")
            != ev["sumas"]["defecto"]
            or bloque.get("base30", {}).get("base")
            != ev["base30"]["base"]
            or bloque.get("base30", {}).get("residual")
            != ev["base30"]["residual"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]
            or bloque.get("fallos", {}).get("total")
            != ev["fallos"]["total"]):
        print("RECHAZADO: el payload del H75 no coincide")
        return 1
    print(f"PUBLICACION-H75: OK ({conteos['modulos']} modulos, "
          f"{len(obj.get('archivos', {}))} archivos)")
    return 0


def main(argv):
    if "--verificar" in argv:
        return emitir_evidencia()
    if "--emitir-publicacion" in argv:
        return emitir_publicacion()
    if "--auditar-publicacion" in argv:
        return auditar_publicacion()
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
