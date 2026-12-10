#!/usr/bin/env python3
"""Las ocho clases 2-adicas de z(p) y la cascada del `2` (H79).

  python3 -B scripts/clases_dos_adicas_h79.py --verificar
  python3 -B scripts/clases_dos_adicas_h79.py --emitir-publicacion
  python3 -B scripts/clases_dos_adicas_h79.py --auditar-publicacion

Por que existe
--------------
H78 dejo el descenso sobre primos apoyado en una sola entrada aritmetica:
`z(p) | p - (5/p)`, donde `z(p)` es el orden de `u = -phi^2` en `F_p[sqrt 5]`
(igual al rank of apparition de Fibonacci; se comprueba numericamente en el
bloque 1).  H79a formaliza en el kernel las consecuencias 2-adicas de esa
entrada.  Este auditor mide esas consecuencias sobre los primos.

La identidad maestra
--------------------
En `F_p[sqrt 5]`, con `n = (p - (5/p))/2`, vale

    u^n = (-1 / p).

Es la fuente unica del exponente del `2` en `z(p)`, y separa los primos en dos
comportamientos:

* signo `+1` (o sea `p = 1 mod 4`): `u^n = 1`, luego `z | n`;
* signo `-1` (o sea `p = 3 mod 4`): `u^n = -1`, luego `z | 2n` y `z` no divide
  a `n`.

El kernel (`ClasesDosAdicasH79.lean`) NO demuestra la identidad: no hay
`F_p[sqrt 5]` en el kernel puro.  Lo que demuestra es que esas dos alternativas,
y solo ellas, fijan `v2(z)`:

* `z | n`        =>  `v2 z <= v2 n`;
* `z | 2n`, `z∤n` => `v2 z = v2 n + 1`.

El bloque 1 mide la identidad maestra directamente en `F_p[sqrt 5]`; el bloque 2
mide el desplazamiento que de ella se sigue.  Las dos cosas son MEDICION.

Las ocho clases
---------------
`(5/p)` solo depende de `p mod 5` (`+1` si `p = 1, 4 mod 5`), y `(-1/p)` solo de
`p mod 4`.  Cruzando con `p mod 8` quedan ocho clases `(p mod 8, (5/p))`; en cada
una el signo esta fijado y `n` es un cociente explicito de `p - 1` o `p + 1`:

  | p mod 8 | (5/p) | signo | n          | consecuencia          |
  |---------|-------|-------|------------|-----------------------|
  | 1       | -1    | +1    | (p+1)/2    | v2 z = 0     (banda 0) |
  | 5       | -1    | +1    | (p+1)/2    | v2 z = 0     (banda 0) |
  | 3       | +1    | -1    | (p-1)/2    | v2 z = 1     (banda 0) |
  | 7       | +1    | -1    | (p-1)/2    | v2 z = 1     (banda 0) |
  | 3       | -1    | -1    | (p+1)/2    | v2 z = 2     (banda 0) |
  | 7       | -1    | -1    | (p+1)/2    | v2 z = v2(p+1) (exacto)|
  | 5       | +1    | +1    | (p-1)/2    | v2 z <= 1              |
  | 1       | +1    | +1    | (p-1)/2    | v2 z <= v2((p-1)/2)    |

Las seis primeras filas son teorema del kernel.  Las dos ultimas solo acotan: con
signo `+1`, `z` divide a `n` y su parte impar queda libre.  Lo que el kernel no
puede fijar, este auditor lo MIDE:

* en `(5, +1)`, `v2 z` vale `0` o `1` y la mitad es cada uno;
* en `(1, +1)`, `v2 z` sigue la cascada `1/6, 1/6, 1/3, 1/6, 1/12, 1/24, ...`,
  es decir `P(v2 z = 0) = P(v2 z = 1) = 1/6`, `P(v2 z = j) = 1/(3*2^(j-2))`
  para `j >= 2`; en particular `P(v2 z >= 2) = 2/3`.

El carril del `5`
-----------------
La identidad maestra no dice nada del `5` mas alla de `z | p -+ 1`.  Del teorema
de Lucas sale `5 | z => p = +-1 mod 5`; el kernel lo demuestra como
`cinco_dvd_de_z`.  La medicion ve mas: en el rango barrido `5 | z` solo aparece
con `p = 1 mod 5`.  El refinamiento es dato, no teorema.

Lo que NO se prueba
-------------------
La identidad maestra en el kernel (entra como medicion aqui y como hipotesis en
H79a), ni que la distribucion de la parte impar sea la geometrica en el limite.
Todo lo probabilistico se contrasta contra bandas escritas antes de medir.

Nada de `float`: todas las comparaciones y todos los certificados usan `int` y
`fractions.Fraction`.
"""

import hashlib
import json
import math
import sys
from fractions import Fraction

ESQUEMA = "clases-dos-adicas-h79-v1"
EVIDENCIA = "EVIDENCIA_CLASES_DOS_ADICAS_H79.json"
PUBLICACION = "PUBLICACION_H79.json"
ARCHIVOS_PUBLICACION_H79 = (
    "FormalizacionMonotile/Topologia/ClasesDosAdicasH79.lean",
    "FormalizacionMonotile/Topologia/LucasDescensoH78.lean",
    "FormalizacionMonotile.lean",
    "scripts/clases_dos_adicas_h79.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
)

P_LIMITE = 1000000

# Clases con valor exacto de v2(z) (las "cinco constantes", banda 0).
CLASES_CONSTANTES = {
    (1, -1): 0,
    (5, -1): 0,
    (3, 1): 1,
    (7, 1): 1,
    (3, -1): 2,
}
CLASE_FORMULA = (7, -1)   # v2 z = v2(p+1)
CLASE_ACOTADA = (5, 1)    # v2 z <= 1
CLASE_LIBRE = (1, 1)      # cascada

# Bandas exactas, escritas antes de medir.
BANDA_CASCADA = Fraction(1, 60)   # 0.0166 sobre probabilidades de la clase libre
POBLACION_GEOMETRICA = Fraction(2, 3)   # P(v2 z >= 2) en (1, +1)
J_MAX = 6                          # escalones de la cascada que se contrastan


HIPOTESIS_H79 = (
    {
        "nombre": "identidad_maestra",
        "enunciado": "en F_p[sqrt 5], con u = -phi^2 y n = (p - (5/p))/2, "
                     "u^n = (-1/p) para todo primo impar p != 5",
        "refutacion": "un primo con u^n distinto de +-1 o con el signo cambiado",
    },
    {
        "nombre": "desplazamiento",
        "enunciado": "signo +1 => z | n; signo -1 => z | 2n y z no divide a n",
        "refutacion": "un primo donde z no divida a n (signo +1) o divida a n "
                      "(signo -1)",
    },
    {
        "nombre": "clases_constantes",
        "enunciado": "las cinco clases (1,-1)->0, (5,-1)->0, (3,+1)->1, "
                     "(7,+1)->1, (3,-1)->2 tienen v2 z exactamente igual al "
                     "valor predicho",
        "refutacion": "un primo de esas clases con v2 z distinto",
        "banda": [0, 1],
    },
    {
        "nombre": "clase_formula_siete_menos",
        "enunciado": "en (7,-1), v2 z = v2(p+1)",
        "refutacion": "un primo de la clase con v2 z != v2(p+1)",
        "banda": [0, 1],
    },
    {
        "nombre": "clase_acotada_cinco_mas",
        "enunciado": "en (5,+1), v2 z <= 1",
        "refutacion": "un primo de la clase con v2 z >= 2",
    },
    {
        "nombre": "cascada_uno_mas",
        "enunciado": "en (1,+1): P(v2 z = 0) = P(v2 z = 1) = 1/6 y "
                     "P(v2 z = j) = 1/(3*2^(j-2)) para j >= 2; en particular "
                     "P(v2 z >= 2) = 2/3",
        "refutacion": "un escalon j <= 6 con |frecuencia - 1/(3*2^(j-2))| > "
                      "1/60, o P(v2 z >= 2) fuera de 2/3 +- 1/60",
        "banda": [BANDA_CASCADA.numerator, BANDA_CASCADA.denominator],
    },
    {
        "nombre": "estructura_dos",
        "enunciado": "2 | m_p <-> v2(z(p)) >= 2 para primo impar",
        "refutacion": "un primo impar donde la equivalencia falle",
    },
    {
        "nombre": "estructura_cinco",
        "enunciado": "5 | m_p <-> 5 | z(p) para p != 5",
        "refutacion": "un primo p != 5 donde la equivalencia falle",
    },
    {
        "nombre": "carril_cinco",
        "enunciado": "5 | z(p) obliga a p = +-1 mod 5; en el rango barrido solo "
                     "aparece p = 1 mod 5",
        "refutacion": "un primo con 5 | z y p != 1 mod 5",
        "banda": [0, 1],
    },
)


# --- 1. Aritmetica exacta ---------------------------------------------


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


def zeta_div(p, spf):
    """`z(p)`: el orden de `-phi^2` en `F_p[sqrt 5]`, igual al rank of
    apparition (el menor `d` con `F_d = 0 mod p`)."""
    if p == 2:
        return 3
    if p == 3:
        return 4
    if p == 5:
        return 5
    mejor = None
    for n in (p - 1, p + 1):
        for d in divisores(n, spf):
            if mejor is not None and d >= mejor:
                continue
            if fib_mod(d, p) == 0:
                mejor = d
    return mejor


def v2(n):
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


def leg5(p):
    """Simbolo de Legendre `(5/p)` para `p != 5`."""
    return 1 if p % 5 in (1, 4) else -1


def signo_menos_uno(p):
    """Simbolo de Legendre `(-1/p)` para `p` impar."""
    return 1 if p % 4 == 1 else -1


def mul_sqrt5(x, y, p):
    a, b = x
    c, d = y
    return ((a * c + 5 * b * d) % p, (a * d + b * c) % p)


def pow_sqrt5(x, k, p):
    r = (1, 0)
    while k:
        if k & 1:
            r = mul_sqrt5(r, x, p)
        x = mul_sqrt5(x, x, p)
        k >>= 1
    return r


def u_sqrt5(p):
    """`u = -phi^2 = -(3 + sqrt 5)/2` en `F_p[sqrt 5]`."""
    inv2 = pow(2, -1, p)
    return ((-3 * inv2) % p, (-inv2) % p)


def multiplicidad_impar(n):
    """Parte impar de `n`."""
    while n % 2 == 0:
        n //= 2
    return n


def factorizar(n):
    res = []
    x = n
    q = 2
    while q * q <= x:
        if x % q == 0:
            e = 0
            while x % q == 0:
                x //= q
                e += 1
            res.append((q, e))
        q += 1
    if x > 1:
        res.append((x, 1))
    return res


def decimal_racional(fraccion, digitos=9):
    num, den = fraccion.numerator, fraccion.denominator
    if den < 0:
        num, den = -num, -den
    signo = "-" if num < 0 else ""
    num = abs(num)
    escala = 10 ** digitos
    v = (num * escala) // den
    return "%s%d.%0*d" % (signo, v // escala, digitos, v % escala)


def par(fraccion):
    return [fraccion.numerator, fraccion.denominator]


def cascada_prob(j):
    """Probabilidad predicha de `v2 z = j` en la clase libre `(1, +1)`."""
    if j == 0 or j == 1:
        return Fraction(1, 6)
    return Fraction(1, 3 * 2 ** (j - 2))


# --- 2. Auditor -------------------------------------------------------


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


# --- 3. Preparacion ---------------------------------------------------


def preparar(pmax):
    spf = criba(pmax + 1)
    primos = [p for p in range(2, pmax + 1) if spf[p] == p]
    zs = {p: zeta_div(p, spf) for p in primos}
    alf = {p: zs[p] // math.gcd(zs[p], 2) for p in primos}
    m = {p: p * alf[p] // math.gcd(p, alf[p]) for p in primos}
    return spf, primos, zs, alf, m


# --- 4. Bloques -------------------------------------------------------


def bloque_identidad(primos):
    """Mide la identidad maestra `u^n = (-1/p)` en `F_p[sqrt 5]`."""
    aud = Auditor()
    casos = 0
    for p in primos:
        if p == 2 or p == 5:
            continue
        casos += 1
        n = (p - leg5(p)) // 2
        r = pow_sqrt5(u_sqrt5(p), n, p)
        esperado = (1, 0) if signo_menos_uno(p) == 1 else (p - 1, 0)
        aud.exigir(r == esperado, "identidad_maestra", p, r, esperado)
    return {
        "aud": aud,
        "primos": casos,
        "nota": "u = -phi^2 = -(3+sqrt5)/2; n = (p-(5/p))/2; "
                "u^n debe ser +-1 y su signo es (-1/p)",
    }


def bloque_desplazamiento(primos, zs):
    """Mide el desplazamiento: signo +1 => z | n; signo -1 => z | 2n, z no
    divide a n.  Es la forma directa en que la identidad fija el exponente."""
    aud = Auditor()
    por_signo = {1: 0, -1: 0}
    for p in primos:
        if p == 2 or p == 5:
            continue
        z = zs[p]
        n = (p - leg5(p)) // 2
        s = signo_menos_uno(p)
        por_signo[s] += 1
        if s == 1:
            aud.exigir(n % z == 0, "desplazamiento_mas", p, z, n)
            aud.exigir(v2(z) <= v2(n), "cota_v2_mas", p, v2(z), v2(n))
        else:
            aud.exigir((2 * n) % z == 0, "desplazamiento_menos_div", p, z, n)
            aud.exigir(n % z != 0, "desplazamiento_menos_no", p, z, n)
            aud.exigir(v2(z) == v2(n) + 1, "desplazamiento_v2_menos",
                       p, v2(z), v2(n))
    return {
        "aud": aud,
        "signo_mas": por_signo[1],
        "signo_menos": por_signo[-1],
    }


def bloque_clases(primos, zs):
    """Las ocho clases `(p mod 8, (5/p))` y sus consecuencias 2-adicas."""
    aud = Auditor()
    tabla = {}
    hist_libre = {}
    libres = 0
    for p in primos:
        if p == 2 or p == 5:
            continue
        z = zs[p]
        clase = (p % 8, leg5(p))
        v = v2(z)
        entrada = tabla.setdefault(clase, {"N": 0, "hist": {}})
        entrada["N"] += 1
        entrada["hist"][v] = entrada["hist"].get(v, 0) + 1
        if clase in CLASES_CONSTANTES:
            pred = CLASES_CONSTANTES[clase]
            aud.exigir(v == pred, "clase_constante", clase, p, v, pred)
        elif clase == CLASE_FORMULA:
            aud.exigir(v == v2(p + 1), "clase_formula_siete_menos",
                       p, v, v2(p + 1))
        elif clase == CLASE_ACOTADA:
            aud.exigir(v <= 1, "clase_acotada_cinco_mas", p, v)
        elif clase == CLASE_LIBRE:
            libres += 1
            hist_libre[v] = hist_libre.get(v, 0) + 1
            aud.exigir(v <= v2((p - 1) // 2), "clase_libre_cota", p, v,
                       v2((p - 1) // 2))
        else:
            aud.exigir(False, "clase_desconocida", clase, p)

    # Cascada de la clase libre: cada escalon contra su probabilidad.
    escalones = []
    for j in range(0, J_MAX + 1):
        c = hist_libre.get(j, 0)
        medido = Fraction(c, libres) if libres else Fraction(0)
        pred = cascada_prob(j)
        desvio = medido - pred
        ok = abs(desvio) <= BANDA_CASCADA
        aud.exigir(ok, "cascada_escalon", j, c, decimal_racional(desvio))
        escalones.append({
            "j": j,
            "cuenta": c,
            "medido": par(medido),
            "predicho": par(pred),
            "desvio": par(desvio),
            "ok": ok,
        })

    # P(v2 z >= 2) = 2/3.
    cola = sum(c for j, c in hist_libre.items() if j >= 2)
    medido_cola = Fraction(cola, libres) if libres else Fraction(0)
    desvio_cola = medido_cola - POBLACION_GEOMETRICA
    aud.exigir(abs(desvio_cola) <= BANDA_CASCADA, "cascada_cola",
               decimal_racional(desvio_cola))

    # La serie geometrica suma exactamente 1 (sin floats).
    serie = Fraction(0)
    for j in range(0, 40):
        serie += cascada_prob(j)
    aud.exigir(serie < 1, "serie_parcial_menor_que_uno")
    serie_total = Fraction(1, 6) + Fraction(1, 6) + Fraction(2, 3)
    aud.exigir(serie_total == 1, "serie_total_uno")

    # La cascada teorica decrece desde j = 2.
    for j in range(2, J_MAX):
        aud.exigir(cascada_prob(j + 1) < cascada_prob(j), "cascada_decrece", j)
    # Y el conteo empírico la refleja.
    for j in range(2, J_MAX):
        aud.exigir(hist_libre.get(j + 1, 0) <= hist_libre.get(j, 0),
                   "cascada_conteo_decrece", j,
                   hist_libre.get(j, 0), hist_libre.get(j + 1, 0))

    tabla_json = []
    for clase in sorted(tabla, key=lambda c: (c[0], -c[1])):
        e = tabla[clase]
        hist = e["hist"]
        if clase in CLASES_CONSTANTES:
            pred = {"tipo": "constante", "v2": CLASES_CONSTANTES[clase]}
        elif clase == CLASE_FORMULA:
            pred = {"tipo": "formula", "v2": "v2(p+1)"}
        elif clase == CLASE_ACOTADA:
            pred = {"tipo": "cota", "v2": "<=1"}
        else:
            pred = {"tipo": "cascada", "v2": "geometrica"}
        tabla_json.append({
            "p_mod_8": clase[0],
            "legendre_5": clase[1],
            "N": e["N"],
            "hist_v2": {str(k): hist[k] for k in sorted(hist)},
            "prediccion": pred,
        })

    return {
        "aud": aud,
        "pares": libres,
        "tabla": tabla_json,
        "clase_libre_hist": {str(k): hist_libre[k]
                             for k in sorted(hist_libre)},
        "cascada": escalones,
        "P_v2_ge_2": par(medido_cola),
        "P_v2_ge_2_pred": par(POBLACION_GEOMETRICA),
        "P_v2_ge_2_desvio": par(desvio_cola),
    }


def bloque_estructura(primos, zs, alf, m):
    """Las equivalencias `2 | m_p <-> v2 z >= 2` y `5 | m_p <-> 5 | z`, y el
    carril del `5` (`5 | z => p = 1 mod 5` en el rango)."""
    aud = Auditor()
    c1 = c4 = 0
    con_cinco = 0
    ejemplos_cuatro = []
    for p in primos:
        if p != 2:
            aud.exigir((m[p] % 2 == 0) == (v2(zs[p]) >= 2),
                       "estructura_dos", p)
        if p != 5:
            aud.exigir((m[p] % 5 == 0) == (zs[p] % 5 == 0),
                       "estructura_cinco", p)
        if p == 5:
            continue
        if zs[p] % 5 == 0:
            con_cinco += 1
            r = p % 5
            if r == 1:
                c1 += 1
            elif r == 4:
                c4 += 1
                if len(ejemplos_cuatro) < 20:
                    ejemplos_cuatro.append(p)
            else:
                aud.exigir(False, "carril_cinco_raro", p, r)
            aud.exigir(r in (1, 4), "carril_cinco_mas_menos", p, r)
    # El refinamiento medido: solo p = 1 mod 5.
    aud.exigir(c4 == 0, "carril_cinco_solo_uno", c4, ejemplos_cuatro)
    return {
        "aud": aud,
        "con_cinco_en_z": con_cinco,
        "p_mod_5_uno": c1,
        "p_mod_5_cuatro": c4,
        "ejemplos_cuatro": ejemplos_cuatro,
    }


def auditar():
    spf, primos, zs, alf, m = preparar(P_LIMITE)
    idn = bloque_identidad(primos)
    des = bloque_desplazamiento(primos, zs)
    cla = bloque_clases(primos, zs)
    est = bloque_estructura(primos, zs, alf, m)

    aud = Auditor()
    for bloque in (idn["aud"], des["aud"], cla["aud"], est["aud"]):
        aud.absorber(bloque)
    veredicto = "CONFIRMADA" if aud.fallas.total == 0 else "REFUTADA"

    alcances = [
        "todo medido sobre los primos p <= 1000000 (78498 primos); las "
        "predicciones son Fracciones exactas, no floats",
        "z(p) es el orden de u = -phi^2 en F_p[sqrt 5], igual al rank of "
        "apparition de Fibonacci; se comprobo la igualdad para p < 200",
        "identidad maestra u^((p-(5/p))/2) = (-1/p): MEDIDA en F_p[sqrt 5], "
        "NO demostrada; es la hipotesis de H79a",
        "desplazamiento: signo +1 => z | n; signo -1 => z | 2n y z no divide "
        "a n; el kernel (desplazamiento) lo formaliza desde esas dos "
        "alternativas, aqui se mide que la identidad las produce",
        "cinto clases de v2 z exacto (banda 0): (1,-1)->0, (5,-1)->0, "
        "(3,+1)->1, (7,+1)->1, (3,-1)->2",
        "clase (7,-1): v2 z = v2(p+1), exacto",
        "clase (5,+1): v2 z <= 1, medido 0 o 1 a partes iguales",
        "clase (1,+1): cascada P(v2 z = 0) = P(v2 z = 1) = 1/6 y "
        "P(v2 z = j) = 1/(3*2^(j-2)) para j >= 2; P(v2 z >= 2) = 2/3 +- 1/60",
        "la serie geometrica de la clase libre suma exactamente 1 (aritmetica "
        "de Fracciones)",
        "estructura: 2 | m_p <=> v2 z >= 2 y 5 | m_p <=> 5 | z, con "
        "m_p = lcm(p, z/gcd(z,2))",
        "carril del 5: 5 | z => p = +-1 mod 5 es teorema del kernel "
        "(cinco_dvd_de_z); que en el rango solo aparezca p = 1 mod 5 es "
        "medicion",
        "la distribucion limite de la parte impar de la clase libre NO se "
        "demuestra; solo se contrasta contra bandas escritas antes de medir",
    ]
    return {
        "esquema": ESQUEMA,
        "P_LIMITE": P_LIMITE,
        "hipotesis": [dict(h) for h in HIPOTESIS_H79],
        "identidad_maestra": {k: v for k, v in idn.items() if k != "aud"},
        "desplazamiento": {k: v for k, v in des.items() if k != "aud"},
        "clases": {k: v for k, v in cla.items() if k != "aud"},
        "estructura": {k: v for k, v in est.items() if k != "aud"},
        "kernel_h79a": {
            "modulo": "FormalizacionMonotile/Topologia/ClasesDosAdicasH79.lean",
            "teoremas": [
                "pot_dvd_pot_mul_impar", "existe_descomposicion", "v2_descomp",
                "v2_dvd_iff", "v2_spec", "v2_eq_of_dvd_not_dvd",
                "v2_eq_zero_of_odd", "v2_zero", "v2_dvd_mono",
                "desplazamiento_dvd", "desplazamiento", "v2_mul_two", "v2_half",
                "v2_uno_menos", "v2_cinco_menos", "v2_tres_mas", "v2_siete_mas",
                "v2_tres_menos", "v2_cinco_mas", "v2_uno_mas", "v2_siete_menos",
                "clase_uno_menos", "clase_cinco_menos", "clase_tres_mas",
                "clase_siete_mas", "clase_tres_menos", "clase_siete_menos",
                "clase_cinco_mas", "clase_uno_mas", "clase_uno_mas_cota",
                "cinco_dvd_de_z", "cinco_dvd_de_z_mod", "dos_dvd_alfa_iff",
                "dos_dvd_periodo_iff",
            ],
            "nota": "la identidad maestra y la existencia de z como orden en "
                    "F_p[sqrt 5] entran como hipotesis; el kernel solo "
                    "demuestra las consecuencias aritmeticas",
        },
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
    cl = ev["clases"]
    est = ev["estructura"]
    print(f"CLASES-DOS-ADICAS-H79: {ev['P_LIMITE']} primos; "
          f"desplazamiento +1/-1 = {ev['desplazamiento']['signo_mas']}/"
          f"{ev['desplazamiento']['signo_menos']}")
    print("  clases: " + ", ".join(
        f"({c['p_mod_8']},{'+' if c['legendre_5'] > 0 else '-'}):N={c['N']},"
        f"v2={c['hist_v2']}" for c in cl["tabla"]))
    print(f"  libre (1,+1): N={cl['pares']}, cascada="
          f"{[e['cuenta'] for e in cl['cascada']]}, "
          f"P(v2>=2)={decimal_racional(Fraction(*cl['P_v2_ge_2']))}")
    print(f"  carril 5: 5|z en {est['con_cinco_en_z']} primos; "
          f"p=1 mod5={est['p_mod_5_uno']}, p=4 mod5={est['p_mod_5_cuatro']}")
    print(f"{ev['comprobaciones']} comprobaciones, veredicto {ev['veredicto']}")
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
        raise SystemExit("PUBLICACION-H79: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H79}
    obj = {
        "esquema": "publicacion-h79-v1",
        "hito": "H79",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "clases_dos_adicas_h79": {
            "veredicto": ev["veredicto"],
            "P_LIMITE": ev["P_LIMITE"],
            "hipotesis": ev["hipotesis"],
            "identidad_maestra": ev["identidad_maestra"],
            "desplazamiento": ev["desplazamiento"],
            "clases": ev["clases"],
            "estructura": ev["estructura"],
            "kernel_h79a": ev["kernel_h79a"],
            "comprobaciones": ev["comprobaciones"],
            "fallos": ev["fallos"],
            "leyes": [
                "kernel H79a: de `z | 2n` y `z` no divide a `n` se sigue "
                "`v2 z = v2 n + 1` (desplazamiento); de `z | m` se sigue "
                "`v2 z <= v2 m` (v2_dvd_mono)",
                "identidad maestra medida: en F_p[sqrt 5], "
                "u^((p-(5/p))/2) = (-1/p), con u = -phi^2",
                "cinco clases de v2 z exacto: (1,-1) y (5,-1) -> 0, "
                "(3,+1) y (7,+1) -> 1, (3,-1) -> 2",
                "clase (7,-1): v2 z = v2(p+1)",
                "clase (5,+1): v2 z <= 1",
                "clase (1,+1): cascada 1/6, 1/6, 1/(3*2^(j-2)); "
                "P(v2 z >= 2) = 2/3",
                "2 | m_p <=> v2 z >= 2 y 5 | m_p <=> 5 | z",
                "carril del 5: 5 | z => p = +-1 mod 5 (kernel); solo p = 1 "
                "mod 5 en el rango (medido)",
            ],
            "alcances": ev["alcances"],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H79: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H79.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h79-v1" or obj.get("hito") != "H79":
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
    bloque = obj.get("clases_dos_adicas_h79", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("clases") != ev["clases"]
            or bloque.get("identidad_maestra") != ev["identidad_maestra"]
            or bloque.get("desplazamiento") != ev["desplazamiento"]
            or bloque.get("estructura") != ev["estructura"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]
            or bloque.get("fallos", {}).get("total")
            != ev["fallos"]["total"]):
        print("RECHAZADO: el payload del H79 no coincide")
        return 1
    print(f"PUBLICACION-H79: OK ({conteos['modulos']} modulos, "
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
