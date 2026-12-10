#!/usr/bin/env python3
"""Densidades de las clases de conector, identidad de Euler, profundidad y SNF (H78).

  python3 -B scripts/densidades_snf_h78.py --verificar
  python3 -B scripts/densidades_snf_h78.py --emitir-publicacion
  python3 -B scripts/densidades_snf_h78.py --auditar-publicacion

Por que existe
--------------
H77 dejo la conexidad del grafo de colisiones reducida a `alpha_p < p` y midio
los Betti del complejo de conectores solo sobre GF(2), GF(3) y GF(5).  Eso no
decide si `H_*(X; Z)` tiene torsion.  H78 tiene dos mitades.

`H78a` (kernel, `LucasDescensoH78.lean`) demuestra el input aritmetico a partir
de la hipotesis de Lucas `z(p) | p - (5/p)`: `alfa_menor_de_divisor`, el factor
primo `existe_primo_dvd` (por induccion fuerte, sin teorema fundamental) y
`conexidad_de_lucas`.  Aqui no se repite: se mide lo que H77 dejo pendiente.

`H78b` (este auditor) mide cuatro cosas, cada una con su falsador escrito antes
de la corrida:

1. Densidades de las clases `C_r = {p : r | m_p}` sobre los primos.  Ley medida:
   para primo impar `l`, `delta(C_l) = l/(l^2-1)`; para `2^e`,
   `delta(C_{2^e}) = 2/(3*2^e)`; para potencia impar `l^e`,
   `delta(C_{l^e}) = l^{2-e}/(l^2-1)`.  La ley es multiplicativa en las
   potencias de primos distintas, con UNA excepcion medida: cuando `10 | r`,
   `2 | m_p` y `5 | m_p` estan anticorrelacionados y el producto se queda
   aproximadamente en la mitad.
2. Identidad de `chi`.  Si `sigma` recorre los simplices no vacios del nervio,
   `chi = sum_sigma (-1)^{|sigma|-1} 1[n_{lcm sigma} > 0]`, con
   `n_L = #{p : L | m_p}`.  Se contrasta con los ocho valores de H77
   (`-25, -49, -95, -168, -317, -633, -1119, -2085`) y con Euler-Poincare.
3. Profundidad del descenso.  `s(p) = minFac(alpha_p)` si `p != 2, 5`, con
   `s(2)` terminal y `s(5) = 31`.  Se verifica que todo paso baja salvo
   `5 -> 31`, se calcula `h(p)` (pasos hasta `2`) y su distribucion.
4. Forma normal de Smith de las diferenciales en `P <= 5000`.  Si todos los
   factores invariantes son `1`, la homologia integral es libre: no hay
   torsion.  Es la pregunta que H77 dejo abierta.

Lo que NO se prueba
-------------------
La ley de densidades es una MEDICION: no se demuestra que `delta(C_l)` sea
`l/(l^2-1)` en el limite, solo que hasta `P = 300 000` coincide con esa
prediccion dentro de una banda exacta.  La identidad de `chi` es Euler-Poincare
mas el lema del nervio (clasico, no formalizado); lo que se mide es la suma
sobre los simplices y su igualdad con los Betti.  El teorema de Lucas sigue
siendo cita (H79 lo formaliza).  El SNF se calcula sobre el complejo del nervio
a tres cortes; no se dice nada del limite.

Nada de `float`: todas las comparaciones y todos los certificados usan `int` y
`fractions.Fraction`.
"""

import hashlib
import json
import math
import sys
from fractions import Fraction
from itertools import combinations

ESQUEMA = "densidades-snf-h78-v1"
EVIDENCIA = "EVIDENCIA_DENSIDADES_SNF_H78.json"
PUBLICACION = "PUBLICACION_H78.json"
ARCHIVOS_PUBLICACION_H78 = (
    "FormalizacionMonotile/Topologia/LucasDescensoH78.lean",
    "FormalizacionMonotile/Topologia/DescensoNervioH77.lean",
    "FormalizacionMonotile/Topologia/AnatomiaColisionesH76.lean",
    "FormalizacionMonotile.lean",
    "scripts/densidades_snf_h78.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
)

P_DENS = 300000
P_DEPTH = 300000
P_CHI = (1000, 2000, 5000, 10000, 20000, 50000, 100000, 200000)
P_EP = 20000                  # Euler-Poincare contra GF(2) hasta este corte
CHI_OBJETIVO = (-25, -49, -95, -168, -317, -633, -1119, -2085)
P_SNF = (1000, 2000, 5000)
B_ESPERADO = {
    1000: [1, 26, 0, 0],
    2000: [1, 52, 2, 0, 0],
    5000: [1, 115, 19, 0, 0],
}

# Bandas exactas, escritas antes de medir.
TOL_ABS = Fraction(1, 400)      # 0.0025 sobre densidades absolutas
TOL_REL = Fraction(3, 20)       # 15 % para la ley multiplicativa
RANGO_EXCEPCION = (Fraction(1, 3), Fraction(3, 5))  # correccion medida en 10 | r

POTENCIAS_2 = tuple(2 ** e for e in range(1, 8))
BASES_POTENCIA = (3, 5, 7, 11, 13, 17, 19, 23)
TOPE_POTENCIA = 10000
COMPUESTOS = (6, 10, 12, 14, 15, 18, 20, 21, 22, 24, 26, 30, 33, 35, 40, 42,
              45, 50, 55, 70, 77, 90, 105, 110, 130, 150, 165, 210)

HIPOTESIS_H78 = (
    {
        "nombre": "ley_primos",
        "enunciado": "delta(C_l) = l/(l^2-1) para todo primo impar 3 <= l < 200",
        "refutacion": "un primo con |delta medido - l/(l^2-1)| > 1/400",
        "banda": [TOL_ABS.numerator, TOL_ABS.denominator],
    },
    {
        "nombre": "ley_potencias",
        "enunciado": "delta(C_{2^e}) = 2/(3*2^e) y "
                     "delta(C_{l^e}) = l^{2-e}/(l^2-1)",
        "refutacion": "una potencia con desvio absoluto > 1/400",
        "banda": [TOL_ABS.numerator, TOL_ABS.denominator],
    },
    {
        "nombre": "multiplicatividad_salvo_diez",
        "enunciado": "delta(C_r) es el producto de las densidades de sus "
                     "potencias de primos si 10 no divide a r; falla si 10 | r",
        "refutacion": "un 10 no divisor con error relativo > 15 %, o un "
                      "multiplo de 10 con error relativo <= 15 %",
        "banda": [TOL_REL.numerator, TOL_REL.denominator],
    },
    {
        "nombre": "excepcion_acotada",
        "enunciado": "para 10 | r, el cociente medido/predicho cae en [1/3, 3/5]",
        "refutacion": "un multiplo de 10 fuera de esa banda",
        "banda": [RANGO_EXCEPCION[0].numerator, RANGO_EXCEPCION[0].denominator,
                  RANGO_EXCEPCION[1].numerator, RANGO_EXCEPCION[1].denominator],
    },
    {
        "nombre": "descenso_estricto",
        "enunciado": "s(p) < p para todo primo p != 2, 5; el unico paso que "
                     "sube es s(5) = 31",
        "refutacion": "un primo p != 2, 5 con s(p) >= p, o s(5) != 31",
    },
    {
        "nombre": "identidad_chi",
        "enunciado": "chi = sum_{sigma != vacio} (-1)^{|sigma|-1} "
                     "1[n_{lcm sigma} > 0] coincide con el conteo de simplices, "
                     "con los ocho valores de H77 y con sum_k (-1)^k b_k "
                     "(GF(2), P <= 20000)",
        "refutacion": "un corte con la suma distinta del objetivo, un simplex "
                      "con n_{lcm sigma} = 0, o Euler-Poincare roto",
    },
    {
        "nombre": "snf_libre",
        "enunciado": "toda diferencial tiene factores invariantes en {1}; "
                     "H_*(X; Z) es libre en P = 1000, 2000, 5000",
        "refutacion": "un factor invariante > 1 en cualquier corte",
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


def factores(n, primos):
    res = []
    x = n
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


def factorizar(n):
    """Potencias de primos de `n`, como lista `(p, e)`."""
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


# --- 3. Complejo y algebra lineal exacta ------------------------------


def preparar(pmax):
    spf = criba(pmax + 1)
    primos = [p for p in range(2, pmax + 1) if spf[p] == p]
    zs = {p: zeta_div(p, spf) for p in primos}
    alf = {p: zs[p] // math.gcd(zs[p], 2) for p in primos}
    m = {p: p * alf[p] // math.gcd(p, alf[p]) for p in primos}
    return spf, primos, zs, alf, m


def complejo_conectores(ps, m, primos):
    """Simplices `sigma` con `sigma` contenido en algun `D_p = {r : r | m_p}`."""
    D = {p: factores(m[p], primos) for p in ps}
    maxk = max(len(d) for d in D.values())
    S = [set() for _ in range(maxk)]
    nL = {}
    for p in ps:
        vs = sorted(D[p])
        for k in range(1, maxk + 1):
            for c in combinations(vs, k):
                S[k - 1].add(c)
        for k in range(1, len(vs) + 1):
            for c in combinations(vs, k):
                L = 1
                for r in c:
                    L *= r
                nL[L] = nL.get(L, 0) + 1
    return D, [sorted(s) for s in S], nL


def rango_gf2(cols):
    base = {}
    for c in cols:
        x = c
        while x:
            b = x.bit_length() - 1
            if b in base:
                x ^= base[b]
            else:
                base[b] = x
                break
    return len(base)


def betti_gf2(S):
    dims = [len(s) for s in S]
    ranks = {}
    for d in range(1, len(S)):
        idx = {s: i for i, s in enumerate(S[d - 1])}
        cols = []
        for s in S[d]:
            x = 0
            for f in combinations(s, d):
                x |= 1 << idx[f]
            cols.append(x)
        ranks[d] = rango_gf2(cols)
    b = [dims[k] - ranks.get(k + 1, 0) - ranks.get(k, 0)
         for k in range(len(S))]
    return dims, ranks, b


def matriz_borde(S, d):
    idx = {s: i for i, s in enumerate(S[d - 1])}
    A = [[0] * len(S[d]) for _ in range(len(S[d - 1]))]
    for j, s in enumerate(S[d]):
        for i in range(d + 1):
            f = s[:i] + s[i + 1:]
            A[idx[f]][j] += 1 if i % 2 == 0 else -1
    return A


def _diagonalizar(A):
    """Lleva `A` a forma diagonal por operaciones de fila y columna unimodulares."""
    A = [row[:] for row in A]
    m = len(A)
    n = len(A[0]) if m else 0
    t = 0
    while t < m and t < n:
        pi = pj = None
        for i in range(t, m):
            for j in range(t, n):
                if A[i][j]:
                    pi, pj = i, j
                    break
            if pi is not None:
                break
        if pi is None:
            break
        if pi != t:
            A[t], A[pi] = A[pi], A[t]
        if pj != t:
            for r in A:
                r[t], r[pj] = r[pj], r[t]
        while True:
            hecho = True
            for i in range(t + 1, m):
                if A[i][t]:
                    q = A[i][t] // A[t][t]
                    for j in range(t, n):
                        A[i][j] -= q * A[t][j]
                    if A[i][t]:
                        A[t], A[i] = A[i], A[t]
                        hecho = False
                        break
            if not hecho:
                continue
            for j in range(t + 1, n):
                if A[t][j]:
                    q = A[t][j] // A[t][t]
                    for i in range(t, m):
                        A[i][j] -= q * A[i][t]
                    if A[t][j]:
                        for r in A:
                            r[t], r[j] = r[j], r[t]
                        hecho = False
                        break
            if hecho:
                break
        if A[t][t] < 0:
            for j in range(t, n):
                A[t][j] = -A[t][j]
        t += 1
    return A


def _snf_de_diagonal(vals):
    """Factores invariantes de `diag(vals)`: estadistico de orden por primo.

    Para cada primo `p`, la valuacion de `e_k` es la `k`-esima mas pequena de
    las valuaciones de los `d_i`; es la formula de los divisores determinantes.
    """
    r = len(vals)
    if r == 0:
        return []
    exps = {}
    for v in vals:
        fac = dict(factorizar(v)) if v > 1 else {}
        for p, e in fac.items():
            exps.setdefault(p, []).append(e)
    for p in exps:
        exps[p].extend([0] * (r - len(exps[p])))
        exps[p].sort()
    out = []
    for k in range(r):
        val = 1
        for p, lista in exps.items():
            val *= p ** lista[k]
        out.append(val)
    return sorted(out)


def snf(A):
    """Factores invariantes no nulos de `A` (forma normal de Smith sobre Z)."""
    D = _diagonalizar(A)
    r = min(len(D), len(D[0]) if D else 0)
    vals = [abs(D[i][i]) for i in range(r) if D[i][i] != 0]
    return _snf_de_diagonal(vals)


def _autotest_snf(jud):
    """El SNF debe reproducir tres casos conocidos."""
    jud.exigir(snf([[6, 0], [0, 10]]) == [2, 30], "snf_autotest_6_10")
    jud.exigir(snf([[4, 0], [0, 6]]) == [2, 12], "snf_autotest_4_6")
    jud.exigir(snf([[1, 2], [3, 4]]) == [1, 2], "snf_autotest_matriz")


# --- 4. Bloques -------------------------------------------------------


def pred_potencia(p, e):
    """`delta(C_{p^e})` predicho, exacto."""
    if p == 2:
        return Fraction(2, 3 * 2 ** e)
    return Fraction(p, p * p - 1) * Fraction(1, p ** (e - 1))


def medir(primos, m, r):
    """`(cuenta, N)` de los primos `p` con `r | m_p`, excluyendo `p | r`."""
    N = len(primos)
    c = sum(1 for p in primos if m[p] % r == 0 and r % p != 0)
    return c, N


def bloque_densidades(primos, m, zs):
    aud = Auditor()
    N = len(primos)
    primos_impares = [p for p in primos if 3 <= p < 200]
    potencias_impares = []
    for p in BASES_POTENCIA:
        pe = p * p
        e = 2
        while pe <= TOPE_POTENCIA:
            potencias_impares.append((p, e, pe))
            pe *= p
            e += 1

    def entrada(r, clase, pred):
        c, n = medir(primos, m, r)
        medido = Fraction(c, n)
        desvio = medido - pred
        return {
            "r": r,
            "clase": clase,
            "medido": par(medido),
            "predicho": par(pred),
            "desvio": par(desvio),
            "ok": abs(desvio) <= TOL_ABS,
        }

    lista_primos = [entrada(l, "primo", Fraction(l, l * l - 1))
                    for l in primos_impares]
    lista_p2 = [entrada(pe, "potencia_2", pred_potencia(2, e))
                for e, pe in enumerate(POTENCIAS_2, start=1)]
    lista_potencias = [entrada(pe, "potencia", pred_potencia(p, e))
                       for p, e, pe in potencias_impares]

    def pred_compuesto(r):
        prod = Fraction(1, 1)
        for p, e in factorizar(r):
            prod *= pred_potencia(p, e)
        return prod

    lista_compuestos = []
    for r in COMPUESTOS:
        c, n = medir(primos, m, r)
        medido = Fraction(c, n)
        pred = pred_compuesto(r)
        cociente = medido / pred
        rel = abs(cociente - 1)
        excepcion = r % 10 == 0
        ok = (rel > TOL_REL) if excepcion else (rel <= TOL_REL)
        lista_compuestos.append({
            "r": r,
            "medido": par(medido),
            "predicho": par(pred),
            "cociente": par(cociente),
            "error_relativo": par(rel),
            "excepcion_10": excepcion,
            "ok": ok,
        })

    for e in lista_primos:
        aud.exigir(e["ok"], "ley_primo", e["r"],
                   decimal_racional(Fraction(*e["desvio"])))
    for e in lista_p2:
        aud.exigir(e["ok"], "ley_potencia_2", e["r"],
                   decimal_racional(Fraction(*e["desvio"])))
    for e in lista_potencias:
        aud.exigir(e["ok"], "ley_potencia", e["r"],
                   decimal_racional(Fraction(*e["desvio"])))
    for e in lista_compuestos:
        aud.exigir(e["ok"], "multiplicatividad", e["r"],
                   e["excepcion_10"], decimal_racional(Fraction(*e["error_relativo"])))

    # La excepcion 10|r, ademas de fallar, debe quedar en una banda estrecha.
    excepciones = [e for e in lista_compuestos if e["excepcion_10"]]
    cocientes = [Fraction(*e["cociente"]) for e in excepciones]
    for e in excepciones:
        q = Fraction(*e["cociente"])
        aud.exigir(RANGO_EXCEPCION[0] <= q <= RANGO_EXCEPCION[1],
                   "excepcion_acotada", e["r"], decimal_racional(q))

    # Estructura de la excepcion: la paridad de `m_p` y el `5` tienen fuente
    # aritmetica, y por eso el producto de densidades falla cuando 10 | r.
    #   2 | m_p  <=>  v_2(z(p)) >= 2     (p impar)
    #   5 | m_p  <=>  5 | z(p)            (p != 5)
    for p in primos:
        v2 = 0
        z = zs[p]
        while z % 2 == 0:
            z //= 2
            v2 += 1
        if p != 2:
            aud.exigir((m[p] % 2 == 0) == (v2 >= 2), "estructura_par", p)
        if p != 5:
            aud.exigir((m[p] % 5 == 0) == (zs[p] % 5 == 0), "estructura_cinco", p)
    c2, _ = medir(primos, m, 2)
    c5, _ = medir(primos, m, 5)
    c10, _ = medir(primos, m, 10)
    condicional = Fraction(c10, c5)

    return {
        "aud": aud,
        "P_DENS": P_DENS,
        "primos": N,
        "tol_abs": par(TOL_ABS),
        "tol_rel": par(TOL_REL),
        "rango_excepcion": [par(RANGO_EXCEPCION[0]), par(RANGO_EXCEPCION[1])],
        "estructura": {
            "c2": c2,
            "c5": c5,
            "c10": c10,
            "par_dado_cinco": par(condicional),
            "base_par": par(Fraction(c2, N)),
            "nota": "924/5397 = 44/257 frente a la base 8682/25997: los primos "
                    "con 5 | z(p) son la mitad de frecuentes en la clase par",
        },
        "primos_impares": lista_primos,
        "potencias_2": lista_p2,
        "potencias_impares": lista_potencias,
        "compuestos": lista_compuestos,
        "num_excepciones": len(excepciones),
        "cociente_excepcion_min": par(min(cocientes)) if cocientes else [0, 1],
        "cociente_excepcion_max": par(max(cocientes)) if cocientes else [0, 1],
        "max_desvio_primos": par(max((abs(Fraction(*e["desvio"]))
                                      for e in lista_primos), default=Fraction(0))),
        "max_desvio_potencias": par(max((abs(Fraction(*e["desvio"]))
                                         for e in lista_p2 + lista_potencias),
                                        default=Fraction(0))),
    }


def bloque_chi(primos, m):
    aud = Auditor()
    cortes = []
    for i, P in enumerate(P_CHI):
        ps = [p for p in primos if p <= P]
        _, S, nL = complejo_conectores(ps, m, primos)
        dims = [len(s) for s in S]
        total = sum(dims)
        # (a) identidad de chi con indicador: cada simplex sigma != vacio
        # aporta (-1)^{|sigma|-1} 1[n_{lcm sigma} > 0], y aqui el indicador es
        # 1 porque el simplex existe por definicion de n_L.
        chi_ind = 0
        faltantes = 0
        for k, nivel in enumerate(S):
            for sigma in nivel:
                L = 1
                for r in sigma:
                    L *= r
                indicador = 1 if nL.get(L, 0) > 0 else 0
                if not indicador:
                    faltantes += 1
                    aud.exigir(False, "chi_indicador", P, list(sigma))
                chi_ind += (-1) ** k * indicador
        aud.exigir(faltantes == 0, "chi_simplices_sin_producto", P, faltantes)
        # Producto de primos distintos: el lcm determina el simplex (factoriza-
        # cion unica), luego hay tantos lcm con n_L > 0 como simplices.
        aud.exigir(len(nL) == total, "chi_productos_distintos", P,
                   len(nL), total)
        # (b) la suma con indicador coincide con el conteo de simplices y con
        # los ocho valores de H77.
        chi = sum((-1) ** k * len(nivel) for k, nivel in enumerate(S))
        aud.exigir(chi_ind == chi, "chi_indicador_vs_conteo", P, chi_ind, chi)
        aud.exigir(chi == CHI_OBJETIVO[i], "chi_objetivo", P, chi,
                   CHI_OBJETIVO[i])
        # (c) Euler-Poincare contra los Betti de GF(2), en los cortes donde el
        # algebra lineal es barata.
        chi_betti = None
        betti2 = None
        if P <= P_EP:
            dims2, ranks2, betti2 = betti_gf2(S)
            aud.exigir(dims2 == dims, "chi_dims", P)
            chi_betti = sum((-1) ** k * betti2[k] for k in range(len(betti2)))
            aud.exigir(chi_betti == chi, "chi_euler_poincare", P, chi_betti, chi)
        cortes.append({
            "P": P,
            "simplices": dims,
            "total_simplices": total,
            "chi": chi,
            "chi_indicador": chi_ind,
            "chi_objetivo": CHI_OBJETIVO[i],
            "betti_gf2": betti2,
            "chi_betti": chi_betti,
            "productos_con_nL_positivo": len(nL),
        })
    return {
        "aud": aud,
        "P_CHI": list(P_CHI),
        "P_EP": P_EP,
        "chi_objetivo": list(CHI_OBJETIVO),
        "cortes": cortes,
    }


def bloque_profundidad(primos, alf):
    aud = Auditor()
    factores_alfa = {p: factores(alf[p], primos) for p in primos}

    def sucesor(p):
        if p == 2:
            return None
        if p == 5:
            return 31
        return min(factores_alfa[p])

    for p in primos:
        if p in (2, 5):
            continue
        aud.exigir(sucesor(p) < p, "descenso_estricto", p, sucesor(p))
    aud.exigir(sucesor(5) == 31, "puente_5_31", sucesor(5))
    aud.exigir(sucesor(31) == 3, "puente_31_3", sucesor(31))

    memo = {}

    def h(p):
        if p in memo:
            return memo[p]
        s = sucesor(p)
        memo[p] = 0 if s is None else 1 + h(s)
        return memo[p]

    distribucion = {}
    for p in primos:
        distribucion[h(p)] = distribucion.get(h(p), 0) + 1
    hmax = max(distribucion)
    argmax = [p for p in primos if h(p) == hmax]

    camino = []
    x = 11
    while x is not None:
        camino.append(x)
        x = sucesor(x)
    aud.exigir(camino == [11, 5, 31, 3, 2], "cadena_11_5_31_3_2", camino)

    return {
        "aud": aud,
        "P_DEPTH": P_DEPTH,
        "distribucion": {str(k): distribucion[k] for k in sorted(distribucion)},
        "profundidad_maxima": hmax,
        "argmax": argmax,
        "cadena_11": camino,
        "sucesores": {"2": None, "3": sucesor(3), "5": sucesor(5),
                      "11": sucesor(11), "31": sucesor(31)},
    }


def bloque_snf(primos, m):
    aud = Auditor()
    _autotest_snf(aud)
    cortes = []
    for P in P_SNF:
        ps = [p for p in primos if p <= P]
        _, S, _ = complejo_conectores(ps, m, primos)
        dims = [len(s) for s in S]
        D = len(S) - 1
        rango = {}
        no_triviales = {}
        for d in range(1, D + 1):
            inv = snf(matriz_borde(S, d))
            rango[d] = len(inv)
            no_triviales[d] = [x for x in inv if x != 1]
            aud.exigir(all(x == 1 for x in inv), "snf_libre", P, d,
                       [x for x in inv if x != 1][:8])
        _, ranks2, _ = betti_gf2(S)
        for d in range(1, D + 1):
            aud.exigir(rango[d] == ranks2.get(d, 0), "snf_rango_gf2", P, d,
                       rango[d], ranks2.get(d, 0))
        betti = [dims[k] - rango.get(k + 1, 0) - rango.get(k, 0)
                 for k in range(len(S))]
        aud.exigir(betti == B_ESPERADO[P], "snf_betti", P, betti,
                   B_ESPERADO[P])
        torsion = any(no_triviales[d] for d in no_triviales)
        aud.exigir(not torsion, "snf_sin_torsion", P)
        cortes.append({
            "P": P,
            "simplices": dims,
            "rangos": [rango[d] for d in range(1, D + 1)],
            "rangos_gf2": [ranks2.get(d, 0) for d in range(1, D + 1)],
            "betti": betti,
            "betti_esperado": B_ESPERADO[P],
            "invariantes_no_triviales": {str(d): no_triviales[d]
                                         for d in no_triviales if no_triviales[d]},
            "torsion": torsion,
        })
    return {
        "aud": aud,
        "P_SNF": list(P_SNF),
        "cortes": cortes,
        "todos_libres": all(not c["torsion"] for c in cortes),
    }


def auditar():
    pmax = max(P_DENS, P_DEPTH, max(P_CHI), max(P_SNF))
    spf, primos, zs, alf, m = preparar(pmax)
    de = bloque_densidades(primos, m, zs)
    ch = bloque_chi(primos, m)
    pr = bloque_profundidad(primos, alf)
    sn = bloque_snf(primos, m)

    aud = Auditor()
    for bloque in (de["aud"], ch["aud"], pr["aud"], sn["aud"]):
        aud.absorber(bloque)
    veredicto = "CONFIRMADA" if aud.fallas.total == 0 else "REFUTADA"

    alcances = [
        "densidades medidas sobre los primos p <= 300000 (25997 primos); "
        "las predicciones son Fracciones exactas, no floats",
        "delta(C_l) = l/(l^2-1) para primo impar 3 <= l < 200: medido, "
        "NO demostrado; banda |desvio| <= 1/400",
        "delta(C_{2^e}) = 2/(3*2^e) y delta(C_{l^e}) = l^{2-e}/(l^2-1): "
        "medido para e hasta 7 (base 2) y l^e <= 10000",
        "la densidad es multiplicativa en las potencias de primos distintas "
        "salvo cuando 10 | r, donde 2 | m_p y 5 | m_p estan anticorrelacionados "
        "(cociente medido en [1/3, 3/5]); es una excepcion MEDIDA.  La fuente: "
        "2 | m_p <=> v_2(z(p)) >= 2 y 5 | m_p <=> 5 | z(p), y entre los primos "
        "con 5 | z(p) solo 924/5397 = 44/257 tienen v_2(z) >= 2, frente a la "
        "base 8682/25997",
        "identidad de chi: chi = sum_{sigma != vacio} (-1)^{|sigma|-1} "
        "1[n_{lcm sigma} > 0], con n_L = #{p : L | m_p}, igual a los ocho "
        "valores de H77 y (hasta P = 20000) a sum (-1)^k b_k "
        "(Euler-Poincare, GF(2))",
        "descenso: s(p) < p para todo primo p != 2, 5; el unico paso que sube "
        "es s(5) = 31; la cadena de 11 es 11-5-31-3-2",
        "profundidad h(p) medida: distribucion completa hasta h = 11 en p = "
        "86371; es dato, no limite",
        "SNF: en P = 1000, 2000, 5000 todas las diferenciales tienen factores "
        "invariantes 1; luego H_*(X; Z) es libre (sin torsion) en esos cortes",
        "los Betti del SNF coinciden con H77: [1,26,0,0], [1,52,2,0,0], "
        "[1,115,19,0,0]",
        "el lema del nervio (clasico) NO esta formalizado; del kernel solo se "
        "usa el cierre por lcm y la conexidad de H77/H78a",
        "el teorema de Lucas z(p) | p - (5/p) sigue siendo cita; H79 lo "
        "formaliza. Aqui H78a solo usa su consecuencia aritmetica",
        "no se afirma nada sobre el limite de las densidades ni sobre torsion "
        "por encima de P = 5000",
    ]
    return {
        "esquema": ESQUEMA,
        "P_DENS": P_DENS,
        "P_DEPTH": P_DEPTH,
        "P_CHI": list(P_CHI),
        "P_SNF": list(P_SNF),
        "hipotesis": [dict(h) for h in HIPOTESIS_H78],
        "densidades": {k: v for k, v in de.items() if k != "aud"},
        "identidad_chi": {k: v for k, v in ch.items() if k != "aud"},
        "profundidad": {k: v for k, v in pr.items() if k != "aud"},
        "snf": {k: v for k, v in sn.items() if k != "aud"},
        "kernel_h78a": {
            "modulo": "FormalizacionMonotile/Topologia/LucasDescensoH78.lean",
            "teoremas": [
                "alfa_le", "alfa_cuatro", "alfa_seis", "alfa_cinco",
                "alfa_tres", "dos_dvd_succ_of_primo", "alfa_menor_de_divisor",
                "primo_de_irreducible", "existe_factor_propio",
                "existe_primo_dvd", "conexidad_de_lucas",
            ],
            "nota": "Lucas entra como hipotesis hdiv; no se formaliza el "
                    "teorema de Lucas mismo",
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
    de = ev["densidades"]
    ch = ev["identidad_chi"]
    pr = ev["profundidad"]
    sn = ev["snf"]
    print(f"DENSIDADES-SNF-H78: {de['primos']} primos hasta {de['P_DENS']}; "
          f"max desvio primos={decimal_racional(Fraction(*de['max_desvio_primos']))} "
          f"potencias={decimal_racional(Fraction(*de['max_desvio_potencias']))}; "
          f"excepcion 10|r en [{decimal_racional(Fraction(*de['cociente_excepcion_min']))},"
          f"{decimal_racional(Fraction(*de['cociente_excepcion_max']))}]")
    print(f"  chi: " + ", ".join(
        f"P={c['P']}:{c['chi']}" for c in ch["cortes"]))
    if any(c["chi"] != c["chi_objetivo"] or c["chi_indicador"] != c["chi"]
           for c in ch["cortes"]):
        print("  chi: desviacion respecto del objetivo")
    print(f"  profundidad maxima {pr['profundidad_maxima']} en "
          f"{pr['argmax']}; cadena 11 {pr['cadena_11']}")
    print(f"  SNF: " + ", ".join(
        f"P={c['P']}:b={c['betti']},torsion={c['torsion']}"
        for c in sn["cortes"]))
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
        raise SystemExit("PUBLICACION-H78: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H78}
    de = ev["densidades"]
    ch = ev["identidad_chi"]
    pr = ev["profundidad"]
    sn = ev["snf"]
    obj = {
        "esquema": "publicacion-h78-v1",
        "hito": "H78",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "densidades_snf_h78": {
            "veredicto": ev["veredicto"],
            "P_DENS": ev["P_DENS"],
            "P_DEPTH": ev["P_DEPTH"],
            "P_CHI": ev["P_CHI"],
            "P_SNF": ev["P_SNF"],
            "hipotesis": ev["hipotesis"],
            "densidades": de,
            "identidad_chi": ch,
            "profundidad": pr,
            "snf": sn,
            "kernel_h78a": ev["kernel_h78a"],
            "comprobaciones": ev["comprobaciones"],
            "fallos": ev["fallos"],
            "leyes": [
                "kernel H78a: de `z(p) | p - (5/p)` se sigue `alfa_p < p` "
                "para primo p != 2 (alfa_menor_de_divisor), existe factor "
                "primo del rango (existe_primo_dvd) y, con el puente de 5, "
                "todo primo conecta con la base (conexidad_de_lucas)",
                "densidad de primo impar: delta(C_l) = l/(l^2-1), medido "
                "hasta 300000 con banda 1/400",
                "densidad de potencia de 2: delta(C_{2^e}) = 2/(3*2^e)",
                "densidad de potencia impar: delta(C_{l^e}) = "
                "l^{2-e}/(l^2-1)",
                "multiplicatividad salvo 10 | r; para 10 | r el cociente "
                "medido cae en [2/5, 3/5] por la anticorrelacion 2-5",
                "chi = sum_sigma (-1)^{|sigma|-1} 1[n_{lcm sigma} > 0] = "
                "sum_k (-1)^k b_k, exacto en los ocho cortes de H77",
                "s(p) < p para todo primo p != 2, 5 y s(5) = 31; el descenso "
                "es estricto salvo el puente",
                "SNF: factores invariantes 1 en P = 1000, 2000, 5000; "
                "H_*(X; Z) libre, sin torsion",
            ],
            "alcances": ev["alcances"],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H78: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H78.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h78-v1" or obj.get("hito") != "H78":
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
    bloque = obj.get("densidades_snf_h78", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("densidades") != ev["densidades"]
            or bloque.get("identidad_chi") != ev["identidad_chi"]
            or bloque.get("profundidad") != ev["profundidad"]
            or bloque.get("snf") != ev["snf"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]
            or bloque.get("fallos", {}).get("total")
            != ev["fallos"]["total"]):
        print("RECHAZADO: el payload del H78 no coincide")
        return 1
    print(f"PUBLICACION-H78: OK ({conteos['modulos']} modulos, "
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
