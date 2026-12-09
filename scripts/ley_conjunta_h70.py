#!/usr/bin/env python3
"""Auditor de la ley conjunta de valuaciones de la escalera del prisma (H70).

  python3 -B scripts/ley_conjunta_h70.py --verificar
  python3 -B scripts/ley_conjunta_h70.py --emitir-publicacion
  python3 -B scripts/ley_conjunta_h70.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `fractions`, `hashlib`,
`json`, `math` (solo `isqrt`) y `sys`.  Recalcula desde cero, con aritmetica
exacta, la hipotesis estructural de H70.

Convenio: `n = p - (3/p) = 2^s u`, `u` impar, `T_p` el periodo minimo de
`M = [[2,3],[1,2]]` modulo `p`, `chi6 = (6/p)`, `c = p mod 24`.

## La ley

H69 midio cada primo por separado.  H70 ensaya **una sola** ley conjunta.  La
hipotesis ingenua es que `T_p` se distribuye como el orden de un elemento
uniforme del grupo ciclico `C_n`:

    P(T_p = d) = phi(d) / n        (d | n).

Esa ley es **falsa**: predice `P(2 | T_p) = 1 - 2^(-s)`, pero H69 obliga a
`v_2(T_p) = s` cuando `chi6 = -1` y a `v_2(T_p) <= s - 1` cuando `chi6 = +1`.
La 2-parte no es libre; es un dato independiente, no un corolario de `phi`.

La ley correcta conserva `phi` y **restringe su soporte 2-adico**:

    P(T_p = d) = 2 phi(d) / n      si d | n y v_2(d) esta en el lado de chi6,
               = 0                 en el otro lado.

Cada mitad tiene masa `phi` exactamente `n/2`:

    sum_{j < s} phi(2^j) = 2^(s-1)   y   phi(2^s) = 2^(s-1),

de donde `2 phi(d)/n` suma 1 sobre el lado valido.  Esta es la unica ley, sin
parametros libres: `phi` (multiplicativa) mas un bit clasico, `chi6`.

## Tramos

  * Deterministas.  `T_p | n`, soporte `v_q(T) <= v_q(n)`, bloqueo si
    `q no divide a n`, cota/saturacion 2-adica, tabla CRT mod 24, y las dos
    masas `phi` de las mitades 2-adicas valen `n/2` (comprobado sumando los
    divisores, no citando el teorema).

  * (a) Marginal impar.  Para `q in {3,5,7,11,13}`, con `a = v_q(n) >= 1`:

        P(q | T_p | v_q(n) = a) = 1 - q^(-a).

  * (b) Marginal 2-adica.  Con `chi6 = -1`: `v_2(T_p) = s` casi seguro.  Con
    `chi6 = +1`, para `0 <= j <= s - 1`:

        P(v_2(T_p) = j | s, chi6 = +1) = phi(2^j) / 2^(s-1),

    es decir `2^(1-s)` en `j = 0` y `2^(j-s)` en `1 <= j <= s-1`.

  * (c) Matriz truncada `(r, j)`, `l in {3,5,7}`, `r = v_l(n) >= 1`:

        P(v_l(T_p) = j | r) = l^(-r)            si j = 0,
                            = (l-1) l^(j-1-r)   si 1 <= j <= r.

    La fila cierra en 1 exacto por `1 + (l-1) sum_{i<r} l^i = l^r` (teorema
    `geom` del kernel H70).

  * (d) Independencia entre primos impares.  Para `q != q'` impares,
    condicionando a `(v_q(n), v_{q'}(n))`, el evento `q | T_p` es
    independiente de `q' | T_p`, con producto de marginales.

  * (e) Independencia 2 <-> impar.  Dada la clase `c` (que fija `s` y `chi6`),
    `v_2(T_p)` es independiente de cada `q | T_p` impar:

        P(2 | T_p  y  q | T_p | a_2, a_q) = p_2(a_2, chi6) (1 - q^(-a_q)),

    con `p_2` la marginal de (b).  Este es el test que refuta la ley ingenua y
    confirma la restringida.

  * (f) Clase mod 24.  `P(3 | T_p | c) = 3/4` si `c in {1,5,13,17}` (los unicos
    con `3 | n`) y `0` si no; y `5`, `7` son transparentes a la clase.

  * (g) Saturacion impar.  Para `q in {3,5,7,11,13}`, con `a >= 1`:

        P(v_q(T_p) = v_q(n) | a) = 1 - 1/q,

    el factor `(q-1)/q` de `phi(n)/n`.  Junto con (d) y (e) da la mitad impar
    de `2 phi(n)/n`; la 2-parte la fija (b).

Las leyes deterministas se exigen con 0 fallos.  Las leyes de densidad son de
tipo Artin-Hooley: se contrastan con `z^2 = diff^2 N / (mod (1-mod))` exacto,
celda por celda con esperado >= 5, y se exige `z^2 <= 25` en todas.  `z^2` es
una `Fraction`: cero coma flotante.
"""
import hashlib
import json
import math
import sys
from fractions import Fraction

ESQUEMA = "ley-conjunta-h70-v2"
EVIDENCIA = "EVIDENCIA_LEY_CONJUNTA_H70.json"
PUBLICACION = "PUBLICACION_H70.json"
ARCHIVOS_PUBLICACION_H70 = (
    "FormalizacionMonotile/Topologia/LeyConjuntaH70.lean",
    "FormalizacionMonotile/Topologia/TorreKummerH69.lean",
    "FormalizacionMonotile.lean",
    "scripts/ley_conjunta_h70.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
)

MAX = 1000000
Z2_MAX = Fraction(25, 1)          # 5 desviaciones tipicas
ESPERADO_MIN = Fraction(5, 1)     # regla normal clasica
QS = (2, 3, 5, 7, 11, 13)         # primos del test marginal / independencia
IMPARES = (3, 5, 7, 11, 13)       # primos impares del test
PRIMOS_TRUNCADOS = (3, 5, 7)      # primos de la matriz truncada (r, j)
CLASES24 = (1, 5, 7, 11, 13, 17, 19, 23)
CON_TRES = (1, 5, 13, 17)
S_MAX_DOS = 10                    # estratos 2-adicos con muestra suficiente


# --- Aritmetica exacta --------------------------------------------------

def criba(n):
    es = bytearray([1]) * (n + 1)
    es[0] = es[1] = 0
    i = 2
    while i * i <= n:
        if es[i]:
            es[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
        i += 1
    return [i for i in range(n + 1) if es[i]]


def menor_factor(n):
    spf = list(range(n + 1))
    i = 2
    while i * i <= n:
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    return spf


def factores(n, spf):
    """Factorizacion exacta `[(q, e)]` con `q` creciente."""
    out = []
    while n > 1:
        q = spf[n]
        e = 0
        while n % q == 0:
            n //= q
            e += 1
        out.append((q, e))
    return out


def factores_distintos(n, spf):
    return [q for q, _ in factores(n, spf)]


def valoracion(n, l):
    k = 0
    while n % l == 0:
        n //= l
        k += 1
    return k


def phi(n, spf):
    out = n
    for q in factores_distintos(n, spf):
        out -= out // q
    return out


def pares_divisor_phi(n, spf):
    """`[(d, phi(d), e_2(d))]` para todo `d | n`, sin enumerar y factorizar
    dos veces: `phi` se propaga por multiplicatividad."""
    pares = [(1, 1, 0)]
    for q, e in factores(n, spf):
        phi_qk = [1]
        for k in range(1, e + 1):
            phi_qk.append(q ** (k - 1) * (q - 1))
        nuevos = []
        for d, ph, e2 in pares:
            for k in range(e + 1):
                nuevos.append((d * q ** k, ph * phi_qk[k],
                               e2 + (k if q == 2 else 0)))
        pares = nuevos
    return pares


IDENTIDAD = (1, 0, 0, 1)
M = (2, 3, 1, 2)


def mul(X, Y, p):
    return ((X[0] * Y[0] + X[1] * Y[2]) % p,
            (X[0] * Y[1] + X[1] * Y[3]) % p,
            (X[2] * Y[0] + X[3] * Y[2]) % p,
            (X[2] * Y[1] + X[3] * Y[3]) % p)


def potencia(X, e, p):
    R = IDENTIDAD
    B = X
    while e:
        if e & 1:
            R = mul(R, B, p)
        B = mul(B, B, p)
        e >>= 1
    return R


def simbolo(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def orden(p, spf):
    n0 = p - simbolo(3, p)
    T = n0
    for q in factores_distintos(n0, spf):
        while T % q == 0 and potencia(M, T // q, p) == IDENTIDAD:
            T //= q
    minimal = all(potencia(M, T // q, p) != IDENTIDAD
                  for q in factores_distintos(T, spf))
    return T, minimal


def frac(fr):
    fr = Fraction(fr)
    return [fr.numerator, fr.denominator]


def dec_raiz(fr, digitos=3):
    """Decimal de `sqrt(fr)` con aritmetica entera (solo presentacion)."""
    fr = Fraction(fr)
    if fr < 0:
        return "-" + dec_raiz(-fr, digitos)
    escala = 10 ** (2 * digitos)
    v = math.isqrt(fr.numerator * escala // fr.denominator)
    return "%d.%0*d" % (v // 10 ** digitos, digitos, v % 10 ** digitos)


# --- Recoleccion base ---------------------------------------------------

def recolectar(primos, spf):
    datos = []
    for p in primos:
        if p < 5 or p >= MAX:
            continue
        e3 = simbolo(3, p)
        n = p - e3
        T, minimal = orden(p, spf)
        d = {
            "p": p, "n": n, "e3": e3, "T": T, "minimal": minimal,
            "s": valoracion(n, 2), "chi6": simbolo(6, p), "c": p % 24,
            "aq": {}, "jq": {},
        }
        for q in QS:
            d["aq"][q] = valoracion(n, q)
            d["jq"][q] = valoracion(T, q)
        datos.append(d)
    return datos


# --- Utiles de contraste ------------------------------------------------

def chi2(n, cuenta, mod):
    """`z^2 = (obs - mod)^2 n / (mod (1 - mod))`, exacto; `None` si `mod` es 0 o 1."""
    if not (0 < mod < 1):
        return None
    obs = Fraction(cuenta, n)
    diff = obs - mod
    return diff * diff * n / (mod * (1 - mod))


def elegible(n, mod):
    return 0 < mod < 1 and n * mod >= ESPERADO_MIN and n * (1 - mod) >= ESPERADO_MIN


def celda(n, cuenta, mod):
    obs = Fraction(cuenta, n)
    z2 = chi2(n, cuenta, mod)
    return {
        "n": n, "cuenta": cuenta,
        "emp": frac(obs), "modelo": frac(mod), "diff": frac(obs - mod),
        "z2": None if z2 is None else frac(z2),
        "probada": bool(elegible(n, mod)),
    }


class Marcador:
    def __init__(self):
        self.fallos = []
        self.probadas = 0
        self.max_z2 = Fraction(0)

    def exigir(self, cond, etiqueta, *detalle):
        if not cond:
            self.fallos.append([etiqueta, *detalle])

    def puntuar(self, fila, etiqueta, *detalle):
        if not fila["probada"]:
            return
        self.probadas += 1
        z2 = Fraction(*fila["z2"])
        if z2 > self.max_z2:
            self.max_z2 = z2
        if z2 > Z2_MAX:
            self.fallos.append([etiqueta, *detalle, fila["z2"]])


# --- Deterministas ------------------------------------------------------

def masa_dos_adica(d):
    """`(bajo, alto)`: masa `phi` del lado `v_2 <= s-1` y del lado `v_2 = s`."""
    s = d["s"]
    bajo = alto = 0
    for _, ph, e2 in d["divisores"]:
        if e2 <= s - 1:
            bajo += ph
        else:
            alto += ph
    return bajo, alto


def auditar_deterministas(datos):
    m = Marcador()
    comprobaciones = 0
    regimes = {1: "s>=3", 7: "s>=3", 13: "s=2", 19: "s=2",
               5: "s=1", 11: "s=1", 17: "s=1", 23: "s=1"}
    masas = [0, 0, 0]  # (n comprobados, mitad baja == n/2, total == n)
    for d in datos:
        comprobaciones += 1
        p, n, T = d["p"], d["n"], d["T"]
        m.exigir(d["minimal"], "no_minimal", p, T)
        m.exigir(n % T == 0, "T_no_divide_n", p, T, n)
        m.exigir(d["c"] in CLASES24, "clase_fuera", p, d["c"])
        for q in QS:
            a, j = d["aq"][q], d["jq"][q]
            m.exigir(j <= a, "soporte_valuacion", p, q, a, j)
            if a == 0:
                m.exigir(j == 0, "bloqueo", p, q, T)
        reg = regimes[d["c"]]
        if reg == "s>=3":
            m.exigir(d["s"] >= 3, "crt_s", p, d["c"], d["s"])
        elif reg == "s=2":
            m.exigir(d["s"] == 2, "crt_s", p, d["c"], d["s"])
        else:
            m.exigir(d["s"] == 1, "crt_s", p, d["c"], d["s"])
        m.exigir((n % 3 == 0) == (d["c"] in CON_TRES), "crt_tres", p, d["c"])
        # la 2-parte sigue el lado de chi6 (H69), reafirmado aqui
        if d["chi6"] == 1:
            m.exigir(d["jq"][2] <= d["s"] - 1, "cota_chi6_mas", p, d["s"],
                     d["jq"][2])
        else:
            m.exigir(d["jq"][2] == d["s"], "saturacion_chi6_menos", p, d["s"],
                     d["jq"][2])
        # normalizacion: las dos mitades 2-adicas tienen masa phi = n/2
        bajo, alto = masa_dos_adica(d)
        total = bajo + alto
        masas[0] += 1
        masas[1] += 1 if (bajo == n // 2 and alto == n // 2) else 0
        masas[2] += 1 if total == n else 0
        m.exigir(bajo == n // 2, "masa_mitad_baja", p, n, bajo)
        m.exigir(alto == n // 2, "masa_mitad_alta", p, n, alto)
        m.exigir(total == n, "masa_total", p, n, total)
    return {
        "primos": len(datos),
        "comprobaciones": comprobaciones,
        "masas": {"primos": masas[0], "mitad_baja_ok": masas[1],
                  "total_ok": masas[2]},
        "fallos": m.fallos,
    }


# --- Tramo (a): marginal impar exacta por estrato -----------------------

def auditar_tramo_a(datos):
    m = Marcador()
    bloques = []
    for q in IMPARES:
        grupos = {}
        for d in datos:
            a = d["aq"][q]
            if a == 0:
                continue
            g = grupos.setdefault(a, [0, 0])
            g[0] += 1
            if d["jq"][q] >= 1:
                g[1] += 1
        filas = []
        for a in sorted(grupos):
            N, obs = grupos[a]
            mod = Fraction(1) - Fraction(1, q ** a)
            f = celda(N, obs, mod)
            f["a"] = a
            filas.append(f)
            m.puntuar(f, "a_z2", q, a)
        bloques.append({"q": q, "filas": filas})
    return {"bloques": bloques, "fallos": m.fallos,
            "max_z2": frac(m.max_z2), "max_z": dec_raiz(m.max_z2),
            "celdas_probadas": m.probadas}


# --- Tramo (b): marginal 2-adica (ley H69 por estrato) -----------------

def masa_dos_parcial(s):
    """`sum_{j < s} phi(2^j) = 2^(s-1)` y `phi(2^s) = 2^(s-1)`."""
    bajo = sum((1 if j == 0 else 2 ** (j - 1)) for j in range(s))
    return bajo, 2 ** (s - 1)


def auditar_tramo_b(datos):
    m = Marcador()
    estratos = {}
    for d in datos:
        estratos.setdefault((d["chi6"], d["s"]), []).append(d)
    filas = []
    for (chi6, s) in sorted(estratos):
        ds = estratos[(chi6, s)]
        N = len(ds)
        bajo, alto = masa_dos_parcial(s)
        m.exigir(bajo == alto, "b_masa_dos", s, bajo, alto)
        if chi6 == -1:
            obs = sum(1 for d in ds if d["jq"][2] == s)
            m.exigir(obs == N, "b_dos_saturada", s, N, obs)
            filas.append({"chi6": chi6, "s": s, "total": N,
                          "saturados": obs, "modelo": [1, 1],
                          "celdas": []})
            continue
        celdas = []
        for j in range(0, s):
            mod = (Fraction(1, alto) if j == 0
                   else Fraction(2 ** (j - 1), alto))
            obs = sum(1 for d in ds if d["jq"][2] == j)
            f = celda(N, obs, mod)
            f["j"] = j
            celdas.append(f)
            m.puntuar(f, "b_z2", s, j)
        suma = sum((Fraction(*f["modelo"]) for f in celdas), Fraction(0))
        m.exigir(suma == 1, "b_fila_no_cierra", s, frac(suma))
        filas.append({"chi6": chi6, "s": s, "total": N,
                      "masa_bajo": bajo, "masa_alto": alto,
                      "celdas": celdas, "suma_modelo": frac(suma)})
    return {"estratos": filas, "fallos": m.fallos,
            "max_z2": frac(m.max_z2), "max_z": dec_raiz(m.max_z2),
            "celdas_probadas": m.probadas}


# --- Tramo (c): matriz truncada (r, j) ---------------------------------

def modelo_nivel(l, r, j):
    if j == 0:
        return Fraction(1, l ** r)
    if 1 <= j <= r:
        return Fraction((l - 1) * l ** (j - 1), l ** r)
    return Fraction(0)


def auditar_tramo_c(datos):
    m = Marcador()
    bloques = []
    for l in PRIMOS_TRUNCADOS:
        estratos = {}
        for d in datos:
            r = d["aq"][l]
            if r == 0:
                continue
            e = estratos.setdefault(r, {})
            j = d["jq"][l]
            e[j] = e.get(j, 0) + 1
        filas_por_r = []
        for r in sorted(estratos):
            hist = estratos[r]
            N = sum(hist.values())
            celdas = []
            suma = Fraction(0)
            for j in range(0, r + 1):
                mod = modelo_nivel(l, r, j)
                suma += mod
                f = celda(N, hist.get(j, 0), mod)
                f["r"], f["j"] = r, j
                celdas.append(f)
                m.puntuar(f, "c_z2", l, r, j)
            m.exigir(suma == 1, "c_fila_no_cierra", l, r, frac(suma))
            for j in hist:
                m.exigir(j <= r, "c_j_fuera", l, r, j, hist[j])
            filas_por_r.append({"r": r, "total": N, "celdas": celdas,
                                "suma_modelo": frac(suma)})
        bloques.append({"l": l, "estratos": filas_por_r})
    return {"bloques": bloques, "fallos": m.fallos,
            "max_z2": frac(m.max_z2), "max_z": dec_raiz(m.max_z2),
            "celdas_probadas": m.probadas}


# --- Tramo (d): independencia entre primos impares ---------------------

def auditar_tramo_d(datos):
    m = Marcador()
    pares = [(q1, q2) for i, q1 in enumerate(IMPARES)
             for q2 in IMPARES[i + 1:]]
    bloques = []
    for (q1, q2) in pares:
        grupos = {}
        for d in datos:
            a1, a2 = d["aq"][q1], d["aq"][q2]
            if a1 == 0 or a2 == 0:
                continue
            key = (a1, a2)
            g = grupos.setdefault(key, [0, 0])
            g[0] += 1
            if d["jq"][q1] >= 1 and d["jq"][q2] >= 1:
                g[1] += 1
        filas = []
        for key in sorted(grupos):
            a1, a2 = key
            N, obs = grupos[key]
            mod = (Fraction(1) - Fraction(1, q1 ** a1)) * \
                  (Fraction(1) - Fraction(1, q2 ** a2))
            f = celda(N, obs, mod)
            f["a1"], f["a2"] = a1, a2
            filas.append(f)
            m.puntuar(f, "d_z2", q1, q2, a1, a2)
        bloques.append({"q1": q1, "q2": q2, "filas": filas})
    return {"pares": bloques, "fallos": m.fallos,
            "max_z2": frac(m.max_z2), "max_z": dec_raiz(m.max_z2),
            "celdas_probadas": m.probadas}


# --- Tramo (e): independencia 2 <-> impar dada la clase ----------------

def marginal_dos(s, chi6):
    """Marginal de (b), como `Fraction` (0 o 1 en casos degenerados)."""
    if chi6 == -1:
        return Fraction(1)
    if s == 1:
        return Fraction(0)
    return Fraction(1) - Fraction(1, 2 ** (s - 1))


def auditar_tramo_e(datos):
    m = Marcador()
    bloques = []
    for q in IMPARES:
        filas2 = []
        for c in CLASES24:
            ds = [d for d in datos if d["c"] == c and d["aq"][q] >= 1]
            if not ds:
                continue
            chi6 = ds[0]["chi6"]
            grupos2 = {}
            for d in ds:
                key = (d["aq"][2], d["aq"][q])
                g = grupos2.setdefault(key, [0, 0])
                g[0] += 1
                if d["jq"][2] >= 1 and d["jq"][q] >= 1:
                    g[1] += 1
            for key in sorted(grupos2):
                a2, aq = key
                N, obs = grupos2[key]
                p2 = marginal_dos(a2, chi6)
                mod = p2 * (Fraction(1) - Fraction(1, q ** aq))
                f = celda(N, obs, mod)
                f["c"], f["a2"], f["aq"] = c, a2, aq
                f["p2"] = frac(p2)
                filas2.append(f)
                m.puntuar(f, "e_z2", q, c, a2, aq)
        bloques.append({"q": q, "filas": filas2})
    return {"bloques": bloques, "fallos": m.fallos,
            "max_z2": frac(m.max_z2), "max_z": dec_raiz(m.max_z2),
            "celdas_probadas": m.probadas}


# --- Tramo (f): clase mod 24 -------------------------------------------

def auditar_tramo_f(datos):
    m = Marcador()
    clases = {}
    for d in datos:
        clases.setdefault(d["c"], []).append(d)
    celdas = []
    for c in CLASES24:
        ds = clases.get(c, [])
        N = len(ds)
        obs3 = sum(1 for d in ds if d["jq"][3] >= 1)
        mod3 = Fraction(3, 4) if c in CON_TRES else Fraction(0)
        f3 = celda(N, obs3, mod3)
        m.exigir((c in CON_TRES) == (mod3 > 0), "f_tres_clase", c)
        m.exigir((N > 0), "f_clase_vacia", c)
        m.puntuar(f3, "f_z2_tres", c)
        transparencia = []
        for q in (5, 7):
            grupos = {}
            for d in ds:
                a = d["aq"][q]
                if a == 0:
                    continue
                g = grupos.setdefault(a, [0, 0])
                g[0] += 1
                if d["jq"][q] >= 1:
                    g[1] += 1
            for a in sorted(grupos):
                Ng, obsg = grupos[a]
                mod = Fraction(1) - Fraction(1, q ** a)
                f = celda(Ng, obsg, mod)
                f["q"], f["a"] = q, a
                transparencia.append(f)
                m.puntuar(f, "f_z2_57", c, q, a)
        celdas.append({"c": c, "total": N, "tres_dividen_n": c in CON_TRES,
                       "marginal_tres": f3,
                       "transparencia_57": transparencia})
    return {"clases": celdas, "fallos": m.fallos,
            "max_z2": frac(m.max_z2), "max_z": dec_raiz(m.max_z2),
            "celdas_probadas": m.probadas}


# --- Tramo (g): saturacion impar ---------------------------------------

def auditar_tramo_g(datos):
    m = Marcador()
    bloques = []
    for q in IMPARES:
        N = obs = 0
        for d in datos:
            a = d["aq"][q]
            if a == 0:
                continue
            N += 1
            if d["jq"][q] == a:
                obs += 1
        mod = Fraction(1) - Fraction(1, q)
        f = celda(N, obs, mod)
        m.puntuar(f, "g_z2", q)
        bloques.append({"q": q, "n": N, "saturados": obs,
                        "emp": frac(Fraction(obs, N)), "modelo": frac(mod),
                        "z2": f["z2"], "probada": f["probada"]})
    return {"bloques": bloques, "fallos": m.fallos,
            "max_z2": frac(m.max_z2), "max_z": dec_raiz(m.max_z2),
            "celdas_probadas": m.probadas}


# --- Composicion --------------------------------------------------------

def auditar():
    spf = menor_factor(MAX + 2)
    primos = criba(MAX + 2)
    datos = recolectar(primos, spf)
    for d in datos:
        d["divisores"] = pares_divisor_phi(d["n"], spf)
    det = auditar_deterministas(datos)
    a = auditar_tramo_a(datos)
    b = auditar_tramo_b(datos)
    c = auditar_tramo_c(datos)
    d = auditar_tramo_d(datos)
    e = auditar_tramo_e(datos)
    f = auditar_tramo_f(datos)
    g = auditar_tramo_g(datos)
    tramos = [a, b, c, d, e, f, g]
    fallos = list(det["fallos"])
    for t in tramos:
        fallos += t["fallos"]
    max_z2 = max([Fraction(0)] + [Fraction(*t["max_z2"]) for t in tramos])
    probadas = sum(t["celdas_probadas"] for t in tramos)
    comprobaciones = det["comprobaciones"] + probadas + len(fallos)
    return {
        "esquema": ESQUEMA, "MAX": MAX,
        "deterministas": det,
        "tramo_a": a, "tramo_b": b, "tramo_c": c,
        "tramo_d": d, "tramo_e": e, "tramo_f": f, "tramo_g": g,
        "max_z2_global": frac(max_z2),
        "max_z_global": dec_raiz(max_z2),
        "z2_max": frac(Z2_MAX),
        "densidad_ok": max_z2 <= Z2_MAX,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
        "primeros_fallos": fallos[:8],
        "veredicto": "CONFIRMADA" if not fallos else "REFUTADA",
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
    det = ev["deterministas"]
    print(f"LEY-CONJUNTA-H70: {det['primos']} primos < {ev['MAX']}, "
          f"deterministas {len(det['fallos'])} fallos, "
          f"max z^2 {Fraction(*ev['max_z2_global'])} "
          f"(z ~ {ev['max_z_global']}), umbral {Z2_MAX}, "
          f"densidad_ok {ev['densidad_ok']}, "
          f"{ev['comprobaciones']} comprobaciones, veredicto {ev['veredicto']}")
    if ev["fallos"]:
        print("fallos:", ev["primeros_fallos"])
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
        raise SystemExit("PUBLICACION-H70: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H70}
    a, b, c, d, e = (ev["tramo_a"], ev["tramo_b"], ev["tramo_c"],
                     ev["tramo_d"], ev["tramo_e"])
    f, g = ev["tramo_f"], ev["tramo_g"]
    obj = {
        "esquema": "publicacion-h70-v2",
        "hito": "H70",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "ley_conjunta_h70": {
            "veredicto": ev["veredicto"],
            "MAX": ev["MAX"],
            "deterministas_primos": ev["deterministas"]["primos"],
            "deterministas_fallos": len(ev["deterministas"]["fallos"]),
            "masas": ev["deterministas"]["masas"],
            "max_z2_global": ev["max_z2_global"],
            "max_z_global": ev["max_z_global"],
            "z2_max": ev["z2_max"],
            "densidad_ok": ev["densidad_ok"],
            "comprobaciones": ev["comprobaciones"],
            "tramo_a": {
                "max_z2": a["max_z2"], "max_z": a["max_z"],
                "celdas_probadas": a["celdas_probadas"], "fallos": a["fallos"],
                "marginales": [
                    {"q": bl["q"], "filas": [
                        {"a": x["a"], "n": x["n"], "emp": x["emp"],
                         "modelo": x["modelo"], "z2": x["z2"]}
                        for x in bl["filas"]]}
                    for bl in a["bloques"]],
            },
            "tramo_b": {
                "max_z2": b["max_z2"], "max_z": b["max_z"],
                "celdas_probadas": b["celdas_probadas"], "fallos": b["fallos"],
                "estratos": [
                    {"chi6": x["chi6"], "s": x["s"], "total": x["total"],
                     "celdas": [{"j": y["j"], "n": y["n"], "emp": y["emp"],
                                 "modelo": y["modelo"], "z2": y["z2"]}
                                for y in x.get("celdas", [])]}
                    for x in b["estratos"]],
            },
            "tramo_c": {
                "max_z2": c["max_z2"], "max_z": c["max_z"],
                "celdas_probadas": c["celdas_probadas"], "fallos": c["fallos"],
                "matrices": [
                    {"l": bl["l"], "estratos": [
                        {"r": x["r"], "total": x["total"],
                         "suma_modelo": x["suma_modelo"],
                         "celdas": [{"j": y["j"], "n": y["n"], "emp": y["emp"],
                                     "modelo": y["modelo"], "z2": y["z2"]}
                                    for y in x["celdas"]]}
                        for x in bl["estratos"]]}
                    for bl in c["bloques"]],
            },
            "tramo_d": {
                "max_z2": d["max_z2"], "max_z": d["max_z"],
                "celdas_probadas": d["celdas_probadas"], "fallos": d["fallos"],
                "pares": [{"q1": bl["q1"], "q2": bl["q2"]}
                          for bl in d["pares"]],
            },
            "tramo_e": {
                "max_z2": e["max_z2"], "max_z": e["max_z"],
                "celdas_probadas": e["celdas_probadas"], "fallos": e["fallos"],
                "pares": [{"q": bl["q"]} for bl in e["bloques"]],
            },
            "tramo_f": {
                "max_z2": f["max_z2"], "max_z": f["max_z"],
                "celdas_probadas": f["celdas_probadas"], "fallos": f["fallos"],
                "clases": [{"c": x["c"], "total": x["total"],
                            "tres_dividen_n": x["tres_dividen_n"],
                            "tres_emp": x["marginal_tres"]["emp"],
                            "tres_modelo": x["marginal_tres"]["modelo"],
                            "tres_z2": x["marginal_tres"]["z2"]}
                           for x in f["clases"]],
            },
            "tramo_g": {
                "max_z2": g["max_z2"], "max_z": g["max_z"],
                "celdas_probadas": g["celdas_probadas"], "fallos": g["fallos"],
                "saturacion": [{"q": bl["q"], "n": bl["n"],
                                "emp": bl["emp"], "modelo": bl["modelo"],
                                "z2": bl["z2"]} for bl in g["bloques"]],
            },
            "leyes": [
                "T_p | n, n = p - (3/p)",
                "chi6 = -1 implica v_2(T_p) = s; chi6 = +1 implica v_2 <= s-1",
                "P(T_p = d) = 2 phi(d)/n si d|n esta en el lado de chi6, 0 si no",
                "las dos mitades 2-adicas tienen masa phi = n/2",
                "P(v_2(T_p)=j | s, chi6=+1) = phi(2^j)/2^(s-1) = 2^(j-s) (j>=1),"
                " 2^(1-s) (j=0)",
                "P(v_l(T_p)=j | v_l(n)=r) = l^(-r) si j=0,"
                " (l-1) l^(j-1-r) si 1<=j<=r",
                "1 + (l-1) sum_{i<r} l^i = l^r (fila truncada cierra en 1)",
                "P(q|T y q'|T | a,a') = (1-q^(-a))(1-q'^(-a')) para q,q' impares",
                "P(2|T y q|T | a2,aq) = p_2(a2,chi6)(1-q^(-aq))",
                "P(3 | T_p | c) = 3/4 si c in {1,5,13,17}, 0 si no",
                "P(v_q(T_p)=v_q(n) | a) = 1 - 1/q para q impar",
            ],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H70: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H70.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h70-v2" or obj.get("hito") != "H70":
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
    bloque = obj.get("ley_conjunta_h70", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("deterministas_primos")
            != ev["deterministas"]["primos"]
            or bloque.get("deterministas_fallos")
            != len(ev["deterministas"]["fallos"])
            or bloque.get("max_z2_global") != ev["max_z2_global"]
            or bloque.get("densidad_ok") != ev["densidad_ok"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]):
        print("RECHAZADO: el payload del H70 no coincide")
        return 1
    print(f"PUBLICACION-H70: OK ({conteos['modulos']} modulos, "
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
