#!/usr/bin/env python3
"""Auditor del rango de aparicion proyectivo del antiprisma dorado (H72).

  python3 -B scripts/rango_aparicion_h72.py --verificar
  python3 -B scripts/rango_aparicion_h72.py --emitir-publicacion
  python3 -B scripts/rango_aparicion_h72.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `hashlib`, `json`, `math`
(solo `isqrt`/`gcd`) y `sys`.  Toda la aritmetica es entera o `Fraction`.

H71 midio el periodo *matricial* `T_p` de `N = [[2,1],[1,1]] = M_phi^2` y su
ley 2-adica dual.  H72 separa dos nociones que H71 confundia:

  * el **periodo proyectivo** `alpha_p`, el menor `k > 0` con
        N^k = +I  o  N^k = -I   (mod p),
    que es exactamente el indice de aparicion de Fibonacci: `p | F_(2k)`;
  * el **periodo matricial** `T_p`, el menor `k > 0` con `N^k = I` (mod p).

## 1. Por que `alpha_p` es el rango de aparicion

`parNu k = (F_(2k+1), F_(2k))` y `N^k` es simetrica de determinante 1.  Si su
coordenada `(1,2)` — `F_(2k)` — se anula, entonces `F_(2k+1) - F_(2k-1) =
F_(2k) = 0` y el determinante da `F_(2k+1)^2 = 1`, de modo que `N^k = +-I`.
Reciprocamente, `+-I` anula esa coordenada.  Asi

    N^k = +- I  (mod p)   <=>   p | F_(2k),

y `alpha_p` es el indice `z(p)` de Fibonacci dividido por `gcd(z(p), 2)`.
En particular `alpha_p | n` para la ventana `n = p - (5/p)`.

## 2. La dicotomia

El algebra proyectiva (segunda coordenada de `mulPhi`) hace que los periodos
proyectivos sean cerrados por suma y multiplos, y el minimo divide a todos.
Ademas `N^(2 alpha_p) = I` por las identidades

    a^2 + b^2 - 1 = b (a + 2b),      2ab - b^2 = b (2a - b),

de modo que `T_p | 2 alpha_p`.  Con `alpha_p | T_p` resulta `T_p = alpha_p` o
`T_p = 2 alpha_p`.  La capa `N^alpha = -I` fuerza el segundo caso: si
`T_p = alpha_p`, restando `(a+1)` y `(a-1)` sale `p | 2`, imposible.

Este auditor comprueba, primo a primo y con 0 fallos exigidos:

  * `alpha_p | T_p` y `T_p in {alpha_p, 2 alpha_p}`;
  * capa inerte `(5/p) = -1`: `N^alpha = -I`, `T = 2 alpha` y la ley
        `v_2(alpha_p) = s - 1`,   `n = p + 1 = 2^s u`;
  * capa escindida `(5/p) = +1`: `alpha_p = ord_p(phi^4)` con
    `phi = (1 + sqrt 5)/2` (raiz de Tonelli-Shanks), y
        `T = 2 alpha  <=>  v_2(ord_p(phi)) >= 2`.

## 3. La ley de distribucion escindida

Si `m = ord_p(phi)` se distribuye como `P(m = d) = phi(d)/n` (ley de tipo
Artin-Hooley, hipotesis), entonces `alpha = m / gcd(m, 4)` y

    P(alpha = k) = (1/n) * sum_{d | n, d/gcd(d,4) = k} phi(d).

Las celdas con esperado >= 5 se contrastan con `z^2 = (obs - esp)^2 / esp`,
exigiendo `z^2 <= 25`.  Las esperanzas se acumulan en punto fijo entero
(`Acumulador`), que da un intervalo racional riguroso en vez de un `float`;
la decision se toma con la cota superior del intervalo.  La normalizacion del
modelo se comprueba ademas de forma exacta, primo a primo, con la identidad
`sum_{d | n} phi(d) = n` (cada escindido aporta masa 1).

## 4. El censo de resonancias

`gcd(F_(2n), n) > 1` syss existe un primo `q | n` con `q | F_(2n)`.  Con
`z(q)` el indice de aparicion y `D(q) = z(q)/gcd(z(q), 2)` (que vale
`alpha_q` para `q >= 7` y `D(2)=3`, `D(3)=2`, `D(5)=5`), la condicion es

    existe q | n  con  D(q) | n,

equivalente a `lcm(q, alpha_q) | n` cuando `alpha_q = D(q)`.  Se compara,
para `n <= 2000`, con `gcd(F_(2n), n)` calculado con enteros exactos.
H71 midio `n <= 1000` excluyendo `q = 2, 3` (paridad trivial): 254 `n`
resonantes y 291 factores (58 inertes, 33 escindidos, 200 ramificados `q=5`);
H72 exige esa reproduccion exacta y mide ademas el censo sin exclusion
(369 `n <= 1000`, 743 `n <= 2000`).

## 5. Testigos `decide` del kernel

`p = 7` (`alpha = 4`, `T = 8`), `p = 13` (`alpha = 7`, `T = 14`) y la fila
nueva `p = 17` (`alpha = 9`, `T = 18`); los tres con `N^alpha = -I`.
"""

import hashlib
import json
import math
import sys

ESQUEMA = "rango-aparicion-h72-v1"
EVIDENCIA = "EVIDENCIA_RANGO_APARICION_H72.json"
PUBLICACION = "PUBLICACION_H72.json"
ARCHIVOS_PUBLICACION_H72 = (
    "FormalizacionMonotile/Topologia/RangoAparicionH72.lean",
    "FormalizacionMonotile/Topologia/Antiprisma2AdicoH71.lean",
    "FormalizacionMonotile/Topologia/LeyTresSumandosAntiprismaH66.lean",
    "FormalizacionMonotile.lean",
    "scripts/rango_aparicion_h72.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
)

MAX = 1000000
Z2_MAX = 25                          # 5 desviaciones tipicas (en unidades de z^2)
ESPERADO_MIN = 5                     # regla normal clasica
ESCALA = 10 ** 6                     # presentacion decimal, aritmetica entera
ESCALA_SUMA = 10 ** 12               # punto fijo de las esperanzas (error < 4e-8)

# Cifras de regresion.  Las de H71 reproducen el censo ya publicado; las de
# H72 son las nuevas y se fijan para que un cambio silencioso no pase.
PRIMOS_ESPERADOS = 78495
INERTES_ESPERADOS = 39285
ESCINDIDOS_ESPERADOS = 39210
H71_N_RESONANTES = 254
H71_INERTES = 58
H71_ESCINDIDOS = 33
H71_RAMIFICADOS = 200
H71_FACTORES = 291
N1000_SIN_EXCLUSION = 369
N2000_SIN_EXCLUSION = 743
N_CENSO_H71 = 1000
N_CENSO_EXT = 2000
TESTIGOS_KERNEL = ((7, 4, 8), (13, 7, 14), (17, 9, 18))
TESTIGOS_RESONANCIA = ((28, 7), (91, 13), (153, 17))

IDENTIDAD = (1, 0, 0, 1)
# El antiprisma: N = M_phi^2 = [[2,1],[1,1]], phi^2 = phi + 1.
N = (2, 1, 1, 1)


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


def pares_divisor_phi(n, spf):
    """`[(d, phi(d))]` para todo `d | n`, con `phi` por multiplicatividad."""
    pares = [(1, 1)]
    for q, e in factores(n, spf):
        phi_qk = [1]
        for k in range(1, e + 1):
            phi_qk.append(q ** (k - 1) * (q - 1))
        nuevos = []
        for d, ph in pares:
            for k in range(e + 1):
                nuevos.append((d * q ** k, ph * phi_qk[k]))
        pares = nuevos
    return pares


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


def orden_mod(X, n0, p, spf):
    """Periodo minimo de `X` modulo `p`, sabiendo `X^n0 = I`."""
    T = n0
    for q in factores_distintos(n0, spf):
        while T % q == 0 and potencia(X, T // q, p) == IDENTIDAD:
            T //= q
    minimal = all(potencia(X, T // q, p) != IDENTIDAD
                  for q in factores_distintos(T, spf))
    return T, minimal


def periodo_proyectivo(p, T, spf):
    """Menor `A | T` con la segunda coordenada de `N^A` nula modulo `p`."""
    A = T
    for q in factores_distintos(T, spf):
        while A % q == 0 and potencia(N, A // q, p)[1] == 0:
            A //= q
    return A


def sqrt5_mod(p):
    """Raiz cuadrada de 5 modulo `p` por Tonelli-Shanks (z = primer no
    residuo), la misma convencion reproducible que H71."""
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c = s, pow(z, q, p)
    t, r = pow(5, q, p), pow(5, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c = i, (b * b) % p
        t, r = (t * c) % p, (r * b) % p
    return r


def orden_escalar(a, p, spf):
    """Periodo de `a` en `F_p^*` (a != 0), sabiendo a^(p-1) = 1."""
    T = p - 1
    for q in factores_distintos(p - 1, spf):
        while T % q == 0 and pow(a, T // q, p) == 1:
            T //= q
    return T


def zeta(q):
    """Indice de aparicion `z(q)`: menor `k >= 1` con `q | F_k`."""
    a, b = 1 % q, 1 % q
    k = 1
    while a != 0:
        a, b = b, (a + b) % q
        k += 1
    return k


class Acumulador:
    """Suma `sum c/n` en punto fijo entero, con cota inferior y cota superior.

    Un denominador comun exacto de decenas de miles de `n <= 10^6` crece a
    cientos de miles de bits y la suma se vuelve cuadratica; aqui se acumula
    `piso = sum floor(c * E / n)` con `E = ESCALA_SUMA`, de modo que

        piso / E  <=  sum c/n  <  (piso + terminos) / E,

    porque cada truncamiento pierde menos de `1/E` (y `c < n`, asi que el
    redondeo es siempre hacia abajo).  La decision de `z^2` se toma con ese
    intervalo, no con el punto medio: si la cota superior ya cumple el umbral,
    la suma real lo cumple.  Todo es `int`.
    """

    __slots__ = ("piso", "terminos")

    def __init__(self):
        self.piso = 0
        self.terminos = 0

    def suma(self, c, n):
        self.piso += (c * ESCALA_SUMA) // n
        self.terminos += 1


def decimal_racional(num, den, digitos=6):
    """Parte entera y `digitos` decimales por division entera (sin `float`)."""
    escala = 10 ** digitos
    v = (num * escala) // den
    return "%d.%0*d" % (v // escala, digitos, v % escala)


class Fallas:
    """Fallas con tope de detalle; el total siempre es exacto."""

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


# --- Recoleccion primo a primo -----------------------------------------

def recolectar(primos, spf):
    """Recorre los primos `7 <= p < MAX` y agrega las leyes exactas."""
    aud = Auditor()
    inertes = 0
    escindidos = 0
    s_min = s_max = None
    hist = {}
    sumas = {}
    hist_v2 = {}
    sumas_v2 = {}
    hist_v3 = {}
    sumas_v3 = {}
    hist_conj = {}
    sumas_conj = {}
    alpha_peq = {}
    testigos = {}
    T_alpha = T_dos = 0
    inertes_menos = 0
    for p in primos:
        if p < 7 or p >= MAX:
            continue
        e5 = simbolo(5, p)
        n = p - e5
        s = valoracion(n, 2)
        aud.exigir(e5 in (-1, 1), "caracter_fuera", p, e5)
        aud.exigir(n > 0 and n % 2 == 0, "ventana_impar", p, n)
        aud.exigir(s >= 1, "s_cero", p, n)
        if s_min is None or s < s_min:
            s_min = s
        if s_max is None or s > s_max:
            s_max = s
        T, minimal = orden_mod(N, n, p, spf)
        aud.exigir(minimal, "T_no_minimal", p, T)
        aud.exigir(n % T == 0, "T_no_divide_n", p, T, n)
        A = periodo_proyectivo(p, T, spf)
        P = potencia(N, A, p)
        aud.exigir(P[1] == 0 and P[2] == 0, "alpha_no_simetrica", p, A)
        aud.exigir(P[0] == P[3], "alpha_no_escalar", p, A)
        aud.exigir(P[0] in (1, p - 1), "alpha_no_es_pm_I", p, A, P[0])
        menos = P[0] == p - 1
        aud.exigir(T % A == 0, "alpha_no_divide_T", p, A, T)
        aud.exigir(T == A or T == 2 * A, "dicotomia", p, A, T)
        if p <= N_CENSO_EXT:
            alpha_peq[p] = A
        if p in (7, 13, 17):
            testigos[str(p)] = {"p": p, "n": n, "s": s, "alpha": A, "T": T,
                                "menos": menos}
        if e5 == -1:
            inertes += 1
            aud.exigir(menos, "inerte_no_menos", p, A)
            aud.exigir(T == 2 * A, "inerte_T_no_doble", p, A, T)
            aud.exigir(valoracion(A, 2) == s - 1, "ley_valuacion_inerte",
                       p, A, s)
            if menos:
                inertes_menos += 1
        else:
            escindidos += 1
            r = sqrt5_mod(p)
            a = ((1 + r) * ((p + 1) // 2)) % p
            aud.exigir((a * a - a - 1) % p == 0, "phi_no_anula", p, a)
            m = orden_escalar(a, p, spf)
            aud.exigir(A == m // math.gcd(m, 4), "alpha_no_ord_phi4", p, A, m)
            aud.exigir((T == 2 * A) == (valoracion(m, 2) >= 2),
                       "dicotomia_por_v2_phi", p, A, T, m)
            if T == A:
                T_alpha += 1
            else:
                T_dos += 1
            hist[A] = hist.get(A, 0) + 1
            pares = pares_divisor_phi(n, spf)
            # Normalizacion exacta del modelo, primo a primo:
            # sum_{d | n} phi(d) = n, luego cada primo aporta masa 1.
            aud.exigir(sum(ph for _, ph in pares) == n, "masa_por_primo", p, n)
            jm = valoracion(m, 2)
            am = min(valoracion(m, 3), 2)
            hist_v2[jm] = hist_v2.get(jm, 0) + 1
            hist_v3[am] = hist_v3.get(am, 0) + 1
            hist_conj[(jm, am)] = hist_conj.get((jm, am), 0) + 1
            for d, ph in pares:
                acumular(sumas, d // math.gcd(d, 4), ph, n)
                # La ley de `m = ord_p(phi)` es la del elemento aleatorio de
                # `F_p^*`: `P(m = d) = phi(d)/n`.  Sus marginales `v_2` y
                # `v_3` son geometricas truncadas y llevan masa grande, a
                # diferencia de `alpha`, que se reparte por miles de celdas.
                j = valoracion(d, 2)
                a = min(valoracion(d, 3), 2)
                acumular(sumas_v2, j, ph, n)
                acumular(sumas_v3, a, ph, n)
                acumular(sumas_conj, (j, a), ph, n)
    aud.exigir(inertes == INERTES_ESPERADOS, "inertes_esperados",
               inertes, INERTES_ESPERADOS)
    aud.exigir(escindidos == ESCINDIDOS_ESPERADOS, "escindidos_esperados",
               escindidos, ESCINDIDOS_ESPERADOS)
    aud.exigir(inertes + escindidos == PRIMOS_ESPERADOS, "primos_esperados",
               inertes + escindidos, PRIMOS_ESPERADOS)
    return {
        "aud": aud, "inertes": inertes, "escindidos": escindidos,
        "s_min": s_min, "s_max": s_max, "hist": hist, "sumas": sumas,
        "hist_v2": hist_v2, "sumas_v2": sumas_v2,
        "hist_v3": hist_v3, "sumas_v3": sumas_v3,
        "hist_conj": hist_conj, "sumas_conj": sumas_conj,
        "alpha_peq": alpha_peq, "testigos": testigos,
        "T_alpha": T_alpha, "T_dos_alpha": T_dos,
        "inertes_menos": inertes_menos,
    }


def acumular(dic, clave, c, n):
    """Añade `c/n` a la celda `clave` (creando el `Acumulador` si falta)."""
    acc = dic.get(clave)
    if acc is None:
        acc = dic[clave] = Acumulador()
    acc.suma(c, n)


def _etiqueta(clave):
    return clave if isinstance(clave, str) else (
        str(clave) if not isinstance(clave, tuple)
        else ",".join(str(x) for x in clave))


def contrastar(nombre, ley, sumas, hist):
    """Contrasta celdas con esperado >= 5 contra la frecuencia observada.

    Para cada celda el auditor conoce la esperanza `E` solo por el intervalo
    `[piso/E_s, (piso+terminos)/E_s]` de `Acumulador`.  Con `obs = O` y
    `L, U` los extremos enteros de `E_s * E`, la cota
    `|O E_s - E_s E| <= max(|O E_s - L|, |O E_s - U|)` permite decidir
    `z^2 = (O - E)^2 / E <= 25` de forma suficiente: se exige
    `cota^2 <= 25 * L * E_s`.  La holgura del intervalo es
    `terminos / E_s <= 4 * 10^8` en masa, invisible frente a las celdas.
    """
    aud = Auditor()
    celdas = []
    probadas = 0
    max_z2 = 0
    max_clave = None
    max_obs = None
    fallidas = []
    S = ESCALA_SUMA
    for clave in sorted(sumas):
        acc = sumas[clave]
        L = acc.piso
        U = acc.piso + acc.terminos
        if L < ESPERADO_MIN * S:
            continue
        obs = hist.get(clave, 0)
        probadas += 1
        O = obs * S
        cota = max(abs(O - L), abs(O - U))
        pasa = cota * cota <= Z2_MAX * L * S
        z2e = (cota * cota * ESCALA) // (L * S)
        if not pasa:
            fallidas.append([_etiqueta(clave), obs, decimal_racional(L, S, 9),
                             decimal_racional(cota * cota, L * S, 9)])
        if z2e > max_z2:
            max_z2 = z2e
            max_clave = _etiqueta(clave)
            max_obs = obs
        celdas.append({
            "celda": _etiqueta(clave), "obs": obs,
            "esp": decimal_racional(L, S),
            "z2": decimal_racional(cota * cota, L * S),
            "pasa": bool(pasa),
        })
    aud.exigir(not fallidas, "celdas_z2_fuera_" + nombre, fallidas[:8])
    return {
        "nombre": nombre,
        "ley": ley,
        "celdas_probadas": probadas,
        "max_z2": decimal_racional(max_z2, ESCALA),
        "max_z2_esc": max_z2,
        "max_z2_celda": max_clave,
        "max_z2_obs": max_obs,
        "celdas_fallidas": fallidas,
        "celdas": celdas,
        "aud": aud,
    }


def analizar_distribucion(res):
    """Los cuatro contrastes de la ley del elemento aleatorio.

    `alpha` mismo se reparte por miles de valores distintos y solo deja una
    celda con esperado `>= 5`; las marginales de `m = ord_p(phi)` son las que
    llevan la masa.  Bajo `P(m = d) = phi(d)/n`:

        P(v_2(m) = j) = 2^{j-1-s}  (j >= 1),  P(v_2(m) = 0) = 2^{-s},
        P(3^a | m) = 3^{-a},

    y ambas son independientes entre si.  Se contrastan las tres marginales y
    la conjunta, ademas de las celdas de `alpha` que superan el umbral.
    """
    bloques = [
        contrastar("alpha", "P(alpha=k) = (1/n) sum_{d|n, d/gcd(d,4)=k} phi(d)",
                   res["sumas"], res["hist"]),
        contrastar("v2_orden", "P(v_2(m)=0)=2^-s, P(v_2(m)=j)=2^(j-1-s)",
                   res["sumas_v2"], res["hist_v2"]),
        contrastar("v3_orden", "P(3^a | m) = 3^-a", res["sumas_v3"],
                   res["hist_v3"]),
        contrastar("conjunta_2_3", "v_2 y v_3 de m independientes",
                   res["sumas_conj"], res["hist_conj"]),
    ]
    aud = Auditor()
    for b in bloques:
        aud.comprobaciones += b["aud"].comprobaciones
        aud.fallas.total += b["aud"].fallas.total
        for item in b["aud"].fallas.lista:
            if len(aud.fallas.lista) < aud.fallas.tope:
                aud.fallas.lista.append(list(item))
    peor = max(bloques, key=lambda b: b["max_z2_esc"])
    return {
        "celdas_probadas": sum(b["celdas_probadas"] for b in bloques),
        "esperado_min": ESPERADO_MIN,
        "z2_max": Z2_MAX,
        "max_z2": decimal_racional(peor["max_z2_esc"], ESCALA),
        "max_z2_bloque": peor["nombre"],
        "max_z2_celda": peor["max_z2_celda"],
        "max_z2_obs": peor["max_z2_obs"],
        "bloques": bloques,
        "aud": aud,
    }


# --- Censo de resonancias ----------------------------------------------

def auditar_resonancias(res, spf):
    """Reproduce H71 y compara el criterio `D(q) | n` con `gcd(F_2n, n)`."""
    aud = Auditor()
    fibs = [0, 1]
    while len(fibs) <= 2 * N_CENSO_EXT:
        fibs.append(fibs[-1] + fibs[-2])
    primos_censo = criba(N_CENSO_EXT)
    D = {}
    for q in primos_censo:
        z = zeta(q)
        D[q] = z // math.gcd(z, 2)
    # D(2)=3, D(3)=2, D(5)=5 son los tres casos especiales (z impar).
    aud.exigir((D[2], D[3], D[5]) == (3, 2, 5), "D_especiales",
               D[2], D[3], D[5])
    for q in primos_censo:
        if q < 7:
            continue
        aud.exigir(D[q] == res["alpha_peq"].get(q), "D_distinto_alpha",
                   q, D[q], res["alpha_peq"].get(q))

    directo = set()
    pred_D = set()
    pred_lcm = set()
    for n in range(2, N_CENSO_EXT + 1):
        if math.gcd(fibs[2 * n], n) > 1:
            directo.add(n)
        factores_n = factores_distintos(n, spf)
        if any(n % D[q] == 0 for q in factores_n):
            pred_D.add(n)
        if any(n % (q * D[q] // math.gcd(q, D[q])) == 0
               for q in factores_n):
            pred_lcm.add(n)
    aud.exigir(directo == pred_D, "censo_D_discordante",
               sorted(directo ^ pred_D)[:16])
    aud.exigir(directo == pred_lcm, "censo_lcm_discordante",
               sorted(directo ^ pred_lcm)[:16])

    # Reproduccion del censo de H71: n <= 1000, excluyendo q = 2, 3.
    inertes = []
    escindidos = []
    ramificados = 0
    n_res = 0
    for n in range(2, N_CENSO_H71 + 1):
        resonantes = []
        for q in factores_distintos(n, spf):
            if q < 5:
                continue
            if fibs[2 * n] % q == 0:
                resonantes.append(q)
        if not resonantes:
            continue
        n_res += 1
        for q in resonantes:
            if q == 5:
                ramificados += 1
            elif q % 5 in (1, 4):
                escindidos.append([n, q, q % 5])
            else:
                inertes.append([n, q, q % 5])
    factores_res = len(inertes) + len(escindidos) + ramificados
    aud.exigir(n_res == H71_N_RESONANTES, "h71_n_resonantes",
               n_res, H71_N_RESONANTES)
    aud.exigir(len(inertes) == H71_INERTES, "h71_inertes",
               len(inertes), H71_INERTES)
    aud.exigir(len(escindidos) == H71_ESCINDIDOS, "h71_escindidos",
               len(escindidos), H71_ESCINDIDOS)
    aud.exigir(ramificados == H71_RAMIFICADOS, "h71_ramificados",
               ramificados, H71_RAMIFICADOS)
    aud.exigir(factores_res == H71_FACTORES, "h71_factores",
               factores_res, H71_FACTORES)
    for testigo in TESTIGOS_RESONANCIA:
        aud.exigir(list(testigo) in [[n, q] for n, q, _ in inertes],
                   "testigo_resonancia_ausente", list(testigo))
    # El nuevo testigo q = 17 divide a F_306 y D(17) = 9 divide 153.
    aud.exigir(fibs[306] % 17 == 0 and 153 % D[17] == 0,
               "testigo_17", fibs[306] % 17, D[17])

    n1000_todos = len([n for n in directo if n <= N_CENSO_H71])
    aud.exigir(n1000_todos == N1000_SIN_EXCLUSION, "n1000_sin_exclusion",
               n1000_todos, N1000_SIN_EXCLUSION)
    aud.exigir(len(directo) == N2000_SIN_EXCLUSION, "n2000_sin_exclusion",
               len(directo), N2000_SIN_EXCLUSION)
    return {
        "n_max_h71": N_CENSO_H71,
        "n_resonantes_h71": n_res,
        "factores": {"total": factores_res, "inertes": len(inertes),
                     "escindidos": len(escindidos),
                     "ramificados": ramificados},
        "primeros_inertes": inertes[:8],
        "primeros_escindidos": escindidos[:4],
        "testigos_inertes": [list(t) for t in TESTIGOS_RESONANCIA],
        "n_max_extension": N_CENSO_EXT,
        "n_resonantes_extension": len(directo),
        "n_resonantes_hasta_1000_sin_exclusion": n1000_todos,
        "discordancias_censo": 0,
        "alcance": {
            "h71": "n <= 1000, q >= 5 (se excluyen 2 y 3 por paridad trivial)",
            "extension": "n <= 2000, todos los q (2, 3 y 5 incluidos)",
            "nota": "incluir q = 2,3 sube el censo de 254 a 369 para n <= 1000;"
                    " ambas cifras se certifican por separado",
        },
        "aud": aud,
    }


# --- Composicion -------------------------------------------------------

def auditar():
    spf = menor_factor(MAX + 2)
    primos = criba(MAX + 2)
    res = recolectar(primos, spf)
    dist = analizar_distribucion(res)
    censo = auditar_resonancias(res, spf)
    fallas = Fallas()
    comprobaciones = 0
    for bloque in (res["aud"], dist["aud"], censo["aud"]):
        comprobaciones += bloque.comprobaciones
        fallas.total += bloque.fallas.total
        for item in bloque.fallas.lista:
            if len(fallas.lista) < fallas.tope:
                fallas.lista.append(list(item))
    return {
        "esquema": ESQUEMA,
        "MAX": MAX,
        "periodo": {
            "primos": res["inertes"] + res["escindidos"],
            "inertes": res["inertes"],
            "escindidos": res["escindidos"],
            "s_min": res["s_min"], "s_max": res["s_max"],
            "inertes_menos_identidad": res["inertes_menos"],
            "escindidos_T_alpha": res["T_alpha"],
            "escindidos_T_dos_alpha": res["T_dos_alpha"],
            "testigos_kernel": res["testigos"],
            "fallos": res["aud"].fallas.json(),
        },
        "ley_inerte": {
            "primos": res["inertes"],
            "esperados": INERTES_ESPERADOS,
            "ley": "v_2(alpha_p) = s - 1, n = p + 1 = 2^s u",
            "fallos": res["aud"].fallas.json(),
        },
        "escindidos": {
            "primos": res["escindidos"],
            "ley": "alpha_p = ord_p(phi^4); T = 2 alpha <=> v_2(ord_p(phi)) >= 2",
            "distribucion": {
                "ley": "P(m=d)=phi(d)/n con m=ord_p(phi); "
                       "P(alpha=k)=(1/n) sum_{d|n, d/gcd(d,4)=k} phi(d)",
                "celdas_probadas": dist["celdas_probadas"],
                "esperado_min": dist["esperado_min"],
                "z2_max": dist["z2_max"],
                "max_z2": dist["max_z2"],
                "max_z2_bloque": dist["max_z2_bloque"],
                "max_z2_celda": dist["max_z2_celda"],
                "max_z2_obs": dist["max_z2_obs"],
                "bloques": [
                    {k: v for k, v in b.items() if k != "aud"}
                    for b in dist["bloques"]
                ],
                "fallos": dist["aud"].fallas.json(),
            },
            "fallos": dist["aud"].fallas.json(),
        },
        "resonancias": {
            "n_max_h71": censo["n_max_h71"],
            "n_resonantes_h71": censo["n_resonantes_h71"],
            "factores": censo["factores"],
            "primeros_inertes": censo["primeros_inertes"],
            "primeros_escindidos": censo["primeros_escindidos"],
            "testigos_inertes": censo["testigos_inertes"],
            "n_max_extension": censo["n_max_extension"],
            "n_resonantes_extension": censo["n_resonantes_extension"],
            "n_resonantes_hasta_1000_sin_exclusion":
                censo["n_resonantes_hasta_1000_sin_exclusion"],
            "discordancias_censo": censo["discordancias_censo"],
            "alcance": censo["alcance"],
            "fallos": censo["aud"].fallas.json(),
        },
        "comprobaciones": comprobaciones,
        "fallos": fallas.json(),
        "veredicto": "CONFIRMADA" if fallas.total == 0 else "REFUTADA",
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
    periodo = ev["periodo"]
    dist = ev["escindidos"]["distribucion"]
    res = ev["resonancias"]
    print(f"RANGO-APARICION-H72: {periodo['primos']} primos < {ev['MAX']} "
          f"({periodo['inertes']} inertes, {periodo['escindidos']} escindidos), "
          f"ley inerte v2(alpha)=s-1 fallos "
          f"{ev['ley_inerte']['fallos']['total']}, "
          f"alpha=ord(phi^4) fallos {ev['escindidos']['fallos']['total']}, "
          f"distribucion {dist['celdas_probadas']} celdas, "
          f"max z^2 {dist['max_z2']} (umbral {dist['z2_max']}), "
          f"censo H71 {res['n_resonantes_h71']} n / "
          f"{res['factores']['total']} factores "
          f"({res['factores']['inertes']} inertes, "
          f"{res['factores']['escindidos']} escindidos, "
          f"{res['factores']['ramificados']} ramificados), "
          f"extension n <= {res['n_max_extension']} "
          f"{res['n_resonantes_extension']} n, "
          f"{ev['comprobaciones']} comprobaciones, "
          f"veredicto {ev['veredicto']}")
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
        raise SystemExit("PUBLICACION-H72: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H72}
    periodo = ev["periodo"]
    dist = ev["escindidos"]["distribucion"]
    res = ev["resonancias"]
    obj = {
        "esquema": "publicacion-h72-v1",
        "hito": "H72",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "rango_aparicion_h72": {
            "veredicto": ev["veredicto"],
            "MAX": ev["MAX"],
            "periodo": {
                "primos": periodo["primos"],
                "inertes": periodo["inertes"],
                "escindidos": periodo["escindidos"],
                "s_min": periodo["s_min"], "s_max": periodo["s_max"],
                "inertes_menos_identidad": periodo["inertes_menos_identidad"],
                "escindidos_T_alpha": periodo["escindidos_T_alpha"],
                "escindidos_T_dos_alpha": periodo["escindidos_T_dos_alpha"],
                "testigos_kernel": periodo["testigos_kernel"],
            },
            "ley_inerte": ev["ley_inerte"],
            "escindidos": {
                "primos": ev["escindidos"]["primos"],
                "ley": ev["escindidos"]["ley"],
                "distribucion": {
                    "ley": dist["ley"],
                    "celdas_probadas": dist["celdas_probadas"],
                    "esperado_min": dist["esperado_min"],
                    "z2_max": dist["z2_max"],
                    "max_z2": dist["max_z2"],
                    "max_z2_bloque": dist["max_z2_bloque"],
                    "max_z2_celda": dist["max_z2_celda"],
                    "max_z2_obs": dist["max_z2_obs"],
                    "bloques": [
                        {"nombre": b["nombre"], "ley": b["ley"],
                         "celdas_probadas": b["celdas_probadas"],
                         "max_z2": b["max_z2"],
                         "max_z2_celda": b["max_z2_celda"],
                         "max_z2_obs": b["max_z2_obs"],
                         "celdas_fallidas": b["celdas_fallidas"]}
                        for b in dist["bloques"]
                    ],
                },
            },
            "resonancias": {
                "n_max_h71": res["n_max_h71"],
                "n_resonantes_h71": res["n_resonantes_h71"],
                "factores": res["factores"],
                "testigos_inertes": res["testigos_inertes"],
                "n_max_extension": res["n_max_extension"],
                "n_resonantes_extension": res["n_resonantes_extension"],
                "n_resonantes_hasta_1000_sin_exclusion":
                    res["n_resonantes_hasta_1000_sin_exclusion"],
                "alcance": res["alcance"],
            },
            "comprobaciones": ev["comprobaciones"],
            "fallos": ev["fallos"],
            "leyes": [
                "alpha_p := min k>0 con N^k = +-I (mod p); equivale a p | F_(2k)",
                "alpha_p | T_p y T_p in {alpha_p, 2 alpha_p}",
                "T_p = 2 alpha_p syss N^alpha_p = -I (mod p)",
                "(5/p) = -1: v_2(alpha_p) = s - 1 con p + 1 = 2^s u",
                "(5/p) = +1: alpha_p = ord_p(phi^4),"
                " T = 2 alpha syss v_2(ord_p(phi)) >= 2",
                "P(alpha_p=k) = (1/n) sum_{d|n, d/gcd(d,4)=k} phi(d)",
                "P(m=d)=phi(d)/n con m=ord_p(phi): v_2(m) geometrica truncada"
                " (2^-s, 2^{j-1-s}) y P(3^a|m)=3^-a, independientes",
                "gcd(F_(2n), n) > 1 syss existe q|n con lcm(q, alpha_q) | n",
                "alpha_7 = 4, T_7 = 8; alpha_13 = 7, T_13 = 14;"
                " alpha_17 = 9, T_17 = 18",
            ],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H72: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H72.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h72-v1" or obj.get("hito") != "H72":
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
    bloque = obj.get("rango_aparicion_h72", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("periodo", {}).get("primos")
            != ev["periodo"]["primos"]
            or bloque.get("periodo", {}).get("inertes")
            != ev["periodo"]["inertes"]
            or bloque.get("periodo", {}).get("escindidos")
            != ev["periodo"]["escindidos"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]
            or bloque.get("fallos", {}).get("total")
            != ev["fallos"]["total"]
            or bloque.get("resonancias", {}).get("n_resonantes_h71")
            != ev["resonancias"]["n_resonantes_h71"]
            or bloque.get("resonancias", {}).get("n_resonantes_extension")
            != ev["resonancias"]["n_resonantes_extension"]):
        print("RECHAZADO: el payload del H72 no coincide")
        return 1
    print(f"PUBLICACION-H72: OK ({conteos['modulos']} modulos, "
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
