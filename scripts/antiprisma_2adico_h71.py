#!/usr/bin/env python3
"""Auditor de la ley 2-adica del antiprisma dorado (H71).

  python3 -B scripts/antiprisma_2adico_h71.py --verificar
  python3 -B scripts/antiprisma_2adico_h71.py --emitir-publicacion
  python3 -B scripts/antiprisma_2adico_h71.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `fractions`, `hashlib`,
`json`, `math` (solo `isqrt`) y `sys`.  Recalcula desde cero, con aritmetica
exacta, la hipotesis estructural de H71.

Convenio: `n = p - (5/p) = 2^s u`, `u` impar, `T_p` el periodo minimo de
`N = [[2,1],[1,1]] = M_phi^2` modulo `p`, `chi5 = (5/p)`, `c = p mod 5`.

## El antiprisma

H68-H70 cerraron el prisma `mu = 2 + sqrt 3` (unidad de `Q(sqrt 3)`, ventana
`n = p - (3/p)`, caracter `(6/p)`).  El antiprisma cambia la unidad
fundamental: su escalera es `F_(2n)` y la unidad es

    phi^2 = (3 + sqrt 5)/2,   traza 3,   norma 1,

que anula `x^2 - 3x + 1` y actua por `N = [[2,1],[1,1]] = M_phi^2`, con
`M_phi = [[1,1],[1,0]]` y `det N = 1`.  El discriminante es `5`, de modo que
la ventana de orden es `n = p - (5/p)` y el mismo caracter `(5/p)` decide la
media vuelta:

    N^(n/2) = (5/p) I.

Este auditor comprueba la ley dual de H68-H69 primo a primo:

    (5/p) = -1  =>  v_2(T_p) = s     (saturacion inerte),
    (5/p) = +1  =>  v_2(T_p) <= s - 1 (cota escindida).

## La ley restringida

La ley ingenua `P(T_p = d) = phi(d)/n` tambien es falsa aqui: predice
`P(2 | T_p) = 1 - 2^(-s)`, pero la 2-parte esta fijada por la clase.  La ley
correcta es la de H70 con `(6/p) -> (5/p)`:

    P(T_p = d) = 2 phi(d)/n   si d | n esta en el lado 2-adico de chi5, 0 si no.

Las dos mitades 2-adicas (`v_2 <= s-1` y `v_2 = s`) tienen masa `phi = n/2`.

## Tramos

  * (a) Marginal impar.  Para `q` impar y `a = v_q(n) >= 1`:
        `P(q | T_p | a) = 1 - q^(-a)`.
  * (b) Marginal 2-adica por estrato `(chi5, s)`: inerte saturado en `j = s`;
        escindido con `P(v_2 = j) = phi(2^j)/2^(s-1)`.
  * (c) Matriz truncada `(l, r, j)` para `l in {3,5,7}`:
        `P(v_l = j | r) = l^(-r)` si `j = 0`, `(l-1) l^(j-1-r)` si `1 <= j <= r`.
  * (d) Independencia entre primos impares.
  * (e) Independencia 2 <-> impar dada la clase `(chi5, s)`:
        `P(2 | T y q | T | a_2, a_q) = p_2(a_2, chi5) (1 - q^(-a_q))`.
  * (f) Clase mod 5.  `5 | n` si y solo si `p = 1 (mod 5)`; en esa clase
        `P(5 | T_p | a_5 = 1) = 4/5` y en las otras `0`.  `3` y `7` son
        transparentes a la clase.
  * (g) Saturacion impar: `P(v_q(T_p) = v_q(n) | a) = 1 - 1/q`.

## Densidades exactas y censo de resonancias

Se recuentan dos densidades exactas (no estadisticas), con denominador
`78496 = pi(10^6) - 2` (todos los primos impares salvo `3`; el ramificado
`p = 5` cuenta en el denominador y no aporta a ningun numerador):

    P(T_p impar) = 26197/78496 ~ 1/3,
    P(ord_p(phi) impar) = 13139/78496 ~ 1/6,

donde la segunda es la densidad del **escalar** dorado: solo existe en los
primos escindidos, donde `phi` es un elemento de `F_p`, y el convenio de raiz
es el de Tonelli-Shanks con `z` el primer no-residuo (`(1 + sqrt 5)/2`).
Para cada escindido con `T` impar exactamente una de las dos raices tiene orden
impar; las dos ramas suman `26197`.  La densidad `1/6` es, por tanto, un
enunciado sobre el representante que elige el algoritmo, y el auditor lo dice:
no es una propiedad del cuerpo.

Y se certifica un censo honesto de resonancias `gcd(F_(2n), n) > 1`.  El plan
original afirmaba que un factor primo `q | n` que divide a `F_(2n)` es siempre
escindido (`q = 1, 4 (mod 5)`).  Es **falso**: `n = 28` con `q = 7` y
`n = 91` con `q = 13` son contraejemplos inertes, y el censo de `n <= 1000`
los exige presentes.  La afirmacion no se adopta.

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

ESQUEMA = "antiprisma-2adico-h71-v1"
EVIDENCIA = "EVIDENCIA_ANTIPRISMA_2ADICO_H71.json"
PUBLICACION = "PUBLICACION_H71.json"
ARCHIVOS_PUBLICACION_H71 = (
    "FormalizacionMonotile/Topologia/Antiprisma2AdicoH71.lean",
    "FormalizacionMonotile/Topologia/LeyTresSumandosAntiprismaH66.lean",
    "FormalizacionMonotile/Topologia/TorreKummerH69.lean",
    "FormalizacionMonotile.lean",
    "scripts/antiprisma_2adico_h71.py",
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
CLASES5 = (1, 2, 3, 4)
CINCO_DIVIDE_N = (1,)             # p = 1 (mod 5) <=> 5 | n
DENSIDAD_IMPAR = (26197, 78496)   # P(ord_p(phi^2) impar), primos 5 <= p < MAX
DENSIDAD_PHI_IMPAR = (13139, 78496)   # P(ord_p(phi) impar)
N_RESONANCIA = 1000               # censo de resonancias gcd(F_(2n), n) > 1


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
# El antiprisma: N = M_phi^2 = [[2,1],[1,1]], phi^2 = phi + 1.
N = (2, 1, 1, 1)
# La unidad: M_phi = [[1,1],[1,0]], phi = N - I.
M_PHI = (1, 1, 1, 0)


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


def fib_par(k, p):
    """`(F_k, F_(k+1))` modulo `p` por duplicacion (recursion logaritmica)."""
    if k == 0:
        return (0, 1 % p)
    a, b = fib_par(k >> 1, p)
    c = (a * ((2 * b - a) % p)) % p
    d = (a * a + b * b) % p
    if k & 1:
        return (d, (c + d) % p)
    return (c, d)


def sqrt5_mod(p):
    """Raiz cuadrada de 5 modulo `p` (p impar, (5/p) = +1) por Tonelli-Shanks
    con el primer no-residuo `z` (convencion reproducible, z empieza en 2)."""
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


def rango_aparicion(p, n, spf):
    """Menor `r` con `p | F_r`, sabiendo `r | n` (la ventana ya anula F)."""
    r = n
    for q in factores_distintos(n, spf):
        while r % q == 0 and fib_par(r // q, p)[0] == 0:
            r //= q
    return r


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

def negativo_identidad(P, p):
    return P == ((p - 1) % p, 0, 0, (p - 1) % p)


def recolectar(primos, spf):
    datos = []
    for p in primos:
        if p < 7 or p >= MAX:
            continue
        e5 = simbolo(5, p)
        n = p - e5
        T, minimal = orden_mod(N, n, p, spf)
        # ord(phi): phi^T = +I o -I; ord(phi^2) = T obliga ord(phi) in {T, 2T}.
        P = potencia(M_PHI, T, p)
        if P == IDENTIDAD:
            phi_ord = T
        else:
            phi_ord = 2 * T
        d = {
            "p": p, "n": n, "e5": e5, "T": T, "minimal": minimal,
            "s": valoracion(n, 2), "chi5": e5, "c": p % 5,
            "phi_ord": phi_ord,
            "turno": potencia(N, n // 2, p),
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
    """`(bajo, alto)`: masa `phi` del lado `v_2 <= s-1` y del lado `v_2 >= s`."""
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
    masas = [0, 0, 0]
    signos = [0, 0, 0]  # (primos, media vuelta = +I, = -I)
    for d in datos:
        comprobaciones += 1
        p, n, T = d["p"], d["n"], d["T"]
        m.exigir(d["minimal"], "no_minimal", p, T)
        m.exigir(n % T == 0, "T_no_divide_n", p, T, n)
        m.exigir(d["c"] in CLASES5, "clase_fuera", p, d["c"])
        m.exigir(n % 2 == 0, "n_impar", p, n)
        m.exigir(d["s"] >= 1, "s_cero", p, n)
        m.exigir((n % 5 == 0) == (d["c"] in CINCO_DIVIDE_N), "crt_cinco", p,
                 d["c"], n)
        for q in QS:
            a, j = d["aq"][q], d["jq"][q]
            m.exigir(j <= a, "soporte_valuacion", p, q, a, j)
            if a == 0:
                m.exigir(j == 0, "bloqueo", p, q, T)
        # la 2-parte sigue el lado de chi5 (la ley dual de H68-H69)
        if d["chi5"] == 1:
            m.exigir(d["jq"][2] <= d["s"] - 1, "cota_chi5_mas", p, d["s"],
                     d["jq"][2])
        else:
            m.exigir(d["jq"][2] == d["s"], "saturacion_chi5_menos", p, d["s"],
                     d["jq"][2])
        # la media vuelta: N^(n/2) = chi5 * I
        turno = d["turno"]
        if turno == IDENTIDAD:
            signos[1] += 1
            m.exigir(d["chi5"] == 1, "media_vuelta_mas", p)
        else:
            signos[2] += 1
            m.exigir(negativo_identidad(turno, p) and d["chi5"] == -1,
                     "media_vuelta_menos", p, turno)
        signos[0] += 1
        # normalizacion: las dos mitades 2-adicas tienen masa phi = n/2
        bajo, alto = masa_dos_adica(d)
        total = bajo + alto
        masas[0] += 1
        masas[1] += 1 if (bajo == n // 2 and alto == n // 2) else 0
        masas[2] += 1 if total == n else 0
        m.exigir(bajo == n // 2, "masa_mitad_baja", p, n, bajo)
        m.exigir(alto == n // 2, "masa_mitad_alta", p, n, alto)
        m.exigir(total == n, "masa_total", p, n, total)
        # ord(phi) solo puede ser T o 2T; phi^(2T) = 1 y la dicotomia es exacta
        m.exigir(d["phi_ord"] in (T, 2 * T), "orden_phi_forma", p, T)
        m.exigir(potencia(M_PHI, d["phi_ord"], p) == IDENTIDAD,
                 "orden_phi_anula", p, T)
    return {
        "primos": len(datos),
        "comprobaciones": comprobaciones,
        "masas": {"primos": masas[0], "mitad_baja_ok": masas[1],
                  "total_ok": masas[2]},
        "media_vuelta": {"primos": signos[0], "mas": signos[1],
                         "menos": signos[2]},
        "fallos": m.fallos,
    }


# --- Densidades exactas y resonancias ----------------------------------

def auditar_densidades(datos, spf):
    """Recuentos exactos, no estadisticos, sobre los primos impares `p < MAX`.

    El denominador es `78496 = pi(10^6) - 2`: todos los primos impares salvo
    `3`, incluido el ramificado `p = 5`.  `p = 5` no aporta a ningun numerador
    (su orden matricial es par y 5 no es residuo cuadratico modulo 5), pero se
    cuenta en el denominador para fijar el convenio historico.

    `impar_T` cuenta `ord_p(N)` impar (la escalera del antiprisma).
    `impar_phi` cuenta el orden impar del **escalar** dorado `phi` en `F_p`
    (solo existe si `(5/p) = +1`), tomando la raiz que devuelve Tonelli-Shanks
    con `z` el primer no-residuo.  Para cada primo escindido con `T` impar
    exactamente una de las dos raices tiene orden impar; la otra rama da el
    complemento.  Ambas ramas suman `26197`.
    """
    total = len(datos) + 1              # + p = 5 (ramificado, aporta 0)
    impar_T = sum(1 for d in datos if d["T"] % 2 == 1)
    impar_phi = impar_phi_otra = 0
    desglose = {}
    for e in (-1, 1):
        ds = [d for d in datos if d["chi5"] == e]
        desglose[str(e)] = {
            "total": len(ds),
            "impar_T": sum(1 for d in ds if d["T"] % 2 == 1),
            "impar_phi": 0,
        }
    for d in datos:
        if d["chi5"] != 1:
            continue
        p = d["p"]
        r = sqrt5_mod(p)
        inv2 = (p + 1) // 2
        a = ((1 + r) * inv2) % p
        b = (1 - a) % p
        ia = orden_escalar(a, p, spf) % 2 == 1
        ib = orden_escalar(b, p, spf) % 2 == 1
        if ia:
            impar_phi += 1
            desglose["1"]["impar_phi"] += 1
        if ib:
            impar_phi_otra += 1
    fallos = []
    if (impar_T, total) != DENSIDAD_IMPAR:
        fallos.append(["densidad_impar_T", [impar_T, total],
                       list(DENSIDAD_IMPAR)])
    if (impar_phi, total) != DENSIDAD_PHI_IMPAR:
        fallos.append(["densidad_impar_phi", [impar_phi, total],
                       list(DENSIDAD_PHI_IMPAR)])
    # para cada escindido con T impar, exactamente una raiz tiene orden impar
    if impar_phi + impar_phi_otra != impar_T:
        fallos.append(["ramas_no_complementarias", impar_phi,
                       impar_phi_otra, impar_T])
    # los primos inertes nunca dan orden matricial impar (v_2(T) = s >= 1)
    if desglose["-1"]["impar_T"] != 0:
        fallos.append(["inerte_impar_T", desglose["-1"]])
    return {
        "total": total,
        "impar_T": impar_T, "impar_T_frac": frac(Fraction(impar_T, total)),
        "impar_phi": impar_phi,
        "impar_phi_frac": frac(Fraction(impar_phi, total)),
        "impar_phi_otra_raiz": impar_phi_otra,
        "convenio_phi": "raiz (1+r)/2 con r de Tonelli-Shanks (z = primer no-residuo)",
        "desglose_chi5": desglose,
        "fallos": fallos,
    }


def auditar_resonancias(spf):
    """Censo honesto de resonancias `gcd(F_(2n), n) > 1` para `n <= 1000`.

    El plan afirmaba que un factor primo de `n` que divide a `F_(2n)` es siempre
    un primo escindido (`p = 1, 4 (mod 5)`).  Es **falso**: hay resonancias
    inertes.  Se censan todos los `n <= 1000`, se factoriza `n` y se comprueba
    `q | F_(2n)` con `q` primo exacto, clasificando por la clase de `q` mod 5.
    Se excluyen `q = 2, 3`: dividen a `F_(2n)` por paridad trivial (`F_k` es
    par syss `3 | k`, y `3 | F_k` syss `4 | k`) y no informan la clase.

    Primeros testigos inertes certificados: `n = 28` con `q = 7`
    (`7 | F_56`) y `n = 91` con `q = 13` (`13 | F_182`); ambos se exigen
    presentes, de modo que la refutacion queda sellada en la evidencia y no
    solo afirmada.  El primer testigo escindido es `n = 55` con `q = 11`
    (`11 | F_110`, y `rho(11) = 10`).

    `q = 5` es ramificado y resuena siempre que `5 | n` (`rho(5) = 5`, y `5` es
    impar): se cuenta aparte como `ramificados` y no como inerte, para no
    fabricar contraejemplos con el unico primo que la clase mod 5 no clasifica.
    """
    inertes = []
    escindidos = []
    ramificados = 0
    n_res = 0
    for n in range(2, N_RESONANCIA + 1):
        resonantes = []
        for q in factores_distintos(n, spf):
            if q < 5:
                continue
            if fib_par(2 * n, q)[0] == 0:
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
    fallos = []
    for testigo in ([28, 7, 2], [91, 13, 3]):
        if testigo not in inertes:
            fallos.append(["testigo_ausente", testigo])
    if not inertes:
        fallos.append(["resonancias_sin_contraejemplo"])
    if not escindidos:
        fallos.append(["resonancias_escindidas_ausentes"])
    return {
        "n_max": N_RESONANCIA,
        "n_resonantes": n_res,
        "factores_resonantes": len(inertes) + len(escindidos) + ramificados,
        "escindidos": len(escindidos),
        "inertes": len(inertes),
        "ramificados": ramificados,
        "primeros_inertes": inertes[:8],
        "primeros_escindidos": escindidos[:4],
        "excluidos": [2, 3],
        "nota_exclusion": "2 y 3 dividen F_(2n) por paridad trivial",
        "afirmacion_plan": "solo p = 1, 4 (mod 5) resuena",
        "refutada": bool(inertes),
        "fallos": fallos,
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
            nn, obs = grupos[a]
            mod = Fraction(1) - Fraction(1, q ** a)
            f = celda(nn, obs, mod)
            f["a"] = a
            filas.append(f)
            m.puntuar(f, "a_z2", q, a)
        bloques.append({"q": q, "filas": filas})
    return {"bloques": bloques, "fallos": m.fallos,
            "max_z2": frac(m.max_z2), "max_z": dec_raiz(m.max_z2),
            "celdas_probadas": m.probadas}


# --- Tramo (b): marginal 2-adica (ley dual por estrato) -----------------

def masa_dos_parcial(s):
    """`sum_{j < s} phi(2^j) = 2^(s-1)` y `phi(2^s) = 2^(s-1)`."""
    bajo = sum((1 if j == 0 else 2 ** (j - 1)) for j in range(s))
    return bajo, 2 ** (s - 1)


def auditar_tramo_b(datos):
    m = Marcador()
    estratos = {}
    for d in datos:
        estratos.setdefault((d["chi5"], d["s"]), []).append(d)
    filas = []
    for (chi5, s) in sorted(estratos):
        ds = estratos[(chi5, s)]
        nn = len(ds)
        bajo, alto = masa_dos_parcial(s)
        m.exigir(bajo == alto, "b_masa_dos", s, bajo, alto)
        if chi5 == -1:
            obs = sum(1 for d in ds if d["jq"][2] == s)
            m.exigir(obs == nn, "b_dos_saturada", s, nn, obs)
            filas.append({"chi5": chi5, "s": s, "total": nn,
                          "saturados": obs, "modelo": [1, 1],
                          "celdas": []})
            continue
        celdas = []
        for j in range(0, s):
            mod = (Fraction(1, alto) if j == 0
                   else Fraction(2 ** (j - 1), alto))
            obs = sum(1 for d in ds if d["jq"][2] == j)
            f = celda(nn, obs, mod)
            f["j"] = j
            celdas.append(f)
            m.puntuar(f, "b_z2", s, j)
        suma = sum((Fraction(*f["modelo"]) for f in celdas), Fraction(0))
        m.exigir(suma == 1, "b_fila_no_cierra", s, frac(suma))
        filas.append({"chi5": chi5, "s": s, "total": nn,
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
            nn = sum(hist.values())
            celdas = []
            suma = Fraction(0)
            for j in range(0, r + 1):
                mod = modelo_nivel(l, r, j)
                suma += mod
                f = celda(nn, hist.get(j, 0), mod)
                f["r"], f["j"] = r, j
                celdas.append(f)
                m.puntuar(f, "c_z2", l, r, j)
            m.exigir(suma == 1, "c_fila_no_cierra", l, r, frac(suma))
            for j in hist:
                m.exigir(j <= r, "c_j_fuera", l, r, j, hist[j])
            filas_por_r.append({"r": r, "total": nn, "celdas": celdas,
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
            nn, obs = grupos[key]
            mod = (Fraction(1) - Fraction(1, q1 ** a1)) * \
                  (Fraction(1) - Fraction(1, q2 ** a2))
            f = celda(nn, obs, mod)
            f["a1"], f["a2"] = a1, a2
            filas.append(f)
            m.puntuar(f, "d_z2", q1, q2, a1, a2)
        bloques.append({"q1": q1, "q2": q2, "filas": filas})
    return {"pares": bloques, "fallos": m.fallos,
            "max_z2": frac(m.max_z2), "max_z": dec_raiz(m.max_z2),
            "celdas_probadas": m.probadas}


# --- Tramo (e): independencia 2 <-> impar dada la clase ----------------

def marginal_dos(s, chi5):
    """Marginal de (b), como `Fraction` (0 o 1 en casos degenerados)."""
    if chi5 == -1:
        return Fraction(1)
    if s == 1:
        return Fraction(0)
    return Fraction(1) - Fraction(1, 2 ** (s - 1))


def auditar_tramo_e(datos):
    m = Marcador()
    bloques = []
    for q in IMPARES:
        filas2 = []
        for (chi5, s) in sorted({(d["chi5"], d["s"]) for d in datos}):
            ds = [d for d in datos if d["chi5"] == chi5 and d["s"] == s
                  and d["aq"][q] >= 1]
            if not ds:
                continue
            grupos2 = {}
            for d in ds:
                key = (d["aq"][2], d["aq"][q])
                g = grupos2.setdefault(key, [0, 0])
                g[0] += 1
                if d["jq"][2] >= 1 and d["jq"][q] >= 1:
                    g[1] += 1
            for key in sorted(grupos2):
                a2, aq = key
                nn, obs = grupos2[key]
                p2 = marginal_dos(a2, chi5)
                mod = p2 * (Fraction(1) - Fraction(1, q ** aq))
                f = celda(nn, obs, mod)
                f["chi5"], f["s"], f["a2"], f["aq"] = chi5, s, a2, aq
                f["p2"] = frac(p2)
                filas2.append(f)
                m.puntuar(f, "e_z2", q, chi5, s, a2, aq)
        bloques.append({"q": q, "filas": filas2})
    return {"bloques": bloques, "fallos": m.fallos,
            "max_z2": frac(m.max_z2), "max_z": dec_raiz(m.max_z2),
            "celdas_probadas": m.probadas}


# --- Tramo (f): clase mod 5 --------------------------------------------

def auditar_tramo_f(datos):
    m = Marcador()
    clases = {}
    for d in datos:
        clases.setdefault(d["c"], []).append(d)
    celdas = []
    for c in CLASES5:
        ds = clases.get(c, [])
        nn = len(ds)
        # condicionamos a `a_5 = 1` (en c = 1 el resto no divide a n)
        ds1 = [d for d in ds if d["aq"][5] <= 1]
        obs5 = sum(1 for d in ds1 if d["jq"][5] >= 1)
        mod5 = Fraction(4, 5) if c in CINCO_DIVIDE_N else Fraction(0)
        f5 = celda(len(ds1), obs5, mod5)
        m.exigir((c in CINCO_DIVIDE_N) == (mod5 > 0), "f_cinco_clase", c)
        m.exigir(nn > 0, "f_clase_vacia", c)
        m.puntuar(f5, "f_z2_cinco", c)
        transparencia = []
        for q in (3, 7):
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
                ng, obsg = grupos[a]
                mod = Fraction(1) - Fraction(1, q ** a)
                f = celda(ng, obsg, mod)
                f["q"], f["a"] = q, a
                transparencia.append(f)
                m.puntuar(f, "f_z2_37", c, q, a)
        celdas.append({"c": c, "total": nn, "cinco_dividen_n": c in CINCO_DIVIDE_N,
                       "marginal_cinco": f5,
                       "transparencia_37": transparencia})
    return {"clases": celdas, "fallos": m.fallos,
            "max_z2": frac(m.max_z2), "max_z": dec_raiz(m.max_z2),
            "celdas_probadas": m.probadas}


# --- Tramo (g): saturacion impar ---------------------------------------

def auditar_tramo_g(datos):
    m = Marcador()
    bloques = []
    for q in IMPARES:
        nn = obs = 0
        for d in datos:
            a = d["aq"][q]
            if a == 0:
                continue
            nn += 1
            if d["jq"][q] == a:
                obs += 1
        mod = Fraction(1) - Fraction(1, q)
        f = celda(nn, obs, mod)
        m.puntuar(f, "g_z2", q)
        bloques.append({"q": q, "n": nn, "saturados": obs,
                        "emp": frac(Fraction(obs, nn)), "modelo": frac(mod),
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
    den = auditar_densidades(datos, spf)
    res = auditar_resonancias(spf)
    a = auditar_tramo_a(datos)
    b = auditar_tramo_b(datos)
    c = auditar_tramo_c(datos)
    d = auditar_tramo_d(datos)
    e = auditar_tramo_e(datos)
    f = auditar_tramo_f(datos)
    g = auditar_tramo_g(datos)
    tramos = [a, b, c, d, e, f, g]
    fallos = list(det["fallos"]) + den["fallos"] + res["fallos"]
    for t in tramos:
        fallos += t["fallos"]
    max_z2 = max([Fraction(0)] + [Fraction(*t["max_z2"]) for t in tramos])
    probadas = sum(t["celdas_probadas"] for t in tramos)
    comprobaciones = det["comprobaciones"] + probadas + len(fallos)
    return {
        "esquema": ESQUEMA, "MAX": MAX,
        "deterministas": det,
        "densidades": den,
        "resonancias": res,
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
    den = ev["densidades"]
    print(f"ANTIPRISMA-2ADICO-H71: {det['primos']} primos < {ev['MAX']}, "
          f"deterministas {len(det['fallos'])} fallos, "
          f"P(T impar) = {den['impar_T']}/{den['total']}, "
          f"P(ord phi impar) = {den['impar_phi']}/{den['total']}, "
          f"resonancias {ev['resonancias']['n_resonantes']} n "
          f"({ev['resonancias']['inertes']} factores inertes), "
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
        raise SystemExit("PUBLICACION-H71: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H71}
    a, b, c, d, e = (ev["tramo_a"], ev["tramo_b"], ev["tramo_c"],
                     ev["tramo_d"], ev["tramo_e"])
    f, g = ev["tramo_f"], ev["tramo_g"]
    den, res = ev["densidades"], ev["resonancias"]
    obj = {
        "esquema": "publicacion-h71-v1",
        "hito": "H71",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "antiprisma_2adico_h71": {
            "veredicto": ev["veredicto"],
            "MAX": ev["MAX"],
            "deterministas_primos": ev["deterministas"]["primos"],
            "deterministas_fallos": len(ev["deterministas"]["fallos"]),
            "masas": ev["deterministas"]["masas"],
            "media_vuelta": ev["deterministas"]["media_vuelta"],
            "densidades": {
                "total": den["total"],
                "impar_T": den["impar_T"], "impar_T_frac": den["impar_T_frac"],
                "impar_phi": den["impar_phi"],
                "impar_phi_frac": den["impar_phi_frac"],
                "impar_phi_otra_raiz": den["impar_phi_otra_raiz"],
                "convenio_phi": den["convenio_phi"],
                "desglose_chi5": den["desglose_chi5"],
            },
            "resonancias": {
                "n_max": res["n_max"], "n_resonantes": res["n_resonantes"],
                "factores_resonantes": res["factores_resonantes"],
                "escindidos": res["escindidos"], "inertes": res["inertes"],
                "ramificados": res["ramificados"],
                "primeros_inertes": res["primeros_inertes"],
                "primeros_escindidos": res["primeros_escindidos"],
                "afirmacion_plan": res["afirmacion_plan"],
                "refutada": res["refutada"],
            },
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
                    {"chi5": x["chi5"], "s": x["s"], "total": x["total"],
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
                            "cinco_dividen_n": x["cinco_dividen_n"],
                            "cinco_emp": x["marginal_cinco"]["emp"],
                            "cinco_modelo": x["marginal_cinco"]["modelo"],
                            "cinco_z2": x["marginal_cinco"]["z2"]}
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
                "T_p | n, n = p - (5/p)",
                "(5/p) = -1 implica v_2(T_p) = s; (5/p) = +1 implica v_2 <= s-1",
                "N^(n/2) = (5/p) I: la media vuelta la decide (5/p)",
                "P(T_p = d) = 2 phi(d)/n restringida al lado 2-adico de (5/p)",
                "las dos mitades 2-adicas tienen masa phi = n/2",
                "P(v_2(T_p)=j | s, (5/p)=+1) = phi(2^j)/2^(s-1)",
                "P(v_l(T_p)=j | v_l(n)=r) = l^(-r) si j=0,"
                " (l-1) l^(j-1-r) si 1<=j<=r",
                "P(q|T y q'|T | a,a') = (1-q^(-a))(1-q'^(-a')) para q,q' impares",
                "P(2|T y q|T | a2,aq) = p_2(a2,(5/p))(1-q^(-aq))",
                "5 | n <=> p = 1 (mod 5); P(5 | T_p | a_5=1) = 4/5, 0 en las otras",
                "P(v_q(T_p)=v_q(n) | a) = 1 - 1/q para q impar",
                "P(T_p impar) = 26197/78496 ~ 1/3; P(ord_p(phi) impar) ="
                " 13139/78496 ~ 1/6",
                "los primos inertes tambien resuenan (p | F_(2n)):"
                " 'solo p = 1,4 (mod 5)' es falsa",
            ],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H71: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H71.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h71-v1" or obj.get("hito") != "H71":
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
    bloque = obj.get("antiprisma_2adico_h71", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("deterministas_primos")
            != ev["deterministas"]["primos"]
            or bloque.get("deterministas_fallos")
            != len(ev["deterministas"]["fallos"])
            or bloque.get("max_z2_global") != ev["max_z2_global"]
            or bloque.get("densidad_ok") != ev["densidad_ok"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]):
        print("RECHAZADO: el payload del H71 no coincide")
        return 1
    print(f"PUBLICACION-H71: OK ({conteos['modulos']} modulos, "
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
