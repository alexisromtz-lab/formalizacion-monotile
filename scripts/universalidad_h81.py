#!/usr/bin/env python3
"""H81a: la ley `max(0, k - G)` y su universalidad entre recurrencias.

  python3 -B scripts/universalidad_h81.py --emitir
  python3 -B scripts/universalidad_h81.py --verificar
  python3 -B scripts/universalidad_h81.py --emitir-publicacion
  python3 -B scripts/universalidad_h81.py --auditar-publicacion

Que se cierra aqui
-----------------
H80 midio, para `v_l(z)` con `z` el rango de aparicion de Fibonacci, un atomo
`1/(l+1)` condicionado a `l | n` y una cola geometrica.  Ese enunciado no dice
de donde sale la forma; H81 lo afila y lo despega de `Q(sqrt 5)`:

1. EL ENUNCIADO CONDICIONAL.  Sea `k = v_l(p - (D/p))` y `G` geometrica de razon
   `1/l` (`P(G = g) = ((l-1)/l) l^-g`).  Entonces, punto a punto en distribucion,

       v_l(z) = max(0, k - G),

   es decir `P(v = j | k) = l^-k` si `j = 0`, `((l-1)/l) l^-(k-j)` si
   `1 <= j <= k`, y `0` si `j > k`.  El soporte es `{0, ..., k}`: no hay cola
   por encima de `k`, que es lo que la version de H80 no decia.

2. LAS MARGINALES SALEN DE AHI.  La densidad clave no es `1/l` sino `1/(l-1)`:
   los primos se reparten sin sesgo entre las `phi(l^j)` unidades modulo `l^j`
   y para cada signo de `(D/p)` la condicion `l^j | p - (D/p)` es una sola clase
   de unidad, luego

       P(l^j | n) = 1/(l^(j-1) (l-1)),      j >= 1.

   Sumando la ley por `k` con esa densidad (y `P(l | n) = 1/(l-1)`, que para
   `l = 3, D = 5` vale `1/2` y no `1/3`) sale, sin condicionar,

       P(v = 0) = (l^2 - l - 1)/(l^2 - 1),   P(v = 1) = 1/(l+1),
       P(v >= 2) = 1/(l^2 - 1),              P(l | z) = l/(l^2 - 1).

   Las tres ultimas suman `P(l | z)`, que es la identidad de H80: aqui es
   consecuencia de la ley, no una segunda medicion.  Condicionando a `l | n`
   vuelve el atomo `P(v = 0 | l | n) = 1/(l+1)` de H80, y con el
   `P(l | z) = P(l | n) (1 - 1/(l+1)) = l/(l^2 - 1)`.

3. UNIVERSALIDAD.  Se mide sobre seis recurrencias, cuatro discriminantes
   (`5, 8, 13, 20`): `(1,-1)` Fibonacci, `(3,1)` = Fibonacci al cuadrado,
   `(4,-1)` = Fibonacci al cubo, `(7,11)` = `3 + phi`, `(2,-1)` Pell,
   `(3,-1)` con `D = 13`.  El elemento es `u = alpha/beta = alpha^2/Q`, el unico
   de norma `1`; su orden es el rango de aparicion y divide `p - (D/p)`.

4. EL DESPLAZAMIENTO, y por que `(4,-1)` no es una excepcion.  Si `u' = u^m`
   entonces `z(u') = z(u)/gcd(z(u), m)`, que es teorema del kernel
   (`orden_potencia`, `orden_cubo_libre`, `orden_cubo_partido`).  En valoraciones:
   `v_l(z(u^m)) = max(0, v_l(z(u)) - v_l(m))`.  Es una identidad PUNTO A PUNTO,
   verificada aqui para todo primo y todo `l` del barrido; no una correccion
   estadistica.  De ahi que `(4,-1)` en `l = 3` de `P(v = 0 | k = 1) = 1` exacto:
   `2 + sqrt 5 = phi^3`, el exponente baja uno y el atomo se satura.

Lo que NO se prueba
-------------------
La ley `max(0, k - G)` es MEDICION: no hay teorema de equidistribucion detras.
La densidad `P(l^j | n) = 1/(l^(j-1)(l-1))` es la equidistribucion de los primos
en las unidades modulo `l^j`, independiente del caracter cuadratico (Chebotarev
en `Q(sqrt D, zeta_l)`): no esta formalizada.  El kernel prueba
`z(u^m) = z(u)/gcd(z(u), m)` bajo la hipotesis `hOrd` (que `u^y = 1` syss
`a | y`); que el elemento de la recurrencia tenga ese orden es medicion
(cruzada contra `zeta_div` de H80 en un subrango).  `l = 2` se documenta aparte
y no se adjudica: alli el cruce con `p mod 8` muestra que en `k = 1` el valor de
`v` es determinista por la clase de `p` modulo 8 (la geometrica de razon `1/2` es
la condicion `p = 1 mod 2^(g+2)`, no azar).  Eso reabre el mecanismo del atomo
con otra cara.  Nada de floats: todo es `int` y `fractions.Fraction`, y las
bandas se escriben antes de medir.
"""

import hashlib
import json
import math
import sys
from fractions import Fraction

ESQUEMA = "universalidad-h81-v1"
EVIDENCIA = "EVIDENCIA_UNIVERSALIDAD_H81.json"
PUBLICACION = "PUBLICACION_H81.json"
ARCHIVOS_PUBLICACION_H81 = (
    "FormalizacionMonotile/Topologia/UniversalidadH81.lean",
    "FormalizacionMonotile.lean",
    "scripts/universalidad_h81.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
)

P_LIMITE = 1000000
EXCLUIDOS = (2, 3, 5, 11, 13)
N_UNIVERSO = 78493          # primos <= 10^6 salvo EXCLUIDOS
PM_CRUCE = 200000           # subrango del cruce contra `zeta_div` de H80

# (nombre, P, Q, D) con `x^2 = P x - Q` y `D = P^2 - 4Q`.
FAMILIAS = (
    ("fib", 1, -1, 5),      # phi
    ("phi2", 3, 1, 5),      # phi^2   (u = fib^2)
    ("phi3", 4, -1, 20),    # phi^3   (u = fib^3)
    ("3+phi", 7, 11, 5),    # 3 + phi
    ("pell", 2, -1, 8),     # 1 + sqrt 2
    ("d13", 3, -1, 13),     # (3 + sqrt 13)/2
)
# Familias cuyo elemento NO es potencia propia de otro: sostienen la ley solas.
FAMILIAS_LIBRES = ("fib", "3+phi", "pell", "d13")
# Exponente `m` de cada familia respecto de `fib` (None si no es potencia).
POTENCIA = {"fib": 1, "phi2": 2, "phi3": 3, "3+phi": None, "pell": None,
            "d13": None}

ELLS_IMPARES = (3, 5, 7, 11, 13)
ELLS = (2,) + ELLS_IMPARES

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
    """Rango de aparicion de Fibonacci (`H80`), para el cruce."""
    if p == 2:
        return 3
    if p == 3:
        return 4
    if p == 5:
        return 5
    return min(d for n in (p - 1, p + 1) for d in divisores(n, spf)
               if fib_mod(d, p) == 0)


def leg(D, p):
    """Simbolo de Legendre `(D/p)` por el criterio de Euler."""
    r = pow(D % p, (p - 1) // 2, p)
    if r == 1:
        return 1
    if r == p - 1:
        return -1
    return 0


def elemento(P, Q, D, p):
    """`u = alpha/beta = alpha^2/Q` en `Z/p[sqrt D]`, con `alpha = (P+sqrt D)/2`."""
    inv4 = pow(4, p - 2, p)
    invQ = pow(Q % p, p - 2, p)
    a = ((P * P + D) % p) * inv4 % p
    b = ((2 * P) % p) * inv4 % p
    return (a * invQ % p, b * invQ % p)


def pot(u, e, D, p):
    """`u^e` en el anillo, con la multiplicacion `(a + b t)(c + d t)`."""
    a, b = 1, 0
    x, y = u
    while e:
        if e & 1:
            a, b = (a * x + b * y % p * D) % p, (a * y + b * x) % p
        x, y = (x * x + y * y % p * D) % p, (2 * x * y) % p
        e >>= 1
    return a, b


def pot_ell(u, ell, D, p):
    """`u^ell` con exponente pequeno fijo."""
    a, b = 1, 0
    x, y = u
    e = ell
    while e:
        if e & 1:
            a, b = (a * x + b * y % p * D) % p, (a * y + b * x) % p
        x, y = (x * x + y * y % p * D) % p, (2 * x * y) % p
        e >>= 1
    return a, b


def orden_en_anillo(P, Q, D, p, N, spf):
    """Orden exacto de `u` por division de `N`, para el cruce con `zeta_div`.

    Solo se usa en el subrango del cruce: es `O(log N)` potencias por primo y
    por eso no se corre sobre el millon.
    """
    u = elemento(P, Q, D, p)
    a = N
    n = N
    while n > 1:
        q = spf[n]
        while a % q == 0 and pot(u, a // q, D, p) == (1, 0):
            a //= q
        while n % q == 0:
            n //= q
    return a


def v_p(n, q):
    k = 0
    while n % q == 0:
        n //= q
        k += 1
    return k


def decimal_racional(fraccion, digitos=6):
    num, den = fraccion.numerator, fraccion.denominator
    if den < 0:
        num, den = -num, -den
    signo = "-" if num < 0 else ""
    num = abs(num)
    escala = 10 ** digitos
    val = (num * escala) // den
    return "%s%d.%0*d" % (signo, val // escala, digitos, val % escala)


def par(fraccion):
    return [fraccion.numerator, fraccion.denominator]


# --- 2. Bandas pre-registradas ----------------------------------------


def banda(predicha, n, sigmas=4):
    """`sigmas * sqrt(p(1-p)/n) + 1/200`, redondeada hacia arriba a `1/10^6`.

    Se calcula con `math.isqrt` sobre enteros: no hay floats en la decision.
    """
    if n <= 0:
        return Fraction(0)
    var = predicha * (1 - predicha) / n
    num = var.numerator
    den = var.denominator
    objetivo = sigmas * sigmas * num * 10 ** 12 // den
    k = math.isqrt(objetivo)
    while k * k < objetivo:
        k += 1
    return Fraction(k, 10 ** 6) + Fraction(1, 200)


N_MIN = 200                 # celda minima que entra en la ley por `k`


def k_tope(ell, n=N_UNIVERSO, minimo=N_MIN):
    """Mayor `k` con `n // ell^k >= minimo`.

    Se calcula ANTES de medir: el tope de celdas por `l` sale del conteo
    esperado, no de lo que convenga a los datos.  Un `k` con poblacion esperada
    por debajo de `N_MIN` no se adjudica aunque su histograma salga bonito.
    """
    k = 0
    while n // ell ** (k + 1) >= minimo:
        k += 1
    return k


K_TOPE = {ell: k_tope(ell) for ell in ELLS_IMPARES}


def ley_condicional(ell, j, k):
    """`P(v = j | k)` con `v = max(0, k - G)`, `G` geometrica de razon `1/ell`."""
    if j > k:
        return Fraction(0)
    if j == 0:
        return Fraction(1, ell ** k)
    return Fraction(ell - 1, ell) * Fraction(1, ell ** (k - j))


def ley_cola(ell, k):
    """`P(v >= 2 | k)`: una menos las dos anteriores, en forma cerrada."""
    if k <= 1:
        return Fraction(0)
    return 1 - Fraction(1, ell ** (k - 1))


def ley_marginal(ell, j):
    """`P(v = j)` sin condicionar, sumando la ley por `k` con
    `P(l^j | n) = 1/(l^(j-1) (l-1))`."""
    if j == 0:
        return Fraction(ell * ell - ell - 1, ell * ell - 1)
    if j == 1:
        return Fraction(1, ell + 1)
    return Fraction(1, ell * ell - 1)


# --- 3. Auditor -------------------------------------------------------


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


# --- 4. Preparacion y medicion ----------------------------------------


def preparar(pmax):
    spf = criba(pmax + 1)
    universo = [p for p in range(2, pmax + 1)
                if spf[p] == p and p not in EXCLUIDOS]
    return spf, universo


def medir_familia(P, Q, D, universo):
    """Para cada primo: `z | N` y `(k, v_l(z))` de cada `l` del barrido.

    Devuelve ademas, para `l = 2`, la terna `(p, k, v)`: el bloque `l = 2` la
    cruza con `p mod 8`, que es donde vive la rigidez 2-adica.
    """
    ok = 0
    datos = {ell: {} for ell in ELLS}
    dos = []
    for p in universo:
        N = p - leg(D, p)
        u = elemento(P, Q, D, p)
        w = pot(u, N, D, p)
        divide = w == (1, 0)
        if divide:
            ok += 1
        for ell in ELLS:
            if N % ell != 0:
                k = 0
                v = 0 if divide else -1
            else:
                k = v_p(N, ell)
                cur = pot(u, N // ell ** k, D, p)
                if cur == (1, 0):
                    v = 0
                else:
                    v = -1
                    for t in range(1, k + 1):
                        cur = pot_ell(cur, ell, D, p)
                        if cur == (1, 0):
                            v = t
                            break
            datos[ell].setdefault(k, []).append(v)
            if ell == 2:
                dos.append((p, k, v))
    return ok, datos, dos


# --- 5. Bloques -------------------------------------------------------


def bloque_elemento(nombre, P, Q, D, universo, mediciones):
    """`u = alpha/beta` y `z | p - (D/p)` en todo el rango."""
    aud = Auditor()
    ok, datos, _ = mediciones[nombre]
    aud.exigir(ok == len(universo), "z_divides_N", nombre, ok,
               len(universo))
    return {
        "aud": aud,
        "familia": nombre,
        "P": P, "Q": Q, "D": D,
        "N_primos": len(universo),
        "z_divides_N": ok,
        "fallos": len(universo) - ok,
        "elemento": "u = alpha/beta = alpha^2/Q, Norm(u) = 1",
    }


def bloque_cruce(spf, pmax):
    """`orden(u)` de la familia `(1,-1)` contra `zeta_div` de H80."""
    aud = Auditor()
    primos = [p for p in range(2, pmax + 1)
              if spf[p] == p and p not in (2, 3, 5)]
    malos = 0
    for p in primos:
        z = zeta_div(p, spf)
        N = p - leg(5, p)
        o = orden_en_anillo(1, -1, 5, p, N, spf)
        aud.exigir(o == z, "cruce_zeta", p, o, z)
        if o != z:
            malos += 1
    return {
        "aud": aud,
        "N": len(primos),
        "P_LIMITE": pmax,
        "malos": malos,
        "contraste": "orden de u = -phi^2 en Z/p[sqrt 5] contra zeta_div",
    }


def bloque_potencias(universo, mediciones):
    """`u_(m) = u_fib^m` en el anillo y el desplazamiento exacto de valoracion."""
    aud = Auditor()
    identidad = {}
    for nombre in ("phi2", "phi3"):
        identidad[nombre] = {"m": POTENCIA[nombre], "ok": True}
    # identidades en el anillo, primo a primo (`sqrt 20 = 2 sqrt 5`)
    for p in universo:
        f = elemento(1, -1, 5, p)
        u2 = elemento(3, 1, 5, p)
        u3 = elemento(4, -1, 20, p)
        u3_en_cinco = (u3[0], 2 * u3[1] % p)
        aud.exigir(pot(f, 2, 5, p) == u2, "u_phi2", p)
        aud.exigir(pot(f, 3, 5, p) == u3_en_cinco, "u_phi3", p)
        if pot(f, 2, 5, p) != u2:
            identidad["phi2"]["ok"] = False
        if pot(f, 3, 5, p) != u3_en_cinco:
            identidad["phi3"]["ok"] = False
    # desplazamiento punto a punto: v_l(z(u^m)) = max(0, v_l(z(u)) - v_l(m))
    # y, para `l` que no divide a `m`, igualdad exacta celda a celda
    corrimientos = []
    for nombre in ("phi2", "phi3"):
        m = POTENCIA[nombre]
        filas = []
        for ell in ELLS:
            vm = v_p(m, ell)
            base = mediciones["fib"][1][ell]
            dep = mediciones[nombre][1][ell]
            malos = 0
            for k in sorted(base):
                lb = base[k]
                ld = dep.get(k, [])
                aud.exigir(len(lb) == len(ld), "corrimiento_longitud",
                           nombre, ell, k)
                for a, b in zip(lb, ld):
                    esperado = max(0, a - vm)
                    aud.exigir(b == esperado, "corrimiento", nombre, ell, k,
                               a, b)
                    if b != esperado:
                        malos += 1
            filas.append({"familia": nombre, "ell": ell, "m": m,
                          "v_ell_m": vm, "malos": malos})
        corrimientos.extend(filas)
    return {
        "aud": aud,
        "identidad_anillo": identidad,
        "corrimientos": corrimientos,
        "regla": "v_l(z(u^m)) = max(0, v_l(z(u)) - v_l(m)) punto a punto; "
                 "para v_l(m) = 0 la igualdad es exacta (la regla lo incluye), "
                 "asi que solo se mueven los primos que dividen a m",
        "kernel": ["orden_potencia", "gcd_tres", "orden_cubo_libre",
                   "orden_cubo_partido"],
    }


def bloque_ley(universo, mediciones):
    """La ley `max(0, k - G)` celda a celda, sobre las familias libres."""
    aud = Auditor()
    tabla = []
    peor = [Fraction(0), None]
    for nombre in FAMILIAS_LIBRES:
        D = next(d for (n, p, q, d) in FAMILIAS if n == nombre)
        filas = []
        for ell in ELLS_IMPARES:
            por_k = mediciones[nombre][1][ell]
            maxdesv = Fraction(0)
            celdas = 0
            hist = {}
            for k in sorted(por_k):
                lst = por_k[k]
                n = len(lst)
                if k > K_TOPE[ell] or n < N_MIN:
                    continue
                celdas += 1
                h = _hist(lst)
                hist[str(k)] = {str(a): b for a, b in sorted(h.items())}
                # `v = v_l(z)` y `z | N` dan `v <= k`; el chequeo cierra la
                # puerta a un histograma que se salga del soporte
                aud.exigir(all(v <= k for v in lst), "soporte", nombre, ell, k)
                for j in range(0, k + 1):
                    pr = ley_condicional(ell, j, k)
                    d = abs(Fraction(h.get(j, 0), n) - pr)
                    aud.exigir(d <= banda(pr, n), "ley_k", nombre, ell, k, j,
                               h.get(j, 0), n)
                    if d > maxdesv:
                        maxdesv = d
            filas.append({"ell": ell, "celdas": celdas,
                          "k_tope": K_TOPE[ell],
                          "max_desvio": par(maxdesv),
                          "hist": hist})
            if maxdesv > peor[0]:
                peor = [maxdesv, nombre, ell]
        tabla.append({"familia": nombre, "D": D, "filas": filas})
    return {
        "aud": aud,
        "ley": "v_l(z) = max(0, k - G), k = v_l(p - (D/p)), "
               "G geometrica de razon 1/l: P(v = j | k) = l^-k si j = 0, "
               "((l-1)/l) l^-(k-j) si 1 <= j <= k, 0 si j > k",
        "banda": "4*sqrt(p(1-p)/n) + 1/200, con n >= 200",
        "tope_de_celdas": "mayor k con N/ell^k >= 200, fijado antes de medir",
        "celdas_por_encima_de_k": "el soporte es 0..k: v > k nunca se mide",
        "peor_desvio": par(peor[0]),
        "peor_celda": [peor[1], peor[2]] if peor[1] else None,
        "familias": tabla,
    }


def _hist(lst):
    h = {}
    for v in lst:
        h[v] = h.get(v, 0) + 1
    return h


def bloque_marginales(universo, mediciones):
    """Las marginales: la ley agregada con el histograma de `k` medido y las
    formas cerradas que salen de `P(l^j | n) = 1/(l^(j-1) (l-1))`."""
    aud = Auditor()
    filas = []
    for nombre in FAMILIAS_LIBRES:
        D = [f for f in FAMILIAS if f[0] == nombre][0][3]
        n_tot = len(universo)
        for ell in ELLS_IMPARES:
            por_k = mediciones[nombre][1][ell]
            vals = [v for k in por_k for v in por_k[k]]
            aud.exigir(len(vals) == n_tot, "marginal_total", nombre, ell)
            c0 = sum(1 for v in vals if v == 0)
            c1 = sum(1 for v in vals if v == 1)
            c2 = n_tot - c0 - c1
            p0 = Fraction(c0, n_tot)
            p1 = Fraction(c1, n_tot)
            p2 = Fraction(c2, n_tot)
            pz = Fraction(n_tot - c0, n_tot)
            pr0, pr1, pr2 = (ley_marginal(ell, j) for j in (0, 1, 2))
            prz = Fraction(ell, ell * ell - 1)
            # (a) la ley agregada con el histograma de `k` REALMENTE medido:
            #     P(v = j) = suma_k P(k) P(v = j | k), sin usar densidades.
            ag0 = Fraction(sum(len(por_k[k]) * ley_condicional(ell, 0, k)
                               for k in por_k), n_tot)
            ag1 = Fraction(sum(len(por_k[k]) * ley_condicional(ell, 1, k)
                               for k in por_k if k >= 1), n_tot)
            ag2 = Fraction(sum(len(por_k[k]) * ley_cola(ell, k)
                               for k in por_k), n_tot)
            aud.exigir(abs(p0 - ag0) <= banda(ag0, n_tot), "agregada_v0",
                       nombre, ell, c0)
            aud.exigir(abs(p1 - ag1) <= banda(ag1, n_tot), "agregada_v1",
                       nombre, ell, c1)
            aud.exigir(abs(p2 - ag2) <= banda(ag2, n_tot), "agregada_v2",
                       nombre, ell, c2)
            # (b) formas cerradas: anaden la densidad `P(l^j | n)`
            aud.exigir(abs(p0 - pr0) <= banda(pr0, n_tot), "marginal_v0",
                       nombre, ell, c0)
            aud.exigir(abs(p1 - pr1) <= banda(pr1, n_tot), "marginal_v1",
                       nombre, ell, c1)
            aud.exigir(abs(p2 - pr2) <= banda(pr2, n_tot), "marginal_v2",
                       nombre, ell, c2)
            aud.exigir(abs(pz - prz) <= banda(prz, n_tot), "marginal_ell_z",
                       nombre, ell, n_tot - c0)
            # (c) identidades exactas en Fraction, sin bandas
            aud.exigir(pr0 + pr1 + pr2 == 1, "marginal_suma", nombre, ell)
            aud.exigir(ag0 + ag1 + ag2 == 1, "agregada_suma", nombre, ell)
            aud.exigir(1 - pr0 == prz, "marginal_h80", nombre, ell)
            aud.exigir(pr1 + pr2 == prz, "marginal_h80_cola", nombre, ell)
            # (d) la densidad de `l | n` es `1/(l-1)`, no `1/l`
            delta = 1 - Fraction(len(por_k.get(0, [])), n_tot)
            aud.exigir(abs(delta - Fraction(1, ell - 1))
                       <= banda(Fraction(1, ell - 1), n_tot),
                       "densidad_l_n", nombre, ell, par(delta))
            # (e) condicionando a `l | n` vuelve el atomo `1/(l+1)` de H80
            n_cond = sum(len(por_k[k]) for k in por_k if k >= 1)
            p0c = Fraction(sum(1 for k in por_k if k >= 1
                               for v in por_k[k] if v == 0), n_cond)
            aud.exigir(abs(p0c - Fraction(1, ell + 1))
                       <= banda(Fraction(1, ell + 1), n_cond),
                       "marginal_condicionada", nombre, ell, par(p0c))
            filas.append({
                "familia": nombre, "D": D, "ell": ell, "N": n_tot,
                "P_v0": par(p0), "pred_v0": par(pr0), "agregada_v0": par(ag0),
                "P_v1": par(p1), "pred_v1": par(pr1), "agregada_v1": par(ag1),
                "P_v2": par(p2), "pred_v2": par(pr2), "agregada_v2": par(ag2),
                "P_ell_div_z": par(pz), "pred_ell_div_z": par(prz),
                "P_l_div_n": par(delta),
                "pred_P_l_div_n": par(Fraction(1, ell - 1)),
                "P_v0_condicional": par(p0c),
                "pred_v0_condicional": par(Fraction(1, ell + 1)),
                "N_condicional": n_cond,
            })
    return {"aud": aud,
            "ley": "P(v=0) = (l^2-l-1)/(l^2-1), P(v=1) = 1/(l+1), "
                   "P(v>=2) = 1/(l^2-1), P(l|z) = l/(l^2-1), "
                   "P(l|n) = 1/(l-1); condicionando a l | n: P(v=0) = 1/(l+1)",
            "dos_lecturas": "(a) agregando la ley con el histograma de k medido, "
                            "que comprueba la ley sin ninguna densidad; (b) las "
                            "formas cerradas, que anaden P(l^j|n)",
            "tabla": filas}


def bloque_dos(universo, mediciones):
    """`l = 2`: se documenta, no se adjudica; y se cruza con `p mod 8`.

    La ley alli no es una mezcla al azar: en `k = 1` el valor de `v` es una
    funcion determinista de `p mod 8` en casi todas las familias.  Se mide ese
    cruce y se deja escrito, porque es la pista del mecanismo (el atomo de `l`
    impar tendria que salir de una rigidez analoga en `p mod l^m`).
    """
    aud = Auditor()
    filas = []
    for nombre, P, Q, D in FAMILIAS:
        por_k = mediciones[nombre][1][2]
        dos = mediciones[nombre][2]
        for k in sorted(por_k):
            aud.exigir(k >= 1, "dos_divides_k", nombre, k)
        hist = {str(k): {str(a): b for a, b in sorted(_hist(por_k[k]).items())}
                for k in sorted(por_k) if len(por_k[k]) >= N_MIN}
        # desvio frente a la misma ley con `l = 2`, sin exigirlo
        maxdesv = Fraction(0)
        for k in sorted(por_k):
            lst = por_k[k]
            n = len(lst)
            if n < N_MIN:
                continue
            h = _hist(lst)
            for j in range(0, k + 1):
                d = abs(Fraction(h.get(j, 0), n) - ley_condicional(2, j, k))
                if d > maxdesv:
                    maxdesv = d
        # cruce `p mod 8` x `k` -> histograma de `v`
        cruz = {}
        for p, k, v in dos:
            cruz.setdefault((p % 8, k), {})
            d = cruz[(p % 8, k)]
            d[v] = d.get(v, 0) + 1
        celdas = []
        for clave in sorted(cruz):
            h = cruz[clave]
            n = sum(h.values())
            if n < N_MIN:
                continue
            dev = max(abs(Fraction(h.get(j, 0), n) - ley_condicional(2, j, clave[1]))
                      for j in range(0, clave[1] + 1))
            celdas.append({"p_mod8": clave[0], "k": clave[1], "n": n,
                           "hist": {str(a): b for a, b in sorted(h.items())},
                           "max_desvio": par(dev)})
        # en `k = 1` hay solo dos valores posibles: 0 y 1.  ?Es determinista?
        k1 = [c for c in celdas if c["k"] == 1]
        determinista = all(len(c["hist"]) == 1 for c in k1) if k1 else None
        filas.append({"familia": nombre, "D": D, "hist": hist,
                      "max_desvio_vs_ley": par(maxdesv),
                      "cruce_mod8": celdas,
                      "k1_determinista_por_mod8": determinista})
    return {
        "aud": aud,
        "estado": "documentado aparte: la ley no se adjudica en l = 2",
        "hallazgo": "en `k = 1` el valor de `v` es funcion determinista de "
                    "`p mod 8` en fib, phi3, pell y d13 (no asi en 3+phi); o "
                    "sea, la geometrica de razon 1/2 NO es azar, es la "
                    "condicion `p = 1 mod 2^(g+2)`.  phi2 difiere de fib en el "
                    "corrimiento exacto v -> max(0, v - 1) de su potencia.  En "
                    "pell la celda k = 2 solo existe para p = 3 mod 8, donde "
                    "v_2(z) = 0, y por eso cae entera en v = 2; no es una "
                    "excepcion, es la rigidez del cruce",
        "familias": filas,
    }


# --- 6. Auditoria global ----------------------------------------------


def auditar():
    spf, universo = preparar(P_LIMITE)
    mediciones = {}
    for nombre, P, Q, D in FAMILIAS:
        mediciones[nombre] = medir_familia(P, Q, D, universo)

    elems = [bloque_elemento(nombre, P, Q, D, universo, mediciones)
             for nombre, P, Q, D in FAMILIAS]
    cruce = bloque_cruce(spf, PM_CRUCE)
    potencias = bloque_potencias(universo, mediciones)
    ley = bloque_ley(universo, mediciones)
    marginales = bloque_marginales(universo, mediciones)
    dos = bloque_dos(universo, mediciones)

    aud = Auditor()
    for b in elems:
        aud.absorber(b["aud"])
    for b in (cruce["aud"], potencias["aud"], ley["aud"],
              marginales["aud"], dos["aud"]):
        aud.absorber(b)
    veredicto = "CONFIRMADA" if aud.fallas.total == 0 else "REFUTADA"

    return {
        "esquema": ESQUEMA,
        "hito": "H81",
        "P_LIMITE": P_LIMITE,
        "universo": {
            "N": len(universo),
            "excluidos": list(EXCLUIDOS),
            "nota": "primos p <= 10^6 salvo los que dividen 2*D*P*Q de alguna "
                    "familia",
        },
        "veredicto": veredicto,
        "comprobaciones": aud.comprobaciones,
        "fallos": aud.fallas.json(),
        "kernel_h81": {
            "modulo": "FormalizacionMonotile/Topologia/UniversalidadH81.lean",
            "valoracion": ["existe_vq", "vq", "vq_descomp", "spec_vq",
                           "vq_spec", "vq_dvd_iff", "vq_mul_pot",
                           "vq_mul_primo", "vq_pow_primo"],
            "orden": ["dvd_mul_gcd_iff", "orden_potencia"],
            "cubo": ["gcd_tres", "orden_cubo_libre", "orden_cubo_partido"],
            "hipotesis": "hOrd : forall y, p | u^y - 1 <-> a | y (el orden "
                         "existe y es `a`); no se formaliza la existencia del "
                         "orden en F_p[sqrt D]",
        },
        "elemento": [{k: v for k, v in b.items() if k != "aud"}
                     for b in elems],
        "cruce_fib": {k: v for k, v in cruce.items() if k != "aud"},
        "potencias": {k: v for k, v in potencias.items() if k != "aud"},
        "ley": {k: v for k, v in ley.items() if k != "aud"},
        "marginales": {k: v for k, v in marginales.items() if k != "aud"},
        "dos": {k: v for k, v in dos.items() if k != "aud"},
        "hipotesis": [
            "la ley v_l(z) = max(0, k - G) con G geometrica de razon 1/l es "
            "MEDIDA para l impar <= 13, seis recurrencias y p <= 1000000; no "
            "esta demostrada",
            "el soporte 0 <= v <= k es prediccion de la ley, no del histograma "
            "de H80, y se comprueba celda a celda",
            "las marginales P(v=0) = (l^2-l-1)/(l^2-1), P(v=1) = 1/(l+1), "
            "P(v>=2) = 1/(l^2-1) se obtienen de la ley por `k` usando "
            "P(l^j | n) = 1/(l^(j-1)(l-1)), que es equidistribucion de primos en "
            "las unidades modulo l^j (Chebotarev) y no se formaliza; se "
            "comprueban ademas agregando la ley con el histograma de k medido, "
            "que no usa ninguna densidad",
            "P(l | n) = 1/(l-1) y no 1/l: para l = 3, D = 5 vale 1/2 y se mide "
            "0.499968; de ahi el atomo 1/(l+1) condicionado, que es el de H80",
            "P(l | z) = l/(l^2-1) es la identidad de H80 y aqui sale como "
            "consecuencia exacta: 1 - (l^2-l-1)/(l^2-1) = l/(l^2-1)",
            "el corrimiento v_l(z(u^m)) = max(0, v_l(z(u)) - v_l(m)) SI es "
            "consecuencia del kernel (orden_potencia) bajo hOrd; aqui se "
            "verifica punto a punto contra la medicion independiente de cada "
            "familia",
            "el cruce orden(u) contra zeta_div solo cubre p <= 200000: por "
            "encima el calculo exacto del orden cuesta ~10 veces mas",
            "l = 2 queda fuera de la ley: se documenta el histograma, el cruce "
            "con p mod 8 y la desviacion, sin exigirla",
        ],
        "alcances": [
            "todo medido sobre los %d primos p <= 1000000 salvo %s"
            % (len(universo), ", ".join(str(p) for p in EXCLUIDOS)),
            "elemento u = alpha/beta = alpha^2/Q (norma 1): su orden es el "
            "rango de aparicion y divide p - (D/p)",
            "el barrido de l es {2, 3, 5, 7, 11, 13}; el de familias, seis, "
            "con D en {5, 8, 13, 20}",
            "las bandas de la ley se escribieron antes de medir: "
            "4*sqrt(p(1-p)/n) + 1/200, con celdas de n >= 200 y tope de k tal "
            "que N/l^k >= 200 (K_TOPE = %s)" % K_TOPE,
            "las identidades en Fraction (suma de marginales, identidad de "
            "H80, P(l|n) = 1/(l-1)) se comprueban exactas o con banda fija, "
            "sin ajustar nada a los datos",
            "no se usan floats ni aleatoriedad: Fraction, math.isqrt y "
            "aritmetica entera",
        ],
    }


# --- 7. Emision, verificacion, publicacion ----------------------------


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
    print(f"UNIVERSALIDAD-H81: {ev['universo']['N']} primos; "
          f"{ev['comprobaciones']} comprobaciones, "
          f"fallos={ev['fallos']['total']}, veredicto={ev['veredicto']}")
    for e in ev["elemento"]:
        print(f"  {e['familia']:6s} D={e['D']:2d}  z | N en "
              f"{e['z_divides_N']}/{e['N_primos']}")
    c = ev["cruce_fib"]
    print(f"  cruce: orden(u) == zeta_div en {c['N']} primos <= "
          f"{c['P_LIMITE']}, malos={c['malos']}")
    p = ev["potencias"]
    for i in p["identidad_anillo"].items():
        print(f"  anillo: u_{i[0]} = u_fib^{i[1]['m']} -> {i[1]['ok']}")
    for c in p["corrimientos"]:
        print(f"  corrimiento: {c['familia']} l={c['ell']} (v_l(m)="
              f"{c['v_ell_m']}) malos={c['malos']}")
    print(f"  ley: peor desvio {decimal_racional(Fraction(*ev['ley']['peor_desvio']))}"
          f" en {ev['ley']['peor_celda']}")
    for t in ev["ley"]["familias"]:
        fila = " ".join(f"l={f['ell']}:{decimal_racional(Fraction(*f['max_desvio']))}"
                        for f in t["filas"])
        print(f"    {t['familia']:6s} D={t['D']:2d}  {fila}")
    for t in ev["marginales"]["tabla"]:
        print(f"    {t['familia']:6s} l={t['ell']:2d} "
              f"P0={decimal_racional(Fraction(*t['P_v0']))}"
              f"/{decimal_racional(Fraction(*t['pred_v0']))} "
              f"P1={decimal_racional(Fraction(*t['P_v1']))} "
              f"P>=2={decimal_racional(Fraction(*t['P_v2']))} "
              f"P(l|z)={decimal_racional(Fraction(*t['P_ell_div_z']))}")
    for t in ev["dos"]["familias"]:
        print(f"    l=2 {t['familia']:6s} D={t['D']:2d} maxdesv="
              f"{decimal_racional(Fraction(*t['max_desvio_vs_ley']))}")
    return 0


def verificar():
    try:
        with open(EVIDENCIA, encoding="utf-8") as fh:
            guardado = json.load(fh)
    except OSError:
        print("RECHAZADO: falta la evidencia; corre --emitir")
        return 1
    actual = auditar()
    if canonico(guardado) != canonico(actual):
        print("RECHAZADO: la evidencia no coincide con la reaplicacion")
        for k in actual:
            if guardado.get(k) != actual[k]:
                print(f"  difiere: {k}")
        return 1
    if actual["fallos"]["total"] != 0:
        print(f"REFUTADA: {actual['fallos']['total']} fallos")
        return 1
    print(f"UNIVERSALIDAD-H81: OK ({actual['comprobaciones']} "
          f"comprobaciones, 0 fallos, {actual['veredicto']})")
    return 0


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
        raise SystemExit("PUBLICACION-H81: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H81}
    obj = {
        "esquema": "publicacion-h81-v1",
        "hito": "H81",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "universalidad_h81": {
            "veredicto": ev["veredicto"],
            "P_LIMITE": ev["P_LIMITE"],
            "universo": ev["universo"],
            "kernel_h81": ev["kernel_h81"],
            "elemento": ev["elemento"],
            "cruce_fib": ev["cruce_fib"],
            "potencias": ev["potencias"],
            "ley": ev["ley"],
            "marginales": ev["marginales"],
            "dos": ev["dos"],
            "comprobaciones": ev["comprobaciones"],
            "fallos": ev["fallos"]["total"],
            "hipotesis": ev["hipotesis"],
            "alcances": ev["alcances"],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H81: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H81.json")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h81-v1" or obj.get("hito") != "H81":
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
    bloque = obj.get("universalidad_h81", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("elemento") != ev["elemento"]
            or bloque.get("ley") != ev["ley"]
            or bloque.get("marginales") != ev["marginales"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]
            or bloque.get("fallos") != ev["fallos"]["total"]):
        print("RECHAZADO: el payload del H81a no coincide")
        return 1
    print(f"PUBLICACION-H81: OK ({conteos['modulos']} modulos, "
          f"{len(obj.get('archivos', {}))} archivos)")
    return 0


# --- 8. Tablas del README ---------------------------------------------


def _fila(celdas):
    return "| " + " | ".join(celdas) + " |"


def tabla_ley(ev):
    """Desvio maximo de la ley por celda, tal cual lo mide el auditor."""
    lineas = ["| familia | `Δ` | `ℓ` | celdas `k` | peor desvío |",
              "|---|---|---|---|---|"]
    for fam in ev["ley"]["familias"]:
        for f in fam["filas"]:
            lineas.append(_fila([
                "`%s`" % fam["familia"], "`%d`" % fam["D"],
                "`%d`" % f["ell"], str(f["celdas"]),
                decimal_racional(Fraction(*f["max_desvio"]))]))
    return "\n".join(lineas)


def tabla_marginales(ev):
    """Las marginales medidas, familia por familia y `l` por `l`."""
    lineas = ["| familia | `ℓ` | `P(v=0)` | `P(v=1)` | `P(v≥2)` | `P(ℓ∣z)` "
              "| `P(ℓ∣n)` | `P(v=0∣ℓ∣n)` |",
              "|---|---|---|---|---|---|---|---|"]
    for t in ev["marginales"]["tabla"]:
        lineas.append(_fila([
            "`%s`" % t["familia"], "`%d`" % t["ell"],
            decimal_racional(Fraction(*t["P_v0"])),
            decimal_racional(Fraction(*t["P_v1"])),
            decimal_racional(Fraction(*t["P_v2"])),
            decimal_racional(Fraction(*t["P_ell_div_z"])),
            decimal_racional(Fraction(*t["P_l_div_n"])),
            decimal_racional(Fraction(*t["P_v0_condicional"]))]))
    return "\n".join(lineas)


def tabla_predicciones():
    """Las formas cerradas que salen de `P(l^j | n)`; aritmetica exacta."""
    lineas = ["| `ℓ` | `P(v=0)` | `P(v=1)` | `P(v≥2)` | `ℓ/(ℓ²−1)` "
              "| `1/(ℓ−1)` | `1/(ℓ+1)` |",
              "|---|---|---|---|---|---|---|"]
    for ell in ELLS_IMPARES:
        l2 = ell * ell - 1
        vals = [Fraction(ell * ell - ell - 1, l2), Fraction(1, ell + 1),
                Fraction(1, l2), Fraction(ell, l2), Fraction(1, ell - 1),
                Fraction(1, ell + 1)]
        lineas.append(_fila(["`%d`" % ell]
                            + [decimal_racional(v) for v in vals]))
    return "\n".join(lineas)


def tabla_dos(ev):
    """`l = 2`: se documenta, no se adjudica."""
    lineas = ["| familia | `Δ` | peor desvío | `k=1` fijo por `p mod 8` |",
              "|---|---|---|---|"]
    for f in ev["dos"]["familias"]:
        det = f["k1_determinista_por_mod8"]
        lineas.append(_fila([
            "`%s`" % f["familia"], "`%d`" % f["D"],
            decimal_racional(Fraction(*f["max_desvio_vs_ley"])),
            "sí" if det else "no"]))
    return "\n".join(lineas)


def tablas_readme():
    with open(EVIDENCIA, encoding="utf-8") as fh:
        ev = json.load(fh)
    return "\n\n".join([tabla_ley(ev), tabla_marginales(ev),
                        tabla_predicciones(), tabla_dos(ev)])


def verificar_readme():
    """Las tablas del README se copian literales y se comprueban contra la
    evidencia: si una cifra cambia, esto falla."""
    try:
        with open(EVIDENCIA, encoding="utf-8") as fh:
            ev = json.load(fh)
        with open("README.md", encoding="utf-8") as fh:
            readme = fh.read()
    except OSError as exc:
        print(f"RECHAZADO: {exc}")
        return 1
    tablas = {"ley": tabla_ley(ev), "marginales": tabla_marginales(ev),
              "predicciones": tabla_predicciones(), "dos": tabla_dos(ev)}
    for nombre, texto in tablas.items():
        if texto not in readme:
            print(f"RECHAZADO: la tabla `{nombre}` no aparece literal en "
                  f"README.md")
            return 1
    if "## 93." not in readme:
        print("RECHAZADO: falta la seccion `## 93.` en README.md")
        return 1
    print(f"README-H81: OK (4 tablas literales, {ev['universo']['N']} primos)")
    return 0


def main(argv):
    if "--verificar" in argv:
        return verificar()
    if "--emitir" in argv:
        return emitir_evidencia()
    if "--emitir-publicacion" in argv:
        return emitir_publicacion()
    if "--auditar-publicacion" in argv:
        return auditar_publicacion()
    if "--tablas" in argv:
        print(tablas_readme())
        return 0
    if "--verificar-readme" in argv:
        return verificar_readme()
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
