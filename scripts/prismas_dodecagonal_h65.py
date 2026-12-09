#!/usr/bin/env python3
"""Auditor de los prismas `C_n [] K_2`, la escalera de Pell y el dodecagono
(H65).

  python3 -B scripts/prismas_dodecagonal_h65.py --verificar
  python3 -B scripts/prismas_dodecagonal_h65.py --emitir-publicacion
  python3 -B scripts/prismas_dodecagonal_h65.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `fractions`, `hashlib`,
`json`, `sys` y enteros de Python.  Recalcula desde cero, con aritmetica
exacta, el contenido de `PrismasDodecagonalH65.lean` y los hechos que el
modulo delega al certificado computacional:

  * Escalera de Pell.  Con `a_n = (parMu n).1` y `b_n = (parMu n).2`:
    `c_m = b_(m+1) + b_m = a_(m+1) - a_m`, `a_(2m) - 1 = 6 b_m^2`,
    `a_(2m+1) - 1 = c_m^2` y `b_(2m) = 2 a_m b_m`.  La matriz de
    transferencia `T = [[2,3],[1,2]]` cumple `T^n = [[a_n, 3 b_n],[b_n, a_n]]`,
    `det T = 1`, `traza T = 4` y `T^2 - 4T + I = 0`.
  * Orden del grupo critico.  `tau(n) = n (a_n - 1)` es el numero de arboles
    generadores de `C_n [] K_2`; se comprueba contra el determinante del
    laplaciano reducido calculado por dos formas normales de Smith
    independientes (una lenta, para `3 <= n <= 12`, y una rapida para
    `3 <= n <= 32`).  Las formas cerradas son `tau(2m) = 12 m b_m^2` y
    `tau(2m+1) = (2m+1) c_m^2`.  El caso `n = 2` es degenerado
    (`C_2 [] K_2 = C_4`, `tau = 4`).
  * Formas de Gemini.  Se calcula la forma normal de Smith exacta y se prueba:
    la forma impar `Z/c_m + Z/(n c_m)` vale si y solo si `gcd(c_m, n) = 1`
    (falla en `n = 15`); la forma par `Z/m + Z/(2b_m) + Z/(6b_m)` vale si y
    solo si `4 | n` (falla en `n = 6, 10, 14, 18, 22, 26, 30` y acierta en
    `4, 8, 12, 16, 20, 24, 28, 32`).  Para `n = 2m` con `m` impar y
    `gcd(m, b_m) = 1` el grupo real es `Z/b_m + Z/(12 m b_m)`, que tampoco es
    la forma propuesta.
  * Dodecagono.  El polinomio caracteristico entero de `L(C_12)` se calcula
    por Newton (trazas de las potencias, con `Fraction`) y coincide con la
    lista `coefC12` del modulo Lean; se factoriza exactamente como
    `x (x-4) (x-3)^2 (x-2)^2 (x-1)^2 (x^2-4x+1)^2`, se divide dos veces por
    `x^2 - 4x + 1` (resto cero, tercer resto no nulo) y se comprueba que el
    minimo del laplaciano es el de la adyacencia con `x = 2 - y`.
  * Escision de `-3`.  Para todo primo `3 <= p <= 500`, el numero de rayos
    isotropos de `u^2 + 3v^2 = 0` es `2` si `p = 1 (mod 3)`, `0` si
    `p = 2 (mod 3)` y `1` si `p = 3` (rama).

Todas las cifras se derivan de los bucles; ninguna se escribe a mano.
"""
import hashlib
import json
import sys
from fractions import Fraction

ESQUEMA = "prismas-dodecagonal-h65-v1"
EVIDENCIA = "EVIDENCIA_PRISMAS_DODECAGONAL_H65.json"
PUBLICACION = "PUBLICACION_H65.json"
ARCHIVOS_PUBLICACION_H65 = (
    "FormalizacionMonotile/Topologia/PrismasDodecagonalH65.lean",
    "FormalizacionMonotile.lean",
    "scripts/prismas_dodecagonal_h65.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
)

SNF_MAX = 32
SNF_LENTO_MAX = 12
ORDEN_MAX = 96
ESCISION_MAX = 2000

# Listas incrustadas en el modulo Lean; el auditor las recalcula.
LEAN_COEF_C12 = [0, -144, 1716, -8008, 19305, -27456, 24752,
                 -14688, 5814, -1520, 252, -24, 1]
LEAN_QC12 = [0, -144, 564, -904, 769, -376, 106, -16, 1]
LEAN_ADJ_MIN = [0, -12, 0, 19, 0, -8, 0, 1]


# --- La sucesion de Pell `parMu` ----------------------------------------

def par_mu(n):
    """`(a_n, b_n)` con `a_n + b_n sqrt 3 = (2 + sqrt 3)^n`."""
    a, b = 1, 0
    for _ in range(n):
        a, b = 2 * a + 3 * b, a + 2 * b
    return a, b


PAR_MU = [par_mu(n) for n in range(ORDEN_MAX + 2)]


def escalera(m):
    """`c_m = b_(m+1) + b_m`."""
    return PAR_MU[m + 1][1] + PAR_MU[m][1]


def gcd(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


# --- Aritmetica exacta de matrices --------------------------------------

def laplaciano_ciclo(n):
    """Laplaciano entero de `C_n` (aristas simples, `n >= 3`)."""
    L = [[0] * n for _ in range(n)]
    for i in range(n):
        j = (i + 1) % n
        L[i][i] += 1
        L[j][j] += 1
        L[i][j] -= 1
        L[j][i] -= 1
    return L


def laplaciano_prisma(n):
    """Laplaciano entero de `C_n [] K_2` (no dirigido, aristas simples)."""
    N = 2 * n
    L = [[0] * N for _ in range(N)]
    for i in range(n):
        for u, v in ((i, (i + 1) % n),
                     (n + i, n + (i + 1) % n),
                     (i, n + i)):
            L[u][u] += 1
            L[v][v] += 1
            L[u][v] -= 1
            L[v][u] -= 1
    return L


def reducida(L):
    return [fila[:-1] for fila in L[:-1]]


def smith_rapida(A):
    """Forma normal de Smith por pivote de valor absoluto minimo.

    Al elegir siempre la entrada no nula de menor valor absoluto y reducir
    con division entera, las entradas no crecen y el algoritmo termina en
    tiempo polinomial para estas matrices de Laplaciano.
    """
    A = [fila[:] for fila in A]
    n = len(A)
    m = len(A[0]) if n else 0
    t = 0
    while t < n and t < m:
        piv = None
        for i in range(t, n):
            for j in range(t, m):
                if A[i][j] != 0 and (piv is None or abs(A[i][j]) < abs(piv[0])):
                    piv = (A[i][j], i, j)
        if piv is None:
            break
        _, i0, j0 = piv
        A[t], A[i0] = A[i0], A[t]
        for r in range(n):
            A[r][t], A[r][j0] = A[r][j0], A[r][t]
        while True:
            p = A[t][t]
            cambio = False
            for i in range(t + 1, n):
                if A[i][t] != 0:
                    q = A[i][t] // p
                    if q:
                        for c in range(t, m):
                            A[i][c] -= q * A[t][c]
                    if A[i][t] != 0:
                        A[t], A[i] = A[i], A[t]
                        cambio = True
                        break
            if cambio:
                continue
            for j in range(t + 1, m):
                if A[t][j] != 0:
                    q = A[t][j] // p
                    if q:
                        for r in range(t, n):
                            A[r][j] -= q * A[r][t]
                    if A[t][j] != 0:
                        for r in range(n):
                            A[r][t], A[r][j] = A[r][j], A[r][t]
                        cambio = True
                        break
            if cambio:
                continue
            malo = None
            for i in range(t + 1, n):
                for j in range(t + 1, m):
                    if A[i][j] % A[t][t] != 0:
                        malo = (i, j)
                        break
                if malo is not None:
                    break
            if malo is None:
                break
            for c in range(t, m):
                A[t][c] += A[malo[0]][c]
        if A[t][t] < 0:
            A[t] = [-x for x in A[t]]
        t += 1
    return [A[i][i] for i in range(min(n, m))]


def smith_lenta(A):
    """Segunda implementacion, independiente de la anterior: recorre el
    subbloque en orden lexicografico, sin criterio de pivote minimo.  Solo se
    usa para `3 <= n <= 12`, donde es rapida, como control cruzado."""
    A = [fila[:] for fila in A]
    n = len(A)
    m = len(A[0]) if n else 0
    t = 0
    while t < n and t < m:
        piv = None
        for i in range(t, n):
            for j in range(t, m):
                if A[i][j] != 0:
                    piv = (i, j)
                    break
            if piv is not None:
                break
        if piv is None:
            break
        i, j = piv
        A[t], A[i] = A[i], A[t]
        for r in range(n):
            A[r][t], A[r][j] = A[r][j], A[r][t]
        while True:
            if A[t][t] == 0:
                break
            cambio = False
            for i in range(t + 1, n):
                if A[i][t] % A[t][t] != 0:
                    q = A[i][t] // A[t][t]
                    for c in range(m):
                        A[i][c] -= q * A[t][c]
                    A[t], A[i] = A[i], A[t]
                    cambio = True
                    break
            if cambio:
                continue
            for j in range(t + 1, m):
                if A[t][j] % A[t][t] != 0:
                    q = A[t][j] // A[t][t]
                    for r in range(n):
                        A[r][j] -= q * A[r][t]
                    for r in range(n):
                        A[r][t], A[r][j] = A[r][j], A[r][t]
                    cambio = True
                    break
            if cambio:
                continue
            for i in range(t + 1, n):
                q = A[i][t] // A[t][t]
                for c in range(m):
                    A[i][c] -= q * A[t][c]
            for j in range(t + 1, m):
                q = A[t][j] // A[t][t]
                for r in range(n):
                    A[r][j] -= q * A[r][t]
            malo = None
            for i in range(t + 1, n):
                for j in range(t + 1, m):
                    if A[i][j] % A[t][t] != 0:
                        malo = (i, j)
                        break
                if malo is not None:
                    break
            if malo is None:
                break
            for c in range(m):
                A[t][c] += A[malo[0]][c]
        if A[t][t] < 0:
            A[t] = [-x for x in A[t]]
        t += 1
    return [A[i][i] for i in range(min(n, m))]


def smith_diagonal(xs):
    """SNF de `Z/x_1 + ... + Z/x_k` via la matriz diagonal."""
    k = len(xs)
    A = [[0] * k for _ in range(k)]
    for i, x in enumerate(xs):
        A[i][i] = x
    return smith_rapida(A)


def producto(xs):
    p = 1
    for x in xs:
        p *= x
    return p


def no_triviales(d):
    return [x for x in d if x > 1]


def es_cadena(d):
    return all(d[i] != 0 and d[i + 1] % d[i] == 0
               for i in range(len(d) - 1))


# --- Tramo 1: escalera de Pell ------------------------------------------

def mul_mat2(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return (a * e + b * g, a * f + b * h,
            c * e + d * g, c * f + d * h)


def pot_mat2(k):
    R = (1, 0, 0, 1)
    for _ in range(k):
        R = mul_mat2(R, (2, 3, 1, 2))
    return R


def det_mat2(A):
    return A[0] * A[3] - A[1] * A[2]


def auditar_pell(N=ORDEN_MAX):
    comprobaciones = 0
    fallos = []
    cuenta = {"escalera": 0, "salto": 0, "par": 0, "impar": 0,
              "b_doble": 0, "potencia": 0, "determinante": 0,
              "traza": 0, "cayley": 0}
    for m in range(N + 1):
        a_m, b_m = PAR_MU[m]
        a_s, b_s = PAR_MU[m + 1]
        comprobaciones += 2
        if escalera(m) == b_s + b_m:
            cuenta["escalera"] += 1
        else:
            fallos.append(["escalera", m])
        if escalera(m) == a_s - a_m:
            cuenta["salto"] += 1
        else:
            fallos.append(["salto", m])
    for m in range(N // 2 + 1):
        a_2m, b_2m = PAR_MU[2 * m]
        a_m, b_m = PAR_MU[m]
        comprobaciones += 2
        if a_2m - 1 == 6 * b_m * b_m:
            cuenta["par"] += 1
        else:
            fallos.append(["par", m])
        if b_2m == 2 * a_m * b_m:
            cuenta["b_doble"] += 1
        else:
            fallos.append(["b_doble", m])
        comprobaciones += 1
        if PAR_MU[2 * m + 1][0] - 1 == escalera(m) * escalera(m):
            cuenta["impar"] += 1
        else:
            fallos.append(["impar", m])
    for k in range(N + 1):
        a_k, b_k = PAR_MU[k]
        comprobaciones += 2
        if pot_mat2(k) == (a_k, 3 * b_k, b_k, a_k):
            cuenta["potencia"] += 1
        else:
            fallos.append(["potencia", k])
        if det_mat2(pot_mat2(k)) == 1:
            cuenta["determinante"] += 1
        else:
            fallos.append(["determinante", k])
    comprobaciones += 2
    T = (2, 3, 1, 2)
    if T[0] + T[3] == 4 and T[0] + T[3] == 2 * PAR_MU[1][0]:
        cuenta["traza"] += 1
    else:
        fallos.append(["traza"])
    T2 = mul_mat2(T, T)
    if tuple(T2[i] - 4 * T[i] + (1 if i in (0, 3) else 0)
             for i in range(4)) == (0, 0, 0, 0):
        cuenta["cayley"] += 1
    else:
        fallos.append(["cayley"])
    return {
        "N": N,
        "cuenta": cuenta,
        "traza_T": T[0] + T[3],
        "det_T": det_mat2(T),
        "mu_cuadratica": {"a2": PAR_MU[2][0], "a1": PAR_MU[1][0],
                          "b2": PAR_MU[2][1], "b1": PAR_MU[1][1]},
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


# --- Tramo 2: orden del grupo critico y formas de Gemini ----------------

def orden_prisma(n):
    return n * (PAR_MU[n][0] - 1)


def auditar_ordenes(N=ORDEN_MAX):
    comprobaciones = 0
    fallos = []
    par_ok = 0
    impar_ok = 0
    for n in range(3, N + 1):
        tau = orden_prisma(n)
        comprobaciones += 1
        if n % 2 == 0:
            m = n // 2
            b_m = PAR_MU[m][1]
            comprobaciones += 1
            if tau == 12 * m * b_m * b_m:
                par_ok += 1
            else:
                fallos.append(["par", n])
        else:
            m = (n - 1) // 2
            c = escalera(m)
            comprobaciones += 1
            if tau == n * c * c:
                impar_ok += 1
            else:
                fallos.append(["impar", n])
    comprobaciones += 1
    anomalia = {"n": 2, "tau_formula_par": 12 * 1 * PAR_MU[1][1] ** 2,
                "tau_real": 4,
                "motivo": "C_2 [] K_2 = C_4: la arista doble colapsa"}
    if orden_prisma(2) == 12:
        anomalia["formula_par_da"] = orden_prisma(2)
    else:
        fallos.append(["anomalia_n2"])
    return {
        "N": N,
        "par_ok": par_ok,
        "impar_ok": impar_ok,
        "anomalia_n2": anomalia,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


def determinante_entero(M):
    """Determinante exacto por eliminacion libre de fracciones (Bareiss)."""
    A = [fila[:] for fila in M]
    n = len(A)
    if n == 0:
        return 1
    signo = 1
    previo = 1
    for t in range(n - 1):
        if A[t][t] == 0:
            fila = None
            for i in range(t + 1, n):
                if A[i][t] != 0:
                    fila = i
                    break
            if fila is None:
                return 0
            A[t], A[fila] = A[fila], A[t]
            signo = -signo
        for i in range(t + 1, n):
            for j in range(t + 1, n):
                A[i][j] = (A[i][j] * A[t][t] - A[i][t] * A[t][j]) // previo
        previo = A[t][t]
        for i in range(t + 1, n):
            A[i][t] = 0
    return signo * A[n - 1][n - 1]


def auditar_snf(NMAX=SNF_MAX, NLENTO=SNF_LENTO_MAX):
    comprobaciones = 0
    fallos = []
    grupos = {}
    orden_ok = 0
    cadena_ok = 0
    control_cruzado = 0
    gemini_par = {"total": 0, "coincide": 0, "falla": [], "acierta": []}
    gemini_impar = {"total": 0, "coincide": 0, "falla": [], "acierta": []}
    gemini_par_ley = {"cuatro_divide_coincide": True,
                      "dos_mod_cuatro_falla": True}
    coprimos = {"coprimo_coincide": True, "no_coprimo_falla": True}
    alternativa_par = {"m_impar_coprimo": [], "descripcion":
                       "n = 2m, m impar, gcd(m, b_m) = 1"}
    criterios = {}
    determinantes = 0
    for n in range(3, NMAX + 1):
        R = reducida(laplaciano_prisma(n))
        d = smith_rapida(R)
        comprobaciones += 2
        if determinante_entero(R) == orden_prisma(n):
            determinantes += 1
        else:
            fallos.append(["determinante_bareiss", n])
        if n <= NLENTO:
            comprobaciones += 1
            if smith_lenta(reducida(laplaciano_prisma(n))) == d:
                control_cruzado += 1
            else:
                fallos.append(["control_cruzado", n])
        if len(d) == 2 * n - 1:
            cadena_ok += 1
        else:
            fallos.append(["rango", n])
        if producto(d) == orden_prisma(n):
            orden_ok += 1
        else:
            fallos.append(["orden_snf", n])
        nt = no_triviales(d)
        grupos[str(n)] = nt
        if not es_cadena(nt):
            fallos.append(["cadena_snf", n])
        if n % 2 == 0:
            m = n // 2
            b_m = PAR_MU[m][1]
            candidato = [m, 2 * b_m, 6 * b_m]
            referencia = smith_diagonal(candidato)
            gemini_par["total"] += 1
            comprobaciones += 2
            if referencia == nt:
                gemini_par["coincide"] += 1
                gemini_par["acierta"].append(n)
            else:
                gemini_par["falla"].append({
                    "n": n, "m": m, "b_m": b_m,
                    "gcd_m_b": gcd(m, b_m),
                    "snf_real": nt, "candidato": candidato,
                    "snf_candidato": referencia})
            if (n % 4 == 0) != (referencia == nt):
                gemini_par_ley["cuatro_divide_coincide"] = False
            if (n % 4 == 2) and referencia == nt:
                gemini_par_ley["dos_mod_cuatro_falla"] = False
            criterios[str(n)] = {"gcd_m_b": gcd(m, b_m),
                                 "cuatro_divide": n % 4 == 0,
                                 "gemini": referencia == nt,
                                 "real": nt}
            if m % 2 == 1 and gcd(m, b_m) == 1:
                alternativa = smith_diagonal([b_m, 12 * m * b_m])
                comprobaciones += 1
                alternativa_par["m_impar_coprimo"].append(
                    {"n": n, "m": m, "b_m": b_m,
                     "prediccion": [b_m, 12 * m * b_m],
                     "snf": alternativa, "real": nt,
                     "coincide": alternativa == nt})
                if alternativa != nt:
                    fallos.append(["alternativa_par", n])
        else:
            m = (n - 1) // 2
            c = escalera(m)
            candidato = [c, n * c]
            referencia = smith_diagonal(candidato)
            gemini_impar["total"] += 1
            comprobaciones += 2
            if referencia == nt:
                gemini_impar["coincide"] += 1
                gemini_impar["acierta"].append(n)
            else:
                gemini_impar["falla"].append({
                    "n": n, "c_m": c, "gcd_c_n": gcd(c, n),
                    "snf_real": nt, "candidato": candidato,
                    "snf_candidato": referencia})
            if (gcd(c, n) == 1) != (referencia == nt):
                coprimos["coprimo_coincide"] = False
            if gcd(c, n) > 1 and referencia == nt:
                coprimos["no_coprimo_falla"] = False
    return {
        "N_max": NMAX,
        "control_cruzado": control_cruzado,
        "determinantes_bareiss": determinantes,
        "grupos": grupos,
        "orden_ok": orden_ok,
        "cadena_ok": cadena_ok,
        "gemini_par": gemini_par,
        "gemini_impar": gemini_impar,
        "ley_cuatro_divide_n": gemini_par_ley,
        "ley_coprimo_impar": coprimos,
        "alternativa_par": alternativa_par,
        "criterios": criterios,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


# --- Tramo 3: el dodecagono ---------------------------------------------

def mul_mat(A, B):
    n = len(A)
    m = len(B[0])
    k = len(B)
    C = [[0] * m for _ in range(n)]
    for i in range(n):
        for j in range(m):
            s = 0
            for t in range(k):
                s += A[i][t] * B[t][j]
            C[i][j] = s
    return C


def pot_mat(A, e):
    n = len(A)
    R = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for _ in range(e):
        R = mul_mat(R, A)
    return R


def traza(A):
    return sum(A[i][i] for i in range(len(A)))


def caracteristico(M):
    """Coeficientes (grado creciente) de `det(xI - M)` por Newton."""
    n = len(M)
    trazas = [0] * (n + 1)
    P = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        P = mul_mat(P, M)
        trazas[k] = traza(P)
    c = [Fraction(1)]
    for k in range(1, n + 1):
        s = Fraction(0)
        for i in range(1, k + 1):
            s += c[k - i] * trazas[i]
        c.append(-s / k)
    enteros = []
    for i in range(n, -1, -1):
        x = c[i]
        if x.denominator != 1:
            raise ArithmeticError("coeficiente no entero")
        enteros.append(x.numerator)
    return enteros


def pmul(a, b):
    if not a or not b:
        return []
    q = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            q[i + j] += x * y
    return q


def padd(a, b):
    n = max(len(a), len(b))
    r = [0] * n
    for i, x in enumerate(a):
        r[i] += x
    for i, x in enumerate(b):
        r[i] += x
    return r


def pcomp(p, q):
    """`p(q(x))` por Horner."""
    r = []
    for c in reversed(p):
        r = padd([c], pmul(q, r))
    return r


def pstrip(a):
    b = list(a)
    while b and b[-1] == 0:
        b.pop()
    return b


def pdiv(a, b):
    """Division exacta de polinomios enteros (grado creciente)."""
    a = list(a)
    q = [0] * (len(a) - len(b) + 1)
    while a and a[-1] == 0:
        a.pop()
    while len(a) >= len(b) and any(a):
        d = len(a) - len(b)
        c = a[-1] // b[-1]
        q[d] = c
        for i in range(len(b)):
            a[i + d] -= c * b[i]
        while a and a[-1] == 0:
            a.pop()
    return q, a


def auditar_dodecagono():
    n = 12
    L = laplaciano_ciclo(n)
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        A[i][(i + 1) % n] = 1
        A[(i + 1) % n][i] = 1
    comprobaciones = 0
    fallos = []
    car = caracteristico(L)
    comprobaciones += 1
    if car != LEAN_COEF_C12:
        fallos.append(["caracteristico", car])
    factor = [1, -4, 1]
    # x (x-4) (x-3)^2 (x-2)^2 (x-1)^2 (x^2-4x+1)^2
    espectro = pmul([0, 1],
                    pmul([-4, 1],
                         pmul(pmul([-3, 1], [-3, 1]),
                              pmul(pmul([-2, 1], [-2, 1]),
                                   pmul(pmul([-1, 1], [-1, 1]),
                                        pmul(factor, factor))))))
    comprobaciones += 1
    if espectro != car:
        fallos.append(["espectro", espectro])
    q1, r1 = pdiv(car, factor)
    q2, r2 = pdiv(q1, factor)
    q3, r3 = pdiv(q2, factor)
    comprobaciones += 3
    if r1 != [] or r2 != []:
        fallos.append(["divisibilidad", r1, r2])
    if r3 == []:
        fallos.append(["multiplicidad", "el cubo divide"])
    comprobaciones += 1
    if q2 != LEAN_QC12:
        fallos.append(["cociente", q2])
    comprobaciones += 1
    if pmul(pmul(factor, factor), q2) != car:
        fallos.append(["producto", "no reconstruye"])
    # Minimo del laplaciano y el de la adyacencia con x = 2 - y.
    lap_min = pmul([0, 1],
                   pmul([-4, 1],
                        pmul([-3, 1],
                             pmul([-2, 1], pmul([-1, 1], factor)))))
    resto = pmul([-3, 1], pmul([-2, 1], pmul([-1, 1], factor)))
    comprobaciones += 2
    if pmul(lap_min, resto) != car:
        fallos.append(["minimo_divide"])
    adj_min = pmul([0, 1],
                   pmul([-4, 0, 1],
                        pmul([-1, 0, 1], [-3, 0, 1])))
    comprobaciones += 1
    if adj_min != LEAN_ADJ_MIN:
        fallos.append(["adj_min", adj_min])
    comprobaciones += 1
    comp = pstrip(pcomp(LEAN_ADJ_MIN, [2, -1]))
    if comp != [-x for x in lap_min]:
        fallos.append(["sustitucion", comp])
    # La adyacencia anula su minimo.
    A7 = pot_mat(A, 7)
    A5 = pot_mat(A, 5)
    A3 = pot_mat(A, 3)
    A1 = pot_mat(A, 1)
    cero = [[A7[i][j] - 8 * A5[i][j] + 19 * A3[i][j] - 12 * A1[i][j]
             for j in range(n)] for i in range(n)]
    comprobaciones += 1
    if any(any(fila) for fila in cero):
        fallos.append(["minimo_adyacencia"])
    return {
        "n": n,
        "caracteristico": car,
        "factor_mu": factor,
        "cociente": q2,
        "multiplicidad_mu": 2,
        "resto_tercera_division": r3,
        "minimo_laplaciano": lap_min,
        "minimo_adyacencia": adj_min,
        "sustitucion_2_menos_y": comp,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


# --- Tramo 4: escision de `-3` ------------------------------------------

def es_primo(p):
    if p < 2:
        return False
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1
    return True


def rayos_menos_tres(p):
    """Raices de `x^2 + 3 = 0` mod `p`; una sola si `p = 3` (rama)."""
    return [x for x in range(p) if (x * x + 3) % p == 0]


def auditar_escision(PMAX=ESCISION_MAX):
    comprobaciones = 0
    fallos = []
    total = 0
    ok = 0
    por_clase = {"0": 0, "1": 0, "2": 0}
    ejemplos = {}
    for p in range(3, PMAX + 1):
        if not es_primo(p):
            continue
        total += 1
        rayos = rayos_menos_tres(p)
        clase = 0 if p == 3 else p % 3
        esperado = 1 if clase == 0 else (2 if clase == 1 else 0)
        comprobaciones += 1
        if len(rayos) == esperado:
            ok += 1
            por_clase[str(clase)] += 1
        else:
            fallos.append(["escision", p, len(rayos), esperado])
        if p <= 31:
            ejemplos[str(p)] = len(rayos)
    return {
        "P_max": PMAX,
        "primos": total,
        "escision_ok": ok,
        "por_clase": por_clase,
        "ejemplos": ejemplos,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


# --- Evidencia y publicacion --------------------------------------------

def auditar():
    pell = auditar_pell()
    ordenes = auditar_ordenes()
    snf = auditar_snf()
    dodecagono = auditar_dodecagono()
    escision = auditar_escision()
    comprobaciones = (pell["comprobaciones"] + ordenes["comprobaciones"]
                      + snf["comprobaciones"] + dodecagono["comprobaciones"]
                      + escision["comprobaciones"])
    fallos = (pell["fallos"] + ordenes["fallos"] + snf["fallos"]
              + dodecagono["fallos"] + escision["fallos"])
    return {
        "esquema": ESQUEMA,
        "pell": pell,
        "ordenes": ordenes,
        "snf": snf,
        "dodecagono": dodecagono,
        "escision": escision,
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
    print(f"PRISMAS-DODECAGONAL-H65: "
          f"{ev['snf']['N_max']} prismas con SNF "
          f"({ev['snf']['control_cruzado']} con control cruzado), "
          f"{ev['ordenes']['par_ok']} ordenes pares, "
          f"{ev['ordenes']['impar_ok']} ordenes impares, "
          f"{ev['escision']['primos']} primos con escision, "
          f"{ev['comprobaciones']} comprobaciones, "
          f"veredicto {ev['veredicto']}")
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
        raise SystemExit("PUBLICACION-H65: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H65}
    obj = {
        "esquema": "publicacion-h65-v1",
        "hito": "H65",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "prismas_dodecagonal": {
            "veredicto": ev["veredicto"],
            "N_snf": ev["snf"]["N_max"],
            "control_cruzado": ev["snf"]["control_cruzado"],
            "determinantes_bareiss": ev["snf"]["determinantes_bareiss"],
            "grupos": ev["snf"]["grupos"],
            "orden_ok": ev["snf"]["orden_ok"],
            "cadena_ok": ev["snf"]["cadena_ok"],
            "N_orden": ev["ordenes"]["N"],
            "ordenes_pares": ev["ordenes"]["par_ok"],
            "ordenes_impares": ev["ordenes"]["impar_ok"],
            "anomalia_n2": ev["ordenes"]["anomalia_n2"],
            "gemini_impar_coincide": ev["snf"]["gemini_impar"]["coincide"],
            "gemini_impar_falla": [f["n"] for f in
                                   ev["snf"]["gemini_impar"]["falla"]],
            "gemini_par_coincide": ev["snf"]["gemini_par"]["coincide"],
            "gemini_par_falla": [f["n"] for f in
                                 ev["snf"]["gemini_par"]["falla"]],
            "ley_cuatro_divide_n": ev["snf"]["ley_cuatro_divide_n"],
            "ley_coprimo_impar": ev["snf"]["ley_coprimo_impar"],
            "alternativa_par": ev["snf"]["alternativa_par"],
            "caracteristico_c12": ev["dodecagono"]["caracteristico"],
            "cociente_c12": ev["dodecagono"]["cociente"],
            "multiplicidad_mu": ev["dodecagono"]["multiplicidad_mu"],
            "escision_primos": ev["escision"]["primos"],
            "escision_ok": ev["escision"]["escision_ok"],
            "escision_por_clase": ev["escision"]["por_clase"],
            "comprobaciones": ev["comprobaciones"],
            "leyes": [
                "c_m = b_(m+1) + b_m = a_(m+1) - a_m",
                "a_(2m) - 1 = 6 b_m^2 y b_(2m) = 2 a_m b_m",
                "a_(2m+1) - 1 = c_m^2",
                "T^n = [[a_n, 3 b_n], [b_n, a_n]], det T = 1, traza T = 4, T^2 = 4T - 1",
                "|K(C_n [] K_2)| = n (a_n - 1) para 3 <= n <= 32",
                "|K(C_(2m) [] K_2)| = 12 m b_m^2",
                "|K(C_(2m+1) [] K_2)| = (2m+1) c_m^2",
                "la forma impar Z/c_m + Z/(n c_m) vale syss gcd(c_m, n) = 1",
                "la forma par Z/m + Z/(2b_m) + Z/(6b_m) vale syss 4 | n",
                "x^2 - 4x + 1 divide dos veces al caracteristico de L(C_12)",
                "-3 es residuo mod p syss p = 1 (mod 3); p = 3 ramifica",
            ],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H65: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    """Audita `PUBLICACION_H65.json`: sello, conteos, archivos y payload."""
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H65.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h65-v1" or obj.get("hito") != "H65":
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
    bloque = obj.get("prismas_dodecagonal", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("N_snf") != ev["snf"]["N_max"]
            or bloque.get("orden_ok") != ev["snf"]["orden_ok"]
            or bloque.get("control_cruzado") != ev["snf"]["control_cruzado"]
            or bloque.get("escision_ok") != ev["escision"]["escision_ok"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]
            or bloque.get("gemini_impar_coincide")
            != ev["snf"]["gemini_impar"]["coincide"]
            or bloque.get("gemini_par_coincide")
            != ev["snf"]["gemini_par"]["coincide"]):
        print("RECHAZADO: el payload del H65 no coincide")
        return 1
    print(f"PUBLICACION-H65: OK ({conteos['modulos']} modulos, "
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
