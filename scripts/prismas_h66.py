#!/usr/bin/env python3
"""Auditor de la ley de tres sumandos, las paridades de `b_m` y la escalera
dorada del antiprisma (H66).

  python3 -B scripts/prismas_h66.py --verificar
  python3 -B scripts/prismas_h66.py --emitir-publicacion
  python3 -B scripts/prismas_h66.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `fractions`, `hashlib`,
`json` y `sys`.  Recalcula desde cero, con aritmetica exacta, el contenido de
`LeyTresSumandosAntiprismaH66.lean` y los hechos que el modulo delega al
certificado computacional:

  * Ley de tres sumandos.  Para el prisma impar `n = 2m+1` el grupo critico
    real es `Z/c_m + Z/c_m + Z/n`, cuya forma normal de Smith es
    `Z/g + Z/c_m + Z/l` con `g = gcd(c_m, n)` y `l = lcm(c_m, n)`.  Se compara
    la SNF del laplaciano reducido con la SNF de la matriz diagonal y se
    comprueba `g * c_m * l = c_m^2 n`.  Se registran las resonancias reales
    (`g > 1`) hasta `n = 201` y se refutan los valores propuestos
    `21, 33, 35, 51, 55, 63` (todos coprimos con su `c_m`).
  * Paridades.  `b_m = m (mod 2)`, `a_m = 1 - m (mod 2)`, `c_m` impar para
    todo `m <= 300`, y `3 | a_(2m) - 1`.
  * Antiprisma.  Con `F` la sucesion de Fibonacci, para `3 <= n <= 40` el
    numero de arboles generadores de `A_n` es `tau(A_n) = 2 n F_(2n)^2`,
    calculado por el determinante de Bareiss del laplaciano reducido.  Se
    calcula ademas la SNF exacta para `3 <= n <= 12`, la recurrencia
    `G_(n+2) = 3 G_(n+1) - G_n` de `G_n = F_(2n)` y se comprueba que el
    polinomio caracteristico entero de `L(A_n)` NO es divisible por
    `x^2 - 3x + 1` (la lectura espectral de `phi^2` es falsa: la escalera
    dorada es de la sucesion, no del espectro).

Todas las cifras se derivan de los bucles; ninguna se escribe a mano.
"""
import hashlib
import json
import sys
from fractions import Fraction

ESQUEMA = "prismas-antiprisma-h66-v1"
EVIDENCIA = "EVIDENCIA_PRISMAS_H66.json"
PUBLICACION = "PUBLICACION_H66.json"
ARCHIVOS_PUBLICACION_H66 = (
    "FormalizacionMonotile/Topologia/LeyTresSumandosAntiprismaH66.lean",
    "FormalizacionMonotile/Topologia/PrismasDodecagonalH65.lean",
    "FormalizacionMonotile.lean",
    "scripts/prismas_h66.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
)

SNF_MAX = 64
RESONANCIA_MAX = 201
PARIDAD_MAX = 300
ANTIPRISMA_ORDEN_MAX = 40
ANTIPRISMA_SNF_MAX = 12
ANTIPRISMA_CAR_MAX = 8

# Resonancias que el modulo Lean decide con `decide`.
LEAN_RESONANCIAS = [(15, 5), (45, 5)]
LEAN_NO_RESONANCIAS = [(21, 10), (33, 16), (35, 17), (51, 25), (55, 27),
                       (63, 31)]
LEAN_GRANDES = [(75, 37, 25), (95, 47, 19), (105, 52, 5),
                (135, 67, 5), (165, 82, 5), (195, 97, 5)]


# --- Sucesiones exactas -------------------------------------------------

def par_mu(n):
    """`(a_n, b_n)` con `a_n + b_n sqrt 3 = (2 + sqrt 3)^n`."""
    a, b = 1, 0
    for _ in range(n):
        a, b = 2 * a + 3 * b, a + 2 * b
    return a, b


PAR_MU = [par_mu(n) for n in range(PARIDAD_MAX + 2)]


def escalera(m):
    """`c_m = b_(m+1) + b_m`."""
    return PAR_MU[m + 1][1] + PAR_MU[m][1]


def gcd(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def lcm(a, b):
    if a == 0 or b == 0:
        return 0
    return a * b // gcd(a, b)


FIB = [0, 1]
for _ in range(2 * ANTIPRISMA_ORDEN_MAX + 160):
    FIB.append(FIB[-1] + FIB[-2])


# --- Aritmetica exacta de matrices --------------------------------------

def laplaciano_prisma(n):
    """Laplaciano entero de `C_n [] K_2` (aristas simples)."""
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


def laplaciano_antiprisma(n):
    """Laplaciano entero de `A_n`: dos ciclos de `n` vertices unidos por un
    zigzag (`i` con `n + i` y con `n + i - 1`).  Es `4`-regular."""
    N = 2 * n
    L = [[0] * N for _ in range(N)]
    aristas = set()
    for i in range(n):
        aristas.add((i, (i + 1) % n))
        aristas.add((n + i, n + (i + 1) % n))
        aristas.add((i, n + i))
        aristas.add((i, n + (i - 1) % n))
    for u, v in aristas:
        if u == v:
            continue
        L[u][u] += 1
        L[v][v] += 1
        L[u][v] -= 1
        L[v][u] -= 1
    return L


def reducida(L):
    return [fila[:-1] for fila in L[:-1]]


def smith(A):
    """Forma normal de Smith por pivote de valor absoluto minimo."""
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


def smith_diagonal(xs):
    """SNF de `Z/x_1 + ... + Z/x_k` via la matriz diagonal."""
    k = len(xs)
    A = [[0] * k for _ in range(k)]
    for i, x in enumerate(xs):
        A[i][i] = x
    return smith(A)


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


def determinante(M):
    """Determinante exacto por eliminacion libre de fracciones (Bareiss)."""
    A = [fila[:] for fila in M]
    n = len(A)
    if n == 0:
        return 1
    signo = 1
    prev = 1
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
                A[i][j] = (A[i][j] * A[t][t] - A[i][t] * A[t][j]) // prev
        prev = A[t][t]
        for i in range(t + 1, n):
            A[i][t] = 0
    return signo * A[n - 1][n - 1]


# --- Polinomios exactos (caracteristico del antiprisma) -----------------

def mul_mat(A, B):
    n, m, p = len(A), len(B), len(B[0])
    C = [[0] * p for _ in range(n)]
    for i in range(n):
        for k in range(m):
            if A[i][k]:
                for j in range(p):
                    C[i][j] += A[i][k] * B[k][j]
    return C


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


def pdiv(a, b):
    """Division de polinomios enteros (grado creciente); devuelve (q, r)."""
    a = list(a)
    q = [0] * max(len(a) - len(b) + 1, 0)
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


# --- Tramo A: ley de tres sumandos --------------------------------------

def grupo_impar(n):
    """Grupo critico predicho para `n = 2m+1`, en forma de Smith."""
    m = (n - 1) // 2
    c = escalera(m)
    g = gcd(c, n)
    l = lcm(c, n)
    return c, g, l, [x for x in (g, c, l) if x > 1]


def grupo_par(n):
    """Grupo predicho para `n = 2m` (la forma de Gemini, como grupo)."""
    m = n // 2
    b = PAR_MU[m][1]
    if n % 4 == 0:
        return no_triviales(smith_diagonal([m, 2 * b, 6 * b]))
    return no_triviales(smith_diagonal([b, b, 12 * m]))


def auditar_tres_sumandos(N=SNF_MAX):
    comprobaciones = 0
    fallos = []
    grupos = {}
    resonancias = []
    falla_forma_impar = []
    falla_forma_par = []
    orden_ok = 0
    cadena_ok = 0
    producto_ok = 0
    for n in range(3, N + 1):
        d = reducida(laplaciano_prisma(n))
        real = no_triviales(smith(d))
        tau = determinante(d)
        grupos[str(n)] = real
        comprobaciones += 1
        if es_cadena(real):
            cadena_ok += 1
        else:
            fallos.append(["cadena", n, real])
        comprobaciones += 1
        if producto(real) == tau:
            producto_ok += 1
        else:
            fallos.append(["producto", n, real, tau, producto(real)])
        if n % 2 == 1:
            c, g, l, pred = grupo_impar(n)
            comprobaciones += 2
            if pred == real:
                orden_ok += 1
            else:
                fallos.append(["grupo_impar", n, real, pred])
            if g * c * l == c * c * n:
                pass
            else:
                fallos.append(["orden_tres_sumandos", n, g, c, l])
            comprobaciones += 1
            if tau == n * (PAR_MU[n][0] - 1):
                pass
            else:
                fallos.append(["tau_impar", n, tau])
            simple = no_triviales(smith_diagonal([c, n * c]))
            if simple != real:
                falla_forma_impar.append(n)
        else:
            m = n // 2
            b = PAR_MU[m][1]
            pred = grupo_par(n)
            comprobaciones += 2
            if pred == real:
                orden_ok += 1
            else:
                fallos.append(["grupo_par", n, real, pred])
            if tau == 12 * m * b * b:
                pass
            else:
                fallos.append(["tau_par", n, tau])
            if n % 4 != 0:
                ingenua = no_triviales(smith_diagonal([m, 2 * b, 6 * b]))
                if ingenua != real:
                    falla_forma_par.append(n)
    # Resonancias reales hasta `RESONANCIA_MAX` (la lista completa no cabe
    # en el bucle de grupos, que solo llega a `N`).
    for n, g in auditar_resonancias():
        m = (n - 1) // 2
        c = escalera(m)
        resonancias.append({"n": n, "m": m, "c_m": c, "g": g,
                            "l": lcm(c, n)})
    # Lista de resonancias propuestas por Gemini, refutada.
    falsos = []
    for n, m in LEAN_NO_RESONANCIAS:
        comprobaciones += 1
        if gcd(escalera(m), n) == 1:
            falsos.append(n)
        else:
            fallos.append(["falso_positivo_resuena", n])
    for n, g in LEAN_RESONANCIAS:
        comprobaciones += 1
        m = (n - 1) // 2
        if gcd(escalera(m), n) == g:
            pass
        else:
            fallos.append(["resonancia_lean", n, m])
    for n, m, g in LEAN_GRANDES:
        comprobaciones += 1
        if gcd(escalera(m), n) == g:
            pass
        else:
            fallos.append(["resonancia_grande", n, m, g])
    return {
        "N": N,
        "grupos": grupos,
        "resonancias": resonancias,
        "resonancias_hasta": RESONANCIA_MAX,
        "resonancias_lista": [r["n"] for r in resonancias],
        "falsos_positivos": falsos,
        "falla_forma_impar": falla_forma_impar,
        "falla_forma_par": falla_forma_par,
        "cadena_ok": cadena_ok,
        "producto_ok": producto_ok,
        "orden_grupo_ok": orden_ok,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


def auditar_resonancias(N=RESONANCIA_MAX):
    """Lista completa de impares `n <= N` con `gcd(c_m, n) > 1`."""
    lista = []
    for n in range(3, N + 1, 2):
        m = (n - 1) // 2
        g = gcd(escalera(m), n)
        if g > 1:
            lista.append((n, g))
    return lista


# --- Tramo B: paridades -------------------------------------------------

def auditar_paridades(N=PARIDAD_MAX):
    comprobaciones = 0
    fallos = []
    b_ok = 0
    a_ok = 0
    c_ok = 0
    tres_ok = 0
    for m in range(N + 1):
        a, b = PAR_MU[m]
        comprobaciones += 2
        if b % 2 == m % 2:
            b_ok += 1
        else:
            fallos.append(["b", m, b % 2])
        if a % 2 == (1 - m) % 2:
            a_ok += 1
        else:
            fallos.append(["a", m, a % 2])
        comprobaciones += 1
        if escalera(m) % 2 == 1:
            c_ok += 1
        else:
            fallos.append(["c", m])
    for m in range(N // 2 + 1):
        comprobaciones += 1
        if (PAR_MU[2 * m][0] - 1) % 3 == 0:
            tres_ok += 1
        else:
            fallos.append(["tres", m])
    return {
        "N": N,
        "b_ok": b_ok,
        "a_ok": a_ok,
        "c_ok": c_ok,
        "tres_ok": tres_ok,
        "valores": {"b_0_10": [PAR_MU[m][1] for m in range(11)],
                    "c_0_10": [escalera(m) for m in range(11)]},
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


# --- Tramo C: la escalera dorada del antiprisma -------------------------

def auditar_antiprisma_orden(N=ANTIPRISMA_ORDEN_MAX):
    comprobaciones = 0
    fallos = []
    valores = {}
    for n in range(3, N + 1):
        tau = determinante(reducida(laplaciano_antiprisma(n)))
        pred = 2 * n * FIB[2 * n] * FIB[2 * n]
        valores[str(n)] = tau
        comprobaciones += 1
        if tau != pred:
            fallos.append(["tau_antiprisma", n, tau, pred])
    # La recurrencia de la escalera `G_n = F_(2n)`.
    rec_ok = 0
    for n in range(0, 60):
        comprobaciones += 1
        if FIB[2 * (n + 2)] == 3 * FIB[2 * (n + 1)] - FIB[2 * n]:
            rec_ok += 1
        else:
            fallos.append(["dorado_rec", n])
    # Identidad de duplicacion de Fibonacci.
    dup_ok = 0
    for n in range(1, 60):
        comprobaciones += 1
        if FIB[2 * n] == FIB[n] * (FIB[n + 1] + FIB[n - 1]):
            dup_ok += 1
        else:
            fallos.append(["fib_duplicacion", n])
    return {
        "N": N,
        "valores": valores,
        "tau_3_8": [valores[str(n)] for n in range(3, 9)],
        "dorado_rec_ok": rec_ok,
        "fib_duplicacion_ok": dup_ok,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


def auditar_antiprisma_snf(N=ANTIPRISMA_SNF_MAX):
    comprobaciones = 0
    fallos = []
    grupos = {}
    cadena_ok = 0
    producto_ok = 0
    for n in range(3, N + 1):
        d = reducida(laplaciano_antiprisma(n))
        real = no_triviales(smith(d))
        tau = determinante(d)
        grupos[str(n)] = real
        comprobaciones += 1
        if es_cadena(real):
            cadena_ok += 1
        else:
            fallos.append(["cadena_antiprisma", n, real])
        comprobaciones += 1
        if producto(real) == tau:
            producto_ok += 1
        else:
            fallos.append(["producto_antiprisma", n, real, tau])
        comprobaciones += 1
        if tau == 2 * n * FIB[2 * n] * FIB[2 * n]:
            pass
        else:
            fallos.append(["tau_antiprisma_snf", n, tau])
    return {
        "N": N,
        "grupos": grupos,
        "cadena_ok": cadena_ok,
        "producto_ok": producto_ok,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


def auditar_espectro_antiprisma(N=ANTIPRISMA_CAR_MAX):
    """`x^2 - 3x + 1` NO divide al caracteristico de `L(A_n)`."""
    comprobaciones = 0
    fallos = []
    restos = {}
    for n in range(3, N + 1):
        car = caracteristico(laplaciano_antiprisma(n))
        _, r = pdiv(car, [1, -3, 1])
        restos[str(n)] = r
        comprobaciones += 1
        if r == []:
            fallos.append(["factor_dorado_divide", n])
    return {
        "N": N,
        "restos": restos,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


# --- Composicion --------------------------------------------------------

def auditar():
    tres = auditar_tres_sumandos()
    paridades = auditar_paridades()
    orden = auditar_antiprisma_orden()
    snf = auditar_antiprisma_snf()
    espectro = auditar_espectro_antiprisma()
    comprobaciones = (tres["comprobaciones"] + paridades["comprobaciones"]
                      + orden["comprobaciones"] + snf["comprobaciones"]
                      + espectro["comprobaciones"])
    fallos = (tres["fallos"] + paridades["fallos"] + orden["fallos"]
              + snf["fallos"] + espectro["fallos"])
    lista = auditar_resonancias()
    return {
        "esquema": ESQUEMA,
        "tres_sumandos": tres,
        "paridades": paridades,
        "antiprisma_orden": orden,
        "antiprisma_snf": snf,
        "espectro_antiprisma": espectro,
        "resonancias_exactas": [
            {"n": n, "g": g} for n, g in lista],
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
    print(f"PRISMAS-ANTIPRISMA-H66: "
          f"{ev['tres_sumandos']['N']} prismas con SNF, "
          f"{len(ev['tres_sumandos']['resonancias'])} resonancias hasta "
          f"{ev['resonancias_exactas'][-1]['n']}, "
          f"{ev['paridades']['N']} indices de paridad, "
          f"{ev['antiprisma_orden']['N']} antiprismas con Bareiss, "
          f"{ev['antiprisma_snf']['N']} con SNF, "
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
        raise SystemExit("PUBLICACION-H66: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H66}
    obj = {
        "esquema": "publicacion-h66-v1",
        "hito": "H66",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "prismas_antiprisma": {
            "veredicto": ev["veredicto"],
            "N_snf": ev["tres_sumandos"]["N"],
            "grupos": ev["tres_sumandos"]["grupos"],
            "resonancias": [r["n"] for r in ev["tres_sumandos"]["resonancias"]],
            "resonancias_g": {str(r["n"]): r["g"] for r in
                              ev["tres_sumandos"]["resonancias"]},
            "falsos_positivos": ev["tres_sumandos"]["falsos_positivos"],
            "falla_forma_impar": ev["tres_sumandos"]["falla_forma_impar"],
            "falla_forma_par": ev["tres_sumandos"]["falla_forma_par"],
            "cadena_ok": ev["tres_sumandos"]["cadena_ok"],
            "producto_ok": ev["tres_sumandos"]["producto_ok"],
            "orden_grupo_ok": ev["tres_sumandos"]["orden_grupo_ok"],
            "paridad_N": ev["paridades"]["N"],
            "paridad_b_ok": ev["paridades"]["b_ok"],
            "paridad_a_ok": ev["paridades"]["a_ok"],
            "paridad_c_ok": ev["paridades"]["c_ok"],
            "paridad_tres_ok": ev["paridades"]["tres_ok"],
            "antiprisma_orden_N": ev["antiprisma_orden"]["N"],
            "tau_A3_A8": ev["antiprisma_orden"]["tau_3_8"],
            "antiprisma_snf_N": ev["antiprisma_snf"]["N"],
            "antiprisma_grupos": ev["antiprisma_snf"]["grupos"],
            "dorado_rec_ok": ev["antiprisma_orden"]["dorado_rec_ok"],
            "fib_duplicacion_ok": ev["antiprisma_orden"][
                "fib_duplicacion_ok"],
            "factor_dorado_divide": any(
                r == [] for r in ev["espectro_antiprisma"]["restos"].values()),
            "comprobaciones": ev["comprobaciones"],
            "leyes": [
                "Z/c + Z/c + Z/n = Z/g + Z/c + Z/l con g = gcd(c,n), l = lcm(c,n)",
                "g c l = c^2 n para todo prisma impar",
                "b_m = m (mod 2), a_m = 1 - m (mod 2), c_m impar",
                "3 divide a a_(2m) - 1",
                "las resonancias reales hasta 201 son 15, 45, 75, 95, 105, 135, 165, 195",
                "21, 33, 35, 51, 55, 63 no resuenan",
                "tau(A_n) = 2 n F_(2n)^2 para 3 <= n <= 40",
                "G_n = F_(2n) cumple G_(n+2) = 3 G_(n+1) - G_n",
                "x^2 - 3x + 1 no divide al caracteristico de L(A_n)",
            ],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H66: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    """Audita `PUBLICACION_H66.json`: sello, conteos, archivos y payload."""
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H66.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h66-v1" or obj.get("hito") != "H66":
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
    bloque = obj.get("prismas_antiprisma", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("N_snf") != ev["tres_sumandos"]["N"]
            or bloque.get("orden_grupo_ok")
            != ev["tres_sumandos"]["orden_grupo_ok"]
            or bloque.get("antiprisma_orden_N")
            != ev["antiprisma_orden"]["N"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]
            or bloque.get("resonancias")
            != [r["n"] for r in ev["tres_sumandos"]["resonancias"]]
            or bloque.get("falsos_positivos")
            != ev["tres_sumandos"]["falsos_positivos"]):
        print("RECHAZADO: el payload del H66 no coincide")
        return 1
    print(f"PUBLICACION-H66: OK ({conteos['modulos']} modulos, "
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
