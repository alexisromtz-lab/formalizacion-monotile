#!/usr/bin/env python3
"""H80a: el carril del `5` cerrado en el kernel y la ley `l+1` que lo contiene.

  python3 -B scripts/carril_cinco_h80.py --emitir
  python3 -B scripts/carril_cinco_h80.py --verificar
  python3 -B scripts/carril_cinco_h80.py --emitir-publicacion
  python3 -B scripts/carril_cinco_h80.py --auditar-publicacion

Que se cierra aqui
------------------
H79 dejo probado `5 | z(p) => p = +-1 mod 5` y midio que en el rango solo
aparece `p = 1 mod 5`.  Las dos mitades de ese enunciado son distintas:

* la NECESIDAD (`5 | z => p = 1 mod 5`) ahora es teorema del kernel bajo la
  forma refinada de Lucas (`carril_cinco_cerrado`): la fila `4 mod 5` que la
  version burda dejaba abierta muere por reciprocidad cuadratica, porque alli
  `z | p - 1` y `p - 1 = 3 mod 5`;
* el CONVERSO (`p = 1 mod 5 => 5 | z`) es FALSO y este auditor lo refuta con
  testigos explicitos.

La sorpresa: los fallos del converso no son ruido.  Son exactamente la masa
atomica de una ley que vale para TODO primo `l`:

    P(v_l(z) = 0) = 1/(l+1),
    P(v_l(z) = j) = ((l-1)/(l+1)) * l^(-(j-1)),  j >= 1.

Para `l = 5` el atomo es `1/6` y la cola decae como `1/5`; para `l = 2` la ley
global da `1/3, 1/3, 1/6, 1/12, ...` y, restringida a la clase libre `(1, +1)`
de H79, reproduce la cascada `1/6, 1/6, 1/3, 1/6, ...`.  El carril del `5` no
es una excepcion: es la instancia `l = 5` de una misma ley.

Las dieciseis clases
--------------------
`2` es inerte y `5` ramifica en `Q(sqrt 5)`.  El esqueleto conjunto
`(p mod 8, p mod 5)` tiene `4 * 4 = 16 = phi(40)` clases, que es el grupo de
Galois de `Q(zeta 40)`.  El kernel sella que todo primo fuera de `{2, 5}` cae
en una de esas 16 casillas; que cada casilla reciba densidad `1/16` es
Chebotarev, y aqui se contrasta contra una banda exacta escrita antes de medir.

Lo que NO se prueba
-------------------
La ley `l+1` es medicion, no teorema.  La forma refinada de Lucas entra como
hipotesis del kernel, no se formaliza.  La equidistribucion de las 16 clases es
Chebotarev (medido), no un teorema de este arbol.  Nada de floats: todas las
predicciones y bandas son `int` y `fractions.Fraction`.
"""

import hashlib
import json
import math
import sys
from fractions import Fraction

ESQUEMA = "carril-cinco-h80-v1"
EVIDENCIA = "EVIDENCIA_CARRIL_CINCO_H80.json"
PUBLICACION = "PUBLICACION_H80.json"
ARCHIVOS_PUBLICACION_H80 = (
    "FormalizacionMonotile/Topologia/ClasesDosAdicasH79.lean",
    "FormalizacionMonotile.lean",
    "scripts/carril_cinco_h80.py",
    "scripts/helly_torsion_h80.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
    "EVIDENCIA_HELLY_TORSION_H80.json",
)

P_LIMITE = 1000000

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
    """`z(p)` = rank of apparition de Fibonacci = orden de `u = -phi^2`."""
    if p == 2:
        return 3
    if p == 3:
        return 4
    if p == 5:
        return 5
    return min(d for n in (p - 1, p + 1) for d in divisores(n, spf)
               if fib_mod(d, p) == 0)


def v_p(n, q):
    k = 0
    while n % q == 0:
        n //= q
        k += 1
    return k


def leg5(p):
    """Simbolo de Legendre `(5/p)` por reciprocidad: `(p/5)`."""
    r = p % 5
    if r == 0:
        return 0
    return 1 if r in (1, 4) else -1


def phi_euler(n):
    r, m, q = n, n, 2
    while q * q <= m:
        if m % q == 0:
            r = r // q * (q - 1)
            while m % q == 0:
                m //= q
        q += 1
    if m > 1:
        r = r // m * (m - 1)
    return r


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
    return spf, primos, zs


# --- 4. Bloques -------------------------------------------------------

# Constantes registradas (medidas en H80 sobre p <= 10^6).
N_PRIMOS = 78498
N_CINCO_EN_Z = 16351   # total, incluida la excepcion p = 5
N_P1 = 19617            # primos p = 1 mod 5
N_CONVERSO_FALLA = 3267  # p = 1 mod 5 con 5 no divide a z

# Bandas escritas antes de medir.
BANDA_CLASE_16 = Fraction(1, 100)    # 0.01 sobre la masa de cada clase
BANDA_CLASE_8 = Fraction(1, 100)
JMAX = 6


def bloque_kernel(primos):
    """Las cuatro filas de la tabla, verificadas como aritmetica pura."""
    aud = Auditor()
    for p in primos:
        r = p % 5
        if r == 2:
            aud.exigir((p + 1) % 5 != 0, "fila2", p)
        if r == 3:
            aud.exigir((p + 1) % 5 != 0, "fila3", p)
        if r == 4:
            aud.exigir((p - 1) % 5 != 0, "fila4", p)
        if r == 0:
            # solo `p = 5` cae en la fila nula
            aud.exigir(p == 5, "fila0", p)
    return {"aud": aud, "filas": 4, "primos": len(primos)}


def bloque_necesidad(primos, zs):
    """`5 | z(p) => p = 1 mod 5` sobre todo el rango."""
    aud = Auditor()
    por_residuo = {0: 0, 1: 0, 2: 0, 3: 0, 4: 0}
    con_cinco = 0
    for p in primos:
        if zs[p] % 5 == 0:
            con_cinco += 1
            por_residuo[p % 5] += 1
            if p != 5:
                aud.exigir(p % 5 == 1, "necesidad", p, zs[p])
    aud.exigir(con_cinco == N_CINCO_EN_Z, "con_cinco", con_cinco)
    aud.exigir(por_residuo[0] == 1, "residuo0", por_residuo[0])
    aud.exigir(por_residuo[1] == N_CINCO_EN_Z - 1, "residuo1", por_residuo[1])
    aud.exigir(por_residuo[2] == 0, "residuo2", por_residuo[2])
    aud.exigir(por_residuo[3] == 0, "residuo3", por_residuo[3])
    aud.exigir(por_residuo[4] == 0, "residuo4", por_residuo[4])
    return {
        "aud": aud,
        "con_cinco_en_z": con_cinco,
        "por_residuo": {str(k): v for k, v in por_residuo.items()},
        "excepcion": {"p": 5, "z": zs[5], "cinco_dvd_z": zs[5] % 5 == 0,
                      "p_mod_5": 5 % 5},
    }


def bloque_converso(primos, zs):
    """El converso es falso: testigos y estructura del fallo."""
    aud = Auditor()
    fallos, exitos = [], 0
    for p in primos:
        if p % 5 != 1:
            continue
        if zs[p] % 5 == 0:
            exitos += 1
        else:
            fallos.append(p)
            cociente = (p - 1) // zs[p]
            aud.exigir(cociente % 5 == 0, "cociente_5", p, zs[p], cociente)
    aud.exigir(len(fallos) == N_CONVERSO_FALLA, "n_fallos", len(fallos))
    aud.exigir(exitos == N_CINCO_EN_Z - 1, "n_exitos", exitos)
    aud.exigir(len(fallos) + exitos == N_P1, "total_p1", len(fallos) + exitos)
    return {
        "aud": aud,
        "p_1_mod_5": len(fallos) + exitos,
        "con_cinco": exitos,
        "sin_cinco": len(fallos),
        "testigos": fallos[:20],
        "estructura": ("todo fallo tiene (p-1)/z(p) = 0 mod 5: el factor 5 "
                       "de p-1 queda en el cofactor, no en el periodo"),
        "veredicto": "CONVERSO REFUTADO",
    }


def bloque_chebotarev(primos):
    """Las 16 clases del esqueleto (2,5) contra la densidad 1/16."""
    aud = Auditor()
    base = [p for p in primos if p not in (2, 5)]
    n = len(base)
    aud.exigir(n == N_PRIMOS - 2, "base", n)
    aud.exigir(phi_euler(40) == 16, "phi40", phi_euler(40))
    aud.exigir(n % 16 == 0, "n_div_16", n % 16)
    predicha = Fraction(n, 16)
    celdas = {}
    for p in base:
        k = (p % 8, p % 5)
        celdas[k] = celdas.get(k, 0) + 1
    esperadas = {(a, b) for a in (1, 3, 5, 7) for b in (1, 2, 3, 4)}
    aud.exigir(set(celdas) == esperadas, "soporte16",
               sorted(set(celdas) ^ esperadas))
    tabla = []
    for k in sorted(celdas):
        c = celdas[k]
        desvio = abs(Fraction(c) - predicha)
        aud.exigir(desvio <= Fraction(n) * BANDA_CLASE_16, "clase16", k, c)
        tabla.append({"p_mod_8": k[0], "p_mod_5": k[1], "cuenta": c,
                      "densidad": par(Fraction(c, n)),
                      "desvio": par(desvio)})
    aud.exigir(sum(celdas.values()) == n, "suma16", sum(celdas.values()))
    # agregacion a las 8 clases de H79: (p mod 8, (5/p))
    ocho = {}
    for p in base:
        k = (p % 8, leg5(p))
        ocho[k] = ocho.get(k, 0) + 1
    pred8 = Fraction(n, 8)
    tabla8 = []
    for k in sorted(ocho):
        c = ocho[k]
        desvio = abs(Fraction(c) - pred8)
        aud.exigir(desvio <= Fraction(n) * BANDA_CLASE_8, "clase8", k, c)
        tabla8.append({"p_mod_8": k[0], "legendre_5": k[1], "cuenta": c,
                       "densidad": par(Fraction(c, n))})
    return {
        "aud": aud,
        "N": n,
        "phi_40": phi_euler(40),
        "prediccion": par(Fraction(1, 16)),
        "prediccion_conteo": par(predicha),
        "banda": par(BANDA_CLASE_16),
        "clases": tabla,
        "agregadas_8": tabla8,
        "soporte": "4 residuos impares mod 8 x 4 residuos no nulos mod 5",
        "campo": "Q(zeta 40) contiene Q(sqrt 5): 2 inerte, 5 ramificado",
    }


def ley_ele(ell, j):
    """Prediccion exacta de `P(v_l(z) = j)`."""
    if j == 0:
        return Fraction(1, ell + 1)
    return Fraction(ell - 1, ell + 1) * Fraction(1, ell) ** (j - 1)


def banda_ele(predicha, n):
    return max(Fraction(1, 200), predicha / 10) + Fraction(30, n)


def bloque_cascada(primos, zs):
    """La ley `l+1` (condicional) y la ley `l/(l^2-1)` (incondicional)."""
    aud = Auditor()
    tabla = []
    atomo_cinco = None
    universo = [p for p in primos if p not in (2, 3, 5)]
    n0 = len(universo)
    for ell in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        base = [p for p in universo if (p - leg5(p)) % ell == 0]
        n = len(base)
        hist = {}
        for p in base:
            j = v_p(zs[p], ell)
            hist[j] = hist.get(j, 0) + 1
        aud.exigir(sum(hist.values()) == n, "suma_hist", ell)
        filas = []
        for j in range(JMAX + 1):
            c = hist.get(j, 0)
            pr = ley_ele(ell, j)
            desvio = abs(Fraction(c, n) - pr) if n else Fraction(0)
            banda = banda_ele(pr, n)
            aud.exigir(desvio <= banda, "ley_ele", ell, j, c, par(pr))
            filas.append({"j": j, "cuenta": c,
                          "densidad": par(Fraction(c, n)) if n else [0, 1],
                          "prediccion": par(pr),
                          "banda": par(banda)})
        # la serie predicha suma exactamente 1
        total = ley_ele(ell, 0)
        serie = Fraction(ell - 1, ell + 1) * Fraction(1, 1 - Fraction(1, ell))
        aud.exigir(total + serie == 1, "serie_suma", ell)
        # la masa de ser divisible por `l`
        masa = 1 - ley_ele(ell, 0)
        aud.exigir(masa == Fraction(ell, ell + 1), "masa", ell)
        c0 = hist.get(0, 0)
        aud.exigir(abs(Fraction(c0, n) - Fraction(1, ell + 1))
                   <= banda_ele(Fraction(1, ell + 1), n), "atomo", ell, c0)
        # La simetria de niveles: como la cola es geometrica de razon 1/l,
        # la masa `v >= 2` es exactamente la masa del atomo `v = 0`, y ambas
        # valen 1/(l+1).  `n - c0 - c1` no depende de JMAX: es exacta.
        c1 = hist.get(1, 0)
        v2 = n - c0 - c1
        desvio_v2 = abs(Fraction(v2 - c0, n))
        banda_v2 = banda_ele(Fraction(1, ell + 1), n)
        aud.exigir(desvio_v2 <= banda_v2, "simetria_niveles", ell, c0, v2)
        if ell == 5:
            atomo_cinco = c0
        # La ley incondicional: P(l | z) = l/(l^2-1) = 1/(l-1) * l/(l+1).
        cz = sum(1 for p in universo if zs[p] % ell == 0)
        p_z = Fraction(cz, n0)
        pred_z = Fraction(ell, ell * ell - 1)
        p_n = Fraction(n, n0)
        pred_n = Fraction(1, ell - 1)
        aud.exigir(abs(p_z - pred_z) <= banda_ele(pred_z, n0),
                   "ley_incondicional", ell, cz, par(pred_z))
        aud.exigir(abs(p_n - pred_n) <= banda_ele(pred_n, n0),
                   "densidad_de_n", ell, n, par(pred_n))
        # el producto es exacto como racional, no como decimal
        aud.exigir(pred_n * masa == pred_z, "producto_exacto", ell)
        # el modelo del elemento aleatorio del l-Sylow queda refutado:
        # predice P(l | z | l | n) = (l-1)/l, y (l-1)/l < l/(l+1) siempre.
        aud.exigir(Fraction(ell - 1, ell) < masa
                   and masa - Fraction(ell - 1, ell) == Fraction(
                       1, ell * (ell + 1)),
                   "refuta_elemento_aleatorio", ell)
        tabla.append({
            "ell": ell, "N": n, "N_universo": n0,
            "hist": {str(k): v for k, v in sorted(hist.items())},
            "P_coprima": par(Fraction(c0, n)),
            "prediccion_coprima": par(Fraction(1, ell + 1)),
            "v_mayor_igual_2": v2,
            "desvio_simetria": par(Fraction(v2 - c0, n)),
            "P_divisible": par(Fraction(n - c0, n)),
            "prediccion_divisible": par(masa),
            "P_z_incondicional": par(p_z),
            "prediccion_incondicional": par(pred_z),
            "P_n": par(p_n),
            "prediccion_P_n": par(pred_n),
            "filas": filas,
        })
    aud.exigir(atomo_cinco == N_CONVERSO_FALLA, "atomo5_converso",
               atomo_cinco)
    return {"aud": aud,
            "ley": "condicional a l | n: P(v_l z = j) = 1/(l+1) si j = 0 y "
                   "((l-1)/(l+1)) l^-(j-1) si j >= 1; forma afilada: "
                   "P(v_l z >= 2) = P(v_l z = 0) = 1/(l+1); incondicional: "
                   "P(l | z) = 1/(l-1) * l/(l+1) = l/(l^2-1)",
            "universo": ("primos p <= 1000000 salvo 2, 3 y 5: N = "
                         f"{n0}"),
            "tabla": tabla}


# --- 5. Auditoria global ---------------------------------------------


def auditar():
    spf, primos, zs = preparar(P_LIMITE)
    ker = bloque_kernel(primos)
    nec = bloque_necesidad(primos, zs)
    con = bloque_converso(primos, zs)
    che = bloque_chebotarev(primos)
    cas = bloque_cascada(primos, zs)

    aud = Auditor()
    for bloque in (ker["aud"], nec["aud"], con["aud"], che["aud"],
                   cas["aud"]):
        aud.absorber(bloque)
    veredicto = "CONFIRMADA" if aud.fallas.total == 0 else "REFUTADA"

    return {
        "esquema": ESQUEMA,
        "hito": "H80",
        "P_LIMITE": P_LIMITE,
        "veredicto": veredicto,
        "comprobaciones": aud.comprobaciones,
        "fallos": aud.fallas.json(),
        "kernel_h80": {
            "necesidad": "carril_cinco_cerrado: 5 | z p -> p % 5 = 1 "
                         "(bajo Lucas refinado, p != 5)",
            "excepcion": "cinco_dvd_z_excepcion: z 5 = 5, 5 | z 5, 5 % 5 = 0",
            "direccion": "carril_cinco_direccion: p % 5 = 4 -> not 5 | z p",
            "filas": ["cinco_no_dvd_de_dos", "cinco_no_dvd_de_tres",
                      "cinco_no_dvd_de_cuatro"],
            "esqueleto": "esqueleto_dos_cinco: p impar y p % 5 != 0",
            "lucas_refinado": "HIPOTESIS: (p%5 = 1 o 4) -> z | p-1; "
                              "(p%5 = 2 o 3) -> z | p+1",
        },
        "necesidad": {k: v for k, v in nec.items() if k != "aud"},
        "converso": {k: v for k, v in con.items() if k != "aud"},
        "chebotarev": {k: v for k, v in che.items() if k != "aud"},
        "cascada_ele": {k: v for k, v in cas.items() if k != "aud"},
        "hipotesis": [
            "la ley l+1 (P(v_l z = 0) = 1/(l+1), cola l^-(j-1)), "
            "condicional a l | n, es MEDIDA para l <= 31 y p <= 1000000; "
            "no esta demostrada",
            "la forma afilada P(v_l z >= 2) = P(v_l z = 0) = 1/(l+1) es "
            "consecuencia de la cola geometrica y se comprueba con el conteo "
            "exacto N - c0 - c1, que no trunca; es prediccion para H81",
            "la ley incondicional P(l | z) = l/(l^2-1) es el producto de "
            "P(l | n) = 1/(l-1) (que es Dirichlet, no formalizado) por la "
            "ley l+1; MEDIDA aqui, no teorema",
            "el modelo del elemento aleatorio del l-Sylow predice "
            "(l-1)/l y queda REFUTADO por la medicion (la diferencia es "
            "exactamente 1/(l(l+1)))",
            "la equidistribucion de las 16 clases (mod 8, mod 5) es "
            "Chebotarev en Q(zeta 40), MEDIDA aqui, no teorema del arbol",
            "la necesidad 5 | z -> p = 1 mod 5 es teorema del kernel solo "
            "bajo la forma refinada de Lucas; el refinado no se formaliza",
            "el converso NO se afirma: se refuta con 3267 testigos",
            "la identidad 1/(l+1) + ((l-1)/(l+1)) * l/(l-1) = 1 se comprueba "
            "con Fraction, no con floats",
        ],
        "alcances": [
            "todo medido sobre los %d primos p <= 1000000" % N_PRIMOS,
            "z(p) = rank of apparition de Fibonacci, calculado por "
            "divisores de p-1 y p+1 con Fibonacci modular exacto",
            "las bandas de la ley l+1 se escribieron antes de medir: "
            "max(1/200, P/10) + 30/N",
            "la ley incondicional usa el universo de primos salvo 2, 3 y 5 "
            "(N = %d), para que p - (5/p) sea par y n entero" % 78495,
            "las 16 clases usan banda 1/100 sobre la masa total",
            "no se usan floats ni aleatoriedad: Fraction y aritmetica entera",
        ],
    }


# --- 6. Emision, verificacion, publicacion ----------------------------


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
    nec = ev["necesidad"]
    con = ev["converso"]
    print(f"CARRIL-CINCO-H80: {ev['P_LIMITE']} primos; "
          f"{ev['comprobaciones']} comprobaciones, "
          f"fallos={ev['fallos']['total']}, veredicto={ev['veredicto']}")
    print(f"  necesidad: 5|z en {nec['con_cinco_en_z']} primos, residuos "
          f"{nec['por_residuo']}; excepcion p=5 z=5")
    print(f"  converso: p=1 mod5 = {con['p_1_mod_5']}, con 5|z = "
          f"{con['con_cinco']}, sin 5|z = {con['sin_cinco']} "
          f"({con['veredicto']}); testigos {con['testigos'][:6]}")
    ch = ev["chebotarev"]
    print(f"  chebotarev: {len(ch['clases'])} clases de 1/16 = "
          f"{decimal_racional(Fraction(*ch['prediccion']))}, "
          f"N/16 = {ch['prediccion_conteo']}")
    for t in ev["cascada_ele"]["tabla"]:
        print(f"    l={t['ell']:2d} N={t['N']:6d} P(l|z)="
              f"{decimal_racional(Fraction(*t['P_divisible']))} "
              f"(pred {decimal_racional(Fraction(*t['prediccion_divisible']))})"
              f" v0={t['P_coprima'][0]}/{t['P_coprima'][1]}"
              f" v>=2={t['v_mayor_igual_2']} desvio={t['desvio_simetria']}"
              f" hist={ {k: v for k, v in list(t['hist'].items())[:6]} }")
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
    print(f"CARRIL-CINCO-H80: OK ({actual['comprobaciones']} "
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
        raise SystemExit("PUBLICACION-H80: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    try:
        with open("EVIDENCIA_HELLY_TORSION_H80.json",
                  encoding="utf-8") as fh:
            helly = json.load(fh)
    except OSError:
        helly = None
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H80}
    obj = {
        "esquema": "publicacion-h80-v1",
        "hito": "H80",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "carril_cinco_h80": {
            "veredicto": ev["veredicto"],
            "P_LIMITE": ev["P_LIMITE"],
            "kernel_h80": ev["kernel_h80"],
            "necesidad": ev["necesidad"],
            "converso": ev["converso"],
            "chebotarev": {
                "N": ev["chebotarev"]["N"],
                "clases": len(ev["chebotarev"]["clases"]),
                "prediccion": ev["chebotarev"]["prediccion"],
                "campo": ev["chebotarev"]["campo"],
            },
            "cascada_ele": {
                "ley": ev["cascada_ele"]["ley"],
                "universo": ev["cascada_ele"]["universo"],
                "tabla": [{"ell": t["ell"], "N": t["N"],
                           "P_coprima": t["P_coprima"],
                           "v_mayor_igual_2": t["v_mayor_igual_2"],
                           "desvio_simetria": t["desvio_simetria"],
                           "P_divisible": t["P_divisible"],
                           "prediccion_divisible": t["prediccion_divisible"],
                           "P_z_incondicional": t["P_z_incondicional"],
                           "prediccion_incondicional":
                               t["prediccion_incondicional"],
                           "P_n": t["P_n"],
                           "prediccion_P_n": t["prediccion_P_n"]}
                          for t in ev["cascada_ele"]["tabla"]],
            },
            "comprobaciones": ev["comprobaciones"],
            "fallos": ev["fallos"]["total"],
            "hipotesis": ev["hipotesis"],
            "alcances": ev["alcances"],
        },
        "helly_torsion_h80": helly,
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H80: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H80.json")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h80-v1" or obj.get("hito") != "H80":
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
    bloque = obj.get("carril_cinco_h80", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("necesidad") != ev["necesidad"]
            or bloque.get("converso") != ev["converso"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]
            or bloque.get("fallos") != ev["fallos"]["total"]):
        print("RECHAZADO: el payload del H80a no coincide")
        return 1
    print(f"PUBLICACION-H80: OK ({conteos['modulos']} modulos, "
          f"{len(obj.get('archivos', {}))} archivos)")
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
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
