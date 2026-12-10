#!/usr/bin/env python3
"""Descenso del grafo de colisiones y nervio de sus clases (H77).

  python3 -B scripts/descenso_nervio_h77.py --verificar
  python3 -B scripts/descenso_nervio_h77.py --emitir-publicacion
  python3 -B scripts/descenso_nervio_h77.py --auditar-publicacion

Por que existe
--------------
H76 midio la conexidad de todos los primos entre 31 y 20000 y dejo dos cosas
abiertas.  La primera, combinatoria, es que las clases de conectores
`C_r = {p : r | m_p}` son cerradas por interseccion: `r | m_p` y `s | m_p`
equivalen a `lcm(r,s) | m_p`.  El kernel la demuestra (`DescensoNervioH77`).

La segunda es la conexidad.  Aqui se aisla el input aritmetico exacto y se
mide de forma no circular:

  para todo primo p != 2, 5,  alpha_p < p.

De ahi el descenso: `minFac(alpha_p)` es un primo menor que `p` que divide al
rango, luego `p` es vecino de ese primo (`arista_de_divisor` del kernel).  La
unica excepcion geometrica es `p = 5` (`alpha_5 = 5`), que no baja pero sube a
`31` (`5 | alpha_31 = 15`) y `31` baja a `3`.

Que se mide
-----------
1. `alpha_p` sin circularidad.  Hasta `P_BRUTO = 20000` se calcula el periodo
   por iteracion directa de Fibonacci modulo `p` (busqueda exhaustiva de todos
   los indices), y se comprueba que coincide con el metodo de divisores de
   `p +- 1`.  Hasta `P_ALFA = 10^6` se usa el metodo de divisores, que se
   verifica con la prueba de minimalidad: `z/q` no es periodo para ningun
   primo `q | z`.
2. El descenso.  Para cada primo `p != 2, 5`, `minFac(alpha_p) < p` y
   `gcd(m_p, m_{minFac(alpha_p)}) > 1`.  Se certifica la cadena
   `5 - 31 - 3 - 2` con `gcd` exactos.
3. La union de cliques.  En `p <= 5000` se comprueba que la union de las
   aristas de clique de conector es exactamente el conjunto de aristas del
   grafo, que `sum_r C(n_r,2)` cuenta las aristas con multiplicidad y que el
   exceso es exactamente la suma de multiplicidades menos uno.  Se comprueba la
   identidad de cierre por `lcm` en cada nodo.
4. La topologia del complejo de conectores.  Cada clase `C_r = {p : r | m_p}` es
   una clique del grafo (`colision_cruzada`), y por `clase_lcm_es_interseccion`
   (kernel) `C_r ∩ C_s = C_lcm(r,s)`.  Rellenando cada clique se obtiene el
   complejo `X = union_r Delta(C_r)`, cuyo `1`-esqueleto es el grafo de
   colisiones: se verifica par a par en `p <= 5000`.  Como `X` se obtiene del
   grafo adjuntando `2`-celdas, `b1(X) <= b1(grafo)`.  El nervio de la cubierta
   `{Delta(C_r)}` tiene intersecciones que son clases, luego simplices, luego el
   lema del nervio (clasico) da `nervio ~ X`; sus simplices son los `sigma` con
   `lcm(sigma) | m_p` para algun `p`, y su homologia se calcula exacta sobre
   GF(2), GF(3) y GF(5) en ocho cortes hasta `2*10^5`.

   Conjetura que se pone a prueba: `H_k = 0` para `k >= 2`, la lectura
   puramente `1`-dimensional de los «grados de libertad» de H76.  Sale
   **refutada**: `b_2 > 0` desde `P = 2000`, y la dimension homologica sube de
   `1` a `4` entre `10^3` y `2*10^5`.  El dato util es el otro: rellenar las
   cliques de conector mata el `99.8 %` de los ciclos del grafo (`115` frente a
   `68 952` en `P = 5000`), o sea que la redundancia cuadratica de H76 es casi
   toda «triangulos que se rellenan», no ciclos independientes.

Lo que NO se prueba
-------------------
`alpha_p < p` no se demuestra en el kernel: es la ley de aparicion de
Fibonacci (`z(p) | p +- 1`), literatura contrastada y medicion.  El kernel
demuestra el mecanismo del descenso condicionado a ese input.  Por encima de
`P_BRUTO` la minimalidad de `z` se comprueba contra los divisores de `p +- 1`
(prueba `z/q`), no contra todos los indices; la busqueda exhaustiva hasta
`20000` confirma que no falta ningun periodo.

El paso «nervio ~ union de cliques» es el lema del nervio (clasico, no
formalizado).  Sus hipotesis se miden: las clases son cliques y la
interseccion de dos es la clase del `lcm` (`clase_lcm_es_interseccion`, kernel).
Del lado del kernel esta la identidad de cierre; del lado de Python, la
identidad de `1`-esqueleto par a par y la cuenta `|C_r ∩ C_s| = |C_lcm|`.
Los numeros de Betti son de GF(2) (coinciden con GF(3) y GF(5) en todos los
cortes medidos); no se calculan sobre los racionales ni se dice nada de
torsion.
"""

import hashlib
import json
import math
import sys
from itertools import combinations

ESQUEMA = "descenso-nervio-h77-v1"
EVIDENCIA = "EVIDENCIA_DESCENSO_NERVIO_H77.json"
PUBLICACION = "PUBLICACION_H77.json"
ARCHIVOS_PUBLICACION_H77 = (
    "FormalizacionMonotile/Topologia/DescensoNervioH77.lean",
    "FormalizacionMonotile/Topologia/AnatomiaColisionesH76.lean",
    "FormalizacionMonotile/Topologia/DefectoIndependenciaH75.lean",
    "FormalizacionMonotile.lean",
    "scripts/descenso_nervio_h77.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
)

P_ALFA = 1000000
P_BRUTO = 20000
P_GRAFO = 5000
P_HOM = (1000, 2000, 5000, 10000, 20000, 50000, 100000, 200000)
P_GRAFO_E = 20000

# Conjetura que se pone a prueba, con su falsador explicito.  H76 no la
# escribio: midio `b1` del grafo, que es 1-dimensional por construccion.  Se
# formula aqui y se mide en la misma corrida, asi que NO es una prediccion
# pre-registrada; se declara como conjetura, no como resultado anticipado.
CONJETURA_HOMOLOGIA = (
    "H_k = 0 para todo k >= 2 en el complejo de conectores: los grados de "
    "libertad son puramente 1-dimensionales"
)
CONJETURA_NOTA = (
    "H76 midio b1 del grafo (1-dimensional por construccion) y no escribio "
    "ninguna conjetura sobre H_k con k >= 2.  Esta se formula en H77 y se mide "
    "en la misma corrida: no es una prediccion pre-registrada.  Falsador: un "
    "solo corte con b2 > 0.")

# Hipotesis nuevas, con su refutador escrito antes de la corrida publicada.
HIPOTESIS_H77 = (
    {
        "nombre": "ciclos_acotados",
        "enunciado": "b1(complejo)/V se queda en [0.15, 0.19] en todos los "
                     "cortes",
        "refutacion": "un corte con b1/V fuera de [0.15, 0.19]",
        "rango": (0.15, 0.19),
    },
    {
        "nombre": "b2_creciente",
        "enunciado": "b2(complejo) crece con P y no vuelve a cero",
        "refutacion": "un corte con b2 menor que en el corte anterior",
    },
    {
        "nombre": "homologia_superior",
        "enunciado": "la dimension homologica del complejo crece con P (1 en "
                     "10^3, 2 desde 2*10^3, 3 en 2*10^4, 4 en 2*10^5)",
        "refutacion": "el maximo k con b_k != 0 deja de crecer entre el "
                      "tercero y el ultimo corte",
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
    """`F_k mod m` por duplicacion, exacto."""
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
    """Periodo `z(p)` buscado entre los divisores de `p - 1` y `p + 1`."""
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


def zeta_bruto(p):
    """Periodo `z(p)` por iteracion directa, sin suponer cota."""
    a, b = 0, 1
    for k in range(1, p + 2):
        a, b = b, (a + b) % p
        if a == 0:
            return k
    return None


def factores(n, primos):
    """Factores primos distintos de `n`."""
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


def decimal_racional(num, den, digitos=9):
    if den < 0:
        num, den = -num, -den
    signo = "-" if num < 0 else ""
    num = abs(num)
    escala = 10 ** digitos
    v = (num * escala) // den
    return "%s%d.%0*d" % (signo, v // escala, digitos, v % escala)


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


# --- 3. Bloques -------------------------------------------------------


def preparar(pmax):
    spf = criba(pmax + 1)
    primos = [p for p in range(2, pmax + 1) if spf[p] == p]
    return spf, primos


def bloque_alfa(primos, spf):
    """`alpha_p` no circular y el input del descenso."""
    aud = Auditor()
    zs = {}
    alf = {}
    violaciones_alfa = []
    max_alfa = (1, 2)
    max_alfa_total = (1, 2)
    for p in primos:
        z = zeta_div(p, spf)
        aud.exigir(z is not None and fib_mod(z, p) == 0, "alfa_periodo", p, z)
        for q in factores(z, primos):
            aud.exigir(fib_mod(z // q, p) != 0, "alfa_minimo", p, q)
        a = z // math.gcd(z, 2)
        zs[p] = z
        alf[p] = a
        aud.exigir(a > 1, "alfa_mayor_uno", p, a)
        if a * max_alfa_total[1] > max_alfa_total[0] * p:
            max_alfa_total = (a, p)
        if p not in (2, 5):
            if not a < p:
                violaciones_alfa.append([p, a])
            aud.exigir(a < p, "alfa_menor_p", p, a)
            if a * max_alfa[1] > max_alfa[0] * p:
                max_alfa = (a, p)
    return {
        "aud": aud,
        "zs": zs,
        "alf": alf,
        "violaciones_alfa": violaciones_alfa,
        "max_alfa": {"p": max_alfa[1], "alfa": max_alfa[0],
                     "alfa_sobre_p": decimal_racional(max_alfa[0], max_alfa[1])},
        "max_alfa_total": {"p": max_alfa_total[1], "alfa": max_alfa_total[0],
                           "alfa_sobre_p": decimal_racional(
                               max_alfa_total[0], max_alfa_total[1])},
    }


def bloque_bruto(primos, zs):
    """Contraste no circular del periodo por iteracion directa."""
    aud = Auditor()
    difs = []
    for p in primos:
        if p > P_BRUTO:
            break
        zb = zeta_bruto(p)
        if zb != zs[p]:
            difs.append([p, zs[p], zb])
        aud.exigir(zb == zs[p], "bruto_coincide", p, zs[p], zb)
    return {"aud": aud, "P_BRUTO": P_BRUTO, "difs": difs,
            "primos_brutos": sum(1 for p in primos if p <= P_BRUTO)}


def aristas_de(ps, m):
    E = []
    for i, p in enumerate(ps):
        for q in ps[i + 1:]:
            if math.gcd(m[p], m[q]) > 1:
                E.append((p, q))
    return E


def bloque_nervio(ps, m, primos):
    """Union de cliques, multiplicidad y cierre por `lcm`."""
    aud = Auditor()
    E = aristas_de(ps, m)
    Eset = set(E)
    conns = {p: set(factores(m[p], primos)) for p in ps}

    incidencias = 0
    for (p, q) in E:
        comunes = conns[p] & conns[q]
        aud.exigir(len(comunes) >= 1, "nervio_arista_sin_conector", p, q)
        incidencias += len(comunes)

    clases = {}
    for p in ps:
        for r in conns[p]:
            clases[r] = clases.get(r, 0) + 1

    suma_cliques = sum(n * (n - 1) // 2 for n in clases.values())

    union = set()
    for r in clases:
        miembros = [p for p in ps if r in conns[p]]
        for i in range(len(miembros)):
            for j in range(i + 1, len(miembros)):
                union.add((miembros[i], miembros[j]))
    aud.exigir(union == Eset, "nervio_union_igual_grafo",
               len(union), len(Eset))
    aud.exigir(suma_cliques == incidencias, "nervio_multiplicidad",
               suma_cliques, incidencias)

    # Cierre por `lcm`: en cada nodo, `(r|m y s|m) <-> lcm(r,s)|m`.
    pares_lcm = 0
    for p in ps:
        rs = sorted(conns[p])
        for i in range(len(rs)):
            for j in range(i + 1, len(rs)):
                r, s = rs[i], rs[j]
                izq = (m[p] % r == 0) and (m[p] % s == 0)
                der = m[p] % math.lcm(r, s) == 0
                aud.exigir(izq == der, "nervio_lcm", p, r, s)
                pares_lcm += 1

    return {
        "aud": aud,
        "V": len(ps),
        "E": len(E),
        "conectores": len(clases),
        "conector_max": max(clases.values()) if clases else 0,
        "suma_cliques": suma_cliques,
        "incidencias": incidencias,
        "exceso": suma_cliques - len(E),
        "pares_lcm": pares_lcm,
        "n_2": clases.get(2, 0),
        "n_3": clases.get(3, 0),
        "n_5": clases.get(5, 0),
    }


def complejo_conectores(ps, m, primos):
    """Nervio del recubrimiento por cliques de conector.

    Las clases son `C_r = {p : r | m_p}`.  Un conjunto de conectores `sigma`
    tiene interseccion no vacia syss `lcm(sigma)` divide a algun `m_p`, y por
    `clase_lcm_es_interseccion` esa interseccion es la clase `C_{lcm sigma}`.
    Por tanto el nervio es el complejo cuyos simplices son los `sigma` con
    `sigma` contenido en algun `D_p = {r primo : r | m_p}`; sus caras
    maximales estan entre los `D_p`, y es el complejo de cliques de la
    hipergrafa `{D_p}`.  Este es el nervio de `{Delta(C_r)}`, no el complejo
    de bandera del grafo de conectores.
    """
    D = {p: factores(m[p], primos) for p in ps}
    maxk = max(len(d) for d in D.values())
    S = [set() for _ in range(maxk)]
    for p in ps:
        vs = sorted(D[p])
        for k in range(1, maxk + 1):
            for c in combinations(vs, k):
                S[k - 1].add(c)
    return D, [sorted(s) for s in S]


def rango_gf2(cols):
    """Rango de una matriz GF(2) dada por columnas como enteros (bits)."""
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


def rango_gfp(cols, p):
    """Rango sobre GF(p), `p` primo impar, con eliminacion dispersa."""
    base = {}
    for col in cols:
        v = dict(col)
        while v:
            piv = max(v)
            f = v[piv]
            if piv in base:
                for k, c in base[piv].items():
                    nv = (v.get(k, 0) - f * c) % p
                    if nv:
                        v[k] = nv
                    elif k in v:
                        del v[k]
            else:
                inv = pow(f, p - 2, p)
                base[piv] = {k: (c * inv) % p for k, c in v.items()}
                break
    return len(base)


def betti(S, campo):
    """Numeros de Betti de un complejo simplicial sobre GF(campo).

    Devuelve `(dims, ranks, b)`: celdas por dimension, rangos de las
    diferenciales y numeros de Betti.
    """
    dims = [len(s) for s in S]
    ranks = []
    for d in range(1, len(S)):
        idx = {s: i for i, s in enumerate(S[d - 1])}
        cols = []
        for s in S[d]:
            if campo == 2:
                x = 0
                for f in combinations(s, d):
                    x |= 1 << idx[f]
                cols.append(x)
            else:
                v = {}
                for i in range(d + 1):
                    f = s[:i] + s[i + 1:]
                    signo = 1 if i % 2 == 0 else -1
                    v[idx[f]] = (v.get(idx[f], 0) + signo) % campo
                cols.append({k: c for k, c in v.items() if c})
        ranks.append(rango_gf2(cols) if campo == 2 else rango_gfp(cols, campo))
    b = []
    for d in range(len(S)):
        alto = ranks[d] if d < len(ranks) else 0
        bajo = ranks[d - 1] if d >= 1 else 0
        b.append(dims[d] - alto - bajo)
    return dims, ranks, b


def _euler(sucesion):
    return sum((-1) ** i * v for i, v in enumerate(sucesion))


def bloque_homologia(primos, m):
    """Topologia del complejo de conectores y falsadores.

    Objeto medido: `X = union_r Delta(C_r)`, lo que se obtiene del grafo de
    colisiones rellenando cada clique de conector `C_r = {p : r | m_p}`.  Su
    `1`-esqueleto es el grafo (se verifica par a par), asi que `X` contiene al
    grafo y `b1(X) <= b1(grafo)`.  El lema del nervio identifica la homologia
    del nervio de la cubierta `{Delta(C_r)}` con la de `X`, porque toda
    interseccion de clases es otra clase, luego un simplex.
    """
    aud = Auditor()
    cortes = []
    for P in P_HOM:
        ps = [p for p in primos if p <= P]
        D, S = complejo_conectores(ps, m, primos)
        dims = [len(s) for s in S]
        Ds = {p: set(D[p]) for p in ps}

        # (a) Todo primo es vertice de su propia clase: `p | m_p`.
        for p in ps:
            aud.exigir(p in Ds[p], "homologia_vertice", P, p)

        # (b) 1-esqueleto: `{p,q}` es arista del grafo syss `D_p` y `D_q` se
        #     cortan.  Es la identidad que hace de `X` un complejo con el
        #     grafo como 1-esqueleto, y por tanto `b1(X) <= b1(grafo)`.
        if P <= P_GRAFO:
            for i, p in enumerate(ps):
                for q in ps[i + 1:]:
                    aud.exigir(bool(Ds[p] & Ds[q])
                               == (math.gcd(m[p], m[q]) > 1),
                               "homologia_1esqueleto", P, p, q)

        # (c) Identidad de clases en una ventana de conectores: la cuenta de
        #     `C_r ∩ C_s` es la de `C_lcm(r,s)`, y el par `{r,s}` es simplex
        #     del nervio syss esa interseccion no es vacia.
        if P <= P_GRAFO_E:
            conn = sorted({r for p in ps for r in Ds[p]})
            ventana = [r for r in conn if r <= 100]
            pares = set(S[1]) if len(S) > 1 else set()
            for r, s in combinations(ventana, 2):
                n_rs = sum(1 for p in ps if m[p] % r == 0 and m[p] % s == 0)
                n_lcm = sum(1 for p in ps if m[p] % math.lcm(r, s) == 0)
                aud.exigir(n_rs == n_lcm, "homologia_lcm_cuenta", P,
                           [r, s], n_rs, n_lcm)
                aud.exigir(((r, s) in pares) == (n_rs > 0),
                           "homologia_simplex_clase", P, [r, s], n_rs)

        filas = {}
        for campo in (2, 3, 5):
            ds, ranks, b = betti(S, campo)
            aud.exigir(_euler(ds) == _euler(b), "homologia_euler", P, campo)
            aud.exigir(b[0] == 1, "homologia_conexo", P, campo)
            for k, v in enumerate(b):
                aud.exigir(v >= 0, "homologia_betti_negativo", P, campo, k)
            filas[str(campo)] = {"rangos": ranks, "betti": b}

        base = filas["2"]["betti"]
        for campo in ("3", "5"):
            aud.exigir(filas[campo]["betti"] == base, "homologia_campo",
                       P, campo)
        aud.exigir(all(filas[c]["rangos"] == filas["2"]["rangos"]
                       for c in ("3", "5")), "homologia_rangos_campo", P)

        V = len(ps)
        fila = {
            "P": P,
            "V": V,
            "simplices": dims,
            "betti": base,
            "campos": [2, 3, 5],
            "b1_sobre_v": decimal_racional(base[1], V),
            "b2_sobre_v": decimal_racional(base[2], V) if len(base) > 2 else "0",
            "dimension_homologica": max(
                [k for k, v in enumerate(base) if v > 0] or [0]),
        }
        if P <= P_GRAFO_E:
            E = 0
            for i, p in enumerate(ps):
                for q in ps[i + 1:]:
                    if math.gcd(m[p], m[q]) > 1:
                        E += 1
            b1_grafo = E - V + 1
            aud.exigir(b1_grafo >= base[1], "homologia_ciclos_colapsados",
                       P, b1_grafo, base[1])
            fila["E"] = E
            fila["b1_grafo"] = b1_grafo
            fila["b1_complejo_sobre_grafo"] = decimal_racional(base[1],
                                                               b1_grafo)
            fila["colapso_de_ciclos"] = decimal_racional(b1_grafo - base[1],
                                                         b1_grafo)
        cortes.append(fila)

    # Evaluacion de la conjetura y de las hipotesis.
    con_b2 = [c["P"] for c in cortes if len(c["betti"]) > 2 and c["betti"][2]]
    estado = "REFUTADA" if con_b2 else "CONFIRMADA"
    b2 = [c["betti"][2] if len(c["betti"]) > 2 else 0 for c in cortes]
    # 0.15 <= b1/V <= 0.19, en enteros exactos.
    rango_ok = all(15 * c["V"] <= 100 * c["betti"][1] <= 19 * c["V"]
                   for c in cortes)
    aud.exigir(rango_ok, "hipotesis_ciclos_acotados",
               [c["b1_sobre_v"] for c in cortes])
    creciente = all(b2[i] <= b2[i + 1] for i in range(len(b2) - 1))
    aud.exigir(creciente, "hipotesis_b2_creciente", b2)
    dh = [c["dimension_homologica"] for c in cortes]
    aud.exigir(dh[-1] > dh[min(2, len(dh) - 1)], "hipotesis_homologia_superior",
               dh)
    aud.exigir(dh[-1] >= 4, "hipotesis_dimension_minima", dh)

    return {
        "aud": aud,
        "definicion": (
            "complejo de conectores X = union_r Delta(C_r) con "
            "C_r = {p : r | m_p}, homotopicamente equivalente al nervio de la "
            "cubierta; su 1-esqueleto es el grafo de colisiones y sus "
            "simplices maximales son D_p = {r primo : r | m_p}"),
        "conjetura": CONJETURA_HOMOLOGIA,
        "conjetura_nota": CONJETURA_NOTA,
        "estado_conjetura": estado,
        "cortes_con_b2": con_b2,
        "cortes": cortes,
        "hipotesis": [dict(h) for h in HIPOTESIS_H77],
    }


def bloque_descenso(alf, m, primos):
    """El paso del descenso y la cadena de la excepcion `5`."""
    aud = Auditor()
    pasos = 0
    for p in primos:
        if p in (2, 5):
            continue
        fp = min(factores(alf[p], primos))
        aud.exigir(fp < p, "descenso_baja", p, fp)
        aud.exigir(math.gcd(m[p], m[fp]) > 1, "descenso_arista", p, fp)
        pasos += 1

    aud.exigir(m[2] == 6 and m[3] == 6 and m[5] == 5, "base_periodos")
    aud.exigir(alf[11] % 5 == 0, "alfa11_cinco", alf[11])
    aud.exigir(alf[31] % 5 == 0 and alf[31] % 3 == 0, "alfa31_tres_y_cinco",
               alf[31])
    aud.exigir(math.gcd(m[5], m[31]) > 1, "cadena_5_31")
    aud.exigir(math.gcd(m[31], m[3]) > 1, "cadena_31_3")
    aud.exigir(math.gcd(m[3], m[2]) > 1, "cadena_3_2")
    aud.exigir(math.gcd(m[11], m[5]) > 1, "cadena_11_5")
    return {
        "aud": aud,
        "pasos": pasos,
        "m": {"2": m[2], "3": m[3], "5": m[5], "11": m[11], "31": m[31]},
        "alfa": {"11": alf[11], "31": alf[31]},
        "cadena": [5, 31, 3, 2],
    }


def auditar():
    spf, primos = preparar(P_ALFA)
    al = bloque_alfa(primos, spf)
    alf = al["alf"]
    m = {p: p * alf[p] // math.gcd(p, alf[p]) for p in primos}
    br = bloque_bruto(primos, al["zs"])
    ps = [p for p in primos if p <= P_GRAFO]
    ne = bloque_nervio(ps, m, primos)
    ho = bloque_homologia(primos, m)
    de = bloque_descenso(alf, m, primos)

    aud = Auditor()
    for bloque in (al["aud"], br["aud"], ne["aud"], ho["aud"], de["aud"]):
        aud.absorber(bloque)
    veredicto = "CONFIRMADA" if aud.fallas.total == 0 else "REFUTADA"

    alcances = [
        "alpha_p < p para todo primo p != 2, 5: medido hasta 10^6 con "
        "prueba de minimalidad z/q; NO demostrado en el kernel",
        "busqueda exhaustiva del periodo (sin suponer cota) hasta 20000: "
        "coincide con el metodo de divisores, 0 discrepancias",
        "descenso: minFac(alpha_p) < p y arista exacta para todo primo "
        "3 <= p <= 10^6, p != 5",
        "excepcion 5: no baja (alpha_5 = 5), sube a 31 (5 | alpha_31 = 15) "
        "y 31 baja a 3; la cadena 5-31-3-2 es teorema por decide",
        "complejo de conectores X = union_r Delta(C_r) con "
        "C_r = {p : r | m_p}; el complejo de conectores y el grafo de "
        "colisiones comparten 1-esqueleto, y el nervio de la cubierta "
        "{Delta(C_r)} es homotopicamente equivalente a X (lema del nervio).",
        "el complejo es la union de las cliques de conector rellenadas, no "
        "el complejo de bandera del grafo de conectores (vertices = "
        "conectores r, arista r ~ s syss gcd(m_r, m_s) > 1): esa "
        "equivalencia es falsa y no se usa",
        "el complejo de bandera del grafo de colisiones (vertices = primos) "
        "es un supercomplejo de X: contiene los mismos vertices y aristas y "
        "rellena todo triangulo del grafo, tenga o no un conector comun; "
        "luego b1(bandera) <= b1(X)",
        "b1 y b2 son los del nervio, que por el lema del nervio son los de "
        "X; como X se obtiene del grafo adjuntando 2-celdas, "
        "b1(bandera) <= b1(X) <= b1(grafo)",
        "la conjetura H_k = 0 para k >= 2 se formula y se mide en esta "
        "corrida (no es una prediccion pre-registrada de H76): sale "
        "refutada desde P = 2000",
        "el dato geometrico es el colapso de ciclos: rellenar las cliques "
        "de conector deja b1 = 115 frente a 68952 del grafo en P = 5000 "
        "(99.83% de los ciclos son triangulos que se rellenan)",
        "la dimension homologica del complejo crece de 1 en P = 1000 a 4 en "
        "P = 200000, asi que la lectura puramente 1-dimensional es "
        "insuficiente",
        "los numeros de Betti de GF(2), GF(3) y GF(5) coinciden en los ocho "
        "cortes; no se prueba nada sobre torsion",
        "el lema del nervio es clasico y NO esta formalizado; del kernel "
        "solo se usa el cierre por lcm de las clases",
    ]
    return {
        "esquema": ESQUEMA,
        "P_ALFA": P_ALFA,
        "P_BRUTO": P_BRUTO,
        "P_GRAFO": P_GRAFO,
        "P_HOM": list(P_HOM),
        "alfa": {
            "primos": len(primos),
            "violaciones_alfa": al["violaciones_alfa"],
            "max_alfa": al["max_alfa"],
            "max_alfa_total": al["max_alfa_total"],
            "excepciones": [2, 5],
        },
        "bruto": {k: v for k, v in br.items() if k != "aud"},
        "nervio": {k: v for k, v in ne.items() if k != "aud"},
        "homologia": {k: v for k, v in ho.items() if k != "aud"},
        "descenso": {k: v for k, v in de.items() if k != "aud"},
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
    al = ev["alfa"]
    ne = ev["nervio"]
    de = ev["descenso"]
    ho = ev["homologia"]
    print(f"DESCENSO-NERVIO-H77: alfa hasta {ev['P_ALFA']} "
          f"({al['primos']} primos, max alfa/p={al['max_alfa']['alfa_sobre_p']} "
          f"en p={al['max_alfa']['p']}, violaciones={len(al['violaciones_alfa'])}); "
          f"nervio p<={ev['P_GRAFO']}: V={ne['V']} E={ne['E']} "
          f"conectores={ne['conectores']} suma_cliques={ne['suma_cliques']} "
          f"exceso={ne['exceso']}; descenso {de['pasos']} pasos; "
          f"{ev['comprobaciones']} comprobaciones, veredicto {ev['veredicto']}")
    print(f"  homologia: conjetura H_k = 0 (k >= 2) {ho['estado_conjetura']} "
          f"(b2 != 0 en {len(ho['cortes_con_b2'])} cortes)")
    for c in ho["cortes"]:
        grafo = (f" b1_grafo={c['b1_grafo']}"
                 f" ratio={c['b1_complejo_sobre_grafo']}"
                 if "b1_grafo" in c else "")
        print(f"    P={c['P']:>7} V={c['V']:>6} dims={c['simplices']} "
              f"b={c['betti']} b1/V={c['b1_sobre_v']}{grafo}")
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
        raise SystemExit("PUBLICACION-H77: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H77}
    obj = {
        "esquema": "publicacion-h77-v1",
        "hito": "H77",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "descenso_nervio_h77": {
            "veredicto": ev["veredicto"],
            "P_ALFA": ev["P_ALFA"],
            "alfa": ev["alfa"],
            "bruto": ev["bruto"],
            "nervio": ev["nervio"],
            "homologia": ev["homologia"],
            "descenso": ev["descenso"],
            "comprobaciones": ev["comprobaciones"],
            "fallos": ev["fallos"],
            "leyes": [
                "las clases de conectores son cerradas por lcm: "
                "r | m_p y s | m_p <-> lcm(r,s) | m_p (kernel)",
                "todo r > 1 que divide al rango es vecino del nodo "
                "(kernel: arista_de_divisor)",
                "una funcion que baja estrictamente fuera de la base y de "
                "las excepciones conecta todo con la base (kernel)",
                "alpha_p < p para todo primo p != 2, 5; max alfa/p = "
                + ev["alfa"]["max_alfa"]["alfa_sobre_p"] + " en p = "
                + str(ev["alfa"]["max_alfa"]["p"]),
                "minFac(alpha_p) < p y la arista m_p - m_minFac existe "
                "para todo primo p <= 10^6, p != 2, 5",
                "5 no baja: alpha_5 = 5; sube a 31 (5 | alpha_31 = 15) y "
                "31 baja a 3; la cadena 5-31-3-2 es teorema",
                "la union de las cliques de conector rellenadas es el "
                "complejo X, cuyo 1-esqueleto es el grafo de colisiones y "
                "sum_r C(n_r,2) cuenta las aristas con multiplicidad",
                "el complejo X y su nervio son homotopicamente "
                "equivalentes (lema del nervio, clasico); NO es el "
                "complejo de bandera del grafo de conectores",
                "b1 del complejo de conectores = "
                + str(ev["homologia"]["cortes"][2]["betti"][1])
                + " en P = " + str(ev["homologia"]["cortes"][2]["P"])
                + " frente a b1 = "
                + str(ev["homologia"]["cortes"][2]["b1_grafo"])
                + " del grafo de colisiones (b1(X) <= b1(grafo))",
                "la conjetura H_k = 0 para k >= 2 (formulada y medida en "
                "H77) queda "
                + ev["homologia"]["estado_conjetura"].lower()
                + ": b2 = " + str(ev["homologia"]["cortes"][2]["betti"][2])
                + " en P = " + str(ev["homologia"]["cortes"][2]["P"]),
                "b0 = 1 en los ocho cortes hasta 2*10^5: el complejo es "
                "conexo, y como comparte 1-esqueleto con el grafo, el "
                "grafo es conexo hasta 2*10^5",
            ],
            "alcances": ev["alcances"],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H77: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H77.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h77-v1" or obj.get("hito") != "H77":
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
    bloque = obj.get("descenso_nervio_h77", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("alfa") != ev["alfa"]
            or bloque.get("nervio") != ev["nervio"]
            or bloque.get("homologia") != ev["homologia"]
            or bloque.get("descenso") != ev["descenso"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]
            or bloque.get("fallos", {}).get("total")
            != ev["fallos"]["total"]):
        print("RECHAZADO: el payload del H77 no coincide")
        return 1
    print(f"PUBLICACION-H77: OK ({conteos['modulos']} modulos, "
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
