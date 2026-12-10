#!/usr/bin/env python3
"""Anatomia del grafo de colisiones (H76).

  python3 -B scripts/anatomia_colisiones_h76.py --verificar
  python3 -B scripts/anatomia_colisiones_h76.py --emitir-publicacion
  python3 -B scripts/anatomia_colisiones_h76.py --auditar-publicacion

Por que existe
--------------
H75 probo que el defecto de independencia por pares es `gcd(a,b)` y midio que
el grafo `gcd(m_p, m_q) > 1` sobre los primos `p <= 5000` es una sola
componente.  Aqui se mide *que* conecta cada arista y se cuantifica la
redundancia.

Que se mide
-----------
1. Clasificacion de aristas.  Todo conector `r | m_p` y `r | m_q` es de uno
   de tres tipos, y el kernel lo demuestra para primos: `r = p` (directa
   desde `p`), `r = q` (directa desde `q`) o `r | alpha_p` y `r | alpha_q`
   (cruzada).  Se cuenta cuantas aristas son de cada tipo.
2. Rango ciclomatico `b1 = E - V + 1`.  Es el numero de grados de libertad
   reales del grafo: cuantas aristas sobran sobre un arbol generador.  Se
   mide en siete cortes hasta `p <= 20000`.
3. Torsion de orden dos.  Si `r != p` es un conector de `p`, la ley de
   aparicion `z(p) | p +- 1` (literatura: Williams) implica `r | p - 1` o
   `r | p + 1`, es decir `p^2 = 1 (mod r)`.  El conector es una torsion de
   orden dos.  Se verifica que no haya excepciones.
4. Robustez.  Se borran los nodos pequenos `{2, 3, 5, 7, 11, 13}` y se
   comprueba que el resto sigue conexo: la conexidad no es un efecto de un
   solo vertice.
5. La ventana pequena.  Entre los ocho primeros primos el grafo tiene dos
   componentes (`{5, 11}` y el resto), pero el umbral es diminuto: el ultimo
   primo disconexo es `29` y de `31` a `20000` el grafo es conexo.

Lo que NO se prueba
-------------------
La conexidad para todo primo no se demuestra; se mide en siete cortes.  El
crecimiento `b1 ~ 0.155 V^2` es una razon medida, no un limite.  La ley
`z(p) | p +- 1` es literatura contrastada.  El kernel demuestra el defecto
por pares y la clasificacion condicionada a `Primo`, no la primalidad de los
nodos (la comprueba la criba).
"""

import hashlib
import json
import math
import sys
from fractions import Fraction

ESQUEMA = "anatomia-colisiones-h76-v1"
EVIDENCIA = "EVIDENCIA_ANATOMIA_COLISIONES_H76.json"
PUBLICACION = "PUBLICACION_H76.json"
ARCHIVOS_PUBLICACION_H76 = (
    "FormalizacionMonotile/Topologia/AnatomiaColisionesH76.lean",
    "FormalizacionMonotile/Topologia/DefectoIndependenciaH75.lean",
    "FormalizacionMonotile/Topologia/CriterioRangoResonanciaH74.lean",
    "FormalizacionMonotile/Topologia/ResonanciaCompuestaH73.lean",
    "FormalizacionMonotile/Topologia/RangoAparicionH72.lean",
    "FormalizacionMonotile/Topologia/Antiprisma2AdicoH71.lean",
    "FormalizacionMonotile/Topologia/LeyTresSumandosAntiprismaH66.lean",
    "FormalizacionMonotile.lean",
    "scripts/anatomia_colisiones_h76.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
)

P_MAX = 20000
P_MEDIA = 5000

# cortes: (cota, V, E, componentes, b1)
CORTES = (
    (100, 25, 111, 1, 87),
    (500, 95, 1358, 1, 1264),
    (1000, 168, 4384, 1, 4217),
    (2000, 303, 14444, 1, 14142),
    (5000, 669, 69620, 1, 68952),
    (10000, 1229, 234773, 1, 233545),
    (20000, 2262, 798637, 1, 796376),
)
TIPOS = {"solo_directa": 1014, "solo_cruzada": 68253, "ambas": 353,
         "ninguna": 0}
DIRECTAS = 1367
CRUZADAS = 68606
CONECTORES = 165
CLASES = {2: 224, 3: 248, 5: 143, 7: 97, 11: 62, 13: 49}
UNION_CLIQUES = 77467
GRADO_MIN, GRADO_MAX, HUB, HOJAS, PUENTES = 1, 497, 3361, 42, 49
MUTUA = (2, 3)
TOR_PAIRS, TOR_MENOS, TOR_MAS = 1368, 830, 761
ROBUSTEZ = (
    ([2, 3], 667, 68841, 1, 667),
    ([2, 3, 5], 666, 68699, 1, 666),
    ([2, 3, 5, 7], 665, 68412, 1, 665),
    ([2, 3, 5, 7, 11, 13], 663, 68083, 1, 663),
)
OCHO = (10, 2, 1)


# --- 0. Aritmetica exacta --------------------------------------------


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


def zeta_de(p, spf):
    if p == 2:
        return 3
    if p == 3:
        return 4
    if p == 5:
        return 5
    cand = []
    for n in (p - 1, p + 1):
        for d in divisores(n, spf):
            if fib_mod(d, p) == 0:
                cand.append(d)
    return min(cand)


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


def decimal_racional(num, den, digitos=9):
    if den < 0:
        num, den = -num, -den
    signo = "-" if num < 0 else ""
    num = abs(num)
    escala = 10 ** digitos
    v = (num * escala) // den
    return "%s%d.%0*d" % (signo, v // escala, digitos, v % escala)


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


# --- 1. Grafos --------------------------------------------------------


def aristas_de(ps, m):
    E = []
    for i, p in enumerate(ps):
        for q in ps[i + 1:]:
            if math.gcd(m[p], m[q]) > 1:
                E.append((p, q))
    return E


def componentes_de(ps, E):
    padre = {p: p for p in ps}

    def find(x):
        while padre[x] != x:
            padre[x] = padre[padre[x]]
            x = padre[x]
        return x

    for p, q in E:
        ra, rb = find(p), find(q)
        if ra != rb:
            padre[ra] = rb
    grupos = {}
    for p in ps:
        grupos.setdefault(find(p), []).append(p)
    return list(grupos.values())


def grados_de(ps, E):
    g = {p: 0 for p in ps}
    for p, q in E:
        g[p] += 1
        g[q] += 1
    return g


def preparar(pmax):
    spf = criba(pmax)
    primos = [p for p in range(2, pmax + 1) if spf[p] == p]
    z = {p: zeta_de(p, spf) for p in primos}
    alf = {p: z[p] // math.gcd(z[p], 2) for p in primos}
    m = {p: p * alf[p] // math.gcd(p, alf[p]) for p in primos}
    return spf, primos, z, alf, m


# --- 2. Bloques -------------------------------------------------------


def preliminares(primos, z, alf, m):
    """El periodo es el `lcm` y la ley de aparicion `z | p +- 1`."""
    aud = Auditor()
    excepciones = []
    for p in primos:
        aud.exigir(m[p] == math.lcm(p, alf[p]), "periodo_lcm", p, m[p])
        aud.exigir(m[p] % p == 0, "periodo_multiplo_p", p)
        aud.exigir(m[p] % alf[p] == 0, "periodo_multiplo_alfa", p)
        aud.exigir(alf[p] == z[p] // math.gcd(z[p], 2), "alfa_formula", p)
        if not ((p - 1) % z[p] == 0 or (p + 1) % z[p] == 0):
            excepciones.append(p)
    aud.exigir(excepciones == [5], "ley_aparicion", excepciones)
    return {"aud": aud, "primos": len(primos), "excepciones": excepciones,
            "Z_MAX": z[primos[-1]]}


def cortes(preparado, grafos):
    """Rango ciclomatico `b1 = E - V + 1` en siete cortes."""
    aud = Auditor()
    filas = []
    for cota, V, E, C, b1 in CORTES:
        ps, Er = grafos[cota]
        comps = componentes_de(ps, Er)
        aud.exigir(len(ps) == V, "corte_v", cota, len(ps))
        aud.exigir(len(Er) == E, "corte_e", cota, len(Er))
        aud.exigir(len(comps) == C, "corte_c", cota, len(comps))
        aud.exigir(len(Er) - len(ps) + len(comps) == b1, "corte_b1", cota)
        if V >= 25:
            aud.exigir(8 * b1 >= V * V, "corte_cuadratico", cota)
        filas.append({"cota": cota, "V": V, "E": E, "C": C, "b1": b1,
                      "b1_sobre_v2": decimal_racional(b1, V * V)})
    # b1/V^2 no decreciente (comparacion entera)
    for i in range(len(CORTES) - 1):
        b1a, Va = CORTES[i][4], CORTES[i][1]
        b1b, Vb = CORTES[i + 1][4], CORTES[i + 1][1]
        aud.exigir(b1a * Vb * Vb <= b1b * Va * Va, "corte_monotono",
                   CORTES[i][0], CORTES[i + 1][0])
    return {"aud": aud, "filas": filas}


def tipos_arista(ps, Er, alf, m, primos, facm):
    """Clasificacion directa / cruzada y estructura de cliques."""
    aud = Auditor()
    combos = {"solo_directa": 0, "solo_cruzada": 0, "ambas": 0,
              "ninguna": 0}
    directas = 0
    cruzadas = 0
    mutuas = []
    clase = {}
    for p in ps:
        for r in facm[p]:
            clase.setdefault(r, set()).add(p)
    conectores = {r for r, s in clase.items() if len(s) >= 2}
    for p, q in Er:
        comp = facm[p] & facm[q]
        dp = p in comp
        dq = q in comp
        cru = any(r != p and r != q for r in comp)
        if dp and dq:
            mutuas.append((p, q))
        if dp or dq:
            directas += 1
        if cru:
            cruzadas += 1
        if (dp or dq) and cru:
            combos["ambas"] += 1
        elif dp or dq:
            combos["solo_directa"] += 1
        elif cru:
            combos["solo_cruzada"] += 1
        else:
            combos["ninguna"] += 1
    aud.exigir(combos == TIPOS, "tipos", combos)
    aud.exigir(directas == DIRECTAS, "directas", directas)
    aud.exigir(cruzadas == CRUZADAS, "cruzadas", cruzadas)
    aud.exigir(mutuas == [MUTUA], "mutua_unica", mutuas)
    aud.exigir(len(conectores) == CONECTORES, "conectores", len(conectores))
    aud.exigir(min(conectores) == 2 and max(conectores) == 2467,
               "conectores_rango", min(conectores), max(conectores))
    for r, n in CLASES.items():
        aud.exigir(len(clase[r]) == n, "clase", r, len(clase[r]))
    # toda arista directa p|alfa_q viene de p | alfa_q
    for p, q in Er:
        if p in (facm[p] & facm[q]):
            aud.exigir(alf[q] % p == 0, "directa_alfa", p, q)
    union = sum(math.comb(len(s), 2) for r, s in clase.items()
                if r in conectores)
    aud.exigir(union == UNION_CLIQUES, "union_cliques", union)
    aud.exigir(union >= len(Er), "union_cota", union, len(Er))
    return {
        "aud": aud, "aristas": len(Er), "tipos": combos,
        "directas": directas, "cruzadas": cruzadas, "mutuas": mutuas,
        "conectores": len(conectores),
        "rango_conectores": [min(conectores), max(conectores)],
        "clases": {str(r): len(clase[r]) for r in sorted(CLASES)},
        "union_cliques": union,
    }


def vecindad(ps, Er, facm, m):
    """Vecinos por factor == vecinos por `gcd`; grados y puentes."""
    aud = Auditor()
    clase = {}
    for p in ps:
        for r in facm[p]:
            clase.setdefault(r, set()).add(p)
    exactos = 0
    for p in ps:
        vec = set()
        for r in facm[p]:
            vec |= clase[r]
        vec.discard(p)
        directo = {q for q in ps if q != p and math.gcd(m[p], m[q]) > 1}
        if vec == directo:
            exactos += 1
        else:
            aud.exigir(False, "vecindad", p, len(vec), len(directo))
    aud.exigir(exactos == len(ps), "vecindad_total", exactos)
    grados = grados_de(ps, Er)
    gmin = min(grados.values())
    gmax = max(grados.values())
    hub = max(ps, key=lambda p: grados[p])
    hojas = sum(1 for p in ps if grados[p] == 1)
    aud.exigir(gmin == GRADO_MIN, "grado_min", gmin)
    aud.exigir(gmax == GRADO_MAX, "grado_max", gmax)
    aud.exigir(hub == HUB, "hub", hub)
    aud.exigir(hojas == HOJAS, "hojas", hojas)
    # puentes por DFS
    adj = {p: set() for p in ps}
    for p, q in Er:
        adj[p].add(q)
        adj[q].add(p)
    sys.setrecursionlimit(100000)
    disc = {}
    low = {}
    reloj = [0]
    puentes = []

    def dfs(u, padre):
        reloj[0] += 1
        disc[u] = low[u] = reloj[0]
        for v in adj[u]:
            if v == padre:
                continue
            if v in disc:
                low[u] = min(low[u], disc[v])
            else:
                dfs(v, u)
                low[u] = min(low[u], low[v])
                if low[v] > disc[u]:
                    puentes.append((u, v))

    dfs(ps[0], -1)
    aud.exigir(len(puentes) == PUENTES, "puentes", len(puentes))
    return {"aud": aud, "vecindad_exacta": exactos, "grado_min": gmin,
            "grado_max": gmax, "hub": hub, "hojas": hojas,
            "puentes": len(puentes)}


def torsion(primos, alf, m, facm):
    """Todo conector `r != p` cumple `r | p - 1` o `r | p + 1`."""
    aud = Auditor()
    pares = menos = mas = 0
    violaciones = []
    for p in primos:
        for r in facm[p]:
            if r == p:
                continue
            pares += 1
            hmenos = (p - 1) % r == 0
            hmas = (p + 1) % r == 0
            if hmenos:
                menos += 1
            if hmas:
                mas += 1
            if not (hmenos or hmas):
                violaciones.append((p, r))
    aud.exigir(violaciones == [], "torsion_violaciones", violaciones[:10])
    aud.exigir(menos + mas - pares == 223, "torsion_ambos",
               menos, mas, pares)
    return {"aud": aud, "pares": pares, "menos": menos, "mas": mas,
            "violaciones": len(violaciones), "P": P_MEDIA}


def robustez(ps, m):
    """Borrar los nodos pequenos no desconecta el resto."""
    aud = Auditor()
    filas = []
    for quitar, V, E, C, mayor in ROBUSTEZ:
        rest = [p for p in ps if p not in quitar]
        Er = aristas_de(rest, m)
        comps = componentes_de(rest, Er)
        tam = max(len(c) for c in comps)
        aud.exigir(len(rest) == V, "rob_v", quitar, len(rest))
        aud.exigir(len(Er) == E, "rob_e", quitar, len(Er))
        aud.exigir(len(comps) == C, "rob_c", quitar, len(comps))
        aud.exigir(tam == mayor, "rob_mayor", quitar, tam)
        filas.append({"quitar": quitar, "V": V, "E": E, "C": C,
                      "mayor": mayor})
    return {"aud": aud, "filas": filas}


def umbral_conexidad(primos, m):
    """La conexidad no es asintotica: vale para todo primo `31 <= P <= 20000`.

    Se anade un primo cada vez y se mantiene el numero de componentes.  El
    ultimo primo con el grafo disconexo es `29` (dos componentes, `{5,11}` y
    el resto); a partir de `31` el grafo es conexo y no vuelve a romperse.
    """
    aud = Auditor()
    padre = {}

    def find(x):
        while padre[x] != x:
            padre[x] = padre[padre[x]]
            x = padre[x]
        return x

    comp = 0
    historia = {}
    for p in primos:
        padre[p] = p
        comp += 1
        for q in primos:
            if q >= p:
                break
            if math.gcd(m[p], m[q]) > 1:
                a, b = find(p), find(q)
                if a != b:
                    padre[a] = b
                    comp -= 1
        historia[p] = comp
    rotos = [p for p in primos if p >= 31 and historia[p] != 1]
    conexos = sum(1 for p in primos if historia[p] == 1)
    aud.exigir(historia[29] == 2, "umbral_29", historia[29])
    aud.exigir(historia[31] == 1, "umbral_31", historia[31])
    aud.exigir(rotos == [], "umbral_rotos", rotos[:5])
    aud.exigir(max(p for p in primos if historia[p] > 1) == 29,
               "umbral_ultimo")
    aud.exigir(max(historia.values()) == 2, "umbral_max",
               max(historia.values()))
    aud.exigir(conexos == 2254, "umbral_conexos", conexos)
    return {"aud": aud, "umbral": 31, "ultimo_disconexo": 29,
            "primos_con_un_componente": conexos,
            "primos_totales": len(primos), "max_componentes": 2}


def escalas(primos, m):
    """Densidad desde conectores pequenos; conectividad desde la cola.

    `R*(P)` es el menor conector que hay que permitir para que el grafo sea
    conexo.  Vale `R*/P ~ 1/2` en los seis cortes: el esqueleto que ata el
    grafo son las aristas directas de primo grande, aunque el `96 %` de las
    aristas venga de conectores pequenos.  Ademas se contrasta el modelo de
    grafo de interseccion aleatoria: `E ~ C(V,2)(1 - prod_r (1 - (n_r/V)^2))`
    con error menor que el `3 %` en los seis cortes, calculado con `Fraction`.
    """
    aud = Auditor()
    clase = {}
    for p in primos:
        for r in set(factores(m[p], primos)):
            clase.setdefault(r, set()).add(p)
    filas = []
    for cota in (500, 1000, 2000, 5000, 10000, 20000):
        ps = [p for p in primos if p <= cota]
        S = {p: {r for r in factores(m[p], primos)} for p in ps}
        Er = [(p, q) for i, p in enumerate(ps) for q in ps[i + 1:]
              if S[p] & S[q]]
        V = len(ps)
        nr = {}
        for p in ps:
            for r in S[p]:
                nr[r] = nr.get(r, 0) + 1
        prod = Fraction(1)
        for n in nr.values():
            prod *= 1 - Fraction(n, V) ** 2
        pred = Fraction(V * (V - 1), 2) * (1 - prod)
        padre = {p: p for p in ps}

        def find(x):
            while padre[x] != x:
                padre[x] = padre[padre[x]]
                x = padre[x]
            return x

        comp = V
        R = None
        for r, p, q in sorted((min(S[p] & S[q]), p, q) for p, q in Er):
            a, b = find(p), find(q)
            if a != b:
                padre[a] = b
                comp -= 1
            if comp == 1:
                R = r
                break
        aud.exigir(R is not None, "escala_conexa", cota)
        aud.exigir(abs(pred - len(Er)) * 100 <= 3 * len(Er), "escala_rig",
                   cota, int(pred), len(Er))
        aud.exigir(47 * cota <= 100 * R < 50 * cota, "escala_mitad",
                   cota, R)
        filas.append({"cota": cota, "V": V, "E": len(Er), "R_star": R,
                      "E_modelo": int(pred)})
    chicos = sum(1 for p in primos if p <= 5000
                 and any(r <= 100 for r in set(factores(m[p], primos))))
    aud.exigir(chicos == 574, "escala_chicos", chicos)
    return {"aud": aud, "filas": filas, "con_conector_100": chicos,
            "primos_5000": sum(1 for p in primos if p <= 5000),
            "conectores": len(clase)}


def ventana_ocho(primos, m):
    """Entre los ocho primeros primos el grafo tiene dos componentes."""
    aud = Auditor()
    ocho = primos[:8]
    Er = aristas_de(ocho, m)
    grados = grados_de(ocho, Er)
    comps = componentes_de(ocho, Er)
    aud.exigir(len(Er) == OCHO[0], "ocho_aristas", len(Er))
    aud.exigir(len(comps) == OCHO[1], "ocho_componentes", len(comps))
    aud.exigir(grados[5] == OCHO[2], "ocho_grado_cinco", grados[5])
    aud.exigir(len(ocho) * (len(ocho) - 1) // 2 == 28, "ocho_pares")
    return {"aud": aud, "primos": ocho, "aristas": len(Er),
            "componentes": [sorted(c) for c in comps],
            "grados": {str(p): grados[p] for p in ocho}}


# --- 3. Evidencia -----------------------------------------------------


def auditar():
    spf, primos, z, alf, m = preparar(P_MAX)
    grafos = {}
    for cota, _, _, _, _ in CORTES:
        ps = [p for p in primos if p <= cota]
        grafos[cota] = (ps, aristas_de(ps, m))
    ps5, Er5 = grafos[P_MEDIA]
    facm = {p: set(factores(m[p], primos)) for p in ps5}

    aud = Auditor()
    pre = preliminares(primos, z, alf, m)
    cor = cortes(None, grafos)
    tip = tipos_arista(ps5, Er5, alf, m, ps5, facm)
    vec = vecindad(ps5, Er5, facm, m)
    tor = torsion(ps5, alf, m, facm)
    rob = robustez(ps5, m)
    och = ventana_ocho(primos, m)
    umb = umbral_conexidad(primos, m)
    esc = escalas(primos, m)
    for bloque in (pre, cor, tip, vec, tor, rob, och, umb, esc):
        aud.absorber(bloque["aud"])
    veredicto = "CONFIRMADA" if aud.fallas.total == 0 else "REFUTADA"
    alcances = [
        "clasificacion de aristas: teorema condicional a Primo en el kernel, "
        "medida en p <= 5000",
        "rango ciclomatico: medido en siete cortes hasta p <= 20000",
        "crecimiento b1/V^2: razon medida (0.154 a 0.156), sin limite "
        "demostrado",
        "torsion z(p)|p+-1: ley de aparicion contrastada, 0 excepciones "
        "salvo p = 5",
        "conexidad: medida para todo primo entre 31 y 20000 (una sola "
        "componente); NO demostrada para todo primo",
        "R*/P ~ 1/2: medido en seis cortes, sin demostracion",
        "modelo de interseccion aleatoria: contraste medido con error <= 3%, "
        "no un teorema",
        "primalidad de los nodos: criba del auditor, no kernel",
    ]
    return {
        "esquema": ESQUEMA,
        "P_MAX": P_MAX,
        "P_MEDIA": P_MEDIA,
        "preliminares": {k: v for k, v in pre.items() if k != "aud"},
        "cortes": {k: v for k, v in cor.items() if k != "aud"},
        "tipos": {k: v for k, v in tip.items() if k != "aud"},
        "vecindad": {k: v for k, v in vec.items() if k != "aud"},
        "torsion": {k: v for k, v in tor.items() if k != "aud"},
        "robustez": {k: v for k, v in rob.items() if k != "aud"},
        "ventana_ocho": {k: v for k, v in och.items() if k != "aud"},
        "umbral": {k: v for k, v in umb.items() if k != "aud"},
        "escalas": {k: v for k, v in esc.items() if k != "aud"},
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
    cor = ev["cortes"]["filas"]
    tip = ev["tipos"]
    tor = ev["torsion"]
    rob = ev["robustez"]["filas"]
    print(f"ANATOMIA-COLISIONES-H76: cortes {len(cor)} (ultimo {cor[-1]['cota']}: "
          f"V={cor[-1]['V']} E={cor[-1]['E']} b1={cor[-1]['b1']} "
          f"b1/V^2={cor[-1]['b1_sobre_v2']}), aristas {tip['aristas']} "
          f"(directas {tip['directas']}, cruzadas {tip['cruzadas']}, "
          f"mutuas {tip['mutuas']}), conectores {tip['conectores']}, "
          f"torsion {tor['pares']} pares 0 violaciones, "
          f"robustez ultima {rob[-1]['quitar']}: C={rob[-1]['C']}, "
          f"{ev['comprobaciones']} comprobaciones, veredicto {ev['veredicto']}")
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
        raise SystemExit("PUBLICACION-H76: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H76}
    obj = {
        "esquema": "publicacion-h76-v1",
        "hito": "H76",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "anatomia_colisiones_h76": {
            "veredicto": ev["veredicto"],
            "P_MAX": ev["P_MAX"],
            "preliminares": ev["preliminares"],
            "cortes": ev["cortes"],
            "tipos": ev["tipos"],
            "vecindad": ev["vecindad"],
            "torsion": ev["torsion"],
            "robustez": ev["robustez"],
            "ventana_ocho": ev["ventana_ocho"],
            "umbral": ev["umbral"],
            "escalas": ev["escalas"],
            "comprobaciones": ev["comprobaciones"],
            "fallos": ev["fallos"],
            "leyes": [
                "m_p = lcm(p, alpha_p) divide a p * alpha_p",
                "toda arista es directa (r = p o r = q) o cruzada "
                "(r | alpha_p y r | alpha_q)",
                "la unica arista mutua de las primeras ocho es (2,3)",
                "b1 = E - V + 1: 87, 1264, 4217, 14142, 68952, 233545, "
                "796376 en siete cortes",
                "8 b1 >= V^2 en los siete cortes",
                "todo conector r != p cumple r | p - 1 o r | p + 1",
                "la ventana de ocho primos tiene dos componentes: {5,11} y "
                "el resto",
                "borrar {2,3,5,7,11,13} deja el grafo conexo en 663 nodos",
                "el grafo es conexo para todo primo P entre 31 y 20000; el "
                "ultimo disconexo es 29",
                "R*(P)/P esta entre 0.47 y 0.5: el esqueleto lo dan las "
                "aristas directas de primo grande",
                "E se predice con error <= 3% desde los tamanos de clase "
                "n_r (modelo de interseccion aleatoria)",
            ],
            "alcances": ev["alcances"],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H76: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H76.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h76-v1" or obj.get("hito") != "H76":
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
    bloque = obj.get("anatomia_colisiones_h76", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("cortes") != ev["cortes"]
            or bloque.get("tipos") != ev["tipos"]
            or bloque.get("torsion") != ev["torsion"]
            or bloque.get("vecindad") != ev["vecindad"]
            or bloque.get("robustez") != ev["robustez"]
            or bloque.get("umbral") != ev["umbral"]
            or bloque.get("escalas") != ev["escalas"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]
            or bloque.get("fallos", {}).get("total")
            != ev["fallos"]["total"]):
        print("RECHAZADO: el payload del H76 no coincide")
        return 1
    print(f"PUBLICACION-H76: OK ({conteos['modulos']} modulos, "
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
