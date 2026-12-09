#!/usr/bin/env python3
"""Auditor del criterio de rango y la geometria de los indices resonantes (H74).

  python3 -B scripts/criterio_rango_resonancia_h74.py --verificar
  python3 -B scripts/criterio_rango_resonancia_h74.py --emitir-publicacion
  python3 -B scripts/criterio_rango_resonancia_h74.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `hashlib`, `json`, `math`
(`gcd`) y `sys`.  Toda la aritmetica es entera; las constantes racionales se
comparan con desigualdades enteras y se imprimen por division entera.

H72 midio el rango de aparicion proyectivo `alpha_p` como una cantidad
empirica; H73 uso la ley compuesta `gcd(F_(2n), n) > 1` syss existe `q | n`
con `alpha_q | n`.  H74 cierra el paso que faltaba: el criterio

    p | F_(2n)  <=>  alpha_p | n

es un teorema (`proyectivo_dvd` + `esProyectivo_multiplo`), no una medicion.
El auditor lo contrasta con la aritmetica modular directa.

## 1. El criterio de rango

Para cada primo `p < P_MAX` se recorre un periodo completo de `F` modulo `p`
y se comprueba que `F_(2n) = 0 (mod p)` exactamente en los multiplos de
`alpha_p`.  Esto es la version finita del teorema del kernel, sin usar el
kernel.

## 2. El censo compuesto

`n` resuena syss `1 < gcd(F_(2n), n)`.  Para `n <= N_CENSO` el auditor
compara tres cantidades: el `gcd` exacto con enteros grandes, la prediccion
`existe p | n con alpha_p | n`, y el marcado por los modulos
`m_p = lcm(p, alpha_p)`.  Los tres deben coincidir.

## 3. La densidad: Sanna--Tron

El conjunto resonante es `M({m_p})`, el conjunto de multiplos de los `m_p`.
Sanna--Tron (`arXiv:1705.01805`, Thm 1.4) dan la densidad del complemento
para una sucesion de Lucas; aplicado a `F_(2n)` (cuyo rango de aparicion es
`alpha_d`) dice

    d({n : gcd(F_(2n), n) = 1}) = sum_{d>=1} mu(d) / lcm(d, alpha_d).

El auditor calcula la suma parcial exacta hasta `D_TRON = 5000` como un
racional `num/L` (denominador de 2147 digitos) y la contrasta con el censo
exacto en `10^6`, `372588/10^6`.  La diferencia certificada es menor que
`1/10^4`.  El valor de la cola es una medida, no un teorema del kernel.

## 4. La independencia, refutada

El producto ingenuo `prod_p (1 - 1/m_p)` trataria los sucesos `m_p | n`
como independientes.  El auditor calcula el producto exacto hasta `p <= 5000`
y muestra que `1 - prod` difiere de la densidad medida en mas de `1/10`
(el producto predice ~0.502, la realidad es ~0.3726).  La razon estructural
es que los `m_p` no son coprimos: `m_2 = m_3 = 6`.

## 5. La refutacion sin `p | n`

`existe p con alpha_p | n` NO implica resonar: en `n = 2` se tiene
`alpha_3 = 2 | 2` pero `gcd(F_4, 2) = gcd(3, 2) = 1` (y en `n = 3`,
`alpha_2 = 3 | 3` pero `gcd(F_6, 3) = 1`).  El auditor cuenta estos
contraejemplos para `n <= N_CENSO`; es la razon de que el criterio compuesto
exija `p | n` ademas de `alpha_p | n`, es decir, que el conjunto resonante
sea `M({m_p})` y no `M({alpha_p})`.
"""

import hashlib
import json
import math
import sys

ESQUEMA = "criterio-rango-resonancia-h74-v1"
EVIDENCIA = "EVIDENCIA_CRITERIO_RANGO_H74.json"
PUBLICACION = "PUBLICACION_H74.json"
ARCHIVOS_PUBLICACION_H74 = (
    "FormalizacionMonotile/Topologia/CriterioRangoResonanciaH74.lean",
    "FormalizacionMonotile/Topologia/ResonanciaCompuestaH73.lean",
    "FormalizacionMonotile/Topologia/RangoAparicionH72.lean",
    "FormalizacionMonotile/Topologia/Antiprisma2AdicoH71.lean",
    "FormalizacionMonotile/Topologia/LeyTresSumandosAntiprismaH66.lean",
    "FormalizacionMonotile.lean",
    "scripts/criterio_rango_resonancia_h74.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
)

MAX = 1000000          # techo del censo denso
N_CENSO = 20000        # contraste directo gcd vs prediccion
P_MAX = 2000           # criterio de rango exhaustivo por periodo
D_TRON = 5000          # truncacion de la serie de Sanna--Tron
MEDIDA_NUM = 372588    # censo exacto en MAX
MEDIDA_DEN = 1000000
CENSO = {100: 36, 1000: 369, 2000: 743, 5000: 1863, 20000: 7451,
         100000: 37260, 200000: 74516, 500000: 186282, 1000000: 372588}
M_P = {2: 6, 3: 6, 5: 5, 7: 28, 11: 55, 13: 91, 17: 153, 19: 171}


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


def factores(n, spf):
    res = []
    while n > 1:
        p = spf[n]
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        res.append((p, e))
    return res


def divisores(n, spf):
    ds = [1]
    for p, e in factores(n, spf):
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds


def fib_mod(k, m):
    """Fibonacci por duplicacion, iterativo; solo enteros."""
    a, b = 0, 1
    for bit in bin(k)[2:]:
        c = a * ((2 * b - a) % m) % m
        d = (a * a + b * b) % m
        if bit == "1":
            a, b = d, (c + d) % m
        else:
            a, b = c, d
    return a


def zeta(p, spf):
    """Rango de aparicion `z(p)`: minimo `k` con `p | F_k`."""
    if p == 2:
        return 3
    if p == 3:
        return 4
    if p == 5:
        return 5
    candidatos = []
    for n in (p - 1, p + 1):
        for d in divisores(n, spf):
            if fib_mod(d, p) == 0:
                candidatos.append(d)
    return min(candidatos)


def alpha_de(p, spf):
    z = zeta(p, spf)
    return z // math.gcd(z, 2)


def m_de(p, spf):
    a = alpha_de(p, spf)
    return p * a // math.gcd(p, a)


def decimal_racional(num, den, digitos=6):
    """Parte entera y `digitos` decimales de `num/den`, por division entera."""
    escala = 10 ** digitos
    v = (num * escala) // den
    return "%d.%0*d" % (v // escala, digitos, v % escala)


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


# --- 1. El criterio de rango -----------------------------------------


def criterio_rango(primos, spf, alfa):
    """Un periodo completo por primo: los ceros de `F_(2n)` son los
    multiplos de `alpha_p`."""
    aud = Auditor()
    comprobado = 0
    for p in primos:
        if p >= P_MAX:
            break
        a = alfa[p]
        # periodo de la sucesion par: pi(p) = 2 z(p) salvo p = 2
        per = 2 * zeta(p, spf) if p != 2 else 6
        for n in range(1, per + 1):
            cero = fib_mod(2 * n, p) == 0
            pred = n % a == 0
            aud.exigir(cero == pred, "criterio", p, n, cero, pred)
            comprobado += 1
    return {"aud": aud, "primos": len([p for p in primos if p < P_MAX]),
            "pasos": comprobado, "P_MAX": P_MAX}


# --- 2. El censo compuesto -------------------------------------------


def fib_par_hasta(n_max):
    """`F_(2n)` exacto para `n = 0..n_max`, por pasos de dos."""
    f0, f1 = 0, 1  # F_0, F_1
    res = [0] * (n_max + 1)
    for n in range(1, n_max + 1):
        f0, f1 = f0 + f1, f0 + 2 * f1  # F_(2n-2), F_(2n-1) -> F_(2n), F_(2n+1)
        res[n] = f0
    return res


def censo_compuesto(primos, spf, alfa):
    """Contraste directo: gcd exacto, prediccion por primos, marcado."""
    aud = Auditor()
    fibs = fib_par_hasta(N_CENSO)
    alfa = {p: alfa[p] for p in primos if p <= N_CENSO}
    m_p = {p: p * alfa[p] // math.gcd(p, alfa[p]) for p in alfa}
    marca = bytearray(N_CENSO + 1)
    for p, m in m_p.items():
        if m <= N_CENSO:
            marca[m::m] = bytearray([1]) * len(range(m, N_CENSO + 1, m))
    resonantes = 0
    fallos_directo = 0
    fallos_marca = 0
    for n in range(1, N_CENSO + 1):
        directo = 1 < math.gcd(fibs[n], n)
        pred = any(n % alfa[p] == 0 for p in alfa if n % p == 0)
        marcado = bool(marca[n])
        if directo != pred:
            fallos_directo += 1
            aud.exigir(False, "directo_vs_prediccion", n, directo, pred)
        if directo != marcado:
            fallos_marca += 1
            aud.exigir(False, "directo_vs_marca", n, directo, marcado)
        resonantes += 1 if directo else 0
    aud.exigir(fallos_directo == 0, "censo_directo", fallos_directo)
    aud.exigir(fallos_marca == 0, "censo_marca", fallos_marca)
    aud.exigir(resonantes == CENSO[N_CENSO], "censo_conteo", resonantes)
    return {"aud": aud, "n_max": N_CENSO, "resonantes": resonantes,
            "fallos_directo": fallos_directo, "fallos_marca": fallos_marca}


def censo_denso(primos, spf, alfa):
    """Censo exacto por marcado de los `m_p` hasta `MAX`."""
    aud = Auditor()
    marca = bytearray(MAX + 1)
    for p in primos:
        a = alfa[p]
        m = p * a // math.gcd(p, a)
        if m <= MAX:
            marca[m::m] = bytearray([1]) * len(range(m, MAX + 1, m))
    salida = {}
    # recuento por bloques con sumas de prefijos
    prefijo = 0
    objetivo = sorted(CENSO)
    idx = 0
    for n in range(1, MAX + 1):
        prefijo += marca[n]
        if idx < len(objetivo) and n == objetivo[idx]:
            aud.exigir(prefijo == CENSO[n], "censo_denso", n, prefijo, CENSO[n])
            salida[str(n)] = prefijo
            idx += 1
    acumulado = prefijo
    aud.exigir(acumulado == MEDIDA_NUM, "censo_total", acumulado)
    return {"aud": aud, "MAX": MAX, "censos": salida, "resonantes": acumulado}


# --- 3. Sanna--Tron y la independencia -------------------------------


def sanna_tron(primos, spf, alfa):
    """Suma parcial exacta `sum_{d<=D} mu(d)/lcm(d, alpha_d)`."""
    aud = Auditor()
    pmax = [p for p in primos if p <= D_TRON]
    m_p = {p: p * alfa[p] // math.gcd(p, alfa[p]) for p in pmax}
    L = 1
    for p in pmax:
        L = L * m_p[p] // math.gcd(L, m_p[p])
    num = 0
    for d in range(1, D_TRON + 1):
        mu = 1
        q = d
        cuadrado = False
        while q > 1:
            p = spf[q]
            e = 0
            while q % p == 0:
                q //= p
                e += 1
            if e > 1:
                cuadrado = True
                break
            mu = -mu
        if cuadrado:
            continue
        Ld = 1
        for p in [p for p in pmax if d % p == 0]:
            Ld = Ld * m_p[p] // math.gcd(Ld, m_p[p])
        num += mu * (L // Ld)
        aud.exigir(L % Ld == 0, "lcm_divide", d)
    # contraste exacto con 627412/1000000 (complemento de la medida)
    # |num/L - 627412/10^6| < 1/10^4  <=>  |num*10^6 - 627412*L|*10^4 < L*10^6
    dif = num * 10 ** 6 - 627412 * L
    cerca = abs(dif) * 10 ** 4 < L * 10 ** 6
    aud.exigir(cerca, "sanna_tron_cota", len(str(L)))
    aud.exigir(1 < L, "sanna_tron_den")
    return {"aud": aud, "D": D_TRON, "digitos_L": len(str(L)),
            "S": decimal_racional(num, L, 9),
            "dif_digitos": decimal_racional(abs(dif), L * 10 ** 6, 9),
            "cota": "1/10000", "cerca": cerca,
            "complemento_medido": decimal_racional(627412, 1000000, 9)}


def independencia(primos, spf, alfa):
    """Producto exacto `prod (1 - 1/m_p)`, refutado frente a la medida."""
    aud = Auditor()
    pmax = [p for p in primos if p <= D_TRON]
    num, den = 1, 1
    for p in pmax:
        m = p * alfa[p] // math.gcd(p, alfa[p])
        num *= m - 1
        den *= m
    # 1 - num/den = (den - num)/den
    complemento_num = den - num
    # diferencia con 372588/10^6 en valor absoluto, por enteros
    dif = complemento_num * 10 ** 6 - MEDIDA_NUM * den
    grande = abs(dif) * 10 > den  # |dif|/den > 1/10
    aud.exigir(grande, "independencia_refutada", len(str(den)))
    return {"aud": aud, "D": D_TRON, "digitos_p": len(str(den)),
            "uno_menos_producto": decimal_racional(complemento_num, den, 6),
            "diferencia": decimal_racional(abs(dif), den * 10 ** 6, 6),
            "refutada": grande}


# --- 4. La refutacion sin `p | n` ------------------------------------


def sin_factor(primos, spf, alfa):
    """Contraejemplos de `existe p, alpha_p | n` sin `p | n`."""
    aud = Auditor()
    alfa = {p: alfa[p] for p in primos if p <= N_CENSO}
    fibs = fib_par_hasta(N_CENSO)
    primeros = []
    total = 0
    for n in range(1, N_CENSO + 1):
        sin_p = any(n % alfa[p] == 0 for p in alfa if n % p != 0)
        resonante = 1 < math.gcd(fibs[n], n)
        if sin_p and not resonante:
            total += 1
            if len(primeros) < 12:
                primeros.append(n)
    aud.exigir(total > 0, "sin_factor_contraejemplos", total)
    # el minimo es `n = 2`: `alpha_3 = 2 | 2` pero `gcd(F_4, 2) = gcd(3, 2) = 1`
    aud.exigir(primeros[:4] == [2, 3, 4, 7], "sin_factor_minimo", primeros[:4])
    return {"aud": aud, "n_max": N_CENSO, "contraejemplos": total,
            "primeros": primeros}


# --- 5. Los modulos `m_p` y las seis fibras --------------------------


def modulos(primos, spf, alfa):
    aud = Auditor()
    for p in primos:
        if p > D_TRON:
            break
        a = alfa[p]
        m = p * a // math.gcd(p, a)
        aud.exigir(m == math.lcm(p, a), "m_lcm", p)
        if p != 5:
            aud.exigir((p - 1) % a == 0 or (p + 1) % a == 0, "alpha_pm1", p, a)
    for p, m in M_P.items():
        aud.exigir(p * alfa[p] // math.gcd(p, alfa[p]) == m, "m_concreto", p, m)
    return {"aud": aud, "primos": len([p for p in primos if p <= D_TRON]),
            "M_P": {str(p): M_P[p] for p in sorted(M_P)}}


def auditar():
    aud = Auditor()
    spf = criba(MAX + 2)
    primos = [n for n in range(2, MAX + 1) if spf[n] == n]
    alfa = {p: alpha_de(p, spf) for p in primos}
    bloques = {
        "criterio_rango": criterio_rango(primos, spf, alfa),
        "censo_compuesto": censo_compuesto(primos, spf, alfa),
        "censo_denso": censo_denso(primos, spf, alfa),
        "sanna_tron": sanna_tron(primos, spf, alfa),
        "independencia": independencia(primos, spf, alfa),
        "sin_factor": sin_factor(primos, spf, alfa),
        "modulos": modulos(primos, spf, alfa),
    }
    for nombre, bloque in bloques.items():
        aud.absorber(bloque["aud"])
        aud.exigir(bloque["aud"].fallas.total == 0, "bloque_" + nombre,
                   bloque["aud"].fallas.total)
    ev = {
        "esquema": ESQUEMA,
        "MAX": MAX,
        "criterio_rango": {k: v for k, v in bloques["criterio_rango"].items()
                           if k != "aud"},
        "censo_compuesto": {k: v for k, v in
                            bloques["censo_compuesto"].items() if k != "aud"},
        "censo_denso": {k: v for k, v in bloques["censo_denso"].items()
                        if k != "aud"},
        "sanna_tron": {k: v for k, v in bloques["sanna_tron"].items()
                       if k != "aud"},
        "independencia": {k: v for k, v in bloques["independencia"].items()
                          if k != "aud"},
        "sin_factor": {k: v for k, v in bloques["sin_factor"].items()
                       if k != "aud"},
        "modulos": {k: v for k, v in bloques["modulos"].items() if k != "aud"},
        "comprobaciones": aud.comprobaciones,
        "fallos": aud.fallas.json(),
        "veredicto": "CONFIRMADA" if aud.fallas.total == 0 else "REFUTADA",
        "alcances": {
            "criterio_rango": "primos p < 2000, un periodo completo de F mod p",
            "censo_compuesto": "n <= 20000, gcd exacto con enteros grandes",
            "censo_denso": "n <= 10^6 por marcado de m_p",
            "sanna_tron": "suma parcial d <= 5000, contraste < 1/10^4",
            "independencia": "producto exacto p <= 5000, refutado",
            "sin_factor": "contraejemplos n <= 20000",
        },
    }
    return ev


# --- 6. Publicacion --------------------------------------------------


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
    cr = ev["criterio_rango"]
    cc = ev["censo_compuesto"]
    cd = ev["censo_denso"]
    st = ev["sanna_tron"]
    ind = ev["independencia"]
    sf = ev["sin_factor"]
    print(f"CRITERIO-RANGO-H74: criterio {cr['pasos']} pasos en {cr['primos']} "
          f"primos < {cr['P_MAX']}, "
          f"censo n<={cc['n_max']} resonantes {cc['resonantes']} "
          f"(fallos directo {cc['fallos_directo']}, marca {cc['fallos_marca']}), "
          f"censo denso {cd['MAX']} resonantes {cd['resonantes']}, "
          f"Sanna-Tron S({st['D']})={st['S']} dif {st['dif_digitos']} < {st['cota']}, "
          f"independencia 1-prod={ind['uno_menos_producto']} "
          f"(dif {ind['diferencia']} > 1/10: {ind['refutada']}), "
          f"sin factor contraejemplos {sf['contraejemplos']} {sf['primeros'][:4]}, "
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
        raise SystemExit("PUBLICACION-H74: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H74}
    obj = {
        "esquema": "publicacion-h74-v1",
        "hito": "H74",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "criterio_rango_resonancia_h74": {
            "veredicto": ev["veredicto"],
            "MAX": ev["MAX"],
            "criterio_rango": ev["criterio_rango"],
            "censo_compuesto": ev["censo_compuesto"],
            "censo_denso": ev["censo_denso"],
            "sanna_tron": ev["sanna_tron"],
            "independencia": ev["independencia"],
            "sin_factor": ev["sin_factor"],
            "modulos": ev["modulos"],
            "comprobaciones": ev["comprobaciones"],
            "fallos": ev["fallos"],
            "leyes": [
                "p | F_(2n) <-> alpha_p | n (criterio de rango)",
                "resuena n <-> existe d >= 2 con d | n y d | F_(2n)",
                "p | n y alpha_p | n => resuena n; los m_p = lcm(p, alpha_p)"
                " son 6, 6, 5, 28, 91, 153",
                "d({n : gcd(F_(2n), n) = 1}) = sum mu(d)/lcm(d, alpha_d)"
                " (Sanna--Tron, arXiv:1705.01805, aplicado a F_(2n))",
                "el producto de independencia prod (1 - 1/m_p) es refutado",
                "existe p con alpha_p | n no basta: falta p | n",
            ],
            "alcances": ev["alcances"],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H74: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H74.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h74-v1" or obj.get("hito") != "H74":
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
    bloque = obj.get("criterio_rango_resonancia_h74", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("criterio_rango", {}).get("pasos")
            != ev["criterio_rango"]["pasos"]
            or bloque.get("censo_compuesto", {}).get("resonantes")
            != ev["censo_compuesto"]["resonantes"]
            or bloque.get("censo_denso", {}).get("resonantes")
            != ev["censo_denso"]["resonantes"]
            or bloque.get("sanna_tron", {}).get("S")
            != ev["sanna_tron"]["S"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]
            or bloque.get("fallos", {}).get("total")
            != ev["fallos"]["total"]):
        print("RECHAZADO: el payload del H74 no coincide")
        return 1
    print(f"PUBLICACION-H74: OK ({conteos['modulos']} modulos, "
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
