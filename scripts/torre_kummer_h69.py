#!/usr/bin/env python3
"""Auditor de la torre de Kummer 2-adica de la escalera del prisma (H69).

  python3 -B scripts/torre_kummer_h69.py --verificar
  python3 -B scripts/torre_kummer_h69.py --emitir-publicacion
  python3 -B scripts/torre_kummer_h69.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `fractions`, `hashlib`,
`json`, `math` (solo `isqrt`, enteros) y `sys`.  Recalcula desde cero, con
aritmetica exacta, lo que H68 dejo como conjetura.

Convenio: `n = p - (3/p) = 2^s u`, `u` impar, `T_p` el periodo minimo de
`M = [[2,3],[1,2]]` modulo `p`, `chi6 = (6/p)`.

  * Tramo (a).  Ley del *elemento uniforme* en la torre de Kummer.  Dentro de
    cada capa `s` con `chi6 = +1` el grupo tiene orden `2^(s-1) u`; si `mu`
    se comporta como elemento uniforme, su 2-parte es

        P(v_2(T_p) = j | s, chi6 = +1) = 2^(-(s-1))   si j = 0
                                        = 2^(j-s)     si 1 <= j <= s-1.

    El lado `chi6 = -1` es deterministico: `M^(n/2) = -I`, luego
    `v_2(T_p) = s` exacto.

  * Tramo (b).  Transparencia impar.  Para `l` en {3, 5, 7}:

        P(l | T_p)      = l / (l^2 - 1)
        P(v_l(T_p) = r) = l^(1-r) / (l + 1) = (l-1)/(l^(r-1)(l^2-1)).

    La ley de niveles `(l-1)/l^(2r)` de los borradores NO normaliza (su suma
    es `1/(l+1)`, no `l/(l^2-1)`); el auditor guarda esa suma para dejar la
    refutacion por escrito.  Como `P(l | n) = 1/(l-1)` y `P(v_l(n) = r) =
    l^(-r)`, la ley condicional exacta es

        P(l | T_p | l | n)        = l / (l + 1)
        P(v_l(T_p) = r | l | n)   = (l-1) l^(1-r) / (l + 1).

  * Tramo (c).  Estructura condicional de la celda `(s, chi6)`.  La celda no
    fija siempre una sola clase mod 24: para `s >= 2` fija `p mod 8` y `(3/p)`,
    luego fija `p mod 24` (una clase); para `s = 1` fija solo `p mod 4` y deja
    **dos** clases mod 24.  Si `m` de las `k` clases de la celda cumplen
    `3 | n` y `k - m` no, el modelo exacto (Dirichlet) es

        P(3 | T_p | s, chi6) = (3/4) * (m / k),

    porque en las clases con `3 | n` vale `P(3 | T | 3 | n) = 3/4` y en las
    otras `P(3 | T) = 0` (pues `T | n`).  En particular:

        s = 1 : ambas celdas tienen k = 2, m = 1  ->  P = 3/8;
        s = 2 : (chi6 = +1) clase 19, m = 0 -> 0;  (chi6 = -1) clase 13 -> 3/4;
        s >= 3: (chi6 = +1) clase 1  -> 3/4;       (chi6 = -1) clase 7  -> 0.

    Para `l = 5, 7` la celda no fija `p mod l` (pues `l` no divide a 24) y la
    independencia 2-adica / l-adica si es genuina: `P(l | T_p | s, chi6) =
    l/(l^2-1)`.  La supuesta dependencia de `l = 3` con la coordenada 2-adica
    era en realidad la clase mod 3, no un acoplamiento 2-adico.

Las leyes deterministas (T | n, criterio 2-adico, cota y saturacion,
`3 no divide a n => 3 no divide a T`, constancia de `n mod 3` por celda) se
exigen con 0 fallos.  Las leyes de densidad son de tipo Artin-Hooley: se
contrastan con un test chi-cuadrado exacto, `z^2 = diff^2 n / (p (1-p))`,
sobre celdas con conteo esperado >= 5 en ambos lados, y se exige `z^2 <= 25`
(5 desviaciones tipicas) en *todas* ellas.  `z^2` es una `Fraction`, de modo
que el certificado no usa coma flotante.
"""
import hashlib
import json
import math
import sys
from fractions import Fraction

ESQUEMA = "torre-kummer-h69-v3"
EVIDENCIA = "EVIDENCIA_TORRE_KUMMER_H69.json"
PUBLICACION = "PUBLICACION_H69.json"
ARCHIVOS_PUBLICACION_H69 = (
    "FormalizacionMonotile/Topologia/TorreKummerH69.lean",
    "FormalizacionMonotile/Topologia/Paridad2AdicaH68.lean",
    "FormalizacionMonotile.lean",
    "scripts/torre_kummer_h69.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
)

MAX = 1000000
Z2_MAX = Fraction(25, 1)          # 5 desviaciones tipicas
ESPERADO_MIN = Fraction(5, 1)     # regla normal clasica
PRIMOS_IMPARES = (3, 5, 7)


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


def factores_distintos(n, spf):
    out = []
    while n > 1:
        q = spf[n]
        out.append(q)
        while n % q == 0:
            n //= q
    return out


def valoracion(n, l):
    k = 0
    while n % l == 0:
        n //= l
        k += 1
    return k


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
        s = valoracion(n, 2)
        u = n >> s
        d = {
            "p": p, "n": n, "e3": e3, "T": T, "minimal": minimal,
            "s": s, "u": u, "chi6": simbolo(6, p),
            "j2": valoracion(T, 2),
            "esPeriodoU": potencia(M, u, p) == IDENTIDAD,
            "Tdivn": n % T == 0,
            "nmod3": n % 3,
        }
        for l in PRIMOS_IMPARES:
            d["vl%d" % l] = valoracion(T, l)
            d["vln%d" % l] = valoracion(n, l)
        datos.append(d)
    return datos


# --- Utiles de contraste ------------------------------------------------

def chi2(n, cuenta, mod):
    """`z^2 = (obs - mod)^2 n / (mod (1 - mod))`, exacto; `None` si `mod` 0/1."""
    if not (0 < mod < 1):
        return None
    obs = Fraction(cuenta, n)
    diff = obs - mod
    return diff * diff * n / (mod * (1 - mod))


def elegible(n, mod):
    return 0 < mod < 1 and n * mod >= ESPERADO_MIN and n * (1 - mod) >= ESPERADO_MIN


def fila(n, cuenta, mod):
    obs = Fraction(cuenta, n)
    z2 = chi2(n, cuenta, mod)
    return {
        "n": n, "cuenta": cuenta,
        "emp": frac(obs), "modelo": frac(mod), "diff": frac(obs - mod),
        "z2": None if z2 is None else frac(z2),
        "probada": bool(elegible(n, mod)),
    }


# --- Deterministas ------------------------------------------------------

def auditar_deterministas(datos):
    fallos = []
    comprobaciones = 0
    for d in datos:
        comprobaciones += 1
        p = d["p"]
        if not d["minimal"]:
            fallos.append(["no_minimal", p, d["T"]])
        if not d["Tdivn"]:
            fallos.append(["T_no_divide_n", p, d["T"], d["n"]])
        if (d["T"] % 2 == 1) != d["esPeriodoU"]:
            fallos.append(["criterio_2adico", p, d["T"], d["u"],
                           d["T"] % 2 == 1, d["esPeriodoU"]])
        if d["chi6"] == 1:
            if d["j2"] > d["s"] - 1:
                fallos.append(["cota_chi6_mas", p, d["s"], d["j2"]])
        elif d["j2"] != d["s"]:
            fallos.append(["saturacion_chi6_menos", p, d["s"], d["j2"]])
        # exacto: si 3 no divide a n, 3 no divide a T (porque T | n)
        if d["nmod3"] != 0 and d["T"] % 3 == 0:
            fallos.append(["tres_no_divide_n", p, d["n"], d["T"]])
    return {"primos": len(datos), "comprobaciones": comprobaciones,
            "fallos": fallos}


# --- Tramo (a): histograma completo por capa ---------------------------

def modelo_uniforme(s, j):
    if j == 0:
        return Fraction(1, 2 ** (s - 1))
    return Fraction(1, 2 ** (s - j))


def auditar_tramo_a(datos):
    mas, menos = {}, {}
    for d in datos:
        s, j = d["s"], d["j2"]
        if d["chi6"] == 1:
            mas.setdefault(s, {}).setdefault(j, 0)
            mas[s][j] += 1
        else:
            menos.setdefault(s, {}).setdefault(j, 0)
            menos[s][j] += 1
    celdas, fallos = [], []
    max_z2, probadas = Fraction(0), 0
    for s in sorted(mas):
        hist = mas[s]
        total = sum(hist.values())
        filas = []
        suma_modelo = Fraction(0)
        for j in range(0, s):
            mod = modelo_uniforme(s, j)
            suma_modelo += mod
            f = fila(total, hist.get(j, 0), mod)
            f["s"], f["j"], f["chi6"] = s, j, 1
            filas.append(f)
            if f["probada"]:
                probadas += 1
                z2 = Fraction(*f["z2"])
                if z2 > max_z2:
                    max_z2 = z2
                if z2 > Z2_MAX:
                    fallos.append(["a_z2", s, j, frac(z2)])
        if suma_modelo != 1:
            fallos.append(["a_modelo_no_cierra", s, frac(suma_modelo)])
        # el modelo solo cubre j < s; j >= s seria violacion determinista
        for j, c in sorted(hist.items()):
            if j >= s:
                fallos.append(["a_j_fuera_de_rango", s, j, c])
        celdas.append({"chi6": 1, "s": s, "total": total,
                       "filas": filas, "suma_modelo": frac(suma_modelo)})
    for s in sorted(menos):
        hist = menos[s]
        total = sum(hist.values())
        saturados = hist.get(s, 0)
        if saturados != total:
            fallos.append(["a_saturacion", s, total - saturados])
        celdas.append({"chi6": -1, "s": s, "total": total,
                       "saturados": saturados, "no_saturados": total - saturados})
    return {"celdas": celdas, "fallos": fallos,
            "max_z2": frac(max_z2), "max_z": dec_raiz(max_z2),
            "z2_max": frac(Z2_MAX), "celdas_probadas": probadas,
            "comprobaciones": probadas + len(fallos)}


# --- Tramo (b): valuacion impar, marginal, niveles y condicional -------

def modelo_marginal(l):
    return Fraction(l, l * l - 1)


def modelo_nivel(l, r):
    # P(v_l(T) = r) = l^(1-r)/(l+1) = (l-1)/(l^(r-1)(l^2-1))
    return Fraction(l - 1, (l ** (r - 1)) * (l * l - 1))


def modelo_marginal_cond(l):
    return Fraction(l, l + 1)


def modelo_nivel_cond(l, r):
    return Fraction((l - 1), (l + 1) * l ** (r - 1))


def auditar_tramo_b(datos):
    total = len(datos)
    bloques, fallos = [], []
    max_z2, probadas = Fraction(0), 0
    for l in PRIMOS_IMPARES:
        hist, hist_n = {}, {}
        for d in datos:
            r = d["vl%d" % l]
            hist[r] = hist.get(r, 0) + 1
            rn = d["vln%d" % l]
            hist_n[rn] = hist_n.get(rn, 0) + 1
        rmax = max(hist) if hist else 0
        # marginal incondicional
        n_pos = total - hist.get(0, 0)
        mod = modelo_marginal(l)
        f_marg = fila(total, n_pos, mod)
        f_marg["tipo"] = "marginal"
        if f_marg["probada"]:
            probadas += 1
            z2 = Fraction(*f_marg["z2"])
            max_z2 = max(max_z2, z2)
            if z2 > Z2_MAX:
                fallos.append(["b_z2_marginal", l, frac(z2)])
        # niveles incondicionales
        niveles = []
        suma_niv = Fraction(0)
        for r in range(1, rmax + 1):
            m = modelo_nivel(l, r)
            suma_niv += m
            f = fila(total, hist.get(r, 0), m)
            f["r"] = r
            niveles.append(f)
            if f["probada"]:
                probadas += 1
                z2 = Fraction(*f["z2"])
                max_z2 = max(max_z2, z2)
                if z2 > Z2_MAX:
                    fallos.append(["b_z2_nivel", l, r, frac(z2)])
        borrador = sum(Fraction(l - 1, l ** (2 * r)) for r in range(1, rmax + 1))
        # condicional a l | n
        n_cond = total - hist_n.get(0, 0)
        t_pos_cond = n_pos
        mod_c = modelo_marginal_cond(l)
        f_cond = fila(n_cond, t_pos_cond, mod_c)
        f_cond["tipo"] = "condicional"
        if f_cond["probada"]:
            probadas += 1
            z2 = Fraction(*f_cond["z2"])
            max_z2 = max(max_z2, z2)
            if z2 > Z2_MAX:
                fallos.append(["b_z2_condicional", l, frac(z2)])
        niveles_cond = []
        suma_niv_c = Fraction(0)
        rmax_c = max(r for r in hist if r >= 1) if n_pos else 0
        for r in range(1, rmax_c + 1):
            m = modelo_nivel_cond(l, r)
            suma_niv_c += m
            f = fila(n_cond, hist.get(r, 0), m)
            f["r"] = r
            niveles_cond.append(f)
            if f["probada"]:
                probadas += 1
                z2 = Fraction(*f["z2"])
                max_z2 = max(max_z2, z2)
                if z2 > Z2_MAX:
                    fallos.append(["b_z2_nivel_cond", l, r, frac(z2)])
        bloques.append({
            "l": l, "total": total,
            "v_l_positiva": n_pos, "v_l_cero": hist.get(0, 0),
            "marginal": f_marg, "niveles": niveles,
            "suma_niveles_modelo": frac(suma_niv),
            "suma_borrador_(l-1)/l^(2r)": frac(borrador),
            "borrador_normaliza": borrador == mod,
            "condicional": {
                "n_con_l_div_n": n_cond,
                "t_con_l_div_T": t_pos_cond,
                "marginal": f_cond,
                "niveles": niveles_cond,
                "suma_niveles_modelo": frac(suma_niv_c),
            },
        })
    return {"MAX": MAX, "bloques": bloques, "fallos": fallos,
            "max_z2": frac(max_z2), "max_z": dec_raiz(max_z2),
            "z2_max": frac(Z2_MAX), "celdas_probadas": probadas,
            "comprobaciones": probadas + len(fallos)}


# --- Tramo (c): estructura condicional de la celda (s, chi6) -----------

CLASES24 = (1, 5, 7, 11, 13, 17, 19, 23)


def eps3(r):
    """`(3/p)` para `p = r mod 24`."""
    return 1 if r % 12 in (1, 11) else -1


def eps2(r):
    """`(2/p)` para `p = r mod 24`."""
    return 1 if r % 8 in (1, 7) else -1


def s_cap(r):
    """`min(v_2(r - eps3(r)), 3)` para `p = r mod 24`."""
    t = (r - eps3(r)) % 8
    return 3 if t == 0 else (2 if t == 4 else 1)


def clases_celda(s, chi6):
    """Clases mod 24 compatibles con la celda `(s, chi6)`."""
    cap = min(s, 3)
    return [r for r in CLASES24
            if s_cap(r) == cap and eps2(r) * eps3(r) == chi6]


def modelo_tres(clases):
    """`(3/4) * (#clases con 3|n) / (#clases)`."""
    m = sum(1 for r in clases if (r - eps3(r)) % 3 == 0)
    return Fraction(3, 4) * Fraction(m, len(clases)), m


def auditar_tramo_c(datos):
    celdas_datos = {}
    for d in datos:
        celdas_datos.setdefault((d["chi6"], d["s"]), []).append(d)
    celdas, fallos = [], []
    max_z2, probadas, determ = Fraction(0), 0, 0
    for (chi6, s) in sorted(celdas_datos):
        grupo = celdas_datos[(chi6, s)]
        total = len(grupo)
        clases = clases_celda(s, chi6)
        if not clases:
            fallos.append(["c_celda_sin_clases", chi6, s])
            clases = []
        # comprobacion determinista: todo primo de la celda esta en una clase
        for d in grupo:
            if d["p"] % 24 not in clases:
                fallos.append(["c_clase_ajena", chi6, s, d["p"], d["p"] % 24])
                break
        mod3, m = modelo_tres(clases) if clases else (Fraction(0), 0)
        k = len(clases)
        div3 = sum(1 for d in grupo if d["vl3"] >= 1)
        if mod3 == 0:
            determ += 1
            c3 = {"n": total, "cuenta": div3,
                  "emp": frac(Fraction(div3, total)),
                  "modelo": frac(0), "diff": frac(Fraction(div3, total)),
                  "z2": None, "probada": False}
            if div3 != 0:
                fallos.append(["c_l3_modelo_cero", chi6, s, div3])
        else:
            c3 = fila(total, div3, mod3)
            if c3["probada"]:
                probadas += 1
                z2 = Fraction(*c3["z2"])
                max_z2 = max(max_z2, z2)
                if z2 > Z2_MAX:
                    fallos.append(["c_z2_l3", chi6, s, frac(z2)])
        celda = {"chi6": chi6, "s": s, "total": total,
                 "clases24": clases, "clases_k": k,
                 "clases_con_3_div_n": m,
                 "tres_divide_n_uniforme": (m == k and k > 0),
                 "l3": c3}
        # l = 5, 7: independencia genuina de la celda
        for l in (5, 7):
            cnt = sum(1 for d in grupo if d["vl%d" % l] >= 1)
            f = fila(total, cnt, modelo_marginal(l))
            f["l"] = l
            if f["probada"]:
                probadas += 1
                z2 = Fraction(*f["z2"])
                max_z2 = max(max_z2, z2)
                if z2 > Z2_MAX:
                    fallos.append(["c_z2_l%d" % l, chi6, s, frac(z2)])
            celda["l%d" % l] = f
        celdas.append(celda)
    return {"celdas": celdas, "fallos": fallos,
            "max_z2": frac(max_z2), "max_z": dec_raiz(max_z2),
            "z2_max": frac(Z2_MAX), "celdas_probadas": probadas,
            "celdas_deterministas": determ,
            "comprobaciones": probadas + determ + len(fallos)}


# --- Composicion --------------------------------------------------------

def auditar():
    spf = menor_factor(MAX + 2)
    primos = criba(MAX + 2)
    datos = recolectar(primos, spf)
    det = auditar_deterministas(datos)
    a = auditar_tramo_a(datos)
    b = auditar_tramo_b(datos)
    c = auditar_tramo_c(datos)
    fallos = list(det["fallos"]) + a["fallos"] + b["fallos"] + c["fallos"]
    max_z2 = max(Fraction(*a["max_z2"]), Fraction(*b["max_z2"]),
                 Fraction(*c["max_z2"]))
    comprobaciones = (det["comprobaciones"] + a["comprobaciones"]
                      + b["comprobaciones"] + c["comprobaciones"])
    return {
        "esquema": ESQUEMA, "MAX": MAX,
        "deterministas": det,
        "tramo_a": a, "tramo_b": b, "tramo_c": c,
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
    print(f"TORRE-KUMMER-H69: {det['primos']} primos < {ev['MAX']}, "
          f"deterministas {len(det['fallos'])} fallos, "
          f"max z^2 {Fraction(*ev['max_z2_global'])} "
          f"(z ~ {ev['max_z_global']}), umbral {Z2_MAX}, "
          f"densidad_ok {ev['densidad_ok']}, "
          f"{ev['comprobaciones']} comprobaciones, veredicto {ev['veredicto']}")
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
        raise SystemExit("PUBLICACION-H69: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H69}
    a, b, c = ev["tramo_a"], ev["tramo_b"], ev["tramo_c"]
    obj = {
        "esquema": "publicacion-h69-v1",
        "hito": "H69",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "torre_kummer_h69": {
            "veredicto": ev["veredicto"],
            "MAX": ev["MAX"],
            "deterministas_primos": ev["deterministas"]["primos"],
            "deterministas_fallos": len(ev["deterministas"]["fallos"]),
            "max_z2_global": ev["max_z2_global"],
            "max_z_global": ev["max_z_global"],
            "z2_max": ev["z2_max"],
            "densidad_ok": ev["densidad_ok"],
            "comprobaciones": ev["comprobaciones"],
            "tramo_a": {
                "max_z2": a["max_z2"], "max_z": a["max_z"],
                "celdas_probadas": a["celdas_probadas"],
                "fallos": a["fallos"],
            },
            "tramo_b": {
                "max_z2": b["max_z2"], "max_z": b["max_z"],
                "celdas_probadas": b["celdas_probadas"],
                "fallos": b["fallos"],
                "marginales": [
                    {"l": bl["l"],
                     "emp": bl["marginal"]["emp"],
                     "modelo": bl["marginal"]["modelo"],
                     "z2": bl["marginal"]["z2"],
                     "cond_emp": bl["condicional"]["marginal"]["emp"],
                     "cond_modelo": bl["condicional"]["marginal"]["modelo"],
                     "cond_z2": bl["condicional"]["marginal"]["z2"],
                     "borrador_normaliza": bl["borrador_normaliza"]}
                    for bl in b["bloques"]],
            },
            "tramo_c": {
                "max_z2": c["max_z2"], "max_z": c["max_z"],
                "celdas_probadas": c["celdas_probadas"],
                "celdas_deterministas": c["celdas_deterministas"],
                "fallos": c["fallos"],
                "celdas": [{"chi6": x["chi6"], "s": x["s"],
                            "total": x["total"],
                            "clases24": x["clases24"],
                            "clases_con_3_div_n": x["clases_con_3_div_n"],
                            "l3_emp": x["l3"]["emp"],
                            "l3_modelo": x["l3"]["modelo"]}
                           for x in c["celdas"]],
            },
            "leyes": [
                "T_p divide a n = p - (3/p)",
                "T_p impar sii M^u = 1 (mod p), con n = 2^s u y u impar",
                "chi6 = +1 implica v_2(T_p) <= s - 1",
                "chi6 = -1 implica v_2(T_p) = s",
                "P(v_2(T)=j | s, chi6=+1) = 2^(-(s-1)) si j=0, 2^(j-s) si 1<=j<=s-1",
                "P(l | T_p) = l/(l^2-1) para l = 3, 5, 7",
                "P(v_l(T_p)=r) = l^(1-r)/(l+1), r >= 1",
                "P(l | T_p | l | n) = l/(l+1)",
                "P(v_l(T_p)=r | l | n) = (l-1) l^(1-r)/(l+1)",
                "la celda (s, chi6) tiene k clases mod 24, m de ellas con 3|n:"
                " P(3|T | s, chi6) = (3/4)(m/k)",
                "P(l | T_p | s, chi6) = l/(l^2-1) para l = 5, 7 (independencia genuina)",
            ],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H69: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H69.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h69-v1" or obj.get("hito") != "H69":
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
    bloque = obj.get("torre_kummer_h69", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("deterministas_primos")
            != ev["deterministas"]["primos"]
            or bloque.get("deterministas_fallos")
            != len(ev["deterministas"]["fallos"])
            or bloque.get("max_z2_global") != ev["max_z2_global"]
            or bloque.get("densidad_ok") != ev["densidad_ok"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]):
        print("RECHAZADO: el payload del H69 no coincide")
        return 1
    print(f"PUBLICACION-H69: OK ({conteos['modulos']} modulos, "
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
