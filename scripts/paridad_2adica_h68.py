#!/usr/bin/env python3
"""Auditor de la ley 2-adica de la paridad de la escalera del prisma (H68).

  python3 -B scripts/paridad_2adica_h68.py --verificar
  python3 -B scripts/paridad_2adica_h68.py --emitir-publicacion
  python3 -B scripts/paridad_2adica_h68.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `fractions`, `hashlib`,
`json` y `sys`.  Recalcula desde cero, con aritmetica exacta, el contenido de
`Paridad2AdicaH68.lean` y los hechos que el modulo delega al certificado
computacional.

Ideas certificadas:

  * Raiz escalada.  `R = [[1,3],[1,1]]` representa `1 + sqrt 3` y cumple
    `R^2 = 2 M` en `M_2(Z)`, con `norma(R) = -2`.  Por tanto
    `R^(2k) = 2^k mu^k` componente a componente.
  * Media vuelta universal.  Con `n = p - (3/p)`,
        M^(n/2) = (6/p) * I   (mod p)
    para todo primo `5 <= p < 3*10^5`.  El signo `(6/p)` es exactamente el
    signo de la media vuelta.
  * Criterio 2-adico.  Escribiendo `n = 2^s * u` con `u` impar, y `T_p` el
    periodo minimo de `M` modulo `p`:
        T_p impar  <=>  M^u = I (mod p)  (es decir, `u` es periodo).
    Equivale a: la paridad de `T_p` es la de la parte impar de la ventana.
  * Ley de capas.  Si `chi6 = (6/p) = -1` entonces `v_2(T_p) = s`.  Si
    `chi6 = +1` entonces `v_2(T_p) <= s - 1`.  En la capa `s = 1` esto es
    exacto: `T_p` impar sii `chi6 = +1`.
  * Tabla empirica.  Distribucion de `v_2(T_p)` hasta `10^6`, con fracciones
    exactas y el modelo `P(v_2(T)=0) = 1/3`, `P(v_2(T)=j) = (2/3) 2^(-j)`
    (`j >= 1`).  La suma del modelo se cierra exactamente a `1`; la ley de
    densidad es de tipo Artin-Hooley y se presenta como entrada falsable, no
    como teorema del nucleo.
  * Contraste con los `decide` de `Paridad2AdicaH68.lean`.

Todas las cifras se derivan de los bucles; ninguna se escribe a mano.
"""
import hashlib
import json
import sys
from fractions import Fraction

ESQUEMA = "paridad-2adica-h68-v1"
EVIDENCIA = "EVIDENCIA_PARIDAD_2ADICA_H68.json"
PUBLICACION = "PUBLICACION_H68.json"
ARCHIVOS_PUBLICACION_H68 = (
    "FormalizacionMonotile/Topologia/Paridad2AdicaH68.lean",
    "FormalizacionMonotile/Topologia/ReciprocidadResonanciasH67.lean",
    "FormalizacionMonotile.lean",
    "scripts/paridad_2adica_h68.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
)

UNIVERSAL_MAX = 300000
CAPAS_MAX = 1000000
MODELO_CORTE = 16

# Certificados `decide` del modulo Lean.  Cada tupla es
# (p, T, s, chi6, u, n, T_impar).  El auditor recalcula todo.
LEAN_CASOS = (
    (5, 3, 1, 1, 3, 6, True),
    (23, 11, 1, 1, 11, 22, True),
    (19, 5, 2, 1, 5, 20, True),
    (43, 11, 2, 1, 11, 44, True),
    (11, 10, 1, -1, 5, 10, False),
    (17, 18, 1, -1, 9, 18, False),
    (7, 8, 3, -1, 1, 8, False),
    (97, 16, 5, 1, 3, 96, False),
    (73, 36, 3, 1, 9, 72, False),
)


# --- Aritmetica exacta --------------------------------------------------

def criba(n):
    es = bytearray([1]) * (n + 1)
    es[0] = es[1] = 0
    i = 2
    while i * i <= n:
        if es[i]:
            es[i * i::i] = bytearray(len(es[i * i::i]))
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


def valoracion_dos(n):
    k = 0
    while n % 2 == 0:
        n //= 2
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


# --- Estructura: la raiz escalada --------------------------------------

def mul_par(a, b):
    return (a[0] * b[0] + 3 * (a[1] * b[1]), a[0] * b[1] + a[1] * b[0])


def pot_par(a, e):
    R = (1, 0)
    B = a
    while e:
        if e & 1:
            R = mul_par(R, B)
        B = mul_par(B, B)
        e >>= 1
    return R


def auditar_estructura(corte=12):
    R = (1, 1)
    MU = (2, 1)
    cuadrado = mul_par(R, R)
    dos_mu = (2 * MU[0], 2 * MU[1])
    norma = R[0] * R[0] - 3 * (R[1] * R[1])
    pot_ok = 0
    fallos = []
    for k in range(corte + 1):
        izq = pot_par(R, 2 * k)
        mu = pot_par(MU, k)
        der = (2 ** k * mu[0], 2 ** k * mu[1])
        if izq == der:
            pot_ok += 1
        else:
            fallos.append(["potR_doble", k, izq, der])
    if cuadrado != dos_mu:
        fallos.append(["R_cuadrado", cuadrado, dos_mu])
    if norma != -2:
        fallos.append(["norma_R", norma])
    return {
        "R": list(R),
        "R_cuadrado": list(cuadrado),
        "dos_mu": list(dos_mu),
        "norma_R": norma,
        "potR_doble_ok": pot_ok,
        "potR_doble_corte": corte,
        "comprobaciones": corte + 3,
        "fallos": fallos,
    }


# --- Recoleccion base ---------------------------------------------------

def recolectar(primos, spf, N):
    datos = []
    for p in primos:
        if p < 5 or p > N:
            continue
        e3 = simbolo(3, p)
        n = p - e3
        T, minimal = orden(p, spf)
        s = valoracion_dos(n)
        u = n >> s
        chi6 = simbolo(6, p)
        es_periodo_u = potencia(M, u, p) == IDENTIDAD
        datos.append({
            "p": p,
            "n": n,
            "leg3": e3,
            "T": T,
            "minimal": minimal,
            "s": s,
            "u": u,
            "chi6": chi6,
            "v2T": valoracion_dos(T),
            "T_odd": T % 2 == 1,
            "esPeriodoU": es_periodo_u,
        })
    return datos


# --- Tramo A: media vuelta universal -----------------------------------

def auditar_universal(datos, N=UNIVERSAL_MAX):
    ok = 0
    imagenes = {-1: 0, 1: 0}
    fallos = []
    comprobaciones = 0
    for d in datos:
        if d["p"] > N:
            continue
        p = d["p"]
        n = d["n"]
        chi6 = d["chi6"]
        mitad = potencia(M, n // 2, p)
        if chi6 == 1:
            esperado = IDENTIDAD
        else:
            esperado = ((p - 1) % p, 0, 0, (p - 1) % p)
        comprobaciones += 1
        if mitad == esperado:
            ok += 1
            imagenes[chi6] += 1
        else:
            fallos.append(["media_vuelta", p, n, chi6, lista(mitad)])
    return {
        "N": N,
        "primos": ok + len(fallos),
        "media_vuelta_ok": ok,
        "imagen_mas_uno": imagenes[1],
        "imagen_menos_uno": imagenes[-1],
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


def lista(t):
    return [t[0], t[1], t[2], t[3]]


# --- Tramo B: criterio 2-adico -----------------------------------------

def auditar_criterio(datos, N=UNIVERSAL_MAX):
    ok = 0
    fallos = []
    comprobaciones = 0
    impar = 0
    par = 0
    for d in datos:
        if d["p"] > N:
            continue
        comprobaciones += 1
        if d["T_odd"] == d["esPeriodoU"]:
            ok += 1
        else:
            fallos.append(["criterio", d["p"], d["T"], d["u"],
                           d["T_odd"], d["esPeriodoU"]])
        if d["T_odd"]:
            impar += 1
        else:
            par += 1
    return {
        "N": N,
        "primos": ok + len(fallos),
        "criterio_ok": ok,
        "T_impar": impar,
        "T_par": par,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


# --- Tramo C: ley de capas ---------------------------------------------

def auditar_capas(datos, N=CAPAS_MAX):
    por_s = {}
    fallos = []
    comprobaciones = 0
    s1_ok = 0
    s1_total = 0
    for d in datos:
        if d["p"] > N:
            continue
        s = d["s"]
        c = por_s.get(s)
        if c is None:
            c = {"total": 0, "mas": 0, "menos": 0,
                 "impar_mas": 0, "impar_menos": 0, "impar": 0}
            por_s[s] = c
        c["total"] += 1
        if d["chi6"] == 1:
            c["mas"] += 1
            if d["T_odd"]:
                c["impar_mas"] += 1
                c["impar"] += 1
        else:
            c["menos"] += 1
            if d["T_odd"]:
                c["impar_menos"] += 1
                c["impar"] += 1
        comprobaciones += 1
        if d["chi6"] == -1:
            if d["v2T"] != s:
                fallos.append(["chi6_menos_v2T", d["p"], s, d["v2T"]])
        else:
            if d["v2T"] > s - 1:
                fallos.append(["chi6_mas_cota", d["p"], s, d["v2T"]])
        comprobaciones += 1
        if s == 1:
            s1_total += 1
            if d["T_odd"] == (d["chi6"] == 1):
                s1_ok += 1
            else:
                fallos.append(["s1_exacto", d["p"], d["chi6"],
                               d["T_odd"]])
    capas = []
    for s in sorted(por_s):
        c = por_s[s]
        prop = Fraction(c["impar"], c["total"])
        prop_mas = Fraction(c["impar_mas"], c["mas"]) if c["mas"] else None
        modelo = Fraction(1, 2 ** s)
        modelo_ref = Fraction(1, 2 ** (s - 1))
        capas.append({
            "s": s,
            "total": c["total"],
            "chi6_mas": c["mas"],
            "chi6_menos": c["menos"],
            "T_impar": c["impar"],
            "T_impar_en_mas": c["impar_mas"],
            "T_impar_en_menos": c["impar_menos"],
            "proporcion_impar": frac(prop),
            "proporcion_impar_en_mas": (
                frac(prop_mas) if prop_mas is not None else None),
            "modelo_2_menos_s": frac(modelo),
            "diferencia": frac(prop - modelo),
            "modelo_refinado_2_menos_s_menos_1": frac(modelo_ref),
            "diferencia_refinada": (
                frac(prop_mas - modelo_ref)
                if prop_mas is not None else None),
        })
    total = sum(c["total"] for c in por_s.values())
    impar = sum(c["impar"] for c in por_s.values())
    return {
        "N": N,
        "capas": capas,
        "s1_exacto_ok": s1_ok,
        "s1_total": s1_total,
        "total": total,
        "T_impar": impar,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


# --- Tramo D: distribucion 2-adica -------------------------------------

def auditar_distribucion(datos, N=CAPAS_MAX):
    hist = {}
    for d in datos:
        if d["p"] > N:
            continue
        j = d["v2T"]
        hist[j] = hist.get(j, 0) + 1
    total = sum(hist.values())
    jmax = max(hist) if hist else 0
    corte = max(MODELO_CORTE, jmax)
    tabla = []
    for j in range(corte + 1):
        obs = Fraction(hist.get(j, 0), total) if total else Fraction(0, 1)
        if j == 0:
            mod = Fraction(1, 3)
        else:
            mod = Fraction(2, 3) * Fraction(1, 2 ** j)
        tabla.append({
            "j": j,
            "cuenta": hist.get(j, 0),
            "proporcion": frac(obs),
            "modelo": frac(mod),
            "diferencia": frac(obs - mod),
        })
    # Identidad exacta del modelo: 1/3 + sum_{j=1}^{corte}(2/3)2^-j
    # + cola (2/3)2^-corte = 1.
    parcial = Fraction(1, 3) + sum(
        Fraction(2, 3) * Fraction(1, 2 ** j) for j in range(1, corte + 1))
    cola = Fraction(2, 3) * Fraction(1, 2 ** corte)
    modelo_cierra = (parcial + cola == 1)
    # Identidad de la ley de capas: sum_{s=1}^{corte} 4^-s
    # + cola 4^-corte / 3 = 1/3.
    parcial_capas = sum(Fraction(1, 4 ** s) for s in range(1, corte + 1))
    cola_capas = Fraction(1, 3) * Fraction(1, 4 ** corte)
    capas_cierran = (parcial_capas + cola_capas == Fraction(1, 3))
    fallos = []
    if not modelo_cierra:
        fallos.append(["modelo_no_cierra"])
    if not capas_cierran:
        fallos.append(["capas_no_cierran"])
    return {
        "N": N,
        "total": total,
        "jmax": jmax,
        "corte": corte,
        "tabla": tabla,
        "modelo_parcial": frac(parcial),
        "modelo_cola": frac(cola),
        "modelo_cierra": modelo_cierra,
        "capas_parcial": frac(parcial_capas),
        "capas_cola": frac(cola_capas),
        "capas_cierran": capas_cierran,
        "suma_observada_0": tabla[0]["proporcion"] if tabla else [0, 1],
        "comprobaciones": 2,
        "fallos": fallos,
    }


# --- Tramo E: contraste con los `decide` de Lean ------------------------

def auditar_lean(datos):
    indice = {d["p"]: d for d in datos}
    ok = 0
    fallos = []
    casos = []
    for p, T, s, chi6, u, n, t_odd in LEAN_CASOS:
        d = indice.get(p)
        casos.append({
            "p": p, "T": T, "s": s, "chi6": chi6, "u": u, "n": n,
            "T_impar": t_odd,
        })
        if d is None:
            fallos.append(["lean_falta", p])
            continue
        if (d["T"] == T and d["s"] == s and d["chi6"] == chi6
                and d["u"] == u and d["n"] == n
                and d["T_odd"] == t_odd
                and d["esPeriodoU"] == t_odd):
            ok += 1
        else:
            fallos.append(["lean_caso", p, T, s, chi6, u, n, t_odd,
                           lista((d["T"], d["s"], d["chi6"], d["u"],
                                  d["n"], d["T_odd"], d["esPeriodoU"]))])
    return {
        "casos": casos,
        "casos_ok": ok,
        "total": len(LEAN_CASOS),
        "comprobaciones": len(LEAN_CASOS),
        "fallos": fallos,
    }


# --- Composicion --------------------------------------------------------

def auditar():
    spf = menor_factor(CAPAS_MAX + 2)
    primos = criba(CAPAS_MAX + 2)
    datos = recolectar(primos, spf, CAPAS_MAX)
    estructura = auditar_estructura()
    universal = auditar_universal(datos)
    criterio = auditar_criterio(datos)
    capas = auditar_capas(datos)
    distribucion = auditar_distribucion(datos)
    lean = auditar_lean(datos)
    bloques = (estructura, universal, criterio, capas, distribucion, lean)
    comprobaciones = sum(b["comprobaciones"] for b in bloques)
    fallos = [f for b in bloques for f in b["fallos"]]
    return {
        "esquema": ESQUEMA,
        "estructura": estructura,
        "universal": universal,
        "criterio": criterio,
        "capas": capas,
        "distribucion": distribucion,
        "lean": lean,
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
    print(f"PARIDAD-2ADICA-H68: {ev['universal']['primos']} primos con "
          f"media vuelta exacta < {ev['universal']['N']}, "
          f"{ev['criterio']['T_impar']} de periodo impar, "
          f"{ev['capas']['total']} primos clasificados por capas < "
          f"{ev['capas']['N']}, "
          f"{ev['distribucion']['total']} en la distribucion, "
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
        raise SystemExit("PUBLICACION-H68: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H68}
    obj = {
        "esquema": "publicacion-h68-v1",
        "hito": "H68",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "paridad_2adica_h68": {
            "veredicto": ev["veredicto"],
            "R": ev["estructura"]["R"],
            "R_cuadrado": ev["estructura"]["R_cuadrado"],
            "dos_mu": ev["estructura"]["dos_mu"],
            "norma_R": ev["estructura"]["norma_R"],
            "potR_doble_ok": ev["estructura"]["potR_doble_ok"],
            "universal_N": ev["universal"]["N"],
            "universal_primos": ev["universal"]["primos"],
            "media_vuelta_ok": ev["universal"]["media_vuelta_ok"],
            "imagen_mas_uno": ev["universal"]["imagen_mas_uno"],
            "imagen_menos_uno": ev["universal"]["imagen_menos_uno"],
            "criterio_N": ev["criterio"]["N"],
            "criterio_ok": ev["criterio"]["criterio_ok"],
            "criterio_T_impar": ev["criterio"]["T_impar"],
            "criterio_T_par": ev["criterio"]["T_par"],
            "capas_N": ev["capas"]["N"],
            "capas_total": ev["capas"]["total"],
            "capas_T_impar": ev["capas"]["T_impar"],
            "s1_exacto_ok": ev["capas"]["s1_exacto_ok"],
            "s1_total": ev["capas"]["s1_total"],
            "capas": ev["capas"]["capas"],
            "distribucion_total": ev["distribucion"]["total"],
            "distribucion_jmax": ev["distribucion"]["jmax"],
            "distribucion_tabla": ev["distribucion"]["tabla"],
            "modelo_cierra": ev["distribucion"]["modelo_cierra"],
            "capas_cierran": ev["distribucion"]["capas_cierran"],
            "lean_casos": ev["lean"]["casos"],
            "lean_casos_ok": ev["lean"]["casos_ok"],
            "comprobaciones": ev["comprobaciones"],
            "leyes": [
                "R^2 = 2 M con R = [[1,3],[1,1]] y norma(R) = -2",
                "R^(2k) = 2^k mu^k para k = 0..12",
                "M^(n/2) = (6/p) I (mod p) para todo primo 5 <= p < 300000",
                "T_p impar sii M^u = I (mod p), con n = 2^s u y u impar",
                "(6/p) = -1 implica v_2(T_p) = s",
                "(6/p) = +1 implica v_2(T_p) <= s - 1",
                "en la capa s = 1: T_p impar sii (6/p) = +1",
                "ley refinada empirica: P(T_p impar | s, (6/p)=+1) = 2^(-(s-1))",
                "los 9 casos de Lean (5, 23, 19, 43, 11, 17, 7, 97, 73) coinciden",
                "el modelo P(v_2(T)=0)=1/3, P(v_2(T)=j)=(2/3)2^-j cierra a 1",
                "la suma de capas 4^-s cierra a 1/3 con cola 4^-S/3",
            ],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H68: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    """Audita `PUBLICACION_H68.json`: sello, conteos, archivos y payload."""
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H68.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h68-v1" or obj.get("hito") != "H68":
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
    bloque = obj.get("paridad_2adica_h68", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("universal_primos") != ev["universal"]["primos"]
            or bloque.get("media_vuelta_ok")
            != ev["universal"]["media_vuelta_ok"]
            or bloque.get("criterio_ok") != ev["criterio"]["criterio_ok"]
            or bloque.get("criterio_T_impar")
            != ev["criterio"]["T_impar"]
            or bloque.get("capas_total") != ev["capas"]["total"]
            or bloque.get("distribucion_total")
            != ev["distribucion"]["total"]
            or bloque.get("lean_casos_ok") != ev["lean"]["casos_ok"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]):
        print("RECHAZADO: el payload del H68 no coincide")
        return 1
    print(f"PUBLICACION-H68: OK ({conteos['modulos']} modulos, "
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
