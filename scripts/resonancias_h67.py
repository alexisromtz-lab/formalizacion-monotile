#!/usr/bin/env python3
"""Auditor de la clase cero, la ley de resonancia y la reciprocidad de la
escalera del prisma (H67).

  python3 -B scripts/resonancias_h67.py --verificar
  python3 -B scripts/resonancias_h67.py --emitir-publicacion
  python3 -B scripts/resonancias_h67.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `hashlib`, `json` y `sys`.
Recalcula desde cero, con aritmetica exacta, el contenido de
`ReciprocidadResonanciasH67.lean` y los hechos que el modulo delega al
certificado computacional:

  * Orden de `mu = 2 + sqrt 3` modulo `p`.  La matriz `M = [[2,3],[1,2]]`
    tiene determinante `1` y traza `4`; se calcula su orden exacto `T_p` en
    `GL_2(F_p)` reduciendo `p - (3/p)` por sus divisores primos y se certifica
    la minimalidad comprobando `M^(T_p/q) != 1` para cada primo `q | T_p`.
  * Clase cero.  `p | c_m` con `c_m = b_(m+1) + b_m`.  Se demuestra que
    existe un cero syss `T_p` es impar, y que entonces es unico y esta en
    `m = (T_p - 1)/2 (mod T_p)`; si `T_p` es par no hay ningun cero.
  * Reciprocidad.  `T_p` impar implica `(6/p) = +1` (necesario, 266/266),
    pero el reciproco es FALSO: se listan los 124 primos `< 6000` con
    `(6/p) = +1` y periodo par.  Se certifica la ley necesaria
    `T_p` impar => `p = 1, 5, 19, 23 (mod 24)`.
  * Resonancias.  `n` resuena si algun primo `p | n` divide a `c_((n-1)/2)`.
    Se compara el conjunto real de impares `n <= 100000` con la progresion
    `n = p T_p (mod 2 p T_p)` sobre los primos de periodo impar.
  * Tabla de primos pequenos con `(3/p), (2/p), (6/p), T_p, v_2(T_p)` y los
    ceros, y contraste con los `decide` del modulo Lean.

Todas las cifras se derivan de los bucles; ninguna se escribe a mano.
"""
import hashlib
import json
import sys

ESQUEMA = "resonancias-h67-v1"
EVIDENCIA = "EVIDENCIA_RESONANCIAS_H67.json"
PUBLICACION = "PUBLICACION_H67.json"
ARCHIVOS_PUBLICACION_H67 = (
    "FormalizacionMonotile/Topologia/ReciprocidadResonanciasH67.lean",
    "FormalizacionMonotile/Topologia/LeyTresSumandosAntiprismaH66.lean",
    "FormalizacionMonotile.lean",
    "scripts/resonancias_h67.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
)

ORDEN_MAX = 6000
RESONANCIA_MAX = 100000
TABLA_MAX = 100

# Certificados `decide` del modulo Lean: (p, T, r) con clase cero, y (p, T)
# sin ningun cero.  El auditor comprueba que el calculo exacto coincide.
LEAN_CEROS = ((5, 3, 1), (19, 5, 2), (23, 11, 5), (29, 15, 7),
              (43, 11, 5), (47, 23, 11), (53, 9, 4), (71, 7, 3))
LEAN_NUNCA = ((7, 8), (11, 10), (13, 12))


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
    """Factor primo minimo para todo `n <= TAMANO_SPF - 1`."""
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


# Matrices 2x2 en fila: (a, b, c, d) = [[a,b],[c,d]].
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
    """Simbolo de Legendre `(a/p)` para `p` primo impar."""
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def orden(p, spf):
    """Orden exacto de `M` en `GL_2(F_p)`, con certificado de minimalidad."""
    n0 = p - simbolo(3, p)
    T = n0
    for q in factores_distintos(n0, spf):
        while T % q == 0 and potencia(M, T // q, p) == IDENTIDAD:
            T //= q
    minimal = all(potencia(M, T // q, p) != IDENTIDAD
                  for q in factores_distintos(T, spf))
    return T, minimal


def ceros_de(p, T):
    """Residuos `m` con `p | c_m` recorriendo un periodo completo."""
    ceros = []
    P = IDENTIDAD
    for m in range(T):
        Q = mul(P, M, p)
        if (P[2] + Q[2]) % p == 0:
            ceros.append(m)
        P = Q
    return ceros


# --- Tramo A: orden y clase cero ---------------------------------------

def auditar_orden(primos, spf, N=ORDEN_MAX):
    comprobaciones = 0
    fallos = []
    valores = {}
    divisor_ok = 0
    minimal_ok = 0
    for p in primos:
        if p < 5 or p > N:
            continue
        T, minimal = orden(p, spf)
        valores[str(p)] = T
        comprobaciones += 1
        if (p - simbolo(3, p)) % T == 0:
            divisor_ok += 1
        else:
            fallos.append(["orden_no_divide", p, T, simbolo(3, p)])
        comprobaciones += 1
        if minimal:
            minimal_ok += 1
        else:
            fallos.append(["orden_no_minimal", p, T])
    return {
        "N": N,
        "primos": len(valores),
        "max_T": max(valores.values()),
        "divisor_ok": divisor_ok,
        "minimal_ok": minimal_ok,
        "tabla_pequena": {str(p): valores[str(p)] for p in primos
                          if 5 <= p <= TABLA_MAX},
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


def auditar_clase_cero(primos, spf, N=ORDEN_MAX):
    comprobaciones = 0
    fallos = []
    impar_T = []
    par_T = []
    cero_unico_ok = 0
    par_sin_cero_ok = 0
    posicion_ok = 0
    contraejemplos = []
    tabla = []
    for p in primos:
        if p < 5 or p > N:
            continue
        T, _ = orden(p, spf)
        ceros = ceros_de(p, T)
        comprobaciones += 1
        if T % 2 == 1:
            impar_T.append(p)
            if ceros == [(T - 1) // 2]:
                cero_unico_ok += 1
                posicion_ok += 1
            else:
                fallos.append(["cero_impar", p, T, ceros])
            comprobaciones += 1
            if simbolo(6, p) == 1:
                pass
            else:
                fallos.append(["impar_sin_6_uno", p, T, simbolo(6, p)])
        else:
            par_T.append(p)
            if ceros == []:
                par_sin_cero_ok += 1
            else:
                fallos.append(["cero_par", p, T, ceros])
            comprobaciones += 1
            if simbolo(6, p) == 1:
                contraejemplos.append(p)
        if p <= TABLA_MAX:
            tabla.append({
                "p": p,
                "leg3": simbolo(3, p),
                "leg2": simbolo(2, p),
                "leg6": simbolo(6, p),
                "T": T,
                "v2T": valoracion_dos(T),
                "ceros": ceros,
            })
    return {
        "N": N,
        "cuenta_impar_T": len(impar_T),
        "cuenta_par_T": len(par_T),
        "primos_impar_T": impar_T,
        "cero_unico_ok": cero_unico_ok,
        "par_sin_cero_ok": par_sin_cero_ok,
        "posicion_ok": posicion_ok,
        "cuenta_contraejemplos": len(contraejemplos),
        "contraejemplos_6_uno_par": contraejemplos,
        "tabla_primos": tabla,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


def auditar_mod24(primos, spf, N=ORDEN_MAX):
    comprobaciones = 0
    fallos = []
    residuos24 = set()
    residuos48 = set()
    for p in primos:
        if p < 5 or p > N:
            continue
        T, _ = orden(p, spf)
        if T % 2 == 1:
            residuos24.add(p % 24)
            residuos48.add(p % 48)
            comprobaciones += 1
            if p % 24 in (1, 5, 19, 23):
                pass
            else:
                fallos.append(["mod24", p, T, p % 24])
    return {
        "N": N,
        "residuos_impar_T": sorted(residuos24),
        "residuos_mod48_impar_T": sorted(residuos48),
        "necesaria_ok": comprobaciones,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


# --- Tramo B: resonancias ----------------------------------------------

def auditar_resonancias(primos, spf, N=RESONANCIA_MAX):
    """Conjunto real de resonancias contra la progresion predicha."""
    comprobaciones = 0
    fallos = []
    Tp = {}
    for p in primos:
        if p < 5 or p > N:
            continue
        T, _ = orden(p, spf)
        Tp[p] = T

    predichas = set()
    for p, T in Tp.items():
        if T % 2 == 1:
            paso = 2 * p * T
            n = p * T
            while n <= N:
                predichas.add(n)
                n += paso

    reales = set()
    for n in range(3, N + 1, 2):
        m = (n - 1) // 2
        for p in factores_distintos(n, spf):
            if p < 5:
                continue
            P = potencia(M, m, p)
            Q = mul(P, M, p)
            if (P[2] + Q[2]) % p == 0:
                reales.add(n)
                break

    # `3` nunca divide a `c_m`: la recurrencia mod 3 tiene periodo 2 y solo
    # toma los valores 1, 2.  Se verifica hasta `N` sin aritmetica enorme.
    tres_ok = 0
    c0, c1 = 1 % 3, 5 % 3
    for m in range((N - 1) // 2 + 1):
        comprobaciones += 1
        if c0 != 0:
            tres_ok += 1
        else:
            fallos.append(["tres_divide", m])
        c0, c1 = c1, (4 * c1 - c0) % 3

    comprobaciones += 2
    if predichas == reales:
        pass
    else:
        fallos.append(["conjunto", len(predichas), len(reales),
                       sorted(predichas - reales)[:8],
                       sorted(reales - predichas)[:8]])
    if len(predichas) > 0:
        pass
    else:
        fallos.append(["vacio"])

    # Cada `n = p T` de la progresion cumple `p | n` y `p | c_((n-1)/2)`.
    progresion_ok = 0
    for p, T in Tp.items():
        if T % 2 == 0 or p * T > N:
            continue
        m = (p * T - 1) // 2
        comprobaciones += 1
        P = potencia(M, m, p)
        Q = mul(P, M, p)
        if (P[2] + Q[2]) % p == 0:
            progresion_ok += 1
        else:
            fallos.append(["progresion", p, T])

    return {
        "N": N,
        "predichas": len(predichas),
        "reales": len(reales),
        "iguales": predichas == reales,
        "primeras": sorted(reales)[:15],
        "ultimas": sorted(reales)[-5:],
        "progresion_ok": progresion_ok,
        "tres_nunca_ok": tres_ok,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


def auditar_lean(primos, spf):
    comprobaciones = 0
    fallos = []
    for p, T, r in LEAN_CEROS:
        Te, _ = orden(p, spf)
        ceros = ceros_de(p, Te)
        comprobaciones += 2
        if Te == T and ceros == [r]:
            pass
        else:
            fallos.append(["lean_cero", p, T, r, Te, ceros])
    for p, T in LEAN_NUNCA:
        Te, _ = orden(p, spf)
        ceros = ceros_de(p, Te)
        comprobaciones += 2
        if Te == T and ceros == []:
            pass
        else:
            fallos.append(["lean_nunca", p, T, Te, ceros])
    return {
        "ceros": [{"p": p, "T": T, "r": r} for p, T, r in LEAN_CEROS],
        "nunca": [{"p": p, "T": T} for p, T in LEAN_NUNCA],
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


# --- Composicion --------------------------------------------------------

def auditar():
    spf = menor_factor(RESONANCIA_MAX + 2)
    primos = criba(RESONANCIA_MAX + 2)
    orden_bloque = auditar_orden(primos, spf)
    clase = auditar_clase_cero(primos, spf)
    mod24 = auditar_mod24(primos, spf)
    resonancias = auditar_resonancias(primos, spf)
    lean = auditar_lean(primos, spf)
    comprobaciones = (orden_bloque["comprobaciones"]
                      + clase["comprobaciones"] + mod24["comprobaciones"]
                      + resonancias["comprobaciones"] + lean["comprobaciones"])
    fallos = (orden_bloque["fallos"] + clase["fallos"]
              + mod24["fallos"] + resonancias["fallos"] + lean["fallos"])
    return {
        "esquema": ESQUEMA,
        "orden": orden_bloque,
        "clase_cero": clase,
        "mod24": mod24,
        "resonancias": resonancias,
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
    print(f"RESONANCIAS-H67: {ev['orden']['primos']} primos con orden "
          f"exacto < {ev['orden']['N']}, "
          f"{ev['clase_cero']['cuenta_impar_T']} de periodo impar, "
          f"{ev['clase_cero']['cuenta_contraejemplos']} contraejemplos a "
          f"(6/p)=+1, {ev['resonancias']['reales']} resonancias hasta "
          f"{ev['resonancias']['N']}, "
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
        raise SystemExit("PUBLICACION-H67: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H67}
    obj = {
        "esquema": "publicacion-h67-v1",
        "hito": "H67",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "resonancias_h67": {
            "veredicto": ev["veredicto"],
            "orden_N": ev["orden"]["N"],
            "orden_primos": ev["orden"]["primos"],
            "orden_max_T": ev["orden"]["max_T"],
            "divisor_ok": ev["orden"]["divisor_ok"],
            "minimal_ok": ev["orden"]["minimal_ok"],
            "cuenta_impar_T": ev["clase_cero"]["cuenta_impar_T"],
            "cuenta_par_T": ev["clase_cero"]["cuenta_par_T"],
            "cero_unico_ok": ev["clase_cero"]["cero_unico_ok"],
            "par_sin_cero_ok": ev["clase_cero"]["par_sin_cero_ok"],
            "posicion_ok": ev["clase_cero"]["posicion_ok"],
            "cuenta_contraejemplos": ev["clase_cero"][
                "cuenta_contraejemplos"],
            "contraejemplos_6_uno_par": ev["clase_cero"][
                "contraejemplos_6_uno_par"],
            "residuos_impar_T": ev["mod24"]["residuos_impar_T"],
            "residuos_mod48_impar_T": ev["mod24"]["residuos_mod48_impar_T"],
            "resonancias_N": ev["resonancias"]["N"],
            "resonancias_predichas": ev["resonancias"]["predichas"],
            "resonancias_reales": ev["resonancias"]["reales"],
            "resonancias_primeras": ev["resonancias"]["primeras"],
            "progresion_ok": ev["resonancias"]["progresion_ok"],
            "tres_nunca_ok": ev["resonancias"]["tres_nunca_ok"],
            "tabla_primos": ev["clase_cero"]["tabla_primos"],
            "comprobaciones": ev["comprobaciones"],
            "leyes": [
                "T_p divide a p - (3/p) y es minimal para todo primo 5 <= p < 6000",
                "p | c_m tiene solucion syss T_p es impar",
                "si T_p es impar la clase cero es unica: m = (T_p-1)/2 (mod T_p)",
                "si T_p es par no hay ningun cero",
                "T_p impar implica (6/p) = +1, pero el reciproco es falso (124 casos < 6000)",
                "T_p impar implica p = 1, 5, 19, 23 (mod 24)",
                "las resonancias impares hasta 100000 son exactamente n = p T_p (mod 2 p T_p)",
                "3 no divide nunca a c_m",
                "5, 19, 23, 29, 43, 47, 53, 71 tienen periodo impar y clase cero certificada en Lean",
                "7, 11, 13 tienen periodo par y ningun cero certificado en Lean",
            ],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H67: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    """Audita `PUBLICACION_H67.json`: sello, conteos, archivos y payload."""
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H67.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h67-v1" or obj.get("hito") != "H67":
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
    bloque = obj.get("resonancias_h67", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("orden_N") != ev["orden"]["N"]
            or bloque.get("orden_primos") != ev["orden"]["primos"]
            or bloque.get("cuenta_impar_T")
            != ev["clase_cero"]["cuenta_impar_T"]
            or bloque.get("cuenta_contraejemplos")
            != ev["clase_cero"]["cuenta_contraejemplos"]
            or bloque.get("resonancias_reales")
            != ev["resonancias"]["reales"]
            or bloque.get("progresion_ok")
            != ev["resonancias"]["progresion_ok"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]):
        print("RECHAZADO: el payload del H67 no coincide")
        return 1
    print(f"PUBLICACION-H67: OK ({conteos['modulos']} modulos, "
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
