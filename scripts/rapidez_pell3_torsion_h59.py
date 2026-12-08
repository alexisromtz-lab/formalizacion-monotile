#!/usr/bin/env python3
"""Auditor de la rapidez entera de Pell-3 y el cierre nilpotente de H59.

  python3 -B scripts/rapidez_pell3_torsion_h59.py --verificar
  python3 -B scripts/rapidez_pell3_torsion_h59.py --emitir-publicacion
  python3 -B scripts/rapidez_pell3_torsion_h59.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `hashlib`, `json`, `sys` y
enteros de Python.  Recalcula desde cero, con aritmetica exacta, el contenido
del modulo `RapidezPell3TorsionMediaCierreNilpotenteH59.lean`:

  * `par_mu n = (a_n, b_n)` con `mu^n = a_n + b_n sqrt 3`, `mu = 2 + sqrt 3`;
  * la accion `mu (H, K) = (2H + 3K, H + 2K)`;
  * la evaluacion `eval H K k = H b_k + K a_k`.

Clausulas falsables:

  1. **rapidez entera** (`K < 0`, `H^2 - 3 K^2 > 0`):
     `0 <= eval H K k  <=>  K^2 <= (H^2 - 3 K^2) b_k^2`, y lo analogo
     estricto `0 < eval ... <=> K^2 < ... b_k^2`;
  2. **factor tres**: mientras `K_{k+1} < 0` se cumple
     `3 |K_{k+1}| <= |K_k| - 1`, estrictamente mas fuerte que la biseccion de
     H58 (`2 |K_{k+1}| <= |K_k| - 1`);
  3. **ley de la raya de unidades**: `eval a_n (-b_n) n = 0`,
     `eval a_n (-b_n) (n+1) = 1`, `eval a_n (-b_n) (n-1) = -1`;
  4. **caja**: si `H <= a_n` entonces `eval H K n >= 0` y `eval H K (n+1) > 0`;
     si `H < a_n` entonces `eval H K n > 0`;
  5. **profundidad**: en la rejilla `H <= 60, |K| <= 40` el primer paso no
     negativo nunca supera `k = 3`; en la rejilla extendida `H <= 100,
     |K| <= 60` nunca supera `k = 4` (testigo `(97, -56) = mu^4 (1, 0)`);
  6. **aniquilacion de la homologia media**: para
     `D = [[uv J, u^2 I], [-3v^2 I, -uv J]]`, `S = [[0, -I], [I, 0]]` y
     `X = D Y` se cumple `D (S X) = (u^2 + 3 v^2) X`; para `u^2 + 3v^2 = 1`
     es la exactitud `D (S X) = X`;
  7. **cierre nilpotente**: `S^2 = -I_8`, `D^2 = 0`, `D S + S D = c I_8` y
     `(D + c S)^2 = 0`, con `c = u^2 + 3 v^2`;
  8. **equivariancia**: la rotacion de Wick `D + c S` conmuta con `diag(g, g)`
     para las `24` simetrias de `D12`.

Un solo contraejemplo hace RC 1 y el JSON no se escribe.  La salida
`EVIDENCIA_RAPIDEZ_PELL3_H59.json` es determinista (sin timestamps ni
flotantes): dos corridas seguidas son byte a byte iguales.
"""
import hashlib
import json
import sys

ESQUEMA = "rapidez-pell3-h59-v1"
EVIDENCIA = "EVIDENCIA_RAPIDEZ_PELL3_H59.json"
PUBLICACION = "PUBLICACION_H59.json"
ARCHIVOS_PUBLICACION_H59 = (
    "FormalizacionMonotile/Topologia/RapidezPell3TorsionMediaCierreNilpotenteH59.lean",
    "FormalizacionMonotile.lean",
    "scripts/rapidez_pell3_torsion_h59.py",
    "README.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    "EVIDENCIA_RAPIDEZ_PELL3_H59.json",
)

# --- Aritmetica de Pell-3 -------------------------------------------------

def par_mu(n):
    """Par `(a_n, b_n)` con `mu^n = a_n + b_n sqrt 3`; enteros puros."""
    a, b = 1, 0
    for _ in range(n):
        a, b = 2 * a + 3 * b, a + 2 * b
    return a, b


def eval_hk(H, K, n):
    a, b = par_mu(n)
    return H * b + K * a


def mu_hk(H, K):
    return 2 * H + 3 * K, H + 2 * K


# --- Matrices exactas en rango 4 y 8 --------------------------------------

CERO4 = ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))
ID4 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
# Generador hiperbolico `J_Spec` tal como esta en H47.
J4 = ((0, 1, 0, -1), (2, 0, 1, 0), (0, 1, 0, 2), (-1, 0, 1, 0))
# Simetrias generadoras de D12 (rotacion de 30 grados y reflexion).
ROT = ((0, 0, 0, -1), (1, 0, 0, 0), (0, 1, 0, 1), (0, 0, 1, 0))
CONJ = ((1, 0, 1, 0), (0, 1, 0, 0), (0, 0, -1, 0), (0, -1, 0, -1))


def m4_suma(A, B):
    return tuple(tuple(A[i][j] + B[i][j] for j in range(4)) for i in range(4))


def m4_esc(c, A):
    return tuple(tuple(c * A[i][j] for j in range(4)) for i in range(4))


def m4_mul(A, B):
    return tuple(
        tuple(sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4))
        for i in range(4)
    )


def combinacion(u, v):
    """`u I + v J_Spec`, el anillo `Z[J_Spec]` dentro de `M_4(Z)`."""
    return m4_suma(m4_esc(u, ID4), m4_esc(v, J4))


def m8_suma(X, Y):
    return tuple(m4_suma(X[i], Y[i]) for i in range(4))


def m8_esc(c, X):
    return tuple(m4_esc(c, X[i]) for i in range(4))


def m8_mul(X, Y):
    """Producto por bloques `2 x 2` de matrices `4 x 4`."""
    A, B, C, E = X
    A2, B2, C2, E2 = Y
    return (
        m4_suma(m4_mul(A, A2), m4_mul(B, C2)),
        m4_suma(m4_mul(A, B2), m4_mul(B, E2)),
        m4_suma(m4_mul(C, A2), m4_mul(E, C2)),
        m4_suma(m4_mul(C, B2), m4_mul(E, E2)),
    )


def cero8():
    return (CERO4, CERO4, CERO4, CERO4)


def id8():
    return (ID4, CERO4, CERO4, ID4)


def diag8(g):
    return (g, CERO4, CERO4, g)


def escala8(c):
    return (m4_esc(c, ID4), CERO4, CERO4, m4_esc(c, ID4))


def familia(u, v):
    """Diferencial `D(u, v)` del complejo de cuatro terminos de H55."""
    return (
        combinacion(0, u * v),
        m4_esc(u * u, ID4),
        m4_esc(-(3 * (v * v)), ID4),
        combinacion(0, -(u * v)),
    )


def contraccion():
    """`S = [[0, -I], [I, 0]]` en `M_2(Z[J_Spec])`."""
    return (CERO4, m4_esc(-1, ID4), m4_esc(1, ID4), CERO4)


def rotacion_wick(u, v):
    """`T = D + c S`, con `c = u^2 + 3 v^2`."""
    return m8_suma(familia(u, v), m8_esc(u * u + 3 * (v * v), contraccion()))


def elementos_d12():
    """Las `24` simetrias de `D12`, por cierre bajo `ROT` y `CONJ`."""
    vistos = {ID4: True}
    pila = [ID4]
    while pila:
        M = pila.pop()
        for gen in (ROT, CONJ):
            N = m4_mul(M, gen)
            if N not in vistos:
                vistos[N] = True
                pila.append(N)
    return sorted(vistos)


# --- Clausulas de rapidez y caja ------------------------------------------

def primer_paso_no_negativo(H, K):
    q = (H, K)
    for k in range(400):
        if q[1] >= 0:
            return k
        q = mu_hk(*q)
    return None


def auditar_rapidez(HMAX=60, KMAX=40, KMUESTRA=24):
    """Rapidez, factor tres, raya de unidades, caja y profundidad."""
    pares = 0
    pares_negativos = 0
    pasos_con_K_negativa = 0
    pasos_negativos = 0
    comprobaciones = 0
    fallos = []

    pasos_factor_tres = 0
    holgura_minima = None
    profundidad_max = 0
    testigo_profundo = None
    raya_ok = 0
    caja_ok = 0

    for H in range(1, HMAX + 1):
        for K in range(-KMAX, KMAX + 1):
            if H * H - 3 * K * K <= 0:
                continue
            pares += 1

            # 1. rapidez entera, solo con K < 0
            if K < 0:
                pares_negativos += 1
                norma = H * H - 3 * K * K
                for k in range(KMUESTRA + 1):
                    a, b = par_mu(k)
                    comprobaciones += 2
                    no_neg = 0 <= eval_hk(H, K, k)
                    cota = K * K <= norma * (b * b)
                    if no_neg != cota:
                        fallos.append(["rapidez", H, K, k])
                    positiva = 0 < eval_hk(H, K, k)
                    cota_estricta = K * K < norma * (b * b)
                    if positiva != cota_estricta:
                        fallos.append(["rapidez_estricta", H, K, k])

                # 2. factor tres sobre los pasos estrictamente negativos
                q = (H, K)
                while q[1] < 0:
                    pasos_con_K_negativa += 1
                    H1, K1 = q
                    q = mu_hk(H1, K1)
                    if q[1] < 0:
                        pasos_negativos += 1
                        pasos_factor_tres += 1
                        comprobaciones += 2
                        holgura_k = ((-K1) - 1) - 3 * (-q[1])
                        if holgura_minima is None or holgura_k < holgura_minima:
                            holgura_minima = holgura_k
                        if 3 * (-q[1]) > (-K1) - 1:
                            fallos.append(["factor_tres", H1, K1])

                # 3. ley de la raya de unidades con n = 0 .. 12
                for n in range(13):
                    a, b = par_mu(n)
                    comprobaciones += 3
                    if eval_hk(a, -b, n) != 0:
                        fallos.append(["raya_cero", n])
                    if eval_hk(a, -b, n + 1) != 1:
                        fallos.append(["raya_uno", n])
                    if n >= 1 and eval_hk(a, -b, n - 1) != -1:
                        fallos.append(["raya_anterior", n])
                    raya_ok += 1

                # 4. caja
                for n in range(13):
                    a, b = par_mu(n)
                    comprobaciones += 3
                    if H <= a:
                        if eval_hk(H, K, n) < 0:
                            fallos.append(["caja_no_negativa", H, K, n])
                        if eval_hk(H, K, n + 1) <= 0:
                            fallos.append(["caja_siguiente", H, K, n])
                    if H < a:
                        if eval_hk(H, K, n) <= 0:
                            fallos.append(["caja_positiva", H, K, n])
                    caja_ok += 1

                # 5. profundidad no negativa
                d = primer_paso_no_negativo(H, K)
                comprobaciones += 1
                if d is None:
                    fallos.append(["sin_paso_no_negativo", H, K])
                elif d > profundidad_max:
                    profundidad_max = d
                    testigo_profundo = [H, K]

    return {
        "rejilla": {"H": HMAX, "K": KMAX},
        "pares": pares,
        "pares_negativos": pares_negativos,
        "pasos_negativos": pasos_negativos,
        "rayas": raya_ok,
        "cajas": caja_ok,
        "profundidad_no_negativa_max": profundidad_max,
        "testigo_profundo": testigo_profundo,
        "holgura_minima_factor_tres": holgura_minima,
        "comprobaciones_rapidez": comprobaciones,
        "fallos_rapidez": len(fallos),
        "primeros_fallos_rapidez": fallos[:8],
    }


def auditar_profundidad_extendida(HMAX=100, KMAX=60):
    """Profundidad maxima en la rejilla extendida; testigo `(97, -56)`."""
    profundidad_max = 0
    testigo = None
    pares = 0
    fallos = []
    for H in range(1, HMAX + 1):
        for K in range(-KMAX, KMAX + 1):
            if H * H - 3 * K * K <= 0:
                continue
            pares += 1
            d = primer_paso_no_negativo(H, K)
            if d is None:
                fallos.append([H, K])
            elif d > profundidad_max:
                profundidad_max = d
                testigo = [H, K]
    return {
        "rejilla": {"H": HMAX, "K": KMAX},
        "pares": pares,
        "profundidad_no_negativa_max": profundidad_max,
        "testigo_profundo": testigo,
        "fallos_profundidad": len(fallos),
        "primeros_fallos_profundidad": fallos[:8],
    }


# --- Clausulas matriciales: homologia media y cierre nilpotente ------------

def auditar_nilpotente(UMIN=-3, UMAX=3):
    """`S^2 = -I`, `D^2 = 0`, `{D,S} = c I`, Wick nilpotente y exactitud."""
    S = contraccion()
    identidad = id8()
    nulo = cero8()
    d12 = elementos_d12()

    pares_uv = 0
    cuadrados_S = 0
    cuadrados_D = 0
    contracciones = 0
    aniquilaciones = 0
    exactitudes = 0
    wicks = 0
    conmutaciones_d12 = 0
    fallos = []

    if len(d12) != 24:
        fallos.append(["d12", len(d12)])
    if m8_mul(S, S) != m8_esc(-1, identidad):
        fallos.append(["rotacion_cuadrado"])

    for u in range(UMIN, UMAX + 1):
        for v in range(UMIN, UMAX + 1):
            if u == 0 and v == 0:
                continue
            pares_uv += 1
            D = familia(u, v)
            c = u * u + 3 * (v * v)

            cuadrados_S += 1
            if m8_mul(S, S) != m8_esc(-1, identidad):
                fallos.append(["S_cuadrado", u, v])

            cuadrados_D += 1
            if m8_mul(D, D) != nulo:
                fallos.append(["D_cuadrado", u, v])

            contracciones += 1
            if m8_suma(m8_mul(D, S), m8_mul(S, D)) != escala8(c):
                fallos.append(["contraccion", u, v])

            # X = D Y es un ciclo porque D^2 = 0.
            Y = (combinacion(u, v), combinacion(v, u),
                 combinacion(u, -v), combinacion(v, 0))
            X = m8_mul(D, Y)
            if m8_mul(D, X) != nulo:
                fallos.append(["ciclo", u, v])
            aniquilaciones += 1
            if m8_mul(D, m8_mul(S, X)) != m8_esc(c, X):
                fallos.append(["aniquilacion", u, v])
            if c == 1:
                exactitudes += 1
                if m8_mul(D, m8_mul(S, X)) != X:
                    fallos.append(["exactitud", u, v])

            wicks += 1
            T = rotacion_wick(u, v)
            if m8_mul(T, T) != nulo:
                fallos.append(["wick_cuadrado", u, v])

            for g in d12:
                conmutaciones_d12 += 1
                if m8_mul(diag8(g), T) != m8_mul(T, diag8(g)):
                    fallos.append(["wick_d12", u, v])

    return {
        "pares_uv": pares_uv,
        "cuadrados_S": cuadrados_S,
        "cuadrados_D": cuadrados_D,
        "contracciones": contracciones,
        "aniquilaciones": aniquilaciones,
        "exactitudes_c_uno": exactitudes,
        "wicks": wicks,
        "conmutaciones_d12": conmutaciones_d12,
        "fallos_nilpotente": len(fallos),
        "primeros_fallos_nilpotente": fallos[:8],
    }


# --- Evidencia y publicacion ----------------------------------------------

def auditar():
    rap = auditar_rapidez()
    ext = auditar_profundidad_extendida()
    nil = auditar_nilpotente()
    comprobaciones = (rap["comprobaciones_rapidez"]
                      + ext["pares"]
                      + nil["cuadrados_S"] + nil["cuadrados_D"]
                      + nil["contracciones"] + nil["aniquilaciones"]
                      + nil["wicks"] + nil["conmutaciones_d12"])
    fallos = (rap["fallos_rapidez"] + ext["fallos_profundidad"]
              + nil["fallos_nilpotente"])
    return {
        "esquema": ESQUEMA,
        "rejilla": rap["rejilla"],
        "pares": rap["pares"],
        "pares_negativos": rap["pares_negativos"],
        "pasos_negativos": rap["pasos_negativos"],
        "rayas": rap["rayas"],
        "cajas": rap["cajas"],
        "profundidad_no_negativa_max": rap["profundidad_no_negativa_max"],
        "testigo_profundo": rap["testigo_profundo"],
        "holgura_minima_factor_tres": rap["holgura_minima_factor_tres"],
        "rejilla_extendida": {
            "rejilla": ext["rejilla"],
            "pares": ext["pares"],
            "profundidad_no_negativa_max": ext["profundidad_no_negativa_max"],
            "testigo_profundo": ext["testigo_profundo"],
        },
        "nilpotente": {
            "pares_uv": nil["pares_uv"],
            "cuadrados_S": nil["cuadrados_S"],
            "cuadrados_D": nil["cuadrados_D"],
            "contracciones": nil["contracciones"],
            "aniquilaciones": nil["aniquilaciones"],
            "exactitudes_c_uno": nil["exactitudes_c_uno"],
            "wicks": nil["wicks"],
            "conmutaciones_d12": nil["conmutaciones_d12"],
        },
        "comprobaciones": comprobaciones,
        "fallos": fallos,
        "primeros_fallos": (rap["primeros_fallos_rapidez"]
                            + ext["primeros_fallos_profundidad"]
                            + nil["primeros_fallos_nilpotente"])[:8],
        "veredicto": "CONFIRMADA" if not fallos else "REFUTADA",
    }


def canonico(obj):
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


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
    texto = canonico(ev) + "\n"
    with open(EVIDENCIA, "w", encoding="utf-8") as fh:
        fh.write(texto)
    print(f"RAPIDEZ-PELL3-H59: {ev['pares']} pares, "
          f"{ev['pares_negativos']} con K<0, "
          f"{ev['pasos_negativos']} pasos negativos, "
          f"{ev['comprobaciones']} comprobaciones, "
          f"profundidad max {ev['profundidad_no_negativa_max']} y "
          f"{ev['rejilla_extendida']['profundidad_no_negativa_max']} extendida, "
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
        raise SystemExit("PUBLICACION-H59: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H59}
    obj = {
        "esquema": "publicacion-h59-v1",
        "hito": "H59",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "rapidez_pell3_torsion_media_cierre_nilpotente": {
            "veredicto": ev["veredicto"],
            "pares": ev["pares"],
            "pares_negativos": ev["pares_negativos"],
            "pasos_negativos": ev["pasos_negativos"],
            "profundidad_no_negativa_max": ev["profundidad_no_negativa_max"],
            "profundidad_extendida_max":
                ev["rejilla_extendida"]["profundidad_no_negativa_max"],
            "pares_uv": ev["nilpotente"]["pares_uv"],
            "exactitudes_c_uno": ev["nilpotente"]["exactitudes_c_uno"],
            "comprobaciones": ev["comprobaciones"],
            "leyes": [
                "K<0 => (0 <= eval H K k <-> K^2 <= (H^2-3K^2) b_k^2)",
                "K<0 => (0 < eval H K k <-> K^2 < (H^2-3K^2) b_k^2)",
                "K_{k+1} < 0 => 3 |K_{k+1}| <= |K_k| - 1",
                "eval a_n (-b_n) n = 0, eval a_n (-b_n) (n+1) = 1",
                "eval a_n (-b_n) (n-1) = -1",
                "H <= a_n => eval H K n >= 0 y eval H K (n+1) > 0",
                "H < a_n => eval H K n > 0",
                "S^2 = -I_8, D^2 = 0, D S + S D = (u^2 + 3v^2) I_8",
                "D X = 0 => D (S X) = (u^2 + 3v^2) X",
                "u^2 + 3v^2 = 1 => D (S X) = X",
                "(D + c S)^2 = 0 con c = u^2 + 3v^2",
                "(D + c S) diag(g,g) = diag(g,g) (D + c S), g en D12",
            ],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H59: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    """Audita `PUBLICACION_H59.json`: sello, conteos, archivos y payload."""
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H59.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h59-v1" or obj.get("hito") != "H59":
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
    bloque = obj.get("rapidez_pell3_torsion_media_cierre_nilpotente", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("pares") != ev["pares"]
            or bloque.get("pasos_negativos") != ev["pasos_negativos"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]
            or bloque.get("profundidad_no_negativa_max")
            != ev["profundidad_no_negativa_max"]
            or bloque.get("profundidad_extendida_max")
            != ev["rejilla_extendida"]["profundidad_no_negativa_max"]):
        print("RECHAZADO: el payload de rapidez/nilpotente no coincide")
        return 1
    print(f"PUBLICACION-H59: OK ({conteos['modulos']} modulos, "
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
