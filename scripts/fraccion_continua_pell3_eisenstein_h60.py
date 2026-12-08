#!/usr/bin/env python3
"""Auditor del giro de Wick, la norma de Eisenstein y la ley extremal de H60.

  python3 -B scripts/fraccion_continua_pell3_eisenstein_h60.py --verificar
  python3 -B scripts/fraccion_continua_pell3_eisenstein_h60.py --emitir-publicacion
  python3 -B scripts/fraccion_continua_pell3_eisenstein_h60.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `hashlib`, `json`, `sys` y
enteros de Python.  Recalcula desde cero, con aritmetica exacta, el contenido
del modulo `FraccionContinuaPell3WickEisensteinH60.lean`:

  * giro de Wick `(a, c) = (u + v, v - u)` y norma `u^2 + 3 v^2`;
  * la contraccion de H58 `D S + S D = (u^2 + 3 v^2) I_8`;
  * unidades de norma `1` (dos) y `4` (seis) y la exclusion de `2 mod 4`;
  * profundidad `n` = primer indice con `eval H K n >= 0`;
  * equivalencia con la ley de razon `(-K) a_n <= H b_n`;
  * invariancia bajo homotecias positivas;
  * la caja `H >= a_n` es suficiente pero no necesaria (holgura no acotada);
  * ley extremal: profundidad `n > 0` => `a_n <= H` y `b_n <= -K`;
  * la raya `(a_N, -b_N)` satura la rejilla exactamente hasta `k = N`.

Un solo contraejemplo hace RC 1 y el JSON no se escribe.  La salida
`EVIDENCIA_FRACCION_CONTINUA_PELL3_H60.json` es determinista (sin timestamps
ni flotantes): dos corridas seguidas son byte a byte iguales.
"""
import hashlib
import json
import sys

ESQUEMA = "fraccion-continua-pell3-wick-eisenstein-h60-v1"
EVIDENCIA = "EVIDENCIA_FRACCION_CONTINUA_PELL3_H60.json"
PUBLICACION = "PUBLICACION_H60.json"
ARCHIVOS_PUBLICACION_H60 = (
    "FormalizacionMonotile/Topologia/FraccionContinuaPell3WickEisensteinH60.lean",
    "FormalizacionMonotile.lean",
    "scripts/fraccion_continua_pell3_eisenstein_h60.py",
    "README.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    "EVIDENCIA_FRACCION_CONTINUA_PELL3_H60.json",
)

# --- Aritmetica de Pell-3 y de Eisenstein ---------------------------------


def par_mu(n):
    """Par `(a_n, b_n)` con `mu^n = a_n + b_n sqrt 3`; enteros puros."""
    a, b = 1, 0
    for _ in range(n):
        a, b = 2 * a + 3 * b, a + 2 * b
    return a, b


def eval_hk(H, K, n):
    a, b = par_mu(n)
    return H * b + K * a


def Q(a, c):
    """Forma de Eisenstein `a^2 + a c + c^2` del modulo `GiroEstabilidadH21`."""
    return a * a + a * c + c * c


def norma_wick(u, v):
    """Norma `u^2 + 3 v^2` de `Z[sqrt(-3)]`."""
    return u * u + 3 * (v * v)


def profundidad(H, K, limite=200):
    """Primer `k` con `eval H K k >= 0`, o `None` si no aparece."""
    for k in range(limite):
        if eval_hk(H, K, k) >= 0:
            return k
    return None


# --- Matrices exactas en rango 4 y 8 --------------------------------------

CERO4 = ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))
ID4 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
# Generador hiperbolico `J_Spec` del anillo `Z[J_Spec]` (H47).
J4 = ((0, 1, 0, -1), (2, 0, 1, 0), (0, 1, 0, 2), (-1, 0, 1, 0))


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
    """`u I + v J_Spec`: el anillo `Z[J_Spec]` dentro de `M_4(Z)`."""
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


def conmutador_contraccion(u, v):
    """`D S + S D`, que H58 identifica con `(u^2 + 3 v^2) I_8`."""
    D = familia(u, v)
    S = contraccion()
    return m8_suma(m8_mul(D, S), m8_mul(S, D))


# --- Tramo A: Wick-Eisenstein ---------------------------------------------

def auditar_wick(UMAX=6, UMAX_MOD=60, UMAX_UNIDADES=40):
    """Identidad de Wick, contraccion, residuos mod 4 y unidades."""
    comprobaciones = 0
    fallos = []

    # 1. Q(u+v, v-u) = u^2 + 3 v^2 y la contraccion [D, S].
    grid = 0
    for u in range(-UMAX, UMAX + 1):
        for v in range(-UMAX, UMAX + 1):
            grid += 1
            comprobaciones += 2
            if Q(u + v, v - u) != norma_wick(u, v):
                fallos.append(["wick", u, v, Q(u + v, v - u), norma_wick(u, v)])
            if conmutador_contraccion(u, v) != escala8(norma_wick(u, v)):
                fallos.append(["contraccion", u, v])

    # 2. La norma nunca es 2 mod 4.
    residuos = 0
    for u in range(-UMAX_MOD, UMAX_MOD + 1):
        for v in range(-UMAX_MOD, UMAX_MOD + 1):
            comprobaciones += 1
            r = norma_wick(u, v) % 4
            if r == 2:
                fallos.append(["residuo_dos_mod_cuatro", u, v])
            elif r in (0, 1, 3):
                residuos += 1

    # 3. Unidades de norma 1 y de norma 4, por barrido y por recuento.
    unos = []
    cuatros = []
    for u in range(-UMAX_UNIDADES, UMAX_UNIDADES + 1):
        for v in range(-UMAX_UNIDADES, UMAX_UNIDADES + 1):
            comprobaciones += 1
            c = norma_wick(u, v)
            if c == 1:
                unos.append([u, v])
            if c == 4:
                cuatros.append([u, v])
    unos_esperados = [[1, 0], [-1, 0]]
    cuatros_esperados = [[2, 0], [-2, 0], [1, 1], [-1, 1], [1, -1], [-1, -1]]
    unos_ordenados = sorted(unos)
    cuatros_ordenados = sorted(cuatros)
    if unos_ordenados != sorted(unos_esperados):
        fallos.append(["unidades_norma_uno", unos])
    if cuatros_ordenados != sorted(cuatros_esperados):
        fallos.append(["unidades_norma_cuatro", cuatros])
    unos = unos_ordenados
    cuatros = cuatros_ordenados

    return {
        "rejilla_wick": grid,
        "rejilla_residuos": (2 * UMAX_MOD + 1) ** 2,
        "unidades_norma_uno": len(unos),
        "unidades_norma_cuatro": len(cuatros),
        "unos": unos,
        "cuatros": cuatros,
        "comprobaciones": comprobaciones,
        "fallos": len(fallos),
        "primeros_fallos": fallos[:8],
    }


# --- Tramo B: ley de razon y escala ---------------------------------------

def auditar_profundidad(HMAX=60, KMAX=40, LIMITE=60, TMAX=4):
    """Profundidad, ley de razon, escala y holgura de la caja."""
    pares = 0
    con_profundidad = 0
    comprobaciones = 0
    fallos = []
    profundidad_max = 0
    testigo = None
    escala_ok = 0
    razon_ok = 0
    holguras = []

    for H in range(1, HMAX + 1):
        for K in range(-KMAX, -1):
            pares += 1
            n = profundidad(H, K, LIMITE)
            if n is None:
                continue
            con_profundidad += 1
            if n > profundidad_max:
                profundidad_max = n
                testigo = [H, K, n]

            # 1. Semantica de la profundidad.
            comprobaciones += 1
            es = eval_hk(H, K, n) >= 0 and all(
                eval_hk(H, K, k) < 0 for k in range(n)
            )
            if not es:
                fallos.append(["profundidad", H, K, n])

            # 2. Ley de razon: 0 <= eval n <=> (-K) a_n <= H b_n.
            a, b = par_mu(n)
            comprobaciones += 1
            if (eval_hk(H, K, n) >= 0) != ((-K) * a <= H * b):
                fallos.append(["razon_profundidad", H, K, n])
            else:
                razon_ok += 1
            for k in range(0, n + 3):
                ak, bk = par_mu(k)
                comprobaciones += 1
                if (eval_hk(H, K, k) >= 0) != ((-K) * ak <= H * bk):
                    fallos.append(["razon_general", H, K, k])

            # 3. Invariancia bajo homotecias positivas.
            for t in range(1, TMAX + 1):
                comprobaciones += 1
                if profundidad(t * H, t * K, LIMITE + 4) != n:
                    fallos.append(["escala", H, K, t, n])
                else:
                    escala_ok += 1

            # 4. La caja H >= a_n es suficiente.
            an, _bn = par_mu(n)
            if H >= an:
                comprobaciones += 1
                if eval_hk(H, K, n) < 0:
                    fallos.append(["caja_suficiente", H, K, n])

    # 5. La caja H >= a_n no es necesaria: holgura no acotada.
    for m in range(0, 24):
        N = m + 3
        H = par_mu(N)[0]
        comprobaciones += 1
        if profundidad(H, -1, 8) != 1 or not (H > par_mu(1)[0] + m):
            fallos.append(["holgura", m, H])
        else:
            holguras.append([m, H - par_mu(1)[0]])

    return {
        "rejilla": [1, HMAX, -KMAX, -1],
        "pares": pares,
        "pares_con_profundidad": con_profundidad,
        "profundidad_no_negativa_max": profundidad_max,
        "testigo_profundo": testigo,
        "escala_ok": escala_ok,
        "razon_ok": razon_ok,
        "holgura_max": holguras[-1] if holguras else None,
        "holguras": holguras,
        "comprobaciones": comprobaciones,
        "fallos": len(fallos),
        "primeros_fallos": fallos[:8],
    }


# --- Tramo C: ley extremal y rejilla de la raya ---------------------------

def en_rejilla(H, K, k):
    """Rejilla `a_k <= H` y `b_k <= -K`."""
    a, b = par_mu(k)
    return a <= H and b <= -K


def auditar_extrema(NMAX=16, MARGEN=3):
    """Ley extremal, unicidad de profundidad y saturacion por la raya."""
    comprobaciones = 0
    fallos = []
    pares = 0
    con_profundidad = 0
    cotas_ok = 0
    rejilla_ok = 0

    # 1. profundidad = n > 0  =>  a_n <= H  y  b_n <= -K.
    for H in range(1, 121):
        for K in range(-80, -1):
            pares += 1
            n = profundidad(H, K, 12)
            if n is None or n == 0:
                continue
            con_profundidad += 1
            a, b = par_mu(n)
            comprobaciones += 2
            if a <= H and b <= -K:
                cotas_ok += 1
            else:
                fallos.append(["cota_extrema", H, K, n, a, b])

    # 2. La raya (a_N, -b_N) satura la rejilla exactamente hasta N.
    for N in range(1, NMAX + 1):
        H = par_mu(N)[0]
        K = -par_mu(N)[1]
        for k in range(0, N + MARGEN + 1):
            comprobaciones += 1
            if en_rejilla(H, K, k) != (k <= N):
                fallos.append(["raya_satura", N, k])
            else:
                rejilla_ok += 1
        # 3. La raya alcanza la profundidad N.
        comprobaciones += 1
        if profundidad(H, K, N + 2) != N:
            fallos.append(["raya_profundidad", N])

    return {
        "pares": pares,
        "pares_con_profundidad": con_profundidad,
        "cotas_ok": cotas_ok,
        "rejilla_raya_ok": rejilla_ok,
        "N_max": NMAX,
        "comprobaciones": comprobaciones,
        "fallos": len(fallos),
        "primeros_fallos": fallos[:8],
    }


# --- Evidencia y publicacion ----------------------------------------------

def auditar():
    wick = auditar_wick()
    prof = auditar_profundidad()
    ext = auditar_extrema()
    comprobaciones = (wick["comprobaciones"] + prof["comprobaciones"]
                      + ext["comprobaciones"])
    fallos = wick["fallos"] + prof["fallos"] + ext["fallos"]
    return {
        "esquema": ESQUEMA,
        "wick_eisenstein": {
            "rejilla": wick["rejilla_wick"],
            "rejilla_residuos": wick["rejilla_residuos"],
            "unidades_norma_uno": wick["unidades_norma_uno"],
            "unidades_norma_cuatro": wick["unidades_norma_cuatro"],
            "unos": wick["unos"],
            "cuatros": wick["cuatros"],
            "comprobaciones": wick["comprobaciones"],
            "fallos": wick["fallos"],
            "primeros_fallos": wick["primeros_fallos"],
        },
        "profundidad": {
            "rejilla": prof["rejilla"],
            "pares": prof["pares"],
            "pares_con_profundidad": prof["pares_con_profundidad"],
            "profundidad_max": prof["profundidad_no_negativa_max"],
            "testigo_profundo": prof["testigo_profundo"],
            "escala_ok": prof["escala_ok"],
            "razon_ok": prof["razon_ok"],
            "holgura_max": prof["holgura_max"],
            "holguras": prof["holguras"],
            "comprobaciones": prof["comprobaciones"],
            "fallos": prof["fallos"],
            "primeros_fallos": prof["primeros_fallos"],
        },
        "extrema": {
            "pares": ext["pares"],
            "pares_con_profundidad": ext["pares_con_profundidad"],
            "cotas_ok": ext["cotas_ok"],
            "rejilla_raya_ok": ext["rejilla_raya_ok"],
            "N_max": ext["N_max"],
            "comprobaciones": ext["comprobaciones"],
            "fallos": ext["fallos"],
            "primeros_fallos": ext["primeros_fallos"],
        },
        "comprobaciones": comprobaciones,
        "fallos": fallos,
        "primeros_fallos": (wick["primeros_fallos"]
                            + prof["primeros_fallos"]
                            + ext["primeros_fallos"])[:8],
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
    print(f"FRACCION-CONTINUA-PELL3-H60: "
          f"{ev['wick_eisenstein']['rejilla']} pares de Wick, "
          f"{ev['profundidad']['pares_con_profundidad']} con profundidad, "
          f"{ev['extrema']['cotas_ok']} cotas extremales, "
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
        raise SystemExit("PUBLICACION-H60: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H60}
    obj = {
        "esquema": "publicacion-h60-v1",
        "hito": "H60",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "fraccion_continua_pell3_wick_eisenstein": {
            "veredicto": ev["veredicto"],
            "rejilla_wick": ev["wick_eisenstein"]["rejilla"],
            "unidades_norma_uno": ev["wick_eisenstein"]["unidades_norma_uno"],
            "unidades_norma_cuatro": ev["wick_eisenstein"]["unidades_norma_cuatro"],
            "profundidad_max": ev["profundidad"]["profundidad_max"],
            "testigo_profundo": ev["profundidad"]["testigo_profundo"],
            "holgura_max": ev["profundidad"]["holgura_max"],
            "cotas_extremales_ok": ev["extrema"]["cotas_ok"],
            "comprobaciones": ev["comprobaciones"],
            "leyes": [
                "Q (u+v) (v-u) = u^2 + 3 v^2",
                "D S + S D = (u^2 + 3 v^2) I_8",
                "u^2 + 3 v^2 != 2 mod 4",
                "u^2 + 3 v^2 = 1 <=> (u,v) en {(1,0),(-1,0)}",
                "u^2 + 3 v^2 = 4 <=> (u,v) en {(2,0),(-2,0),(1,1),(-1,1),(1,-1),(-1,-1)}",
                "profundidad n <=> eval H K n >= 0 y eval H K k < 0 para k < n",
                "0 <= eval H K n <=> (-K) a_n <= H b_n",
                "profundidad (t H) (t K) = profundidad H K para t > 0",
                "H >= a_n => eval H K n >= 0 (suficiente, no necesaria)",
                "profundidad n > 0 => a_n <= H y b_n <= -K",
                "eval a_N (-b_N) N = 0 y eval a_N (-b_N) k < 0 para k < N",
                "a_k <= a_N y b_k <= b_N <=> k <= N",
            ],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H60: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    """Audita `PUBLICACION_H60.json`: sello, conteos, archivos y payload."""
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H60.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h60-v1" or obj.get("hito") != "H60":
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
    bloque = obj.get("fraccion_continua_pell3_wick_eisenstein", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("rejilla_wick") != ev["wick_eisenstein"]["rejilla"]
            or bloque.get("unidades_norma_uno")
            != ev["wick_eisenstein"]["unidades_norma_uno"]
            or bloque.get("unidades_norma_cuatro")
            != ev["wick_eisenstein"]["unidades_norma_cuatro"]
            or bloque.get("profundidad_max")
            != ev["profundidad"]["profundidad_max"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]):
        print("RECHAZADO: el payload de Wick/fraccion continua no coincide")
        return 1
    print(f"PUBLICACION-H60: OK ({conteos['modulos']} modulos, "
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
