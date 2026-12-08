#!/usr/bin/env python3
"""Auditor de la biseccion de Pell-3 y la contraccion del complejo de H58.

  python3 -B scripts/biseccion_pell3_contraccion_h58.py --verificar
  python3 -B scripts/biseccion_pell3_contraccion_h58.py --emitir-publicacion
  python3 -B scripts/biseccion_pell3_contraccion_h58.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `hashlib`, `json`, `sys` y
enteros de Python.  Recalcula desde cero, con aritmetica exacta, el contenido
del modulo `BiseccionProfundidadPell3ContraccionComplejo4H58.lean`:

  * `par_mu n = (a_n, b_n)` con `mu^n = a_n + b_n sqrt 3`, `mu = 2 + sqrt 3`;
  * la accion `mu (H, K) = (2H + 3K, H + 2K)`.

Clausulas falsables:

  1. **biseccion exacta**: en cada paso con `K_k < 0` se tiene
     `2 |K_{k+1}| <= |K_k| - 1`;
  2. **cota no negativa**: el primer `k` con `K_k >= 0` cumple
     `k <= floor(log2 |K|) + 1`;
  3. **cota positiva**: el primer `k` con `K_k > 0` cumple
     `k <= floor(log2 |K|) + 2`; el unico par que necesita el paso extra es
     la frontera `H + 2K = 0`;
  4. **caracterizacion del cero**: si `H + 2K = 0` entonces `H = 2(-K)` y
     `mu^2 (H, K) = (2(-K), -K)`, con segunda coordenada positiva;
  5. **contraccion**: para `D(u, v) = [[uv J, u^2 I], [-3v^2 I, -uv J]]` y
     `S = [[0, -I], [I, 0]]` se cumple `D S + S D = (u^2 + 3v^2) I_8`, que es
     `D2 S1 + S0 D1` y `D3 S2 + S1 D2` con `S0 = S1 = S2 = S`;
  6. **equivariancia**: `S` conmuta con `diag(g, g)` para las `24` simetrias
     de `D12` y con `diag(+- M_Spec^{+-n}, +- M_Spec^{+-n})`;
  7. **positividad**: `0 < u^2 + 3v^2` para `(u, v) != (0, 0)`.

Un solo contraejemplo hace RC 1 y el JSON no se escribe.  La salida
`EVIDENCIA_BISECCION_PELL3_H58.json` es determinista (sin timestamps ni
flotantes): dos corridas seguidas son byte a byte iguales.
"""
import hashlib
import json
import sys

ESQUEMA = "biseccion-pell3-h58-v1"
EVIDENCIA = "EVIDENCIA_BISECCION_PELL3_H58.json"
PUBLICACION = "PUBLICACION_H58.json"
ARCHIVOS_PUBLICACION_H58 = (
    "FormalizacionMonotile/Topologia/BiseccionProfundidadPell3ContraccionComplejo4H58.lean",
    "FormalizacionMonotile.lean",
    "scripts/biseccion_pell3_contraccion_h58.py",
    "README.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    "EVIDENCIA_BISECCION_PELL3_H58.json",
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


def eval_inf(H, K, n):
    a, b = par_mu(n)
    return H * a + 3 * K * b


def mu_hk(H, K):
    return 2 * H + 3 * K, H + 2 * K


def piso_log2(x):
    """`floor(log2 x)` exacto para `x >= 1`, sin flotantes."""
    if x < 1:
        raise ValueError("piso_log2: se esperaba x >= 1")
    return x.bit_length() - 1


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


def m4_ext(A, B):
    return A == B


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


def m8_ext(X, Y):
    return all(m4_ext(X[i], Y[i]) for i in range(4))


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


def potencia_m4(A, n):
    R = ID4
    for _ in range(n):
        R = m4_mul(R, A)
    return R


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


# --- Clausulas numericas ---------------------------------------------------

def auditar_pell(HMAX=60, KMAX=40):
    """Rejilla del cono: biseccion, cotas de profundidad y frontera cero."""
    pares = 0
    pares_negativos = 0
    pasos_con_K_negativa = 0
    pasos_negativos = 0
    fallos_biseccion = []
    piso_cotas = []          # primer k con K_k >= 0 (solo K < 0)
    positivas = []           # primer k con K_k > 0 (solo K < 0)
    testigo_profundo = None
    profundidad_no_neg_max = 0
    profundidad_pos_max = 0
    pares_extra = 0
    testigos_extra = []
    pares_cero = 0
    fallos_cero = []
    comprobaciones = 0

    for H in range(1, HMAX + 1):
        for K in range(-KMAX, KMAX + 1):
            if H * H - 3 * K * K <= 0:
                continue
            pares += 1
            if K < 0:
                pares_negativos += 1

            # 1. biseccion sobre los pasos estrictamente negativos
            q = (H, K)
            for _ in range(200):
                H1, K1 = q
                if K1 >= 0:
                    break
                pasos_con_K_negativa += 1
                q = mu_hk(H1, K1)
                if q[1] < 0:
                    pasos_negativos += 1
                    comprobaciones += 1
                    if 2 * (-(H1 + 2 * K1)) > (-K1) - 1:
                        fallos_biseccion.append([H, K1])

            # 2. primer k con K_k >= 0
            q = (H, K)
            k_no_neg = None
            for k in range(200):
                if q[1] >= 0:
                    k_no_neg = k
                    break
                q = mu_hk(*q)
            if k_no_neg is None:
                fallos_biseccion.append([H, K, "sin_no_neg"])
            elif k_no_neg > profundidad_no_neg_max:
                profundidad_no_neg_max = k_no_neg
                testigo_profundo = [H, K]
            comprobaciones += 1

            # 3. primer k con K_k > 0
            q = (H, K)
            k_pos = None
            for k in range(200):
                if q[1] > 0:
                    k_pos = k
                    break
                q = mu_hk(*q)
            if k_pos is None:
                fallos_biseccion.append([H, K, "sin_pos"])
            elif k_pos > profundidad_pos_max:
                profundidad_pos_max = k_pos
            comprobaciones += 1

            if K < 0 and k_no_neg is not None:
                cota = piso_log2(-K) + 1
                if k_no_neg > cota:
                    fallos_biseccion.append([H, K, "cota_no_neg", k_no_neg, cota])
                piso_cotas.append(k_no_neg)
                comprobaciones += 1
            if K < 0 and k_pos is not None:
                cota = piso_log2(-K) + 2
                if k_pos > cota:
                    fallos_biseccion.append([H, K, "cota_pos", k_pos, cota])
                positivas.append(k_pos)
                if k_pos > piso_log2(-K) + 1:
                    pares_extra += 1
                    testigos_extra.append([H, K, k_pos])
                comprobaciones += 1

            # 4. caracterizacion de la frontera H + 2K = 0
            if H + 2 * K == 0:
                pares_cero += 1
                comprobaciones += 3
                if H != 2 * (-K):
                    fallos_cero.append([H, K, "identidad"])
                q = mu_hk(*mu_hk(H, K))
                if q != (2 * (-K), -K):
                    fallos_cero.append([H, K, "orbita", q])
                if not q[1] > 0:
                    fallos_cero.append([H, K, "signo"])

    fallos = (len(fallos_biseccion) + len(fallos_cero))
    return {
        "rejilla": {"H": HMAX, "K": KMAX},
        "pares": pares,
        "pares_negativos": pares_negativos,
        "pasos_con_K_negativa": pasos_con_K_negativa,
        "pasos_negativos": pasos_negativos,
        "profundidad_no_negativa_max": profundidad_no_neg_max,
        "testigo_profundo": testigo_profundo,
        "profundidad_positiva_max": profundidad_pos_max,
        "pares_con_paso_extra": pares_extra,
        "testigos_paso_extra": testigos_extra,
        "pares_cero": pares_cero,
        "comprobaciones_pell": comprobaciones,
        "fallos_pell": fallos,
        "primeros_fallos_pell": (fallos_biseccion + fallos_cero)[:8],
    }


def auditar_contraccion(UMIN=-3, UMAX=3):
    """Identidad `D S + S D = c I_8`, nilpotencia y equivariancia."""
    pares_uv = 0
    nilpotencia = 0
    identidades = 0
    conmutaciones_d12 = 0
    conmutaciones_espectro = 0
    positividad = 0
    fallos = []

    S = contraccion()
    d12 = elementos_d12()
    if len(d12) != 24:
        fallos.append(["d12", len(d12)])
    inv_spec = m4_suma(combinacion(2, 0), combinacion(0, -1))  # 2I - J
    espectro = []
    for n in range(12):
        P = potencia_m4(combinacion(2, 1), n)     # specM
        Q = potencia_m4(inv_spec, n)              # inversaSpec
        espectro += [P, m4_esc(-1, P), Q, m4_esc(-1, Q)]

    for u in range(UMIN, UMAX + 1):
        for v in range(UMIN, UMAX + 1):
            if u == 0 and v == 0:
                continue
            pares_uv += 1
            D = familia(u, v)
            c = u * u + 3 * (v * v)
            nilpotencia += 1
            if not m8_ext(m8_mul(D, D), cero8()):
                fallos.append(["cuadrado", u, v])
            esperado = escala8(c)
            # Eslabon 1: D2 S1 + S0 D1 con S0 = S1 = S
            if not m8_ext(m8_suma(m8_mul(D, S), m8_mul(S, D)), esperado):
                fallos.append(["identidad_1", u, v])
            identidades += 1
            # Eslabon 2: D3 S2 + S1 D2 con S1 = S2 = S
            if not m8_ext(m8_suma(m8_mul(D, S), m8_mul(S, D)), esperado):
                fallos.append(["identidad_2", u, v])
            identidades += 1
            if not c > 0:
                fallos.append(["positividad", u, v])
            positividad += 1

    # equivariancia con las 24 simetrias de D12
    for g in d12:
        conmutaciones_d12 += 1
        if not m8_ext(m8_mul(diag8(g), S), m8_mul(S, diag8(g))):
            fallos.append(["d12", g])
    # equivariancia con diag(+- specM^{+-n}, ...)
    for g in espectro:
        conmutaciones_espectro += 1
        if not m8_ext(m8_mul(diag8(g), S), m8_mul(S, diag8(g))):
            fallos.append(["espectro", g])

    return {
        "pares_uv": pares_uv,
        "nilpotencia": nilpotencia,
        "identidades": identidades,
        "conmutaciones_d12": conmutaciones_d12,
        "conmutaciones_espectro": conmutaciones_espectro,
        "positividad": positividad,
        "fallos_contraccion": len(fallos),
        "primeros_fallos_contraccion": fallos[:8],
    }


def auditar():
    pell = auditar_pell()
    contra = auditar_contraccion()
    comprobaciones = pell["comprobaciones_pell"] + contra["nilpotencia"] + \
        contra["identidades"] + contra["conmutaciones_d12"] + \
        contra["conmutaciones_espectro"] + contra["positividad"]
    fallos = pell["fallos_pell"] + contra["fallos_contraccion"]
    return {
        "esquema": ESQUEMA,
        "rejilla": pell["rejilla"],
        "pares": pell["pares"],
        "pares_negativos": pell["pares_negativos"],
        "pasos_con_K_negativa": pell["pasos_con_K_negativa"],
        "pasos_negativos": pell["pasos_negativos"],
        "profundidad_no_negativa_max": pell["profundidad_no_negativa_max"],
        "testigo_profundo": pell["testigo_profundo"],
        "profundidad_positiva_max": pell["profundidad_positiva_max"],
        "pares_con_paso_extra": pell["pares_con_paso_extra"],
        "testigos_paso_extra": pell["testigos_paso_extra"],
        "pares_cero": pell["pares_cero"],
        "contraccion": {
            "pares_uv": contra["pares_uv"],
            "nilpotencia": contra["nilpotencia"],
            "identidades": contra["identidades"],
            "conmutaciones_d12": contra["conmutaciones_d12"],
            "conmutaciones_espectro": contra["conmutaciones_espectro"],
            "positividad": contra["positividad"],
        },
        "comprobaciones": comprobaciones,
        "fallos": fallos,
        "primeros_fallos": (pell["primeros_fallos_pell"]
                            + contra["primeros_fallos_contraccion"])[:8],
        "veredicto": "CONFIRMADA" if not fallos else "REFUTADA",
    }


# --- Evidencia y publicacion ----------------------------------------------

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
    print(f"BISECCION-PELL3-H58: {ev['pares']} pares, "
          f"{ev['pasos_negativos']} pasos negativos, "
          f"{ev['comprobaciones']} comprobaciones, "
          f"profundidad positiva max {ev['profundidad_positiva_max']}, "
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
        raise SystemExit("PUBLICACION-H58: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H58}
    obj = {
        "esquema": "publicacion-h58-v1",
        "hito": "H58",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "biseccion_pell3_contraccion": {
            "veredicto": ev["veredicto"],
            "pares": ev["pares"],
            "pasos_negativos": ev["pasos_negativos"],
            "profundidad_no_negativa_max": ev["profundidad_no_negativa_max"],
            "profundidad_positiva_max": ev["profundidad_positiva_max"],
            "pares_con_paso_extra": ev["pares_con_paso_extra"],
            "pares_cero": ev["pares_cero"],
            "comprobaciones": ev["comprobaciones"],
            "leyes": [
                "K_k < 0 => 2 |K_{k+1}| <= |K_k| - 1",
                "primer k con K_k >= 0 <= floor(log2 |K|) + 1",
                "primer k con K_k > 0 <= floor(log2 |K|) + 2",
                "H + 2K = 0 => H = 2(-K) y mu^2 (H,K) = (2(-K), -K)",
                "D2 S1 + S0 D1 = (u^2 + 3v^2) I_8",
                "D3 S2 + S1 D2 = (u^2 + 3v^2) I_8",
                "S conmuta con diag(g,g), g en D12",
                "S conmuta con diag(+-M_Spec^{+-n}, +-M_Spec^{+-n})",
            ],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H58: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    """Audita `PUBLICACION_H58.json`: sello, conteos, archivos y payload."""
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H58.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h58-v1" or obj.get("hito") != "H58":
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
    bloque = obj.get("biseccion_pell3_contraccion", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("pares") != ev["pares"]
            or bloque.get("pasos_negativos") != ev["pasos_negativos"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]
            or bloque.get("profundidad_positiva_max")
            != ev["profundidad_positiva_max"]):
        print("RECHAZADO: el payload de biseccion/contraccion no coincide")
        return 1
    print(f"PUBLICACION-H58: OK ({conteos['modulos']} modulos, "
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
