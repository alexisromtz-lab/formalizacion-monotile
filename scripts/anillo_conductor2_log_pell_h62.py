#!/usr/bin/env python3
"""Auditor del anillo de conductor 2 y la profundidad en tiempo log-log (H62).

  python3 -B scripts/anillo_conductor2_log_pell_h62.py --verificar
  python3 -B scripts/anillo_conductor2_log_pell_h62.py --emitir-publicacion
  python3 -B scripts/anillo_conductor2_log_pell_h62.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `hashlib`, `json`, `sys` y
enteros de Python.  Recalcula desde cero, con aritmetica exacta, el contenido
del modulo `AnilloConductor2EisensteinYLogPellH62.lean`:

  * Tramo A: `Z[sqrt(-3)]` dentro de `Z[omega]` (`omega^2 = omega - 1`).
    `mulO`, `normaO`, `mulE`, `Q` y el embebimiento `iota (u,v) = (u-v, 2v)`.
    Se comprueba que `iota` es homomorfismo inyectivo, que su imagen es
    exactamente `{c par}`, que lleva `u^2+3v^2` a `Q`, que las unidades de
    `Z[omega]` son las seis raices sextas, que dentro de la imagen solo quedan
    `+-1` (cociente de orden 3) y que la rotacion de Wick de H60 es `iota`
    seguida de la unidad `omega^2 = (1,-1)`.
  * Tramo B: duplicacion de Pell.  `a_{2n} = 2 a_n^2 - 1`,
    `b_{2n} = 2 a_n b_n`, la mitad impar por `parMu_succ`, y `pellFast`
    por duplicacion con `O(log n)` productos.
  * Tramo C: busqueda binaria certificada.  `buscarAux` devuelve el primer
    indice de un predicado monotono; el combustible `log2(log2 H) + 1` basta
    para `[0, log2 H]`, y `profundidadRapida = profundidad`.

Todas las cotas y recuentos se derivan de los bucles, nunca se escriben a mano.
"""
import hashlib
import json
import sys

ESQUEMA = "anillo-conductor2-log-pell-h62-v1"
EVIDENCIA = "EVIDENCIA_ANILLO_CONDUCTOR2_LOG_PELL_H62.json"
PUBLICACION = "PUBLICACION_H62.json"
ARCHIVOS_PUBLICACION_H62 = (
    "FormalizacionMonotile/Topologia/AnilloConductor2EisensteinYLogPellH62.lean",
    "FormalizacionMonotile.lean",
    "scripts/anillo_conductor2_log_pell_h62.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
)


# --- Aritmetica de Pell-3 -------------------------------------------------

_PARES = [(1, 0)]


def par_mu(n):
    """Par `(a_n, b_n)` con `mu^n = a_n + b_n sqrt 3`; enteros puros."""
    while len(_PARES) <= n:
        a, b = _PARES[-1]
        _PARES.append((2 * a + 3 * b, a + 2 * b))
    return _PARES[n]


def eval_hk(H, K, n):
    a, b = par_mu(n)
    return H * b + K * a


def profundidad(H, K, limite=64):
    """Primer `k` con `eval H K k >= 0`, o `None` si no aparece."""
    for k in range(limite):
        if eval_hk(H, K, k) >= 0:
            return k
    return None


# --- Anillo de conductor 2 -----------------------------------------------

def mul_o(p, q):
    return (p[0] * q[0] - 3 * (p[1] * q[1]), p[0] * q[1] + p[1] * q[0])


def norma_o(p):
    return p[0] * p[0] + 3 * (p[1] * p[1])


def mul_e(p, q):
    return (p[0] * q[0] - p[1] * q[1],
            p[0] * q[1] + p[1] * q[0] + p[1] * q[1])


def Q(a, c):
    return a * a + a * c + c * c


def iota(p):
    return (p[0] - p[1], 2 * p[1])


def contar_representaciones(NMAX, R):
    """Cuenta `r3`, `r_Q` y `r_Q` con `c` par para `n = 0 .. NMAX`."""
    r3 = [0] * (NMAX + 1)
    rq = [0] * (NMAX + 1)
    rqp = [0] * (NMAX + 1)
    for u in range(-R, R + 1):
        for v in range(-R, R + 1):
            val = u * u + 3 * v * v
            if 0 <= val <= NMAX:
                r3[val] += 1
    for a in range(-R, R + 1):
        for c in range(-R, R + 1):
            val = Q(a, c)
            if 0 <= val <= NMAX:
                rq[val] += 1
                if c % 2 == 0:
                    rqp[val] += 1
    return r3, rq, rqp


UNIDADES = [(1, 0), (-1, 0), (0, 1), (-1, 1), (1, -1), (0, -1)]


# --- Tramo A: anillo de conductor 2 --------------------------------------

def auditar_anillo(R=8, NMAX=199):
    comprobaciones = 0
    fallos = []
    pares = [(u, v) for u in range(-R, R + 1) for v in range(-R, R + 1)]

    # 1. norma multiplicativa en `Z[sqrt(-3)]`.
    norma_ok = 0
    for p in pares:
        for q in pares:
            comprobaciones += 1
            if norma_o(mul_o(p, q)) != norma_o(p) * norma_o(q):
                fallos.append(["norma_o", p, q])
            else:
                norma_ok += 1

    # 2. `Q` multiplicativa sobre `mulE`.
    q_ok = 0
    for p in pares:
        for q in pares:
            comprobaciones += 1
            m = mul_e(p, q)
            if Q(m[0], m[1]) != Q(p[0], p[1]) * Q(q[0], q[1]):
                fallos.append(["mul_e_q", p, q])
            else:
                q_ok += 1

    # 3. `iota` homomorfismo de anillos: `iota (mulO p q) = mulE (iota p)(iota q)`.
    hom_ok = 0
    for p in pares:
        for q in pares:
            comprobaciones += 1
            if iota(mul_o(p, q)) != mul_e(iota(p), iota(q)):
                fallos.append(["iota_hom", p, q])
            else:
                hom_ok += 1

    # 4. `iota` inyectiva en el rango.
    iny_ok = 0
    imagenes = {}
    for p in pares:
        img = iota(p)
        if img in imagenes and imagenes[img] != p:
            fallos.append(["iota_no_inyectiva", p, imagenes[img]])
        imagenes[img] = p
    iny_ok = len(imagenes)
    comprobaciones += len(pares)

    # 5. La imagen es exactamente `{c par}` y `Q (iota (u,v)) = u^2 + 3 v^2`.
    imagen_ok = 0
    for a in range(-R, R + 1):
        for c in range(-R, R + 1):
            comprobaciones += 1
            if c % 2 == 0:
                v = c // 2
                u = a + v
                en_rango = -R <= u <= R and -R <= v <= R
                if en_rango:
                    ok = (iota((u, v)) == (a, c) and (a, c) in imagenes)
                else:
                    ok = (a, c) not in imagenes
            else:
                ok = (a, c) not in imagenes
            if not ok:
                fallos.append(["imagen_membresia", a, c])
            else:
                imagen_ok += 1
    norma_iota_ok = 0
    for p in pares:
        comprobaciones += 1
        img = iota(p)
        if Q(img[0], img[1]) != p[0] * p[0] + 3 * (p[1] * p[1]):
            fallos.append(["iota_norma", p])
        else:
            norma_iota_ok += 1

    # 6. Unidades de `Z[omega]`: `Q a c = 1` exactamente las seis raices sextas.
    unidades_ok = 0
    conjunto = set(UNIDADES)
    for a in range(-3, 4):
        for c in range(-3, 4):
            comprobaciones += 1
            if (Q(a, c) == 1) != ((a, c) in conjunto):
                fallos.append(["unidades", a, c])
            else:
                unidades_ok += 1

    # 7. Unidades dentro de la imagen: `c` par <=> `c = 0` (solo `+-1`).
    paridad_ok = 0
    for (a, c) in UNIDADES:
        comprobaciones += 1
        if (c % 2 == 0) != (c == 0):
            fallos.append(["unidad_paridad", a, c])
        else:
            paridad_ok += 1
    # cociente de orden 3: 6 unidades / 2 en la imagen.
    comprobaciones += 1
    en_imagen = [u for u in UNIDADES if u[1] % 2 == 0]
    if len(UNIDADES) // len(en_imagen) != 3:
        fallos.append(["cociente_orden", len(en_imagen)])

    # 8. Rotacion de Wick: `mulE (iota (u,v)) (1,-1) = (u+v, v-u)`.
    wick_ok = 0
    for (u, v) in pares:
        comprobaciones += 1
        if mul_e(iota((u, v)), (1, -1)) != (u + v, v - u):
            fallos.append(["iota_wick", u, v])
        else:
            wick_ok += 1
    # y la norma se conserva bajo la rotacion.
    wick_norma_ok = 0
    for (u, v) in pares:
        comprobaciones += 1
        if Q(u + v, v - u) != Q(u - v, 2 * v):
            fallos.append(["wick_norma", u, v])
        else:
            wick_norma_ok += 1

    # 9. `iota` es biyeccion sobre `{c par}`: r_Q par = r3, y r_Q = 3 r3 / r3.
    r3, rq, rqp = contar_representaciones(NMAX, 60)
    biy_ok = 0
    paridad_rep_ok = 0
    for n in range(0, NMAX + 1):
        comprobaciones += 2
        if rqp[n] != r3[n]:
            fallos.append(["biyeccion_r", n])
        else:
            biy_ok += 1
        esperado = r3[n] if n % 2 == 0 else 3 * r3[n]
        if rq[n] != esperado:
            fallos.append(["r_q_paridad", n, rq[n], r3[n]])
        else:
            paridad_rep_ok += 1

    return {
        "rango_coordenadas": R,
        "pares": len(pares),
        "norma_o_ok": norma_ok,
        "mul_e_q_ok": q_ok,
        "iota_hom_ok": hom_ok,
        "iota_inyectiva_ok": iny_ok,
        "imagen_ok": imagen_ok,
        "iota_norma_ok": norma_iota_ok,
        "unidades_ok": unidades_ok,
        "unidad_paridad_ok": paridad_ok,
        "wick_ok": wick_ok,
        "wick_norma_ok": wick_norma_ok,
        "biyeccion_r_ok": biy_ok,
        "r_q_paridad_ok": paridad_rep_ok,
        "N_max": NMAX,
        "comprobaciones": comprobaciones,
        "fallos": len(fallos),
        "primeros_fallos": fallos[:8],
    }


# --- Tramo B: duplicacion de Pell ----------------------------------------

def pell_fast(n, contador):
    """Evaluacion por duplicacion, con contador de productos de recursion."""
    if n == 0:
        return (1, 0)
    contador[0] += 1
    a, b = pell_fast(n // 2, contador)
    a2 = 2 * a * a - 1
    b2 = 2 * a * b
    if n % 2 == 0:
        return (a2, b2)
    return (2 * a2 + 3 * b2, a2 + 2 * b2)


def auditar_duplicacion(NMAX=2000):
    comprobaciones = 0
    fallos = []
    doble_ok = 0
    fast_ok = 0
    eval_ok = 0
    prof_ok = 0

    # 1. Identidad de duplicacion para `m = 0 .. NMAX`.
    for m in range(0, NMAX // 2 + 1):
        a, b = par_mu(m)
        comprobaciones += 1
        if par_mu(2 * m) != (2 * a * a - 1, 2 * a * b):
            fallos.append(["doble", m])
        else:
            doble_ok += 1

    # 2. `pell_fast n = par_mu n` y numero de productos `O(log n)`.
    coste_max = 0
    coste_testigo = None
    for n in range(0, NMAX + 1):
        contador = [0]
        p = pell_fast(n, contador)
        comprobaciones += 1
        if p != par_mu(n):
            fallos.append(["pell_fast", n])
        else:
            fast_ok += 1
        if contador[0] > coste_max:
            coste_max = contador[0]
            coste_testigo = [n, contador[0]]
        # cota logaritmica: productos <= numero de bits de n.
        comprobaciones += 1
        if contador[0] > n.bit_length():
            fallos.append(["coste_log", n, contador[0]])

    # 3. Duplicacion -> `evalRapida = eval`: cuadricula de evaluacion.
    for H in range(1, 41):
        for K in range(-40, 1):
            for n in range(0, 12):
                comprobaciones += 1
                contador = [0]
                a, b = pell_fast(n, contador)
                if H * b + K * a != eval_hk(H, K, n):
                    fallos.append(["eval_rapida", H, K, n])
                else:
                    eval_ok += 1

    # 4. Profundidad total en el cono con la evaluacion rapida.
    for H in range(1, 121):
        for K in range(-120, 0):
            if H * H - 3 * (K * K) <= 0:
                continue
            n = profundidad(H, K, 64)
            if n is None:
                continue
            comprobaciones += 1
            contador = [0]
            a, b = pell_fast(n, contador)
            if H * b + K * a < 0:
                fallos.append(["eval_prof", H, K, n])
            else:
                prof_ok += 1

    return {
        "N_max": NMAX,
        "doble_ok": doble_ok,
        "pell_fast_ok": fast_ok,
        "eval_rapida_ok": eval_ok,
        "eval_prof_ok": prof_ok,
        "coste_max": coste_max,
        "coste_testigo": coste_testigo,
        "comprobaciones": comprobaciones,
        "fallos": len(fallos),
        "primeros_fallos": fallos[:8],
    }


# --- Tramo C: busqueda binaria certificada -------------------------------

def log2(n):
    return 0 if n == 0 else n.bit_length() - 1


def buscar_aux(P, fuel, lo, hi, contador):
    """Transcripcion exacta de `buscarAux` de Lean; cuenta evaluaciones."""
    pasos = 0
    while True:
        if fuel == 0:
            return lo
        if lo < hi:
            mid = (lo + hi) // 2
            contador[0] += 1
            if P(mid):
                hi = mid
            else:
                lo = mid + 1
            fuel -= 1
            pasos += 1
        else:
            return lo


def profundidad_rapida(H, K, contador):
    hi = log2(H)
    return buscar_aux(lambda m: 0 <= eval_hk(H, K, m),
                      log2(hi) + 1, 0, hi, contador)


def auditar_busqueda(HMAX=300, KMAX=300):
    comprobaciones = 0
    fallos = []
    primero_ok = 0
    primera_pos_ok = 0
    rapida_ok = 0
    cota_log_ok = 0
    fuel_max = 0
    pasos_max = 0
    pasos_peor = None
    testigos_rapida = []

    # 1. `buscarAux` devuelve el primer indice de un predicado monotono.
    #    Se prueba sobre el predicado real `Pm = (0 <= eval H K m)` en el cono.
    for H in range(1, HMAX + 1):
        for K in range(-KMAX, 0):
            if H * H - 3 * (K * K) <= 0:
                continue
            n = profundidad(H, K, 64)
            if n is None or n > H:
                continue
            hi = n  # cualquier cota superior con P hi valida
            P = lambda m, H=H, K=K: 0 <= eval_hk(H, K, m)
            contador = [0]
            r = buscar_aux(P, hi + 1, 0, hi, contador)
            comprobaciones += 1
            if not (0 <= r <= hi and P(r) and
                    all(not P(k) for k in range(0, r))):
                fallos.append(["buscar_spec", H, K, r])
            else:
                primero_ok += 1
            comprobaciones += 1
            if r != n:
                fallos.append(["buscar_primero", H, K, r, n])
            else:
                primera_pos_ok += 1

    # 2. Cota logaritmica de la profundidad y suficiencia del combustible.
    for H in range(1, HMAX + 1):
        for K in range(-KMAX, 0):
            if H * H - 3 * (K * K) <= 0:
                continue
            n = profundidad(H, K, 64)
            if n is None:
                continue
            comprobaciones += 1
            if not (1 << n) <= H:
                fallos.append(["cota_log", H, K, n])
            else:
                cota_log_ok += 1
            hi = log2(H)
            fuel = log2(hi) + 1
            comprobaciones += 1
            if not (hi < (1 << fuel)):
                fallos.append(["fuel", H, hi, fuel])
            else:
                if fuel > fuel_max:
                    fuel_max = fuel
                if hi > 0:
                    if fuel > 1 + hi.bit_length():
                        fallos.append(["fuel_excesivo", H, hi, fuel])

    # 3. `profundidadRapida = profundidad` en la cuadricula completa.
    for H in range(1, HMAX + 1):
        for K in range(-KMAX, 0):
            if H * H - 3 * (K * K) <= 0:
                continue
            n = profundidad(H, K, 64)
            if n is None:
                continue
            contador = [0]
            r = profundidad_rapida(H, K, contador)
            comprobaciones += 1
            if r != n:
                if len(testigos_rapida) < 8:
                    testigos_rapida.append([H, K, n, r])
                fallos.append(["profundidad_rapida", H, K, n, r])
            else:
                rapida_ok += 1
            # Coste: evaluations <= fuel = log2(log2 H) + 1.
            fuel = log2(log2(H)) + 1
            comprobaciones += 1
            if contador[0] > fuel:
                fallos.append(["coste_eval", H, K, contador[0], fuel])
            if contador[0] > pasos_max:
                pasos_max = contador[0]
                pasos_peor = [H, K, n, contador[0], fuel]

    return {
        "H_max": HMAX,
        "K_max": KMAX,
        "primero_ok": primero_ok,
        "primera_pos_ok": primera_pos_ok,
        "rapida_ok": rapida_ok,
        "cota_log_ok": cota_log_ok,
        "fuel_max": fuel_max,
        "pasos_max": pasos_max,
        "pasos_peor": pasos_peor,
        "testigos_rapida": testigos_rapida,
        "comprobaciones": comprobaciones,
        "fallos": len(fallos),
        "primeros_fallos": fallos[:8],
    }


# --- Evidencia y publicacion ---------------------------------------------

def auditar():
    an = auditar_anillo()
    dup = auditar_duplicacion()
    bus = auditar_busqueda()
    comprobaciones = (an["comprobaciones"] + dup["comprobaciones"]
                      + bus["comprobaciones"])
    fallos = (an["fallos"] + dup["fallos"] + bus["fallos"])
    return {
        "esquema": ESQUEMA,
        "anillo": an,
        "duplicacion": dup,
        "busqueda": bus,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
        "primeros_fallos": (an["primeros_fallos"] + dup["primeros_fallos"]
                            + bus["primeros_fallos"])[:8],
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
    texto = canonico(ev) + "\n"
    with open(EVIDENCIA, "w", encoding="utf-8") as fh:
        fh.write(texto)
    print(f"ANILLO-CONDUCTOR2-LOG-PELL-H62: "
          f"{ev['anillo']['pares']} pares de anillo, "
          f"{ev['anillo']['unidades_ok']} unidades, "
          f"{ev['duplicacion']['pell_fast_ok']} duplicaciones, "
          f"{ev['busqueda']['rapida_ok']} profundidades rapidas, "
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
        raise SystemExit("PUBLICACION-H62: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H62}
    obj = {
        "esquema": "publicacion-h62-v1",
        "hito": "H62",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "anillo_conductor2_log_pell": {
            "veredicto": ev["veredicto"],
            "pares_anillo": ev["anillo"]["pares"],
            "norma_o_ok": ev["anillo"]["norma_o_ok"],
            "mul_e_q_ok": ev["anillo"]["mul_e_q_ok"],
            "iota_hom_ok": ev["anillo"]["iota_hom_ok"],
            "iota_inyectiva_ok": ev["anillo"]["iota_inyectiva_ok"],
            "imagen_ok": ev["anillo"]["imagen_ok"],
            "unidades_ok": ev["anillo"]["unidades_ok"],
            "unidad_paridad_ok": ev["anillo"]["unidad_paridad_ok"],
            "wick_ok": ev["anillo"]["wick_ok"],
            "biyeccion_r_ok": ev["anillo"]["biyeccion_r_ok"],
            "r_q_paridad_ok": ev["anillo"]["r_q_paridad_ok"],
            "pell_fast_ok": ev["duplicacion"]["pell_fast_ok"],
            "coste_max": ev["duplicacion"]["coste_max"],
            "cota_log_ok": ev["busqueda"]["cota_log_ok"],
            "profundidad_rapida_ok": ev["busqueda"]["rapida_ok"],
            "pasos_max": ev["busqueda"]["pasos_max"],
            "fuel_max": ev["busqueda"]["fuel_max"],
            "comprobaciones": ev["comprobaciones"],
            "leyes": [
                "normaO (mulO p q) = normaO p * normaO q",
                "Q (mulE p q) = Q p * Q q",
                "iota (mulO p q) = mulE (iota p) (iota q)",
                "iota inyectiva e imagen exactamente {c par}",
                "Q (iota (u,v)) = u^2 + 3 v^2",
                "Q a c = 1 <=> (a,c) es una de las seis raices sextas",
                "unidad con c par de Z[omega] <=> c = 0 (cociente de orden 3)",
                "mulE (iota (u,v)) (1,-1) = (u+v, v-u)",
                "r_Q = 3 r en n impar y r_Q = r en n par (evidencia numerica)",
                "parMu (2m) = (2 a_m^2 - 1, 2 a_m b_m)",
                "pellFast n = parMu n con O(log n) productos",
                "profundidad <= log2 H y 2^n <= a_n <= H",
                "buscarAux devuelve el primer indice no negativo",
                "profundidadRapida H K = profundidad H K",
            ],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H62: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    """Audita `PUBLICACION_H62.json`: sello, conteos, archivos y payload."""
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H62.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h62-v1" or obj.get("hito") != "H62":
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
    bloque = obj.get("anillo_conductor2_log_pell", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("pares_anillo") != ev["anillo"]["pares"]
            or bloque.get("unidades_ok") != ev["anillo"]["unidades_ok"]
            or bloque.get("pell_fast_ok") != ev["duplicacion"]["pell_fast_ok"]
            or bloque.get("profundidad_rapida_ok") != ev["busqueda"]["rapida_ok"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]):
        print("RECHAZADO: el payload del anillo conductor 2 no coincide")
        return 1
    print(f"PUBLICACION-H62: OK ({conteos['modulos']} modulos, "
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
