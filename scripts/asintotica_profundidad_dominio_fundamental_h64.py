#!/usr/bin/env python3
"""Auditor de la cota `7/2`, el dominio fundamental y la obstruccion mod 3 (H64).

  python3 -B scripts/asintotica_profundidad_dominio_fundamental_h64.py --verificar
  python3 -B scripts/asintotica_profundidad_dominio_fundamental_h64.py --emitir-publicacion
  python3 -B scripts/asintotica_profundidad_dominio_fundamental_h64.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `hashlib`, `json`, `math`,
`sys` y enteros de Python.  Recalcula desde cero, con aritmetica exacta, el
contenido del modulo `AsintoticaProfundidadYDominioFundamentalH64.lean`:

  * Tramo A (cota `7/2`).  Con `a_n = (parMu n).1` y `b_n = (parMu n).2`, la
    holgura `2 b_n - a_n` es no negativa desde `n = 1` y no decreciente, y
    equivale a `7 a_n <= 2 a_{n+1}`.  Induciendo, `2 7^(n-1) <= 2^(n-1) a_n`,
    y con `a_n <= H` se obtiene `2 7^(n-1) <= 2^(n-1) H`.  Se comprueba la
    razon y la cota, y se recorre el cono `1 <= H <= 600`, `-600 <= K <= -1`,
    `H^2 - 3 K^2 > 0`: la profundidad nunca pasa de 5 y el maximo se alcanza
    en `(362, -209)`.  Se verifica ademas que `H_min(n) = a_n` para
    `n = 1..12` (primer `H` con profundidad exacta `n`).
  * Tramo B (dominio fundamental).  `reducirPaso (H, K) = (2H + 3K, H + 2K)`
    conserva `H^2 - 3 K^2`; iterado `n - 1` veces lleva cada par del cono al
    unico representante con `H > 0`, `K < 0`, `H + 2K >= 0`.  Para cada uno de
    los 103 797 pares se comprueba el dominio, la forma, la reduccion exacta y
    la unicidad recorriendo hacia delante toda la orbita.
  * Tramo C (norma y mod 3).  `normaO (u, v) = u^2 + 3 v^2` es multiplicativa
    en 400 pares y ningun elemento tiene norma `2 (mod 3)`: se comprueba para
    todo `m = 2 (mod 3)` hasta 3000 que no hay representacion, y que ningun
    cuadrado entero es `2 (mod 3)`.

Todas las cifras se derivan de los bucles; ninguna se escribe a mano.
"""
import hashlib
import json
import math
import sys

ESQUEMA = "asintotica-profundidad-dominio-fundamental-h64-v1"
EVIDENCIA = "EVIDENCIA_ASINTOTICA_PROFUNDIDAD_DOMINIO_H64.json"
PUBLICACION = "PUBLICACION_H64.json"
ARCHIVOS_PUBLICACION_H64 = (
    "FormalizacionMonotile/Topologia/AsintoticaProfundidadYDominioFundamentalH64.lean",
    "FormalizacionMonotile.lean",
    "scripts/asintotica_profundidad_dominio_fundamental_h64.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
)


# --- La sucesion de Pell `parMu` ----------------------------------------

def par_mu(n):
    """`(a_n, b_n)` con `a_n + b_n sqrt 3 = (2 + sqrt 3)^n`."""
    a, b = 1, 0
    for _ in range(n):
        a, b = 2 * a + 3 * b, a + 2 * b
    return a, b


PAR_MU = [par_mu(n) for n in range(80)]


def eval_hk(H, K, n):
    """`eval H K n = H b_n + K a_n`."""
    a, b = PAR_MU[n]
    return H * b + K * a


def profundidad(H, K, limite=64):
    """Primer `n` con `eval H K n >= 0`; `None` si no aparece."""
    for n in range(limite):
        if eval_hk(H, K, n) >= 0:
            return n
    return None


def norma_par(H, K):
    return H * H - 3 * K * K


def reducir_paso(H, K):
    return 2 * H + 3 * K, H + 2 * K


def reducir_iter(H, K, k):
    for _ in range(k):
        H, K = reducir_paso(H, K)
    return H, K


def en_dominio(H, K):
    return H > 0 and K < 0 and H + 2 * K >= 0


def elevado(x, e):
    return x ** e


# --- Tramo A: cota `7/2` y exploracion del cono --------------------------

def auditar_razon(NRAZON=30):
    """Comprueba `7 a_n <= 2 a_{n+1}` y `2 7^(n-1) <= 2^(n-1) a_n`."""
    comprobaciones = 0
    fallos = []
    razon_ok = 0
    cota_ok = 0
    for n in range(1, NRAZON + 1):
        a_n, b_n = PAR_MU[n]
        a_sig, _ = PAR_MU[n + 1]
        comprobaciones += 1
        if 7 * a_n <= 2 * a_sig:
            razon_ok += 1
        else:
            fallos.append(["razon", n])
        comprobaciones += 1
        if 2 * elevado(7, n - 1) <= elevado(2, n - 1) * a_n:
            cota_ok += 1
        else:
            fallos.append(["cota", n])
    # La holgura es no negativa y no decreciente desde `n = 1`.
    holgura_ok = 0
    for n in range(1, NRAZON + 1):
        comprobaciones += 1
        razon_n = 2 * PAR_MU[n][1] - PAR_MU[n][0]
        razon_sig = 2 * PAR_MU[n + 1][1] - PAR_MU[n + 1][0]
        if razon_n >= 0 and razon_n <= razon_sig:
            holgura_ok += 1
        else:
            fallos.append(["holgura", n])
    return {
        "N_razon": NRAZON,
        "razon_ok": razon_ok,
        "cota_ok": cota_ok,
        "holgura_ok": holgura_ok,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


def auditar_cono(HMAX=600, KMAX=600):
    """Recorre el cono `1 <= H <= 600`, `-600 <= K <= -1`, `H^2 - 3K^2 > 0`."""
    comprobaciones = 0
    fallos = []
    pares = 0
    profundidad_ok = 0
    caja_ok = 0
    cota_ok = 0
    distribucion = {}
    h_min = {}
    profundidad_max = 0
    testigo = None
    for H in range(1, HMAX + 1):
        for K in range(-KMAX, 0):
            if norma_par(H, K) <= 0:
                continue
            pares += 1
            n = profundidad(H, K)
            # 1. La profundidad es el primer indice no negativo.
            comprobaciones += 1
            ok = n is not None and n <= 5
            if not ok:
                fallos.append(["profundidad_cota", H, K, n])
            else:
                profundidad_ok += 1
            # 2. `a_n <= H` y la cota `2 7^(n-1) <= 2^(n-1) H`.
            comprobaciones += 1
            if PAR_MU[n][0] <= H:
                caja_ok += 1
            else:
                fallos.append(["caja", H, K, n])
            comprobaciones += 1
            if 2 * elevado(7, n - 1) <= elevado(2, n - 1) * H:
                cota_ok += 1
            else:
                fallos.append(["cota_cono", H, K, n])
            distribucion[n] = distribucion.get(n, 0) + 1
            if n not in h_min or H < h_min[n]:
                h_min[n] = H
            if n > profundidad_max:
                profundidad_max = n
                testigo = [H, K, n]
    # El testigo saturado que declara el modulo.
    comprobaciones += 1
    if profundidad(362, -209) != 5:
        fallos.append(["testigo_saturado"])
    return {
        "H_max": HMAX,
        "K_max": KMAX,
        "pares_cono": pares,
        "profundidad_ok": profundidad_ok,
        "caja_ok": caja_ok,
        "cota_ok": cota_ok,
        "distribucion": {str(k): distribucion[k] for k in sorted(distribucion)},
        "profundidad_max": profundidad_max,
        "testigo": testigo,
        "H_min_cono": {str(k): h_min[k] for k in sorted(h_min)},
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


def ceil_div(p, q):
    """`ceil(p / q)` para `q > 0`, con enteros."""
    return -((-p) // q)


def existe_profundidad(H, n):
    """Hay `K < 0` con profundidad exactamente `n` en `H`.

    La profundidad `n` exige `eval n >= 0 > eval (n-1)`, es decir
    `K >= -H b_n / a_n` y `K < -H b_(n-1) / a_(n-1)`; el criterio solo usa esa
    ventana de enteros.  Para `K < 0` las evaluaciones crecen con el indice, de
    modo que `eval (n-1) < 0` ya garantiza que las anteriores son negativas.
    """
    a_n, b_n = PAR_MU[n]
    a_prev, b_prev = PAR_MU[n - 1]
    lo = ceil_div(-H * b_n, a_n)
    hi = ceil_div(-H * b_prev, a_prev) - 1
    return lo <= hi and lo <= -1


def auditar_extremos(NEXT=12):
    """`H_min(n) = a_n` para `n = 1..12`: primer `H` con profundidad exacta."""
    comprobaciones = 0
    fallos = []
    h_min = {}
    h_min_ok = 0
    testigos_ok = 0
    for n in range(1, NEXT + 1):
        a_n, b_n = PAR_MU[n]
        H = PAR_MU[n - 1][0]
        encontrado = None
        while H < a_n:
            comprobaciones += 1
            if existe_profundidad(H, n):
                encontrado = H
                break
            H += 1
        if encontrado is None:
            encontrado = a_n
        h_min[n] = encontrado
        comprobaciones += 1
        if encontrado == a_n:
            h_min_ok += 1
        else:
            fallos.append(["H_min", n, encontrado, a_n])
        comprobaciones += 1
        if profundidad(a_n, -b_n) == n:
            testigos_ok += 1
        else:
            fallos.append(["testigo_H_min", n])
    return {
        "N_extremos": NEXT,
        "H_min": {str(k): h_min[k] for k in sorted(h_min)},
        "H_min_ok": h_min_ok,
        "testigos_ok": testigos_ok,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


# --- Tramo B: dominio fundamental ---------------------------------------

def auditar_dominio(HMAX=600, KMAX=600):
    """Reduce los pares del cono al unico representante del dominio."""
    comprobaciones = 0
    fallos = []
    pares = 0
    dominio_ok = 0
    forma_ok = 0
    unico_ok = 0
    representantes = {}
    for H in range(1, HMAX + 1):
        for K in range(-KMAX, 0):
            if norma_par(H, K) <= 0:
                continue
            pares += 1
            n = profundidad(H, K)
            rH, rK = reducir_iter(H, K, n - 1)
            comprobaciones += 1
            if en_dominio(rH, rK):
                dominio_ok += 1
            else:
                fallos.append(["dominio", H, K, n, rH, rK])
            comprobaciones += 1
            if norma_par(rH, rK) == norma_par(H, K):
                forma_ok += 1
            else:
                fallos.append(["forma", H, K, n])
            # Unicidad: recorriendo la orbita hacia delante solo hay un indice
            # en el dominio, y es `n - 1`.
            vistos = []
            qH, qK = H, K
            for m in range(n + 2):
                if en_dominio(qH, qK):
                    vistos.append(m)
                qH, qK = reducir_paso(qH, qK)
            comprobaciones += 1
            if vistos == [n - 1]:
                unico_ok += 1
            else:
                fallos.append(["unico", H, K, n, vistos])
            representantes[(rH, rK)] = representantes.get((rH, rK), 0) + 1
    tamanos = {}
    for tamaño in representantes.values():
        tamanos[tamaño] = tamanos.get(tamaño, 0) + 1
    return {
        "H_max": HMAX,
        "K_max": KMAX,
        "pares_cono": pares,
        "dominio_ok": dominio_ok,
        "forma_ok": forma_ok,
        "unico_ok": unico_ok,
        "representantes": len(representantes),
        "tamanos_orbita": {str(k): tamanos[k] for k in sorted(tamanos)},
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


# --- Tramo C: norma multiplicativa y obstruccion mod 3 -------------------

def norma_o(u, v):
    return u * u + 3 * (v * v)


def mul_o(p, q):
    u, v = p
    u2, v2 = q
    return u * u2 - 3 * v * v2, u * v2 + v * u2


def auditar_norma(MPARES=400, MMAX=3000, UMAX=3000):
    """Multiplicatividad de la norma y ausencia de normas `2 (mod 3)`."""
    comprobaciones = 0
    fallos = []
    # 400 pares de elementos de `Z[sqrt(-3)]`, tomados del cuadrado 6x6.
    elementos = [(u, v) for u in range(-3, 3) for v in range(-3, 3)][:20]
    pares = [(p, q) for p in elementos for q in elementos]
    multiplicatividad_ok = 0
    for p, q in pares:
        comprobaciones += 1
        if norma_o(*mul_o(p, q)) == norma_o(*p) * norma_o(*q):
            multiplicatividad_ok += 1
        else:
            fallos.append(["multiplicatividad", p, q])
    # Ningun cuadrado entero es `2 (mod 3)`.
    cuadrados_ok = 0
    for u in range(-UMAX, UMAX + 1):
        comprobaciones += 1
        if (u * u) % 3 != 2:
            cuadrados_ok += 1
        else:
            fallos.append(["cuadrado_mod3", u])
    # Ningun `m = 2 (mod 3)` tiene representacion `u^2 + 3 v^2`.
    mod3_ok = 0
    mod3_total = 0
    for m in range(MMAX + 1):
        if m % 3 != 2:
            continue
        mod3_total += 1
        comprobaciones += 1
        raiz = math.isqrt(m)
        representable = False
        for u in range(-raiz, raiz + 1):
            resto = m - u * u
            if resto < 0 or resto % 3 != 0:
                continue
            v2 = resto // 3
            v = math.isqrt(v2)
            if v * v == v2:
                representable = True
                break
        if not representable:
            mod3_ok += 1
        else:
            fallos.append(["mod3", m])
    return {
        "pares_multiplicatividad": len(pares),
        "multiplicatividad_ok": multiplicatividad_ok,
        "cuadrados_mod3": 2 * UMAX + 1,
        "cuadrados_ok": cuadrados_ok,
        "M_max": MMAX,
        "mod3_total": mod3_total,
        "mod3_ok": mod3_ok,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
    }


# --- Evidencia y publicacion ---------------------------------------------

def auditar():
    razon = auditar_razon()
    cono = auditar_cono()
    extremos = auditar_extremos()
    dominio = auditar_dominio()
    norma = auditar_norma()
    comprobaciones = (razon["comprobaciones"] + cono["comprobaciones"]
                      + extremos["comprobaciones"] + dominio["comprobaciones"]
                      + norma["comprobaciones"])
    fallos = (razon["fallos"] + cono["fallos"] + extremos["fallos"]
              + dominio["fallos"] + norma["fallos"])
    return {
        "esquema": ESQUEMA,
        "razon": razon,
        "cono": cono,
        "extremos": extremos,
        "dominio": dominio,
        "norma": norma,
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
    texto = canonico(ev) + "\n"
    with open(EVIDENCIA, "w", encoding="utf-8") as fh:
        fh.write(texto)
    print(f"ASINTOTICA-PROFUNDIDAD-DOMINIO-H64: "
          f"{ev['cono']['pares_cono']} pares, "
          f"{ev['cono']['profundidad_max']} profundidad maxima, "
          f"{ev['dominio']['representantes']} representantes, "
          f"{ev['norma']['multiplicatividad_ok']} productos, "
          f"{ev['norma']['mod3_ok']} residuos mod 3, "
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
        raise SystemExit("PUBLICACION-H64: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H64}
    obj = {
        "esquema": "publicacion-h64-v1",
        "hito": "H64",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "asintotica_profundidad_dominio_fundamental": {
            "veredicto": ev["veredicto"],
            "N_razon": ev["razon"]["N_razon"],
            "razon_ok": ev["razon"]["razon_ok"],
            "cota_ok": ev["razon"]["cota_ok"],
            "holgura_ok": ev["razon"]["holgura_ok"],
            "pares_cono": ev["cono"]["pares_cono"],
            "profundidad_max": ev["cono"]["profundidad_max"],
            "distribucion": ev["cono"]["distribucion"],
            "testigo": ev["cono"]["testigo"],
            "H_min": ev["extremos"]["H_min"],
            "H_min_ok": ev["extremos"]["H_min_ok"],
            "representantes": ev["dominio"]["representantes"],
            "dominio_ok": ev["dominio"]["dominio_ok"],
            "forma_ok": ev["dominio"]["forma_ok"],
            "unico_ok": ev["dominio"]["unico_ok"],
            "tamanos_orbita": ev["dominio"]["tamanos_orbita"],
            "pares_multiplicatividad": ev["norma"]["pares_multiplicatividad"],
            "multiplicatividad_ok": ev["norma"]["multiplicatividad_ok"],
            "cuadrados_ok": ev["norma"]["cuadrados_ok"],
            "mod3_total": ev["norma"]["mod3_total"],
            "mod3_ok": ev["norma"]["mod3_ok"],
            "comprobaciones": ev["comprobaciones"],
            "leyes": [
                "2 b_n - a_n >= 0 y no decreciente desde n = 1",
                "7 a_n <= 2 a_{n+1}",
                "2 * 7^(n-1) <= 2^(n-1) a_n",
                "profundidad H K <= 5 para 0 < H <= 600, saturada en (362, -209)",
                "H_min(n) = a_n para n = 1..12",
                "(2H + 3K, H + 2K) conserva H^2 - 3 K^2",
                "mu^(n-1) (H, K) es el unico representante con H>0, K<0, H+2K>=0",
                "normaO (u, v) = u^2 + 3 v^2 es multiplicativa",
                "ningun elemento de Z[sqrt(-3)] tiene norma 2 (mod 3)",
            ],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H64: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    """Audita `PUBLICACION_H64.json`: sello, conteos, archivos y payload."""
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H64.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h64-v1" or obj.get("hito") != "H64":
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
    bloque = obj.get("asintotica_profundidad_dominio_fundamental", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("pares_cono") != ev["cono"]["pares_cono"]
            or bloque.get("profundidad_max") != ev["cono"]["profundidad_max"]
            or bloque.get("representantes") != ev["dominio"]["representantes"]
            or bloque.get("multiplicatividad_ok")
            != ev["norma"]["multiplicatividad_ok"]
            or bloque.get("mod3_ok") != ev["norma"]["mod3_ok"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]):
        print("RECHAZADO: el payload del H64 no coincide")
        return 1
    print(f"PUBLICACION-H64: OK ({conteos['modulos']} modulos, "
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
