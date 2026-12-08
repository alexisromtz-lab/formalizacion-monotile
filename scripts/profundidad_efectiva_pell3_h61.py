#!/usr/bin/env python3
"""Auditor de la teoria efectiva de la profundidad de Pell-3 (H61).

  python3 -B scripts/profundidad_efectiva_pell3_h61.py --verificar
  python3 -B scripts/profundidad_efectiva_pell3_h61.py --emitir-publicacion
  python3 -B scripts/profundidad_efectiva_pell3_h61.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `hashlib`, `json`, `sys` y
enteros de Python.  Recalcula desde cero, con aritmetica exacta, el contenido
del modulo `ProfundidadEfectivaPell3H61.lean`:

  * profundidad `n` = primer indice con `eval H K n >= 0`;
  * `n = 0 <=> 0 <= K` y el cruce unico del signo;
  * ley local `EsProfundidad H K (m+1) <=> 0 <= eval (m+1)` y `eval m < 0`;
  * ley de paso por `mu = 2 + sqrt 3`;
  * escala `2^n <= a_n`: la profundidad es `O(log H)`, no `O(H)`;
  * factor `3` universal en el cono `H^2 > 3 K^2` y no universal para `c >= 4`;
  * existencia bajo el cono y su necesidad fuera del cono;
  * saturacion de la rejilla: cuadrante `a_N <= H`, `b_N <= -K`;
  * testigo `(8, -4)`: profundidad `1`, satura hasta `2`.

Todas las cotas y recuentos se derivan de los bucles, nunca se escriben a mano.
"""
import hashlib
import json
import sys

ESQUEMA = "profundidad-efectiva-pell3-h61-v1"
EVIDENCIA = "EVIDENCIA_PROFUNDIDAD_EFECTIVA_PELL3_H61.json"
PUBLICACION = "PUBLICACION_H61.json"
ARCHIVOS_PUBLICACION_H61 = (
    "FormalizacionMonotile/Topologia/ProfundidadEfectivaPell3H61.lean",
    "FormalizacionMonotile.lean",
    "scripts/profundidad_efectiva_pell3_h61.py",
    "README.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    "EVIDENCIA_PROFUNDIDAD_EFECTIVA_PELL3_H61.json",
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


def en_rejilla(H, K, k):
    """Rejilla `a_k <= H` y `b_k <= -K`."""
    a, b = par_mu(k)
    return a <= H and b <= -K


# --- Tramo A: efectividad ------------------------------------------------

def auditar_efectividad(HMAX=600, KMAX=600, MARGEN=4):
    """Cruce unico, ley local, ley de paso y dicotomia `n = 0`."""
    comprobaciones = 0
    fallos = []
    pares = 0
    con_profundidad = 0
    cruce_ok = 0
    local_ok = 0
    paso_ok = 0
    distribucion = {}
    profundidad_max = 0
    testigo = None

    for H in range(1, HMAX + 1):
        for K in range(-KMAX, 0):
            if H * H - 3 * (K * K) <= 0:
                continue
            pares += 1
            n = profundidad(H, K, 40)
            comprobaciones += 1
            if n is None:
                fallos.append(["sin_profundidad", H, K])
                continue
            con_profundidad += 1
            distribucion[n] = distribucion.get(n, 0) + 1
            if n > profundidad_max:
                profundidad_max = n
                testigo = [H, K, n]

            # 1. Semantica: no negativa en `n`, negativa antes.
            comprobaciones += 1
            if eval_hk(H, K, n) < 0 or any(
                    eval_hk(H, K, k) >= 0 for k in range(n)):
                fallos.append(["profundidad", H, K, n])

            # 2. Cruce unico: despues de `n` el signo no vuelve atras.
            for k in range(n, n + MARGEN + 1):
                comprobaciones += 1
                if eval_hk(H, K, k) < 0:
                    fallos.append(["cruce", H, K, n, k])
                else:
                    cruce_ok += 1

            # 3. Ley local para `m = 0 .. n + 2`.
            for m in range(0, n + 3):
                comprobaciones += 1
                local = (eval_hk(H, K, m + 1) >= 0
                         and eval_hk(H, K, m) < 0)
                if local != (m + 1 == n):
                    fallos.append(["ley_local", H, K, m, n])
                else:
                    local_ok += 1

            # 4. Ley de paso por `mu`: el indice baja uno.
            muH = 2 * H + 3 * K
            muK = H + 2 * K
            for m in range(0, n + 3):
                comprobaciones += 1
                desplazado = (eval_hk(muH, muK, m) >= 0
                              and all(eval_hk(muH, muK, k) < 0
                                      for k in range(m)))
                if desplazado != (m + 1 == n):
                    fallos.append(["paso_mu", H, K, m, n])
                else:
                    paso_ok += 1

    # 5. Dicotomia: la profundidad es cero exactamente cuando `0 <= K`.
    dicotomia_ok = 0
    dicotomia_pares = 0
    for H in range(1, 121):
        for K in range(-40, 41):
            dicotomia_pares += 1
            comprobaciones += 2
            cero = (eval_hk(H, K, 0) >= 0
                    and all(eval_hk(H, K, k) < 0
                            for k in range(0)))
            if cero != (0 <= K):
                fallos.append(["dicotomia_cero", H, K])
            else:
                dicotomia_ok += 1
            if 0 <= K:
                if profundidad(H, K, 8) != 0:
                    fallos.append(["profundidad_cero", H, K])

    return {
        "rejilla": [1, HMAX, -KMAX, -1],
        "pares": pares,
        "pares_con_profundidad": con_profundidad,
        "distribucion": [[n, distribucion[n]] for n in sorted(distribucion)],
        "profundidad_max": profundidad_max,
        "testigo_profundo": testigo,
        "cruce_ok": cruce_ok,
        "local_ok": local_ok,
        "paso_ok": paso_ok,
        "dicotomia_pares": dicotomia_pares,
        "dicotomia_ok": dicotomia_ok,
        "comprobaciones": comprobaciones,
        "fallos": len(fallos),
        "primeros_fallos": fallos[:8],
    }


# --- Tramo B: escala logaritmica y constante optima ----------------------

def auditar_escala(HMAX=600, KMAX=600):
    """`2^n <= a_n <= H`, el factor `3` y la optimalidad entera."""
    comprobaciones = 0
    fallos = []
    pares = 0
    cota_log_ok = 0
    factor_ok = 0
    holgura_lineal_max = 0
    holgura_testigo = None
    profundidad_max = 0
    testigo = None

    # 1. `2^n <= a_n` en un rango amplio (enteros de Python, sin `float`).
    for n in range(0, 97):
        comprobaciones += 1
        if not ((1 << n) <= par_mu(n)[0]):
            fallos.append(["dos_pow", n])

    # 2. En el cono, `2^n <= H` y la holgura de la cota lineal de H60.
    for H in range(1, HMAX + 1):
        for K in range(-KMAX, 0):
            if H * H - 3 * (K * K) <= 0:
                continue
            pares += 1
            n = profundidad(H, K, 40)
            if n is None:
                fallos.append(["escala_sin_profundidad", H, K])
                continue
            comprobaciones += 1
            if (1 << n) > H:
                fallos.append(["cota_log", H, K, n, H])
            else:
                cota_log_ok += 1
            if n > 0:
                # Holgura de las cotas lineales de H60: `n <= H`, `n <= -K`.
                for base in (H, -K):
                    cociente = base // n
                    if cociente > holgura_lineal_max:
                        holgura_lineal_max = cociente
                        holgura_testigo = [H, K, n, base // n]
                if n > profundidad_max:
                    profundidad_max = n
                    testigo = [H, K, n]

    # 3. Factor `3` universal en `H > 0`, `H^2 > 3 K^2`.
    for H in range(1, 201):
        for K in range(-200, 201):
            if H * H - 3 * (K * K) <= 0:
                continue
            comprobaciones += 1
            if not (3 * (-(H + 2 * K)) <= -K):
                fallos.append(["factor_tres", H, K])
            else:
                factor_ok += 1

    # 4. Optimalidad: `(26, -15)` refuta todo `c >= 4`.
    optimalidad = []
    for c in range(4, 401):
        comprobaciones += 2
        if not (c * (-(26 + 2 * (-15))) > -(-15)):
            fallos.append(["optimalidad_no_refuta", c])
        if not (26 * 26 - 3 * (15 * 15) > 0 and 0 < 26):
            fallos.append(["optimalidad_testigo", c])
        optimalidad.append([c, c * 4, 15])
    comprobaciones += 1
    if not (3 * (-(26 + 2 * (-15))) <= -(-15)):
        fallos.append(["optimalidad_tres"])

    return {
        "rejilla": [1, HMAX, -KMAX, -1],
        "pares": pares,
        "cota_log_ok": cota_log_ok,
        "factor_tres_ok": factor_ok,
        "optimalidad_desde": optimalidad[0] if optimalidad else None,
        "optimalidad_hasta": optimalidad[-1] if optimalidad else None,
        "profundidad_max": profundidad_max,
        "testigo_profundo": testigo,
        "holgura_lineal_max": holgura_lineal_max,
        "holgura_testigo": holgura_testigo,
        "comprobaciones": comprobaciones,
        "fallos": len(fallos),
        "primeros_fallos": fallos[:8],
    }


# --- Tramo C: totalidad, saturacion y testigo ----------------------------

def auditar_totalidad(NMAX=24, MARGEN=4):
    """Existencia en el cono, necesidad fuera del cono y saturacion."""
    comprobaciones = 0
    fallos = []
    existencia_ok = 0
    no_existencia_ok = 0
    saturacion_ok = 0
    raya_ok = 0
    raya_max = None

    # 1. En el cono la profundidad existe; fuera del cono, no.
    for H in range(1, 121):
        for K in range(-120, 121):
            if 0 < H * H - 3 * (K * K):
                comprobaciones += 1
                if profundidad(H, K, 64) is None:
                    fallos.append(["existencia_cono", H, K])
                else:
                    existencia_ok += 1
            elif H > 0 and K < 0 and H * H - 3 * (K * K) < 0:
                comprobaciones += 1
                if any(eval_hk(H, K, k) >= 0 for k in range(64)):
                    fallos.append(["existencia_fuera_cono", H, K])
                else:
                    no_existencia_ok += 1

    # 2. La rejilla es monotona: saturar hasta `N` es saturar en `N`.
    for H in range(1, 121):
        for K in range(-80, 1):
            for N in range(0, 9):
                comprobaciones += 1
                todos = all(en_rejilla(H, K, k) for k in range(0, N + 1))
                if todos != en_rejilla(H, K, N):
                    fallos.append(["saturacion", H, K, N])
                else:
                    saturacion_ok += 1

    # 3. La raya `(a_N, -b_N)` tiene profundidad `N` y satura exacto hasta `N`.
    for N in range(1, NMAX + 1):
        H = par_mu(N)[0]
        K = -par_mu(N)[1]
        comprobaciones += 1
        if profundidad(H, K, N + 2) != N:
            fallos.append(["raya_profundidad", N])
        else:
            raya_ok += 1
        if N == NMAX:
            # Holgura de la cota lineal `n <= H` en la raya: `H / n` exacto.
            raya_max = [N, H, -K, H // N]
        for k in range(0, N + MARGEN + 1):
            comprobaciones += 1
            if en_rejilla(H, K, k) != (k <= N):
                fallos.append(["raya_saturacion", N, k])

    # 4. Testigo `(8, -4)`: `eval 1 = 0`, profundidad `1`, satura hasta `2`.
    comprobaciones += 6
    if eval_hk(8, -4, 1) != 0:
        fallos.append(["testigo_eval"])
    if profundidad(8, -4, 8) != 1:
        fallos.append(["testigo_profundidad"])
    if not en_rejilla(8, -4, 2):
        fallos.append(["testigo_rejilla"])
    if en_rejilla(8, -4, 2) == (profundidad(8, -4, 8) >= 2):
        fallos.append(["testigo_saturacion_fuerte"])

    return {
        "N_max": NMAX,
        "existencia_cono_ok": existencia_ok,
        "no_existencia_fuera_cono_ok": no_existencia_ok,
        "saturacion_ok": saturacion_ok,
        "raya_profundidad_ok": raya_ok,
        "raya_max": raya_max,
        "comprobaciones": comprobaciones,
        "fallos": len(fallos),
        "primeros_fallos": fallos[:8],
    }


# --- Evidencia y publicacion ---------------------------------------------

def auditar():
    efe = auditar_efectividad()
    esc = auditar_escala()
    tot = auditar_totalidad()
    comprobaciones = (efe["comprobaciones"] + esc["comprobaciones"]
                      + tot["comprobaciones"])
    fallos = efe["fallos"] + esc["fallos"] + tot["fallos"]
    return {
        "esquema": ESQUEMA,
        "efectividad": {
            "rejilla": efe["rejilla"],
            "pares": efe["pares"],
            "pares_con_profundidad": efe["pares_con_profundidad"],
            "distribucion": efe["distribucion"],
            "profundidad_max": efe["profundidad_max"],
            "testigo_profundo": efe["testigo_profundo"],
            "cruce_ok": efe["cruce_ok"],
            "local_ok": efe["local_ok"],
            "paso_ok": efe["paso_ok"],
            "dicotomia_pares": efe["dicotomia_pares"],
            "dicotomia_ok": efe["dicotomia_ok"],
            "comprobaciones": efe["comprobaciones"],
            "fallos": efe["fallos"],
            "primeros_fallos": efe["primeros_fallos"],
        },
        "escala": {
            "rejilla": esc["rejilla"],
            "pares": esc["pares"],
            "cota_log_ok": esc["cota_log_ok"],
            "factor_tres_ok": esc["factor_tres_ok"],
            "optimalidad_desde": esc["optimalidad_desde"],
            "optimalidad_hasta": esc["optimalidad_hasta"],
            "holgura_lineal_max": esc["holgura_lineal_max"],
            "holgura_testigo": esc["holgura_testigo"],
            "comprobaciones": esc["comprobaciones"],
            "fallos": esc["fallos"],
            "primeros_fallos": esc["primeros_fallos"],
        },
        "totalidad": {
            "N_max": tot["N_max"],
            "existencia_cono_ok": tot["existencia_cono_ok"],
            "no_existencia_fuera_cono_ok": tot["no_existencia_fuera_cono_ok"],
            "saturacion_ok": tot["saturacion_ok"],
            "raya_profundidad_ok": tot["raya_profundidad_ok"],
            "raya_max": tot["raya_max"],
            "comprobaciones": tot["comprobaciones"],
            "fallos": tot["fallos"],
            "primeros_fallos": tot["primeros_fallos"],
        },
        "comprobaciones": comprobaciones,
        "fallos": fallos,
        "primeros_fallos": (efe["primeros_fallos"] + esc["primeros_fallos"]
                            + tot["primeros_fallos"])[:8],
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
    print(f"PROFUNDIDAD-EFECTIVA-PELL3-H61: "
          f"{ev['efectividad']['pares']} pares en el cono, "
          f"{ev['efectividad']['pares_con_profundidad']} con profundidad, "
          f"{ev['escala']['cota_log_ok']} cotas logaritmicas, "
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
        raise SystemExit("PUBLICACION-H61: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H61}
    obj = {
        "esquema": "publicacion-h61-v1",
        "hito": "H61",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "profundidad_efectiva_pell3": {
            "veredicto": ev["veredicto"],
            "pares_cono": ev["efectividad"]["pares"],
            "profundidad_max": ev["efectividad"]["profundidad_max"],
            "testigo_profundo": ev["efectividad"]["testigo_profundo"],
            "distribucion": ev["efectividad"]["distribucion"],
            "cruce_ok": ev["efectividad"]["cruce_ok"],
            "local_ok": ev["efectividad"]["local_ok"],
            "paso_ok": ev["efectividad"]["paso_ok"],
            "dicotomia_ok": ev["efectividad"]["dicotomia_ok"],
            "cota_log_ok": ev["escala"]["cota_log_ok"],
            "factor_tres_ok": ev["escala"]["factor_tres_ok"],
            "holgura_lineal_max": ev["escala"]["holgura_lineal_max"],
            "holgura_testigo": ev["escala"]["holgura_testigo"],
            "existencia_cono_ok": ev["totalidad"]["existencia_cono_ok"],
            "saturacion_ok": ev["totalidad"]["saturacion_ok"],
            "raya_profundidad_ok": ev["totalidad"]["raya_profundidad_ok"],
            "comprobaciones": ev["comprobaciones"],
            "leyes": [
                "EsProfundidad H K 0 <=> 0 <= K",
                "eval H K k >= 0 y k < m => eval H K m >= 0",
                "EsProfundidad H K (m+1) <=> 0 <= eval H K (m+1) y eval H K m < 0",
                "EsProfundidad H K (n+1) <=> EsProfundidad (muH H K) (muK H K) n",
                "EsProfundidad H K n => 2^n <= a_n <= H",
                "3 (-(H + 2K)) <= -K bajo H > 0 y H^2 > 3 K^2",
                "c (-(H + 2K)) <= -K falla para todo c >= 4 en (26, -15)",
                "H > 0 y H^2 > 3 K^2 => existe la profundidad",
                "H > 0 y H^2 < 3 K^2 con K < 0 => no existe la profundidad",
                "(forall k <= N, EnRejilla H K k) <=> EnRejilla H K N",
                "profundidad (a_N) (-b_N) = N y satura exacto hasta N",
                "(8, -4) tiene profundidad 1 y satura hasta 2",
            ],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H61: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    """Audita `PUBLICACION_H61.json`: sello, conteos, archivos y payload."""
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H61.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h61-v1" or obj.get("hito") != "H61":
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
    bloque = obj.get("profundidad_efectiva_pell3", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("pares_cono") != ev["efectividad"]["pares"]
            or bloque.get("profundidad_max")
            != ev["efectividad"]["profundidad_max"]
            or bloque.get("cota_log_ok") != ev["escala"]["cota_log_ok"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]):
        print("RECHAZADO: el payload de profundidad efectiva no coincide")
        return 1
    print(f"PUBLICACION-H61: OK ({conteos['modulos']} modulos, "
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
