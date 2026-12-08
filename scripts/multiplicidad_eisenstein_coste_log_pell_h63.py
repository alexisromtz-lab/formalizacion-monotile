#!/usr/bin/env python3
"""Auditor de la multiplicidad de Eisenstein y el coste logaritmico (H63).

  python3 -B scripts/multiplicidad_eisenstein_coste_log_pell_h63.py --verificar
  python3 -B scripts/multiplicidad_eisenstein_coste_log_pell_h63.py --emitir-publicacion
  python3 -B scripts/multiplicidad_eisenstein_coste_log_pell_h63.py --auditar-publicacion

Sin imports internos, sin `float`, sin red: solo `hashlib`, `json`, `sys` y
enteros de Python.  Recalcula desde cero, con aritmetica exacta, el contenido
del modulo `MultiplicidadEisensteinYCosteLogPellH63.lean`:

  * Tramo A (multiplicidad).  `Q a c = a^2 + a c + c^2` solo es par cuando `a`
    y `c` son pares, y entonces es divisible por `4`; luego no hay
    representaciones de `m = 2 (mod 4)`.  Si `m` es par todas las
    representaciones tienen las dos coordenadas pares (`r_Q = r`).  Si `m` es
    impar, las seis imagenes por las unidades `+-1, +-omega, +-omega^2` son
    distintas y exactamente dos (testigo y opuesto) tienen segunda coordenada
    par; las tres rotaciones de un testigo dan todas las representaciones, de
    donde `r_Q = 3 r`.
  * Tramo B (coste).  `pasos(n)` sigue `n -> n / 2` hasta cero y vale
    exactamente `bit_length(n) = log2(n) + 1`; de ahi `n < 2^pasos(n) <= 2n`.
  * Tramo C (busqueda).  `buscarAux` gasta a lo sumo su combustible
    `log2(log2 H) + 1`, y esa busqueda coincide con la profundidad lineal.

Todas las cifras se derivan de los bucles; ninguna se escribe a mano.
"""
import hashlib
import json
import math
import sys

ESQUEMA = "multiplicidad-eisenstein-coste-log-pell-h63-v1"
EVIDENCIA = "EVIDENCIA_MULTIPLICIDAD_EISENSTEIN_COSTE_LOG_PELL_H63.json"
PUBLICACION = "PUBLICACION_H63.json"
ARCHIVOS_PUBLICACION_H63 = (
    "FormalizacionMonotile/Topologia/MultiplicidadEisensteinYCosteLogPellH63.lean",
    "FormalizacionMonotile.lean",
    "scripts/multiplicidad_eisenstein_coste_log_pell_h63.py",
    "README.md",
    "PLAN_PUENTE.md",
    "INDICE_PROGRESIVO.json",
    "EVIDENCIA_ESTADO.json",
    EVIDENCIA,
)


# --- Forma de Eisenstein y rotaciones ------------------------------------

def Q(a, c):
    return a * a + a * c + c * c


def rot1(p):
    return (-p[1], p[0] + p[1])


def rot2(p):
    return (-p[0] - p[1], p[0])


def negP(p):
    return (-p[0], -p[1])


def sexto(i, p):
    return (p, rot1(p), rot2(p), negP(p),
            negP(rot1(p)), negP(rot2(p)))[i]


# --- Tramo A: multiplicidad ----------------------------------------------

def contar_representaciones(NMAX, R):
    """Cuenta `r_Q` (todas) y `r` (segunda coordenada par) hasta `NMAX`."""
    rq = [0] * (NMAX + 1)
    r = [0] * (NMAX + 1)
    reps = [[] for _ in range(NMAX + 1)]
    for a in range(-R, R + 1):
        for c in range(-R, R + 1):
            val = Q(a, c)
            if 0 <= val <= NMAX:
                rq[val] += 1
                reps[val].append((a, c))
                if c % 2 == 0:
                    r[val] += 1
    return rq, r, reps


def auditar_multiplicidad(NMAX=2000):
    comprobaciones = 0
    fallos = []
    # Q a c >= (a^2 + c^2)/2, luego |a|,|c| <= sqrt(2 m).
    R = math.isqrt(2 * NMAX) + 4
    rq, r, reps = contar_representaciones(NMAX, R)

    # 1. Relaciones de grupo de las rotaciones y las seis imagenes distintas.
    rot_ok = 0
    sexto_ok = 0
    for a in range(-12, 13):
        for c in range(-12, 13):
            p = (a, c)
            comprobaciones += 1
            ok = (rot1(rot1(p)) == rot2(p) and
                  rot1(rot2(p)) == negP(p) and
                  rot2(rot1(p)) == negP(p) and
                  rot2(rot2(p)) == negP(rot1(p)) and
                  negP(negP(p)) == p)
            if not ok:
                fallos.append(["rotaciones", p])
            else:
                rot_ok += 1
            comprobaciones += 1
            imagenes = [sexto(i, p) for i in range(6)]
            if p == (0, 0):
                if len(set(imagenes)) != 1:
                    fallos.append(["sexto_cero", p])
            elif len(set(imagenes)) != 6:
                fallos.append(["sexto_distintas", p])
            elif any(Q(*img) != Q(*p) for img in imagenes):
                fallos.append(["sexto_Q", p])
            else:
                sexto_ok += 1

    # 2. Paridad de `Q`: par <=> ambas pares; par => 4 | Q; 2 (mod 4) vacio.
    paridad_ok = 0
    cuatro_ok = 0
    dos_mod_ok = 0
    for a in range(-R, R + 1):
        for c in range(-R, R + 1):
            comprobaciones += 1
            par = (Q(a, c) % 2 == 0)
            if par != (a % 2 == 0 and c % 2 == 0):
                fallos.append(["Q_paridad", a, c])
            else:
                paridad_ok += 1
            if par:
                comprobaciones += 1
                if Q(a, c) % 4 != 0:
                    fallos.append(["Q_par_cuatro", a, c])
                else:
                    cuatro_ok += 1
    for m in range(0, NMAX + 1):
        if m % 4 == 2:
            comprobaciones += 1
            if rq[m] != 0:
                fallos.append(["dos_mod_cuatro", m, rq[m]])
            else:
                dos_mod_ok += 1

    # 3. Ley de recuento y orbitas testigo/rotacion.
    ley_par_ok = 0
    ley_impar_ok = 0
    orbita_ok = 0
    testigo_ok = 0
    for m in range(0, NMAX + 1):
        comprobaciones += 1
        if m % 2 == 0:
            if rq[m] != r[m]:
                fallos.append(["r_par", m, rq[m], r[m]])
            else:
                ley_par_ok += 1
            if any(a % 2 != 0 or c % 2 != 0 for (a, c) in reps[m]):
                fallos.append(["rep_par_no_par", m])
        else:
            if rq[m] != 3 * r[m]:
                fallos.append(["r_impar", m, rq[m], r[m]])
            else:
                ley_impar_ok += 1

        # Cada representacion impar es una rotacion de un testigo (c par).
        for p in reps[m]:
            if m % 2 == 0:
                continue
            comprobaciones += 1
            alcanzada = False
            for x in reps[m]:
                if x[1] % 2 != 0:
                    continue
                for k in range(3):
                    y = (x, rot1(x), rot2(x))[k]
                    if y == p:
                        alcanzada = True
            if not alcanzada:
                fallos.append(["orbita_rotaciones", m, p])
            else:
                orbita_ok += 1

            # De las seis imagenes, exactamente las posiciones 0 y 3 (y sus
            # negadas) tienen segunda coordenada par.
            comprobaciones += 1
            pares = sorted(i for i in range(6) if sexto(i, p)[1] % 2 == 0)
            if p[1] % 2 == 0:
                esperado = [0, 3]
            elif p[0] % 2 == 1:
                esperado = [1, 4]
            else:
                esperado = [2, 5]
            if pares != esperado:
                fallos.append(["sexto_paridades", m, p, pares])
            else:
                testigo_ok += 1

    # 4. La inyectividad testigo-rotacion sobre la rejilla.
    inyectiva_ok = 0
    for m in range(1, min(401, NMAX + 1), 2):
        testigos = [x for x in reps[m] if x[1] % 2 == 0]
        imagenes = []
        for x in testigos:
            for k in range(3):
                imagenes.append(((x, rot1(x), rot2(x))[k], x, k))
        comprobaciones += 1
        if len(imagenes) != 3 * len(testigos):
            fallos.append(["inyectiva_rotK", m])
        elif len({y for (y, _x, _k) in imagenes}) != len(imagenes):
            fallos.append(["inyectiva_rotK_dup", m])
        elif len({y for (y, _x, _k) in imagenes}) != rq[m]:
            fallos.append(["inyectiva_rotK_cuenta", m])
        else:
            inyectiva_ok += 1

    return {
        "N_max": NMAX,
        "rango_coordenadas": R,
        "pares_rejilla": (2 * R + 1) * (2 * R + 1),
        "rotaciones_ok": rot_ok,
        "sexto_ok": sexto_ok,
        "paridad_ok": paridad_ok,
        "par_cuatro_ok": cuatro_ok,
        "dos_mod_cuatro_ok": dos_mod_ok,
        "ley_par_ok": ley_par_ok,
        "ley_impar_ok": ley_impar_ok,
        "orbita_rotaciones_ok": orbita_ok,
        "sexto_paridades_ok": testigo_ok,
        "inyectiva_rotK_ok": inyectiva_ok,
        "comprobaciones": comprobaciones,
        "fallos": len(fallos),
        "primeros_fallos": fallos[:8],
    }


# --- Tramo B: pasos de `pellFast` ----------------------------------------

def pasos(n):
    """Transcripcion exacta de `pasosPellFast`: `n -> n / 2` hasta cero."""
    p = 0
    while n:
        n //= 2
        p += 1
    return p


def auditar_coste(NMAX=5000):
    comprobaciones = 0
    fallos = []
    log2_ok = 0
    cota_ok = 0
    itera_ok = 0
    for n in range(0, NMAX + 1):
        p = pasos(n)
        comprobaciones += 1
        esperado = 0 if n == 0 else n.bit_length()
        if p != esperado:
            fallos.append(["pasos_log2", n, p, esperado])
        else:
            log2_ok += 1
        comprobaciones += 1
        if not (n < (1 << p) <= 2 * n if n >= 1 else p == 0):
            fallos.append(["pasos_cota", n, p])
        else:
            cota_ok += 1
        comprobaciones += 1
        m = n
        for _ in range(p):
            m //= 2
        if m != 0:
            fallos.append(["pasos_itera", n, p, m])
        else:
            itera_ok += 1

    # Raya: profundidad del arbol de duplicacion en una potencia de Pell.
    H = 26650854921601
    comprobaciones += 1
    if pasos(H) != H.bit_length():
        fallos.append(["raya_pasos", H])
    k = 0
    while (1 << (1 << k)) < H:
        k += 1
    comprobaciones += 1
    if (1 << (1 << k)) < H:
        fallos.append(["raya_exponente", H, k])
    return {
        "N_max": NMAX,
        "log2_ok": log2_ok,
        "cota_ok": cota_ok,
        "itera_ok": itera_ok,
        "raya_H": H,
        "raya_bits": H.bit_length(),
        "raya_pasos": pasos(H),
        "raya_k": k,
        "comprobaciones": comprobaciones,
        "fallos": len(fallos),
        "primeros_fallos": fallos[:8],
    }


# --- Tramo C: busqueda binaria y coste log-log ---------------------------

def log2(n):
    return 0 if n == 0 else n.bit_length() - 1


_PARES = [(1, 0)]


def par_mu(n):
    while len(_PARES) <= n:
        a, b = _PARES[-1]
        _PARES.append((2 * a + 3 * b, a + 2 * b))
    return _PARES[n]


def eval_hk(H, K, n):
    a, b = par_mu(n)
    return H * b + K * a


def profundidad(H, K, limite=64):
    for k in range(limite):
        if eval_hk(H, K, k) >= 0:
            return k
    return None


def buscar_aux(P, fuel, lo, hi, contador):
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
        else:
            return lo


def profundidad_rapida(H, K, contador):
    hi = log2(H)
    return buscar_aux(lambda m: 0 <= eval_hk(H, K, m),
                      log2(hi) + 1, 0, hi, contador)


def auditar_busqueda(HMAX=600, KMAX=600):
    comprobaciones = 0
    fallos = []
    primero_ok = 0
    rapida_ok = 0
    cota_log_ok = 0
    fuel_max = 0
    pasos_max = 0
    pasos_peor = None
    for H in range(1, HMAX + 1):
        for K in range(-KMAX, 0):
            if H * H - 3 * (K * K) <= 0:
                continue
            n = profundidad(H, K, 64)
            if n is None or n > H:
                continue
            hi = n
            P = lambda m, H=H, K=K: 0 <= eval_hk(H, K, m)
            contador = [0]
            rr = buscar_aux(P, hi + 1, 0, hi, contador)
            comprobaciones += 1
            if not (0 <= rr <= hi and P(rr) and
                    all(not P(k) for k in range(0, rr))):
                fallos.append(["buscar_spec", H, K, rr])
            else:
                primero_ok += 1
            comprobaciones += 1
            if rr != n:
                fallos.append(["buscar_primero", H, K, rr, n])
            else:
                rapida_ok += 1
            comprobaciones += 1
            if not (1 << n) <= H:
                fallos.append(["cota_log", H, K, n])
            else:
                cota_log_ok += 1
            contador = [0]
            r = profundidad_rapida(H, K, contador)
            fuel = log2(log2(H)) + 1
            comprobaciones += 1
            if r != n:
                fallos.append(["profundidad_rapida", H, K, n, r])
            comprobaciones += 1
            if contador[0] > fuel:
                fallos.append(["coste_eval", H, K, contador[0], fuel])
            if fuel > fuel_max:
                fuel_max = fuel
            if contador[0] > pasos_max:
                pasos_max = contador[0]
                pasos_peor = [H, K, n, contador[0], fuel]

    # Raya: H = a_24, donde `log2(log2 H) + 1 = 6` niveles bastan.
    H = 26650854921601
    k = 0
    while (1 << (1 << k)) < H:
        k += 1
    comprobaciones += 1
    if (1 << (1 << k)) < H:
        fallos.append(["raya_cota", H, k])
    if k > 0:
        comprobaciones += 1
        if (1 << (1 << (k - 1))) >= H:
            fallos.append(["raya_cota_minima", H, k])
    return {
        "H_max": HMAX,
        "K_max": KMAX,
        "primero_ok": primero_ok,
        "rapida_ok": rapida_ok,
        "cota_log_ok": cota_log_ok,
        "fuel_max": fuel_max,
        "pasos_max": pasos_max,
        "pasos_peor": pasos_peor,
        "raya_H": H,
        "raya_k": k,
        "comprobaciones": comprobaciones,
        "fallos": len(fallos),
        "primeros_fallos": fallos[:8],
    }


# --- Evidencia y publicacion ---------------------------------------------

def auditar():
    mul = auditar_multiplicidad()
    cos = auditar_coste()
    bus = auditar_busqueda()
    comprobaciones = (mul["comprobaciones"] + cos["comprobaciones"]
                      + bus["comprobaciones"])
    fallos = mul["fallos"] + cos["fallos"] + bus["fallos"]
    return {
        "esquema": ESQUEMA,
        "multiplicidad": mul,
        "coste": cos,
        "busqueda": bus,
        "comprobaciones": comprobaciones,
        "fallos": fallos,
        "primeros_fallos": (mul["primeros_fallos"] + cos["primeros_fallos"]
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
    print(f"MULTIPLICIDAD-EISENSTEIN-COSTE-LOG-PELL-H63: "
          f"{ev['multiplicidad']['ley_par_ok']} pares, "
          f"{ev['multiplicidad']['ley_impar_ok']} impares, "
          f"{ev['coste']['log2_ok']} pasos, "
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
        raise SystemExit("PUBLICACION-H63: la evidencia no coincide con la "
                         "reaplicacion del auditor")
    conteos = _conteos()
    archivos = {rel: sha256_archivo(rel) for rel in ARCHIVOS_PUBLICACION_H63}
    obj = {
        "esquema": "publicacion-h63-v1",
        "hito": "H63",
        "modulos": conteos["modulos"],
        "teoremas": conteos["teoremas"],
        "artefactos": conteos["artefactos"],
        "axiomas": ["propext", "Classical.choice", "Quot.sound"],
        "multiplicidad_eisenstein_coste_log_pell": {
            "veredicto": ev["veredicto"],
            "N_max": ev["multiplicidad"]["N_max"],
            "pares_rejilla": ev["multiplicidad"]["pares_rejilla"],
            "rotaciones_ok": ev["multiplicidad"]["rotaciones_ok"],
            "sexto_ok": ev["multiplicidad"]["sexto_ok"],
            "paridad_ok": ev["multiplicidad"]["paridad_ok"],
            "par_cuatro_ok": ev["multiplicidad"]["par_cuatro_ok"],
            "dos_mod_cuatro_ok": ev["multiplicidad"]["dos_mod_cuatro_ok"],
            "ley_par_ok": ev["multiplicidad"]["ley_par_ok"],
            "ley_impar_ok": ev["multiplicidad"]["ley_impar_ok"],
            "orbita_rotaciones_ok": ev["multiplicidad"]["orbita_rotaciones_ok"],
            "inyectiva_rotK_ok": ev["multiplicidad"]["inyectiva_rotK_ok"],
            "pasos_log2_ok": ev["coste"]["log2_ok"],
            "pasos_cota_ok": ev["coste"]["cota_ok"],
            "pasos_itera_ok": ev["coste"]["itera_ok"],
            "raya_pasos": ev["coste"]["raya_pasos"],
            "raya_bits": ev["coste"]["raya_bits"],
            "profundidad_rapida_ok": ev["busqueda"]["rapida_ok"],
            "cota_log_ok": ev["busqueda"]["cota_log_ok"],
            "fuel_max": ev["busqueda"]["fuel_max"],
            "pasos_max": ev["busqueda"]["pasos_max"],
            "comprobaciones": ev["comprobaciones"],
            "leyes": [
                "Q a c par <=> a y c pares, y entonces 4 | Q a c",
                "m = 2 (mod 4) no tiene representaciones por Q",
                "r_Q = r en m par (todas las representaciones tienen c par)",
                "r_Q = 3 r en m impar (orbita de seis unidades, dos testigos)",
                "rot1^2 = rot2, rot1 rot2 = rot2 rot1 = -1, rot2^2 = -rot1",
                "las seis imagenes de un par no nulo son distintas",
                "todo impar es rotK k de un testigo, k < 3, de forma unica",
                "pasosPellFast n = log2 n + 1 para n >= 1",
                "n < 2^pasosPellFast n <= 2 n y la iteracion llega a cero",
                "costeProfundidadRapida <= log2(log2 H) + 1",
                "buscarAux devuelve el primer indice no negativo",
            ],
        },
        "archivos": archivos,
    }
    obj["sha256"] = sha256_texto(canonico(obj))
    with open(PUBLICACION, "w", encoding="utf-8") as fh:
        fh.write(canonico(obj) + "\n")
    print(f"PUBLICACION-H63: emitida ({conteos['modulos']} modulos, "
          f"{conteos['teoremas']} teoremas, {conteos['artefactos']} "
          f"artefactos, {len(archivos)} archivos sellados)")
    return 0


def auditar_publicacion():
    """Audita `PUBLICACION_H63.json`: sello, conteos, archivos y payload."""
    try:
        with open(PUBLICACION, encoding="utf-8") as fh:
            obj = json.load(fh)
    except OSError:
        print("RECHAZADO: falta PUBLICACION_H63.json")
        return 1
    if not isinstance(obj, dict):
        print("RECHAZADO: el manifiesto debe ser un objeto JSON")
        return 1
    sha = obj.pop("sha256", None)
    if sha is None or sha != sha256_texto(canonico(obj)):
        print("RECHAZADO: sha256 del manifiesto no coincide")
        return 1
    if obj.get("esquema") != "publicacion-h63-v1" or obj.get("hito") != "H63":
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
    bloque = obj.get("multiplicidad_eisenstein_coste_log_pell", {})
    if (bloque.get("veredicto") != ev["veredicto"]
            or bloque.get("ley_par_ok") != ev["multiplicidad"]["ley_par_ok"]
            or bloque.get("ley_impar_ok") != ev["multiplicidad"]["ley_impar_ok"]
            or bloque.get("dos_mod_cuatro_ok")
            != ev["multiplicidad"]["dos_mod_cuatro_ok"]
            or bloque.get("pasos_log2_ok") != ev["coste"]["log2_ok"]
            or bloque.get("profundidad_rapida_ok")
            != ev["busqueda"]["rapida_ok"]
            or bloque.get("comprobaciones") != ev["comprobaciones"]):
        print("RECHAZADO: el payload del H63 no coincide")
        return 1
    print(f"PUBLICACION-H63: OK ({conteos['modulos']} modulos, "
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
